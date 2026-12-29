/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Curve.Coordinates
public import GPFilament.Curve.FieldClosed

/-! # The spatial jets of the constant-speed graph -/

@[expose] public noncomputable section

open Function Set
open scoped ContDiff

namespace GPFilament.Coordinate

open FieldChart FieldRecovery FieldPoint FieldMaps

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

variable {L : ℝ} [Fact (0 < L)]
variable {r σ R K : ℝ} (S : Solver L r σ (R+1) K)

/-- Read the state and background from the jet of the linear system. -/
def stateBackground (L : ℝ) [Fact (0 < L)] : Path L LinearJet →L[ℝ] Path L InputJet :=
  ContinuousLinearMap.compLeftContinuous ℝ _ (ContinuousLinearMap.fst ℝ _ _)

theorem stateBackground_translate (a : ℝ) (u : Path L LinearJet) :
    stateBackground L (translateCircle a u) = translateCircle a (stateBackground L u) := rfl

/-- Keep a fixed number of state and background rows. The mean and scalar parameters are retained. -/
def truncateInput (m : ℕ) (u : InputJet) : InputJet :=
  ((fun i ↦ if i.val < m then u.1.1 i else 0,u.1.2),
    (fun i j ↦ if i.val < m ∧ j.val < 3 then u.2.1 i j else 0,u.2.2))

theorem truncateInput_smooth (m : ℕ) : ContDiff ℝ ∞ (truncateInput m) := by
  refine ((contDiff_pi.mpr fun i ↦ ?_).prodMk contDiff_fst.snd).prodMk
    ((contDiff_pi.mpr fun i ↦ ?_).prodMk contDiff_snd.snd)
  · by_cases hi : i.val < m
    · have h : ContDiff ℝ ∞ (fun x : InputJet ↦ x.1.1 i) :=
        (contDiff_apply ℝ (fun _ : Fin 9 ↦ ℝ²) i).comp contDiff_fst.fst
      simpa only [ite_eq_left hi] using h
    · simpa only [ite_eq_right hi] using (contDiff_const (c := (0 : ℝ²)))
  · refine contDiff_pi.mpr fun j ↦ ?_
    by_cases hi : i.val < m ∧ j.val < 3
    · have h : ContDiff ℝ ∞ (fun x : InputJet ↦ x.2.1 i j) :=
        (contDiff_apply ℝ (fun _ : Fin 6 ↦ ℝ³) j).comp
          ((contDiff_apply ℝ (fun _ : Fin 11 ↦ Fin 6 → ℝ³) i).comp contDiff_snd.fst)
      simpa only [ite_eq_left hi] using h
    · simpa only [ite_eq_right hi] using (contDiff_const (c := (0 : ℝ³)))

theorem chartInput_truncate (m : ℕ) (hm : 2 ≤ m) (u : InputJet) :
    chartInput (truncateInput m u) = chartInput u := by
  have h₀ : (0 : ℕ) < m := by omega
  have h₁ : (1 : ℕ) < m := by omega
  apply WithLp.ofLp_injective
  funext i
  fin_cases i <;> simp [chartInput, truncateInput, h₀, h₁]

/-- Read a point jet of the chosen order, including the recovered tangential graph and speed. -/
def readPoint (n : ℕ) (hn : n+2 ≤ 9) (u : J) : Point n :=
  (fun i ↦ u.1.1.1 (Fin.castLE hn i),
    fun i j ↦ u.1.2.1 (Fin.castLE (hn.trans (by decide : 9 ≤ 11)) i) (Fin.castLE (by decide : 3 ≤ 6) j),
    u.2)

theorem readPoint_smooth (n : ℕ) (hn : n+2 ≤ 9) : ContDiff ℝ ∞ (readPoint n hn) := by
  refine (contDiff_pi.mpr fun i ↦ ?_).prodMk ((contDiff_pi.mpr fun i ↦ ?_).prodMk contDiff_snd)
  · exact (contDiff_apply ℝ _ (Fin.castLE hn i)).comp contDiff_fst.fst.fst
  · refine contDiff_pi.mpr fun j ↦ ?_
    let i' := Fin.castLE (hn.trans (by decide : 9 ≤ 11)) i
    let j' := Fin.castLE (by decide : 3 ≤ 6) j
    have h₁ : ContDiff ℝ ∞ (fun x : J ↦ x.1.2.1 i') :=
      (contDiff_apply ℝ (fun _ : Fin 11 ↦ Fin 6 → ℝ³) i').comp contDiff_fst.snd.fst
    exact (contDiff_apply ℝ (fun _ : Fin 6 ↦ ℝ³) j').comp h₁

theorem readPoint_restrict (n : ℕ) {hn : n+2 ≤ 9} {hn' : n+1+2 ≤ 9} (u : J) :
    restrict n (readPoint (n+1) hn' u) = readPoint n hn u := rfl

theorem readPoint_domain (n : ℕ) {hn : n+2 ≤ 9} {u : J} (hu : readPoint 0 (by decide) u ∈ FieldPoint.domain 0) :
    readPoint n hn u ∈ FieldPoint.domain n := by
  induction n with
  | zero => exact hu
  | succ n ih =>
    change restrict n (readPoint (n+1) hn u) ∈ FieldPoint.domain n
    rw [readPoint_restrict n (hn := by omega)]
    exact ih

theorem readPoint_actual (n : ℕ) (hn : n+2 ≤ 9) (b : Background) (f : ℝ → ℝ²) (g : ℝ → ℝ)
    (β lam δ 𝔠 s : ℝ) :
    readPoint n hn ((stateJet f β s, backgroundJet b δ 𝔠 s),g s,lam) = actual n b f g lam s := by
  refine Prod.ext rfl (Prod.ext ?_ rfl)
  funext i j
  fin_cases j <;> rfl

theorem readPoint_truncate (m n : ℕ) (hm : n+2 ≤ m) (hn : n+2 ≤ 9) (u : J) :
    readPoint n hn (truncateInput m u.1,u.2) = readPoint n hn u := by
  refine Prod.ext ?_ (Prod.ext ?_ rfl)
  · funext i
    simp only [readPoint, truncateInput, Fin.val_castLE, ite_eq_left (i.isLt.trans_le hm)]
  · funext i j
    have hij : i.val < m ∧ j.val < 3 := ⟨i.isLt.trans_le hm,j.isLt⟩
    simp only [readPoint, truncateInput, Fin.val_castLE, ite_eq_left hij]

/-- Read a spatial derivative of the graph from the extended jet. -/
def graphVelocity (n : ℕ) (hn : n+2 ≤ 9) (u : J) : ℝ³ :=
  velocity n (readPoint n hn u)

theorem graphVelocity_smooth (n : ℕ) (hn : n+2 ≤ 9) :
    ContDiffOn ℝ ∞ (graphVelocity n hn) pointDomain := by
  refine (velocity_smooth n).comp (readPoint_smooth n hn).contDiffOn fun u hu ↦ ?_
  apply readPoint_domain
  change readPoint 0 (by decide) u ∈ FieldPoint.domain 0
  exact hu

/-- Read the spatial derivative rows on the continuous-map space. -/
def graphRows (n : ℕ) (hn : n+2 ≤ 9) (u : Path L InputJet) : Path L ℝ³ :=
  superposition pointDomain (graphVelocity n hn) (addChart S u)

theorem graphRows_built (n : ℕ) (hn : n+2 ≤ 9) :
    Built (chartReady S) (graphRows S n hn) :=
  (Built.pointwise pointDomain_open (graphVelocity_smooth n hn)).comp
    ((addChart_built S).mono fun _ hu ↦ hu.1) fun _ hu ↦ hu.2.2

theorem chartReady_translate (a : ℝ) {u : Path L InputJet} (hu : u ∈ chartReady S) :
    translateCircle a u ∈ chartReady S := by
  have hc : read L u ∈ chartDomain L σ (R+1) := hu.1
  refine ⟨?_,?_,?_⟩
  · change read L (translateCircle a u) ∈ chartDomain L σ (R+1)
    rw [read_translate]
    exact (S.graph_translate a _ hc).1
  · rw [read_translate, S.speed_translate a _ hc]
    exact hu.2.1
  · rw [(addChart_built S).2 a u hu.1]
    exact fun x ↦ hu.2.2 _

theorem graphRows_actual {a δ 𝔠 β lam : ℝ} {b : Background} (hb : b.IsSmooth L a)
    {f : ℝ → ℝ²} {g : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hp : Periodic f L)
    {u : Path L InputJet} (hu : u = input L b f β δ 𝔠) (hur : u ∈ chartReady S)
    (hg : ∀ s : ℝ, S.graph (read L u) (s : AddCircle L) = g s) (hl : S.speed (read L u) = lam)
    (hg' : ∀ s, HasDerivAt g (rhs (actual 0 b f g lam s)) s)
    (hd : ∀ s, actual 0 b f g lam s ∈ FieldPoint.domain 0) (n : ℕ) (hn : n+2 ≤ 9) (s : ℝ) :
    graphRows S n hn u (s : AddCircle L) = iteratedDeriv (n+1) (b.graph f g) s := by
  have he : addChart S u (s : AddCircle L) = ((stateJet f β s, backgroundJet b δ 𝔠 s),g s,lam) := by
    change (u (s : AddCircle L), S.graph (read L u) (s : AddCircle L), S.speed (read L u)) = _
    rw [hg,hl]
    rw [hu,input_apply L hb hf hp]
  rw [graphRows, superposition_apply (graphVelocity_smooth n hn).continuousOn hur.2.2, he,
    graphVelocity, readPoint_actual]
  exact velocity_actual hb hf hg' hd n s

theorem recovered_small_graph {ρ ρ₁ ε : ℝ} {U : Set (Path L InputJet)}
    {𝔾 : Path L InputJet → Path L (ℝ² × ℝ)} (h𝔾 : IsFieldMap L R ρ ρ₁ U 𝔾)
    {a δ 𝔠 β lam : ℝ} {b : Background} (hb : b.IsSmooth L a) (hB : b.IsBounded L R δ 𝔠)
    {f : ℝ → ℝ²} {g : ℝ → ℝ} (hc : b.IsChart L ρ₁ f β g lam)
    (hεσ : ε < σ) (hερ : ε ≤ ρ) (hs : ∀ s i, i ≤ 3 → ‖iteratedDeriv i f s‖ < ε)
    (hβ : |β| < ε) (hK : K * ε < ρ₁) :
    let u := input L b f β δ 𝔠
    (‖S.graph (read L u)‖ ≤ K * ε ∧ |lam - 1| ≤ K * ε) ∧
      (∀ s : ℝ, S.graph (read L u) (s : AddCircle L) = g s) ∧ S.speed (read L u) = lam ∧
      1/2 < lam ∧ (∀ s, HasDerivAt g (rhs (actual 0 b f g lam s)) s) ∧
      ∀ s, actual 0 b f g lam s ∈ FieldPoint.domain 0 := by
  intro u
  obtain ⟨hf,hp⟩ := hc.graph_smooth
  have h₀ (s : ℝ) : ‖f s‖ < ε := by simpa only [iteratedDeriv_zero] using hs s 0 (by decide)
  have h₁ (s : ℝ) : ‖deriv f s‖ < ε := by simpa only [iteratedDeriv_one] using hs s 1 (by decide)
  have hd := input_in_chart L hb hB hf hp hεσ h₀ h₁ hβ
  obtain ⟨hg,_,_,hgd,hdom⟩ := recovered_chart L S hb hf hp h₀ h₁ hβ hK hd
  obtain ⟨_,_,_,huni⟩ := h𝔾.chart hb hB hf hp (fun s i hi ↦ (hs s i hi).trans_le hερ) (hβ.trans_le hερ)
  have he := (huni ((fun s : ℝ ↦ S.graph (read L u) (s : AddCircle L)), S.speed (read L u)) hg).trans
    (huni (g,lam) hc).symm
  obtain ⟨hge,hle⟩ := Prod.ext_iff.mp he
  dsimp only at hge hle
  have hsmall := S.small_graph _ hd ε fun x i hi ↦ by
    obtain ⟨s,rfl⟩ := Quotient.exists_rep x
    rw [read_input L hb hf hp]
    exact (chart_low_strict (h₀ s) (h₁ s) hβ i hi).le
  refine ⟨⟨hsmall.1,hle ▸ hsmall.2⟩,congrFun hge,hle,hle ▸ (S.localBounds _ hd).2,?_,?_⟩
  · rw [← hge, ← hle]
    exact hgd
  · rw [← hge, ← hle]
    exact hdom

end GPFilament.Coordinate
