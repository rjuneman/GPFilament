/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Curve.FieldChord
public import GPFilament.Analysis.Superposition

/-! # Recovering the smooth tangential graph from the continuous chart solver -/

@[expose] public noncomputable section

open Set Filter MeasureTheory Function
open scoped Topology ContDiff InnerProductSpace Matrix

namespace GPFilament.FieldRecovery

open FieldChart FieldPoint

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

variable (L : ℝ) [Fact (0 < L)]

abbrev Path (E : Type*) [TopologicalSpace E] := C(AddCircle L,E)

def read (u : Path L InputJet) : Path L ChartJet := superposition univ chartInput u

omit [Fact (0 < L)] in
theorem read_apply (u : Path L InputJet) (x : AddCircle L) : read L u x = chartInput (u x) :=
  superposition_apply chartInput_smooth.continuous.continuousOn (fun _ ↦ mem_univ _) x

theorem read_smooth : ContDiff ℝ ∞ (read L) :=
  contDiffOn_univ.mp ((contDiffOn_superposition isOpen_univ chartInput_smooth.contDiffOn
    (fun u _ x ↦ read_apply L u x)).mono fun _ _ _ ↦ mem_univ _)

omit [Fact (0 < L)] in
theorem read_translate (a : ℝ) (u : Path L InputJet) :
    read L (translateCircle a u) = translateCircle a (read L u) := by
  ext x
  simp only [read_apply,translateCircle_apply]

structure Solver (r ρ R K : ℝ) where
  graph : Path L ChartJet → Path L ℝ
  speed : Path L ChartJet → ℝ
  graph_smooth : ContDiffOn ℝ ∞ graph (chartDomain L ρ R)
  speed_smooth : ContDiffOn ℝ ∞ speed (chartDomain L ρ R)
  graph_translate : TranslationEquivariant (chartDomain L ρ R) graph
  speed_translate : ∀ a u, u ∈ chartDomain L ρ R → speed (translateCircle a u) = speed u
  localBounds : ∀ u ∈ chartDomain L ρ R,
    (∀ x, (chartNormal (u x) (graph u x)).1 ^ 2 + (chartNormal (u x) (graph u x)).2 ^ 2 ≤ 1 / 4) ∧
    1 / 2 < speed u
  deriv_graph : ∀ u ∈ chartDomain L ρ R, ∀ s : ℝ,
    HasDerivAt (fun t : ℝ ↦ graph u t) (chartSpeedRhs (u s) (graph u s) (speed u)) s
  mean_graph : ∀ u ∈ chartDomain L ρ R,
    circleMean L (fun s ↦ graph u s) = circleMean L (fun s ↦ u s 4)
  small_graph : ∀ u ∈ chartDomain L ρ R, ∀ d : ℝ,
    (∀ x, ∀ i : Fin 8, i.val < 5 → |u x i| ≤ d) → ‖graph u‖ ≤ K * d ∧ |speed u - 1| ≤ K * d
  unique_graph : ∀ u ∈ chartDomain L ρ R, ∀ (v : Path L ℝ) (q : ℝ),
    ‖v‖ ≤ r → |q-1| ≤ r →
    (∀ s : ℝ, HasDerivAt (fun t : ℝ ↦ v t) (chartSpeedRhs (u s) (v s) q) s) →
    circleMean L (fun s ↦ v s) = circleMean L (fun s ↦ u s 4) → v = graph u ∧ q = speed u

theorem exists_solver {R : ℝ} (hR : 0 < R) : ∃ r > 0, ∃ ρ > 0, ∃ K : ℝ, Nonempty (Solver L r ρ R K) := by
  obtain ⟨r,hr,ρ,hρ,K,g,l,hg,hl,hgt,hlt,hs⟩ := constant_speed_chart (L := L) hR
  refine ⟨r,hr,ρ,hρ,K,⟨⟨g,l,hg,hl,hgt,hlt,?_,?_,?_,?_,?_⟩⟩⟩
  · intro u hu
    exact ⟨fun x ↦ ((hs u hu).2.1 x).1, ((hs u hu).2.1 (0 : AddCircle L)).2⟩
  · exact fun u hu ↦ (hs u hu).2.2.1
  · exact fun u hu ↦ (hs u hu).2.2.2.1
  · exact fun u hu ↦ (hs u hu).2.2.2.2.1
  · exact fun u hu ↦ (hs u hu).2.2.2.2.2

def input (b : Background) (f : ℝ → ℝ²) (β δ C : ℝ) : Path L InputJet :=
  toCircle L fun s ↦ (stateJet f β s,backgroundJet b δ C s)

omit [Fact (0 < L)] in
theorem input_apply {𝔞 : ℝ} {b : Background} (hb : b.IsSmooth L 𝔞) {f : ℝ → ℝ²}
    (hf : ContDiff ℝ ∞ f) (hfp : Periodic f L) (β δ C s : ℝ) :
    input L b f β δ C (s : AddCircle L) = (stateJet f β s,backgroundJet b δ C s) :=
  toCircle_apply (input_smooth hb hf β δ C).continuous (input_periodic hb hfp β δ C) s

omit [Fact (0 < L)] in
theorem read_input {𝔞 : ℝ} {b : Background} (hb : b.IsSmooth L 𝔞) {f : ℝ → ℝ²}
    (hf : ContDiff ℝ ∞ f) (hfp : Periodic f L) (β δ C s : ℝ) :
    read L (input L b f β δ C) (s : AddCircle L) = bgChartData b f β s := by
  rw [read_apply,input_apply L hb hf hfp,chartInput_eq]

omit [Fact (0 < L)] in
theorem chartData_smooth {𝔞 : ℝ} {b : Background} (hb : b.IsSmooth L 𝔞) {f : ℝ → ℝ²}
    (hf : ContDiff ℝ ∞ f) (β : ℝ) : ContDiff ℝ ∞ (bgChartData b f β) := by
  rw [show bgChartData b f β = chartInput ∘ (fun s ↦ (stateJet f β s,backgroundJet b 0 0 s))
    from funext fun s ↦ (chartInput_eq b f β 0 0 s).symm]
  exact chartInput_smooth.comp (input_smooth hb hf β 0 0)

def chartRhs (v : ChartJet × ℝ × ℝ) : ℝ := chartSpeedRhs v.1 v.2.1 v.2.2

def rhsDomain : Set (ChartJet × ℝ × ℝ) :=
  {v | 0 < v.2.2^2 - (chartNormal v.1 v.2.1).1^2 - (chartNormal v.1 v.2.1).2^2}

private theorem chartRhs_smooth : ContDiffOn ℝ ∞ chartRhs rhsDomain := by
  have hc (i : Fin 8) := (ChartPoint.coord_smooth i).comp (contDiff_fst (F := ℝ × ℝ))
  have hn := chartNormal_smooth.comp
    (contDiff_fst.prodMk (contDiff_snd.fst : ContDiff ℝ ∞ (fun v : ChartJet × ℝ × ℝ ↦ v.2.1)))
  have hrad := ((contDiff_snd.snd.pow 2).sub (hn.fst.pow 2)).sub (hn.snd.pow 2)
  exact ((((hc 5).mul (hc 0)).add ((hc 6).mul (hc 1))).sub contDiff_const).contDiffOn.add
    (hrad.contDiffOn.sqrt fun v hp ↦ by
      change 0 < v.2.2 ^ 2 - (chartNormal v.1 v.2.1).1 ^ 2 - (chartNormal v.1 v.2.1).2 ^ 2 at hp
      exact hp.ne')

theorem solve_smooth {u : ℝ → ChartJet} (hu : ContDiff ℝ ∞ u) {g : ℝ → ℝ} {q : ℝ}
    (h : ∀ s, HasDerivAt g (chartSpeedRhs (u s) (g s) q) s)
    (hdom : ∀ s, (u s,g s,q) ∈ rhsDomain) : ContDiff ℝ ∞ g := by
  apply contDiff_infty.mpr
  intro n
  induction n with
  | zero =>
    exact contDiff_zero.mpr (continuous_iff_continuousAt.mpr fun s ↦ (h s).continuousAt)
  | succ n ih =>
    rw [Nat.cast_succ,contDiff_succ_iff_deriv]
    refine ⟨fun s ↦ (h s).differentiableAt, by simp, ?_⟩
    rw [show deriv g = fun s ↦ chartRhs (u s,g s,q) from funext fun s ↦ (h s).deriv]
    exact contDiffOn_univ.mp ((chartRhs_smooth.of_le (by simp : (n : ℕ∞ω) ≤ ∞)).comp
      (((hu.of_le (by simp)).prodMk (ih.prodMk contDiff_const)).contDiffOn) (fun s _ ↦ hdom s))

omit [Fact (0 < L)] in
theorem input_in_chart {𝔞 δ C R ρ : ℝ} {b : Background} (hb : b.IsSmooth L 𝔞) (hB : b.IsBounded L R δ C)
    {f : ℝ → ℝ²} {β : ℝ} (hf : ContDiff ℝ ∞ f) (hfp : Periodic f L)
    {ε : ℝ} (hερ : ε < ρ) (h₀ : ∀ s, ‖f s‖ < ε) (h₁ : ∀ s, ‖deriv f s‖ < ε) (hβ : |β| < ε) :
    read L (input L b f β δ C) ∈ chartDomain L ρ (R+1) := by
  intro x
  obtain ⟨s,rfl⟩ := Quotient.exists_rep x
  rw [read_input L hb hf hfp]
  exact ⟨fun i hi ↦ (chart_low_strict (h₀ s) (h₁ s) hβ i hi).trans hερ,
    fun i hi ↦ (chart_high_bound hb hB f β s i hi).trans_lt (by linarith)⟩

/-- `chartNormal` does not depend on the coordinate with the number 4, the angle. -/
private theorem chartNormal_congr {u v : ChartJet} (h : ∀ i : Fin 8, i ≠ 4 → u i = v i) (φ : ℝ) :
    chartNormal u φ = chartNormal v φ := by
  unfold chartNormal
  rw [h 0 (by decide),h 1 (by decide),h 2 (by decide),h 3 (by decide),h 5 (by decide),
    h 6 (by decide),h 7 (by decide)]

/-- Only the coordinate with the number 4 of the chart data depends on the angle. -/
private theorem bgChartData_congr (b : Background) (f : ℝ → ℝ²) (β s : ℝ) (i : Fin 8) (hi : i ≠ 4) :
    bgChartData b f 0 s i = bgChartData b f β s i := by
  fin_cases i <;> simp [bgChartData] at hi ⊢

theorem recovered_chart {r ρ R K η ε : ℝ} (S : Solver L r ρ (R+1) K)
    {𝔞 δ C : ℝ} {b : Background} (hb : b.IsSmooth L 𝔞)
    {f : ℝ → ℝ²} {β : ℝ} (hf : ContDiff ℝ ∞ f) (hfp : Periodic f L)
    (h₀ : ∀ s, ‖f s‖ < ε) (h₁ : ∀ s, ‖deriv f s‖ < ε) (hβ : |β| < ε)
    (hεη : K * ε < η) (hu : read L (input L b f β δ C) ∈ chartDomain L ρ (R+1)) :
    let u := read L (input L b f β δ C)
    let g : ℝ → ℝ := fun s ↦ S.graph u s
    let lam := S.speed u
    b.IsChart L η f β g lam ∧ (∀ s, |g s| < η) ∧ |lam-1| < η ∧
      (∀ s, HasDerivAt g (rhs (actual 0 b f g lam s)) s) ∧ (∀ s, actual 0 b f g lam s ∈ domain 0) := by
  intro u g lam
  have hread (s : ℝ) : u (s : AddCircle L) = bgChartData b f β s := read_input L hb hf hfp β δ C s
  have hs := S.small_graph u hu ε (fun x i hi ↦ by
    obtain ⟨s,rfl⟩ := Quotient.exists_rep x
    rw [hread]
    exact (chart_low_strict (h₀ s) (h₁ s) hβ i hi).le)
  have hgs (s : ℝ) : |g s| < η := ((S.graph u).norm_coe_le_norm (s : AddCircle L)).trans_lt (hs.1.trans_lt hεη)
  have hls : |lam-1| < η := hs.2.trans_lt hεη
  have hd (s : ℝ) : HasDerivAt g (chartSpeedRhs (bgChartData b f β s) (g s) lam) s := by
    simpa only [hread] using S.deriv_graph u hu s
  have hdom (s : ℝ) : (bgChartData b f β s,g s,lam) ∈ rhsDomain := by
    obtain ⟨h₁,hl⟩ := S.localBounds u hu
    have hh := h₁ (s : AddCircle L)
    rw [hread] at hh
    change 0 < lam^2 - (chartNormal _ (g s)).1^2 - (chartNormal _ (g s)).2^2
    exact sub_pos.mpr (by nlinarith [sq_nonneg (lam-1/2)])
  have hgs' := solve_smooth (chartData_smooth L hb hf β) hd hdom
  have hp : Periodic g L := ChartPrimitive.coe_periodic (S.graph u)
  have hm : circleMean L g = β := by
    rw [S.mean_graph u hu]
    simp_rw [hread]
    exact ChartPrimitive.mean_const β
  have hsp (s : ℝ) : ‖deriv (b.graph f g) s‖ = lam := by
    have he := graph_speed_sq hb (hf.differentiable (by simp) s) (hd s) (β := β)
    have hpos := S.localBounds u hu |>.2
    have hR : tangentCoeff (bgChartData b f β s) (chartSpeedRhs (bgChartData b f β s) (g s) lam) =
        √(lam^2 - (chartNormal (bgChartData b f β s) (g s)).1^2 -
          (chartNormal (bgChartData b f β s) (g s)).2^2) := by
      unfold tangentCoeff chartSpeedRhs
      ring
    dsimp only at he
    rw [hR,Real.sq_sqrt (hdom s).le] at he
    apply (sq_eq_sq₀ (norm_nonneg _) (by linarith : 0 ≤ lam)).mp
    linarith
  refine ⟨⟨⟨hf,hfp⟩,⟨hgs',hp⟩,hm,⟨fun s ↦ (hgs s).le,hls.le⟩,hsp⟩,hgs,hls,?_,?_⟩
  · intro s
    rw [rhs_actual _ _ _ β]
    exact hd s
  · intro s
    have hh := hdom s
    change 0 < radicand (actual 0 b f g lam s)
    unfold radicand
    rw [controls_actual]
    change 0 < lam^2 - (chartNormal (bgChartData b f 0 s) (g s)).1^2 -
      (chartNormal (bgChartData b f 0 s) (g s)).2^2
    rw [chartNormal_congr (bgChartData_congr b f β s)]
    exact hh

end GPFilament.FieldRecovery

end
