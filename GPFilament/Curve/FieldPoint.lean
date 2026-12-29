/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Curve.FieldChart

/-! # Spatial derivatives of the reconstructed graph on the positive speed branch -/

@[expose] public noncomputable section

open Set Filter MeasureTheory Function
open scoped Topology ContDiff InnerProductSpace Matrix

namespace GPFilament.FieldPoint

open FieldChart

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

abbrev Point (n : ℕ) := (Fin (n+2) → ℝ²) × (Fin (n+2) → Fin 3 → ℝ³) × ℝ × ℝ

def restrict (n : ℕ) (u : Point (n+1)) : Point n :=
  (fun i ↦ u.1 i.castSucc, fun i ↦ u.2.1 i.castSucc, u.2.2)

def truncate (u : InputJet × (ℝ × ℝ)) : Point 2 :=
  (fun i ↦ u.1.1.1 (Fin.castLE (by decide : 4 ≤ 9) i),
    fun i j ↦ u.1.2.1 (Fin.castLE (by decide : 4 ≤ 11) i) (Fin.castLE (by decide : 3 ≤ 6) j),
    u.2)

def controls (u : Point 0) : ChartJet :=
  WithLp.toLp 2 ![(u.1 0) 0, (u.1 0) 1, (u.1 1) 0, (u.1 1) 1, 0,
    ⟪u.2.1 1 0, u.2.1 0 1⟫_ℝ, ⟪u.2.1 1 0, u.2.1 0 2⟫_ℝ, ⟪u.2.1 1 1, u.2.1 0 2⟫_ℝ]

def radicand (u : Point 0) : ℝ :=
  u.2.2.2^2 - (chartNormal (controls u) u.2.2.1).1^2 - (chartNormal (controls u) u.2.2.1).2^2

def domain : (n : ℕ) → Set (Point n)
  | 0 => {u | 0 < radicand u}
  | n+1 => restrict n ⁻¹' domain n

def zeroJet : (n : ℕ) → Point n → Point 0
  | 0 => id
  | n+1 => zeroJet n ∘ restrict n

def rhs (u : Point 0) : ℝ := chartSpeedRhs (controls u) u.2.2.1 u.2.2.2

def direction (n : ℕ) (u : Point (n+1)) : Point n :=
  (fun i ↦ u.1 i.succ, fun i ↦ u.2.1 i.succ, rhs (zeroJet (n+1) u), 0)

def velocity : (n : ℕ) → Point n → ℝ³
  | 0 => fun u ↦
    √(radicand u) • u.2.1 0 0 + (chartNormal (controls u) u.2.2.1).1 • u.2.1 0 1 +
      (chartNormal (controls u) u.2.2.1).2 • u.2.1 0 2
  | n+1 => fun u ↦ fderiv ℝ (velocity n) (restrict n u) (direction n u)

theorem restrict_smooth (n : ℕ) : ContDiff ℝ ∞ (restrict n) := by
  unfold restrict
  have h₁ : ContDiff ℝ ∞ (fun u : Point (n+1) ↦ fun i : Fin (n+2) ↦ u.1 i.castSucc) :=
    contDiff_pi.mpr fun i ↦ (contDiff_apply ℝ _ i.castSucc).comp contDiff_fst
  have h₂ : ContDiff ℝ ∞ (fun u : Point (n+1) ↦ fun i : Fin (n+2) ↦ u.2.1 i.castSucc) :=
    contDiff_pi.mpr fun i ↦ (contDiff_apply ℝ _ i.castSucc).comp contDiff_snd.fst
  exact h₁.prodMk (h₂.prodMk contDiff_snd.snd)

theorem truncate_smooth : ContDiff ℝ ∞ truncate := by
  let i₉ := Fin.castLE (by decide : 4 ≤ 9)
  let i₁₁ := Fin.castLE (by decide : 4 ≤ 11)
  let j₆ := Fin.castLE (by decide : 3 ≤ 6)
  have h₁ : ContDiff ℝ ∞ (fun u : InputJet × (ℝ × ℝ) ↦ fun i ↦ u.1.1.1 (i₉ i)) :=
    contDiff_pi.mpr fun i ↦ (contDiff_apply ℝ _ (i₉ i)).comp contDiff_fst.fst.fst
  have h₂ : ContDiff ℝ ∞ (fun u : InputJet × (ℝ × ℝ) ↦ fun i j ↦ u.1.2.1 (i₁₁ i) (j₆ j)) :=
    contDiff_pi.mpr fun i ↦ contDiff_pi.mpr fun j ↦
      (contDiff_apply_apply ℝ (i₁₁ i) (j₆ j)).comp contDiff_fst.snd.fst
  exact h₁.prodMk (h₂.prodMk contDiff_snd)

theorem controls_smooth : ContDiff ℝ ∞ controls := by
  let e := (WithLp.linearEquiv 2 ℝ (Fin 8 → ℝ)).symm.toContinuousLinearEquiv
  apply e.contDiff.comp
  apply contDiff_pi.mpr
  intro i
  have hf (i j) : ContDiff ℝ ∞ (fun u : Point 0 ↦ u.1 i j) :=
    (EuclideanSpace.proj j : ℝ² →L[ℝ] ℝ).contDiff.comp ((contDiff_apply ℝ _ i).comp contDiff_fst)
  have hc (i j) : ContDiff ℝ ∞ (fun u : Point 0 ↦ u.2.1 i j) :=
    (contDiff_apply_apply ℝ i j).comp contDiff_snd.fst
  fin_cases i
  · exact hf 0 0
  · exact hf 0 1
  · exact hf 1 0
  · exact hf 1 1
  · exact contDiff_const
  · exact (hc 1 0).inner ℝ (hc 0 1)
  · exact (hc 1 0).inner ℝ (hc 0 2)
  · exact (hc 1 1).inner ℝ (hc 0 2)


theorem chartNormal_smooth : ContDiff ℝ ∞ (fun p : ChartJet × ℝ ↦ chartNormal p.1 p.2) := by
  unfold chartNormal
  have hc (i : Fin 8) : ContDiff ℝ ∞ (fun p : ChartJet × ℝ ↦ p.1 i) :=
    (ChartPoint.coord_smooth i).comp contDiff_fst
  exact (((hc 2).sub ((hc 7).mul (hc 1))).add ((hc 5).mul contDiff_snd)).prodMk
    (((hc 3).add ((hc 7).mul (hc 0))).add ((hc 6).mul contDiff_snd))

private theorem normal_smooth : ContDiff ℝ ∞ (fun u : Point 0 ↦ chartNormal (controls u) u.2.2.1) :=
  chartNormal_smooth.comp (controls_smooth.prodMk contDiff_snd.snd.fst)

theorem radicand_smooth : ContDiff ℝ ∞ radicand :=
  ((contDiff_snd.snd.snd.pow 2).sub (normal_smooth.fst.pow 2)).sub (normal_smooth.snd.pow 2)

theorem domain_open : ∀ n : ℕ, IsOpen (domain n)
  | 0 => isOpen_lt continuous_const radicand_smooth.continuous
  | n+1 => (domain_open n).preimage (restrict_smooth n).continuous

theorem zeroJet_smooth : ∀ n : ℕ, ContDiff ℝ ∞ (zeroJet n)
  | 0 => contDiff_id
  | n+1 => (zeroJet_smooth n).comp (restrict_smooth n)

theorem zeroJet_maps : ∀ n : ℕ, MapsTo (zeroJet n) (domain n) (domain 0)
  | 0 => mapsTo_id _
  | n+1 => fun _ h ↦ zeroJet_maps n h

theorem rhs_smooth : ContDiffOn ℝ ∞ rhs (domain 0) := by
  have hc (i : Fin 8) := (ChartPoint.coord_smooth i).comp controls_smooth
  change ContDiffOn ℝ ∞
    (fun p ↦ controls p 5 * controls p 0 + controls p 6 * controls p 1 - 1 + √(radicand p)) _
  exact ((((hc 5).mul (hc 0)).add ((hc 6).mul (hc 1))).sub contDiff_const).contDiffOn.add
    (radicand_smooth.contDiffOn.sqrt fun _ hp ↦ (show 0 < radicand _ from hp).ne')

theorem direction_smooth (n : ℕ) : ContDiffOn ℝ ∞ (direction n) (domain (n+1)) := by
  unfold direction
  have h₁ : ContDiff ℝ ∞ (fun u : Point (n+1) ↦ fun i : Fin (n+2) ↦ u.1 i.succ) :=
    contDiff_pi.mpr fun i ↦ (contDiff_apply ℝ _ i.succ).comp contDiff_fst
  have h₂ : ContDiff ℝ ∞ (fun u : Point (n+1) ↦ fun i : Fin (n+2) ↦ u.2.1 i.succ) :=
    contDiff_pi.mpr fun i ↦ (contDiff_apply ℝ _ i.succ).comp contDiff_snd.fst
  exact h₁.contDiffOn.prodMk (h₂.contDiffOn.prodMk
    ((rhs_smooth.comp (zeroJet_smooth _).contDiffOn (zeroJet_maps _)).prodMk contDiffOn_const))

theorem velocity_smooth : ∀ n : ℕ, ContDiffOn ℝ ∞ (velocity n) (domain n)
  | 0 => by
    have hc (i : Fin 3) : ContDiff ℝ ∞ (fun u : Point 0 ↦ u.2.1 0 i) :=
      (contDiff_apply_apply ℝ (0 : Fin 2) i).comp contDiff_snd.fst
    exact (((radicand_smooth.contDiffOn.sqrt fun _ hp ↦ (show 0 < radicand _ from hp).ne').smul
      (hc 0).contDiffOn).add (normal_smooth.fst.contDiffOn.smul (hc 1).contDiffOn)).add
      (normal_smooth.snd.contDiffOn.smul (hc 2).contDiffOn)
  | n+1 =>
    ((velocity_smooth n).fderiv_of_isOpen (domain_open n) (by simp) |>.comp
      (restrict_smooth n).contDiffOn (mapsTo_preimage _ _)).clm_apply (direction_smooth n)

def actual (n : ℕ) (b : Background) (f : ℝ → ℝ²) (g : ℝ → ℝ) (lam : ℝ) (s : ℝ) : Point n :=
  (fun i ↦ iteratedDeriv i f s,
    fun i ↦ ![iteratedDeriv i (deriv b.c) s, iteratedDeriv i b.e₁ s, iteratedDeriv i b.e₂ s], g s,lam)

theorem restrict_actual (n : ℕ) (b : Background) (f : ℝ → ℝ²) (g : ℝ → ℝ) (lam s : ℝ) :
    restrict n (actual (n+1) b f g lam s) = actual n b f g lam s := rfl

theorem zeroJet_actual (n : ℕ) (b : Background) (f : ℝ → ℝ²) (g : ℝ → ℝ) (lam s : ℝ) :
    zeroJet n (actual n b f g lam s) = actual 0 b f g lam s := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change zeroJet n (restrict n (actual (n+1) b f g lam s)) = _
    rw [restrict_actual, ih]

theorem actual_domain (n : ℕ) {b : Background} {f : ℝ → ℝ²} {g : ℝ → ℝ} {lam s : ℝ}
    (h : actual 0 b f g lam s ∈ domain 0) : actual n b f g lam s ∈ domain n := by
  induction n with
  | zero => exact h
  | succ n ih => change restrict n (actual (n+1) b f g lam s) ∈ domain n
                 rw [restrict_actual]
                 exact ih

theorem truncate_actual (b : Background) (f : ℝ → ℝ²) (g : ℝ → ℝ) (β lam δ C s : ℝ) :
    truncate ((stateJet f β s, backgroundJet b δ C s),g s,lam) = actual 2 b f g lam s := by
  refine Prod.ext ?_ (Prod.ext ?_ rfl)
  · rfl
  · ext i j : 2
    fin_cases j <;> rfl

theorem controls_actual (b : Background) (f : ℝ → ℝ²) (g : ℝ → ℝ) (lam s : ℝ) :
    controls (actual 0 b f g lam s) = bgChartData b f 0 s := by
  simp only [controls,actual,bgChartData,Matrix.cons_val_zero,
    Fin.val_zero,Fin.val_one,iteratedDeriv_zero,iteratedDeriv_one,frameConnection]
  rfl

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

theorem rhs_actual (b : Background) (f : ℝ → ℝ²) (g : ℝ → ℝ) (β lam s : ℝ) :
    rhs (actual 0 b f g lam s) = chartSpeedRhs (bgChartData b f β s) (g s) lam := by
  unfold rhs
  rw [controls_actual]
  change chartSpeedRhs (bgChartData b f 0 s) (g s) lam = _
  have h := bgChartData_congr b f β s
  unfold chartSpeedRhs
  rw [chartNormal_congr h,h 0 (by decide),h 1 (by decide),h 5 (by decide),h 6 (by decide)]

theorem actual_hasDeriv {L 𝔞 : ℝ} {b : Background} (hb : b.IsSmooth L 𝔞)
    {f : ℝ → ℝ²} (hf : ContDiff ℝ ∞ f) {g : ℝ → ℝ} {lam s : ℝ}
    (hg : HasDerivAt g (rhs (actual 0 b f g lam s)) s) (n : ℕ) :
    HasDerivAt (actual n b f g lam) (direction n (actual (n+1) b f g lam s)) s := by
  have hd {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      {p : ℝ → E} (hp : ContDiff ℝ ∞ p) (k : ℕ) :
      HasDerivAt (iteratedDeriv k p) (iteratedDeriv (k+1) p s) s := by
    rw [iteratedDeriv_succ]
    exact ((iterated_smooth hp k).differentiable (by simp) s).hasDerivAt
  have ha (i : Fin (n+2)) : HasDerivAt (iteratedDeriv i f) (iteratedDeriv i.succ f s) s :=
    hd (E := ℝ²) hf i
  have hb' (i : Fin (n+2)) : HasDerivAt
      (fun r ↦ ![iteratedDeriv i (deriv b.c) r,iteratedDeriv i b.e₁ r,iteratedDeriv i b.e₂ r])
      ![iteratedDeriv i.succ (deriv b.c) s,iteratedDeriv i.succ b.e₁ s,iteratedDeriv i.succ b.e₂ s] s := by
    apply hasDerivAt_pi.mpr
    intro j
    fin_cases j
    · exact hd (hb.loop.framed.smooth.deriv' (n := ∞)) i
    · exact hd hb.loop.framed.smooth_fst i
    · exact hd hb.loop.framed.smooth_snd i
  have he := (hasDerivAt_pi.mpr ha).prodMk
    ((hasDerivAt_pi.mpr hb').prodMk (hg.prodMk (hasDerivAt_const s lam)))
  rw [direction,zeroJet_actual]
  exact he

theorem velocity_actual {L 𝔞 : ℝ} {b : Background} (hb : b.IsSmooth L 𝔞)
    {f : ℝ → ℝ²} (hf : ContDiff ℝ ∞ f) {g : ℝ → ℝ} {lam : ℝ}
    (hg : ∀ s, HasDerivAt g (rhs (actual 0 b f g lam s)) s)
    (hdom : ∀ s, actual 0 b f g lam s ∈ domain 0) :
    ∀ n s, velocity n (actual n b f g lam s) = iteratedDeriv (n+1) (b.graph f g) s := by
  intro n
  induction n with
  | zero =>
    intro s
    rw [iteratedDeriv_one, graph_velocity hb (hf.differentiable (by simp) s) (hg s) (β := 0)]
    have he : tangentCoeff (bgChartData b f 0 s) (rhs (actual 0 b f g lam s)) =
        √(radicand (actual 0 b f g lam s)) := by
      unfold tangentCoeff rhs radicand
      rw [controls_actual]
      simp only [chartSpeedRhs,actual]
      ring
    rw [he]
    change √(radicand _) • deriv b.c s + (chartNormal (controls _) (g s)).1 • b.e₁ s +
      (chartNormal (controls _) (g s)).2 • b.e₂ s = _
    rw [controls_actual]
  | succ n ih =>
    intro s
    change fderiv ℝ (velocity n) (restrict n (actual (n+1) b f g lam s))
      (direction n (actual (n+1) b f g lam s)) = _
    rw [restrict_actual,iteratedDeriv_succ,← funext ih]
    symm
    have hh : ContDiffAt ℝ ∞ (velocity n) (actual n b f g lam s) :=
      (velocity_smooth n).contDiffAt ((domain_open n).mem_nhds (actual_domain n (hdom s)))
    have hv := hh.differentiableAt (by simp)
    exact (hv.hasFDerivAt.comp_hasDerivAt s (actual_hasDeriv hb hf (hg s) n)).deriv

def velocityJet (u : Point 2) : FieldJet :=
  WithLp.toLp 2 fun p ↦ (![velocity 0 (restrict 0 (restrict 1 u)),velocity 1 (restrict 1 u),velocity 2 u] :
    Fin 3 → ℝ³) p.1 p.2

theorem velocityJet_smooth : ContDiffOn ℝ ∞ velocityJet (domain 2) := by
  let e := (WithLp.linearEquiv 2 ℝ ((Fin 3 × Fin 3) → ℝ)).symm.toContinuousLinearEquiv
  apply e.contDiff.comp_contDiffOn
  apply contDiffOn_pi.mpr
  rintro ⟨i,j⟩
  fin_cases i
  · exact (EuclideanSpace.proj j : ℝ³ →L[ℝ] ℝ).contDiff.comp_contDiffOn
      (((velocity_smooth 0).comp (restrict_smooth 0).contDiffOn (mapsTo_preimage _ _)).comp
        (restrict_smooth 1).contDiffOn (mapsTo_preimage _ _))
  · exact (EuclideanSpace.proj j : ℝ³ →L[ℝ] ℝ).contDiff.comp_contDiffOn
      ((velocity_smooth 1).comp (restrict_smooth 1).contDiffOn (mapsTo_preimage _ _))
  · exact (EuclideanSpace.proj j : ℝ³ →L[ℝ] ℝ).contDiff.comp_contDiffOn (velocity_smooth 2)

theorem velocityJet_actual {L 𝔞 : ℝ} {b : Background} (hb : b.IsSmooth L 𝔞)
    {f : ℝ → ℝ²} (hf : ContDiff ℝ ∞ f) {g : ℝ → ℝ} {lam : ℝ}
    (hg : ∀ s, HasDerivAt g (rhs (actual 0 b f g lam s)) s)
    (hdom : ∀ s, actual 0 b f g lam s ∈ domain 0) (s : ℝ) :
    velocityJet (actual 2 b f g lam s) = fieldJet (b.graph f g) s := by
  ext ⟨i,j⟩
  unfold velocityJet fieldJet
  fin_cases i
  · exact congrArg (fun v : ℝ³ ↦ v j) (velocity_actual hb hf hg hdom 0 s)
  · exact congrArg (fun v : ℝ³ ↦ v j) (velocity_actual hb hf hg hdom 1 s)
  · exact congrArg (fun v : ℝ³ ↦ v j) (velocity_actual hb hf hg hdom 2 s)

end GPFilament.FieldPoint

end
