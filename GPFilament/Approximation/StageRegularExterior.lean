/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.StageRegularSlab
import GPFilament.Approximation.FarSourceAnalytic
import GPFilament.Approximation.FarResidualPhase
import GPFilament.Approximation.CutSource

/-! # The exterior carrier and its square-integrable residual -/

@[expose] public noncomputable section

open Set MeasureTheory Function Filter ContinuousLinearMap InnerProductSpace
open scoped ContDiff Laplacian InnerProductSpace Topology

namespace GPFilament.StageRegular

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "e" => fun j : Fin 3 ↦ (EuclideanSpace.single j 1 : ℝ³)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {W : Set ℝ³} {T : ℝ}

theorem Square.zero : Square W T (0 : Point → E) := by
  refine ⟨contDiffOn_const,fun n ↦ ⟨0,fun t ht ↦ ⟨0,?_⟩⟩⟩
  simp [iteratedFDerivWithin_zero]

theorem Square.sum {ι : Type} (hW : MeasurableSet W) (hu : UniqueDiffOn ℝ (domain W T))
    (s : Finset ι) {f : ι → Point → E} (hf : ∀ i ∈ s, Square W T (f i)) :
    Square W T (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (Square.zero (W := W) (T := T) (E := E))
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self _ _)).add hW hu (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

theorem Bounded.sum {ι : Type} (hu : UniqueDiffOn ℝ (domain W T))
    (s : Finset ι) {f : ι → Point → E} (hf : ∀ i ∈ s, Bounded W T (f i)) :
    Bounded W T (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact (Bounded.const (W := W) (T := T) (0 : E)).congr (fun _ _ ↦ rfl)
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self _ _)).add hu (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

theorem Bounded.scale (hu : UniqueDiffOn ℝ (domain W T)) {f : Point → E} (hf : Bounded W T f)
    (r : ℝ) : Bounded W T (fun q ↦ r • f q) :=
  hf.clm hu (r • ContinuousLinearMap.id ℝ E)

theorem Square.scale (hu : UniqueDiffOn ℝ (domain W T)) {f : Point → E} (hf : Square W T f)
    (r : ℝ) : Square W T (fun q ↦ r • f q) :=
  hf.clm hu (r • ContinuousLinearMap.id ℝ E)

theorem potential_regular (hu : UniqueDiffOn ℝ (domain W T)) {β : Point → ℝ}
    (hβ : Bounded W T β) (hβ₂ : Square W T β) :
    Square W T (fun q ↦ 1 - Real.exp (-2*β q)) := by
  have H := Square.bilinear hu (ContinuousLinearMap.mul ℝ ℝ)
    (hβ.comp hu FarSource.dividedFirst_smooth) hβ₂
  exact (H.scale hu (-1)).congr fun q _ ↦ by
    change 1 - Real.exp (-2*β q) = (-1)*((FarSource.dividedFirst (β q))*(β q))
    rw [mul_comm (FarSource.dividedFirst _),← FarSource.ampFirst_eq]
    unfold FarSource.ampFirst FarSource.ampExp
    ring

theorem exp_direction (hu : UniqueDiffOn ℝ (domain W T)) {P : Point → ℂ}
    (hP : ContDiffOn ℝ ∞ P (domain W T)) {q : Point} (hq : q ∈ domain W T) (v : Point) :
    direction W T v (Complex.exp ∘ P) q = Complex.exp (P q) * direction W T v P q := by
  have h := ((hP q hq).differentiableWithinAt (by simp)).hasFDerivWithinAt.cexp
  exact DFunLike.congr_fun (h.fderivWithin (hu q hq)) v

theorem spatial_laplacian (hW : IsOpen W) (hT : 0 < T) {P : Point → ℂ}
    (hP : ContDiffOn ℝ ∞ P (domain W T)) {q : Point} (hq : q ∈ domain W T) :
    (Δ (fun y ↦ P (y,q.2))) q.1 =
      ∑ j : Fin 3, direction W T (spaceDir j) (direction W T (spaceDir j) P) q := by
  let f (y : ℝ³) := P (y,q.2)
  have hc : ContDiffOn ℝ ∞ f W := hP.comp
    (contDiff_id.prodMk contDiff_const).contDiffOn (fun _ hx ↦ ⟨hx,hq.2⟩)
  have hcd : ContDiffAt ℝ ∞ f q.1 := (hc q.1 hq.1).contDiffAt (hW.mem_nhds hq.1)
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis _ (EuclideanSpace.basisFun (Fin 3) ℝ)]
  apply Finset.sum_congr rfl
  intro j _
  rw [EuclideanSpace.basisFun_apply,iteratedFDeriv_two_apply]
  have H := ((ContinuousLinearMap.apply ℝ ℂ (e j)).hasFDerivAt.comp q.1
    ((hcd.fderiv_right (m := 1) (by simp)).differentiableAt (by simp)).hasFDerivAt).fderiv
  have he : (fun y ↦ fderiv ℝ f y (e j)) =ᶠ[𝓝 q.1]
      (fun y ↦ direction W T (spaceDir j) P (y,q.2)) := by
    filter_upwards [hW.mem_nhds hq.1] with y hy
    exact (space_direction hW (p := (y,q.2)) ⟨hy,hq.2⟩ hP j).symm
  have hD : ContDiffOn ℝ ∞ (direction W T (spaceDir j) P) (domain W T) :=
    (ContinuousLinearMap.apply ℝ ℂ (spaceDir j)).contDiff.comp_contDiffOn
      (hP.fderivWithin (unique hW hT) (by simp))
  change fderiv ℝ (fderiv ℝ f) q.1 (e j) (e j) =
    direction W T (spaceDir j) (direction W T (spaceDir j) P) q
  rw [space_direction hW hq hD j,← he.fderiv_eq (𝕜 := ℝ)]
  exact (DFunLike.congr_fun H (e j)).symm

theorem lap_exp (hW : IsOpen W) (hT : 0 < T) {P : Point → ℂ}
    (hP : ContDiffOn ℝ ∞ P (domain W T)) {q : Point} (hq : q ∈ domain W T) :
    (Δ (fun y ↦ Complex.exp (P (y,q.2)))) q.1 =
      Complex.exp (P q) * ∑ j : Fin 3,
        (direction W T (spaceDir j) (direction W T (spaceDir j) P) q +
          direction W T (spaceDir j) P q ^ 2) := by
  let f : Point → ℂ := Complex.exp ∘ P
  have hf : ContDiffOn ℝ ∞ f (domain W T) := hP.cexp
  have hu := unique hW hT
  change (Δ (fun y ↦ f (y,q.2))) q.1 = f q * _
  rw [spatial_laplacian hW hT hf hq,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  let D : (Point → ℂ) → Point → ℂ := direction W T (spaceDir j)
  have hD : ContDiffOn ℝ ∞ (D P) (domain W T) :=
    (ContinuousLinearMap.apply ℝ ℂ (spaceDir j)).contDiff.comp_contDiffOn
      (hP.fderivWithin hu (by simp))
  have he : EqOn (D f) (f * D P) (domain W T) := fun r hr ↦ exp_direction hu hP hr _
  have H := (((hf q hq).differentiableWithinAt (by simp)).hasFDerivWithinAt.mul
    ((hD q hq).differentiableWithinAt (by simp)).hasFDerivWithinAt).fderivWithin (hu q hq)
  change fderivWithin ℝ (D f) (domain W T) q (spaceDir j) = f q * (D (D P) q + D P q^2)
  rw [fderivWithin_congr he (he hq),H]
  have H' := exp_direction hu hP hq (spaceDir j)
  change D f q = f q * D P q at H'
  change f q * D (D P) q + D P q * D f q = _
  rw [H']
  ring

def lapExponent (W : Set ℝ³) (T : ℝ) (P : Point → ℂ) (q : Point) : ℂ :=
  ∑ j : Fin 3, (direction W T (spaceDir j) (direction W T (spaceDir j) P) q +
    direction W T (spaceDir j) P q ^ 2)

def quotientModel (W : Set ℝ³) (ε T : ℝ) (P : Point → ℂ) (V : Point → ℝ) (q : Point) : ℂ :=
  (√2*ε) • direction W T timeDir P q + (-Complex.I) * (ε^2 • lapExponent W T P q + (V q : ℂ))

theorem quotient_regular (hW : IsOpen W) (hT : 0 < T) (ε : ℝ) {P : Point → ℂ} {V : Point → ℝ}
    (hP : Bounded W T P) (hgrad : ∀ j, Square W T (direction W T (spaceDir j) P))
    (hrate : Square W T (direction W T timeDir P)) (hV : Square W T V) :
    Square W T (quotientModel W ε T P V) := by
  have hu := unique hW hT
  let J (j : Fin 3) : Point → ℂ := direction W T (spaceDir j) (direction W T (spaceDir j) P) +
    (fun q ↦ direction W T (spaceDir j) P q ^ 2)
  have hJ (j : Fin 3) : Square W T (J j) := by
    refine (hgrad j |>.dir hu _).add hW.measurableSet hu ?_
    simpa only [pow_two,ContinuousLinearMap.mul_apply'] using Square.bilinear hu (ContinuousLinearMap.mul ℝ ℂ)
      (hP.dir hu (spaceDir j)) (hgrad j)
  have hL : Square W T (lapExponent W T P) :=
    (Square.sum hW.measurableSet hu Finset.univ (fun j _ ↦ hJ j)).congr (by
      intro q _
      simp only [lapExponent,J,Finset.sum_apply,Pi.add_apply])
  exact (hrate.scale hu (√2*ε)).add hW.measurableSet hu
    (((hL.scale hu (ε^2)).add hW.measurableSet hu (hV.clm hu Complex.ofRealCLM)).clm hu
      (ContinuousLinearMap.mul ℝ ℂ (-Complex.I)))

theorem quotient_bounded (hu : UniqueDiffOn ℝ (domain W T)) (ε : ℝ)
    {P : Point → ℂ} {V : Point → ℝ} (hP : Bounded W T P) (hV : Bounded W T V) :
    Bounded W T (quotientModel W ε T P V) := by
  let J (j : Fin 3) : Point → ℂ := direction W T (spaceDir j) (direction W T (spaceDir j) P) +
    (fun q ↦ direction W T (spaceDir j) P q ^ 2)
  have hJ (j : Fin 3) : Bounded W T (J j) := by
    refine ((hP.dir hu _).dir hu _).add hu ?_
    simpa only [pow_two,ContinuousLinearMap.mul_apply'] using (hP.dir hu (spaceDir j)).bilinear
      (B := ContinuousLinearMap.mul ℝ ℂ) hu (hP.dir hu (spaceDir j))
  have hL : Bounded W T (lapExponent W T P) :=
    (Bounded.sum hu Finset.univ (fun j _ ↦ hJ j)).congr (by
      intro q _
      simp only [lapExponent,J,Finset.sum_apply,Pi.add_apply])
  exact ((hP.dir hu timeDir).scale hu (√2*ε)).add hu
    (((hL.scale hu (ε^2)).add hu (hV.clm hu Complex.ofRealCLM)).clm hu
      (ContinuousLinearMap.mul ℝ ℂ (-Complex.I)))

def fast {E : Type} (c : ℝ) (f : ℝ³ → ℝ → E) (q : Point) : E :=
  f q.1 (c*q.2)

theorem fast_smooth {c : ℝ} (hc : 0 < c) {f : ℝ³ → ℝ → E}
    (hf : ContDiffOn ℝ ∞ (uncurry f) (domain univ (c*T))) :
    ContDiffOn ℝ ∞ (fast c f) (domain univ T) := by
  let J (p : Point) := (p.1,c*p.2)
  have hJ : ContDiff ℝ ∞ J := contDiff_fst.prodMk (contDiff_const.mul contDiff_snd)
  have hm : MapsTo J (domain univ T) (domain univ (c*T)) :=
    fun _ h ↦ ⟨mem_univ _,FarResidual.mul_mem hc h.2⟩
  exact hf.comp hJ.contDiffOn hm

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem fast_germ (hW : IsOpen W) {q : Point} (hq : q ∈ domain W T)
    {f g : Point → E} (h : EqOn f g (domain W T)) :
    f =ᶠ[𝓝[domain univ T] q] g := by
  filter_upwards [mem_nhdsWithin_of_mem_nhds ((hW.preimage continuous_fst).mem_nhds
    (show q ∈ Prod.fst ⁻¹' W from hq.1)),self_mem_nhdsWithin] with z hz ht
  exact h ⟨hz,ht.2⟩

theorem fast_residual (hW : IsOpen W) (hT : 0 < T) {ε : ℝ} (hc : 0 < FarResidual.scale ε)
    {P : Point → ℂ} (hP : ContDiffOn ℝ ∞ P (domain W T)) {U : ℝ³ → ℝ → ℂ}
    (he : EqOn (fast (FarResidual.scale ε) U) (Complex.exp ∘ P) (domain W T))
    {V : Point → ℝ} (hV : EqOn V (fun q ↦ 1 - ‖Complex.exp (P q)‖^2) (domain W T))
    {q : Point} (hq : q ∈ domain W T) :
    fast (FarResidual.scale ε) (gpResidual ε (FarResidual.scale ε*T) U) q =
      Complex.I * Complex.exp (P q) * quotientModel W ε T P V q := by
  let c := FarResidual.scale ε
  have hc' : 0 < c := hc
  have hτ : q.2 ∈ Icc 0 T := hq.2
  have ht := FarResidual.mul_mem hc' hτ
  have hdiv (t : ℝ) : c*t/c = t := mul_div_cancel_left₀ t hc'.ne'
  let u (x : ℝ³) (t : ℝ) := Complex.exp (P (x,t))
  have hU : uncurry U =ᶠ[𝓝[domain univ (c*T)] (q.1,c*q.2)]
      uncurry (FarResidual.rescale c u) := by
    have H := FarResidual.rescale_germ (x := q.1) (τ := q.2) hc'
      (f := Function.curry (fast c U)) (g := u) (fast_germ hW hq he)
    have hEq : uncurry (FarResidual.rescale c (Function.curry (fast c U))) = uncurry U := by
      funext p
      change U p.1 (c*(p.2/c)) = U p.1 p.2
      rw [← mul_div_assoc, hdiv]
    rwa [hEq] at H
  have hLap : (Δ (U · (c*q.2))) q.1 = Complex.exp (P q)*lapExponent W T P q := by
    rw [(laplacian_congr_nhds (FarResidual.germs ht hU).1).eq_of_nhds]
    change (Δ (fun x ↦ Complex.exp (P (x,c*q.2/c)))) q.1 = _
    rw [hdiv]
    exact lap_exp hW hT hP hq
  have hd : derivWithin (U q.1) (Icc 0 (c*T)) (c*q.2) =
      c⁻¹ • (Complex.exp (P q) * direction W T timeDir P q) := by
    have hm : MapsTo (fun r : ℝ ↦ (q.1,r)) (Icc 0 T) (domain W T) :=
      fun _ hr ↦ ⟨hq.1,hr⟩
    have hUs : ContDiffOn ℝ ∞ (u q.1) (Icc 0 T) :=
      hP.cexp.comp (contDiff_const.prodMk contDiff_id).contDiffOn hm
    have hd' := (hUs q.2 hτ).differentiableWithinAt (by simp)
    rw [((FarResidual.germs ht hU).2).derivWithin_eq_of_mem ht]
    change derivWithin (fun t ↦ u q.1 (t/c)) (Icc 0 (c*T)) (c*q.2) = _
    rw [FarResidual.rescale_deriv hc' hT hτ hd']
    have hUdt : derivWithin (u q.1) (Icc 0 T) q.2 = direction W T timeDir (Complex.exp ∘ P) q :=
      (time_direction hT hq (show ContDiffOn ℝ ∞ (Complex.exp ∘ P) (domain W T) from hP.cexp)).symm
    rw [hUdt,exp_direction (unique hW hT) hP hq]
  change gpResidual ε (c*T) U q.1 (c*q.2) = _
  rw [gpResidual,hd,hLap,show U q.1 (c*q.2) = Complex.exp (P q) from he hq,
    ← show V q = 1 - ‖Complex.exp (P q)‖^2 from hV hq,← FarResidual.scale_coeff ε]
  change (√2*ε*c) • (Complex.I * c⁻¹ • (Complex.exp (P q) * direction W T timeDir P q)) +
    ε^2 • (Complex.exp (P q) * lapExponent W T P q) + V q • Complex.exp (P q) = _
  unfold quotientModel
  simp only [Complex.real_smul,Complex.ofReal_mul,Complex.ofReal_inv]
  have hcc : (c : ℂ) * (c : ℂ)⁻¹ = 1 := mul_inv_cancel₀ (by exact_mod_cast hc'.ne')
  -- Cancel the time scale and the two factors of the imaginary unit.
  linear_combination
    ((√2:ℝ) : ℂ) * (ε : ℂ) * Complex.I * Complex.exp (P q) * direction W T timeDir P q * hcc +
      Complex.exp (P q) * (((ε^2 : ℝ) : ℂ) * lapExponent W T P q + (V q : ℂ)) * Complex.I_mul_I

end GPFilament.StageRegular
