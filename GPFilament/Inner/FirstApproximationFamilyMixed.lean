/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Inner.FirstApproximationFamilyDirection
public import GPFilament.Approximation.StageResidualFamilyJets
public import GPFilament.Inner.FirstApproximationGlobal
public import GPFilament.Basic.Equation
import GPFilament.Approximation.StageRegularExterior
import GPFilament.Approximation.MotionTaylorRemainder
import GPFilament.Approximation.CycleFamilySmooth
import GPFilament.Approximation.SlowSourceTime
import GPFilament.Conclusion.TerminalFieldJets

/-! # The global residual estimate across the vortex zero -/

@[expose] public noncomputable section

open Set Function ComplexConjugate ContinuousLinearMap InnerProductSpace
open scoped ContDiff Laplacian

namespace GPFilament.FirstApproximationFamily

open PhaseKernel StageRegular MotionTaylor
open FirstApproximation (differential)

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
local notation "SpaceTime" => ℝ³ × ℝ
local notation "Q" => ℝ³ × (ℝ × P)

private theorem jet_scale {S : Set Q} {f : Q → ℂ} {n : ℕ} {B : ℝ} (h : JetBound n S f B)
    (hu : UniqueDiffOn ℝ S) (a : ℂ) : JetBound n S (fun p ↦ a*f p) (‖a‖*B) := by
  refine ⟨by positivity [h.nonneg],h.smooth.const_smul a,?_⟩
  intro k hk p hp
  change ‖iteratedFDerivWithin ℝ k (a • f) S p‖ ≤ _
  rw [iteratedFDerivWithin_const_smul_apply ((h.smooth p hp).of_le (by simp)) hu hp,norm_smul]
  exact mul_le_mul_of_nonneg_left (h.bound k hk p hp) (norm_nonneg _)

private theorem jet_product {S : Set Q} {f g : Q → ℂ} {n : ℕ} {A B : ℝ}
    (hu : UniqueDiffOn ℝ S) (hf : JetBound n S f A) (hg : JetBound n S g B) :
    JetBound n S (f*g) ((2:ℝ)^n*A*B) := by
  have H := hf.bilinear (ContinuousLinearMap.mul ℝ ℂ) hg hu
  refine H.mono ?_
  have h : ‖ContinuousLinearMap.mul ℝ ℂ‖ ≤ 1 :=
    opNorm_le_bound _ zero_le_one fun z ↦ by
      rw [one_mul]
      exact opNorm_le_bound _ (norm_nonneg _) (fun w ↦ le_of_eq (norm_mul z w))
  simpa only [one_mul] using mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h (by positivity)) hf.nonneg) hg.nonneg

private theorem jet_conj {S : Set Q} {f : Q → ℂ} {n : ℕ} {B : ℝ}
    (hu : UniqueDiffOn ℝ S) (h : JetBound n S f B) :
    JetBound n S (fun p ↦ conj (f p)) B := by
  exact ((h.clm (Complex.conjCLE : ℂ →L[ℝ] ℂ) hu).mono
    (by rw [Complex.conjCLE_norm,one_mul])).congr (fun _ _ ↦ rfl)

private theorem residual_add_difference {ε T : ℝ} (_hT : 0 < T)
    {u q : ℝ³ → ℝ → ℂ} (hu : ContDiffOn ℝ ∞ (uncurry u) (domain univ T))
    (hq : ContDiffOn ℝ ∞ (uncurry q) (domain univ T)) (p : SpaceTime) (hp : p ∈ domain univ T) :
    gpResidual ε T (u+q) p.1 p.2 = gpResidual ε T u p.1 p.2 + differential ε T q p +
      (q p.1 p.2 - (q p.1 p.2 * (u+q) p.1 p.2 * conj ((u+q) p.1 p.2) +
        u p.1 p.2 * q p.1 p.2 * conj ((u+q) p.1 p.2) +
        u p.1 p.2 * u p.1 p.2 * conj (q p.1 p.2))) := by
  have hs {f : ℝ³ → ℝ → ℂ} (hf : ContDiffOn ℝ ∞ (uncurry f) (domain univ T)) :
      ContDiff ℝ ∞ (f · p.2) := contDiffOn_univ.mp
    (hf.comp (contDiff_id.prodMk contDiff_const).contDiffOn (fun _ hx ↦ ⟨hx,hp.2⟩))
  have ht {f : ℝ³ → ℝ → ℂ} (hf : ContDiffOn ℝ ∞ (uncurry f) (domain univ T)) :
      DifferentiableWithinAt ℝ (f p.1) (Icc 0 T) p.2 :=
    (((hf.comp (contDiff_const.prodMk contDiff_id).contDiffOn
      (fun _ hx ↦ ⟨mem_univ _,hx⟩)) p.2 hp.2).differentiableWithinAt (by simp))
  unfold gpResidual differential
  rw [show (u+q) p.1 = u p.1+q p.1 from rfl,derivWithin_add (ht hu) (ht hq),
    show (fun x ↦ (u+q) x p.2) = (u · p.2)+(q · p.2) from rfl,
    (((hs hu).contDiffAt.of_le (by simp)) : ContDiffAt ℝ 2 (u · p.2) p.1).laplacian_add
      ((hs hq).contDiffAt.of_le (by simp))]
  simp only [Pi.add_apply, Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_one,
    ← Complex.mul_conj, Complex.sq_norm, map_add]
  ring

open CycleFamily

abbrev PhysicalJet (V : Set P) (ε T : ℝ) (n : ℕ) (f : Q → ℂ) (B : ℝ) : Prop :=
  JetBound n (scaledDomain V T ε) (f ∘ physicalScale ε) B

theorem physicalScale_maps {V : Set P} {ε T : ℝ} (hε : 0 < ε) :
    MapsTo (physicalScale ε) (scaledDomain V T ε) (univ ×ˢ (Icc 0 T ×ˢ V)) :=
  fun _ hz ↦ ⟨mem_univ _,scaleTime_mem hε hz.2⟩

private def physicalInverse (ε : ℝ) : Q →L[ℝ] Q := physicalScale ε⁻¹

private theorem scale_inverse {ε : ℝ} (hε : 0 < ε) (z : Q) :
    physicalScale ε (physicalInverse ε z) = z := by
  change (ε • (ε⁻¹ • z.1), ε*(ε⁻¹*z.2.1),z.2.2) = z
  rw [smul_smul,mul_inv_cancel₀ hε.ne',one_smul,← mul_assoc,mul_inv_cancel₀ hε.ne',one_mul]

private theorem inverse_maps {V : Set P} {ε T : ℝ} (hε : 0 < ε) :
    MapsTo (physicalInverse ε) (univ ×ˢ (Icc 0 T ×ˢ V)) (scaledDomain V T ε) := by
  intro z hz
  change (ε⁻¹ • z.1,ε⁻¹*z.2.1,z.2.2) ∈ (univ : Set ℝ³) ×ˢ (Icc 0 (T/ε) ×ˢ V)
  exact ⟨mem_univ _,⟨⟨mul_nonneg (inv_nonneg.mpr hε.le) hz.2.1.1,by
    simpa only [div_eq_mul_inv,mul_comm] using mul_le_mul_of_nonneg_left hz.2.1.2
      (inv_nonneg.mpr hε.le)⟩,hz.2.2⟩⟩

private theorem physical_smooth {V : Set P} {ε T : ℝ} (hε : 0 < ε) {f : Q → ℂ}
    (h : ContDiffOn ℝ ∞ (f ∘ physicalScale ε) (scaledDomain V T ε)) :
    ContDiffOn ℝ ∞ f (univ ×ˢ (Icc 0 T ×ˢ V)) :=
  (h.comp (physicalInverse (P := P) ε).contDiff.contDiffOn (inverse_maps hε)).congr (fun z _ ↦ by
    change f z = f (physicalScale ε (physicalInverse ε z))
    rw [scale_inverse hε])

private theorem scaled_direction {V : Set P} {ε T : ℝ} (hε : 0 < ε) (hT : 0 < T)
    (hu : UniqueDiffOn ℝ V) {f : Q → ℂ} {n : ℕ} {B : ℝ}
    (hf : PhysicalJet V ε T (n+1) f B) {a : Q} (ha : ‖a‖ ≤ 1) (ha' : a.2.2 = 0) :
    PhysicalJet V ε T n (fun z ↦ ε • fderivWithin ℝ f (univ ×ˢ (Icc 0 T ×ˢ V)) z a) B := by
  have hD : UniqueDiffOn ℝ (scaledDomain V T ε) := uniqueDiffOn_univ.prod ((uniqueDiffOn_Icc (div_pos hT hε)).prod hu)
  have hPhys := physical_smooth hε hf.smooth
  refine (MotionFamily.JetBound.directional hf hD ha).congr ?_
  intro z hz
  have H := (((hPhys _ (physicalScale_maps hε hz)).differentiableWithinAt (by simp)).hasFDerivWithinAt.comp z
    (physicalScale (P := P) ε).hasFDerivAt.hasFDerivWithinAt (physicalScale_maps hε)).fderivWithin (hD z hz)
  change ε • fderivWithin ℝ f _ (physicalScale ε z) a = fderivWithin ℝ (f ∘ physicalScale ε) _ z a
  rw [H]
  change ε • fderivWithin ℝ f _ (physicalScale ε z) a =
    fderivWithin ℝ f _ (physicalScale ε z) (physicalScale ε a)
  rw [show physicalScale ε a = ε • a from by
    change (ε • a.1,ε*a.2.1,a.2.2) = _
    rw [show ε • a = (ε • a.1,ε*a.2.1,ε • a.2.2) from rfl,ha',smul_zero],map_smul]

private theorem spatial_direction {V : Set P} {T : ℝ} {f : Q → ℂ} {z : Q} (hz : z ∈ univ ×ˢ (Icc 0 T ×ˢ V))
    (hf : ContDiffOn ℝ ∞ f (univ ×ˢ (Icc 0 T ×ˢ V))) (a : ℝ³) :
    fderivWithin ℝ f (univ ×ˢ (Icc 0 T ×ˢ V)) z (a,0) = fderiv ℝ (fun x ↦ f (x,z.2)) z.1 a := by
  let A : ℝ³ →ᴬ[ℝ] Q := freezeRight z.2
  have hm : MapsTo A univ (univ ×ˢ (Icc 0 T ×ˢ V)) := fun _ _ ↦ ⟨mem_univ _,hz.2⟩
  have H := ((hf z hz).differentiableWithinAt (by simp)).hasFDerivWithinAt.comp z.1
    A.hasFDerivAt.hasFDerivWithinAt hm
  rw [hasFDerivWithinAt_univ] at H
  exact (congrArg (fun D : ℝ³ →L[ℝ] ℂ ↦ D a) H.fderiv).symm

private theorem temporal_direction {V : Set P} {T : ℝ} {f : Q → ℂ} {z : Q}
    (hT : 0 < T) (hz : z ∈ univ ×ˢ (Icc 0 T ×ˢ V))
    (hf : ContDiffOn ℝ ∞ f (univ ×ˢ (Icc 0 T ×ˢ V))) :
    fderivWithin ℝ f (univ ×ˢ (Icc 0 T ×ˢ V)) z (0,1,0) =
      derivWithin (fun t ↦ f (z.1,t,z.2.2)) (Icc 0 T) z.2.1 := by
  let A (t : ℝ) : Q := (z.1,t,z.2.2)
  have hA : HasDerivWithinAt A (0,1,0) (Icc 0 T) z.2.1 :=
    ((hasDerivAt_const _ _).prodMk ((hasDerivAt_id _).prodMk (hasDerivAt_const _ _))).hasDerivWithinAt
  have H := ((hf z hz).differentiableWithinAt (by simp)).hasFDerivWithinAt.comp_hasDerivWithinAt
    z.2.1 hA (show MapsTo A (Icc 0 T) (univ ×ˢ (Icc 0 T ×ˢ V)) from fun _ ht ↦ ⟨mem_univ _,ht,hz.2.2⟩)
  exact (H.derivWithin (uniqueDiffOn_Icc hT _ hz.2.1)).symm

set_option maxHeartbeats 1300000 in
theorem differential_jet {V : Set P} {ε T G B : ℝ}
    (ho : IsOpen V) (hε : 0 < ε) (hε₁ : ε ≤ 1) (hT : 0 < T) (hlog : |Real.log ε| ≤ G)
    {n : ℕ} {u : P → ℝ³ → ℝ → ℂ}
    (hu : PhysicalJet V ε T (n+2) (fun z ↦ u z.2.2 z.1 z.2.1) B) :
    PhysicalJet V ε T n (fun z ↦ differential ε T (u z.2.2) (z.1,z.2.1)) ((G+3)*B) := by
  let f (z : Q) := u z.2.2 z.1 z.2.1
  let S := scaledDomain V T ε
  let K := (univ : Set ℝ³) ×ˢ (Icc 0 T ×ˢ V)
  have hS : UniqueDiffOn ℝ S := uniqueDiffOn_univ.prod ((uniqueDiffOn_Icc (div_pos hT hε)).prod ho.uniqueDiffOn)
  let D (a : Q) (g : Q → ℂ) := fun z ↦ ε • fderivWithin ℝ g K z a
  let e (i : Fin 3) : Q := (EuclideanSpace.single i 1,0)
  have he (i : Fin 3) : ‖e i‖ ≤ 1 := by simp [e,Prod.norm_def,EuclideanSpace.orthonormal_single.1]
  have hdt := scaled_direction hε hT ho.uniqueDiffOn
    (hu.of_le_order (by omega : n+1 ≤ n+2)) (a := (0,1,0)) (by simp [Prod.norm_def]) rfl
  have hdx (i : Fin 3) : PhysicalJet V ε T (n+1) (D (e i) f) B :=
    scaled_direction hε hT ho.uniqueDiffOn hu (he i) rfl
  have hdxx (i : Fin 3) : PhysicalJet V ε T n (D (e i) (D (e i) f)) B :=
    scaled_direction hε hT ho.uniqueDiffOn (hdx i) (he i) rfl
  have hv : ‖((ε * |Real.log ε| : ℝ) : ℂ) * Complex.I‖ ≤ G := by
    rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    exact (mul_le_of_le_one_left (abs_nonneg _) hε₁).trans hlog
  have hScale := (jet_scale hdt hS (((ε * |Real.log ε| : ℝ) : ℂ) * Complex.I)).mono
    (mul_le_mul_of_nonneg_right hv hu.nonneg)
  have hsum : JetBound n S (fun z ↦ ∑ i : Fin 3, D (e i) (D (e i) f) (physicalScale ε z)) (3*B) := by
    simpa only [Fin.sum_univ_three,show B+B+B=3*B by ring,Pi.add_apply,Function.comp_apply] using
      (((hdxx 0).add (hdxx 1) hS).add (hdxx 2) hS)
  refine ((hScale.add hsum hS).mono (by linarith)).congr ?_
  intro z hz
  let x := physicalScale ε z
  have hx := physicalScale_maps hε hz
  have hfs : ContDiffOn ℝ ∞ f K := physical_smooth hε hu.smooth
  have hSp (i : Fin 3) : ContDiffOn ℝ ∞ (D (e i) f) K := physical_smooth hε (hdx i).smooth
  have hLap (i : Fin 3) :
      D (e i) (D (e i) f) x = ε^2 • fderiv ℝ (fun y ↦ fderiv ℝ (u x.2.2 · x.2.1) y
        (EuclideanSpace.single i 1)) x.1 (EuclideanSpace.single i 1) := by
    unfold D
    rw [spatial_direction hx (hSp i)]
    have heq (y : ℝ³) : ε • fderivWithin ℝ f K (y,x.2) (e i) =
        ε • fderiv ℝ (u x.2.2 · x.2.1) y (EuclideanSpace.single i 1) :=
      congrArg (ε • ·) (spatial_direction (z := (y,x.2)) ⟨mem_univ y,hx.2⟩ hfs (EuclideanSpace.single i 1))
    change ε • fderiv ℝ (fun y ↦ ε • fderivWithin ℝ f K (y,x.2) (e i)) x.1
      (EuclideanSpace.single i 1) = _
    simp_rw [heq]
    have hs : ContDiff ℝ ∞ (fun y ↦ u x.2.2 y x.2.1) :=
      (FarResidual.space_slice (slice_smooth_family
        (hfs.comp (show ContDiffOn ℝ ∞ (fun z : P × ℝ³ × ℝ ↦ (z.2.1,z.2.2,z.1)) _ by fun_prop)
          (fun _ hz ↦ ⟨hz.2.1,hz.2.2,hz.1⟩)) hx.2.2) hx.2.1)
    let E : (ℝ³ →L[ℝ] ℂ) →L[ℝ] ℂ := ContinuousLinearMap.apply ℝ ℂ (EuclideanSpace.single i 1)
    let g (y : ℝ³) := E (fderiv ℝ (u x.2.2 · x.2.1) y)
    have hsd : ContDiff ℝ 1 g := E.contDiff.comp (hs.fderiv_right (m := 1) (by simp))
    change ε • fderiv ℝ (ε • g) x.1 (EuclideanSpace.single i 1) =
      ε^2 • fderiv ℝ g x.1 (EuclideanSpace.single i 1)
    rw [fderiv_const_smul (hsd.differentiable (by simp) x.1)]
    change ε • (ε • fderiv ℝ g x.1 (EuclideanSpace.single i 1)) = _
    rw [smul_smul,pow_two]
  change differential ε T (u x.2.2) (x.1,x.2.1) = ((ε*|Real.log ε|:ℝ):ℂ)*Complex.I*D (0,1,0) f x +
    ∑ i : Fin 3, D (e i) (D (e i) f) x
  have hslice : ContDiffOn ℝ ∞ (uncurry (u x.2.2)) (univ ×ˢ Icc 0 T) :=
    hfs.comp (show ContDiffOn ℝ ∞ (fun z : ℝ³ × ℝ ↦ (z.1,z.2,x.2.2)) _ by fun_prop)
      (fun _ hz ↦ ⟨hz.1,hz.2,hx.2.2⟩)
  have hlap :
      (Δ (u x.2.2 · x.2.1)) x.1 = ∑ i : Fin 3,
        fderiv ℝ (fun y ↦ fderiv ℝ (u x.2.2 · x.2.1) y (EuclideanSpace.single i 1))
          x.1 (EuclideanSpace.single i 1) := by
    let g := fun y : ℝ³ ↦ u x.2.2 y x.2.1
    have hg : ContDiff ℝ ∞ g := FarResidual.space_slice hslice hx.2.1
    change (Δ g) x.1 = _
    rw [laplacian_eq_iteratedFDeriv_orthonormalBasis g (EuclideanSpace.basisFun (Fin 3) ℝ)]
    apply Finset.sum_congr rfl
    intro i _
    rw [EuclideanSpace.basisFun_apply,iteratedFDeriv_two_apply]
    have H := ((ContinuousLinearMap.apply ℝ ℂ (EuclideanSpace.single i 1)).hasFDerivAt.comp x.1
      ((hg.fderiv_right (m := 1) (by simp)).differentiable (by simp) x.1).hasFDerivAt).fderiv
    have H' := (congrArg (fun D : ℝ³ →L[ℝ] ℂ ↦ D (EuclideanSpace.single i 1)) H).symm
    change fderiv ℝ (fderiv ℝ g) x.1 (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) =
      fderiv ℝ (fun y ↦ fderiv ℝ g y (EuclideanSpace.single i 1)) x.1 (EuclideanSpace.single i 1) at H'
    simpa only [Matrix.cons_val_zero,Matrix.cons_val_one] using H'
  rw [show (∑ i, D (e i) (D (e i) f) x) = ε^2 • (Δ (u x.2.2 · x.2.1)) x.1 by
    rw [hlap, Finset.smul_sum]
    exact Finset.sum_congr rfl (fun i _ ↦ hLap i)]
  unfold differential D
  rw [temporal_direction hT hx hfs]
  simp only [f,Complex.real_smul,Complex.ofReal_mul,Complex.ofReal_pow]
  ring

set_option maxHeartbeats 1700000 in
theorem perturbed_residual_bound {V : Set P} (ho : IsOpen V) {n : ℕ} :
    ∀ {ε T G B A J : ℝ} {u q : P → ℝ³ → ℝ → ℂ}, 0 < ε → ε ≤ 1 → 0 < T →
      1 ≤ G → |Real.log ε| ≤ G → 1 ≤ B → J ≤ 1 →
      PhysicalJet V ε T (n+2) (fun z ↦ u z.2.2 z.1 z.2.1) B →
      PhysicalJet V ε T (n+2) (fun z ↦ q z.2.2 z.1 z.2.1) J →
      PhysicalJet V ε T n (fun z ↦ gpResidual ε T (u z.2.2) z.1 z.2.1) A →
      PhysicalJet V ε T n (fun z ↦ gpResidual ε T ((u+q) z.2.2) z.1 z.2.1) ((5+7*((2:ℝ)^n)^2)*G*B^2*(A+J)) := by
  let D := (2:ℝ)^n
  let C := 5+7*D^2
  have hD : 0 ≤ D := by dsimp [D]; positivity
  intro ε T G B A J u q hε hε₁ hT hG hlog hB hJ hu hq hA
  let S := scaledDomain V T ε
  let K := (univ : Set ℝ³) ×ˢ (Icc 0 T ×ˢ V)
  let f (p : Q) := u (physicalScale ε p).2.2 (physicalScale ε p).1 (physicalScale ε p).2.1
  let g (p : Q) := q (physicalScale ε p).2.2 (physicalScale ε p).1 (physicalScale ε p).2.1
  let v := f+g
  have hS := (uniqueDiffOn_univ : UniqueDiffOn ℝ (univ : Set ℝ³)).prod
    ((uniqueDiffOn_Icc (div_pos hT hε)).prod ho.uniqueDiffOn)
  have hf : JetBound n S f B := hu.of_le_order (by omega)
  have hg : JetBound n S g J := hq.of_le_order (by omega)
  have hv : JetBound n S v (2*B) := (hf.add hg hS).mono (by linarith)
  have hV := jet_conj hS hv
  have hQ := jet_conj hS hg
  have h₁ := jet_product hS (jet_product hS hg hv) hV
  have h₂ := jet_product hS (jet_product hS hf hg) hV
  have h₃ := jet_product hS (jet_product hS hf hf) hQ
  have hsum := (h₁.add h₂ hS).add h₃ hS
  have hnon := hg.add (jet_scale hsum hS (-1)) hS
  have hDiff := differential_jet ho hε hε₁ hT hlog hq
  have raw := (hA.add hDiff hS).add hnon hS
  have hBound : A + (G+3)*J +
      (J + ‖(-1:ℂ)‖ * (D*(D*J*(2*B))*(2*B) + D*(D*B*J)*(2*B) + D*(D*B*B)*J)) ≤
      C*G*B^2*(A+J) := by
    have hG₀ : 0 ≤ G := by linarith
    have hB₀ : 0 ≤ B := by linarith
    have hJB : 0 ≤ J := hg.nonneg
    have hA₀ : 0 ≤ A := hA.nonneg
    have hGB : 1 ≤ G*B^2 := one_le_mul_of_one_le_of_one_le hG (one_le_pow₀ hB)
    have hGj : G+4 ≤ 5*(G*B^2) := by
      have hh := le_mul_of_one_le_right hG₀ (one_le_pow₀ hB (n := 2))
      linarith
    have hDj : 7*D^2*B^2 ≤ 7*D^2*(G*B^2) := by
      gcongr
      exact le_mul_of_one_le_left (sq_nonneg B) hG
    rw [norm_neg,norm_one]
    dsimp [C]
    have hbase := mul_le_mul_of_nonneg_right hGB hA₀
    have htime := mul_le_mul_of_nonneg_right hGj hJB
    have hspace := mul_le_mul_of_nonneg_right hDj hJB
    have hrest : G*B^2*A ≤ (5+7*D^2)*(G*B^2*A) :=
      le_mul_of_one_le_left (by positivity) (by nlinarith [sq_nonneg D])
    nlinarith only [hbase,htime,hspace,hrest]
  have smooth {F : P → ℝ³ → ℝ → ℂ} (hF : ContDiffOn ℝ ∞ (fun z : Q ↦ F z.2.2 z.1 z.2.1) K)
      {p : P} (hp : p ∈ V) : ContDiffOn ℝ ∞ (uncurry (F p)) (univ ×ˢ Icc 0 T) :=
    hF.comp (show ContDiffOn ℝ ∞ (fun z : ℝ³ × ℝ ↦ (z.1,z.2,p)) _ by fun_prop)
      (fun _ hz ↦ ⟨hz.1,hz.2,hp⟩)
  refine (raw.mono hBound).congr (fun p hp ↦ ?_)
  let x := physicalScale ε p
  have hx := physicalScale_maps hε hp
  have H := residual_add_difference (ε := ε) hT (smooth (physical_smooth hε hu.smooth) hx.2.2)
    (smooth (physical_smooth hε hq.smooth) hx.2.2) (x.1,x.2.1) ⟨mem_univ _,hx.2.1⟩
  simpa only [f,g,v,x,Pi.add_apply,neg_one_mul,sub_eq_add_neg,uncurry_def,Pi.mul_apply,Function.comp_apply] using H

set_option maxHeartbeats 1300000 in
theorem physical_mixed {V : Set P} {ε T c G B : ℝ} (ho : IsOpen V) (hε : 0 < ε)
    (hT : 0 < T) (hc : 0 < c) (hG : 1 ≤ G) (hcG : c/ε ≤ G)
    {m : ℕ} {F : P → ℝ³ → ℝ → ℂ}
    (hF : PhysicalJet V ε T (2*m) (fun z ↦ F z.2.2 z.1 z.2.1) B) :
    ∀ q ≤ m, ∀ p ∈ V, ∀ v : Fin q → P, (∀ l, ‖v l‖ ≤ 1) → ∀ i j : ℕ, i+j ≤ m → ∀ x τ, τ ∈ Icc 0 (T/c) →
      ‖iteratedFDeriv ℝ j (fun y ↦ iteratedDerivWithin i (fun s ↦
        iteratedFDerivWithin ℝ q (fun p' ↦ F p' y (c*s)) V p v) (Icc 0 (T/c)) τ) x‖ ≤ (G^m*B)/ε^j := by
  intro q hq p hp v hv i j hij x τ hτ
  let W (p : P) (x : ℝ³) (t : ℝ) := F p (ε • x) (ε*t)
  have hu : UniqueDiffOn ℝ V := ho.uniqueDiffOn
  have hT' := div_pos hT hε
  have hS : UniqueDiffOn ℝ ((univ : Set ℝ³) ×ˢ Icc 0 (T/ε)) := uniqueDiffOn_univ.prod (uniqueDiffOn_Icc hT')
  let A : (ℝ³ × ℝ) →L[ℝ] (ℝ³ × ℝ) := ε⁻¹ • ContinuousLinearMap.id ℝ _
  have hA : ‖A‖ ≤ ε⁻¹ := by
    dsimp only [A]
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hε.le)]
    exact mul_le_of_le_one_right (inv_nonneg.mpr hε.le) ContinuousLinearMap.norm_id_le
  have he : MapsTo A (univ ×ˢ Icc 0 T) (univ ×ˢ Icc 0 (T/ε)) := by
    intro z hz
    change (ε⁻¹ • z.1,ε⁻¹*z.2) ∈ (univ : Set ℝ³) ×ˢ Icc 0 (T/ε)
    exact ⟨mem_univ _,⟨mul_nonneg (inv_nonneg.mpr hε.le) hz.2.1,by
      simpa only [div_eq_mul_inv,mul_comm] using mul_le_mul_of_nonneg_left hz.2.2 (inv_nonneg.mpr hε.le)⟩⟩
  let J := StageResidualFamily.jet V F q v p
  let J' := StageResidualFamily.jet V W q v p
  let S := V ×ˢ ((univ : Set ℝ³) ×ˢ Icc 0 (T/ε))
  let C : (P × ℝ³ × ℝ) →L[ℝ] Q :=
    ((fst ℝ ℝ³ ℝ).comp (snd ℝ P (ℝ³ × ℝ))).prod
      (((snd ℝ ℝ³ ℝ).comp (snd ℝ P (ℝ³ × ℝ))).prod (fst ℝ P (ℝ³ × ℝ)))
  have hC : ‖C‖ ≤ 1 := by
    refine C.opNorm_le_bound zero_le_one fun z ↦ ?_
    change max ‖z.2.1‖ (max ‖z.2.2‖ ‖z.1‖) ≤ 1*max ‖z.1‖ (max ‖z.2.1‖ ‖z.2.2‖)
    rw [one_mul]
    exact max_le ((le_max_left _ _).trans (le_max_right _ _))
      (max_le ((le_max_right _ _).trans (le_max_right _ _)) (le_max_left _ _))
  have hWC : JetBound (2*m) S (fun z : P × ℝ³ × ℝ ↦ W z.1 z.2.1 z.2.2) B :=
    hF.affine C.toContinuousAffineMap (uniqueDiffOn_univ.prod ((uniqueDiffOn_Icc hT').prod hu))
      (hu.prod hS) (fun _ hz ↦ ⟨hz.2.1,hz.2.2,hz.1⟩) hC
  have hW : StageResidualFamily.Smooth V (T/ε) W := hWC.smooth
  have hJ' := (hW.jet hu hT' q v).slice hp
  have hJ_eq : uncurry J' ∘ A = uncurry J := by
    funext z
    change iteratedFDerivWithin ℝ q (fun r ↦ F r (ε • (ε⁻¹ • z.1)) (ε*(ε⁻¹*z.2))) V p v = _
    rw [smul_smul,mul_inv_cancel₀ hε.ne',one_smul,← mul_assoc,mul_inv_cancel₀ hε.ne',one_mul]
    rfl
  have hJ : ContDiffOn ℝ ∞ (uncurry J) (univ ×ˢ Icc 0 T) :=
    hJ_eq ▸ hJ'.comp A.contDiff.contDiffOn he
  have ht : c*τ ∈ Icc 0 T := ⟨mul_nonneg hc.le hτ.1,by
    rw [mul_comm]; exact (le_div_iff₀ hc).mp hτ.2⟩
  have hxt : (x,c*τ) ∈ (univ : Set ℝ³) ×ˢ Icc 0 T := ⟨mem_univ _,ht⟩
  have hb : ‖iteratedFDerivWithin ℝ (j+i) (uncurry J) (univ ×ˢ Icc 0 T) (x,c*τ)‖ ≤ B/ε^(j+i) := by
    have H := affine_iterated_bound (n := j+i) A.toContinuousAffineMap hS
      (uniqueDiffOn_univ.prod (uniqueDiffOn_Icc hT)) he hxt (hJ'.of_le (by simp))
    rw [show uncurry (StageResidualFamily.jet V W q v p) ∘ A.toContinuousAffineMap = uncurry J from hJ_eq] at H
    have hmem := he hxt
    have hJb := StageResidualFamily.norm_mixed_jet_le hW hu hT' hp (A (x,c*τ)).1 hmem.2 q (j+i) v hv
    have hFb := hWC.bound (q+(j+i)) (by omega) (p,A (x,c*τ)) ⟨hp,hmem⟩
    have H' := hJb.trans hFb
    exact H.trans ((mul_le_mul H' (pow_le_pow_left₀ (norm_nonneg _) hA _) (by positivity) hF.nonneg).trans_eq
      (by rw [inv_pow,div_eq_mul_inv]))
  refine (FirstApproximation.fast_mixed_of_slow_jet hε hc hT hτ hJ i j x hb).trans ?_
  have hpow : (c/ε)^i ≤ G^m := (pow_le_pow_left₀ (by positivity) hcG _).trans (pow_le_pow_right₀ hG (by omega))
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hpow hF.nonneg) (by positivity)

theorem family_dressed_jet (n : ℕ) :
    ∃ C ≥ 1, ∀ {ε T G : ℝ} {V : Set P} {a b : P → FarSource.Field} {u : P → ℝ³ → ℝ → ℂ},
      IsOpen V →
      0 < ε → ε ≤ 1 → 0 < T → 1 ≤ G → |Real.log ε| ≤ G →
      let c := FarResidual.scale ε
      ε ≤ c → ε^2*(C*G^2) ≤ 1 →
      JetBound (n+2) (univ ×ˢ (Icc 0 (T/c) ×ˢ V)) (fun z : Q ↦ a z.2.2 z.1 z.2.1) (ε^2*G) →
      JetBound (n+2) (univ ×ˢ (Icc 0 (T/c) ×ˢ V)) (fun z : Q ↦ b z.2.2 z.1 z.2.1) (ε^2*G) →
      PhysicalJet V ε T (n+2) (fun z : Q ↦ u z.2.2 z.1 z.2.1) G →
      PhysicalJet V ε T n (fun z : Q ↦ gpResidual ε T (u z.2.2) z.1 z.2.1) (ε^2*G) →
      let W (p : P) := outerCorrection (u p) (FarResidual.rescale c (a p)) (FarResidual.rescale c (b p))
      StageResidualFamily.Smooth V T W ∧
        PhysicalJet V ε T n (fun z : Q ↦ gpResidual ε T (W z.2.2) z.1 z.2.1) (ε^2*(C*G^5)) := by
  obtain ⟨D,hD,hExp⟩ := TerminalField.exp_sub_one_jet (E := Q) (n+2) (B := 1) zero_le_one
  let K := 5+7*((2:ℝ)^n)^2
  have hK : 0 ≤ K := by dsimp [K]; positivity
  let L : ℂ →L[ℝ] ℂ →L[ℝ] ℂ := ContinuousLinearMap.mul ℝ ℂ
  let J := 2*D*‖L‖*(2:ℝ)^(n+2)
  have hJ : 0 ≤ J := by dsimp [J]; positivity
  let C := 2 + J + K*(1+J)
  have hC : 1 ≤ C := by dsimp [C]; nlinarith [show 0 ≤ K*(1+J) by positivity]
  refine ⟨C,hC,?_⟩
  intro ε T G V a b u ho hε hε₁ hT hG hlog c hcε hGate ha hb hu hR W
  have hc : 0 < c := hε.trans_le hcε
  let S := scaledDomain V T ε
  have hS : UniqueDiffOn ℝ S := uniqueDiffOn_univ.prod ((uniqueDiffOn_Icc (div_pos hT hε)).prod ho.uniqueDiffOn)
  let A (p : Q) := a p.2.2 (ε • p.1) ((ε*p.2.1)/c)
  let B (p : Q) := b p.2.2 (ε • p.1) ((ε*p.2.1)/c)
  let I := Complex.I • Complex.ofRealCLM
  let N := -Complex.ofRealCLM
  let M : Q →L[ℝ] Q := (ε • fst ℝ ℝ³ (ℝ × P)).prod ((scaleTime (ε/c)).comp (snd ℝ ℝ³ (ℝ × P)))
  have hM : ‖M‖ ≤ 1 := by
    refine opNorm_le_bound _ zero_le_one fun z ↦ ?_
    have hr : ε/c ≤ 1 := (div_le_iff₀ hc).mpr (by simpa using hcε)
    change ‖(ε • z.1,(ε/c)*z.2.1,z.2.2)‖ ≤ 1*‖z‖
    simp only [one_mul,Prod.norm_def,norm_smul,norm_mul,Real.norm_of_nonneg hε.le,
      Real.norm_of_nonneg (div_nonneg hε.le hc.le)]
    exact max_le ((mul_le_of_le_one_left (norm_nonneg _) hε₁).trans (le_max_left _ _))
      (max_le ((mul_le_of_le_one_left (norm_nonneg _) hr).trans
        ((le_max_left _ _).trans (le_max_right _ _))) ((le_max_right _ _).trans (le_max_right _ _)))
  have hMap : MapsTo M S (univ ×ˢ (Icc 0 (T/c) ×ˢ V)) := by
    intro z hz
    have ht := (scaleTime_mem hε hz.2).1
    refine ⟨mem_univ _,?_,hz.2.2⟩
    change (ε/c)*z.2.1 ∈ Icc 0 (T/c)
    rw [div_mul_eq_mul_div]
    exact ⟨div_nonneg ht.1 hc.le,div_le_div_of_nonneg_right ht.2 hc.le⟩
  have hFast : UniqueDiffOn ℝ ((univ : Set ℝ³) ×ˢ (Icc 0 (T/c) ×ˢ V)) :=
    uniqueDiffOn_univ.prod ((uniqueDiffOn_Icc (div_pos hT hc)).prod ho.uniqueDiffOn)
  have heA : JetBound (n+2) S A (ε^2*G) :=
    (ha.affine M.toContinuousAffineMap hFast hS hMap hM).congr (fun z _ ↦ by
      change a z.2.2 (ε • z.1) (ε*z.2.1/c) = a z.2.2 (ε • z.1) (ε/c*z.2.1)
      rw [div_mul_eq_mul_div])
  have heB : JetBound (n+2) S B (ε^2*G) :=
    (hb.affine M.toContinuousAffineMap hFast hS hMap hM).congr (fun z _ ↦ by
      change b z.2.2 (ε • z.1) (ε*z.2.1/c) = b z.2.2 (ε • z.1) (ε/c*z.2.1)
      rw [div_mul_eq_mul_div])
  let Z := I ∘ A + N ∘ B
  have hZ : JetBound (n+2) S Z (2*ε^2*G) := by
    have H := (heA.clm I hS).add (heB.clm N hS) hS
    refine (H.mono ?_).congr (fun p _ ↦ rfl)
    simp only [I,N,norm_neg,norm_smul,Complex.norm_I,Complex.ofRealCLM_norm,one_mul]
    ring_nf
    rfl
  have hG₀ : 0 ≤ G := by linarith
  have hZGate : 2*ε^2*G ≤ 1 := by
    refine le_trans ?_ hGate
    have hC2 : 2 ≤ C := by dsimp [C]; nlinarith [show 0 ≤ K*(1+J) by positivity]
    rw [show 2*ε^2*G = ε^2*(2*G) by ring]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul hC2 (by simpa only [pow_one] using pow_le_pow_right₀ hG (by decide : 1 ≤ 2))
        hG₀ (by linarith)) (sq_nonneg _)
  have hZre (p : Q) (hp : p ∈ S) : |(Z p).re| ≤ 1 :=
    (Complex.abs_re_le_norm _).trans ((by
      simpa only [norm_iteratedFDerivWithin_zero] using hZ.bound 0 (Nat.zero_le _) p hp :
      ‖Z p‖ ≤ 2*ε^2*G).trans hZGate)
  have hSmall := hExp (D := 1) hS hZGate le_rfl hZ hZre
  let q (p : P) (x : ℝ³) (t : ℝ) :=
    u p x t * (Complex.exp (Complex.I * (a p x (t/c) : ℂ) - b p x (t/c)) - 1)
  have hq : PhysicalJet V ε T (n+2) (fun z : Q ↦ q z.2.2 z.1 z.2.1) (ε^2*(J*G^2)) := by
    refine ((hu.bilinear L hSmall hS).mono ?_).congr ?_
    · dsimp [J]
      rw [one_pow]
      ring_nf
      rfl
    · intro p _
      simp [q,Z,I,N,A,B,L,physicalScale,scaleTime,Pi.add_apply,sub_eq_add_neg,smul_eq_mul,mul_add]
  have hq1 : ε^2*(J*G^2) ≤ 1 := (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (by dsimp [C]; nlinarith [show 0 ≤ K*(1+J) by positivity])
      (sq_nonneg _)) (sq_nonneg _)).trans hGate
  have hEq : u+q = W := by
    funext p x t
    change u p x t + u p x t * (Complex.exp (Complex.I * (a p x (t/c) : ℂ) - b p x (t/c)) - 1) =
      u p x t * Complex.exp (Complex.I * (a p x (t/c) : ℂ) - b p x (t/c))
    ring
  have hP := perturbed_residual_bound ho hε hε₁ hT hG hlog hG hq1 hu hq hR
  rw [hEq] at hP
  have hCoef : K*G*G^2*(ε^2*G+ε^2*(J*G^2)) ≤ ε^2*(C*G^5) := by
    have hh : G ≤ G^2 := by rw [pow_two]; exact le_mul_of_one_le_right hG₀ hG
    calc
      _ ≤ K*G*G^2*(ε^2*G^2+ε^2*(J*G^2)) := by gcongr
      _ = ε^2*(K*(1+J)*G^5) := by ring
      _ ≤ _ := by gcongr; dsimp [C]; linarith
  have hW : ContDiffOn ℝ ∞ (fun z : Q ↦ W z.2.2 z.1 z.2.1) (univ ×ˢ (Icc 0 T ×ˢ V)) := by
    rw [← hEq]
    exact (physical_smooth hε hu.smooth).add (physical_smooth hε hq.smooth)
  refine ⟨hW.comp (show ContDiffOn ℝ ∞ (fun z : P × ℝ³ × ℝ ↦ (z.2.1,z.2.2,z.1)) _ by fun_prop)
    (fun _ hz ↦ ⟨hz.2.1,hz.2.2,hz.1⟩),hP.mono hCoef⟩

end GPFilament.FirstApproximationFamily

end
