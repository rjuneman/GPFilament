/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.StageRegularLocalization
public import GPFilament.Approximation.FarResidualTime
import GPFilament.Wave.Commute

/-! # Slab estimates, directional derivatives and changes of time -/

@[expose] public noncomputable section

open Set MeasureTheory Function Filter ContinuousLinearMap
open scoped ContDiff

namespace GPFilament.StageRegular

open PhaseKernel

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "e" => fun j : Fin 3 ↦ (EuclideanSpace.single j 1 : ℝ³)

abbrev spaceDir (j : Fin 3) : Point := (e j,0)
abbrev timeDir : Point := (0,1)

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {W : Set ℝ³} {T : ℝ} {f : Point → E}

theorem space_direction (hW : IsOpen W) {p : Point} (hp : p ∈ domain W T)
    (hf : ContDiffOn ℝ ∞ f (domain W T)) (j : Fin 3) :
    direction W T (spaceDir j) f p = fderiv ℝ (fun x ↦ f (x,p.2)) p.1 (e j) := by
  let A : ℝ³ →L[ℝ] Point := inl ℝ ℝ³ ℝ
  have ha : HasFDerivWithinAt (fun x : ℝ³ ↦ (x,p.2)) A W p.1 :=
    (hasFDerivAt_prodMk_left p.1 p.2).hasFDerivWithinAt
  have he : HasFDerivWithinAt f (fderivWithin ℝ f (domain W T) p) (domain W T) p :=
    ((hf p hp).differentiableWithinAt (by simp)).hasFDerivWithinAt
  have hm : MapsTo (fun x : ℝ³ ↦ (x,p.2)) W (domain W T) := fun _ hx ↦ ⟨hx,hp.2⟩
  have H := (he.comp p.1 ha hm).fderivWithin (hW.uniqueDiffOn _ hp.1)
  rw [fderivWithin_of_isOpen hW hp.1] at H
  exact (congrArg (fun L : ℝ³ →L[ℝ] E ↦ L (e j)) H).symm

theorem time_direction (hT : 0 < T) {p : Point} (hp : p ∈ domain W T)
    (hf : ContDiffOn ℝ ∞ f (domain W T)) :
    direction W T timeDir f p = derivWithin (fun t ↦ f (p.1,t)) (Icc 0 T) p.2 := by
  have ha : HasDerivWithinAt (fun t : ℝ ↦ (p.1,t)) timeDir (Icc 0 T) p.2 :=
    (hasDerivAt_const _ _).hasDerivWithinAt.prodMk (hasDerivAt_id' _).hasDerivWithinAt
  have he : HasFDerivWithinAt f (fderivWithin ℝ f (domain W T) p) (domain W T) p :=
    ((hf p hp).differentiableWithinAt (by simp)).hasFDerivWithinAt
  have hm : MapsTo (fun t : ℝ ↦ (p.1,t)) (Icc 0 T) (domain W T) := fun _ ht ↦ ⟨hp.1,ht⟩
  exact ((he.comp_hasDerivWithinAt p.2 ha hm).derivWithin (uniqueDiffOn_Icc hT _ hp.2)).symm

theorem Bounded.restrict (hW : IsOpen W) (hf : Bounded univ T f) : Bounded W T f := by
  intro n
  obtain ⟨B,hB⟩ := hf n
  refine ⟨B,⟨hB.nonneg,hB.smooth.mono (prod_mono_left (subset_univ _)),fun k hk p hp ↦ ?_⟩⟩
  rw [← local_jet hW (f := f) (g := f) (fun _ _ ↦ rfl) hp]
  exact hB.bound k hk p ⟨mem_univ _,hp.2⟩

theorem Square.restrict (hW : IsOpen W) (hf : Square univ T f) : Square W T f := by
  refine ⟨hf.1.mono (prod_mono_left (subset_univ _)),fun n ↦ ?_⟩
  obtain ⟨C,hC⟩ := hf.2 n
  refine ⟨C,fun t ht ↦ ?_⟩
  obtain ⟨h,hi,hb,hh⟩ := hC t ht
  rw [integrableOn_univ] at hi
  rw [setIntegral_univ] at hb
  refine ⟨h,hi.integrableOn,(setIntegral_le_integral hi (Filter.Eventually.of_forall (fun _ ↦ sq_nonneg _))).trans hb,?_⟩
  intro k hk x hx
  rw [← local_jet hW (f := f) (g := f) (fun _ _ ↦ rfl) ⟨hx,ht⟩]
  exact hh k hk x (mem_univ _)

theorem bounded_of_bound {f : ℝ³ → ℝ → ℝ} (hf : ContDiffOn ℝ ∞ (uncurry f) (domain univ T))
    (h : ∀ n : ℕ, ∃ B, HasSlabBound T n B f) : Bounded univ T (uncurry f) := by
  intro n
  obtain ⟨B,hB,h⟩ := h n
  exact ⟨B,⟨hB,hf,fun k hk p hp ↦ h k hk p.1 p.2 hp.2⟩⟩

theorem square_of_sobolev (hT : 0 < T) {f : ℝ³ → ℝ → ℝ}
    (hf : ContDiffOn ℝ ∞ (uncurry f) (domain univ T))
    (h : ∀ n : ℕ, ∃ B, HasSobolevBound T n B f) : Square univ T (uncurry f) := by
  refine ⟨hf,fun n ↦ ?_⟩
  obtain ⟨B,hB⟩ := h n
  let C := (n+1)*B
  refine ⟨C^2,fun t ht ↦ ?_⟩
  obtain ⟨a,ha,ha',h⟩ := (FarSource.square_of_sobolev hT hf hB).2.2 t ht
  exact ⟨a,ha.integrableOn,by simpa only [setIntegral_univ] using ha',fun k hk x _ ↦ h k hk x⟩

theorem Square.sobolev (hT : 0 < T) {f : ℝ³ → ℝ → ℝ} (hf : Square univ T (uncurry f))
    (n : ℕ) : ∃ B, HasSobolevBound T n B f := by
  obtain ⟨C,hC⟩ := hf.2 n
  refine ⟨√(max C 0),FarSource.Square.sobolevBound hT
    ⟨hf.1,Real.sqrt_nonneg _,fun t ht ↦ ?_⟩⟩
  obtain ⟨a,ha,ha',hh⟩ := hC t ht
  rw [integrableOn_univ] at ha
  rw [setIntegral_univ] at ha'
  exact ⟨a,ha,by rw [Real.sq_sqrt (le_max_right _ _)]; exact ha'.trans (le_max_left _ _),
    fun k hk x ↦ hh k hk x (mem_univ _)⟩

theorem rescale_domain {c T : ℝ} (hc : 0 < c) (W : Set ℝ³) :
    MapsTo (fun p : Point ↦ (p.1,p.2/c)) (domain W (c*T)) (domain W T) :=
  fun _ hp ↦ ⟨hp.1,FarResidual.div_mem hc hp.2⟩

def rescaled (c : ℝ) (f : Point → E) (p : Point) : E := f (p.1,p.2/c)

theorem rescale_jet_bound (hW : IsOpen W) (hT : 0 < T) {c : ℝ} (hc : 0 < c)
    (hf : ContDiffOn ℝ ∞ f (domain W T)) {p : Point} (hp : p ∈ domain W (c*T)) (k : ℕ) :
    ‖iteratedFDerivWithin ℝ k (rescaled c f) (domain W (c*T)) p‖ ≤
      ‖iteratedFDerivWithin ℝ k f (domain W T) (p.1,p.2/c)‖ *
        ‖(fst ℝ ℝ³ ℝ).prod (c⁻¹ • snd ℝ ℝ³ ℝ)‖^k := by
  let A : Point →L[ℝ] Point := (fst ℝ ℝ³ ℝ).prod (c⁻¹ • snd ℝ ℝ³ ℝ)
  have he (p : Point) : A p = (p.1,p.2/c) := by
    change (p.1,c⁻¹*p.2) = (p.1,p.2/c)
    rw [div_eq_inv_mul]
  have hm : MapsTo A (domain W (c*T)) (domain W T) := fun p hp ↦ by
    rw [he p]
    exact rescale_domain hc W hp
  have h := affine_iterated_bound A.toContinuousAffineMap (unique hW hT) (unique hW (mul_pos hc hT))
    hm hp (hf.of_le (by simp : (k : ℕ∞ω) ≤ ∞))
  have heq : f ∘ A.toContinuousAffineMap = rescaled c f := funext fun q ↦
    congrArg f (he q)
  rw [heq,ContinuousLinearMap.toContinuousAffineMap_contLinear,
    show A.toContinuousAffineMap p = (p.1,p.2/c) from he p] at h
  exact h

theorem Bounded.rescale (hW : IsOpen W) (hT : 0 < T) {c : ℝ} (hc : 0 < c)
    (hf : Bounded W T f) : Bounded W (c*T) (rescaled c f) := by
  intro n
  obtain ⟨B,hB⟩ := hf n
  let A : Point →L[ℝ] Point := (fst ℝ ℝ³ ℝ).prod (c⁻¹ • snd ℝ ℝ³ ℝ)
  let D := max 1 ‖A‖
  refine ⟨B*D^n,⟨by positivity [hB.nonneg],hB.smooth.comp
    (contDiff_fst.prodMk (contDiff_snd.div_const c)).contDiffOn (rescale_domain hc W),?_⟩⟩
  intro k hk p hp
  exact (rescale_jet_bound hW hT hc hB.smooth hp k).trans
    (mul_le_mul (hB.bound k hk _ (rescale_domain hc W hp))
      ((pow_le_pow_left₀ (norm_nonneg A) (le_max_right 1 ‖A‖) k).trans
        (pow_le_pow_right₀ (le_max_left 1 ‖A‖) hk)) (by positivity) hB.nonneg)

theorem Square.rescale (hW : IsOpen W) (hT : 0 < T) {c : ℝ} (hc : 0 < c)
    (hf : Square W T f) : Square W (c*T) (rescaled c f) := by
  let A : Point →L[ℝ] Point := (fst ℝ ℝ³ ℝ).prod (c⁻¹ • snd ℝ ℝ³ ℝ)
  let D := max 1 ‖A‖
  refine ⟨hf.1.comp (contDiff_fst.prodMk (contDiff_snd.div_const c)).contDiffOn
    (rescale_domain hc W),fun n ↦ ?_⟩
  obtain ⟨B,hB⟩ := hf.2 n
  refine ⟨(D^n)^2*B,fun t ht ↦ ?_⟩
  obtain ⟨a,ha,hb,hh⟩ := hB (t/c) (FarResidual.div_mem hc ht)
  obtain ⟨hi,hI⟩ := Square.scale_majorant (B := D^n) ha hb
  refine ⟨fun x ↦ D^n*a x,hi,hI,fun k hk x hx ↦ ?_⟩
  have ha₀ := (norm_nonneg _).trans (hh 0 (Nat.zero_le n) x hx)
  change _ ≤ D^n*a x
  rw [mul_comm (D^n)]
  exact (rescale_jet_bound hW hT hc hf.1 (show (x,t) ∈ domain W (c*T) from ⟨hx,ht⟩) k).trans
    (mul_le_mul (hh k hk x hx) ((pow_le_pow_left₀ (norm_nonneg A) (le_max_right 1 ‖A‖) k).trans
      (pow_le_pow_right₀ (le_max_left 1 ‖A‖) hk)) (by positivity) ha₀)

end GPFilament.StageRegular
