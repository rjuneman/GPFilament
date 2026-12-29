/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.SlowSourceAlgebra
import GPFilament.Approximation.FarSourceAnalytic

@[expose] public noncomputable section

open Set Metric Function
open scoped ContDiff

namespace GPFilament.SlowExterior

open FarSource FarPhase

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

def dipoleSum (d : Fin 3 → ℝ → ℝ) : Field := fun x t ↦ ∑ j, d j t * dipole j x

def cutoffCorrection (ζ : Field) (d : Fin 3 → ℝ → ℝ) : Field :=
  (ζ-1) * dipoleSum d

theorem coefficient_rate_bounds {T B : ℝ} {n : ℕ} (hT : 0 < T) {d : Fin 3 → ℝ → ℝ}
    (h : ∀ j, Bounds (n+1) (FarSource.slab T) (fun z ↦ d j z.2) (fun _ ↦ B)) :
    ∀ j, Bounds n (FarSource.slab T) (fun z ↦ derivWithin (d j) (Icc 0 T) z.2) (fun _ ↦ B) := by
  intro j
  have H := (h j).dir (uniqueDiffOn_univ.prod (uniqueDiffOn_Icc hT)) (0,1)
  have he := H.congr (g := fun z ↦ derivWithin (d j) (Icc 0 T) z.2)
    (fun z hz ↦ time_slice (f := fun _ t ↦ d j t) hT (h j).smooth hz.2 z.1)
  simpa only [Prod.norm_def,norm_zero,norm_one,max_eq_right zero_le_one,one_mul] using he

theorem cutoffCorrection_cubic {R : ℝ} (_hR : 0 < R) (n : ℕ) :
    ∃ C ≥ 0, ∀ {T A B : ℝ} {ζ : Field} {d : Fin 3 → ℝ → ℝ}, 0 < T → 0 ≤ A → 0 ≤ B →
      Bounded T n A ζ → (∀ j, Bounds n (FarSource.slab T) (fun z ↦ d j z.2) (fun _ ↦ B)) →
      (∀ x, ∀ t ∈ Icc 0 T, R ≤ ‖x‖ → ζ x t = 1) →
      Cubic T n (C*(A+1)*B) (cutoffCorrection ζ d) := by
  let R₀ := max 1 R
  have hR₀ : 1 ≤ R₀ := le_max_left _ _
  let W := ball (0:ℝ³) (R₀+1)
  have hW : IsOpen W := isOpen_ball
  obtain ⟨D,hD,h⟩ := dipole_local_bounds (by linarith : 1 ≤ R₀+1) n
  let I := ContinuousLinearMap.mul ℝ ℝ
  let Q := ‖I‖*(2:ℝ)^n
  let C := (2*R₀)^3*Q*(3*(Q*D))
  have hC : 0 ≤ C := by dsimp [C,Q]; positivity
  refine ⟨C,hC,?_⟩
  intro T A B ζ d hT hA hB hζ hd hcut
  have hS := hW.uniqueDiffOn.prod (uniqueDiffOn_Icc hT)
  have hD₀ : ContDiffOn ℝ ∞ (uncurry (dipoleSum d)) (FarSource.slab T) := by
    change ContDiffOn ℝ ∞ (fun z : ℝ³ × ℝ ↦ ∑ j, d j z.2*dipole j z.1) (FarSource.slab T)
    exact ContDiffOn.sum (fun j _ ↦ (hd j).smooth.mul
      ((potential_gradient_smooth (EuclideanSpace.single j 1)).comp contDiff_fst).contDiffOn)
  have hcutS : ContDiffOn ℝ ∞ (uncurry (cutoffCorrection ζ d)) (FarSource.slab T) :=
    (hζ.1.sub contDiffOn_const).mul hD₀
  have hζ' : Bounds n (FarSource.slab T) (uncurry ζ) (fun _ ↦ A) :=
    ⟨hζ.1,fun k hk z hz ↦ (hζ.slabBound.2 k hk z.1 z.2 hz.2)⟩
  have hζ₁ : Bounds n (W ×ˢ Icc 0 T) (uncurry (ζ-1)) (fun _ ↦ A+1) := by
    have H := (hζ'.restrict_open hW).add (Bounds.ofJetBound
      (PhaseKernel.JetBound.const (N := n) (S := W ×ˢ Icc 0 T) (-1:ℝ))) hS
    exact (H.congr (fun _ _ ↦ sub_eq_add_neg _ _)).mono (fun _ _ ↦ by simp)
  have hp (j : Fin 3) : Bounds n (W ×ˢ Icc 0 T) (fun z ↦ d j z.2*dipole j z.1) (fun _ ↦ Q*B*D) :=
    ((hd j).restrict_open hW).bilinear I (h hT j) hS
  have hs (J : Finset (Fin 3)) :
      Bounds n (W ×ˢ Icc 0 T) (fun z ↦ ∑ j ∈ J, d j z.2*dipole j z.1)
        (fun _ ↦ (J.card:ℝ)*(Q*B*D)) := by
    classical
    induction J using Finset.induction_on with
    | empty => simpa using Bounds.ofJetBound (PhaseKernel.JetBound.const (N := n) (S := W ×ˢ Icc 0 T) (0:ℝ))
    | insert j J hj ih =>
      simpa only [Finset.sum_insert hj,Finset.card_insert_of_notMem hj,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm]
        using (hp j).add ih hS
  have hN : Bounds n (W ×ˢ Icc 0 T) (uncurry (cutoffCorrection ζ d))
      (fun _ ↦ Q*(A+1)*(3*(Q*B*D))) := by
    have H := hζ₁.bilinear I (hs Finset.univ) hS
    refine (H.congr (g := uncurry (cutoffCorrection ζ d)) (fun _ _ ↦ rfl)).mono (fun _ _ ↦ ?_)
    simp [Q]
  let W' : Set ℝ³ := {x | R₀ < ‖x‖}
  have hW' : IsOpen W' := isOpen_lt continuous_const continuous_norm
  have hF : Bounds n (W' ×ˢ Icc 0 T) (uncurry (cutoffCorrection ζ d)) (fun _ ↦ 0) := by
    refine ((Bounds.ofJetBound (PhaseKernel.JetBound.const (N := n) (S := W' ×ˢ Icc 0 T) (0:ℝ))).congr
      (fun z hz ↦ ?_)).mono (fun _ _ ↦ by simp)
    have hx : R < ‖z.1‖ := (le_max_right 1 R).trans_lt hz.1
    change (ζ z.1 z.2-1)*dipoleSum d z.1 z.2 = 0
    rw [hcut z.1 z.2 hz.2 hx.le,sub_self,zero_mul]
  have H := weighted_bound (d := 3) (f := uncurry (cutoffCorrection ζ d))
    (B := Q*(A+1)*(3*(Q*B*D))) (by dsimp [Q]; positivity) hR₀
    (fun k hk x hx t ht ↦ localBound hW hN (mem_ball_zero_iff.mpr (by linarith)) ht hk)
    (fun k hk x hx t ht ↦ (localBound hW' hF hx ht hk).trans (by dsimp [Q]; positivity))
  refine ⟨hcutS,by positivity,fun k hk x t ht ↦ (H k hk x t ht).trans_eq ?_⟩
  change _ = C*(A+1)*B*(√(1+‖x‖^2)^3)⁻¹
  dsimp [C]
  ring

theorem rate_dipoleSum {T : ℝ} (_hT : 0 < T) {d : Fin 3 → ℝ → ℝ}
    (hd : ∀ j, ContDiffOn ℝ ∞ (d j) (Icc 0 T)) (x : ℝ³) {t : ℝ} (ht : t ∈ Icc 0 T) :
    rate T (dipoleSum d) x t = ∑ j, derivWithin (d j) (Icc 0 T) t * dipole j x := by
  change derivWithin (fun t ↦ ∑ j, d j t*dipole j x) (Icc 0 T) t = _
  rw [derivWithin_fun_sum (fun j _ ↦ ((hd j).differentiableOn (by simp) t ht).mul_const _)]
  apply Finset.sum_congr rfl
  intro j _
  exact derivWithin_mul_const ((hd j).differentiableOn (by simp) t ht) _

theorem normalized_split {T ℓ : ℝ} (hT : 0 < T) {V : ℝ³ → ℝ → ℝ³} {P R ζ : Field}
    {q : Fin 3 → ℝ → ℝ} (hQ : ∀ j, ContDiffOn ℝ ∞ (q j) (Icc 0 T))
    (hH : Smooth T (regularH ℓ V R)) (hP : P = R+dipoleSum q)
    (x : ℝ³) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ζ x t * regularF T ℓ V P x t =
      dipoleSum (fun j t ↦ (ℓ^2/2)*derivWithin (q j) (Icc 0 T) t) x t +
        (ζ * coreR T ℓ V P R + cutoffCorrection ζ
          (fun j t ↦ (ℓ^2/2)*derivWithin (q j) (Icc 0 T) t)) x t := by
  have he : regularH ℓ V P = regularH ℓ V R + ℓ • dipoleSum q := by
    funext y s
    rw [hP]
    simp only [regularH,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  have hs : Smooth T (dipoleSum q) := by
    change ContDiffOn ℝ ∞ (fun z : ℝ³ × ℝ ↦ ∑ j, q j z.2*dipole j z.1) (FarSource.slab T)
    exact ContDiffOn.sum (fun j _ ↦ ((hQ j).comp contDiff_snd.contDiffOn
      (show MapsTo Prod.snd (FarSource.slab T) (Icc 0 T) from fun _ hz ↦ hz.2)).mul
      ((potential_gradient_smooth (EuclideanSpace.single j 1)).comp contDiff_fst).contDiffOn)
  have he' : rate T (regularH ℓ V P) x t =
      rate T (regularH ℓ V R) x t + ℓ*(∑ j, derivWithin (q j) (Icc 0 T) t * dipole j x) := by
    rw [he,rate_add hT hH (contDiffOn_const.mul hs) x ht,rate_scale hT ℓ hs x ht,rate_dipoleSum hT hQ x ht]
  simp only [regularF,coreR,cutoffCorrection,Pi.add_apply,Pi.sub_apply,Pi.one_apply,
    Pi.mul_apply,Pi.smul_apply,smul_eq_mul,he',dipoleSum]
  simp_rw [mul_assoc (ℓ^2/2)]
  rw [← Finset.mul_sum]
  ring

end GPFilament.SlowExterior
