/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.SlowSourceGeometry

@[expose] public noncomputable section

open Set Metric Function
open scoped ContDiff InnerProductSpace

namespace GPFilament.SlowExterior

open FarSource
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

theorem weight_le_quadratic (x : ℝ³) : Wave.weight x ≤ quadraticWeight x := by
  unfold Wave.weight quadraticWeight
  have H := Wave.one_le_bracket x
  have E : Wave.bracket x ^ 2 = 1+‖x‖^2 := Real.sq_sqrt (by positivity)
  rw [← E]
  exact inv_anti₀ (pow_pos (Wave.bracket_pos x) _) (pow_le_pow_right₀ H (by norm_num))

theorem weighted_sum {T : ℝ} (hT : 0 < T) {n : ℕ} {A : ℝ} {w : ℝ³ → ℝ}
    (_hA : 0 ≤ A) {f : Fin 3 → Field} (hf : ∀ j, Weighted T n A w (f j)) :
    Weighted T n (3*A) w (fun x t ↦ ∑ j, f j x t) := by
  classical
  have H (J : Finset (Fin 3)) : Weighted T n (J.card*A) w (fun x t ↦ ∑ j ∈ J, f j x t) := by
    induction J using Finset.induction_on with
    | empty =>
      simp only [Finset.card_empty,Nat.cast_zero,zero_mul,Finset.sum_empty]
      have H := PhaseKernel.JetBound.const (N := n) (S := slab T) (0:ℝ)
      exact ⟨contDiffOn_const,le_rfl,fun k hk x t ht ↦ by
        change ‖iteratedFDerivWithin ℝ k (fun _ : ℝ³ × ℝ ↦ (0:ℝ)) (slab T) (x,t)‖ ≤ 0*w x
        rw [zero_mul]
        exact (H.bound k hk (x,t) ⟨mem_univ _,ht⟩).trans_eq (norm_zero)⟩
    | insert j J hj ih =>
      have H := (weighted_add hT (hf j) ih).congr
        (g := fun x t ↦ ∑ j ∈ insert j J, f j x t)
        (fun x t _ ↦ by simp only [Finset.sum_insert hj,Pi.add_apply])
      simpa only [Finset.card_insert_of_notMem hj,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm]
        using H
  simpa using H Finset.univ

theorem vector_coordinate {T A : ℝ} {n : ℕ} {V : ℝ³ → ℝ → ℝ³} (hT : 0 < T) (hA : 0 ≤ A)
    (h : FarPhase.Bounds n (slab T) (uncurry V) (fun z ↦ A*Wave.weight z.1)) (j : Fin 3) :
    Cubic T n A (fun x t ↦ V x t j) := by
  let J : ℝ³ →L[ℝ] ℝ := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) j
  have hJ : ‖J‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦
    (PiLp.norm_apply_le x j).trans_eq (one_mul _).symm
  have H := h.clm J (uniqueDiffOn_univ.prod (uniqueDiffOn_Icc hT))
  exact ⟨H.smooth,hA,fun k hk x t ht ↦ (H.bound k hk _ ⟨mem_univ _,ht⟩).trans
    (mul_le_of_le_one_left (mul_nonneg hA (Wave.weight_nonneg x)) hJ)⟩

def normField (V : ℝ³ → ℝ → ℝ³) : Field := fun x t ↦ ‖V x t‖^2

def regularH (ℓ : ℝ) (V : ℝ³ → ℝ → ℝ³) (P : Field) : Field :=
  ℓ • P + normField V

def regularTransport (V : ℝ³ → ℝ → ℝ³) (H : Field) : Field :=
  fun x t ↦ ⟪V x t,gradient (H · t) x⟫_ℝ

def regularF (T ℓ : ℝ) (V : ℝ³ → ℝ → ℝ³) (P : Field) : Field :=
  (ℓ/2) • rate T (regularH ℓ V P) + regularTransport V (regularH ℓ V P)

def coreR (T ℓ : ℝ) (V : ℝ³ → ℝ → ℝ³) (P R : Field) : Field :=
  (ℓ/2) • rate T (regularH ℓ V R) + regularTransport V (regularH ℓ V P)

theorem normField_cubic {T A : ℝ} {n : ℕ} {V : ℝ³ → ℝ → ℝ³} (hT : 0 < T) (hA : 0 ≤ A)
    (hV : FarPhase.Bounds n (slab T) (uncurry V) (fun z ↦ A*Wave.weight z.1)) :
    Cubic T n (3*((2:ℝ)^n*A*A)) (normField V) := by
  have H (j : Fin 3) := vector_coordinate hT hA hV j
  have J j := (weighted_mul hT (H j) (H j) Wave.weight_nonneg Wave.weight_nonneg).weight_mono
    (fun x ↦ mul_le_of_le_one_right (Wave.weight_nonneg x) (weight_le_one x))
  refine (weighted_sum hT (by positivity) J).congr (fun x t _ ↦ ?_)
  rw [normField,← real_inner_self_eq_norm_sq,PiLp.inner_apply]
  simp [pow_two]

theorem transport_cubic {T A B : ℝ} {n : ℕ} {V : ℝ³ → ℝ → ℝ³} {H : Field}
    (hT : 0 < T) (hA : 0 ≤ A)
    (hV : FarPhase.Bounds n (slab T) (uncurry V) (fun z ↦ A*Wave.weight z.1))
    (hH : Bounded T (n+1) B H) :
    Cubic T n (3*((2:ℝ)^n*A*B)) (regularTransport V H) := by
  have J j : Cubic T n ((2:ℝ)^n*A*B) ((fun x t ↦ V x t j) * dx j H) :=
    (weighted_mul hT (vector_coordinate hT hA hV j) (hH.dx hT j)
      Wave.weight_nonneg (fun _ ↦ zero_le_one)).weight_mono (fun x ↦ by simp)
  refine (weighted_sum hT (by positivity [hH.2.1]) J).congr (fun x t _ ↦ ?_)
  rw [regularTransport,PiLp.inner_apply]
  simp [grad_coord,mul_comm]

theorem normalized_bounds {T A G ℓ : ℝ} {n : ℕ} {V : ℝ³ → ℝ → ℝ³} {P R ζ : Field}
    (hT : 0 < T) (hA : 0 ≤ A) (hG : 1 ≤ G) (hℓ : 0 ≤ ℓ) (hℓG : ℓ ≤ G)
    (hV : FarPhase.Bounds (n+1) (slab T) (uncurry V) (fun z ↦ A*Wave.weight z.1))
    (hP : Weighted T (n+1) A quadraticWeight P) (hR : Cubic T (n+1) A R)
    (hζ : Bounded T (n+1) A ζ) :
    let N := A+3*((2:ℝ)^(n+1)*A*A)
    Weighted T (n+1) ((2:ℝ)^(n+1)*A*N*G) quadraticWeight (ζ * regularH ℓ V P) ∧
    Cubic T n ((N+3*((2:ℝ)^n*A*N))*G^2) (coreR T ℓ V P R) := by
  intro N
  have hN : 0 ≤ N := by dsimp [N]; positivity
  have hG₀ : 0 ≤ G := by linarith
  have hG₂ : G ≤ G^2 := by rw [pow_two]; exact le_mul_of_one_le_right hG₀ hG
  have H := normField_cubic hT hA hV
  have hscale : ℓ*A+3*((2:ℝ)^(n+1)*A*A) ≤ N*G := by
    dsimp [N]
    rw [add_mul]
    exact add_le_add (by rw [mul_comm A]; gcongr)
      (le_mul_of_one_le_right (by positivity) hG)
  have HP : Weighted T (n+1) (N*G) quadraticWeight (regularH ℓ V P) :=
    (weighted_add hT (weighted_scale hT ℓ hP) (H.weight_mono weight_le_quadratic)).mono
      le_rfl (by rw [abs_of_nonneg hℓ]; exact hscale) (fun x ↦ (quadratic_pos x).le)
  have HR : Cubic T (n+1) (N*G) (regularH ℓ V R) :=
    (weighted_add hT (weighted_scale hT ℓ hR) H).mono
      le_rfl (by rw [abs_of_nonneg hℓ]; exact hscale) Wave.weight_nonneg
  have hP₀ : Bounded T (n+1) (N*G) (regularH ℓ V P) :=
    HP.weight_mono quadratic_le_one
  have Htr := transport_cubic hT hA (hV.of_le_order (Nat.le_succ n)) hP₀
  refine ⟨?_,?_⟩
  · have HZ := weighted_mul hT hζ HP (fun _ ↦ zero_le_one) (fun x ↦ (quadratic_pos x).le)
    exact (HZ.weight_mono (fun x ↦ by simp)).mono le_rfl (by rw [mul_assoc ((2:ℝ)^(n+1)*A)]) 
      (fun x ↦ (quadratic_pos x).le)
  · refine (weighted_add hT (weighted_scale hT (ℓ/2) (HR.rate hT)) Htr).mono le_rfl ?_ Wave.weight_nonneg
    rw [abs_of_nonneg (by positivity : 0 ≤ ℓ/2)]
    conv_rhs => rw [add_mul]
    have hℓ' : ℓ/2 ≤ G := by linarith
    apply add_le_add
    · calc
        _ ≤ G*(N*G) := mul_le_mul_of_nonneg_right hℓ' (by positivity)
        _ = _ := by ring
    · calc
        _ = 3*((2:ℝ)^n*A*N)*G := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hG₂ (by positivity)

end GPFilament.SlowExterior
