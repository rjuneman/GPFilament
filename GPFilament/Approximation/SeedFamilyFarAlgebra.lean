/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.SeedFamilyFarCutoff
public import GPFilament.Approximation.SeedFamilyTime
public import GPFilament.Approximation.SlowSourceResidual

/-! # Joint derivative bounds for the regularized slow exterior source -/

@[expose] public noncomputable section

open Set Metric Function
open scoped ContDiff InnerProductSpace

namespace GPFilament.SeedFamily

open PhaseKernel FarPhase FarSource
open SlowExterior (weight_le_quadratic)

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
local notation "Y" => ℝ³ × (ℝ × P)

def slabFamily (f : ℝ³ → ℝ × P → ℝ) (p : P) (x : ℝ³) (t : ℝ) : ℝ :=
  f x (t,p)

theorem slabFamily_smooth {V : Set P} {T : ℝ} {f : ℝ³ → ℝ × P → ℝ}
    (h : ContDiffOn ℝ ∞ (uncurry f) (univ ×ˢ (Icc 0 T ×ˢ V))) :
    IsSmoothSlabFamily V T (slabFamily f) :=
  h.comp (show ContDiffOn ℝ ∞ (fun z : P × ℝ³ × ℝ ↦ (z.2.1,z.2.2,z.1)) _ by fun_prop)
    (fun _ hz ↦ ⟨hz.2.1,hz.2.2,hz.1⟩)

theorem joint_slab_smooth {V : Set P} {T : ℝ} {f : P → ℝ³ → ℝ → ℝ}
    (h : IsSmoothSlabFamily V T f) :
    ContDiffOn ℝ ∞ (uncurry fun x (v : ℝ × P) ↦ f v.2 x v.1) (univ ×ˢ (Icc 0 T ×ˢ V)) :=
  h.comp (show ContDiffOn ℝ ∞ (fun z : Y ↦ (z.2.2,z.1,z.2.1)) _ by fun_prop)
    (fun _ hz ↦ ⟨hz.2.2,hz.1,hz.2.1⟩)

theorem joint_slab_rate {V : Set P} {T : ℝ} {n : ℕ} {B : Y → ℝ}
    {f : ℝ³ → ℝ × P → ℝ} (hT : 0 < T) (hu : UniqueDiffOn ℝ V)
    (h : Bounds (n+1) (univ ×ˢ (Icc 0 T ×ˢ V)) (uncurry f) B) :
    Bounds n (univ ×ˢ (Icc 0 T ×ˢ V))
      (fun z : Y ↦ slabRate T (slabFamily f z.2.2) z.1 z.2.1) B := by
  let K := Icc 0 T ×ˢ V
  have hK := (uniqueDiffOn_Icc hT).prod hu
  have hD : UniqueDiffOn ℝ (univ ×ˢ K : Set Y) := uniqueDiffOn_univ.prod hK
  have H := h.dir hD (0,(1,0))
  refine (H.congr (fun z hz ↦ ?_)).mono (fun z hz ↦ ?_)
  · change derivWithin (fun t ↦ f z.1 (t,z.2.2)) (Icc 0 T) z.2.1 = _
    rw [slab_time_deriv_eq hT hu h.smooth z.1 hz.2.1 hz.2.2]
    let A : (ℝ × P) →ᴬ[ℝ] Y := freezeLeft z.1
    have hm : MapsTo A K (univ ×ˢ K) := fun _ hz ↦ ⟨mem_univ _,hz⟩
    have hd := (h.smooth.differentiableOn (by simp) z hz).hasFDerivWithinAt
    have he := (hd.comp z.2 A.hasFDerivAt.hasFDerivWithinAt hm).fderivWithin (hK z.2 hz.2)
    exact DFunLike.congr_fun he (1,0)
  · simp [Prod.norm_def]

private theorem joint_slab_dx {V : Set P} {T : ℝ} {n : ℕ} {B : Y → ℝ}
    {f : ℝ³ → ℝ × P → ℝ} (hT : 0 < T) (hu : UniqueDiffOn ℝ V)
    (h : Bounds (n+1) (univ ×ˢ (Icc 0 T ×ˢ V)) (uncurry f) B) (j : Fin 3) :
    Bounds n (univ ×ˢ (Icc 0 T ×ˢ V))
      (fun z : Y ↦ slabDeriv (slabFamily f z.2.2) j z.1 z.2.1) B := by
  let K := Icc 0 T ×ˢ V
  have hD : UniqueDiffOn ℝ (univ ×ˢ K : Set Y) := uniqueDiffOn_univ.prod ((uniqueDiffOn_Icc hT).prod hu)
  let e : ℝ³ := EuclideanSpace.single j 1
  have H := h.dir hD (e,0)
  refine (H.congr (fun z hz ↦ ?_)).mono (fun z hz ↦ ?_)
  · let A : ℝ³ →ᴬ[ℝ] Y := freezeRight z.2
    have hm : MapsTo A univ (univ ×ˢ K) := fun _ _ ↦ ⟨mem_univ _,hz.2⟩
    have hd := (h.smooth.differentiableOn (by simp) z hz).hasFDerivWithinAt
    have he := (hd.comp z.1 A.hasFDerivAt.hasFDerivWithinAt hm).fderivWithin (uniqueDiffWithinAt_univ)
    rw [fderivWithin_univ] at he
    exact DFunLike.congr_fun he e
  · have he : ‖e‖ = 1 := EuclideanSpace.orthonormal_single.1 _
    simp [Prod.norm_def,he]

set_option maxHeartbeats 650000 in
private theorem joint_transport {V : Set P} {T A B : ℝ} {n : ℕ}
    {u : ℝ³ → ℝ × P → ℝ³} {f : ℝ³ → ℝ × P → ℝ}
    (hT : 0 < T) (hu : UniqueDiffOn ℝ V)
    (hU : Bounds n (univ ×ˢ (Icc 0 T ×ˢ V)) (uncurry u) (fun z ↦ A*Wave.weight z.1))
    (hF : Bounds (n+1) (univ ×ˢ (Icc 0 T ×ˢ V)) (uncurry f) (fun _ ↦ B)) :
    Bounds n (univ ×ˢ (Icc 0 T ×ˢ V))
      (fun z : Y ↦ SlowExterior.regularTransport (fun x t ↦ u x (t,z.2.2)) (slabFamily f z.2.2) z.1 z.2.1)
      (fun z ↦ (3*(‖ContinuousLinearMap.mul ℝ ℝ‖*(2:ℝ)^n*A*B))*Wave.weight z.1) := by
  let D := (univ : Set ℝ³) ×ˢ (Icc 0 T ×ˢ V)
  have hD : UniqueDiffOn ℝ D := uniqueDiffOn_univ.prod ((uniqueDiffOn_Icc hT).prod hu)
  let mul := ContinuousLinearMap.mul ℝ ℝ
  have H (j : Fin 3) : Bounds n D (fun z ↦ u z.1 z.2 j * slabDeriv (slabFamily f z.2.2) j z.1 z.2.1)
      (fun z ↦ (‖mul‖*(2:ℝ)^n*A*B)*Wave.weight z.1) := by
    let J : ℝ³ →L[ℝ] ℝ := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) j
    have hJ : ‖J‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦
      (PiLp.norm_apply_le x j).trans_eq (one_mul _).symm
    have H' : Bounds n D (J ∘ uncurry u) (fun z ↦ A*Wave.weight z.1) :=
      (hU.clm J hD).mono (fun z hz ↦ by
        have hb := hU.bound 0 (Nat.zero_le n) z hz
        rw [norm_iteratedFDerivWithin_zero] at hb
        have hBz : 0 ≤ A*Wave.weight z.1 := (norm_nonneg (u z.1 z.2)).trans hb
        exact mul_le_of_le_one_left hBz hJ)
    refine ((H'.bilinear mul (joint_slab_dx hT hu hF j) hD).congr
      (g := fun z ↦ u z.1 z.2 j * slabDeriv (slabFamily f z.2.2) j z.1 z.2.1)
      (fun _ _ ↦ rfl)).mono (fun _ _ ↦ by ring_nf; rfl)
  refine ((((H 0).add (H 1) hD).add (H 2) hD).congr (fun z _ ↦ ?_)).mono
    (fun _ _ ↦ by dsimp only [mul]; ring_nf; rfl)
  have he (j : Fin 3) : (gradient (fun x ↦ f x z.2) z.1) j =
      slabDeriv (slabFamily f z.2.2) j z.1 z.2.1 :=
    FarSource.grad_coord (slabFamily f z.2.2) j z.1 z.2.1
  rw [SlowExterior.regularTransport,PiLp.inner_apply,Fin.sum_univ_three]
  simp [slabFamily,he,mul_comm]

set_option maxHeartbeats 1300000 in
theorem normalized_family_bounds {T A G ℓ : ℝ} {V : Set P} {n : ℕ}
    {u : ℝ³ → ℝ × P → ℝ³} {p r ζ : ℝ³ → ℝ × P → ℝ}
    (hT : 0 < T) (hu : UniqueDiffOn ℝ V) (hA : 0 ≤ A) (hG : 1 ≤ G) (hℓ : 0 ≤ ℓ) (hℓG : ℓ ≤ G)
    (hU : Bounds (n+1) (univ ×ˢ (Icc 0 T ×ˢ V)) (uncurry u) (fun z ↦ A*Wave.weight z.1))
    (hP : Bounds (n+1) (univ ×ˢ (Icc 0 T ×ˢ V)) (uncurry p) (fun z ↦ A*quadraticWeight z.1))
    (hR : Bounds (n+1) (univ ×ˢ (Icc 0 T ×ˢ V)) (uncurry r) (fun z ↦ A*Wave.weight z.1))
    (hζ : Bounds (n+1) (univ ×ˢ (Icc 0 T ×ˢ V)) (uncurry ζ) (fun _ ↦ A)) :
    let N := A+‖innerSL ℝ (E := ℝ³)‖*(2:ℝ)^(n+1)*A*A
    Bounds (n+1) (univ ×ˢ (Icc 0 T ×ˢ V))
      (fun z ↦ ζ z.1 z.2 * SlowExterior.regularH ℓ (fun x t ↦ u x (t,z.2.2)) (slabFamily p z.2.2) z.1 z.2.1)
      (fun z ↦ (‖ContinuousLinearMap.mul ℝ ℝ‖*(2:ℝ)^(n+1)*A*N*G)*quadraticWeight z.1) ∧
    Bounds n (univ ×ˢ (Icc 0 T ×ˢ V))
      (fun z ↦ SlowExterior.coreR T ℓ (fun x t ↦ u x (t,z.2.2)) (slabFamily p z.2.2) (slabFamily r z.2.2) z.1 z.2.1)
      (fun z ↦ (N+3*(‖ContinuousLinearMap.mul ℝ ℝ‖*(2:ℝ)^n*A*N))*G^2*Wave.weight z.1) := by
  intro N
  let D := (univ : Set ℝ³) ×ˢ (Icc 0 T ×ˢ V)
  have hD : UniqueDiffOn ℝ D := uniqueDiffOn_univ.prod ((uniqueDiffOn_Icc hT).prod hu)
  let B := ‖innerSL ℝ (E := ℝ³)‖*(2:ℝ)^(n+1)*A*A
  have hB : 0 ≤ B := by positivity
  have hN : 0 ≤ N := by dsimp [N]; positivity
  have hG₀ : 0 ≤ G := zero_le_one.trans hG
  have hG₂ : G ≤ G^2 := by rw [pow_two]; exact le_mul_of_one_le_right hG₀ hG
  have hh : Bounds (n+1) D (fun z ↦ ‖u z.1 z.2‖^2) (fun z ↦ B*Wave.weight z.1) := by
    refine ((hU.bilinear (innerSL ℝ) hU hD).congr (fun _ _ ↦ (real_inner_self_eq_norm_sq _).symm)).mono
      (fun z _ ↦ ?_)
    calc
      _ = (B*Wave.weight z.1)*Wave.weight z.1 := by unfold B; ring
      _ ≤ _ := mul_le_of_le_one_right (mul_nonneg hB (Wave.weight_nonneg _)) (weight_le_one _)
  have hNorm {f : ℝ³ → ℝ × P → ℝ} {w : ℝ³ → ℝ} (hw : ∀ x, 0 ≤ w x)
      (hBw : ∀ x, Wave.weight x ≤ w x)
      (hF : Bounds (n+1) D (uncurry f) (fun z ↦ A*w z.1)) :
      Bounds (n+1) D (fun z ↦ SlowExterior.regularH ℓ (fun x t ↦ u x (t,z.2.2)) (slabFamily f z.2.2) z.1 z.2.1)
        (fun z ↦ N*G*w z.1) := by
    refine (((hF.seedScale hD ℓ).add hh hD).congr (fun _ _ ↦ rfl)).mono (fun z _ ↦ ?_)
    rw [abs_of_nonneg hℓ]
    calc
      _ ≤ G*(A*w z.1)+(B*G)*w z.1 :=
        add_le_add (mul_le_mul_of_nonneg_right hℓG (mul_nonneg hA (hw _))) <| calc
          _ ≤ B*w z.1 := mul_le_mul_of_nonneg_left (hBw _) hB
          _ ≤ _ := mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hB hG) (hw _)
      _ = _ := by dsimp [N,B]; ring
  have HP := hNorm (fun x ↦ (quadratic_pos x).le) weight_le_quadratic hP
  have HR := hNorm Wave.weight_nonneg (fun _ ↦ le_rfl) hR
  let f (x : ℝ³) (v : ℝ × P) := SlowExterior.regularH ℓ (fun x t ↦ u x (t,v.2)) (slabFamily p v.2) x v.1
  let g (x : ℝ³) (v : ℝ × P) := SlowExterior.regularH ℓ (fun x t ↦ u x (t,v.2)) (slabFamily r v.2) x v.1
  have Ht := joint_transport (f := f) hT hu (hU.of_le_order (Nat.le_succ n))
    (HP.mono (C := fun _ ↦ N*G) (fun z _ ↦ mul_le_of_le_one_right (by positivity) (quadratic_le_one z.1)))
  have Hr := (joint_slab_rate (f := g) hT hu HR).seedScale hD (ℓ/2)
  refine ⟨((hζ.bilinear (ContinuousLinearMap.mul ℝ ℝ) HP hD).congr
      (fun _ _ ↦ rfl)).mono (fun _ _ ↦ by ring_nf; rfl),?_⟩
  refine ((Hr.add Ht hD).congr (fun _ _ ↦ rfl)).mono (fun z _ ↦ ?_)
  rw [abs_of_nonneg (by positivity : 0 ≤ ℓ/2)]
  calc
    _ ≤ (N*G^2)*Wave.weight z.1 +
        (3*(‖ContinuousLinearMap.mul ℝ ℝ‖*(2:ℝ)^n*A*N))*G^2*Wave.weight z.1 := by
      apply add_le_add
      · rw [show N*G^2*Wave.weight z.1 = G*(N*G*Wave.weight z.1) by ring]
        exact mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg (mul_nonneg hN hG₀) (Wave.weight_nonneg _))
      · rw [show 3*(‖ContinuousLinearMap.mul ℝ ℝ‖*(2:ℝ)^n*A*(N*G)) =
          (3*(‖ContinuousLinearMap.mul ℝ ℝ‖*(2:ℝ)^n*A*N))*G by ring]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hG₂ (by positivity)) (Wave.weight_nonneg _)
    _ = _ := by ring

end GPFilament.SeedFamily

end
