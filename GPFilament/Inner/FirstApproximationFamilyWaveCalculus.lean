/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Inner.FirstApproximationWaveData
public import GPFilament.Approximation.SeedFamilyFarGeometry
public import GPFilament.Approximation.SeedFamilyTime
public import GPFilament.Approximation.CycleFamilyFinish

/-! # Weighted joint slab bounds for the first family wave -/

@[expose] public noncomputable section

open Set Metric Function
open scoped ContDiff

namespace GPFilament.FirstApproximationFamily

open PhaseKernel FarPhase FarSource SeedFamily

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
theorem joint_transport {V : Set P} {T A B : ℝ} {n : ℕ}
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

theorem weighted_param_jets {V : Set P} {T B : ℝ} {n q : ℕ} {w : ℝ³ → ℝ} {f : ℝ³ → ℝ × P → ℝ}
    (hu : UniqueDiffOn ℝ V) (hT : 0 < T) (hB : 0 ≤ B)
    (h : Bounds (n+q) (univ ×ˢ (Icc 0 T ×ˢ V)) (uncurry f) (fun z ↦ B*w z.1)) :
    OnJets V q (slabFamily f) (Weighted T n B w) := by
  intro j hj p hp a ha
  have sm := slabFamily_smooth h.smooth
  refine ⟨(sm.paramJet hu hT j a).slice hp,hB,fun k hk x t ht ↦ ?_⟩
  exact (CycleFamily.family_slab_jet_le sm hu hT hp x ht j k a ha).trans
    (h.bound (j+k) (by omega) (x,t,p) ⟨mem_univ _,ht,hp⟩)

theorem joint_fast_bounds {V : Set P} {T c a B : ℝ}
    {n : ℕ} {w : ℝ³ → ℝ} {f : ℝ³ → ℝ × P → ℝ}
    (hu : UniqueDiffOn ℝ V) (hT : 0 < T) (hc : 0 < c) (hc₁ : c ≤ 1) (ha : 0 ≤ a)
    (h : Bounds n (univ ×ˢ (Icc 0 (c*T) ×ˢ V)) (uncurry f) (fun z ↦ B*w z.1)) :
    Bounds n (univ ×ˢ (Icc 0 T ×ˢ V))
      (fun z : Y ↦ a*f z.1 (c*z.2.1,z.2.2)) (fun z ↦ (a*B)*w z.1) := by
  let A := (spatialTimeMap (P := P) c).toContinuousAffineMap
  have hD : UniqueDiffOn ℝ ((univ : Set ℝ³) ×ˢ (Icc 0 T ×ˢ V)) :=
    uniqueDiffOn_univ.prod ((uniqueDiffOn_Icc hT).prod hu)
  have hS : UniqueDiffOn ℝ ((univ : Set ℝ³) ×ˢ (Icc 0 (c*T) ×ˢ V)) :=
    uniqueDiffOn_univ.prod ((uniqueDiffOn_Icc (mul_pos hc hT)).prod hu)
  have hm : MapsTo A (univ ×ˢ (Icc 0 T ×ˢ V)) (univ ×ˢ (Icc 0 (c*T) ×ˢ V)) :=
    fun z hz ↦ ⟨hz.1,timeMap_maps hc rfl hz.2⟩
  refine (((h.affine A hS hD hm (spatialTimeMap_norm hc.le hc₁)).seedScale hD a).congr
    (fun _ _ ↦ rfl)).mono (fun z _ ↦ ?_)
  change |a| * (B*w z.1) ≤ a*B*w z.1
  rw [abs_of_nonneg ha,mul_assoc]


end GPFilament.FirstApproximationFamily

end
