/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.FarPhaseFamilySlab
public import GPFilament.Approximation.FarPhaseFamilyExterior
public import GPFilament.Approximation.FarPhaseDipoleBounds

/-! # Local assembly and coefficient estimates for the far-phase family -/

@[expose] public noncomputable section

open Set Metric Function ContinuousLinearMap
open scoped ContDiff

namespace GPFilament.FarPhaseFamily

open PhaseKernel FarPhase

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "X" => ℝ³ × ℝ
local notation "Slab" W:arg T:arg => Set.prod W (Icc (0:ℝ) T)

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {V : Set P} {T : ℝ} {W : Set ℝ³}

theorem mixed_scale {k q : ℕ} {B : ℝ} {f : X × P → ℝ}
    (hS : UniqueDiffOn ℝ (Slab W T)) (hV : UniqueDiffOn ℝ V)
    (hf : Mixed k q (Slab W T) V f B) (a : ℝ) :
    Mixed k q (Slab W T) V (fun z ↦ a * f z) (|a| * B) := by
  let L : ℝ →L[ℝ] ℝ := a • ContinuousLinearMap.id ℝ ℝ
  have hn : ‖L‖ ≤ |a| := by
    change ‖a • ContinuousLinearMap.id ℝ ℝ‖ ≤ _
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) ContinuousLinearMap.norm_id_le
  refine ⟨(L.contDiff.comp_contDiffOn hf.smooth),fun j hj p hp v hv ↦ ?_⟩
  have H := hf.bound j hj p hp v hv
  refine ((H.clm L hS).mono (mul_le_mul_of_nonneg_right hn H.nonneg)).congr (fun z hz ↦ ?_)
  have hf' : ContDiffOn ℝ ∞ (fun p ↦ f (z,p)) V :=
    hf.smooth.comp (freezeLeft (J := P) z).contDiff.contDiffOn (fun _ hp ↦ ⟨hz,hp⟩)
  exact congrArg (fun D : P [×j]→L[ℝ] ℝ ↦ D v)
    (L.iteratedFDerivWithin_comp_left (hf' p hp) hV hp (by simp))

theorem mixed_spatial_model {R : ℝ} (hR : 1 ≤ R) (k q : ℕ) {f : ℝ³ → ℝ}
    (hf : ContDiff ℝ ∞ f) :
    ∃ B ≥ 0, ∀ {V : Set P} {T : ℝ}, IsOpen V → 0 < T →
      Mixed k q (Slab (ball 0 R) T) V (fun z : X × P ↦ f z.1.1) B := by
  obtain ⟨C,hC,h⟩ := compose_compact_model (H := X × P) isOpen_univ
    (isCompact_closedBall (0:ℝ³) R) (subset_univ _) hf.contDiffOn (k+q) (zero_le_one.trans hR)
  refine ⟨C,hC,?_⟩
  intro V T hV hT
  let L := (fst ℝ ℝ³ ℝ).comp (fst ℝ X P)
  have hU : UniqueDiffOn ℝ (Slab (ball (0:ℝ³) R) T ×ˢ V) :=
    (isOpen_ball.uniqueDiffOn.prod (uniqueDiffOn_Icc hT)).prod hV.uniqueDiffOn
  have hn : ‖L‖ ≤ R := ContinuousLinearMap.opNorm_le_bound _ (zero_le_one.trans hR) fun z ↦
    (((_root_.norm_fst_le z.1).trans (_root_.norm_fst_le z)).trans
      (le_mul_of_one_le_left (norm_nonneg _) hR))
  have J := JetBound.linear (N := k+q) L hU hn (fun z hz ↦ (mem_ball_zero_iff.mp hz.1.1).le)
  exact Mixed.ofJoint (isOpen_ball.uniqueDiffOn.prod (uniqueDiffOn_Icc hT)) hV.uniqueDiffOn
    (h hU J.mapsTo_ball J)

theorem mixed_sum {k q : ℕ} (hS : UniqueDiffOn ℝ (Slab W T)) (hV : UniqueDiffOn ℝ V)
    {l : Fin 3 → X × P → ℝ} {B : Fin 3 → ℝ}
    (h : ∀ i, Mixed k q (Slab W T) V (l i) (B i)) :
    Mixed k q (Slab W T) V (fun z ↦ ∑ i, l i z) (∑ i, B i) := by
  classical
  have H (J : Finset (Fin 3)) :
      Mixed k q (Slab W T) V (fun z ↦ ∑ i ∈ J, l i z) (∑ i ∈ J, B i) := by
    induction J using Finset.induction_on with
    | empty =>
      simpa using Mixed.ofJoint hS hV (S := Slab W T) (V := V) (k := k) (q := q)
        (JetBound.const (0:ℝ))
    | insert i J hi ih =>
      simpa only [Finset.sum_insert hi] using (h i).add hS hV ih
  exact H Finset.univ

theorem curve_velocity_eq {γ : ℝ → ℝ × P → ℝ³} (hV : IsOpen V) (hT : 0 < T)
    (hγ : ContDiffOn ℝ ∞ (uncurry γ) (univ ×ˢ (Icc 0 T ×ˢ V))) :
    EqOn (uncurry (velocity (Icc 0 T ×ˢ V) (1,0) γ))
      (uncurry fun s v ↦ derivWithin (fun t ↦ γ s (t,v.2)) (Icc 0 T) v.1)
      (univ ×ˢ (Icc 0 T ×ˢ V)) := by
  intro z hz
  let A : ℝ →ᴬ[ℝ] ℝ × ℝ × P := (ContinuousAffineMap.const ℝ ℝ z.1).prod
    (freezeRight (H := ℝ) z.2.2)
  have ht := uniqueDiffOn_Icc hT
  have hu : UniqueDiffOn ℝ ((univ : Set ℝ) ×ˢ (Icc 0 T ×ˢ V)) :=
    uniqueDiffOn_univ.prod (ht.prod hV.uniqueDiffOn)
  have hm : MapsTo A (Icc 0 T) (univ ×ˢ (Icc 0 T ×ˢ V)) :=
    fun t ht ↦ ⟨mem_univ _,ht,hz.2.2⟩
  have hd := (hγ.differentiableOn (by simp) z hz).hasFDerivWithinAt
  have H := (hd.comp z.2.1 A.hasFDerivAt.hasFDerivWithinAt hm).fderivWithin (ht _ hz.2.1)
  exact (DFunLike.congr_fun H 1).symm.trans fderivWithin_derivWithin

theorem weightedLocal {f : P → ℝ³ → ℝ → ℝ} {m q d : ℕ} {R B : ℝ}
    (hB : 0 ≤ B) (hR : 1 ≤ R)
    (hn : Mixed m q (Slab (ball 0 (R+1)) T) V (fun z ↦ f z.2 z.1.1 z.1.2) B)
    (hf : ∀ r > R, Mixed m q (Slab (annulusAt r) T) V (fun z ↦ f z.2 z.1.1 z.1.2) (B*(r^d)⁻¹)) :
    OnJets V q f (fun g ↦ ∀ k ≤ m, ∀ x, ∀ t ∈ Icc 0 T,
      ‖iteratedFDerivWithin ℝ k (uncurry g) (Slab univ T) (x,t)‖ ≤
        (2*R)^d*B*(√(1+‖x‖^2)^d)⁻¹) := by
  intro j hj p hp v hv
  exact weighted_bound hB hR
    (fun k hk x hx t ht ↦ hn.localBound isOpen_ball hp hj v hv hk
      (mem_ball_zero_iff.mpr (by linarith)) ht)
    (fun k hk x hx t ht ↦ (hf ‖x‖ hx).localBound (annulusAt_open ‖x‖) hp hj v hv hk
      (point_in_scaledAnnulus (by linarith)) ht)

end GPFilament.FarPhaseFamily
