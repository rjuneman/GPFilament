/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.LiftRateWeightedBounds
import GPFilament.Linear.LiftRateSlab
import GPFilament.Linear.LiftStaticTimeJet

/-! # Rate of the weighted Jacobi commutator at fixed tube coordinates -/

@[expose] public noncomputable section

open Set Metric Function
open scoped ContDiff

namespace GPFilament.LiftRate

open LiftStatic LiftSize Moving

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "Q" => ℝ × ℝ²

/-- The weighted material derivative computed from a centered coefficient path. -/
def chartWeightedRate (B : FilamentData) (t : ℝ) (p : Q) (f : ℝ → ℂ) : ℂ :=
  pointPhase B p t*(derivWithin f (Icc 0 B.T) t-
    ((fieldDivergence (B.Y · t) (B.point t p.1 p.2)/2:ℝ):ℂ)*f t)

theorem chartWeightedRate_bound {w K P B μ t} (H : IsLiftBackground w K P B μ t)
    (p : Q) {f : ℝ → ℂ} {M : ℝ} (h : TimeBound (Icc 0 B.T) t f M) :
    ‖chartWeightedRate B t p f‖ ≤ (1+3*K/2)*M := by
  have ht := H.scales.2.2.2.2.2.2.2.2
  have hT := H.toIsMovingTube.positive.2.1
  have hK := zero_le_one.trans (gram_background_K H)
  obtain ⟨z,hz,hzB⟩ := h.rate
  unfold chartWeightedRate
  rw [hz.derivWithin (uniqueDiffOn_Icc hT t ht),norm_mul,pointPhase_norm,one_mul]
  refine (norm_sub_le ..).trans ?_
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_div,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  have hD := lift_divergence_le H (B.point t p.1 p.2)
  exact (add_le_add hzB (mul_le_mul (div_le_div_of_nonneg_right hD (by norm_num)) h.value (norm_nonneg _) (by positivity))).trans_eq (by ring)

/-- The four coefficient paths in the commutator expansion have differentiable time slices. -/
def commutatorPaths (B : FilamentData) (i : Fin 2) (p : Q) : Fin 4 → ℝ → ℂ :=
  ![centeredWeightedBasis B i p,centeredAxialFirst B i p,centeredAxialDrift B i p,centeredAxialSecond B i p]

theorem weighted_commutator_rate_split {w K P B μ}
    (hw : IsVortexProfile w) (H : ∀ t ∈ Icc 0 B.T, IsLiftBackground w K P B μ t)
    {t : ℝ} (ht : t ∈ Icc 0 B.T) (hm : B.ε^(3/4:ℝ) ≤ 1/2)
    {a : ℝ → ℝ²} (ha : ContDiff ℝ ∞ a) (hp : Periodic a B.L)
    (s : ℝ) {y : ℝ²} (hy : y ∈ ball 0 B.R)
    (hD : ∀ i j, DifferentiableWithinAt ℝ (commutatorPaths B i (s,y) j) (Icc 0 B.T) t) :
    let p : Q := (s,y)
    let b (s : ℝ) := B.ε • deriv a s
    let Z (i : Fin 2) (j : Fin 4) := chartWeightedRate B t p (commutatorPaths B i p j)
    (B.area t s y : ℂ)*movingDeriv B.T B.Y B.θ (jacobiComm B a) (B.point t s y) t =
      ∑ i : Fin 2, ((a s i : ℂ)*Z i 0+(b s i : ℂ)*(Z i 1+Z i 2)-(deriv b s i : ℂ)*Z i 3) := by
  intro p b Z
  let S := Icc 0 B.T
  let F (i : Fin 2) (j : Fin 4) := commutatorPaths B i p j
  let G (i : Fin 2) (r : ℝ) := (a s i : ℂ)*F i 0 r+(b s i : ℂ)*(F i 1 r+F i 2 r)-(deriv b s i : ℂ)*F i 3 r
  let g (r : ℝ) := G 0 r+G 1 r
  have Ht := H t ht
  have hf (i : Fin 2) (j : Fin 4) := (hD i j).hasDerivWithinAt
  have hG (i : Fin 2) : HasDerivWithinAt (G i) ((a s i:ℂ)*derivWithin (F i 0) S t+
      (b s i:ℂ)*(derivWithin (F i 1) S t+derivWithin (F i 2) S t)-(deriv b s i:ℂ)*derivWithin (F i 3) S t) S t :=
    (((hf i 0).const_mul (a s i:ℂ)).add (((hf i 1).add (hf i 2)).const_mul (b s i:ℂ))).sub
      ((hf i 3).const_mul (deriv b s i:ℂ))
  have hg := (hG 0).add (hG 1)
  have he (r : ℝ) (hr : r ∈ S) : (B.area r s y:ℂ)*jacobiComm B a (B.point r s y) r = pointPhase B p r*g r := by
    have h := centered_weighted_comm_split hw (H r hr) hm ha hp s hy
    dsimp only at h
    rw [Fin.sum_univ_two] at h
    exact h
  have h := weighted_movingDeriv_eq H ht (jacobiComm_slab H ht ha hp).1 s hy hg he
  rw [h,Fin.sum_univ_two]
  dsimp only [Z,chartWeightedRate,G,F,p,S,Pi.add_apply]
  ring

end GPFilament.LiftRate

end
