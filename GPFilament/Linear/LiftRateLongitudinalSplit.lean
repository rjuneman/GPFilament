/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.LiftRateLongitudinalFormula
import GPFilament.Linear.LiftStaticLiftBounds
import GPFilament.Linear.LiftStaticTangentDrift
import GPFilament.Linear.LiftStaticCartOperator
import GPFilament.Linear.LiftTube
import GPFilament.Linear.LiftEnergyTangentBounds

/-! # The lift coefficient and its two axial derivatives in the commutator -/

@[expose] public noncomputable section

open Set Metric Function Filter
open scoped ContDiff Topology InnerProductSpace

namespace GPFilament.LiftRate

open LiftStatic LiftSize

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "Q" => ℝ × ℝ²
local notation "e" => fun i : Fin 2 ↦ (EuclideanSpace.single i (1 : ℝ) : ℝ²)

set_option maxHeartbeats 850000 in
theorem chartLongitudinal_split {w K P B μ t} (hw : IsVortexProfile w)
    (H : IsLiftBackground w K P B μ t) (hmod : B.ε^(3/4:ℝ) ≤ 1/2)
    {a : ℝ → ℝ²} (ha : ContDiff ℝ ∞ a) (hp : Periodic a B.L)
    (s : ℝ) {y : ℝ²} (hy : y ∈ ball 0 B.R) :
    let p : Q := (s,y)
    let f := basisLift B t
    let T := tangentDirection B t
    let V := (B.V · t) ∘ uncurry (B.point t)
    let g := inverseMetric B t
    let ℓ := B.cut ‖y‖
    chartLongitudinal B t (B.lift t a ∘ uncurry (B.point t)) p =
      ∑ i : Fin 2, ((a s i : ℂ)*chartLongitudinal B t (f i) p+
        (deriv a s i : ℂ)*((2*g p : ℝ) • (along T (f i) p-Complex.I*(ℓ:ℂ)*((along T V p/V p).im:ℂ)*f i p)+
          along T g p • f i p)+
        (deriv (deriv a) s i : ℂ)*(g p^2 • f i p)) := by
  intro p f T V g ℓ
  have Hs := H.toIsRateBackground.toIsStaticBackground
  have ht := H.scales.2.2.2.2.2.2.2.2
  have hR : ‖p.2‖ < Regional.radius B := by rw [Regional.radius,LiftGeometry.radius_eq]; linarith [mem_ball_zero_iff.mp hy,LiftGeometry.radius_pos H.toIsMovingTube]
  have hT : ContDiffAt ℝ ∞ T p :=
    (smoothTangentDirection_smooth Hs).contDiffAt.congr_of_eventuallyEq (tangentDirection_eq_nhds Hs hR).symm
  have hV : DifferentiableAt ℝ V p :=
    ((Regional.slice_smooth Hs).comp (Regional.point_smooth Hs)).differentiable (by simp) p
  have hn : B.cut ‖p.2‖ ≠ 0 → B.V (B.point t p.1 p.2) t ≠ 0 := by
    intro hn
    obtain ⟨m,hm,hV⟩ := Regional.lower_V_off_core hw
    have hdist : B.r₁ ≤ B.dist t (B.point t p.1 p.2) := by
      rw [Regional.dist_point Hs _ hR]
      exact le_of_not_ge (fun hr ↦ hn (Regional.cut_zero Hs (norm_nonneg _) hr))
    exact norm_pos_iff.mp (hm.trans_le (hV Hs hmod _ hdist))
  have hf (i : Fin 2) : ContDiff ℝ ∞ (f i) :=
    (lift_contDiff_slice H.toIsMovingTube ht contDiff_const (fun _ ↦ rfl)).comp (Regional.point_smooth Hs)
  have haD (i : Fin 2) : ContDiff ℝ ∞ (fun u ↦ a u i) :=
    (EuclideanSpace.proj i : ℝ² →L[ℝ] ℝ).contDiff.comp ha
  have hterm (i : Fin 2) : ContDiffAt ℝ ∞ (fun q : Q ↦ a q.1 i • f i q) p :=
    (((haD i).comp contDiff_fst).smul (hf i)).contDiffAt
  have hsum : B.lift t a ∘ uncurry (B.point t) =ᶠ[𝓝 p] fun q ↦ a q.1 0 • f 0 q+a q.1 1 • f 1 q := by
    filter_upwards [continuous_snd.continuousAt.eventually (isOpen_ball.mem_nhds hy)] with q hq
    have he := ((lift_tube H.toIsMovingTube ht hp).1 q.1 q.2 hq).2
    rw [Fin.sum_univ_two,← basisLift_eq H.toIsMovingTube ht 0 q.1 hq,← basisLift_eq H.toIsMovingTube ht 1 q.1 hq] at he
    rcases q with ⟨s',y'⟩
    change B.lift t a (B.point t s' y') = _
    simpa only [Complex.real_smul,f] using he
  have ha₁ (i : Fin 2) (u : ℝ) : deriv (fun v ↦ a v i) u = deriv a u i :=
    (((EuclideanSpace.proj i : ℝ² →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt u
      (ha.differentiable (by simp) u).hasDerivAt).deriv)
  have ha₂ (i : Fin 2) (u : ℝ) : deriv (deriv (fun v ↦ a v i)) u = deriv (deriv a) u i := by
    rw [funext (ha₁ i)]
    exact (((EuclideanSpace.proj i : ℝ² →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt u
      ((ha.deriv' (n := ∞)).differentiable (by simp) u).hasDerivAt).deriv)
  rw [chartLongitudinal_congr hsum,chartLongitudinal_add hT (hterm 0) (hterm 1) hV hn,Fin.sum_univ_two]
  have he (i : Fin 2) := chartLongitudinal_coeff Hs hR ((hf i).contDiffAt (x := p)) (haD i) hn
  have he₀ := he 0
  have he₁ := he 1
  dsimp only at he₀ he₁
  rw [ha₂ 0,ha₁ 0] at he₀
  rw [ha₂ 1,ha₁ 1] at he₁
  rw [he₀,he₁]
  dsimp only [p,T,V,g,ℓ]
  simp only [Complex.real_smul,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_ofNat]
  ring

end GPFilament.LiftRate

end
