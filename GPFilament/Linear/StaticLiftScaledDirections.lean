/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.StaticLiftChartJets
public import GPFilament.Linear.StaticLiftSpatialIdentity
public import GPFilament.Linear.LiftStaticGeometryBounds
import GPFilament.Linear.LiftStaticCommutator
import GPFilament.Linear.LiftStaticAngularBounds
import GPFilament.Linear.LiftTube

/-! # The tangent field and its normal commutator in a dilated chart -/

@[expose] public noncomputable section

open Set Metric Function Filter
open scoped ContDiff InnerProductSpace Topology

namespace GPFilament.StaticLift

open LiftStatic LiftSize

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "Q" => ℝ × ℝ²

def scaledDirection (d : ℝ) (y : ℝ²) (X : Q → Q) (p : Q) : Q :=
  ((X (dilatedChart d y p)).1,d⁻¹ • (X (dilatedChart d y p)).2)

theorem along_scaledDirection {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {d : ℝ} (hd : d ≠ 0) {y : ℝ²} {p : Q} {X : Q → Q} {f : Q → E}
    (hf : DifferentiableAt ℝ f (dilatedChart d y p)) :
    along (scaledDirection d y X) (f ∘ dilatedChart d y) p = along X f (dilatedChart d y p) := by
  let L : Q →L[ℝ] Q := (ContinuousLinearMap.fst ℝ ℝ ℝ²).prod (d • ContinuousLinearMap.snd ℝ ℝ ℝ²)
  have hD : HasFDerivAt (dilatedChart d y) L p :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ²).hasFDerivAt.prodMk
      (((ContinuousLinearMap.snd ℝ ℝ ℝ²).hasFDerivAt.const_smul d).const_add y)
  unfold along
  rw [(hf.hasFDerivAt.comp p hD).fderiv]
  change fderiv ℝ f (dilatedChart d y p) (L (scaledDirection d y X p)) = _
  congr 1
  ext <;> simp [L,scaledDirection,smul_smul,mul_inv_cancel₀ hd]

namespace JetAt

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {p : Q} {f : Q → E} {g : Q → F} {m : ℕ} {A B : ℝ}

theorem one (hf : ContDiffAt ℝ ∞ f p) (hV : ‖f p‖ ≤ A) (hD : ‖_root_.fderiv ℝ f p‖ ≤ A) :
    JetAt 1 f p A := by
  refine ⟨hf,fun n hn ↦ ?_⟩
  interval_cases n
  · simpa only [norm_iteratedFDeriv_zero] using hV
  · simpa only [norm_iteratedFDeriv_one] using hD

theorem const (a : E) (p : Q) (m : ℕ) : JetAt m (fun _ ↦ a) p ‖a‖ := by
  refine ⟨contDiffAt_const,fun i hi ↦ ?_⟩
  cases i with
  | zero => simp
  | succ i => rw [iteratedFDeriv_succ_const,Pi.zero_apply,norm_zero]; positivity

theorem smul {u : Q → ℝ} (hu : JetAt m u p A) (hv : JetAt m f p B) :
    JetAt m (fun q ↦ u q • f q) p ((2:ℝ)^m*A*B) :=
  (hu.bilinear hv (ContinuousLinearMap.lsmul ℝ ℝ)).mono le_rfl
    ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right ContinuousLinearMap.opNorm_lsmul_le (by positivity))
      hu.nonneg) hv.nonneg).trans_eq (by ring))

theorem const_smul (c : ℝ) (h : JetAt m f p A) : JetAt m (fun q ↦ c • f q) p (|c| * A) :=
  (h.clm (c • ContinuousLinearMap.id ℝ E)).mono le_rfl (by
    rw [norm_smul,Real.norm_eq_abs]
    have hn : ‖ContinuousLinearMap.id ℝ E‖ ≤ 1 := ContinuousLinearMap.norm_id_le
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hn (abs_nonneg _)) h.nonneg).trans_eq (by ring))

theorem prod {m : ℕ} (hf : JetAt m f p A) (hg : JetAt m g p B) :
    JetAt m (fun q ↦ (f q,g q)) p (max A B) := by
  refine ⟨hf.smooth.prodMk hg.smooth,fun i hi ↦ ?_⟩
  rw [iteratedFDeriv_prodMk hf.smooth hg.smooth (by simp)]
  refine ContinuousMultilinearMap.opNorm_le_bound (hf.nonneg.trans (le_max_left _ _)) fun u ↦ ?_
  rw [ContinuousMultilinearMap.prod_apply,Prod.norm_def,max_le_iff]
  exact ⟨ContinuousMultilinearMap.le_of_opNorm_le ((hf.bound i hi).trans (le_max_left _ _)) u,
    ContinuousMultilinearMap.le_of_opNorm_le ((hg.bound i hi).trans (le_max_right _ _)) u⟩

theorem inv_one {u : Q → ℝ} (hu : JetAt 1 u p A) (h : (1:ℝ)/2 ≤ u p) :
    JetAt 1 (fun q ↦ (u q)⁻¹) p (2+4*A) := by
  have hp := (by norm_num : (0:ℝ) < 1/2).trans_le h
  have H := ((hasDerivAt_inv hp.ne').hasFDerivAt.comp p (hu.smooth.differentiableAt (by simp)).hasFDerivAt)
  have hv : (u p)⁻¹ ≤ 2 := (inv_anti₀ (by norm_num : (0:ℝ) < 1/2) h).trans_eq (by norm_num)
  refine JetAt.one (hu.smooth.inv hp.ne') ?_ ?_
  · rw [Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp)]
    exact hv.trans (le_add_of_nonneg_right (by positivity [hu.nonneg]))
  · change ‖_root_.fderiv ℝ ((fun z : ℝ ↦ z⁻¹) ∘ u) p‖ ≤ _
    rw [H.fderiv]
    have hf : ‖_root_.fderiv ℝ u p‖ ≤ A := by simpa only [norm_iteratedFDeriv_one] using hu.bound 1 le_rfl
    refine (ContinuousLinearMap.opNorm_comp_le ..).trans ?_
    have hD : ‖ContinuousLinearMap.toSpanSingleton ℝ (-(u p ^ 2)⁻¹)‖ ≤ 4 := by
      rw [ContinuousLinearMap.norm_toSpanSingleton,Real.norm_eq_abs,abs_neg,abs_of_nonneg (by positivity),← inv_pow]
      exact (pow_le_pow_left₀ (inv_nonneg.mpr hp.le) hv 2).trans_eq (by norm_num)
    exact (mul_le_mul hD hf (norm_nonneg _) (by norm_num)).trans (by linarith)

end JetAt

theorem lifted_scalar_jet {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E}
    {s : ℝ} {M : ℝ} (hf : ContDiff ℝ ∞ f) (h₀ : ‖f s‖ ≤ M) (h₁ : ‖deriv f s‖ ≤ M) :
    JetAt 1 (f ∘ Prod.fst) (s,(0:ℝ²)) M := by
  refine JetAt.one (hf.comp contDiff_fst).contDiffAt h₀ ?_
  have h := (hf.differentiable (by simp) s).hasFDerivAt.comp (s,(0:ℝ²))
    (ContinuousLinearMap.fst ℝ ℝ ℝ²).hasFDerivAt
  change ‖fderiv ℝ (f ∘ ⇑(ContinuousLinearMap.fst ℝ ℝ ℝ²)) (s,(0:ℝ²))‖ ≤ _
  rw [h.fderiv]
  refine (ContinuousLinearMap.opNorm_comp_le ..).trans ?_
  rw [← norm_deriv_eq_norm_fderiv]
  exact (mul_le_of_le_one_right (norm_nonneg _) (ContinuousLinearMap.norm_fst_le ..)).trans h₁

theorem tubeCurvature_smooth {w K B t} (H : IsStaticBackground w K B t) :
    ContDiff ℝ ∞ (tubeCurvature B t) := by
  have hcc := (H.tube.framed.smooth.deriv' (n := ∞)).deriv' (n := ∞)
  apply PiLp.contDiff_toLp.comp
  exact contDiff_pi.mpr fun i ↦ by
    fin_cases i
    · exact (hcc.inner ℝ H.tube.framed.smooth_fst).div_const _
    · exact (hcc.inner ℝ H.tube.framed.smooth_snd).div_const _

theorem scaled_tangent_bracket {w K P B μ t} (H : IsLiftBackground w K P B μ t)
    {s : ℝ} {y : ℝ²} (hy : y ∈ ball 0 B.R) (a : ℝ²) (ha : ‖a‖ ≤ 1)
    (hd₁ : B.d ≤ 1/4) (he₁ : B.ε ≤ 1) :
    let d := 1+‖y‖
    let k := max 0 K
    let G := 2+4*(1+4*(k+4*k^4))
    let S := (k*G)* (1+2*(k+2*k^2))
    let J := 4*(k+4*k^4)*G*S + 2*k*G*(k+2*k^2)
    JetAt 1 (scaledDirection d y (tangentDirection B t)) (s,(0:ℝ²)) (2*S*B.ε) ∧
      JetAt 1 (scaledDirection d y (directionBracket (vertical a) (tangentDirection B t))) (s,(0:ℝ²))
        ((8*J+1)*B.ε/d) := by
  intro d k G S J
  let Cκ := k+4*k^4
  let Cα := k+2*k^2
  let κ := tubeCurvature B t
  let α := frameConnection (B.e₁ · t) (B.e₂ · t)
  let Z (q : Q) := d⁻¹ • y + q.2
  let m := tubeMetric B t ∘ dilatedChart d y
  let g := inverseMetric B t ∘ dilatedChart d y
  let T := tangentDirection B t
  have Hs := H.toIsRateBackground.toIsStaticBackground
  have hK : 0 ≤ K := zero_le_one.trans (gram_background_K H)
  have hk : k = K := max_eq_right hK
  have hd : 0 < d := by dsimp only [d]; positivity
  have hε := H.scales.2.2.2.1
  have hR : B.R < Regional.radius B := by
    have hh := LiftGeometry.radius_pos H.toIsMovingTube
    rw [Regional.radius,LiftGeometry.radius_eq]
    linarith only [hh]
  have hr := mem_ball_zero_iff.mp hy
  have hpoint : dilatedChart d y (s,(0:ℝ²)) = (s,y) := by simp [dilatedChart]
  have hZ : JetAt 1 Z (s,(0:ℝ²)) 1 := by
    have hZ' := (ContinuousLinearMap.snd ℝ ℝ ℝ²).hasFDerivAt (x := (s,(0:ℝ²)))
    refine JetAt.one (contDiff_const.add contDiff_snd).contDiffAt ?_ ?_
    · change ‖d⁻¹ • y+0‖ ≤ 1
      rw [add_zero,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hd.le),← div_eq_inv_mul]
      exact (div_le_one hd).2 (by dsimp only [d]; linarith)
    · have hZ'' : HasFDerivAt Z (ContinuousLinearMap.snd ℝ ℝ ℝ²) (s,(0:ℝ²)) := hZ'.const_add _
      rw [hZ''.fderiv]
      exact ContinuousLinearMap.norm_snd_le ..
  have hκ : JetAt 1 (κ ∘ Prod.fst) (s,(0:ℝ²)) (Cκ*B.ε) := by
    apply lifted_scalar_jet (tubeCurvature_smooth Hs)
    · exact (H.curvature s).trans (mul_le_mul_of_nonneg_right
        (by dsimp only [Cκ]; rw [hk]; exact le_add_of_nonneg_right (by positivity)) hε.le)
    · exact (tubeCurvature_deriv_bound H s).trans (mul_le_mul_of_nonneg_right
        (by dsimp only [Cκ]; rw [hk]; exact le_add_of_nonneg_left hK) hε.le)
  have hα : JetAt 1 (α ∘ Prod.fst) (s,(0:ℝ²)) Cα := by
    apply lifted_scalar_jet
    · exact (H.tube.framed.smooth_fst.deriv' (n := ∞)).inner ℝ H.tube.framed.smooth_snd
    · rw [Real.norm_eq_abs]
      exact (H.connection s).trans (by dsimp only [Cα]; rw [hk]; exact le_add_of_nonneg_right (by positivity))
    · rw [Real.norm_eq_abs]
      exact (connection_deriv_bound H s).trans (by dsimp only [Cα]; rw [hk]; exact le_add_of_nonneg_left hK)
  -- The factor d times curvature is bounded by the tube metric on the rescaled slice.
  have hdε : d*B.ε ≤ 1+4*B.d := by
    have hRε : B.R*B.ε = 4*B.d := by rw [FilamentData.R]; field_simp [hε.ne']
    have hεR := mul_le_mul_of_nonneg_right hr.le hε.le
    dsimp only [d]
    nlinarith only [hRε,hεR,he₁]
  have hmEq : m = fun q ↦ 1 - d * ⟪κ q.1,Z q⟫_ℝ := by
    funext q
    change 1 - ⟪κ q.1,y+d • q.2⟫_ℝ = _
    rw [← real_inner_smul_right]
    congr 2
    simp [Z,smul_add,smul_smul,mul_inv_cancel₀ hd.ne']
  have hm : JetAt 1 m (s,(0:ℝ²)) (1+2*Cκ*(1+4*B.d)) := by
    let L : ℝ² →L[ℝ] ℝ² →L[ℝ] ℝ := innerSL ℝ
    have hL : ‖L‖ ≤ 1 := norm_innerSL_le ℝ
    have h := (hκ.bilinear hZ L).mono le_rfl (show ‖L‖*(2:ℝ)^1*(Cκ*B.ε)*1 ≤ 2*(Cκ*B.ε) by
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hL (by norm_num)) hκ.nonneg) zero_le_one).trans_eq (by ring))
    have hh := h.const_smul (-d)
    have hA := (JetAt.const (1:ℝ) (s,(0:ℝ²)) 1).add hh
    refine (hA.mono le_rfl ?_).congr_nhds (Eventually.of_forall (fun q ↦ ?_))
    · rw [norm_one,abs_neg,abs_of_pos hd]
      have hCκ : 0 ≤ Cκ := by dsimp only [Cκ,k]; positivity
      have hh := mul_le_mul_of_nonneg_left hdε (show 0 ≤ 2*Cκ by positivity)
      linarith only [hh]
    · rw [hmEq]
      change _ = 1 + (-d) * ⟪κ q.1,Z q⟫_ℝ
      ring
  have hm₀ : (1:ℝ)/2 ≤ m (s,(0:ℝ²)) := by
    change _ ≤ tubeMetric B t (dilatedChart d y (s,(0:ℝ²)))
    rw [hpoint]
    exact (Exterior.tubeFactor_bounds H.tube s (hr.le.trans hR.le)).1
  let L₀ := 2+4*(1+2*Cκ*(1+4*B.d))
  have hi : JetAt 1 (fun q ↦ (m q)⁻¹) (s,(0:ℝ²)) L₀ := hm.inv_one hm₀
  have hsp := gram_speed_pos H
  have hspeed : (speed B.γ t)⁻¹ ≤ k := by
    rw [hk]
    exact (inv_anti₀ (inv_pos.mpr (zero_lt_one.trans_le (gram_background_K H))) H.speed_mem.1).trans_eq (inv_inv _)
  have hg : JetAt 1 g (s,(0:ℝ²)) (k*L₀*B.ε) := by
    refine ((hi.const_smul (B.ε*(speed B.γ t)⁻¹)).mono le_rfl ?_).congr_nhds (Eventually.of_forall (fun q ↦ ?_))
    · rw [abs_of_pos (mul_pos hε (inv_pos.mpr hsp))]
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hspeed hε.le) hi.nonneg).trans_eq (by ring)
    · change (Regional.lam B t * m q)⁻¹ = (B.ε*(speed B.γ t)⁻¹)*(m q)⁻¹
      rw [mul_inv,Regional.lam,div_eq_mul_inv,mul_inv,inv_inv]
      ring
  let U (q : Q) : Q := (1,-(α q.1) • normalRotation (Z q))
  have hZrot : JetAt 1 (normalRotation ∘ Z) (s,(0:ℝ²)) 1 :=
    (hZ.clm normalRotation).mono le_rfl (by
      rw [mul_one]
      exact normalRotation.opNorm_le_bound zero_le_one (fun u ↦ by rw [normalRotation_norm,one_mul]))
  have hU : JetAt 1 U (s,(0:ℝ²)) (1+2*Cα) := by
    have hneg : JetAt 1 (fun q : Q ↦ -(α q.1)) (s,(0:ℝ²)) Cα := by
      simpa only [abs_neg,abs_one,one_mul,neg_smul,one_smul,Function.comp_apply] using hα.const_smul (-1)
    have h := (JetAt.const (1:ℝ) (s,(0:ℝ²)) 1).prod (hneg.smul hZrot)
    refine (h.mono le_rfl ?_).congr_nhds (Eventually.of_forall (fun q ↦ ?_))
    · simp only [norm_one,pow_one,mul_one]
      exact max_le (le_add_of_nonneg_right (by dsimp only [Cα,k]; positivity)) (le_add_of_nonneg_left zero_le_one)
    · simp [U]
  let S₀ := k*L₀*(1+2*Cα)
  have hT : JetAt 1 (scaledDirection d y T) (s,(0:ℝ²)) (2*S₀*B.ε) := by
    refine ((hg.smul hU).mono le_rfl (by dsimp only [S₀]; norm_num; ring_nf; rfl)).congr_nhds ?_
    exact Eventually.of_forall (fun q ↦ by
      have hnorm : (dilatedChart d y q).2 = d • Z q := by
        simp [Z,dilatedChart,smul_add,smul_smul,mul_inv_cancel₀ hd.ne']
      unfold scaledDirection T tangentDirection
      rw [horizontal_eq_axial_angular]
      apply Prod.ext
      · simp [axialDirection,angularDirection,U,g,inverseMetric]
      · simp only [axialDirection,angularDirection,Prod.smul_def,Prod.sub_def]
        rw [hnorm,map_smul,zero_sub,← neg_smul]
        have hscalar : d⁻¹ * (g q * (-(α q.1) * d)) = g q * (-(α q.1)) := by
          field_simp [hd.ne']
        change d⁻¹ • (g q • (-(α q.1) • (d • normalRotation (Z q)))) =
          g q • (-(α q.1) • normalRotation (Z q))
        simp only [smul_smul,hscalar])
  let N := vertical a
  let K₀ (q : Q) := ⟪κ q.1,a⟫_ℝ
  have hka : JetAt 1 K₀ (s,(0:ℝ²)) (Cκ*B.ε) := by
    let L : ℝ² →L[ℝ] ℝ := innerSL ℝ a
    have h := hκ.clm L
    refine (h.mono le_rfl ?_).congr_nhds (Eventually.of_forall (fun q ↦ ?_))
    · have hL : ‖L‖ ≤ 1 := (innerSL_apply_norm ℝ a).trans_le ha
      exact (mul_le_mul_of_nonneg_right hL hκ.nonneg).trans_eq (one_mul _)
    · exact real_inner_comm _ _
  let b (q : Q) := K₀ q * (m q)⁻¹
  have hb : JetAt 1 b (s,(0:ℝ²)) (2*(Cκ*B.ε)*L₀) := by
    simpa only [pow_one,b,smul_eq_mul] using hka.smul hi
  let e (q : Q) : Q := (0,normalRotation a)
  have hE : JetAt 1 e (s,(0:ℝ²)) 1 := by
    have hn : ‖((0,normalRotation a) : Q)‖ ≤ 1 := by simp [Prod.norm_def,normalRotation_norm,ha]
    exact (JetAt.const _ _ 1).mono le_rfl hn
  let gα (q : Q) := -(d⁻¹ * (g q * α q.1))
  have hgα : JetAt 1 gα (s,(0:ℝ²)) (2*k*L₀*Cα*B.ε/d) := by
    have h := (hg.smul hα).const_smul (-d⁻¹)
    refine (h.mono le_rfl ?_).congr_nhds (Eventually.of_forall (fun q ↦ ?_))
    · rw [abs_neg,abs_of_pos (inv_pos.mpr hd)]
      simp only [pow_one,div_eq_mul_inv]
      ring_nf
      rfl
    · simp [gα,smul_eq_mul]
  have hB := (hb.smul hT).add ((hgα.smul hE))
  have hnear : ∀ᶠ q in 𝓝 (s,(0:ℝ²)), ‖(dilatedChart d y q).2‖ < Regional.radius B := by
    apply (continuous_norm.comp (dilatedChart_smooth d y).continuous.snd).continuousAt.eventually (p := fun r : ℝ ↦ r < Regional.radius B)
    exact (isOpen_Iio.mem_nhds (show ‖(dilatedChart d y (s,(0:ℝ²))).2‖ < Regional.radius B by rw [hpoint]; exact hr.trans hR))
  have hB' : JetAt 1 (scaledDirection d y (directionBracket N T)) (s,(0:ℝ²))
      (2*(2*(Cκ*B.ε)*L₀)*(2*S₀*B.ε)+2*(2*k*L₀*Cα*B.ε/d)) := by
    refine (hB.mono le_rfl (by simp only [pow_one,mul_one]; rfl)).congr_nhds ?_
    filter_upwards [hnear] with q hq
    unfold scaledDirection
    rw [normal_tangent_bracket Hs hq.le a]
    ext
    · simp [b,K₀,κ,m,div_eq_mul_inv,gα,e,vertical,tubeCurvature,Regional.lam,dilatedChart,T]
    · simp [b,K₀,κ,m,div_eq_mul_inv,gα,e,vertical,g,inverseMetric,α,smul_smul,
        smul_sub,smul_comm (d⁻¹),dilatedChart,tubeCurvature,Regional.lam,T]
      ring
  -- Use the small tube radius in the spatial application of this estimate.
  have hδε : d*B.ε ≤ 2 := hdε.trans (by linarith)
  have hiG : L₀ ≤ G := by
    have hc : 0 ≤ Cκ := by dsimp only [Cκ,k]; positivity
    dsimp only [L₀,G,Cκ] at *
    nlinarith only [mul_nonneg hc (show 0 ≤ 1-4*B.d by linarith)]
  have hsS : S₀ ≤ S := by dsimp only [S₀,S,Cα]; gcongr
  refine ⟨hT.mono le_rfl (by gcongr),hB'.mono le_rfl ?_⟩
  have hεd : B.ε ≤ 2/d := (le_div_iff₀ hd).2 (by simpa only [mul_comm] using hδε)
  have hh : B.ε*B.ε ≤ 2*B.ε/d := by
    exact (mul_le_mul_of_nonneg_left hεd hε.le).trans_eq (by ring)
  have hS₀ : 0 ≤ S₀ := by dsimp only [S₀,L₀,Cκ,Cα,k]; positivity [H.scales.2.2.2.2.1]
  calc
    _ = (8*Cκ*L₀*S₀)*(B.ε*B.ε) + (4*k*L₀*Cα)*(B.ε/d) := by ring
    _ ≤ (8*Cκ*G*S)*(2*B.ε/d) + (4*k*G*Cα)*(B.ε/d) := by gcongr
    _ = (16*Cκ*G*S + 4*k*G*Cα)*B.ε/d := by ring
    _ ≤ _ := by
      apply div_le_div_of_nonneg_right _ hd.le
      apply mul_le_mul_of_nonneg_right _ hε.le
      dsimp only [J,Cκ,Cα]
      have h : 0 ≤ 16*(k+4*k^4)*G*S+12*k*G*(k+2*k^2)+1 := by
        dsimp only [k,G,S]; positivity
      linarith only [h]

end GPFilament.StaticLift

end
