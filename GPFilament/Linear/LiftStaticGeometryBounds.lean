/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.LiftStaticTangentSquare
import GPFilament.Linear.LiftGramArea
import Mathlib.Analysis.Calculus.Deriv.Inv

/-! # Bounds for the curvature and metric coefficients in the tube -/

@[expose] public noncomputable section

open Set Metric Function
open scoped ContDiff InnerProductSpace

namespace GPFilament.LiftStatic

open LiftSize

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "Q" => ℝ × ℝ²

def tubeCurvature (B : FilamentData) (t : ℝ) : ℝ → ℝ² :=
  normalCurvature (Regional.lam B t) (B.curve t) (B.e₁ · t) (B.e₂ · t)

def inverseMetric (B : FilamentData) (t : ℝ) (p : Q) : ℝ :=
  (Regional.lam B t * tubeMetric B t p)⁻¹

theorem tubeCurvature_deriv_bound {w K P B μ t} (H : IsLiftBackground w K P B μ t) (s : ℝ) :
    ‖deriv (tubeCurvature B t) s‖ ≤ 4 * K ^ 4 * B.ε := by
  let γ := (B.γ · t)
  let e (i : Fin 2) : ℝ → ℝ³ := if i = 0 then (B.e₁ · t) else (B.e₂ · t)
  let speed₀ := speed B.γ t
  let S := B.ε / speed₀ ^ 2
  have Hs := H.toIsRateBackground.toIsStaticBackground
  have hK := zero_lt_one.trans_le (gram_background_K H)
  have he := H.scales.2.2.2.1
  have hsp := gram_speed_pos H
  have ht := H.scales.2.2.2.2.2.2.2.2
  have hγ : ContDiff ℝ ∞ γ := contDiffOn_univ.mp <|
    (H.frameSmooth B.γ (by simp)).comp (contDiff_id.prodMk contDiff_const).contDiffOn
      (fun z hz ↦ ⟨hz,ht⟩)
  have he' (i : Fin 2) : ContDiff ℝ ∞ (e i) := by
    fin_cases i
    · exact H.tube.framed.smooth_fst
    · exact H.tube.framed.smooth_snd
  have hγ₂ : ContDiff ℝ ∞ (deriv (deriv γ)) := (hγ.deriv' (n := ∞)).deriv' (n := ∞)
  have hγb₂ : ‖deriv (deriv γ) s‖ ≤ K := by
    simpa only [iteratedDerivWithin_zero,iteratedDeriv_succ,iteratedDeriv_zero] using
      H.curveJets B.γ (by simp) 2 (by decide) 0 (by decide) s
  have hγb₃ : ‖deriv (deriv (deriv γ)) s‖ ≤ K := by
    simpa only [iteratedDerivWithin_zero,iteratedDeriv_succ,iteratedDeriv_zero] using
      H.curveJets B.γ (by simp) 3 (by decide) 0 (by decide) s
  have heb (i : Fin 2) : ‖e i s‖ ≤ K ∧ ‖deriv (e i) s‖ ≤ K := by
    have h {f : ℝ → ℝ → ℝ³} (hf : f ∈ ({B.γ,B.e₁,B.e₂} : Set (ℝ → ℝ → ℝ³))) :
        ‖f s t‖ ≤ K ∧ ‖deriv (f · t) s‖ ≤ K :=
      ⟨by simpa only [iteratedDerivWithin_zero,iteratedDeriv_zero] using H.curveJets f hf 0 (by decide) 0 (by decide) s,
        by simpa only [iteratedDerivWithin_zero,iteratedDeriv_one] using H.curveJets f hf 1 (by decide) 0 (by decide) s⟩
    fin_cases i
    · exact h (f := B.e₁) (by simp)
    · exact h (f := B.e₂) (by simp)
  have hκ : tubeCurvature B t = fun u ↦ WithLp.toLp 2 (fun i ↦
      S * ⟪deriv (deriv γ) u,e i u⟫_ℝ) := by
    funext u
    ext i
    have hc : deriv (deriv (B.curve t)) u = B.ε⁻¹ • deriv (deriv γ) u := by
      change deriv (deriv (B.ε⁻¹ • γ)) u = _
      have h₁ : deriv (B.ε⁻¹ • γ) = B.ε⁻¹ • deriv γ :=
        funext fun z ↦ deriv_const_smul B.ε⁻¹ (hγ.differentiable (by simp) z)
      rw [h₁]
      exact deriv_const_smul B.ε⁻¹ ((hγ.deriv' (n := ∞)).differentiable (by simp) u)
    have hcomp (i : Fin 2) : (tubeCurvature B t u) i =
        S * ⟪deriv (deriv γ) u,e i u⟫_ℝ := by
      fin_cases i
      · change ⟪deriv (deriv (B.curve t)) u,B.e₁ u t⟫_ℝ / (Regional.lam B t) ^ 2 = _
        rw [hc,real_inner_smul_left]
        change B.ε⁻¹ * ⟪deriv (deriv γ) u,B.e₁ u t⟫_ℝ / (speed₀ / B.ε) ^ 2 =
          S * ⟪deriv (deriv γ) u,B.e₁ u t⟫_ℝ
        dsimp only [S,speed₀]
        field_simp [he.ne',hsp.ne']
      · change ⟪deriv (deriv (B.curve t)) u,B.e₂ u t⟫_ℝ / (Regional.lam B t) ^ 2 = _
        rw [hc,real_inner_smul_left]
        change B.ε⁻¹ * ⟪deriv (deriv γ) u,B.e₂ u t⟫_ℝ / (speed₀ / B.ε) ^ 2 =
          S * ⟪deriv (deriv γ) u,B.e₂ u t⟫_ℝ
        dsimp only [S,speed₀]
        field_simp [he.ne',hsp.ne']
    exact hcomp i
  let q (i : Fin 2) := S * (⟪deriv (deriv (deriv γ)) s,e i s⟫_ℝ +
    ⟪deriv (deriv γ) s,deriv (e i) s⟫_ℝ)
  have hd (i : Fin 2) : HasDerivAt (fun z ↦ S * ⟪deriv (deriv γ) z,e i z⟫_ℝ) (q i) s := by
    have h := (((hγ₂.differentiable (by simp) s).hasDerivAt).inner ℝ
      ((he' i).differentiable (by simp) s).hasDerivAt).const_mul S
    convert h using 1
    unfold q
    ring
  have hd' : HasDerivAt (tubeCurvature B t) (WithLp.toLp 2 q) s := by
    rw [hκ]
    have h := hasDerivAt_pi.mpr hd
    exact (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s h
  have hS : 0 ≤ S := by dsimp only [S]; positivity
  have hS' : S ≤ B.ε * K ^ 2 := by
    have hs : speed₀⁻¹ ≤ K := by
      have hh := (inv_le_inv₀ hsp (inv_pos.mpr hK)).2 H.speed_mem.1
      rwa [inv_inv] at hh
    unfold S
    rw [div_eq_mul_inv,← inv_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (inv_nonneg.mpr hsp.le) hs 2) he.le
  have hq (i : Fin 2) : |q i| ≤ 2 * K ^ 4 * B.ε := by
    have hin {v u : ℝ³} (hv : ‖v‖ ≤ K) (hu : ‖u‖ ≤ K) :
        |⟪v,u⟫_ℝ| ≤ K * K := (abs_real_inner_le_norm _ _).trans
          (mul_le_mul hv hu (norm_nonneg _) hK.le)
    unfold q
    rw [abs_mul,abs_of_nonneg hS]
    exact (mul_le_mul hS' ((abs_add_le ..).trans (add_le_add
      (hin hγb₃ (heb i).1) (hin hγb₂ (heb i).2))) (abs_nonneg _) (by positivity)).trans_eq (by ring)
  rw [hd'.deriv]
  have hsum : WithLp.toLp 2 q = ∑ i : Fin 2, EuclideanSpace.single i (q i) := by
    ext i
    fin_cases i <;> simp [Fin.sum_univ_two,EuclideanSpace.single]
  rw [hsum]
  refine (norm_sum_le _ _).trans ?_
  simpa only [Fin.sum_univ_two,PiLp.norm_single,Real.norm_eq_abs] using
    (add_le_add (hq 0) (hq 1)).trans_eq (by ring :
      2 * K ^ 4 * B.ε + 2 * K ^ 4 * B.ε = 4 * K ^ 4 * B.ε)

theorem inverseMetric_bound {w K P B μ t} (H : IsLiftBackground w K P B μ t)
    {p : Q} (hp : ‖p.2‖ ≤ Regional.radius B) :
    0 < inverseMetric B t p ∧ inverseMetric B t p ≤ 2 * K * B.ε ∧
      B.ε ≤ (3 * K / 2) * inverseMetric B t p := by
  let h := tubeMetric B t p
  let l := Regional.lam B t
  have hK := zero_lt_one.trans_le (gram_background_K H)
  have hε := H.scales.2.2.2.1
  have hl := H.tube.framed.pos
  have hH := Exterior.tubeFactor_bounds H.tube p.1 hp
  have hH₀ := (by norm_num : (0 : ℝ) < 1 / 2).trans_le hH.1
  have he : l * h = speed B.γ t * h / B.ε := by dsimp only [l,Regional.lam]; ring
  change _ ∧ (l * h)⁻¹ ≤ _ ∧ B.ε ≤ _ * (l * h)⁻¹
  refine ⟨inv_pos.mpr (mul_pos hl hH₀),?_⟩
  rw [he,inv_div]
  have hsp := gram_speed_pos H
  have hc : 0 < speed B.γ t * h := mul_pos hsp hH₀
  constructor
  · apply (div_le_iff₀ hc).2
    have hb : (2 * K)⁻¹ ≤ speed B.γ t * h := by
      calc
        _ = K⁻¹ * (1 / 2) := by field_simp [hK.ne']
        _ ≤ _ := mul_le_mul H.speed_mem.1 hH.1 (by norm_num) hsp.le
    have hh := mul_le_mul_of_nonneg_left hb (show 0 ≤ 2 * K * B.ε by positivity)
    have hcancel : (2 * K * B.ε) * (2 * K)⁻¹ = B.ε := by field_simp [hK.ne']
    rwa [hcancel] at hh
  · rw [← mul_div_assoc]
    apply (le_div_iff₀ hc).2
    have hb := mul_le_mul H.speed_mem.2 hH.2 hH₀.le hK.le
    exact (mul_le_mul_of_nonneg_left hb hε.le).trans_eq (by ring)

theorem connection_deriv_bound {w K P B μ t} (H : IsLiftBackground w K P B μ t) (s : ℝ) :
    |deriv (frameConnection (B.e₁ · t) (B.e₂ · t)) s| ≤ 2 * K ^ 2 := by
  let e := (B.e₁ · t)
  let f := (B.e₂ · t)
  have he := H.tube.framed.smooth_fst
  have hf := H.tube.framed.smooth_snd
  have he' := (he.deriv' (n := ∞)).differentiable (by simp) s
  have hf' := hf.differentiable (by simp) s
  have h := (he'.hasDerivAt.inner ℝ hf'.hasDerivAt).deriv
  change deriv (frameConnection e f) s = _ at h
  change |deriv (frameConnection e f) s| ≤ _
  rw [h]
  have hK := (H.scales.1.trans_le H.scales.2.1).le
  have hb (g : ℝ → ℝ → ℝ³) (hg : g ∈ ({B.γ,B.e₁,B.e₂} : Set (ℝ → ℝ → ℝ³))) (k : ℕ) (hk : k ≤ 2) :
      ‖iteratedDeriv k (g · t) s‖ ≤ K := by
    simpa only [iteratedDerivWithin_zero] using H.curveJets g hg k (by omega) 0 (by decide) s
  have hA := hb B.e₁ (by simp) 2 (by decide)
  have hB := hb B.e₂ (by simp) 0 (by decide)
  have hC := hb B.e₁ (by simp) 1 (by decide)
  have hD := hb B.e₂ (by simp) 1 (by decide)
  simp only [iteratedDeriv_succ,iteratedDeriv_zero] at hA hB hC hD
  have hb' {v u : ℝ³} (hv : ‖v‖ ≤ K) (hu : ‖u‖ ≤ K) : |⟪v,u⟫_ℝ| ≤ K * K :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul hv hu (norm_nonneg _) hK)
  exact ((abs_add_le ..).trans (add_le_add (hb' hC hD) (hb' hA hB))).trans_eq (by ring : K * K + K * K = 2 * K ^ 2)

theorem horizontal_metric_eq {w K B t} (H : IsStaticBackground w K B t) (p : Q) :
    let k := tubeCurvature B t
    let α := frameConnection (B.e₁ · t) (B.e₂ · t) p.1
    along (horizontal (B.e₁ · t) (B.e₂ · t)) (tubeMetric B t) p =
      -⟪deriv k p.1,p.2⟫_ℝ + α * ⟪k p.1,normalRotation p.2⟫_ℝ := by
  intro k α
  have hk : ContDiff ℝ ∞ k := by
    have hh := (H.tube.framed.smooth.deriv' (n := ∞)).deriv' (n := ∞)
    apply PiLp.contDiff_toLp.comp
    exact contDiff_pi.mpr fun i ↦ by
      fin_cases i
      · exact (hh.inner ℝ H.tube.framed.smooth_fst).div_const _
      · exact (hh.inner ℝ H.tube.framed.smooth_snd).div_const _
  have hkp := ((hk.differentiable (by simp) p.1).hasFDerivAt.comp p
    (ContinuousLinearMap.fst ℝ ℝ ℝ²).hasFDerivAt)
  have hy := (ContinuousLinearMap.snd ℝ ℝ ℝ²).hasFDerivAt (x := p)
  have hd := ((hkp.inner ℝ hy).const_sub (1 : ℝ)).fderiv
  change fderiv ℝ (tubeMetric B t) p = _ at hd
  unfold along
  rw [hd]
  simp only [FunLike.coe_neg,Pi.neg_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.prod_apply,
    fderivInnerCLM_apply]
  change -(⟪k p.1,(-α) • Exterior.quarterTurn p.2⟫_ℝ +
    ⟪fderiv ℝ k p.1 (1 : ℝ),p.2⟫_ℝ) = _
  rw [fderiv_apply_one_eq_deriv,real_inner_smul_right,normalRotation_eq]
  ring

theorem horizontal_inverseMetric_eq {w K B t} (H : IsStaticBackground w K B t)
    {p : Q} (hp : ‖p.2‖ ≤ Regional.radius B) :
    let X := horizontal (B.e₁ · t) (B.e₂ · t)
    along X (inverseMetric B t) p =
      -(inverseMetric B t p / tubeMetric B t p) * along X (tubeMetric B t) p := by
  intro X
  have hH := tubeMetric_pos H hp
  have hL := H.tube.framed.pos
  have hl : HasDerivAt (fun r : ℝ ↦ p + r • X p) (X p) 0 :=
    (by simpa only [one_smul,id_eq] using ((hasDerivAt_id (0 : ℝ)).smul_const (X p)).const_add p)
  have hM := (((tubeMetric_smooth H).differentiable (by simp) p).hasFDerivAt.comp_hasDerivAt_of_eq
    (0 : ℝ) hl (by simp))
  have hlM : Regional.lam B t * tubeMetric B t (p + (0 : ℝ) • X p) ≠ 0 := by
    simpa only [zero_smul,add_zero] using mul_ne_zero hL.ne' hH.ne'
  have hg := ((hM.const_mul (Regional.lam B t)).inv hlM).deriv
  have hG : DifferentiableAt ℝ (inverseMetric B t) p :=
    ((contDiff_const.mul (tubeMetric_smooth H)).contDiffAt.inv
      (mul_ne_zero hL.ne' hH.ne')).differentiableAt (by simp)
  have hh := (hG.hasFDerivAt.comp_hasDerivAt_of_eq 0 hl (by simp)).deriv
  have he : deriv (fun r : ℝ ↦ inverseMetric B t (p + r • X p)) 0 = along X (inverseMetric B t) p := hh
  rw [← he]
  change deriv (fun r : ℝ ↦ (Regional.lam B t * tubeMetric B t (p + r • X p))⁻¹) 0 = _
  change deriv (fun r : ℝ ↦ (Regional.lam B t * tubeMetric B t (p + r • X p))⁻¹) 0 = _ at hg
  rw [hg]
  simp only [Function.comp_apply,zero_smul,add_zero]
  change -(Regional.lam B t * along X (tubeMetric B t) p) /
    (Regional.lam B t * tubeMetric B t p) ^ 2 = _
  unfold inverseMetric
  field_simp [hL.ne',hH.ne']

theorem along_horizontal_inverseMetric_bound {w K P B μ t} (H : IsLiftBackground w K P B μ t)
    {p : Q} (hp : ‖p.2‖ ≤ Regional.radius B) :
    |along (horizontal (B.e₁ · t) (B.e₂ · t)) (inverseMetric B t) p| ≤
      (16 * K ^ 5 + 4 * K ^ 3) * B.ε ^ 2 * ‖p.2‖ := by
  let k := tubeCurvature B t
  let g := inverseMetric B t p
  let h := tubeMetric B t p
  have he := H.scales.2.2.2.1
  have hK := zero_lt_one.trans_le (gram_background_K H)
  have hg := inverseMetric_bound H hp
  have hh : 1 / 2 ≤ h := (Exterior.tubeFactor_bounds H.tube p.1 hp).1
  have hh' := (by norm_num : (0 : ℝ) < 1 / 2).trans_le hh
  have hkh := H.curvature p.1
  have hα := H.connection p.1
  have hD := tubeCurvature_deriv_bound H p.1
  have hT : |along (horizontal (B.e₁ · t) (B.e₂ · t)) (tubeMetric B t) p| ≤
      (4 * K ^ 4 + K ^ 2) * B.ε * ‖p.2‖ := by
    rw [horizontal_metric_eq H.toIsRateBackground.toIsStaticBackground]
    refine ((abs_add_le ..).trans ?_).trans_eq
      (by ring : (4 * K ^ 4 * B.ε) * ‖p.2‖ + K * (K * B.ε * ‖p.2‖) =
        (4 * K ^ 4 + K ^ 2) * B.ε * ‖p.2‖)
    rw [abs_neg,abs_mul]
    have h₀ := (abs_real_inner_le_norm (deriv k p.1) p.2).trans
      (mul_le_mul_of_nonneg_right hD (norm_nonneg _))
    have h₁ := (abs_real_inner_le_norm (k p.1) (normalRotation p.2)).trans
      (mul_le_mul_of_nonneg_right hkh (norm_nonneg _))
    rw [show ‖normalRotation p.2‖ = ‖p.2‖ by rw [normalRotation_eq,Exterior.norm_quarterTurn]] at h₁
    exact add_le_add h₀ (mul_le_mul hα h₁ (abs_nonneg _) hK.le)
  rw [horizontal_inverseMetric_eq H.toIsRateBackground.toIsStaticBackground hp]
  rw [abs_mul,abs_neg,abs_of_pos (div_pos hg.1 hh')]
  have hdiv : g / h ≤ 4 * K * B.ε := by
    calc
      _ ≤ (2 * K * B.ε) / h := div_le_div_of_nonneg_right hg.2.1 hh'.le
      _ ≤ (2 * K * B.ε) / (1 / 2) := div_le_div_of_nonneg_left (by positivity) (by norm_num) hh
      _ = _ := by ring
  exact (mul_le_mul hdiv hT (abs_nonneg _) (by positivity)).trans_eq (by ring)

end GPFilament.LiftStatic

end
