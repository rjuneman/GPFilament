/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.CycleField
public import GPFilament.Approximation.CutSourceTube
public import GPFilament.Approximation.CutSourceTubeAux
public import GPFilament.Approximation.CycleWaveExterior

/-! # The cut source of the next wave in the tube -/

@[expose] public noncomputable section

open Set Metric Function ContinuousLinearMap GLSolvability
open scoped ContDiff Topology

namespace GPFilament.Cycle

open PhaseKernel ProfileUpdate SymbolCalculus TubeStep CutSourceTube TubeComparison

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

theorem normalized_psi {w : ℝ → ℝ} {y : ℝ²} (hy : 2 ≤ ‖y‖) {κ Ξ : ℂ} {F : ℂ} :
    F / (Complex.I * (Complex.exp κ * (GLSolvability.vortex w y + coreCut y*Ξ) * Complex.exp
      ((1-coreCut y : ℝ)*(Ξ/GLSolvability.vortex w y)))) =
      (F / Complex.exp (κ+(1-coreCut y : ℝ)*(Ξ/GLSolvability.vortex w y))) /
        (Complex.I*GLSolvability.vortex w y) := by
  rw [coreCut_zero hy]
  simp only [Complex.ofReal_zero,zero_mul,add_zero,sub_zero,Complex.ofReal_one,one_mul,div_div,Complex.exp_add]
  congr 1
  ring

theorem residual_quotient {w : ℝ → ℝ} (hw : IsVortexProfile w) {S : StageSetting} {L : ℝ}
    {b : ℝ → Background} {Y : StageData} {Φ : ℝ → ℝ → ℝ² → ℝ} {βₐ : ℝ → ℝ → ℝ} {U : ℝ³ → ℝ → ℂ}
    (hU : IsStageField hw L b S Y Φ βₐ U) {v : ℝ × ℝ} (hv : v ∈ uSet (Icc 0 S.T))
    {y : ℝ²} (hy : y ∈ ball 0 S.R) (hy' : 2 ≤ ‖y‖) :
    gpResidual S.ε (S.c*S.T) U (stagePoint L b S Y v y) (S.c*v.2) /
      (Complex.I*U (stagePoint L b S Y v y) (S.c*v.2)) =
        GLSolvability.psi w (fieldResidual hw L b S Y Φ βₐ U v) y := by
  rw [hU v hv y hy]
  unfold GLSolvability.psi fieldResidual innerFactor logPart
  simpa only [mul_assoc] using (normalized_psi (w := w) (κ := stageExponent w L b S Y Φ βₐ v y)
    (Ξ := stageCorrection hw L b S Y v y) (F := gpResidual S.ε (S.c*S.T) U (stagePoint L b S Y v y) (S.c*v.2)) hy')

theorem slice_slab_bound {T : ℝ} (hT : 0 < T) {F : ℝ³ → ℝ × Unit → ℝ}
    {x : ℝ³} {t : ℝ} (ht : t ∈ Icc 0 T) (k : ℕ)
    (hF : ContDiffOn ℝ ∞ (uncurry F) (univ ×ˢ tubeTimes T)) :
    ‖iteratedFDerivWithin ℝ k (uncurry fun x t ↦ F x (t,())) (univ ×ˢ Icc 0 T) (x,t)‖ ≤
      ‖iteratedFDerivWithin ℝ k (uncurry F) (univ ×ˢ tubeTimes T) (x,t,())‖ := by
  let A := (fst ℝ ℝ³ ℝ).prod (addUnit.comp (snd ℝ ℝ³ ℝ))
  have hn : ‖addUnit‖ ≤ 1 := by
    refine addUnit.opNorm_le_bound zero_le_one fun t ↦ ?_
    change ‖((t,()) : ℝ × Unit)‖ ≤ 1*‖t‖
    simp [Prod.norm_def]
  have hA : ‖A‖ ≤ 1 := by
    refine A.opNorm_le_bound zero_le_one fun z ↦ ?_
    change max ‖z.1‖ ‖addUnit z.2‖ ≤ 1*‖z‖
    rw [one_mul]
    exact max_le (norm_fst_le z) ((addUnit.le_opNorm _).trans
      ((mul_le_of_le_one_left (norm_nonneg _) hn).trans (norm_snd_le z)))
  have hMap : MapsTo A (univ ×ˢ Icc 0 T) (univ ×ˢ tubeTimes T) :=
    fun z hz ↦ ⟨hz.1,hz.2,mem_univ _⟩
  have H := affine_iterated_bound (n := k) A.toContinuousAffineMap
    (uniqueDiffOn_univ.prod (time_unique hT)) (uniqueDiffOn_univ.prod (uniqueDiffOn_Icc hT))
    hMap (show (x,t) ∈ univ ×ˢ Icc 0 T from ⟨mem_univ _,ht⟩) (hF.of_le (by simp))
  exact H.trans (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hA))

theorem lifted_rate {T : ℝ} (hT : 0 < T) {H : ℝ³ → ℝ → ℝ}
    (hh : ContDiffOn ℝ ∞ (uncurry H) (univ ×ˢ Icc 0 T)) (x : ℝ³) {v : ℝ × Unit} (hv : v ∈ tubeTimes T) :
    fderivWithin ℝ (fun v : ℝ × Unit ↦ H x v.1) (tubeTimes T) v (1,0) = slabRate T H x v.1 := by
  have hSlice : ContDiffOn ℝ ∞ (H x) (Icc 0 T) :=
    hh.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun _ ht ↦ ⟨mem_univ _,ht⟩)
  have he := ((hSlice _ hv.1).differentiableWithinAt (by simp)).hasFDerivWithinAt
  have hm : MapsTo (fst ℝ ℝ Unit) (tubeTimes T) (Icc 0 T) := fun _ hq ↦ hq.1
  have h := he.comp v (fst ℝ ℝ Unit).hasFDerivAt.hasFDerivWithinAt hm
  change fderivWithin ℝ (H x ∘ Prod.fst) (tubeTimes T) v (1,0) = _
  rw [h.fderivWithin (time_unique hT v hv)]
  exact fderivWithin_derivWithin

theorem source_powers {ε A B c : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1)
    (hc : 0 < c) (he : c = ε*|Real.log ε|/√2) (hA : 0 ≤ A) (hB : 0 ≤ B) (J : ℕ) :
    (B*ε^(J+1)*A)*ε^(-((J:ℝ)-1)) = B*(ε^2*A) ∧
    (B*ε^(J+1)*A)*ε^(-((J:ℝ)-2)-2) +
      (B*ε^(J+1)*A)*ε^(-((J:ℝ)-1))*(1+|Real.log ε|/c) ≤ 4*B*(ε*A) := by
  have h₁ : ε^(J+1)*ε^(-((J:ℝ)-1)) = ε^2 := by
    rw [← Real.rpow_natCast ε,← Real.rpow_add hε]
    rw [show ((J+1:ℕ):ℝ) + -((J:ℝ)-1) = (2:ℕ) by push_cast; ring,Real.rpow_natCast]
  have h₂ : ε^(J+1)*ε^(-((J:ℝ)-2)-2) = ε := by
    rw [← Real.rpow_natCast ε,← Real.rpow_add hε]
    rw [show ((J+1:ℕ):ℝ) + (-((J:ℝ)-2)-2) = 1 by push_cast; ring,Real.rpow_one]
  have hl : |Real.log ε| / c = √2/ε := by
    apply (div_eq_div_iff hc.ne' hε.ne').mpr
    rw [he]
    field_simp [Real.sqrt_ne_zero'.mpr (by norm_num : (0:ℝ)<2)]
  have heq₁ : B*ε^(J+1)*A*ε^(-((J:ℝ)-1)) = B*(ε^2*A) := by
    rw [← h₁]; ring
  have heq₂ : B*ε^(J+1)*A*ε^(-((J:ℝ)-2)-2) = B*(ε*A) := by
    calc
      _ = B*(ε^(J+1)*ε^(-((J:ℝ)-2)-2)*A) := by ring
      _ = _ := by rw [h₂]
  refine ⟨heq₁,?_⟩
  rw [heq₁,heq₂,hl]
  have hs : √(2:ℝ) ≤ 2 := by
    have := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
    nlinarith [Real.sqrt_nonneg (2:ℝ)]
  calc
    _ = B*(ε*A)*(1+ε+√2) := by field_simp [hε.ne']; ring
    _ ≤ B*(ε*A)*4 := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = _ := by ring

set_option maxHeartbeats 1300000 in
theorem next_source_bounds {w : ℝ → ℝ} (hw : IsVortexProfile w) {L m₀ : ℝ}
    (hL : 0 < L) (hm₀ : 0 < m₀) (M : ℕ → ℝ) :
    ∃ d > 0, ∀ n J : ℕ, n+4 ≤ J → ∃ k p : ℕ, ∃ C : ℝ,
      ∀ {S : StageSetting} {b : ℝ → Background} {Y : StageData} {Γ : ℝ → ℝ → ℝ³}
        {Φ : ℝ → ℝ → ℝ² → ℝ} {βₐ : ℝ → ℝ → ℝ} {G A B : ℝ} {U : ℝ³ → ℝ → ℂ}
        {χ : ℝ³ → ℝ → ℝ},
      0 < S.T → 0 < S.c → S.ε ≤ 1/2 → 0 < S.ϱ → 0 ≤ A → 0 ≤ B →
      S.ε*S.R ≤ d → |Real.log S.ε| ≤ G → IsStageScale G S.ε S.R (tubeTimes S.T) →
      let γ (s : ℝ) (t : ℝ × Unit) := (stageGeometry L b S Y s t.1).1
      let e₁ (s : ℝ) (t : ℝ × Unit) := (stageGeometry L b S Y s t.1).2.1
      let e₂ (s : ℝ) (t : ℝ × Unit) := (stageGeometry L b S Y s t.1).2.2
      IsTubeFamily L (k+3) M m₀ (tubeTimes S.T) (Y.lam ∘ Prod.fst) γ e₁ e₂ →
      (∀ f ∈ ({γ,e₁,e₂} : Set (ℝ → ℝ × Unit → ℝ³)), IsBoundedFamily k M (tubeTimes S.T)
        (fun s t ↦ S.c⁻¹ • fderivWithin ℝ (f s) (tubeTimes S.T) t (1,0))) →
      (∀ s, ∀ t ∈ Icc 0 S.T, ‖γ s (t,())-Γ s (S.c*t)‖ ≤ S.ϱ/32) →
      IsSmallBackground w k G S.ε (tubeTimes S.T) S.R
        (fun v y ↦ stageExponent w L b S Y Φ βₐ (leave v) y)
        (fun v y ↦ stageCorrection hw L b S Y (leave v) y) →
      ContDiffOn ℝ ∞ (uncurry U) (univ ×ˢ Icc 0 (S.c*S.T)) →
      ContDiffOn ℝ ∞ (uncurry χ) (univ ×ˢ Icc 0 (S.c*S.T)) →
      (∀ x, ∀ t ∈ Icc 0 (S.c*S.T), U x t = 0 →
        ∀ᶠ q in 𝓝[univ ×ˢ Icc 0 (S.c*S.T)] (x,t), uncurry χ q = 1) →
      IsStageField hw L b S Y Φ βₐ U →
      (∀ v ∈ uSet (Icc 0 S.T), ∀ y ∈ ball 0 S.R,
        χ (stagePoint L b S Y v y) (S.c*v.2) = matchingCutoff 8 y) →
      IsFieldSymbol w k (B*S.ε^(J+1)*A) (J-2) (J-1) (uSet (Icc 0 S.T)) S.R
        (fieldResidual hw L b S Y Φ βₐ U) →
      let H := CycleWave.imagResidual S.ε S.T S.c χ U
      let F := CycleWave.source S.ε S.T S.c χ U
      ∀ j ≤ n, ∀ x, ∀ t ∈ Icc 0 S.T, (∃ s, ‖x-Γ s (S.c*t)‖ ≤ S.ϱ) →
        ‖iteratedFDerivWithin ℝ j (uncurry F) (univ ×ˢ Icc 0 S.T) (x,t)‖ ≤ S.ε*A*(C*G^p*B) ∧
        ‖iteratedFDerivWithin ℝ j (uncurry H) (univ ×ˢ Icc 0 S.T) (x,t)‖ ≤ S.ε^2*A*(C*G^p*B) ∧
        ‖iteratedFDerivWithin ℝ j (uncurry (slabRate S.T H)) (univ ×ˢ Icc 0 S.T) (x,t)‖ ≤ S.ε^2*A*(C*G^p*B) := by
  obtain ⟨ds,hds,hSrc⟩ := cut_source_tube (P := Unit) hL hm₀ M hw
  obtain ⟨dr,hdr,hRad⟩ := TubeCutoff.uniform_radius (P := ℝ × Unit) hL hm₀ M
  refine ⟨min ds dr,lt_min hds hdr,?_⟩
  intro n J hJ
  have HJ : (n:ℝ)+4 ≤ J := by exact_mod_cast hJ
  obtain ⟨k,p,C,hSrc⟩ := hSrc (n+1) ((J:ℝ)-2) ((J:ℝ)-1)
    (by push_cast; linarith) (by push_cast; linarith)
  refine ⟨k,p,4*max 0 C,?_⟩
  intro S b Y Γ Φ βₐ G A B U χ hT hc hε' hϱ hA hB hd hLog hScale γ e₁ e₂ hTube hVel hClose
    hBg hU hχ hz hField hCut hErr H F j hj x t ht hx
  let ε := S.ε
  let T := S.T
  let R := S.R
  let c := S.c
  let K := tubeTimes T
  have hε : 0 < ε := hScale.scales.2.1
  have hR := hScale.scales.2.2.2.1
  have hKu := time_unique hT
  let X (v : ℝ × (ℝ × Unit)) (y : ℝ²) := tubePoint (γ · v.2) (e₁ · v.2) (e₂ · v.2) v.1 (ε • y)
  let E (v : ℝ × (ℝ × Unit)) (y : ℝ²) := gpResidual ε (c*T) U (X v y) (c*v.2.1) / (Complex.I*U (X v y) (c*v.2.1))
  let D : Set ℝ² := {y | 5 < ‖y‖ ∧ ‖y‖ < R}
  have hD : IsOpen D := (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have he (v : ℝ × (ℝ × Unit)) (hv : v ∈ uSet K) (y : ℝ²) (hy : y ∈ D) :
      E v y = GLSolvability.psi w (fieldResidual hw L b S Y Φ βₐ U (leave v)) y :=
    residual_quotient hw hField (leave_maps T hv) (mem_ball_zero_iff.mpr hy.2) (by linarith [hy.1])
  have h₁ := pull_symbol leave.toContinuousAffineMap
    (show ‖leave.toContinuousAffineMap.contLinear‖ ≤ 1 from norm_leave) (leave_maps T)
    (uniqueDiffOn_univ.prod hKu) (uniqueDiffOn_univ.prod (uniqueDiffOn_Icc hT)) hD
    (restrict_normal hErr.phase hD (fun y hy ↦ ⟨by linarith [hy.1],hy.2⟩))
  have h₂ := pull_symbol leave.toContinuousAffineMap
    (show ‖leave.toContinuousAffineMap.contLinear‖ ≤ 1 from norm_leave) (leave_maps T)
    (uniqueDiffOn_univ.prod hKu) (uniqueDiffOn_univ.prod (uniqueDiffOn_Icc hT)) hD
    (restrict_normal hErr.amplitude hD (fun y hy ↦ ⟨by linarith [hy.1],hy.2⟩))
  have h₁' := CutSourceTube.symbol_congr h₁ (fun v hv y hy ↦ congrArg Complex.re (he v hv y hy))
  have h₂' := CutSourceTube.symbol_congr h₂ (fun v hv y hy ↦ congrArg Complex.im (he v hv y hy))
  have hUF (v : ℝ × (ℝ × Unit)) (hv : v ∈ uSet K) (y : ℝ²) (hy : y ∈ ball 0 R) :
      U (X v y) (c*v.2.1) = Complex.exp (stageExponent w L b S Y Φ βₐ (leave v) y)*
        innerFactor w (stageCorrection hw L b S Y (leave v)) y ∧
      χ (X v y) (c*v.2.1) = matchingCutoff 8 y :=
    ⟨hField (leave v) (leave_maps T hv) y hy,hCut (leave v) (leave_maps T hv) y hy⟩
  have htr := hSrc (c := c) (U := fun _ ↦ U) (χ := fun _ ↦ χ) (Or.inr rfl) hT hε'
    (hd.trans (min_le_left _ _)) hLog hScale hTube hVel hBg hUF h₁' h₂'
  have heR : ε*R = 5*S.ϱ/4 := by
    have hne : S.ε ≠ 0 := hε.ne'
    change S.ε*S.R = _
    unfold StageSetting.R
    field_simp [hne]
  have hdist : infDist x (range (γ · (t,()))) < ε*R := by
    obtain ⟨s,hs⟩ := hx
    refine (infDist_le_dist_of_mem (mem_range_self s)).trans_lt ?_
    rw [dist_eq_norm,heR]
    have H₀ := norm_sub_le_norm_sub_add_norm_sub x (Γ s (c*t)) (γ s (t,()))
    rw [norm_sub_rev (Γ s (c*t))] at H₀
    linarith [hClose s t ht]
  have htk : (t,()) ∈ K := ⟨ht,mem_univ _⟩
  have hrad := hRad (by omega : 2 ≤ k+3) hKu hTube (t,()) htk (ε*R)
    ⟨mul_pos hε (by linarith),hd.trans (min_le_right _ _)⟩
  obtain ⟨q,hq,hqx⟩ := (tubePoint_bijOn (hTube.framed (t,()) htk) hL (hTube.periodic (t,()) htk).1 hrad).surjOn hdist
  let y : ℝ² := ε⁻¹ • q.2
  have hy : ε • y = q.2 := by dsimp [y]; rw [smul_smul,mul_inv_cancel₀ hε.ne',one_smul]
  have hn : ε*‖y‖ = ‖q.2‖ := by simpa only [norm_smul,Real.norm_of_nonneg hε.le] using congrArg norm hy
  have hny : y ∈ ball 0 R := mem_ball_zero_iff.mpr
    (lt_of_mul_lt_mul_left (by rw [hn]; exact mem_ball_zero_iff.mp hq.2) hε.le)
  let v : ℝ × (ℝ × Unit) := (q.1,t,())
  have hv : v ∈ uSet K := ⟨mem_univ _,htk⟩
  have hxy : X v y = x := by dsimp only [X,v]; rw [hy]; exact hqx
  let H₀ (x : ℝ³) (v : ℝ × Unit) := H x v.1
  let H₁ (x : ℝ³) (v : ℝ × Unit) := fderivWithin ℝ (H₀ x) K v (1,0)
  let F₀ (x : ℝ³) (v : ℝ × Unit) := F x v.1
  have hFields := CycleWave.cut_fields_smooth hε hT hc hU hχ hz
  have hHs : ContDiffOn ℝ ∞ (uncurry H) (univ ×ˢ Icc 0 T) := hFields.2.1
  let pr := fst ℝ ℝ Unit
  have hpr : MapsTo pr K (Icc 0 T) := fun _ h ↦ h.1
  have hH₀s : ContDiffOn ℝ ∞ (uncurry H₀) (univ ×ˢ K) := slab_smooth hpr hHs
  have hF₀s : ContDiffOn ℝ ∞ (uncurry F₀) (univ ×ˢ K) := slab_smooth hpr hFields.2.2
  have hHe : EqOn (uncurry H₁) (uncurry fun x (v : ℝ × Unit) ↦ slabRate T H x v.1)
      (univ ×ˢ K) := fun z hz ↦ lifted_rate hT hHs z.1 hz.2
  have hC : C ≤ max 0 C := le_max_right _ _
  have hG := hScale.scales.1
  have heps := source_powers (c := c) hε (hε'.trans (by norm_num)) hc rfl hA hB J
  have hRaw := (htr v hv y hny).2 j (by omega)
  change ‖iteratedFDerivWithin ℝ j (uncurry H₀) (univ ×ˢ K) (X v y,v.2)‖ ≤ _ ∧
    ‖iteratedFDerivWithin ℝ j (uncurry H₁) (univ ×ˢ K) (X v y,v.2)‖ ≤ _ ∧
    ‖iteratedFDerivWithin ℝ j (uncurry F₀) (univ ×ˢ K) (X v y,v.2)‖ ≤ _ at hRaw
  rw [hxy] at hRaw
  obtain ⟨hHbd,hHrbd,hFbd⟩ := hRaw
  have hH₁s : ContDiffOn ℝ ∞ (uncurry H₁) (univ ×ˢ K) :=
    (slab_smooth hpr (CutSource.rate_smooth hT hHs)).congr hHe
  have hC₀ : 0 ≤ max 0 C * G^p := by positivity
  have hFnum : C*G^p*((B*ε^(J+1)*A)*ε^(-((J:ℝ)-2)-2) +
      (B*ε^(J+1)*A)*ε^(-((J:ℝ)-1))*(1+|Real.log ε|/c)) ≤ ε*A*(4*max 0 C*G^p*B) := by
    calc
      _ ≤ (max 0 C*G^p)*_ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hC (by positivity)) (by positivity)
      _ ≤ (max 0 C*G^p)*(4*B*(ε*A)) := mul_le_mul_of_nonneg_left heps.2 hC₀
      _ = _ := by ring
  have hHnum : C*G^p*((B*ε^(J+1)*A)*ε^(-((J:ℝ)-1))) ≤ ε^2*A*(4*max 0 C*G^p*B) := by
    rw [heps.1]
    have H : C*G^p ≤ 4*max 0 C*G^p := mul_le_mul_of_nonneg_right (by linarith [le_max_left 0 C]) (by positivity)
    exact (mul_le_mul_of_nonneg_right H (by positivity)).trans_eq (by ring)
  have hr' := slice_slab_bound (x := x) hT ht j hH₁s
  have hEq : EqOn (uncurry (slabRate T H)) (uncurry fun x t ↦ H₁ x (t,())) (univ ×ˢ Icc 0 T) :=
    fun z hz ↦ (hHe (show (z.1,z.2,()) ∈ univ ×ˢ K from ⟨hz.1,hz.2,mem_univ _⟩)).symm
  have hrEq := congrArg norm (iteratedFDerivWithin_congr (𝕜 := ℝ) hEq
    (show (x,t) ∈ univ ×ˢ Icc 0 T from ⟨mem_univ _,ht⟩) j)
  exact ⟨(slice_slab_bound (x := x) hT ht j hF₀s).trans (hFbd.trans hFnum),
    (slice_slab_bound (x := x) hT ht j hH₀s).trans (hHbd.trans hHnum),
    hrEq.trans_le (hr'.trans (hHrbd.trans hHnum))⟩

end GPFilament.Cycle
