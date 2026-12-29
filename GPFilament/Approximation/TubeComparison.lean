/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.TubeComparisonBackground
public import GPFilament.Approximation.InnerResidual
public import GPFilament.Approximation.DressedResidual
public import GPFilament.Approximation.SymbolIncrement

/-! # The change of the dressed residual along a family of curves -/

@[expose] public noncomputable section

open Set Metric Function GLSolvability
open scoped ContDiff

namespace GPFilament

open TubeComparison InnerField SymbolCalculus PhaseKernel LeadingProfile ProfileUpdate

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

set_option maxHeartbeats 2000000 in
/-- A7 (Lemma 6.4): the residual in the tube when the curve moves along a family with the parameter `σ' ∈ [0, A]`, while the outer factor `e^μ` is a fixed function in space and the correction `Θ` a
fixed function of the coordinates. The change is `i ε DW` of the change of the curve defect, up to terms of size `ε² A`. The background at the end is small again. -/
theorem tube_comparison {w : ℝ → ℝ} (hw : IsVortexProfile w) {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {L m : ℝ} (hL : 0 < L) (hm : 0 < m) (M C₀ : ℕ → ℝ) {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀) :
    ∃ d > 0, ∀ n : ℕ, ∃ (n' q : ℕ) (C : ℝ), ∀ {ε a R R₁ T G A : ℝ} {K : Set P} {lam : ℝ × (P × ℝ) → ℝ} {γ e₁ e₂ : ℝ → ℝ × (P × ℝ) → ℝ³} {Φ : ℝ → ℝ × (P × ℝ) → ℝ² → ℝ} {β : ℝ → ℝ × (P × ℝ) → ℝ}
      {𝒯₀ 𝒯₁ : TubeCoefficients (ℝ × P)} {μ : ℝ × (ℝ × (P × ℝ)) → ℝ² → ℂ} {Θ : ℝ × (ℝ × P) → ℝ² → ℂ},
      let S : Set (ℝ × P) := Icc 0 T ×ˢ K
      let S' : Set (ℝ × (P × ℝ)) := Icc 0 T ×ˢ (K ×ˢ Icc 0 A)
      let ι : ℝ → ℝ × (ℝ × P) → ℝ × (ℝ × (P × ℝ)) := fun σ v ↦ (v.1, (v.2.1, (v.2.2, σ)))
      0 < T → 0 < A → A ≤ 1 → ε ≤ 1 / 2 → |Real.log ε| ≤ G → R ≤ R₁ → ε * R₁ ≤ d → a = 1 ∨ a = ε * |Real.log ε| / √2 → IsStageScale G ε R S → Convex ℝ K → UniqueDiffOn ℝ K → C * G ^ q * ε ≤ 1 →
      IsTubeFamily L n' M m S' lam γ e₁ e₂ →
      (∀ f ∈ ({γ, e₁, e₂} : Set (ℝ → ℝ × (P × ℝ) → ℝ³)), IsBoundedFamily n' M S' fun s v ↦ a⁻¹ • fderivWithin ℝ (f s) S' v (1, 0)) →
      IsRelativePhase L ρ₀ S' γ e₁ e₂ Φ β → IsPhaseBounded L ρ₀ n' (C₀ n') S' lam γ e₁ e₂ Φ β →
      IsCurveOperator ε a R T K (fun s v ↦ γ s (v.1, (v.2, 0))) (fun s v ↦ e₁ s (v.1, (v.2, 0))) (fun s v ↦ e₂ s (v.1, (v.2, 0))) 𝒯₀ →
      IsCurveOperator ε a R T K (fun s v ↦ γ s (v.1, (v.2, A))) (fun s v ↦ e₁ s (v.1, (v.2, A))) (fun s v ↦ e₂ s (v.1, (v.2, A))) 𝒯₁ →
      ContDiffOn ℝ ∞ (uncurry μ) ((univ ×ˢ S') ×ˢ Metric.ball 0 R) → IsSymbol n' (ε ^ 2 * G) 0 (univ ×ˢ S') (Metric.ball 0 R) (fun v y ↦ (μ v y).re) →
      (∀ j, IsSymbol n' (ε ^ 2 * G) 0 (univ ×ˢ S') (Metric.ball 0 R) (normalDeriv j μ)) → IsSymbol n' (ε * G) 0 (univ ×ˢ S') (Metric.ball 0 R) (alongDeriv μ) →
      (∀ u, ‖u‖ ≤ 1 → IsSymbol n' (ε * G) 0 (univ ×ˢ S') (Metric.ball 0 R) (paramDeriv S' u μ)) → IsFieldSymbol w n' (ε ^ 2 * G) 0 0 (univ ×ˢ S) R Θ →
      let κ : ℝ → ℝ × (ℝ × P) → ℝ² → ℂ := fun σ v y ↦ innerExponent w ε R Φ β (ι σ v) y + μ (ι σ v) y
      let Ξ : ℝ → ℝ × (ℝ × P) → ℝ² → ℂ := fun σ v y ↦ cutProfile R (innerCorrection hw L ε R₁ lam γ e₁ e₂) (ι σ v) y + Θ v y
      let f : ℝ → ℝ × (ℝ × P) → ℝ² := fun σ v ↦ let p : ℝ × (P × ℝ) := (ι σ v).2
        curveDefect w L (lam p) ε R₁ (γ · p) (e₁ · p) (e₂ · p) (fun s ↦ a⁻¹ • fderivWithin ℝ (γ s) S' p (1, 0)) v.1
      IsSmallBackground w n (C * G ^ q) ε S R (κ 0) (Ξ 0) ∧ IsSmallBackground w n (C * G ^ q) ε S R (κ A) (Ξ A) ∧
        IsFieldSymbol w n (C * G ^ q * ε ^ 2 * A) (-1) 0 (univ ×ˢ S) R fun v y ↦
          stageResidual w 𝒯₁ S (κ A) (Ξ A) v y - stageResidual w 𝒯₀ S (κ 0) (Ξ 0) v y - Complex.I * ε * fderiv ℝ (vortex w) y (f A v - f 0 v) := by
  obtain ⟨di,hdi,hInner⟩ := inner_residual_order (P := P × ℝ) hw hL hm M C₀ hρ₀
  obtain ⟨do',hdo,_,hOperator⟩ := inner_operator_model (P := P × ℝ) hL hm M
  refine ⟨min di do',lt_min hdi hdo,?_⟩
  intro n
  obtain ⟨N,qe,Ce,hDress⟩ := dressed_residual hw (n+1)
  obtain ⟨Ci,hIncrement⟩ := symbol_increment w n (-1) 0
  -- Use one derivative order for the increment and the data of the dressing estimate.
  let W := max (n+1) N
  obtain ⟨n',qb,Cb,hn',hInner⟩ := hInner W
  obtain ⟨_,_,Co,hOperator⟩ := hOperator W
  let D := 1 + max 0 Cb + max 0 Co
  let r := max 1 qb
  let E := max 0 Ce * D^qe
  let B := max 0 Cb + E
  let q := max (r*qe) (max r 2)
  let C := D + 1 + E + max 0 Ci * B
  have hnW : n+1 ≤ W := le_max_left _ _
  have hNW : N ≤ W := le_max_right _ _
  have hWn' : W ≤ n' := (Nat.le_add_right W 3).trans hn'
  have hn : n ≤ W := (Nat.le_succ n).trans hnW
  have hrq : r ≤ q := (le_max_left _ _).trans (le_max_right _ _)
  have h2q : 2 ≤ q := (le_max_right _ _).trans (le_max_right _ _)
  have hbq : qb ≤ q := (le_max_right _ _).trans hrq
  have hD : 1 ≤ D := by
    unfold D
    linarith [le_max_left 0 Cb,le_max_left 0 Co]
  have hDb : Cb ≤ D := by unfold D; linarith [le_max_right 0 Cb,le_max_left 0 Co]
  have hDo : Co ≤ D := by unfold D; linarith [le_max_right 0 Co,le_max_left 0 Cb]
  have hE : 0 ≤ E := by unfold E; positivity
  have hB : 0 ≤ B := by unfold B; positivity
  have hCB : max 0 Ci * B ≤ C := by unfold C; linarith
  have hCD : D+1 ≤ C := by unfold C; linarith [mul_nonneg (le_max_left 0 Ci) hB]
  have hCE : E ≤ C := by unfold C; linarith [mul_nonneg (le_max_left 0 Ci) hB]
  refine ⟨n',q,C,?_⟩
  intro ε a R R₁ T G A K lam γ e₁ e₂ Φ β T₀ T₁ μ Θ
  dsimp only
  intro hT hA _ hεhalf hLog hRR₁ hRadius ha hs hK hKu hsmall hTube hVelocity hPhase hPhaseBound
    hT₀ hT₁ hμ hμre hμnormal hμalong hμparam hΘ
  let S := Icc 0 T ×ˢ K
  let S' := Icc 0 T ×ˢ (K ×ˢ Icc 0 A)
  let U := TubeOperator.coefficients ε a (TubeOperator.sample a S' γ e₁ e₂)
  let κ := innerExponent w ε R Φ β
  let Ξ := cutProfile R (innerCorrection hw L ε R₁ lam γ e₁ e₂)
  let Θ' : Family (ℝ × (P × ℝ)) := fun v y ↦ Θ (forget v) y
  let f (v : ℝ × (ℝ × (P × ℝ))) : ℝ² :=
    curveDefect w L (lam v.2) ε R₁ (γ · v.2) (e₁ · v.2) (e₂ · v.2)
      (fun s ↦ a⁻¹ • fderivWithin ℝ (γ s) S' v.2 (1,0)) v.1
  -- The dressing estimate uses one bound for the operator and the undressed background.
  let H := D*G^r
  have hG := hs.scales.1
  have hε := hs.scales.2.1
  have hR : 5 ≤ R := by linarith [hs.scales.2.2.2.1]
  have hP := hK.prod (convex_Icc 0 A)
  have hPu := hKu.prod (uniqueDiffOn_Icc hA)
  have hs' : IsStageScale G ε R S' :=
    ⟨(convex_Icc 0 T).prod hP,(uniqueDiffOn_Icc hT).prod hPu,hs.scales⟩
  have hGH : G ≤ H := by
    calc
      G = 1 * G^1 := by simp
      _ ≤ H := mul_le_mul hD (pow_le_pow_right₀ hG (le_max_left _ _)) (by positivity) (by linarith)
  have hOH : Co*G ≤ H := by
    calc
      Co*G ≤ D*G := mul_le_mul_of_nonneg_right hDo (by linarith)
      _ ≤ H := by simpa only [pow_one] using
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hG (le_max_left 1 qb)) (by linarith)
  have hBH : Cb*G^qb ≤ H :=
    (mul_le_mul_of_nonneg_right hDb (by positivity)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hG (le_max_right 1 qb)) (by linarith))
  have hBudget : H+G^2 ≤ C*G^q := by
    calc
      _ ≤ D*G^q + G^q :=
        add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hG hrq) (by linarith))
          (pow_le_pow_right₀ hG h2q)
      _ = (D+1)*G^q := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hCD (by positivity)
  have hεH : ε*H ≤ 1 := by
    rw [mul_comm ε H]
    exact (mul_le_mul_of_nonneg_right
      ((le_add_of_nonneg_right (sq_nonneg G) : H ≤ H+G^2).trans hBudget) hε.le).trans hsmall
  have hDressBound : Ce*H^qe ≤ E*G^q := by
    calc
      _ ≤ max 0 Ce * H^qe := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
      _ = E*G^(r*qe) := by simp only [H,E,mul_pow,pow_mul,mul_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hG (le_max_left _ _)) hE
  have hεDress : Ce*H^qe*ε ≤ 1 :=
    (mul_le_mul_of_nonneg_right (hDressBound.trans (mul_le_mul_of_nonneg_right hCE (by positivity))) hε.le).trans hsmall
  have hεR : ε*R ≤ do' :=
    ((mul_le_mul_of_nonneg_left hRR₁ hε.le).trans hRadius).trans (min_le_right _ _)
  obtain ⟨_,hSmallU,hU,_,_⟩ := hOperator hPu hT hε hεhalf hεR hLog ha
    (IsTubeFamily.of_le hTube hn') (fun g hg ↦ boundedFamily_order (hVelocity g hg) hWn')
  obtain ⟨hBg,_,_,hErr⟩ := hInner hT hP hPu hεhalf hLog hRR₁
    (hRadius.trans (min_le_left _ _)) ha hs' hTube hVelocity hPhase hPhaseBound hU
  have hΘ' : IsFieldSymbol w W (ε^2*G) 0 0 (uSet S') R Θ' := by
    let F := (forget (P := P)).toContinuousAffineMap
    have hF : ‖F.contLinear‖ ≤ 1 := forget_norm (P := P)
    have hMap : MapsTo F (uSet S') (uSet S) := fun _ hv ↦ ⟨hv.1,hv.2.1,hv.2.2.1⟩
    exact pull_field F hF hMap (uniqueDiffOn_univ.prod hs'.unique)
      (uniqueDiffOn_univ.prod hs.unique) (field_mono hΘ hWn' le_rfl)
  have hεG₂ := mul_le_mul_of_nonneg_left hGH (sq_nonneg ε)
  have hεG₁ := mul_le_mul_of_nonneg_left hGH hε.le
  have hUpdate := hDress (stageScale_of_larger hs' hGH hεH) hεDress
    (small_operator_mono hNW hOH hε.le hSmallU) (small_background_mono hNW hBH hε.le hBg)
    hμ (hμre.mono (hNW.trans hWn') hεG₂)
    (fun j ↦ (hμnormal j).mono (hNW.trans hWn') hεG₂)
    (hμalong.mono (hNW.trans hWn') hεG₁)
    (fun u hu ↦ (hμparam u hu).mono (hNW.trans hWn') hεG₁)
    (field_mono hΘ' hNW hεG₂)
  have hFinalBg := dressed_background hs'
    (small_background_mono hn hBH hε.le hBg) hμ
    (hμre.mono (hn.trans hWn') le_rfl) (fun j ↦ (hμnormal j).mono (hn.trans hWn') le_rfl)
    (hμalong.mono (hn.trans hWn') le_rfl) (fun u hu ↦ (hμparam u hu).mono (hn.trans hWn') le_rfl)
    (field_mono hΘ' hn le_rfl)
  let Ib := max 0 Cb * G^q * ε^2
  let Eb := E * G^q * ε^2
  have hIb : 0 ≤ Ib := by unfold Ib; positivity
  have hErr' : IsFieldSymbol w (n+1) Ib (-2) 0 (uSet S') R
      (fun v y ↦ stageResidual w U S' κ Ξ v y - Complex.I * ε * fderiv ℝ (vortex w) y (f v)) := by
    apply field_mono hErr hnW
    unfold Ib
    exact mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_right (le_max_right 0 Cb) (by positivity)).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hG hbq) (le_max_left _ _))) (sq_nonneg ε)
  have hPhaseErr := hErr'.phase.weaken (p' := -1) hIb (by linarith : 0 ≤ R)
    (fun y hy ↦ mem_ball_zero_iff.mpr hy.2)
  have hErrPhase := hPhaseErr.mono le_rfl (show Ib*(1+R)^max ((-2:ℝ)-(-1)) 0 ≤ Ib by
    norm_num)
  have hSum := field_add (uniqueDiffOn_univ.prod hs'.unique)
    (⟨hErr'.core,hErrPhase,hErr'.amplitude⟩ : IsFieldSymbol w (n+1) Ib (-1) 0 (uSet S') R _)
    (field_mono hUpdate le_rfl (mul_le_mul_of_nonneg_right hDressBound (sq_nonneg ε)))
  -- The terms subtracted here either yield the defect difference or cancel at the endpoints.
  let e (v : ℝ × (ℝ × (P × ℝ))) (y : ℝ²) :=
    stageResidual w U S' (κ+μ) (Ξ+Θ') v y -
      Complex.I * ε * fderiv ℝ (vortex w) y (f v) - linearizedOp w (Θ' v) y
  have he : IsFieldSymbol w (n+1) (B*G^q*ε^2) (-1) 0 (uSet S') R e := by
    have hRate : Ib+Eb = B*G^q*ε^2 := by dsimp only [Ib,Eb,B]; ring
    refine field_congr (field_mono hSum le_rfl hRate.le) hR (fun v _ y _ ↦ ?_)
    change (stageResidual w U S' κ Ξ v y - Complex.I * ε * fderiv ℝ (vortex w) y (f v)) +
      (stageResidual w U S' (κ+μ) (Ξ+Θ') v y - stageResidual w U S' κ Ξ v y -
        linearizedOp w (Θ' v) y) = e v y
    unfold e
    ring
  have h0 : (0:ℝ) ∈ Icc 0 A := ⟨le_rfl,hA.le⟩
  have h1 : A ∈ Icc 0 A := ⟨hA.le,le_rfl⟩
  have hEnd₀ := endpoint_background hT hA hKu h0 hFinalBg
  have hEnd₁ := endpoint_background hT hA hKu h1 hFinalBg
  refine ⟨small_background_mono le_rfl hBudget hε.le hEnd₀,
    small_background_mono le_rfl hBudget hε.le hEnd₁,?_⟩
  have hInc := hIncrement hT hA hK hKu he
  have hIncBound : Ci*A*(B*G^q*ε^2) ≤ C*G^q*ε^2*A := by
    calc
      _ ≤ max 0 Ci*A*(B*G^q*ε^2) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) hA.le) (by positivity)
      _ = (max 0 Ci*B)*G^q*ε^2*A := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCB (by positivity)) (sq_nonneg ε)) hA.le
  refine field_congr (field_mono hInc le_rfl hIncBound) hR (fun v hv y hy ↦ ?_)
  have hΞsmooth := WaveResidual.background_smooth hw hFinalBg
  have h0eq := slice_residual hw h0 hU hT₀ hFinalBg.smooth hΞsmooth hv hy
  have h1eq := slice_residual hw h1 hU hT₁ hFinalBg.smooth hΞsmooth hv hy
  change e (endpoint A v) y - e (endpoint 0 v) y = _
  unfold e
  rw [← h0eq, ← h1eq]
  let ks (σ : ℝ) : Family (ℝ × P) := fun x z ↦ (κ+μ) (endpoint σ x) z
  let xs (σ : ℝ) : Family (ℝ × P) := fun x z ↦ Ξ (endpoint σ x) z + Θ x z
  change (stageResidual w T₁ S (ks A) (xs A) v y -
      Complex.I * ε * fderiv ℝ (vortex w) y (f (endpoint A v)) - linearizedOp w (Θ v) y) -
    (stageResidual w T₀ S (ks 0) (xs 0) v y -
      Complex.I * ε * fderiv ℝ (vortex w) y (f (endpoint 0 v)) - linearizedOp w (Θ v) y) =
    stageResidual w T₁ S (ks A) (xs A) v y - stageResidual w T₀ S (ks 0) (xs 0) v y -
      Complex.I * ε * fderiv ℝ (vortex w) y (f (endpoint A v) - f (endpoint 0 v))
  rw [map_sub]
  ring

end GPFilament
