/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.InnerFieldCorrectionBounds
public import GPFilament.Approximation.InnerFieldFrameRates
public import GPFilament.Approximation.UpdateDifferential

/-! # Differentiation of the first-profile correction in the curve parameters -/

@[expose] public noncomputable section

open Set Metric Function
open scoped ContDiff

namespace GPFilament.InnerField

open LeadingProfile ChartMotion MotionTaylor ProfileUpdate

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

variable {P F : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem parameterRate_eval_sum {K : Set P} (hK : UniqueDiffOn ℝ K)
    {c : ℝ × P → ℝ²} (hc : ContDiffOn ℝ ∞ c (Domain K)) (a : Fin 2 → F)
    (e : P) {v : ℝ × P} (hv : v ∈ Domain K) :
    parameterRate K e (fun v ↦ ∑ i : Fin 2, c v i • a i) v =
      ∑ i : Fin 2, parameterRate K e c v i • a i := by
  let L (i : Fin 2) : ℝ² →L[ℝ] F := (EuclideanSpace.proj i).smulRight (a i)
  let A := ∑ i : Fin 2, L i
  have he (z : ℝ²) : A z = ∑ i : Fin 2, z i • a i := by
    simp [A,L,Fin.sum_univ_two,add_apply]
  have hEq : (fun v ↦ ∑ i : Fin 2, c v i • a i) = A ∘ c := funext (fun v ↦ (he (c v)).symm)
  rw [hEq]
  rw [parameterRate_comp hK isOpen_univ A.contDiff.contDiffOn hc (mapsTo_univ _ _) e hv,A.fderiv]
  exact he _

theorem correctionFromFrame_rate {w : ℝ → ℝ} (hw : IsVortexProfile w) {ε R R₁ : ℝ}
    {K : Set P} (hK : UniqueDiffOn ℝ K) {k b : ℝ × P → ℝ²}
    (hk : ContDiffOn ℝ ∞ k (Domain K)) (hb : ContDiffOn ℝ ∞ b (Domain K))
    (e : P) {v : ℝ × P} (hv : v ∈ Domain K) (y : ℝ²) :
    parameterRate K e (correctionFromFrame hw ε R R₁ k b · y) v =
      correctionFromFrame hw ε R R₁ (parameterRate K e k) (parameterRate K e b) v y := by
  let A : ℂ →L[ℝ] ℂ := ((matchingCutoff (R/2) y : ℂ)*(ε : ℂ)) • ContinuousLinearMap.id ℝ ℂ
  let f (v : ℝ × P) := ∑ i : Fin 2, k v i • firstProfile hw R₁ i y
  let g (v : ℝ × P) := ∑ i : Fin 2, b v i • (-coreBasis w i y)
  have he (x c : ℝ²) : firstCorrection hw R₁ x c y =
      (∑ i : Fin 2, x i • firstProfile hw R₁ i y) +
        ∑ i : Fin 2, c i • (-coreBasis w i y) := firstCorrection_sum hw x c y
  have hEq : (correctionFromFrame hw ε R R₁ k b · y) = A ∘ (f+g) := by
    funext z
    change _ = A (f z + g z)
    rw [correctionFromFrame,he]
    change _ = ((matchingCutoff (R/2) y : ℂ)*(ε : ℂ))*(f z+g z)
    simp only [f,g,mul_assoc]
  have sm (i : Fin 2) {k : ℝ × P → ℝ²} (hk : ContDiffOn ℝ ∞ k (Domain K)) (C : ℂ) :
      ContDiffOn ℝ ∞ (fun v ↦ k v i • C) (Domain K) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp_contDiffOn hk).smul (contDiffOn_const (c := C))
  have hf : ContDiffOn ℝ ∞ f (Domain K) := by
    simp only [f,Fin.sum_univ_two]
    exact (sm 0 hk _).add (sm 1 hk _)
  have hg : ContDiffOn ℝ ∞ g (Domain K) := by
    simp only [g,Fin.sum_univ_two]
    exact (sm 0 hb _).add (sm 1 hb _)
  rw [hEq]
  change parameterRate K e (A ∘ fun x ↦ f x + g x) v = _
  rw [parameterRate_comp hK isOpen_univ A.contDiff.contDiffOn (hf.add hg) (mapsTo_univ _ _) e hv,
    A.fderiv]
  change A (parameterRate K e (f+g) v) = _
  rw [parameterRate_add hK hf hg e hv]
  change A (parameterRate K e (fun v ↦ ∑ i : Fin 2, k v i • firstProfile hw R₁ i y) v +
    parameterRate K e (fun v ↦ ∑ i : Fin 2, b v i • (-coreBasis w i y)) v) = _
  rw [parameterRate_eval_sum hK hk _ e hv,parameterRate_eval_sum hK hb _ e hv,correctionFromFrame,he]
  simp only [A,FunLike.coe_smul,Pi.smul_apply,ContinuousLinearMap.id_apply,smul_eq_mul]
  ring

theorem inner_correction_rate {w : ℝ → ℝ} (hw : IsVortexProfile w) {L m : ℝ} [Fact (0 < L)]
    (hm : 0 < m)
    (n : ℕ) (M : ℕ → ℝ) :
    ∃ B ≥ 0, ∃ p : ℕ, ∀ {ε a R R₁ G : ℝ} {K : Set (ℝ × P)} {lam : ℝ × P → ℝ}
      {γ e₁ e₂ : ℝ → ℝ × P → ℝ³},
      0 < ε → 0 < a → 20 ≤ R → R ≤ R₁ → ε*R₁ ≤ 1 → 1 ≤ G → |Real.log ε| ≤ G →
      Convex ℝ K → UniqueDiffOn ℝ K → IsTubeFamily L (n+4) M m K lam γ e₁ e₂ →
      (∀ f ∈ ({γ,e₁,e₂} : Set (ℝ → ℝ × P → ℝ³)), IsBoundedFamily (n+4) M K
        (fun s v ↦ a⁻¹ • fderivWithin ℝ (f s) K v (1,0))) →
      ∃ Ξdot : Family (ℝ × P),
        IsFieldSymbol w n (ε*(B*G^p)) (-1) (-1) (Domain K) R Ξdot ∧
        ∀ v ∈ Domain K, ∀ y, paramDeriv K (1,0)
          (cutProfile R (innerCorrection hw L ε R₁ lam γ e₁ e₂)) v y = a • Ξdot v y := by
  obtain ⟨A,hA,hRates⟩ := frame_rate_bounds (P := ℝ × P) (L := L) hm n M
  obtain ⟨B,hB,p,hCorrection⟩ := correction_from_frame_bounds (P := ℝ × P) hw n hA
  refine ⟨B,hB,p,?_⟩
  intro ε a R R₁ G K lam γ e₁ e₂ hε ha hR hRR₁ hεR₁ hG hlog hK hKu hTube hVelocity
  let e : ℝ × P := a⁻¹ • (1,0)
  let X (f : ℝ → ℝ × P → ℝ³) (s : ℝ) (v : ℝ × P) :=
    a⁻¹ • fderivWithin ℝ (f s) K v (1,0)
  have he {f : ℝ → ℝ × P → ℝ³} (hf : IsBoundedFamily (n+4) M K f) :
      EqOn (parameterRate K e (uncurry f)) (uncurry (X f)) (Domain K) :=
    fun v hv ↦ parameterRate_scaled hKu hf.smooth a⁻¹ (1,0) hv
  obtain ⟨hk,hb⟩ := hRates hK hKu hTube
    (hVelocity γ (by simp)) (hVelocity e₁ (by simp)) (hVelocity e₂ (by simp))
    (he hTube.curve) (he hTube.fst) (he hTube.snd) hε hG hlog
  have hlogR : Real.log R₁ ≤ G := by
    have H := Real.log_nonpos (mul_nonneg hε.le (by linarith : 0 ≤ R₁)) hεR₁
    rw [Real.log_mul hε.ne' (by linarith : R₁ ≠ 0)] at H
    linarith [neg_le_abs (Real.log ε)]
  let k := frameCurvature lam γ e₁ e₂
  let b := frameDrift L ε lam γ e₁ e₂
  let Ξ := correctionFromFrame hw ε R R₁ k b
  let Ξdot := correctionFromFrame hw ε R R₁ (parameterRate K e k) (parameterRate K e b)
  refine ⟨Ξdot,hCorrection hε hR hRR₁ hlogR hG hKu hk hb,?_⟩
  intro v hv y
  obtain ⟨D,hD,hFrame⟩ := frame_bounds (P := ℝ × P) (L := L) hm n M
  obtain ⟨hk',hb'⟩ := hFrame hK hKu hTube hε hG hlog
  have hΞ : ContDiffOn ℝ ∞ (Ξ · y) (Domain K) := by
    let a (i : Fin 2) := firstProfile hw R₁ i y
    let d (i : Fin 2) := -coreBasis w i y
    have h₁ (i : Fin 2) : ContDiffOn ℝ ∞ (fun v ↦ k v i • a i) (Domain K) :=
      ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp_contDiffOn hk'.smooth).smul contDiffOn_const
    have h₂ (i : Fin 2) : ContDiffOn ℝ ∞ (fun v ↦ b v i • d i) (Domain K) :=
      ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp_contDiffOn hb'.smooth).smul contDiffOn_const
    have hF := ((h₁ 0).add (h₁ 1)).add ((h₂ 0).add (h₂ 1))
    simpa [Ξ,correctionFromFrame,firstCorrection_sum,Fin.sum_univ_two,a,d,add_comm] using
      (contDiffOn_const (c := (matchingCutoff (R/2) y : ℂ))).mul
        ((contDiffOn_const (c := (ε:ℂ))).mul hF)
  have H := correctionFromFrame_rate (ε := ε) (R := R) (R₁ := R₁) hw hKu hk'.smooth hb'.smooth e hv y
  change parameterRate K (a⁻¹ • (1,0)) (Ξ · y) v = Ξdot v y at H
  rw [parameterRate_scaled hKu hΞ a⁻¹ (1,0) hv] at H
  change fderivWithin ℝ (fun q ↦ Ξ (v.1,q) y) K v.2 (1,0) = a • Ξdot v y
  rw [← H,smul_smul,mul_inv_cancel₀ ha.ne',one_smul]

end GPFilament.InnerField
