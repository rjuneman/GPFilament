/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Curve.CurveMapTaylor
public import GPFilament.Phase.ParametricIntegral
public import GPFilament.Phase.Quantitative

/-! # A quadratic increment estimate with unweighted family derivatives -/

@[expose] public noncomputable section

open Set Metric Function Filter MeasureTheory
open scoped ContDiff Interval

namespace GPFilament.MotionTaylor

open PhaseKernel

variable {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

abbrev unitInterval : Set ℝ := Icc 0 1

theorem jet_const_smul {S : Set Z} {f : Z → X} {n : ℕ} {B c : ℝ}
    (h : JetBound n S f B) (hu : UniqueDiffOn ℝ S) (hc : |c| ≤ 1) :
    JetBound n S (fun x ↦ c • f x) B := by
  refine ⟨h.nonneg,h.smooth.const_smul c,?_⟩
  intro i hi x hx
  change ‖iteratedFDerivWithin ℝ i (c • f) S x‖ ≤ B
  rw [iteratedFDerivWithin_const_smul_apply (h.smooth x hx |>.of_le (by simp)) hu hx,norm_smul,Real.norm_eq_abs]
  exact (mul_le_of_le_one_left (norm_nonneg _) hc).trans (h.bound i hi x hx)

def evalOp (X Y : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] : (X →L[ℝ] Y) →L[ℝ] X →L[ℝ] Y :=
  (ContinuousLinearMap.apply ℝ Y).flip

omit [CompleteSpace Y] in
theorem evalOp_apply (A : X →L[ℝ] Y) (x : X) : evalOp X Y A x = A x := rfl

omit [CompleteSpace Y] in
theorem norm_evalOp : ‖evalOp X Y‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun A ↦ ?_
  change ‖A‖ ≤ _
  simp

omit [CompleteSpace Y] in
theorem jet_eval {S : Set Z} {f : Z → (X →L[ℝ] Y)} {g : Z → X} {n : ℕ} {A B : ℝ}
    (hf : JetBound n S f A) (hg : JetBound n S g B) (hu : UniqueDiffOn ℝ S) :
    JetBound n S (fun x ↦ f x (g x)) ((2:ℝ)^n*A*B) := by
  have hA := hf.nonneg
  have hB := hg.nonneg
  have H := hf.bilinear (evalOp X Y) hg hu
  exact H.mono (by
    grw [norm_evalOp]
    rw [one_mul])

omit [CompleteSpace Y] in
theorem fderiv_smoothOn {U : Set X} {F : X → Y} (hU : IsOpen U) (hF : ContDiffOn ℝ ∞ F U) :
    ContDiffOn ℝ ∞ (fderiv ℝ F) U :=
  fun _ hx ↦ ((hF.contDiffAt (hU.mem_nhds hx)).fderiv_right (by simp)).contDiffWithinAt

omit [CompleteSpace Y] in
theorem hessian_apply {U : Set X} {F : X → Y} (hU : IsOpen U) (hF : ContDiffOn ℝ ∞ F U)
    {x : X} (hx : x ∈ U) (u v : X) :
    fderiv ℝ (fderiv ℝ F) x u v = iteratedFDeriv ℝ 2 F x ![u,v] := by
  rw [iteratedFDeriv_succ_apply_left]
  let A := (continuousMultilinearCurryFin1 ℝ X Y).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hD := ((fderiv_smoothOn hU hF).contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
  have he := (A.hasFDerivAt.comp x hD.hasFDerivAt).fderiv
  change fderiv ℝ (A ∘ fderiv ℝ F) x = _ at he
  have hA : iteratedFDeriv ℝ 1 F = A ∘ fderiv ℝ F := by
    funext y
    ext w
    simp [A,iteratedFDeriv_one_apply]
  rw [hA,he]
  simp [A]

omit [CompleteSpace Y] in
theorem interval_jetBound {S : Set Z} (hc : Convex ℝ S) (hu : UniqueDiffOn ℝ S)
    {F : Z → ℝ → Y} (hs : ContDiffOn ℝ ∞ (uncurry F) (S ×ˢ unitInterval))
    {n : ℕ} {B : ℝ} (hb : ∀ t ∈ unitInterval, JetBound n S (F · t) B) :
    JetBound n S (fun x ↦ ∫ t in (0:ℝ)..1, F x t) B := by
  have hB := (hb 0 ⟨le_rfl,zero_le_one⟩).nonneg
  have hu' : UniqueDiffOn ℝ (S ∩ univ) := by simpa only [inter_univ] using hu
  have hs' : ContDiffOn ℝ ∞ (uncurry F) ((S ∩ univ) ×ˢ Icc (0:ℝ) 1) := by
    simpa only [inter_univ] using hs
  have H := interval_integral_contDiffOn hc isOpen_univ hu' zero_lt_one hs'
  refine ⟨hB,by simpa only [inter_univ] using H,?_⟩
  intro i hi x hx
  have H := interval_integral_iterated hc isOpen_univ hu' zero_lt_one
    (hs'.of_le (show (i:ℕ∞ω) ≤ ∞ by simp)) (show x ∈ S ∩ univ from ⟨hx,mem_univ _⟩)
  rw [inter_univ] at H
  rw [H]
  exact intervalIntegral.norm_integral_le_of_norm_le_const
    (fun t ht ↦ (hb t (Ioc_subset_Icc_self (by simpa only [uIoc_of_le zero_le_one] using ht))).bound i hi x hx)
    |>.trans_eq (by simp)

/-- Integrate first along the increment direction, then back to the base point in the derivative. -/
theorem affine_increment {U : Set X} {F : X → Y} (hU : IsOpen U) (hF : ContDiffOn ℝ ∞ F U)
    {p a b : X} (hseg : ∀ τ ∈ unitInterval, ∀ σ ∈ unitInterval, p+τ • (a+σ • b) ∈ U) :
    F (p+a+b)-F (p+a)-(fderiv ℝ F p) b =
      ∫ σ in (0:ℝ)..1, ∫ τ in (0:ℝ)..1, (fderiv ℝ (fderiv ℝ F) (p+τ • (a+σ • b))) (a+σ • b) b := by
  have hSlice (σ : ℝ) (hσ : σ ∈ unitInterval) : p+a+σ • b ∈ U := by
    simpa only [one_smul,add_assoc] using hseg 1 ⟨zero_le_one,le_rfl⟩ σ hσ
  let G (σ : ℝ) := fderiv ℝ F (p+a+σ • b) b
  have h₁ := CurveMap.along_first (w := (0 : Fin 0 → X)) hU hF hSlice
  have he : CurveMap.along F (p+a) b (Fin.cons b (0 : Fin 0 → X)) = G := by
    funext σ
    change iteratedFDeriv ℝ 1 F (p+a+σ • b) (Fin.cons b (0 : Fin 0 → X)) = G σ
    simp only [G,iteratedFDeriv_one_apply,Fin.cons_zero]
  have hInt : F (p+a+b) - F (p+a) = ∫ σ in (0:ℝ)..1, G σ := by
    rw [he] at h₁
    simpa only [CurveMap.along,zero_smul,one_smul,add_zero,iteratedFDeriv_zero_apply] using h₁
  have hIntG : IntervalIntegrable G volume 0 1 := by
    have H := CurveMap.along_smooth (w := (Fin.cons b (0 : Fin 0 → X))) hU hF hSlice
    rw [he] at H
    exact H.continuousOn.intervalIntegrable_of_Icc zero_le_one
  have h₂ (σ : ℝ) (hσ : σ ∈ unitInterval) :
      G σ - fderiv ℝ F p b =
        ∫ τ in (0:ℝ)..1, fderiv ℝ (fderiv ℝ F) (p+τ • (a+σ • b)) (a+σ • b) b := by
    have H := CurveMap.along_first (w := (fun _ : Fin 1 ↦ b)) hU hF (fun τ hτ ↦ hseg τ hτ σ hσ)
    simp only [CurveMap.along,zero_smul,one_smul,add_zero,iteratedFDeriv_one_apply,G,add_assoc] at H ⊢
    rw [H]
    apply intervalIntegral.integral_congr
    intro τ hτ
    rw [uIcc_of_le zero_le_one] at hτ
    change iteratedFDeriv ℝ 2 F (p+τ • (a+σ • b)) (Fin.cons (a+σ • b) (fun _ : Fin 1 ↦ b)) =
      fderiv ℝ (fderiv ℝ F) (p+τ • (a+σ • b)) (a+σ • b) b
    rw [hessian_apply hU hF (hseg τ hτ σ hσ)]
    congr 1
    ext i
    fin_cases i <;> rfl
  calc
    _ = ∫ σ in (0:ℝ)..1, G σ - fderiv ℝ F p b := by
      rw [hInt,intervalIntegral.integral_sub hIntG intervalIntegrable_const,intervalIntegral.integral_const,
        sub_zero,one_smul]
    _ = _ := intervalIntegral.integral_congr fun σ hσ ↦ h₂ σ (by simpa only [uIcc_of_le zero_le_one] using hσ)

/-- A uniform compact-set bound for the quadratic remainder in the joint derivatives. -/
theorem increment_bound {U T : Set X} {F : X → Y} (hU : IsOpen U) (hF : ContDiffOn ℝ ∞ F U)
    (hT : IsCompact T) (hTU : T ⊆ U) (k : ℕ) {B : ℝ} (hB : 0 ≤ B) :
    ∃ C ≥ 0, ∀ {S : Set Z} {p a b : Z → X} {η η' : ℝ},
      Convex ℝ S → UniqueDiffOn ℝ S → η ≤ 1 → η' ≤ 1 →
      JetBound k S p B → JetBound k S a η → JetBound k S b η' →
      (∀ z ∈ S, ∀ τ ∈ unitInterval, ∀ σ ∈ unitInterval, p z+τ • (a z+σ • b z) ∈ T) →
      JetBound k S (fun z ↦ F (p z+a z+b z) - F (p z+a z) - fderiv ℝ F (p z) (b z))
        (C*(η+η')*η') := by
  let H := fderiv ℝ (fderiv ℝ F)
  have hH := fderiv_smoothOn hU (fderiv_smoothOn hU hF)
  obtain ⟨D,hD,hComp⟩ := compose_compact_model (H := Z) hU hT hTU hH k (show 0 ≤ B+2 by positivity)
  refine ⟨(2:ℝ)^k*((2:ℝ)^k*D),by positivity,?_⟩
  intro S p a b η η' hc hu hη hη' hp ha hb hseg
  let V (z : Z) (σ : ℝ) := a z+σ • b z
  let Q (z : Z) (σ τ : ℝ) := p z+τ • V z σ
  let G (z : Z) (σ τ : ℝ) := H (Q z σ τ) (V z σ) (b z)
  have hg (σ : ℝ) (hσ : σ ∈ unitInterval) (τ : ℝ) (hτ : τ ∈ unitInterval) :
      JetBound k S (fun z ↦ G z σ τ) (((2:ℝ)^k*((2:ℝ)^k*D))*(η+η')*η') := by
    have hσ' : |σ| ≤ 1 := abs_le.mpr ⟨by linarith [hσ.1],hσ.2⟩
    have hτ' : |τ| ≤ 1 := abs_le.mpr ⟨by linarith [hτ.1],hτ.2⟩
    have hV : JetBound k S (V · σ) (η+η') := ha.add (jet_const_smul hb hu hσ') hu
    have hZ : JetBound k S (fun z ↦ Q z σ τ) (B+2) :=
      (hp.add (jet_const_smul hV hu hτ') hu).mono (by linarith)
    have hComp' := hComp hu (fun z hz ↦ hseg z hz τ hτ σ hσ) hZ
    refine (jet_eval (jet_eval hComp' hV hu) hb hu).mono (le_of_eq ?_)
    ring
  have hSmooth : ContDiffOn ℝ ∞ (fun z : (Z × ℝ) × ℝ ↦ G z.1.1 z.1.2 z.2)
      ((S ×ˢ unitInterval) ×ˢ unitInterval) := by
    let W := (S ×ˢ unitInterval) ×ˢ unitInterval
    have hz : MapsTo (fun z : (Z × ℝ) × ℝ ↦ z.1.1) W S := fun _ hz ↦ hz.1.1
    have hP := hp.smooth.comp contDiff_fst.fst.contDiffOn hz
    have hA := ha.smooth.comp contDiff_fst.fst.contDiffOn hz
    have hB' := hb.smooth.comp contDiff_fst.fst.contDiffOn hz
    have hV : ContDiffOn ℝ ∞ (fun z : (Z × ℝ) × ℝ ↦ V z.1.1 z.1.2) W :=
      hA.add (contDiff_fst.snd.contDiffOn.smul hB')
    have hQ : ContDiffOn ℝ ∞ (fun z : (Z × ℝ) × ℝ ↦ Q z.1.1 z.1.2 z.2) W :=
      hP.add (contDiff_snd.contDiffOn.smul hV)
    exact ((hH.comp hQ (fun z hz ↦ hTU (hseg z.1.1 hz.1.1 z.2 hz.2 z.1.2 hz.1.2))).clm_apply hV).clm_apply hB'
  have huσ : UniqueDiffOn ℝ (S ×ˢ unitInterval) := hu.prod (uniqueDiffOn_Icc zero_lt_one)
  have hcσ : Convex ℝ (S ×ˢ unitInterval) := hc.prod (convex_Icc _ _)
  have hsσ : ContDiffOn ℝ ∞ (fun z : Z × ℝ ↦ ∫ τ in (0:ℝ)..1, G z.1 z.2 τ) (S ×ˢ unitInterval) := by
    have H := interval_integral_contDiffOn hcσ isOpen_univ (by simpa only [inter_univ] using huσ)
      zero_lt_one (F := fun z : Z × ℝ ↦ G z.1 z.2) (by simpa only [inter_univ] using (show ContDiffOn ℝ ∞ (uncurry fun z : Z × ℝ ↦ G z.1 z.2)
        ((S ×ˢ unitInterval) ×ˢ unitInterval) from hSmooth))
    simpa only [inter_univ] using H
  refine (interval_jetBound hc hu (F := fun z σ ↦ ∫ τ in (0:ℝ)..1, G z σ τ) hsσ ?_).congr ?_
  · intro σ hσ
    have hsτ : ContDiffOn ℝ ∞ (uncurry (fun z : Z ↦ G z σ)) (S ×ˢ unitInterval) :=
      hSmooth.comp ((contDiff_fst.prodMk contDiff_const).prodMk contDiff_snd).contDiffOn
        (fun z hz ↦ ⟨⟨hz.1,hσ⟩,hz.2⟩)
    exact interval_jetBound hc hu hsτ (fun τ hτ ↦ hg σ hσ τ hτ)
  · intro z hz
    exact affine_increment hU hF (fun τ hτ σ hσ ↦ hTU (hseg z hz τ hτ σ hσ))

end GPFilament.MotionTaylor
