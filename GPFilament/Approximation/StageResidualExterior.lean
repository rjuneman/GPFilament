/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.FarPhaseRegular
public import GPFilament.Approximation.FarPhaseBiotBounds
public import GPFilament.Phase.SolidAnglePhase
public import GPFilament.Approximation.StageResidualNorm
public import GPFilament.Approximation.StageResidualExponent
public import GPFilament.Approximation.StageResidualBackground
import GPFilament.Approximation.TubeCutoffGeometry
import GPFilament.Approximation.CurveStepBounds
import GPFilament.Approximation.MotionFamilyModel

/-! # Uniform derivatives of the separated phase's regularized kernel -/

@[expose] public noncomputable section

open Set Metric Function Filter ContinuousLinearMap
open scoped ContDiff Topology InnerProductSpace

set_option maxSynthPendingDepth 12

namespace GPFilament.StageResidual

open FarPhase PhaseKernel

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

private theorem inverseSquare_jet_scale (k : ℕ) {r : ℝ} (hr : 0 < r) {y : ℝ³} (hy : y ≠ 0) :
    r^k * ‖iteratedFDeriv ℝ k inverseSquare (r • y)‖ =
      (r^2)⁻¹ * ‖iteratedFDeriv ℝ k inverseSquare y‖ := by
  let L : ℝ³ →L[ℝ] ℝ³ := r • ContinuousLinearMap.id ℝ ℝ³
  let U := ({0} : Set ℝ³)ᶜ
  have hU : IsOpen U := isClosed_singleton.isOpen_compl
  have hm : MapsTo L U U := fun z hz ↦ by
    change r • z ≠ 0
    exact smul_ne_zero hr.ne' hz
  have hEq : inverseSquare ∘ L = (r^2)⁻¹ • inverseSquare :=
    funext fun z ↦ inverseSquare_scale hr z
  have hyU : y ∈ U := hy
  have hA := affine_iterated L.toContinuousAffineMap hU.uniqueDiffOn hU.uniqueDiffOn
    hm hyU (inverseSquare_smooth.of_le (by simp : (k : ℕ∞ω) ≤ ∞))
  have hs : ContDiffWithinAt ℝ k inverseSquare U y :=
    (inverseSquare_smooth y hyU).of_le (by simp)
  have heL :
      (iteratedFDerivWithin ℝ k inverseSquare U (r • y)).compContinuousLinearMap (fun _ ↦ L) =
        r^k • iteratedFDerivWithin ℝ k inverseSquare U (r • y) := by
    apply ContinuousMultilinearMap.ext
    intro z
    rw [ContinuousMultilinearMap.compContinuousLinearMap_apply]
    change iteratedFDerivWithin ℝ k inverseSquare U (r • y) (fun i ↦ r • z i) =
      r^k • iteratedFDerivWithin ℝ k inverseSquare U (r • y) z
    simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
      (iteratedFDerivWithin ℝ k inverseSquare U (r • y)).map_smul_univ (fun _ ↦ r) z
  change iteratedFDerivWithin ℝ k (inverseSquare ∘ L) U y = _ at hA
  rw [hEq,iteratedFDerivWithin_const_smul_apply (a := (r^2)⁻¹) hs hU.uniqueDiffOn hyU,
    ContinuousLinearMap.toContinuousAffineMap_contLinear,
    show L.toContinuousAffineMap y = r • y from rfl,heL,
    iteratedFDerivWithin_of_isOpen _ hU (show r • y ∈ U from hm hyU), iteratedFDerivWithin_of_isOpen _ hU hyU] at hA
  have h := congrArg norm hA.symm
  simpa only [norm_smul,Real.norm_of_nonneg (pow_nonneg hr.le _),
    Real.norm_of_nonneg (inv_nonneg.mpr (sq_nonneg _))] using h

/-- All fixed-order derivatives of the regularized kernel are bounded over the entire space. -/
theorem regularKernel_jet {ρ : ℝ} (hρ : 0 < ρ) (n : ℕ) :
    ∃ B ≥ 0, JetBound n univ (regularKernel ρ) B := by
  let r := max 1 (ρ+1)
  have hρr : ρ < r := by dsimp [r]; linarith [le_max_right 1 (ρ+1)]
  have hr : 1 ≤ r := le_max_left _ _
  obtain ⟨A,hA,hBall⟩ := compact_model_bound isOpen_univ
    (isCompact_closedBall (0:ℝ³) r) (subset_univ _) (regularKernel_smooth hρ).contDiffOn n
  let U := ({0} : Set ℝ³)ᶜ
  have hU : IsOpen U := isClosed_singleton.isOpen_compl
  have hsU : sphere (0:ℝ³) 1 ⊆ U := by
    intro y hy
    change y ≠ 0
    have H := mem_sphere_zero_iff_norm.mp hy
    exact norm_pos_iff.mp (by linarith)
  obtain ⟨C,hC,hSphere⟩ := compact_model_bound hU
    (isCompact_sphere (0:ℝ³) 1) hsU inverseSquare_smooth n
  refine ⟨max A C,hA.trans (le_max_left _ _),⟨hA.trans (le_max_left _ _),(regularKernel_smooth hρ).contDiffOn,?_⟩⟩
  intro k hk x _
  by_cases hx : ‖x‖ ≤ r
  · exact (hBall k hk x (mem_closedBall_zero_iff.mpr hx)).trans (le_max_left _ _)
  have hx' : r < ‖x‖ := lt_of_not_ge hx
  have hx₀ : 0 < ‖x‖ := zero_lt_one.trans (hr.trans_lt hx')
  let u := ‖x‖⁻¹ • x
  have hu : u ∈ sphere (0:ℝ³) 1 := by
    rw [mem_sphere_zero_iff_norm,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hx₀.le),inv_mul_cancel₀ hx₀.ne']
  have hu' : ‖x‖ • u = x := by dsimp [u]; rw [smul_smul,mul_inv_cancel₀ hx₀.ne',one_smul]
  have h := inverseSquare_jet_scale k hx₀ (hsU hu)
  rw [hu'] at h
  have he : regularKernel ρ =ᶠ[𝓝 x] inverseSquare := by
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds (hρr.trans hx')]
      with z hz using regularKernel_eq hρ hz.le
  rw [iteratedFDerivWithin_univ,(he.iteratedFDeriv (𝕜 := ℝ) (n := k)).eq_of_nhds]
  refine (le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ (n := k) (hr.trans hx'.le))).trans ?_
  rw [h]
  refine (mul_le_of_le_one_left (norm_nonneg _) ?_).trans ?_
  · exact inv_le_one_of_one_le₀ (one_le_pow₀ (n := 2) (hr.trans hx'.le))
  · rw [← iteratedFDerivWithin_of_isOpen _ hU (hsU hu)]
    exact (hSphere k hk u hu).trans (le_max_right _ _)

private theorem regularKernel_comp {T ρ A B : ℝ} (hT : 0 < T) (hA : 0 ≤ A) {n : ℕ}
    (hK : JetBound n univ (regularKernel ρ) B) {g : ℝ³ × ℝ → ℝ³}
    (hg : JetBound n ((univ : Set ℝ³) ×ˢ Icc 0 T) g A) :
    JetBound n ((univ : Set ℝ³) ×ˢ Icc 0 T) (fun q ↦ regularKernel ρ (q.1-g q))
      ((n.factorial:ℝ)*B*(1+A)^n) := by
  let S := (univ : Set ℝ³) ×ˢ Icc 0 T
  have hS : UniqueDiffOn ℝ S := uniqueDiffOn_univ.prod (uniqueDiffOn_Icc hT)
  let L := ContinuousLinearMap.fst ℝ ℝ³ ℝ
  let P (q : ℝ³ × ℝ) := L q - g q
  have hP : ContDiffOn ℝ ∞ P S := L.contDiff.contDiffOn.sub hg.smooth
  have hLA : EqOn (fderivWithin ℝ L S) (fun _ ↦ L) S :=
    fun x hx ↦ L.hasFDerivWithinAt.fderivWithin (hS x hx)
  have he (k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n) (x) (hx : x ∈ S) :
      ‖iteratedFDerivWithin ℝ k P S x‖ ≤ (1+A)^k := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
    have hL : ‖iteratedFDerivWithin ℝ (j+1) L S x‖ ≤ 1 := by
      rw [← norm_iteratedFDerivWithin_fderivWithin hS hx,hLA.iteratedFDerivWithin j hx]
      exact (JetBound.const (N := j) (S := S) L).bound j le_rfl x hx |>.trans
        (ContinuousLinearMap.norm_fst_le ℝ ℝ³ ℝ)
    have heq : P = L - g := rfl
    rw [heq,iteratedFDerivWithin_sub_apply (L.contDiff.contDiffWithinAt)
      ((hg.smooth x hx).of_le (by simp)) hS hx]
    exact (norm_sub_le ..).trans ((add_le_add hL (hg.bound (j+1) hkn x hx)).trans
      (le_self_pow₀ (by linarith) (by omega)))
  refine ⟨by positivity [hK.nonneg],hK.smooth.comp hP (mapsTo_univ ..),?_⟩
  intro k hk x hx
  refine (norm_iteratedFDerivWithin_comp_le hK.smooth hP (by simp : (k : ℕ∞ω) ≤ ∞)
    uniqueDiffOn_univ hS (mapsTo_univ ..) hx
    (fun j hj ↦ hK.bound j (hj.trans hk) _ (mem_univ _))
    (fun j hj hjk ↦ he j hj (hjk.trans hk) x hx)).trans ?_
  have hBD : 0 ≤ (k.factorial:ℝ)*B := by positivity [hK.nonneg]
  exact mul_le_mul
    (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.factorial_le hk) hK.nonneg)
    (pow_le_pow_right₀ (le_add_of_nonneg_right hA) hk) (by positivity)
    (by positivity [hK.nonneg])

/-- Global bounds for the regularized spatial and temporal phase derivatives. -/
theorem regular_phase_jets {ρ L A : ℝ} (hρ : 0 < ρ) (hL : 0 < L) (hA : 0 ≤ A) (n : ℕ) :
    ∃ B ≥ 0, ∀ {T : ℝ} (_hT : 0 < T) {γ : ℝ → ℝ → ℝ³},
    JetBound (n+1) (univ ×ˢ Icc 0 T) (uncurry γ) A →
    let S := (univ : Set ℝ³) ×ˢ Icc 0 T
    JetBound n S (fun q ↦ bsRegular ρ L (γ · q.2) q.1) B ∧
    JetBound n S (fun q ↦ rateRegular ρ L (γ · q.2) (timeRate T γ · q.2) q.1) B := by
  obtain ⟨K,hK,hReg⟩ := regularKernel_jet hρ n
  let K' := (n.factorial:ℝ)*K*(1+A)^n
  let C := (1/2)*L*(‖Field.cross‖*(2:ℝ)^n*A*K')
  let I : ℝ³ →L[ℝ] ℝ³ →L[ℝ] ℝ := innerSL ℝ
  let D := (1/2)*L*(‖I‖*(2:ℝ)^n*(‖Field.cross‖*(2:ℝ)^n*A*K')*A)
  have hC : 0 ≤ C := by dsimp [C,K']; positivity
  have hD : 0 ≤ D := by dsimp [D,K']; positivity
  refine ⟨max C D,hC.trans (le_max_left _ _),?_⟩
  intro T hT γ hγ S
  have hs : UniqueDiffOn ℝ S := uniqueDiffOn_univ.prod (uniqueDiffOn_Icc hT)
  have hγ' := hγ.of_le_order (by omega : n ≤ n+1)
  have hk (s : ℝ) :
      JetBound n S (fun q ↦ regularKernel ρ (q.1-γ s q.2)) K' :=
    regularKernel_comp hT hA hReg (freeze_jet hT hγ' univ isOpen_univ s)
  let P (w : (ℝ³ × ℝ) × ℝ) := (w.2,w.1.2)
  have hP : ContDiff ℝ ∞ P := contDiff_snd.prodMk (contDiff_snd.comp contDiff_fst)
  have hm : MapsTo P (S ×ˢ Icc 0 L) (univ ×ˢ Icc 0 T) := fun _ h ↦ ⟨mem_univ _,h.1.2⟩
  have hKern : ContDiffOn ℝ ∞ (fun w : (ℝ³ × ℝ) × ℝ ↦ regularKernel ρ (w.1.1 - γ w.2 w.1.2))
      (S ×ˢ Icc 0 L) :=
    (regularKernel_smooth hρ).comp_contDiffOn
      (contDiff_fst.fst.contDiffOn.sub (hγ.smooth.comp hP.contDiffOn hm))
  have hBs := biotModel_bounds (K := fun x c ↦ regularKernel ρ (x-c)) hL n hT isOpen_univ hγ (fun s _ ↦ Bounds.ofJetBound (hk s)) (by simpa only using hKern)
  have hRate := CurveStep.family_rate hT hγ
  have ht := spatial_jetBound (uniqueDiffOn_Icc hT) hγ
  let f (z : ℝ³ × ℝ) (s : ℝ) :=
    I (Field.cross (timeRate T γ s z.2) (regularKernel ρ (z.1-γ s z.2))) (tangent γ s z.2)
  have hCross : ContDiffOn ℝ ∞ (fun w : (ℝ³ × ℝ) × ℝ ↦
      Field.cross (timeRate T γ w.2 w.1.2) (regularKernel ρ (w.1.1-γ w.2 w.1.2))) (S ×ˢ Icc 0 L) :=
    (Field.cross.contDiff.comp_contDiffOn (hRate.smooth.comp hP.contDiffOn hm)).clm_apply hKern
  have hf : ContDiffOn ℝ ∞ (uncurry f) (S ×ˢ Icc 0 L) :=
    (I.contDiff.comp_contDiffOn hCross).clm_apply (ht.smooth.comp hP.contDiffOn hm)
  have hfs (s : ℝ) :
      Bounds n S (f · s) (fun _ ↦ ‖I‖*(2:ℝ)^n*(‖Field.cross‖*(2:ℝ)^n*A*K')*A) :=
    ((Bounds.ofJetBound (freeze_jet hT hRate univ isOpen_univ s)).bilinear Field.cross
      (Bounds.ofJetBound (hk s)) hs).bilinear I
      (Bounds.ofJetBound (freeze_jet hT ht univ isOpen_univ s)) hs
  have hf' := Bounds.integrate (U := univ) (convex_univ.prod (convex_Icc 0 T)) isOpen_univ
    (by simpa only [inter_univ] using hs) hL (by simpa only [inter_univ] using hf)
    (fun s _ ↦ by simpa only [inter_univ] using hfs s)
  have hRate' := (hf'.clm ((1/2:ℝ) • ContinuousLinearMap.id ℝ ℝ) (by simpa only [inter_univ] using hs)).congr
    (g := fun z ↦ rateRegular ρ L (γ · z.2) (timeRate T γ · z.2) z.1) (fun _ _ ↦ rfl)
  have hhRate : Bounds n S (fun z ↦ rateRegular ρ L (γ · z.2) (timeRate T γ · z.2) z.1) (fun _ ↦ D) := by
    rw [inter_univ] at hRate'
    apply hRate'.mono
    intro x _
    dsimp [D]
    rw [norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2),sub_zero,← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by norm_num) ContinuousLinearMap.norm_id_le) hL.le)
      (by positivity)
  exact ⟨⟨hC.trans (le_max_left _ _),hBs.smooth,
      fun i hi x hx ↦ (hBs.bound i hi x hx).trans (le_max_left _ _)⟩,
    ⟨hD.trans (le_max_right _ _),hhRate.smooth,
      fun i hi x hx ↦ (hhRate.bound i hi x hx).trans (le_max_right _ _)⟩⟩

/-- The derivative equation of a unit phase gives uniform higher jets from its logarithmic derivative. -/
theorem phase_jet_of_derivative {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (n : ℕ) {B : ℝ} (hB : 0 ≤ B) :
    ∃ C ≥ 0, ∀ {S : Set E} {f : E → ℂ} {g : E → E →L[ℝ] ℂ},
      UniqueDiffOn ℝ S → ContDiffOn ℝ ∞ f S → (∀ q ∈ S, ‖f q‖ ≤ 1) →
      JetBound n S g B →
      EqOn (fderivWithin ℝ f S) (fun q ↦ f q • g q) S →
      JetBound (n+1) S f C := by
  let L : ℂ →L[ℝ] (E →L[ℝ] ℂ) →L[ℝ] (E →L[ℝ] ℂ) := lsmul ℝ ℂ
  have H (m : ℕ) : ∃ C ≥ 0, ∀ {S : Set E} {f : E → ℂ} {g : E → E →L[ℝ] ℂ},
      UniqueDiffOn ℝ S → ContDiffOn ℝ ∞ f S → (∀ q ∈ S, ‖f q‖ ≤ 1) →
      JetBound m S g B → EqOn (fderivWithin ℝ f S) (fun q ↦ f q • g q) S →
      JetBound m S f C := by
    induction m with
    | zero =>
      refine ⟨1,zero_le_one,?_⟩
      intro S f g hS hf h1 hg he
      refine ⟨zero_le_one,hf,?_⟩
      intro k hk q hq
      have hk' : k = 0 := by omega
      subst k
      simpa only [norm_iteratedFDerivWithin_zero] using h1 q hq
    | succ m ih =>
      obtain ⟨C,hC,h⟩ := ih
      let D : ℝ := ‖L‖*(2:ℝ)^m*C*B
      have hD : 0 ≤ D := by dsimp [D]; positivity
      refine ⟨max 1 D,zero_le_one.trans (le_max_left _ _),?_⟩
      intro S f g hS hf h1 hg he
      have hfg := ((h hS hf h1 (hg.of_le_order (by omega)) he).bilinear L (hg.of_le_order (by omega)) hS)
      refine ⟨zero_le_one.trans (le_max_left _ _),hf,?_⟩
      intro k hk q hq
      cases k with
      | zero => simpa only [norm_iteratedFDerivWithin_zero] using (h1 q hq).trans (le_max_left _ _)
      | succ k =>
        rw [← norm_iteratedFDerivWithin_fderivWithin hS hq,he.iteratedFDerivWithin k hq]
        exact (hfg.bound k (by omega) q hq).trans (le_max_right _ _)
  obtain ⟨C,hC,h⟩ := H n
  let D : ℝ := ‖L‖*(2:ℝ)^n*C*B
  refine ⟨max 1 D,zero_le_one.trans (le_max_left _ _),?_⟩
  intro S f g hS hf h1 hg he
  have hfg := (h hS hf h1 hg he).bilinear L hg hS
  refine ⟨zero_le_one.trans (le_max_left _ _),hf,?_⟩
  intro k hk q hq
  cases k with
  | zero => simpa only [norm_iteratedFDerivWithin_zero] using (h1 q hq).trans (le_max_left _ _)
  | succ k =>
    rw [← norm_iteratedFDerivWithin_fderivWithin hS hq,he.iteratedFDerivWithin k hq]
    exact (hfg.bound k (by omega) q hq).trans (le_max_right _ _)

private theorem phaseRate_smul {L : ℝ} (g v : ℝ → ℝ³) (x : ℝ³) (a : ℝ) :
    loopPhaseRate L g (a • v) x = a * loopPhaseRate L g v x := by
  unfold loopPhaseRate
  change (1/2:ℝ) * (∫ s in (0:ℝ)..L,
    (‖x-g s‖^3)⁻¹ * ⟪Field.cross (a • v s) (x-g s),deriv g s⟫_ℝ) =
    a*((1/2:ℝ) * ∫ s in (0:ℝ)..L,
      (‖x-g s‖^3)⁻¹ * ⟪Field.cross (v s) (x-g s),deriv g s⟫_ℝ)
  simp_rw [map_smul, smul_apply, real_inner_smul_left,
    mul_left_comm ((‖x - g _‖ ^ 3)⁻¹) a, intervalIntegral.integral_const_mul]
  ring

/-- On a region separated from the moving curve, all fast-time and spatial phase jets are uniformly bounded. -/
theorem exterior_phase_jet {ρ L A : ℝ} (hρ : 0 < ρ) (hL : 0 < L) (hA : 0 ≤ A) (n : ℕ) :
    ∃ B ≥ 0, ∀ {T : ℝ} (_hT : 0 < T) {γ : ℝ → ℝ → ℝ³},
    JetBound (n+1) (univ ×ˢ Icc 0 T) (uncurry γ) A →
    (∀ τ ∈ Icc 0 T, Periodic (γ · τ) L) →
    ∀ {O : Set (ℝ³ × ℝ)}, IsOpen O →
      (∀ q ∈ ((univ : Set ℝ³) ×ˢ Icc 0 T) ∩ O, ∀ s, ρ ≤ ‖q.1-γ s q.2‖) →
      JetBound (n+1) (((univ : Set ℝ³) ×ˢ Icc 0 T) ∩ O)
        (fun q ↦ loopPhase L (γ · q.2) q.1) B := by
  obtain ⟨B,hB,hReg⟩ := regular_phase_jets hρ hL hA n
  let Lx := ((compL ℝ (ℝ³ × ℝ) ℝ³ ℝ).flip (fst ℝ ℝ³ ℝ)).comp (innerSL ℝ : ℝ³ →L[ℝ] ℝ³ →L[ℝ] ℝ)
  let Lt := (smulRightL ℝ ℝ ℝ (ℝ³ × ℝ) ℝ) (snd ℝ ℝ³ ℝ)
  let Lc := (compL ℝ (ℝ³ × ℝ) ℝ ℂ) (Complex.I • Complex.ofRealCLM)
  let J := ‖Lc‖*(‖Lx‖*B+‖Lt‖*B)
  obtain ⟨C,hC,hPhase⟩ := phase_jet_of_derivative (E := ℝ³ × ℝ) n (B := J) (by positivity)
  refine ⟨C,hC,?_⟩
  intro T hT γ hγ hper O hO hsep
  let S := (univ : Set ℝ³) ×ˢ Icc 0 T
  let S' := S ∩ O
  let f (q : ℝ³ × ℝ) := loopPhase L (γ · q.2) q.1
  let v (q : ℝ³ × ℝ) := bsRegular ρ L (γ · q.2) q.1
  let r (q : ℝ³ × ℝ) := rateRegular ρ L (γ · q.2) (timeRate T γ · q.2) q.1
  let g (q : ℝ³ × ℝ) := Lc (Lx (v q) + Lt (r q))
  have hS : UniqueDiffOn ℝ S := uniqueDiffOn_univ.prod (uniqueDiffOn_Icc hT)
  have hS' : UniqueDiffOn ℝ S' := hS.inter hO
  obtain ⟨hv,hr⟩ := hReg hT hγ
  have hg := ((((hv.clm Lx hS).add (hr.clm Lt hS) hS).clm Lc hS) :
    JetBound n S g J)
  have hg' := MotionFamily.jet_restrict hg hS' hS inter_subset_left
  have hE : S' ⊆ curveExterior (Icc 0 T) γ := by
    intro p hp
    exact ⟨hp.1.2,fun s he ↦ (hρ.not_ge) (by simpa [he] using hsep p hp s)⟩
  have hf := solid_angle_phase hL (convex_Icc 0 T) (uniqueDiffOn_Icc hT) hγ.smooth hper
  refine hPhase hS' (hf.1.mono hE) (fun q hq ↦ (hf.2 q (hE hq)).1.le) hg' ?_
  intro p hp
  have hset : S' =ᶠ[𝓝 p] curveExterior (Icc 0 T) γ := by
    filter_upwards [hO.mem_nhds hp.2] with q hq
    exact ⟨fun h ↦ hE h,fun h ↦ ⟨⟨mem_univ _,h.1⟩,hq⟩⟩
  rw [fderivWithin_congr_set hset]
  apply ContinuousLinearMap.ext
  intro w
  rw [(hf.2 p (hE hp)).2 w]
  have hVel : (fun s ↦ fderivWithin ℝ (γ s) (Icc 0 T) p.2 w.2) =
      w.2 • (timeRate T γ · p.2) := by
    funext s
    change fderivWithin ℝ (γ s) (Icc 0 T) p.2 w.2 = w.2 • derivWithin (γ s) (Icc 0 T) p.2
    rw [← fderivWithin_derivWithin, ← map_smul]
    change fderivWithin ℝ (γ s) (Icc 0 T) p.2 w.2 =
      fderivWithin ℝ (γ s) (Icc 0 T) p.2 (w.2*1)
    rw [mul_one]
  rw [hVel,phaseRate_smul,← bsRegular_eq hρ L _ _ (hsep p hp),
    ← rateRegular_eq hρ L _ _ _ (hsep p hp)]
  change _ = f p * (Complex.I * ((⟪v p,w.1⟫_ℝ + w.2 * r p : ℝ) : ℂ))
  rw [mul_comm (f p)]

/-- Use the exterior expression in a relative neighborhood and return its physical jets. -/
theorem exterior_carrier_jets {ρ L A : ℝ} (hρ : 0 < ρ) (hL : 0 < L) (hA : 0 ≤ A) (n : ℕ) :
    ∃ B ≥ 0, ∀ {ε c T : ℝ}, 0 < ε → ε ≤ 1 → 0 < c → ε ≤ 2*c → 0 < T →
      ∀ {γ : ℝ → ℝ → ℝ³} {F U : ℝ³ → ℝ → ℂ},
      JetBound (n+1) (univ ×ˢ Icc 0 T) (uncurry γ) A →
      (∀ τ ∈ Icc 0 T, Periodic (γ · τ) L) →
      ContDiffOn ℝ ∞ (uncurry F) (univ ×ˢ Icc 0 T) →
      (∀ q ∈ (univ : Set ℝ³) ×ˢ Icc 0 T, |(F q.1 q.2).re| ≤ 1) →
      (∀ k, 1 ≤ k → k ≤ n → ∀ q ∈ (univ : Set ℝ³) ×ˢ Icc 0 T,
        ‖iteratedFDerivWithin ℝ k (uncurry F) (univ ×ˢ Icc 0 T) q‖ ≤ 2) →
      ∀ {O : Set (ℝ³ × ℝ)}, IsOpen O →
        (∀ q ∈ ((univ : Set ℝ³) ×ˢ Icc 0 T) ∩ O, ∀ s, ρ ≤ ‖q.1-γ s q.2‖) →
        (∀ q ∈ ((univ : Set ℝ³) ×ˢ Icc 0 T) ∩ O, U q.1 (c*q.2) =
          loopPhase L (γ · q.2) q.1 * Complex.exp (F q.1 q.2)) →
        ∀ x τ, (x,τ) ∈ ((univ : Set ℝ³) ×ˢ Icc 0 T) ∩ O →
          ∀ k ≤ n, ‖iteratedFDerivWithin ℝ k (uncurry U) (univ ×ˢ Icc 0 (c*T)) (x,c*τ)‖ ≤ B / ε^k := by
  obtain ⟨C,hC,hPhase⟩ := exterior_phase_jet hρ hL hA n
  obtain ⟨A',hA',hExp⟩ := exponent_jet (E := ℝ³ × ℝ) n (show (0:ℝ) ≤ 1 by norm_num)
  let L' : ℂ →L[ℝ] ℂ →L[ℝ] ℂ := ContinuousLinearMap.mul ℝ ℂ
  let D := ‖L'‖*(2:ℝ)^n*C*(A'*2^n)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  refine ⟨D*2^n,by positivity,?_⟩
  intro ε c T hε hε₁ hc hεc hT γ F U hγ hPer hF hRe hDeriv O hO hsep hU x τ hx k hk
  let S := (univ : Set ℝ³) ×ˢ Icc 0 T
  let S' := S ∩ O
  let W := (univ : Set ℝ³) ×ˢ Icc 0 (c*T)
  let Aₜ := (ContinuousLinearMap.fst ℝ ℝ³ ℝ).prod (c⁻¹ • ContinuousLinearMap.snd ℝ ℝ³ ℝ)
  let V := W ∩ Aₜ ⁻¹' O
  let p := (x,c*τ)
  have hLp : Aₜ p = (x,τ) := by
    change (x,c⁻¹*(c*τ)) = _
    rw [← mul_assoc,inv_mul_cancel₀ hc.ne',one_mul]
  have hS : UniqueDiffOn ℝ S := uniqueDiffOn_univ.prod (uniqueDiffOn_Icc hT)
  have hS' := hS.inter hO
  have hW : UniqueDiffOn ℝ W := uniqueDiffOn_univ.prod (uniqueDiffOn_Icc (mul_pos hc hT))
  have hO' : IsOpen (Aₜ ⁻¹' O) := hO.preimage Aₜ.continuous
  have hV := hW.inter hO'
  have hp : p ∈ V := by
    refine ⟨⟨mem_univ _,FarResidual.mul_mem hc hx.1.2⟩,?_⟩
    change Aₜ p ∈ O
    rw [hLp]
    exact hx.2
  let f (z : ℝ³ × ℝ) := loopPhase L (γ · z.2) z.1 * Complex.exp (F z.1 z.2)
  have he := hExp (D := 2) (by norm_num) hS hF hRe hDeriv
  have hP := (hPhase hT hγ hPer hO hsep).of_le_order (by omega : n ≤ n+1)
  have hf : JetBound n S' f D :=
    hP.bilinear L' (MotionFamily.jet_restrict he hS' hS inter_subset_left) hS'
  have hLm (q : ℝ³ × ℝ) : Aₜ q = (q.1,q.2/c) := by
    change (q.1,c⁻¹*q.2) = _
    rw [div_eq_inv_mul]
  have hm : MapsTo Aₜ V S' := fun q hq ↦
    ⟨⟨mem_univ _,by rw [hLm]; exact FarResidual.div_mem hc hq.1.2⟩,hq.2⟩
  have hEq : EqOn (uncurry U) (f ∘ Aₜ) V := by
    intro q hq
    have H := hU _ (hm hq)
    change U q.1 q.2 = f (Aₜ q)
    change U (Aₜ q).1 (c*(Aₜ q).2) = f (Aₜ q) at H
    simpa only [hLm,mul_comm c,div_mul_cancel₀ _ hc.ne'] using H
  have hset : V =ᶠ[𝓝 p] W := by
    filter_upwards [hO'.mem_nhds hp.2] with q hq
    exact ⟨fun h ↦ h.1,fun h ↦ ⟨h,hq⟩⟩
  rw [← iteratedFDerivWithin_congr_set hset,hEq.iteratedFDerivWithin k hp]
  have hjet := affine_iterated_bound Aₜ.toContinuousAffineMap hS' hV hm hp
    (hf.smooth.of_le (by simp : (k : ℕ∞ω) ≤ ∞))
  have hL : ‖Aₜ‖ ≤ 2/ε := by
    refine opNorm_le_bound _ (by positivity) fun q ↦ ?_
    have hεc' : c⁻¹ ≤ 2/ε := by rw [← one_div,div_le_div_iff₀ hc hε,one_mul]; exact hεc
    have hε' : 1 ≤ 2/ε := (le_div_iff₀ hε).mpr (by linarith)
    rw [hLm,Prod.norm_def,div_eq_inv_mul,norm_mul,Real.norm_of_nonneg (inv_nonneg.mpr hc.le)]
    exact max_le ((norm_fst_le q).trans (le_mul_of_one_le_left (norm_nonneg q) hε'))
      (mul_le_mul hεc' (norm_snd_le q) (norm_nonneg _) (by positivity))
  rw [ContinuousLinearMap.toContinuousAffineMap_contLinear] at hjet
  refine (hjet.trans (mul_le_mul (hf.bound k hk _ (hm hp))
    (pow_le_pow_left₀ (norm_nonneg _) hL _) (by positivity) hD)).trans ?_
  rw [div_pow,show D*(2^k/ε^k) = D*2^k/ε^k by ring]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hk) hD) (by positivity)

/-- The slow and stage axes stay close enough to apply the separated carrier estimate. -/
theorem stage_exterior_jets {L A r : ℝ} (hL : 0 < L) (hA : 0 ≤ A) (hr : 0 < r) (n : ℕ) :
    ∃ B ≥ 0, ∀ {ε c T G : ℝ}, 0 < ε → ε ≤ 1 → 0 < c → ε ≤ 2*c → 0 < T → 1 ≤ G → ε*G ≤ 1 →
      ∀ {Γ γ : ℝ → ℝ → ℝ³} {α β χ : ℝ³ → ℝ → ℝ} {U : ℝ³ → ℝ → ℂ},
      JetBound (n+1) (univ ×ˢ Icc 0 T) (uncurry γ) A →
      (∀ τ ∈ Icc 0 T, Periodic (γ · τ) L) →
      ContDiffOn ℝ ∞ (uncurry Γ) (univ ×ˢ Icc 0 (c*T)) →
      (∀ t ∈ Icc 0 (c*T), Periodic (Γ · t) L) →
      (∀ s τ, τ ∈ Icc 0 T → ‖γ s τ-Γ s (c*τ)‖ ≤ r/32) →
      IsExteriorField L T c (2/3*r) Γ γ α β χ U →
      ContDiffOn ℝ ∞ (uncurry α) (univ ×ˢ Icc 0 T) →
      ContDiffOn ℝ ∞ (uncurry β) (univ ×ˢ Icc 0 T) →
      (∀ k, 1 ≤ k → k ≤ n → ∀ q ∈ (univ : Set ℝ³) ×ˢ Icc 0 T,
        ‖iteratedFDerivWithin ℝ k (uncurry α) (univ ×ˢ Icc 0 T) q‖ ≤ ε^(5/4:ℝ)*G) →
      HasSlabBound T n (ε^2*G) β →
      ∀ x τ, τ ∈ Icc 0 T → (∀ s, 2/3*r < ‖x-Γ s (c*τ)‖) →
        ∀ k ≤ n, ‖iteratedFDerivWithin ℝ k (uncurry U) (univ ×ˢ Icc 0 (c*T)) (x,c*τ)‖ ≤ B / ε^k := by
  obtain ⟨B,hB,hCarrier⟩ := exterior_carrier_jets (ρ := r/2) (by positivity) hL hA n
  refine ⟨B,hB,?_⟩
  intro ε c T G hε hε₁ hc hεc hT hG hεG Γ γ α β χ U hγ hPer hΓ hΓPer hNear hExterior
    hα hβ hαb hβb x τ hτ hx k hk
  let F (z : ℝ³) (s : ℝ) : ℂ := Complex.I * α z s - β z s
  obtain ⟨hF,hFRe,hFDeriv⟩ := outerExponent_jet hα hβ hT hαb hβb
  have he2 : ε^2 ≤ ε := by nlinarith [mul_nonneg hε.le (sub_nonneg.mpr hε₁)]
  have he54 : ε^(5/4:ℝ) ≤ ε := by
    nth_rw 2 [← Real.rpow_one ε]
    exact Real.rpow_le_rpow_of_exponent_ge hε hε₁ (by norm_num)
  have hB' : ε^2*G ≤ 1 := (mul_le_mul_of_nonneg_right he2 (by positivity)).trans hεG
  have hA' : ε^(5/4:ℝ)*G ≤ 1 := (mul_le_mul_of_nonneg_right he54 (by positivity)).trans hεG
  have hRe (q : ℝ³ × ℝ) (hq : q ∈ (univ : Set ℝ³) ×ˢ Icc 0 T) : |(F q.1 q.2).re| ≤ 1 := by
    have H := hFRe 0 (Nat.zero_le _) q hq
    change |(F q.1 q.2).re| ≤ 1
    simpa only [norm_iteratedFDerivWithin_zero,Real.norm_eq_abs,uncurry] using H.trans hB'
  have hDeriv k hk hkn q hq := (hFDeriv k hk hkn q hq).trans
    (by linarith only [hB',hA'] : ε^(5/4:ℝ)*G + ε^2*G ≤ 2)
  obtain ⟨O,hO,hp,hSep⟩ := TubeCutoff.separated_neighborhood hL hΓ hΓPer
    (p := (x,c*τ)) (FarResidual.mul_mem hc hτ) hx
  let P (q : ℝ³ × ℝ) := (q.1,c*q.2)
  have hP : Continuous P := continuous_fst.prodMk (continuous_const.mul continuous_snd)
  let O' := P ⁻¹' O
  have hO' := hO.preimage hP
  have hm (q : ℝ³ × ℝ) (hq : q ∈ ((univ : Set ℝ³) ×ˢ Icc 0 T) ∩ O') :
      ∀ s, 2/3*r < ‖q.1-Γ s (c*q.2)‖ :=
    hSep (P q) ⟨⟨mem_univ _,FarResidual.mul_mem hc hq.1.2⟩,hq.2⟩
  have hsep (q : ℝ³ × ℝ) (hq : q ∈ ((univ : Set ℝ³) ×ˢ Icc 0 T) ∩ O') :
      ∀ s, r/2 ≤ ‖q.1-γ s q.2‖ := by
    intro s
    have H := norm_add_le (q.1-γ s q.2) (γ s q.2-Γ s (c*q.2))
    rw [sub_add_sub_cancel] at H
    linarith only [H,hm q hq s,hNear s q.2 hq.1.2,hr]
  exact hCarrier hε hε₁ hc hεc hT hγ hPer hF hRe hDeriv hO' hsep
    (fun q hq ↦ (hExterior q.1 q.2 hq.1.2 (fun s ↦ (hm q hq s).le)).2)
    x τ ⟨⟨mem_univ _,hτ⟩,hp⟩ k hk

end GPFilament.StageResidual
