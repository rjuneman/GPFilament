/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.UpdateVortex
public import GPFilament.Approximation.UpdateTime

/-! # The change of the residual under a profile correction -/

@[expose] public noncomputable section

open Set Metric Function
open scoped ContDiff

namespace GPFilament

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

namespace ProfileUpdate

open SymbolCalculus

variable {w : ℝ → ℝ} {a b p₁ p₂ : ℝ} {m : ℕ}

private def Overlap : Region := fun _ ↦ {y | 1 < ‖y‖ ∧ ‖y‖ < 5}

private theorem overlap_open (d : Input) : IsOpen (Overlap d) :=
  (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)

private theorem overlap_cover (d : Input) :
    Overlap d ∪ outer d = {y | 1 < ‖y‖ ∧ ‖y‖ < d.R} := by
  ext y
  constructor
  · rintro (hy | hy)
    · exact ⟨hy.1,hy.2.trans_le ((by norm_num : (5:ℝ) ≤ 20).trans d.scale.scales.2.2.2.1)⟩
    · exact ⟨(by norm_num : (1:ℝ) < 3).trans hy.1,hy.2⟩
  · intro hy
    by_cases h : ‖y‖ < 5
    · exact Or.inl ⟨hy.1,h⟩
    · exact Or.inr ⟨(by norm_num : (3:ℝ) < 5).trans_le (le_of_not_gt h),hy.2⟩

private theorem target_nonneg (d : Input) : 0 ≤ errorRate 6 amp d :=
  mul_nonneg (mul_nonneg d.eps_pos.le (pow_nonneg d.G_pos.le _)) d.nonneg_B

private theorem overlap_components (hw : IsVortexProfile w) (p : ℝ) (L : ℂ →L[ℝ] ℝ) :
    Estimate (StageGood w m a b) m Overlap (errorRate 6 amp) p (fun d v y ↦ L (normalizedDefect w d v y)) := by
  have hc : 0 < w 1 := hw.pos zero_lt_one
  have hCoeff : ContDiff ℝ ∞ (fun y : ℝ² ↦ -Complex.I*reciprocal (w 1) (GLSolvability.vortex w y)) :=
    contDiff_const.mul ((reciprocal_smooth hc).comp hw.toGL.contDiff_vortex)
  have h := (Estimate.mul core_open (core_defect (a := a) (b := b) hw)
    (core_fixed (S := StageGood w m a b) (m := m) hCoeff)).reindex (fun _ _ ↦ mul_one _) (zero_add _)
  have H := (h.lower_core p (fun d _ ↦ target_nonneg d)).restrict overlap_open
    (fun d y hy ↦ mem_ball_zero_iff.mpr hy.2)
  refine (H.congr (g := normalizedDefect w) (fun d _ z hz ↦ ?_)).linear overlap_open L
  have h0 : z.2 ≠ 0 := by
    intro e
    have H := hz.2.1
    norm_num [e] at H
  have hm : w 1 ≤ ‖GLSolvability.vortex w z.2‖ := by
    rw [hw.toGL.norm_vortex_eq h0]
    exact hw.toGL.strictMonoOn.monotoneOn (mem_Ici.mpr zero_le_one)
      (mem_Ici.mpr (zero_le_one.trans hz.2.1.le)) hz.2.1.le
  change defect w d z.1 z.2 * (-Complex.I * reciprocal (w 1) (GLSolvability.vortex w z.2)) =
    defect w d z.1 z.2 / (Complex.I * GLSolvability.vortex w z.2)
  rw [reciprocal_eq hc hm,div_eq_mul_inv,mul_inv,show (Complex.I : ℂ)⁻¹ = -Complex.I from RCLike.inv_I]

private def TargetGood (w : ℝ → ℝ) (m : ℕ) (a b p₁ p₂ : ℝ) (d : Input) : Prop :=
  StageGood w m a b d ∧ (d.T.σ = 0 ∨ b ≤ p₁ ∧ a ≤ p₂)

private theorem narrow {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {V : Region} {A : Rate} {p : ℝ} {f : Field E} (h : Estimate (StageGood w m a b) m V A p f) :
    Estimate (TargetGood w m a b p₁ p₂) m V A p f := by
  obtain ⟨C,hC,H⟩ := h
  exact ⟨C,hC,fun d hd ↦ H d hd.1⟩

private theorem time_adjust {p q : ℝ} (L : ℂ →L[ℝ] ℝ)
    (h : Estimate (StageGood w m a b) m outer (errorRate 6 amp) p (fun d v y ↦ L (timeTerm w d v y)))
    (hp : b ≤ p₁ ∧ a ≤ p₂ → p ≤ q) :
    Estimate (TargetGood w m a b p₁ p₂) m outer (errorRate 6 amp) q (fun d v y ↦ L (timeTerm w d v y)) := by
  obtain ⟨C,hC,H⟩ := h
  refine ⟨C,hC,fun d hd ↦ ?_⟩
  rcases hd.2 with he | ho
  · have eq : (fun v y ↦ L (timeTerm w d v y)) = fun _ _ ↦ 0 := by funext v y; simp [timeTerm,he]
    change IsSymbol m (C*errorRate 6 amp d) q (uSet d.K) (outer d) (fun v y ↦ L (timeTerm w d v y))
    rw [eq]
    refine ⟨contDiffOn_const,fun v hv y hy n hn ↦ ?_⟩
    have H0 : 0 ≤ C*errorRate 6 amp d * (1+‖y‖)^q :=
      mul_nonneg (mul_nonneg hC (target_nonneg d)) (Real.rpow_nonneg (by positivity) _)
    cases n with
    | zero => simpa only [norm_iteratedFDerivWithin_zero,norm_zero] using H0
    | succ n =>
      rw [iteratedFDerivWithin_const_of_ne (Nat.succ_ne_zero _),Pi.zero_apply,norm_zero]
      exact H0
  · exact ⟨(H d hd.1).smooth,fun v hv y hy n hn ↦ (symbol_bound (H d hd.1) hv hy hn).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (one_le_scale y) (hp ho))
        (mul_nonneg hC (target_nonneg d)))⟩

private theorem outer_components (hw : IsVortexProfile w) {p q : ℝ}
    (L : ℂ →L[ℝ] ℝ) (hq : max a b-1 ≤ q)
    (h : Estimate (StageGood w m a b) m outer (errorRate 6 amp) p (fun d v y ↦ L (timeTerm w d v y)))
    (hp : b ≤ p₁ ∧ a ≤ p₂ → p ≤ q) :
    Estimate (TargetGood w m a b p₁ p₂) m outer (errorRate 6 amp) q (fun d v y ↦ L (normalizedDefect w d v y)) := by
  have h₁ := ((outer_normalized_tail (m := m) (a := a) (b := b) hw).linear outer_open L).order hq (fun d _ ↦ target_nonneg d)
  have h₂ := time_adjust (p₁ := p₁) (p₂ := p₂) L h hp
  exact ((narrow h₁).add outer_open h₂).congr (fun d hd z hz ↦ by
    change L (normalizedTail w d z.1 z.2) + L (timeTerm w d z.1 z.2) = L (normalizedDefect w d z.1 z.2)
    rw [← map_add]
    exact congrArg L (outer_defect_eq hw d hd.1 hz).symm)

private theorem joined_components {p : ℝ} {f : Field ℝ}
    (h₁ : Estimate (StageGood w m a b) m Overlap (errorRate 6 amp) p f)
    (h₂ : Estimate (TargetGood w m a b p₁ p₂) m outer (errorRate 6 amp) p f) :
    Estimate (TargetGood w m a b p₁ p₂) m (fun d ↦ {y | 1 < ‖y‖ ∧ ‖y‖ < d.R})
      (errorRate 6 amp) p f := by
  obtain ⟨C₁,hC₁,H₁⟩ := h₁
  obtain ⟨C₂,hC₂,H₂⟩ := h₂
  refine ⟨max C₁ C₂,hC₁.trans (le_max_left _ _),fun d hd ↦ ?_⟩
  change IsSymbol m (max C₁ C₂*errorRate 6 amp d) p (uSet d.K) {y | 1 < ‖y‖ ∧ ‖y‖ < d.R} (f d)
  rw [← overlap_cover d]
  exact union_normal ((H₁ d hd.1).mono le_rfl (mul_le_mul_of_nonneg_right (le_max_left _ _) (target_nonneg d)))
    ((H₂ d hd).mono le_rfl (mul_le_mul_of_nonneg_right (le_max_right _ _) (target_nonneg d)))
    (overlap_open d) (outer_open d)

private theorem final_bound (hw : IsVortexProfile w)
    (h₁ : max a b-1 ≤ p₁) (h₂ : max a b-1 ≤ p₂) :
    ∃ C ≥ 0, ∀ d, TargetGood w m a b p₁ p₂ d →
      IsFieldSymbol w m (C*errorRate 6 amp d) p₁ p₂ (uSet d.K) d.R (defect w d) := by
  have hc := core_defect (m := m) (a := a) (b := b) hw
  obtain ⟨hr,hi⟩ := outer_time_components (w := w) (m := m) (a := a) (b := b)
  have hPhase := joined_components (overlap_components (m := m) (a := a) (b := b) hw p₁ Complex.reCLM)
    (outer_components (p₁ := p₁) (p₂ := p₂) hw Complex.reCLM h₁ hr And.left)
  have hAmp := joined_components (overlap_components (m := m) (a := a) (b := b) hw p₂ Complex.imCLM)
    (outer_components (p₁ := p₁) (p₂ := p₂) hw Complex.imCLM h₂ hi And.right)
  obtain ⟨C₀,hC₀,H₀⟩ := hc
  obtain ⟨C₁,hC₁,H₁⟩ := hPhase
  obtain ⟨C₂,hC₂,H₂⟩ := hAmp
  refine ⟨max C₀ (max C₁ C₂),hC₀.trans (le_max_left _ _),fun d hd ↦ ⟨?_,?_,?_⟩⟩
  · exact (H₀ d hd.1).mono le_rfl (mul_le_mul_of_nonneg_right (le_max_left _ _) (target_nonneg d))
  · exact (H₁ d hd).mono le_rfl
      (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) (target_nonneg d))
  · exact (H₂ d hd).mono le_rfl
      (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) (target_nonneg d))

end ProfileUpdate

/-- A2, A3: the change of the residual under a correction. All terms other than the planar operator are smaller by a factor `ε`. -/
theorem profile_update {w : ℝ → ℝ} (hw : IsVortexProfile w) (a b p₁ p₂ : ℝ) (m : ℕ) : ∃ (m' q : ℕ) (C : ℝ),
    ∀ {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {K : Set P} {G ε R B : ℝ} {𝒯 : TubeCoefficients P} {κ Ξ φ : ℝ × P → ℝ² → ℂ},
      IsStageScale G ε R K → IsSmallOperator m' G ε K R 𝒯 → IsSmallBackground w m' G ε K R κ Ξ → 0 ≤ B →
      IsFieldSymbol w m' (ε * G) 0 (-1) (univ ×ˢ K) R φ → IsFieldSymbol w m' B a b (univ ×ˢ K) R φ →
      a - 1 ≤ p₁ → b - 1 ≤ p₁ → a - 1 ≤ p₂ → b - 1 ≤ p₂ → (𝒯.σ = 0 ∨ b ≤ p₁ ∧ a ≤ p₂) →
      IsFieldSymbol w m (C * G ^ q * ε * B) p₁ p₂ (univ ×ˢ K) R
        (fun v y ↦ stageResidual w 𝒯 K κ (fun v y ↦ Ξ v y + φ v y) v y - stageResidual w 𝒯 K κ Ξ v y - GLSolvability.linearizedOp w (φ v) y) := by
  have H (h₁ : max a b-1 ≤ p₁) (h₂ : max a b-1 ≤ p₂) :=
    ProfileUpdate.final_bound (m := m) hw h₁ h₂
  by_cases h₁ : max a b-1 ≤ p₁ <;> by_cases h₂ : max a b-1 ≤ p₂
  · obtain ⟨C,_,hC⟩ := H h₁ h₂
    refine ⟨m+2,6,C,?_⟩
    intro P hP hP' K G ε R B T κ Ξ φ hs hT hb hB hφ hφ' _ _ _ _ ht
    let d : ProfileUpdate.Input := ⟨P,K,G,ε,R,B,T,κ,Ξ,φ,hs,hB⟩
    have h := hC d ⟨⟨hT,hb,hφ,hφ'⟩,ht⟩
    change IsFieldSymbol w m (C*G^6*ε*B) p₁ p₂ (ProfileUpdate.uSet d.K) d.R (ProfileUpdate.defect w d)
    have hRate : C*G^6*ε*B = C*ProfileUpdate.errorRate 6 ProfileUpdate.amp d := by
      change C*G^6*ε*B = C*(ε*G^6*B)
      ring
    rw [hRate]
    exact h
  all_goals
    refine ⟨m+2,6,0,?_⟩
    intro P hP hP' K G ε R B T κ Ξ φ hs hT hb hB hφ hφ' ha₁ hb₁ ha₂ hb₂ ht
    have H₁ : max a b-1 ≤ p₁ := by rw [sub_le_iff_le_add]; exact max_le (by linarith) (by linarith)
    have H₂ : max a b-1 ≤ p₂ := by rw [sub_le_iff_le_add]; exact max_le (by linarith) (by linarith)
    contradiction

end GPFilament
