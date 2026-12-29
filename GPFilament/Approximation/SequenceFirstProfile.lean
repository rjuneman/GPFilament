/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Inner.FirstApproximationInner
public import GPFilament.Phase.Quantitative
import GPFilament.Approximation.ChartMotionJets
import GPFilament.Approximation.StageResidualSymbols
import GPFilament.Approximation.InnerFieldGlobalSymbols
import GPFilament.Approximation.MotionTaylorRemainder

/-! # Derivatives of the centred field in the first approximation -/

@[expose] public noncomputable section

open Set Metric Function
open scoped ContDiff

namespace GPFilament.Approximation.Sequence

open PhaseKernel FirstApproximation InnerField StageResidual SymbolCalculus

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

theorem axis_phase_smooth {T : ℝ} {γ : ℝ → ℝ → ℝ³} {β : ℝ → ℝ → ℝ} {ψ : ℝ³ → ℝ → ℝ}
    (hγ : ContDiffOn ℝ ∞ (uncurry γ) (univ ×ˢ Icc 0 T))
    (hβ : ContDiffOn ℝ ∞ (uncurry β) (univ ×ˢ Icc 0 T))
    (hψ : ContDiffOn ℝ ∞ (uncurry ψ) (univ ×ˢ Icc 0 T)) :
    ContDiffOn ℝ ∞ (uncurry (fun s t ↦ β s t + ψ (γ s t) t)) (univ ×ˢ Icc 0 T) := by
  let S : Set (ℝ × ℝ) := univ ×ˢ Icc 0 T
  let A (v : ℝ × ℝ) : ℝ³ × ℝ := (γ v.1 v.2,v.2)
  have hA : ContDiffOn ℝ ∞ A S := hγ.prodMk contDiff_snd.contDiffOn
  have hm : MapsTo A S (univ ×ˢ Icc 0 T) := fun v hv ↦ ⟨mem_univ _,hv.2⟩
  exact hβ.add (ContDiffOn.comp hψ hA hm)

theorem slice_symbol {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {T R B : ℝ} {m : ℕ} (hT : 0 < T)
    {f : (ℝ × ℝ) → ℝ² → E}
    (hf : JetBound m ((univ ×ˢ Icc 0 T) ×ˢ ball (0:ℝ²) R) (uncurry f) B)
    (s : ℝ) {t : ℝ} (ht : t ∈ Icc 0 T) :
    JetBound m (ball (0:ℝ²) R) (f (s,t)) B :=
  hf.affine (freezeLeft (J := ℝ²) (s,t))
    ((uniqueDiffOn_univ.prod (uniqueDiffOn_Icc hT)).prod isOpen_ball.uniqueDiffOn)
    isOpen_ball.uniqueDiffOn (fun _ hy ↦ ⟨⟨mem_univ _,ht⟩,hy⟩)
    (ContinuousLinearMap.norm_inr_le_one ℝ _ _)

theorem outer_profile_jet {T ε c H : ℝ} {m : ℕ} (hT : 0 < T) (hc : 0 < c)
    (hε : 0 ≤ ε) (hε₁ : ε ≤ 1) {s t : ℝ} (ht : t ∈ Icc 0 T) {R : ℝ}
    {γ e₁ e₂ : ℝ → ℝ³} {lam : ℝ} (hf : IsFramedCurve lam γ e₁ e₂)
    {ψ : ℝ³ → ℝ → ℝ} (hψ : ContDiffOn ℝ ∞ (uncurry ψ) (univ ×ˢ Icc 0 T))
    (hB : HasSlabBound (T/c) m H (fun x τ ↦ ψ x (c*τ))) :
    JetBound m (ball (0:ℝ²) R) (fun y ↦ ψ (tubePoint γ e₁ e₂ s (ε • y)) t) H := by
  let L : ℝ² →L[ℝ] ℝ³ := ε •
    ((EuclideanSpace.proj (𝕜 := ℝ) 0).smulRight (e₁ s) +
      (EuclideanSpace.proj (𝕜 := ℝ) 1).smulRight (e₂ s))
  have hL (y : ℝ²) : L y = (ε • y : ℝ²) 0 • e₁ s + (ε • y : ℝ²) 1 • e₂ s := by
    simp [L,smul_add,smul_smul]
  let A : ℝ² →ᴬ[ℝ] ℝ³ × ℝ :=
    (L.toContinuousAffineMap + ContinuousAffineMap.const ℝ ℝ² (γ s)).prod
      (ContinuousAffineMap.const ℝ ℝ² (t/c))
  have hA (y : ℝ²) : A y = (tubePoint γ e₁ e₂ s (ε • y),t/c) := by
    change (L y + γ s,t/c) = _
    rw [hL]
    congr 1
    unfold tubePoint
    abel
  have hAL : ‖A.contLinear‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro y
    simp only [A, ContinuousAffineMap.prod_contLinear, ContinuousAffineMap.add_contLinear,
      ContinuousAffineMap.const_contLinear, ContinuousLinearMap.toContinuousAffineMap_contLinear,
      add_zero]
    change ‖(L y,(0:ℝ))‖ ≤ 1*‖y‖
    simp only [Prod.norm_def,norm_zero,max_eq_left (norm_nonneg _),one_mul]
    rw [hL,hf.normal_norm,norm_smul,Real.norm_of_nonneg hε]
    exact mul_le_of_le_one_left (norm_nonneg _) hε₁
  have hct := mul_div_cancel₀ t hc.ne'
  have ht' : t/c ∈ Icc 0 (T/c) :=
    ⟨div_nonneg ht.1 hc.le,div_le_div_of_nonneg_right ht.2 hc.le⟩
  have hMap : MapsTo (fun p : ℝ³ × ℝ ↦ (p.1,c*p.2)) (univ ×ˢ Icc 0 (T/c)) (univ ×ˢ Icc 0 T) := by
    intro p hp
    exact ⟨mem_univ _,mul_nonneg hc.le hp.2.1,
      (mul_le_mul_of_nonneg_left hp.2.2 hc.le).trans_eq (mul_div_cancel₀ T hc.ne')⟩
  have hJ : JetBound m (univ ×ˢ Icc 0 (T/c)) (uncurry (fun x τ ↦ ψ x (c*τ))) H :=
    ⟨hB.1,hψ.comp (by fun_prop) hMap,fun j hj p hp ↦ hB.2 j hj p.1 p.2 hp.2⟩
  exact (hJ.affine A (uniqueDiffOn_univ.prod (uniqueDiffOn_Icc (div_pos hT hc)))
    isOpen_ball.uniqueDiffOn (fun y _ ↦ by rw [hA]; exact ⟨mem_univ _,ht'⟩) hAL).congr
    (fun y _ ↦ by simp only [comp_apply,hA,uncurry_apply_pair,hct])

/-- On a fixed core disc, the exact exponential and inner correction
preserve the smallness of the normal derivatives. -/
theorem first_profile_jet {w : ℝ → ℝ} (hw : IsVortexProfile w) (m : ℕ) {R₀ : ℝ}
    (hR₀ : 0 < R₀) :
    ∃ (C Q : ℝ), 0 ≤ C ∧ 0 < Q ∧
    ∀ {T ε R H : ℝ} {Φ : ℝ → ℝ → ℝ² → ℝ} {β : ℝ → ℝ → ℝ}
      {Ξ : ℝ × ℝ → ℝ² → ℂ} {s t : ℝ} {ψ₁ ψ₂ : ℝ² → ℝ},
      0 < T → t ∈ Icc 0 T → 0 < ε → ε ≤ 1 → 5 ≤ R → R₀ ≤ 7/16*R → 0 ≤ H → Q*ε*H ≤ 1 →
      IsSymbol m (ε*H) 1 (univ ×ˢ Icc 0 T) (ball 0 R) (cutPhase ε Φ β) →
      IsFieldSymbol w m (ε*H) 0 (-1) (univ ×ˢ Icc 0 T) R Ξ →
      JetBound m (ball 0 R₀) ψ₁ (ε^2*H) → JetBound m (ball 0 R₀) ψ₂ (ε^2*H) →
      JetBound m (ball 0 R₀) (fun y ↦
        Complex.exp (-(Complex.I * (β s t + ψ₁ 0 : ℝ))) *
          (Complex.exp (innerExponent w ε R Φ β (s,t) y +
              (Complex.I * ψ₁ y - ψ₂ y)) * innerFactor w (Ξ (s,t)) y) -
          GLSolvability.vortex w y) (C*ε*H) := by
  obtain ⟨B,hB,hΞ⟩ := complex_field_symbol (P := ℝ) hw m
  obtain ⟨D,hD,hParts⟩ := correction_parts_symbol (P := ℝ) hw m
  obtain ⟨W,hW,hV⟩ := vortex_family_symbol (P := ℝ) hw m
  let I : ℝ →L[ℝ] ℂ := Complex.I • Complex.ofRealCLM
  let J := Complex.ofRealCLM
  let A := ‖I‖*(1+R₀) + D*B + 2*‖I‖ + ‖J‖ + 1
  let P := ContinuousLinearMap.mul ℝ ℂ
  obtain ⟨F,hF,hExp⟩ := ChartMotion.compact_difference (Z := ℝ²) (F := Complex.exp)
    isOpen_univ Complex.contDiff_exp.contDiffOn (isCompact_closedBall (0:ℂ) 1) (subset_univ _) m
    (show (0:ℝ) ≤ 0 from le_rfl)
  let C := D*B + ‖P‖*(2:ℝ)^m*(W+D*B)*(F*A)
  have hA : 1 ≤ A := le_add_of_nonneg_left (by positivity :
    0 ≤ ‖I‖*(1+R₀)+D*B+2*‖I‖+‖J‖)
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  refine ⟨C,A,hC,zero_lt_one.trans_le hA,?_⟩
  intro T ε R H Φ β Ξ s t ψ₁ ψ₂ hT ht hε hε₁ hR hR₀R hH hGate hPh hXi hψ₁ hψ₂
  let V := ball (0:ℝ²) R₀
  have hV' : UniqueDiffOn ℝ V := isOpen_ball.uniqueDiffOn
  have hK := uniqueDiffOn_Icc hT
  have hS : UniqueDiffOn ℝ ((univ : Set ℝ) ×ˢ Icc 0 T) := uniqueDiffOn_univ.prod hK
  have hSub : V ⊆ ball 0 R := ball_subset_ball (by linarith)
  obtain ⟨hX,hLog⟩ := hParts hK hR (by positivity : 0 ≤ B*(ε*H)) (hΞ hK hR (by positivity) hXi)
  have hXj := slice_symbol hT (symbol_jet le_rfl (by positivity) hS isOpen_ball
      (restrict_normal hX isOpen_ball hSub)) s ht
  have hLogj := slice_symbol hT (symbol_jet le_rfl (by positivity) hS isOpen_ball
      (restrict_normal hLog isOpen_ball hSub)) s ht
  have hWj := slice_symbol hT (symbol_jet le_rfl hW hS isOpen_ball (hV (R := R₀) hK)) s ht
  have hPhase₀ : IsSymbol m ((ε*H)*(1+R₀)) 0 (univ ×ˢ Icc 0 T) V (cutPhase ε Φ β) := by
    simpa only [sub_zero,max_eq_left (by norm_num : (0:ℝ) ≤ 1),Real.rpow_one] using
      (restrict_normal hPh isOpen_ball hSub).weaken (p' := 0)
        (show 0 ≤ ε*H by positivity) hR₀.le (Subset.rfl : V ⊆ V)
  have hPj := (slice_symbol hT (symbol_jet le_rfl (by positivity) hS isOpen_ball hPhase₀) s ht).clm I hV'
  have hψ₀ : JetBound m V (fun _ ↦ ψ₁ 0) (ε^2*H) :=
    (JetBound.const _).mono (hψ₁.mapsTo_ball (mem_ball_self hR₀) |> mem_closedBall_zero_iff.mp)
  let z (y : ℝ²) := I (cutPhase ε Φ β (s,t) y) + logPart w (Ξ (s,t)) y +
      I (ψ₁ y) + (-I) (ψ₁ 0) + (-J) (ψ₂ y)
  have hz : JetBound m V z (A*ε*H) := by
    have hh₁ := (hPj.add hLogj hV').add (hψ₁.clm I hV') hV'
    have hh := (hh₁.add (hψ₀.clm (-I) hV') hV').add (hψ₂.clm (-J) hV') hV'
    apply hh.mono
    simp only [norm_neg]
    have hεH : ε^2*H ≤ ε*H := by
      rw [pow_two]
      exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left hε.le hε₁) hH
    have h₁ := mul_le_mul_of_nonneg_left hεH (norm_nonneg I)
    have h₂ := mul_le_mul_of_nonneg_left hεH (norm_nonneg J)
    dsimp only [A]
    nlinarith only [h₁,h₂,show 0 ≤ ε*H from by positivity]
  have hExp' : JetBound m V (fun y ↦ Complex.exp (z y) - 1) (F*(A*ε*H)) := by
    have h0 : JetBound m V (fun _ ↦ (0:ℂ)) 0 := by simpa using JetBound.const (N := m) (S := V) (0:ℂ)
    simpa only [zero_add,Complex.exp_zero] using hExp (convex_ball _ _) hV' hGate h0 hz
      (fun y hy τ hτ ↦ by
        rw [zero_add,mem_closedBall_zero_iff,norm_smul,Real.norm_of_nonneg hτ.1]
        exact (mul_le_of_le_one_left (norm_nonneg _) hτ.2).trans
          ((mem_closedBall_zero_iff.mp (hz.mapsTo_ball hy)).trans hGate))
  have hsmall : ε*H ≤ 1 := calc
    _ ≤ A*(ε*H) := le_mul_of_one_le_left (by positivity) hA
    _ ≤ _ := by rwa [← mul_assoc]
  have hX' : D*(B*(ε*H)) ≤ D*B := by
    rw [← mul_assoc]
    exact mul_le_of_le_one_right (by positivity) hsmall
  have hFinal := (hXj.add ((hWj.add (hXj.mono hX') hV').bilinear P hExp' hV') hV').mono
    (show D*(B*(ε*H)) + ‖P‖*(2:ℝ)^m*(W+D*B)*(F*(A*ε*H)) ≤ C*ε*H by dsimp only [C]; ring_nf; exact le_rfl)
  refine hFinal.congr ?_
  intro y hy
  have hmatch : matchingCutoff (R/2) y = 1 :=
    Matching.cutoff_one (by linarith) ((mem_ball_zero_iff.mp hy).le.trans (by linarith))
  unfold innerExponent innerFactor
  simp only [hmatch,sub_self,zero_mul,Complex.ofReal_zero,sub_zero,Complex.ofReal_add]
  change Complex.exp (-(Complex.I * ((β s t : ℂ) + ψ₁ 0))) *
      (Complex.exp (Complex.I * ((β s t : ℂ) + (cutPhase ε Φ β (s,t) y : ℂ)) +
          (Complex.I * ψ₁ y - ψ₂ y)) *
        ((GLSolvability.vortex w y + (coreCut y : ℂ)*Ξ (s,t) y)*Complex.exp (logPart w (Ξ (s,t)) y))) -
        GLSolvability.vortex w y = _
  have he : z y = -(Complex.I * ((β s t : ℂ) + ψ₁ 0)) +
      (Complex.I * ((β s t : ℂ) + (cutPhase ε Φ β (s,t) y : ℂ)) +
          (Complex.I * ψ₁ y - ψ₂ y)) + logPart w (Ξ (s,t)) y := by
    simp [z,I,J,sub_eq_add_neg]
    ring
  rw [he]
  simp only [Complex.exp_add]
  change _ = (coreCut y : ℂ)*Ξ (s,t) y +
    (GLSolvability.vortex w y + (coreCut y : ℂ)*Ξ (s,t) y) * _
  ring

end GPFilament.Approximation.Sequence
