/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.CycleFamilySource
import GPFilament.Approximation.CutSourceTubeAux

/-! # Core and imaginary residual bounds for the next stage -/

@[expose] public noncomputable section

open Set Metric Function ContinuousLinearMap GLSolvability
open scoped ContDiff

namespace GPFilament.CycleFamily

open PhaseKernel ProfileUpdate SymbolCalculus WaveResidual

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
local notation "TubeQ" => ℝ × (ℝ × P)

theorem real_cutoff_envelope (m : ℕ) :
    ∃ B ≥ 0, ∀ {K : Set (TubeQ)} {D : Set ℝ²}, UniqueDiffOn ℝ K → IsOpen D →
      Envelope m K D (fun _ y ↦ matchingCutoff 8 y) (fun _ ↦ B) := by
  obtain ⟨B,hB,hCut⟩ := CutSourceTube.cutoff_symbol (Q := TubeQ) m
  let L : ℝ →L[ℝ] ℝ := -(ContinuousLinearMap.id ℝ ℝ)
  refine ⟨B+1,by positivity,?_⟩
  intro K D hK hD
  have H := ((Envelope.ofSymbol (hCut hK hD)).linear hK hD L).add hK hD
    (Envelope.const (Q := TubeQ) (m := m) (S := K) (D := D) (1:ℝ))
  refine (H.congr ?_).mono ?_
  · intro p hp
    change -(1-matchingCutoff 8 p.2)+1 = matchingCutoff 8 p.2
    ring
  · intro y hy
    simp [L]

theorem cut_core_error {w : ℝ → ℝ} (m J : ℕ) :
    ∃ C ≥ 0, ∀ {K : Set (TubeQ)} {R B : ℝ} {F : (TubeQ) → ℝ² → ℂ},
      UniqueDiffOn ℝ K → 20 ≤ R → 0 ≤ B →
      IsFieldSymbol w m B (J-2) (J-1) K R F →
      IsFieldSymbol w m (C*B) (-1) 0 K R (fun v y ↦ matchingCutoff 8 y*F v y) := by
  obtain ⟨D,hD,hχ⟩ := real_cutoff_envelope (P := P) m
  let L : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.mul ℝ ℝ
  let C₀ := max 1 ‖L‖*(2:ℝ)^m*D
  let C := C₀*(10:ℝ)^(J+1)
  have hC₀ : 0 ≤ C₀ := by unfold C₀; positivity
  have hC : 0 ≤ C := by unfold C; positivity
  refine ⟨C,hC,?_⟩
  intro K R B F hK hR hB hF
  have hCR : C₀ ≤ C := le_mul_of_one_le_right hC₀ (one_le_pow₀ (by norm_num))
  have hCore := (Envelope.ofSymbol (hF.core)).mul hK isOpen_ball ((hχ hK isOpen_ball).ofReal hK isOpen_ball)
  have aux {a p : ℝ} {f : (TubeQ) → ℝ² → ℝ} (ha : a-p ≤ (J:ℝ)+1)
      (hf : IsSymbol m B a K (TubeComparison.annulus R) f) :
      IsSymbol m (C*B) p K (TubeComparison.annulus R) (fun v y ↦ matchingCutoff 8 y*f v y) := by
    let V := TubeComparison.annulus R
    let V₁ := V ∩ ball 0 9
    let V₂ := V ∩ {y : ℝ² | 8 < ‖y‖}
    let g (v : TubeQ) (y : ℝ²) := matchingCutoff 8 y*f v y
    have hV := TubeComparison.annulus_open R
    have hV₁ := hV.inter (isOpen_ball : IsOpen (ball (0:ℝ²) 9))
    have hV₂ := hV.inter (isOpen_lt continuous_const continuous_norm : IsOpen {y : ℝ² | 8 < ‖y‖})
    have H := Envelope.bilinear hK hV₁ L (hχ hK hV₁)
      (Envelope.ofSymbol (restrict_normal hf hV₁ inter_subset_left))
    have h₁ : IsSymbol m (C*B) p K V₁ g := Envelope.toSymbol (H.mono (by
      intro y hy
      have hy₀ : 1 ≤ scale y := one_le_scale y
      have hy₁ : scale y ≤ 10 := by unfold scale; linarith [mem_ball_zero_iff.mp hy.2]
      have hW : scale y^(a-p) ≤ (10:ℝ)^(J+1) := by
        rw [← Real.rpow_natCast]
        exact (Real.rpow_le_rpow_of_exponent_le hy₀ (by push_cast; exact ha)).trans
          (Real.rpow_le_rpow (le_trans zero_le_one hy₀) hy₁ (by positivity))
      have hL : ‖L‖*(2:ℝ)^m*D ≤ C₀ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) hD
      calc
        _ = (‖L‖*(2:ℝ)^m*D)*B*scale y^(a-p)*scale y^p := by
          rw [mul_assoc ((‖L‖*(2:ℝ)^m*D)*B),← Real.rpow_add (scale_pos y)]
          rw [sub_add_cancel]
          ring
        _ ≤ (C₀*B)*(10:ℝ)^(J+1)*scale y^p :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul (mul_le_mul_of_nonneg_right hL hB) hW (by positivity) (mul_nonneg hC₀ hB))
            (by positivity)
        _ = _ := by unfold C; ring))
    have h₂ : IsSymbol m (C*B) p K V₂ g := Envelope.toSymbol
      (((Envelope.const (Q := TubeQ) (m := m) (S := K) (D := V₂) (0:ℝ)).congr (by
        intro z hz
        change 0 = matchingCutoff 8 z.2*f z.1 z.2
        have hy : 8 < ‖z.2‖ := hz.2.2
        rw [Matching.cutoff_zero (by norm_num : (0:ℝ)<8) (by linarith),zero_mul])).mono
          (fun y _ ↦ by rw [norm_zero]; exact mul_nonneg (mul_nonneg hC hB) (Real.rpow_nonneg (scale_pos y).le _)))
    exact restrict_normal (union_normal h₁ h₂ hV₁ hV₂) hV (fun y hy ↦ by
      by_cases h : ‖y‖ < 9
      · exact Or.inl ⟨hy,mem_ball_zero_iff.mpr h⟩
      · exact Or.inr ⟨hy,show 8 < ‖y‖ by linarith [not_lt.mp h]⟩)
  refine ⟨Envelope.toSymbol ((hCore.congr (by intro z hz; apply mul_comm)).mono ?_),?_,?_⟩
  · intro y hy
    simp only [Real.rpow_zero,mul_one]
    have H : (2:ℝ)^m*D ≤ C₀ := by unfold C₀; nlinarith [le_max_left 1 ‖L‖]
    calc
      _ = ((2:ℝ)^m*D)*B := by ring
      _ ≤ C*B := mul_le_mul_of_nonneg_right (H.trans hCR) hB
  · exact CutSourceTube.symbol_congr (aux (by linarith : (J:ℝ)-2-(-1) ≤ J+1) hF.phase)
      (fun v hv y hy ↦ by simp [GLSolvability.psi,mul_div_assoc,Complex.mul_re])
  · exact CutSourceTube.symbol_congr (aux (by linarith : (J:ℝ)-1-0 ≤ J+1) hF.amplitude)
      (fun v hv y hy ↦ by simp [GLSolvability.psi,mul_div_assoc,Complex.mul_im])

theorem imag_cut_error {w : ℝ → ℝ} (hw : IsVortexProfile w) (m J : ℕ) (hJ : 3 ≤ J) :
    ∃ C ≥ 0, ∀ {V₀ : Set P} {S : SettingFamily P} {L A B : ℝ} {b : ℝ → Background} {Y : StageFamily P}
      {Φ : ℝ → ℝ × P → ℝ² → ℝ} {βₐ : ℝ → ℝ × P → ℝ} {U : P → ℝ³ → ℝ → ℂ} {χ : P → ℝ³ → ℝ → ℝ},
      UniqueDiffOn ℝ (Icc 0 S.T ×ˢ V₀) → 20 ≤ S.R → 0 < S.ε → S.ε*(1+S.R) ≤ 1 → 0 ≤ A → 0 ≤ B →
      (∀ p ∈ V₀, IsStageField hw L b (S.member p) (Y.member p)
        (fun s t ↦ Φ s (t,p)) (fun s t ↦ βₐ s (t,p)) (U p)) →
      (∀ v ∈ uSet (Icc 0 S.T ×ˢ V₀), ∀ y ∈ ball 0 S.R,
        χ v.2.2 (point L b S Y v y) (S.c*v.2.1) = matchingCutoff 8 y) →
      IsFieldSymbol w m (B*S.ε^(J+1)*A) (J-2) (J-1) (uSet (Icc 0 S.T ×ˢ V₀)) S.R
        (residual hw L b S Y Φ βₐ U) →
      IsSymbol m (S.ε^4*A*(C*B)) 2 (uSet (Icc 0 S.T ×ˢ V₀)) (ball 0 S.R)
        (fun v y ↦ (cutResidual S.ε (S.c*S.T) (χ v.2.2) (U v.2.2) (point L b S Y v y) (S.c*v.2.1)).im) := by
  obtain ⟨D,hD,hCut⟩ := CutSourceTube.cutoff_symbol (Q := TubeQ) m
  let Lm : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.mul ℝ ℝ
  let C := ‖Lm‖ * (2:ℝ)^m*D
  have hC : 0 ≤ C := by unfold C; positivity
  refine ⟨C,hC,?_⟩
  intro V₀ S L A B b Y Φ βₐ U χ hT hR hε heR hA hB hU hχ hErr
  let K := uSet (Icc 0 S.T ×ˢ V₀)
  let V : Set ℝ² := {y | 5 < ‖y‖ ∧ ‖y‖ < S.R}
  let H (v : TubeQ) (y : ℝ²) := (cutResidual S.ε (S.c*S.T) (χ v.2.2) (U v.2.2) (point L b S Y v y) (S.c*v.2.1)).im
  have hK : UniqueDiffOn ℝ K := uniqueDiffOn_univ.prod hT
  have hV : IsOpen V := (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have he (v : TubeQ) (hv : v ∈ K) (y : ℝ²) (hy : y ∈ V) :
      H v y = (1-matchingCutoff 8 y)*(GLSolvability.psi w (residual hw L b S Y Φ βₐ U v) y).im := by
    have hy' := mem_ball_zero_iff.mpr hy.2
    unfold H cutResidual
    rw [hχ v hv y hy',family_residual_quotient hw hU hv hy' (by linarith [hy.1])]
    simp [Complex.mul_im]
  have htail := Envelope.bilinear hK hV Lm (Envelope.ofSymbol (hCut hK hV))
    (Envelope.ofSymbol (restrict_normal hErr.amplitude hV (fun y hy ↦ ⟨by linarith [hy.1],hy.2⟩)))
  have ht : IsSymbol m (C*(B*S.ε^(J+1)*A)) (J-1) K V H :=
    Envelope.toSymbol ((htail.congr (g := H) (by
      intro z hz
      change (1-matchingCutoff 8 z.2)*(GLSolvability.psi w (residual hw L b S Y Φ βₐ U z.1) z.2).im =
        H z.1 z.2
      exact (he z.1 hz.1 z.2 hz.2).symm)).mono (by
      intro y hy
      simp only [Real.rpow_zero,mul_one,C]
      ring_nf; rfl))
  have hJ' : (0:ℝ) ≤ (J:ℝ)-3 := by
    have H : (3:ℝ) ≤ J := by exact_mod_cast hJ
    linarith
  have hpow : S.ε^(J+1)*(1+S.R)^((J:ℝ)-3) ≤ S.ε^4 := by
    rw [← Real.rpow_natCast,show ((J+1:ℕ):ℝ) = (4:ℕ)+((J:ℝ)-3) by push_cast; ring,
      Real.rpow_add hε,Real.rpow_natCast]
    calc
      _ = S.ε^4*(S.ε*(1+S.R))^((J:ℝ)-3) := by rw [Real.mul_rpow hε.le (by linarith)]; ring
      _ ≤ _ := mul_le_of_le_one_right (by positivity) (Real.rpow_le_one (by positivity) heR hJ')
  have ht' := ht.weaken (p' := 2) (by positivity) (by linarith)
    (fun y hy ↦ mem_ball_zero_iff.mpr hy.2)
  have ht₂ : IsSymbol m (S.ε^4*A*(C*B)) 2 K V H := ht'.mono le_rfl (by
    simp only [show (J:ℝ)-1-2 = (J:ℝ)-3 by ring,max_eq_left hJ']
    calc
      _ = (C*B*A)*(S.ε^(J+1)*(1+S.R)^((J:ℝ)-3)) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left hpow (by positivity)).trans_eq (by ring))
  have hcore : IsSymbol m (S.ε^4*A*(C*B)) 2 K (ball 0 6) H :=
    Envelope.toSymbol (((Envelope.const (Q := TubeQ) (m := m) (S := K) (D := ball 0 6) (0:ℝ)).congr (by
      intro z hz
      have hy := mem_ball_zero_iff.mp hz.2
      have hy' := mem_ball_zero_iff.mpr (hy.trans_le (by linarith : (6:ℝ) ≤ S.R))
      change (0:ℝ) = H z.1 z.2
      unfold H cutResidual
      rw [hχ z.1 hz.1 z.2 hy',Matching.cutoff_one (by norm_num : (0:ℝ)<8) (by linarith)]
      simp)).mono (fun y _ ↦ by
      rw [norm_zero]
      exact mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg hε.le _) hA) (mul_nonneg hC hB))
        (Real.rpow_nonneg (scale_pos y).le _)))
  exact restrict_normal (union_normal hcore ht₂ isOpen_ball hV) isOpen_ball (fun y hy ↦ by
    by_cases h : ‖y‖ < 6
    · exact Or.inl (mem_ball_zero_iff.mpr h)
    · exact Or.inr ⟨show 5 < ‖y‖ by linarith [not_lt.mp h],mem_ball_zero_iff.mp hy⟩)

end GPFilament.CycleFamily

end
