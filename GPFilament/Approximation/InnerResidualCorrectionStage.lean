/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.InnerResidualUpdate
public import GPFilament.Approximation.InnerResidualTubeModel
public import GPFilament.Approximation.InnerFieldBackground
public import GPFilament.Approximation.InnerResidualExteriorTime
public import GPFilament.Approximation.InnerResidualCoreTime
public import GPFilament.Approximation.InnerFieldCorrectionRate
public import GPFilament.Approximation.InnerFieldGlobalSymbols
public import GPFilament.Approximation.InnerResidualCoarseOperator

/-! # The change of the stage residual under the first correction -/

@[expose] public noncomputable section

open Set Metric Function
open scoped ContDiff

namespace GPFilament.InnerField

open LeadingProfile WaveResidual ProfileUpdate SymbolCalculus PhaseKernel TubeOperator

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

theorem corrected_time_symbols {w : ℝ → ℝ} (hw : IsVortexProfile w) {L m : ℝ}
    [Fact (0 < L)] (hm : 0 < m) (M : ℕ → ℝ) (n : ℕ) :
    ∃ B ≥ 0, ∃ p : ℕ, ∀ {K : Set (ℝ × P)} {ε R R₁ G H a : ℝ} {lam : ℝ × P → ℝ}
      {γ e₁ e₂ : ℝ → ℝ × P → ℝ³} {κ : Family (ℝ × P)},
      IsStageScale G ε R K → ε ≤ 1/2 → R ≤ R₁ → ε*R₁ ≤ 1 → G ≤ H → |Real.log ε| ≤ G →
      (a = 1 ∨ a = ε * |Real.log ε| / √2) →
      IsTubeFamily L (n+5) M m K lam γ e₁ e₂ →
      (∀ f ∈ ({γ,e₁,e₂} : Set (ℝ → ℝ × P → ℝ³)), IsBoundedFamily (n+5) M K
        (fun s v ↦ a⁻¹ • fderivWithin ℝ (f s) K v (1,0))) →
      let S := uSet K
      let u := sample a K γ e₁ e₂
      let T := coefficients ε a u
      let Ξ := cutProfile R (innerCorrection hw L ε R₁ lam γ e₁ e₂)
      IsSmallOperator n H ε K R T → IsSmallBackground w (n+1) H ε K R κ Ξ →
      IsFieldSymbol w n (B*ε^2*H^p) (-2) 0 S R (correctionTimeError w T K κ Ξ) := by
  obtain ⟨B,hB,p,hRate⟩ := inner_correction_rate (P := P) (L := L) hw hm n M
  obtain ⟨D,hD,hParts⟩ := correction_parts_symbol (P := ℝ × P) hw (n+1)
  obtain ⟨E,hE,hC⟩ := complex_field_symbol (P := ℝ × P) hw (n+1)
  obtain ⟨W,hW,hW'⟩ := vortex_family_symbol (P := ℝ × P) hw n
  obtain ⟨I,hPatch⟩ := IsFieldSymbol.of_core (Q := ℝ × (ℝ × P)) hw n (-2) 0
  let c := D*E
  let A := max (2*c*(1+(2:ℝ)^n*(2*(1+W)+c))) (2*B)
  let q := max 2 (p+1)
  have hc : 0 ≤ c := by unfold c; positivity
  have hA : 0 ≤ A := (mul_nonneg (by norm_num) hB).trans (le_max_right _ _)
  let C := (max 0 I)*A
  refine ⟨C,by unfold C; positivity,q,?_⟩
  intro K ε R R₁ G H a lam γ e₁ e₂ κ hs hε' hRR₁ hεR₁ hGH hLog ha hTube hVelocity
  dsimp only
  intro hT hBg
  obtain ⟨hG,hε,_,hR,_,_,_⟩ := hs.scales
  let S := uSet K
  let u := sample a K γ e₁ e₂
  let T := coefficients ε a u
  let Ξ := cutProfile R (innerCorrection hw L ε R₁ lam γ e₁ e₂)
  let F := correctionTimeError w T K κ Ξ
  let U := ball (0:ℝ²) 5
  let V := exteriorDisc R
  let R₀ := A*ε^2*H^q
  have hH := hG.trans hGH
  have hH₀ := zero_le_one.trans hH
  have hU : IsOpen U := isOpen_ball
  have hV := exteriorDisc_open R
  have hS : UniqueDiffOn ℝ S := uniqueDiffOn_univ.prod hs.unique
  have hR' : 5 ≤ R := by linarith
  have hUsub : U ⊆ ball 0 R := ball_subset_ball hR'
  have hF := hC hs.unique hR' (mul_nonneg hε.le hH₀) hBg.correction
  obtain ⟨hCut,hLogPart⟩ := hParts hs.unique hR' (by positivity) hF
  have hCut' := (restrict_normal hCut hU hUsub).mono le_rfl (show D*(E*(ε*H)) ≤ ε*(c*H) by
    unfold c; ring_nf; rfl)
  have hLog' := (restrict_normal hLogPart hU hUsub).mono le_rfl (show D*(E*(ε*H)) ≤ ε*(c*H) by
    unfold c; ring_nf; rfl)
  have hκp := (restrict_normal (hBg.param T.τ hT.time.2) hU hUsub).mono (Nat.le_succ n)
    (show H ≤ (1+W)*H by nlinarith [mul_nonneg hW hH₀])
  have hW'' := (restrict_normal (hW' hs.unique) hU hUsub).mono le_rfl
    (show W ≤ (1+W)*H by nlinarith [mul_le_mul_of_nonneg_left hH hW])
  have hκU : Smooth K U κ := hBg.smooth.mono (prod_mono_right hUsub)
  have hΞU : Smooth K U Ξ := hF.smooth.mono (prod_mono_right hUsub)
  have hCore := core_corrected_time_symbol hw hs.unique hU hε (by linarith)
    (show 0 ≤ c*H by positivity) (show 0 ≤ (1+W)*H by positivity)
    hT.time.1 hT.time.2 hκU hΞU hκp hCut' hLog' hW''
  have hCore' : IsSymbol n R₀ 0 S U F := by
    refine hCore.mono le_rfl ?_
    have hQ : H^2 ≤ H^q := pow_le_pow_right₀ hH (le_max_left _ _)
    calc
      _ ≤ 2*ε^2*(c*H)*(H+(2:ℝ)^n*(2*((1+W)*H)+c*H)) := by gcongr
      _ = (2*c*(1+(2:ℝ)^n*(2*(1+W)+c)))*ε^2*H^2 := by ring
      _ ≤ A*ε^2*H^q := by gcongr; exact le_max_left _ _
  obtain ⟨ha₀,hτ,hTime⟩ := model_time_scale hε hε' ha u
  have hR₀ : 0 ≤ R₀ := by unfold R₀; positivity
  have hExterior :
      IsSymbol n R₀ (-2) S V (fun v y ↦ (GLSolvability.psi w (F v) y).re) ∧
        IsSymbol n R₀ 0 S V (fun v y ↦ (GLSolvability.psi w (F v) y).im) := by
    rcases hTime with hσ | hσ
    · have same (t : TubeCoefficients (ℝ × P)) (ht : t.σ = 0) : withoutTime t = t := by
        cases t
        simp_all [withoutTime]
      have hEq : F = 0 := by
        funext v y
        unfold F correctionTimeError
        rw [same T hσ]
        simp
      have hzero (a : ℝ) : IsSymbol n R₀ a S V (fun _ _ ↦ (0:ℝ)) := Envelope.toSymbol
        ((Envelope.const (Q := ℝ × (ℝ × P)) (m := n) (S := S) (D := V) (0:ℝ)).mono
          (by intro y hy; simp only [norm_zero]; positivity [scale_pos y]))
      rw [hEq]
      exact ⟨symbol_congr (hzero (-2)) (fun z hz ↦ by simp [uncurry,GLSolvability.psi]),
        symbol_congr (hzero 0) (fun z hz ↦ by simp [uncurry,GLSolvability.psi])⟩
    · have hTube' := PhaseKernel.IsTubeFamily.of_le hTube (show n+4 ≤ n+5 by omega)
      have hVelocity' (f : ℝ → ℝ × P → ℝ³) (hf : f ∈ ({γ,e₁,e₂} : Set (ℝ → ℝ × P → ℝ³))) :=
        boundedFamily_order (hVelocity f hf) (show n+4 ≤ n+5 by omega)
      obtain ⟨Ξdot,hΞdot,he⟩ := hRate hε ha₀ hR hRR₁ hεR₁ hG hLog hs.convex hs.unique hTube' hVelocity'
      have hss : V ⊆ {y : ℝ² | 1 < ‖y‖ ∧ ‖y‖ < R} :=
        fun y hy ↦ ⟨(by norm_num : (1:ℝ) < 3).trans hy.1,hy.2⟩
      have hfV : Smooth K V Ξ := hF.smooth.mono (prod_mono_right (exteriorDisc_subset R))
      have hκV : Smooth K V κ := hBg.smooth.mono (prod_mono_right (exteriorDisc_subset R))
      have hr (y : ℝ²) (hy : y ∈ V) : ε*scale y ≤ 2 := by
        unfold scale
        rw [mul_add,mul_one]
        linarith [(mul_le_mul_of_nonneg_left hy.2.le hε.le).trans
          ((mul_le_mul_of_nonneg_left hRR₁ hε.le).trans hεR₁)]
      obtain ⟨h₁,h₂⟩ := exterior_correction_time_bound hw hs.unique hV
        (fun y hy ↦ (by norm_num : (2:ℝ) ≤ 3).trans hy.1.le) hκV hfV ha₀ hε (by linarith)
        (abs_nonneg _) (show 0 ≤ B*G^p by positivity) hσ hr
        (fun v hv y hy ↦ by rw [hτ]; exact he v hv y)
        (restrict_normal hΞdot.phase hV hss) (restrict_normal hΞdot.amplitude hV hss)
      have hBound : 2*ε^2 * |Real.log ε| *(B*G^p) ≤ R₀ := by
        have hHp : G^(p+1) ≤ H^q := (pow_le_pow_left₀ (by linarith) hGH _).trans
          (pow_le_pow_right₀ hH (le_max_right _ _))
        calc
          _ ≤ 2*ε^2*G*(B*G^p) := by gcongr
          _ = (2*B)*ε^2*G^(p+1) := by rw [pow_succ]; ring
          _ ≤ _ := by unfold R₀; gcongr; exact le_max_right _ _
      exact ⟨h₁.mono le_rfl hBound,h₂.mono le_rfl hBound⟩
  have hAll := hPatch hS hR₀ hR' hCore' hExterior.1 hExterior.2
  have hBound : I*R₀ ≤ C*ε^2*H^q := calc
    _ ≤ (max 0 I)*R₀ := mul_le_mul_of_nonneg_right (le_max_right _ _) hR₀
    _ = _ := by unfold C R₀; ring
  exact ⟨hAll.core.mono le_rfl hBound,hAll.phase.mono le_rfl hBound,hAll.amplitude.mono le_rfl hBound⟩

theorem correction_error_of_time_symbols {w : ℝ → ℝ} {K : Set P} {T : TubeCoefficients P}
    {κ Ξ : Family P} {n : ℕ} {R A B : ℝ} (hK : UniqueDiffOn ℝ K) (hA : 0 ≤ A)
    (hStatic : IsFieldSymbol w n A (-2) (-2) (uSet K) R (fun v y ↦
      stageResidual w (withoutTime T) K κ Ξ v y-stageResidual w (withoutTime T) K κ 0 v y -
        GLSolvability.linearizedOp w (Ξ v) y))
    (hTime : IsFieldSymbol w n B (-2) 0 (uSet K) R (correctionTimeError w T K κ Ξ)) :
    IsFieldSymbol w n (A+B) (-2) 0 (uSet K) R (fun v y ↦
      stageResidual w T K κ Ξ v y-stageResidual w T K κ 0 v y -
        GLSolvability.linearizedOp w (Ξ v) y) := by
  let S := uSet K
  let V := {y : ℝ² | 1 < ‖y‖ ∧ ‖y‖ < R}
  have hS : UniqueDiffOn ℝ S := uniqueDiffOn_univ.prod hK
  have hV : IsOpen V := (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  let f : Family P := fun v y ↦ stageResidual w (withoutTime T) K κ Ξ v y -
    stageResidual w (withoutTime T) K κ 0 v y - GLSolvability.linearizedOp w (Ξ v) y
  let g := correctionTimeError w T K κ Ξ
  let F : Family P := fun v y ↦ stageResidual w T K κ Ξ v y-stageResidual w T K κ 0 v y -
    GLSolvability.linearizedOp w (Ξ v) y
  have hEq (v : ℝ × P) (y : ℝ²) : f v y + g v y = F v y := by unfold f g F correctionTimeError; ring
  have hPsi (v : ℝ × P) (y : ℝ²) : GLSolvability.psi w (f v) y + GLSolvability.psi w (g v) y =
      GLSolvability.psi w (F v) y := by
    change f v y / _ + g v y / _ = F v y / (Complex.I * GLSolvability.vortex w y)
    rw [← add_div,hEq]
  refine ⟨symbol_congr (hStatic.core.add hS isOpen_ball hTime.core) (fun z hz ↦ hEq z.1 z.2),
    symbol_congr (hStatic.phase.add hS hV hTime.phase) ?_,
    symbol_congr ((symbol_nonpositive_order hA (by norm_num : (-2:ℝ) ≤ 0) hStatic.amplitude).add hS hV hTime.amplitude) ?_⟩
  · intro z hz
    exact (Complex.add_re _ _).symm.trans (congrArg Complex.re (hPsi z.1 z.2))
  · intro z hz
    exact (Complex.add_im _ _).symm.trans (congrArg Complex.im (hPsi z.1 z.2))

end GPFilament.InnerField
