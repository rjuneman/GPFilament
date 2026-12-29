/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.InnerFieldBackground
public import GPFilament.Approximation.InnerFieldMatching
public import GPFilament.Approximation.InnerResidualCoreGeometry
public import GPFilament.Approximation.InnerResidualExteriorGeometry
public import GPFilament.Approximation.InnerResidualCorrectionStage
public import GPFilament.Approximation.InnerResidualLargeStage
public import GPFilament.Approximation.InnerResidualOperator
public import GPFilament.Inner.PhaseRate

/-! # The uniform residual estimate for the corrected inner field -/

@[expose] public noncomputable section

open Set Metric Function GLSolvability
open scoped ContDiff

namespace GPFilament

open InnerField WaveResidual ProfileUpdate SymbolCalculus PhaseKernel LeadingProfile TubeOperator

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-- The corrected inner field is small, periodic, and agrees with the loop phase in the outer matching region. -/
theorem inner_field_properties {w : ℝ → ℝ} (hw : IsVortexProfile w) {P : Type}
    [NormedAddCommGroup P] [NormedSpace ℝ P] {L m : ℝ} (hL : 0 < L) (hm : 0 < m)
    (M C₀ : ℕ → ℝ) {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀) :
    ∃ d > 0, ∀ n : ℕ, ∃ (q : ℕ) (C : ℝ), ∀ {ε R R₁ : ℝ} {K : Set P} {G : ℝ}
      {lam : P → ℝ} {γ e₁ e₂ : ℝ → P → ℝ³} {Φ : ℝ → P → ℝ² → ℝ} {β : ℝ → P → ℝ},
      ε ≤ 1/2 → |Real.log ε| ≤ G → R ≤ R₁ → ε*R₁ ≤ d →
      IsStageScale G ε R K → IsTubeFamily L (n+5) M m K lam γ e₁ e₂ →
      IsRelativePhase L ρ₀ K γ e₁ e₂ Φ β →
      IsPhaseBounded L ρ₀ (n+5) (C₀ (n+5)) K lam γ e₁ e₂ Φ β →
      let κ := innerExponent w ε R Φ β
      let Ξ := cutProfile R (innerCorrection hw L ε R₁ lam γ e₁ e₂)
      IsSmallBackground w n (C*G^q) ε K R κ Ξ ∧
        (∀ s, ∀ v ∈ K, ∀ y ∈ ball 0 R, κ (s+L,v) y = κ (s,v) y ∧ Ξ (s+L,v) y = Ξ (s,v) y) ∧
        (∀ s, ∀ v ∈ K, ∀ y : ℝ², 15/32*R ≤ ‖y‖ → ‖y‖ < R →
          Complex.exp (κ (s,v) y) * innerFactor w (Ξ (s,v)) y =
            loopPhase L (γ · v) (tubePoint (γ · v) (e₁ · v) (e₂ · v) s (ε • y))) := by
  let _ : Fact (0 < L) := ⟨hL⟩
  let d := min 1 ρ₀
  refine ⟨d,lt_min zero_lt_one hρ₀,?_⟩
  intro n
  obtain ⟨C,_,q,hB⟩ := inner_background (P := P) (L := L) hw hm M (C₀ (n+5)) ρ₀ n
  refine ⟨q,C,?_⟩
  intro ε R R₁ K G lam γ e₁ e₂ Φ β hε' hlog hRR₁ hρ hs hTube hΦ hΦB
  have hε := hs.scales.2.1
  have hR := hs.scales.2.2.2.1
  have hρ' : ε*R ≤ ρ₀ :=
    ((mul_le_mul_of_nonneg_left hRR₁ hε.le).trans hρ).trans (min_le_right _ _)
  exact ⟨(hB hε' hlog hRR₁ hρ hs hTube hΦ hΦB).1,
    fun s v hv y hy ↦ profiles_periodic hw hTube hΦ hε hρ' s hv hy,
    fun s v hv y hy hy' ↦ profiles_match hw hΦ hε hR hρ' s hv y hy hy'⟩


set_option maxHeartbeats 4000000 in
/-- The residual of the inner field, with a lower bound for the order `n'` of the hypotheses. An estimate that needs the background with more derivatives than the residual uses this form. -/
theorem inner_residual_order {w : ℝ → ℝ} (hw : IsVortexProfile w) {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {L m : ℝ} (hL : 0 < L) (hm : 0 < m) (M C₀ : ℕ → ℝ) {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀) :
    ∃ d > 0, ∀ n : ℕ, ∃ (n' q : ℕ) (C : ℝ), n + 3 ≤ n' ∧ ∀ {ε a R R₁ T G : ℝ} {K : Set P} {lam : ℝ × P → ℝ} {γ e₁ e₂ : ℝ → ℝ × P → ℝ³} {Φ : ℝ → ℝ × P → ℝ² → ℝ} {β : ℝ → ℝ × P → ℝ} {𝒯 : TubeCoefficients (ℝ × P)},
      0 < T → Convex ℝ K → UniqueDiffOn ℝ K → ε ≤ 1 / 2 → |Real.log ε| ≤ G → R ≤ R₁ → ε * R₁ ≤ d → a = 1 ∨ a = ε * |Real.log ε| / √2 → IsStageScale G ε R (Icc 0 T ×ˢ K) →
      IsTubeFamily L n' M m (Icc 0 T ×ˢ K) lam γ e₁ e₂ →
      (∀ f ∈ ({γ, e₁, e₂} : Set (ℝ → ℝ × P → ℝ³)), IsBoundedFamily n' M (Icc 0 T ×ˢ K) fun s v ↦ a⁻¹ • fderivWithin ℝ (f s) (Icc 0 T ×ˢ K) v (1, 0)) →
      IsRelativePhase L ρ₀ (Icc 0 T ×ˢ K) γ e₁ e₂ Φ β → IsPhaseBounded L ρ₀ n' (C₀ n') (Icc 0 T ×ˢ K) lam γ e₁ e₂ Φ β → IsCurveOperator ε a R T K γ e₁ e₂ 𝒯 →
      let κ := innerExponent w ε R Φ β
      let Ξ := cutProfile R (innerCorrection hw L ε R₁ lam γ e₁ e₂)
      let f : ℝ × (ℝ × P) → ℝ² := fun v ↦ curveDefect w L (lam v.2) ε R₁ (γ · v.2) (e₁ · v.2) (e₂ · v.2) (fun s ↦ a⁻¹ • fderivWithin ℝ (γ s) (Icc 0 T ×ˢ K) v.2 (1, 0)) v.1
      IsSmallBackground w n (C * G ^ q) ε (Icc 0 T ×ˢ K) R κ Ξ ∧
        (∀ s, ∀ v ∈ Icc 0 T ×ˢ K, ∀ y ∈ Metric.ball 0 R, κ (s + L, v) y = κ (s, v) y ∧ Ξ (s + L, v) y = Ξ (s, v) y) ∧
        (∀ s, ∀ v ∈ Icc 0 T ×ˢ K, ∀ y : ℝ², 15 / 32 * R ≤ ‖y‖ → ‖y‖ < R → Complex.exp (κ (s, v) y) * innerFactor w (Ξ (s, v)) y = loopPhase L (γ · v) (tubePoint (γ · v) (e₁ · v) (e₂ · v) s (ε • y))) ∧
        IsFieldSymbol w n (C * G ^ q * ε ^ 2) (-2) 0 (univ ×ˢ (Icc 0 T ×ˢ K)) R
          (fun v y ↦ stageResidual w 𝒯 (Icc 0 T ×ˢ K) κ Ξ v y - Complex.I * ε * fderiv ℝ (vortex w) y (f v)) := by
  let _ : Fact (0 < L) := ⟨hL⟩
  obtain ⟨d₁,hd₁,hd₁',hModel⟩ := inner_operator_model (P := P) hL hm M
  obtain ⟨d₂,hd₂,hOuter⟩ := corrected_exterior_geometry (P := P) hw hL hm M
  obtain ⟨d₃,hd₃,hRate⟩ := phase_rate (P := P) hL hm M
  let ρ := min 1 (min d₃ ρ₀)
  let d := min ρ (min d₁ d₂)
  have hρ : 0 < ρ := lt_min zero_lt_one (lt_min hd₃ hρ₀)
  have hρ₁ : ρ ≤ 1 := min_le_left _ _
  have hρ₀' : ρ ≤ ρ₀ := (min_le_right _ _).trans (min_le_right _ _)
  have hd : 0 < d := lt_min hρ (lt_min hd₁ hd₂)
  have hd₁' : d ≤ d₁ := (min_le_right _ _).trans (min_le_left _ _)
  have hd₂' : d ≤ d₂ := (min_le_right _ _).trans (min_le_right _ _)
  have hdρ : d ≤ ρ := min_le_left _ _
  have hdε : d ≤ 1 := hdρ.trans hρ₁
  refine ⟨d,hd,?_⟩
  intro n
  obtain ⟨N,p₀,C₀',hUpdate⟩ := correction_update_withoutTime hw n
  let N₀ := max (n+2) N
  let n' := N₀+6
  have hn₀ : n ≤ N₀ := (by omega : n ≤ n+2).trans (le_max_left _ _)
  have hn₁ : n+1 ≤ N₀ := (by omega : n+1 ≤ n+2).trans (le_max_left _ _)
  have hn₂ : n+2 ≤ N₀ := le_max_left _ _
  have hN₀ : N ≤ N₀ := le_max_right _ _
  obtain ⟨A,hA,J₀,hModel⟩ := hModel N₀
  let J := max 0 J₀
  have hJ : 0 ≤ J := le_max_left _ _
  obtain ⟨C₁,hRate⟩ := hRate n
  obtain ⟨B,hB,p,hBg⟩ := inner_background (P := ℝ × P) (L := L) hw hm M (C₀ n') ρ₀ N₀
  obtain ⟨D,hD,p₁,hCorrection⟩ := correction_bound (P := ℝ × P) (L := L) hw N hm M
  obtain ⟨E,hE,hCore⟩ := uncorrected_core_geometry (P := P) (L := L) hw hm M n (A := A) (C := C₀ n') (C₁ := C₁) hJ
  obtain ⟨F,hF,p₂,hTime⟩ := corrected_time_symbols (P := P) (L := L) hw hm M n
  obtain ⟨Y,hY,p₃,hOuter⟩ := hOuter n A
  obtain ⟨U,hU,hUniform⟩ := inner_real_exponent_uniform (P := ℝ × P) (L := L) hw hm M
  obtain ⟨W,hW,hLarge⟩ := large_inner_stage (P := P) (L := L) hw hm M n U
  obtain ⟨Jk,hJk,hFrame⟩ := frame_bounds (P := ℝ × P) (L := L) hm n M
  obtain ⟨Jm,hJm,pm,hMoment⟩ := dual_moment_core_symbol (Q := ℝ × (ℝ × P)) hw n
  obtain ⟨Cp,hPatch⟩ := IsFieldSymbol.of_core (Q := ℝ × (ℝ × P)) hw n (-2) 0
  let K₀ := 1+B+D+J+E
  let q₀ := 1+max p p₁
  let Δ := max 0 C₀' + F
  let qΔ := max (p₀+1) p₂
  let Cc := (1+28*(8:ℝ)^n+20*(4:ℝ)^n+8*(2:ℝ)^n)*(36*max 1 ‖Complex.ofRealCLM‖)^4
  let Csmall := (max 0 Cp)*(Cc*(2+2*E)^4+Δ+Jm*Jk+Y)
  let q₁ := max (n+10) (max 4 (max qΔ (max pm p₃)))
  let C := K₀+(1+W+Csmall)*K₀^q₁
  let q := q₀*q₁
  have hK₀ : 1 ≤ K₀ := by unfold K₀; linarith
  have hΔ : 0 ≤ Δ := by unfold Δ; positivity
  have hCc : 0 ≤ Cc := by unfold Cc; positivity
  have hCsmall : 0 ≤ Csmall := by unfold Csmall; positivity
  refine ⟨n',q,C,by dsimp [n']; omega,?_⟩
  intro ε a R R₁ T G K lam γ e₁ e₂ Φ β 𝒯 hT hK hKu hε' hLog hRR₁ hεR₁ ha hs hTube hVelocity hΦ hΦB h𝒯
  dsimp only
  let S := Icc 0 T ×ˢ K
  let V := exteriorDisc R
  let sSet := uSet S
  let u := sample a S γ e₁ e₂
  let T₀ := coefficients ε a u
  let κ := innerExponent w ε R Φ β
  let Ξ := cutProfile R (innerCorrection hw L ε R₁ lam γ e₁ e₂)
  let X := timeVelocity a S γ
  let H := K₀*G^q₀
  let ξ (v : ℝ × (ℝ × P)) := curveDefect w L (lam v.2) ε R₁
    (γ · v.2) (e₁ · v.2) (e₂ · v.2) (X · v.2) v.1
  let e (v : ℝ × (ℝ × P)) (y : ℝ²) := stageResidual w T₀ S κ Ξ v y -
    Complex.I*ε*fderiv ℝ (vortex w) y (ξ v)
  obtain ⟨hG,hε,_,hR,hεR',hAnn,hLogR⟩ := hs.scales
  have hS : UniqueDiffOn ℝ S := (uniqueDiffOn_Icc hT).prod hKu
  have hSconv : Convex ℝ S := (convex_Icc 0 T).prod hK
  have hsSet : UniqueDiffOn ℝ sSet := uniqueDiffOn_univ.prod hS
  have hV := exteriorDisc_open R
  have hε₁ : ε ≤ 1 := by linarith
  have hεR : ε*R ≤ d := (mul_le_mul_of_nonneg_left hRR₁ hε.le).trans hεR₁
  have hεRρ : ε*R ≤ ρ := hεR.trans hdρ
  have hεRρ₀ : ε*R ≤ ρ₀ := hεRρ.trans hρ₀'
  have hVelocity' (k : ℕ) (hk : k ≤ n') (g : ℝ → ℝ × P → ℝ³) (hg : g ∈ ({γ,e₁,e₂} : Set _)) :=
    boundedFamily_order (hVelocity g hg) hk
  have hX (k : ℕ) (hk : k ≤ n') : IsBoundedFamily k M S X := hVelocity' k hk γ (by simp)
  have hTube' (k : ℕ) (hk : k ≤ n') := PhaseKernel.IsTubeFamily.of_le hTube hk
  have hBound (k : ℕ) (hk : k ≤ n') : IsPhaseBounded L ρ₀ k (C₀ n') S lam γ e₁ e₂ Φ β :=
    ⟨fun j hj hj' v hv ↦ hΦB.axis j hj (hj'.trans hk) v hv,⟨hΦB.rest.smooth,fun j l hj s v hv z hz hz' ↦ hΦB.rest.bound j l (hj.trans hk) s v hv z hz hz'⟩⟩
  have hφSmooth := relative_phase_smooth hm hSconv hS (n := 0)
    (hTube' 4 (by dsimp [n']; omega)) hΦ (hBound n' le_rfl)
  obtain ⟨hu,hT₀',hOp,hSpeed,hFactor⟩ := hModel hKu hT hε hε' (hεR.trans hd₁') hLog ha
    (hTube' (N₀+3) (by dsimp [n']; omega)) (hVelocity' N₀ (by dsimp [n']; omega))
  obtain ⟨hBackground,hPhase⟩ := hBg hε' hLog hRR₁
    (hεR₁.trans (le_min hdε (hdρ.trans hρ₀'))) hs
    (hTube' (N₀+5) (by dsimp [n']; omega)) hΦ (hBound (N₀+5) (by dsimp [n']; omega))
  have hH₁ : 1 ≤ H := one_le_mul_of_one_le_of_one_le hK₀ (one_le_pow₀ hG)
  have hKG : G ≤ H := (le_self_pow₀ hG (by dsimp [q₀]; omega)).trans
    (le_mul_of_one_le_left (by positivity) hK₀)
  have hLe {c : ℝ} (hc : 0 ≤ c) (hc' : c ≤ K₀) {k : ℕ} (hk : k ≤ q₀) : c*G^k ≤ H :=
    mul_le_mul hc' (pow_le_pow_right₀ hG hk) (by positivity)
      (zero_le_one.trans hK₀)
  have hBK : B ≤ K₀ := by unfold K₀; linarith
  have hDK : D ≤ K₀ := by unfold K₀; linarith
  have hJK : J ≤ K₀ := by unfold K₀; linarith
  have hEK : E ≤ K₀ := by unfold K₀; linarith
  have hBK' : B*G^p ≤ H := hLe hB hBK ((le_max_left p p₁).trans (by dsimp [q₀]; omega))
  have hDK' : D*G^p₁ ≤ H := hLe hD hDK ((le_max_right p p₁).trans (by dsimp [q₀]; omega))
  have hJK' : J*G ≤ H := by simpa only [pow_one] using hLe hJ hJK (show 1 ≤ q₀ by dsimp [q₀]; omega)
  have hEK' : E*G ≤ H := by simpa only [pow_one] using hLe hE hEK (show 1 ≤ q₀ by dsimp [q₀]; omega)
  have hTC : IsSmallOperator N₀ (J*G) ε S R T₀ :=
    small_operator_mono le_rfl (mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith)) hε.le hT₀'
  have hTH : IsSmallOperator N₀ H ε S R T₀ := small_operator_mono le_rfl hJK' hε.le hTC
  have hBH : IsSmallBackground w N₀ H ε S R κ Ξ :=
    small_background_mono le_rfl hBK' hε.le hBackground
  obtain ⟨ha₀,hτ,hσ⟩ := model_time_scale hε hε' ha u
  have hVal := hUniform (Φ := Φ) (β := β) hε hε₁ hR hRR₁ (hεR₁.trans hdε) hSconv hS
    (hTube' 4 (by dsimp [n']; omega))
  have hBig : H^q₁ = K₀^q₁*G^q := by unfold H q; rw [mul_pow,pow_mul]
  have hHq : H ≤ K₀^q₁*G^q := (le_self_pow₀ hH₁ (by dsimp [q₁]; omega)).trans_eq hBig
  have hCq : H ≤ C*G^q := by
    refine hHq.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    unfold C
    exact (le_mul_of_one_le_left (by positivity : 0 ≤ K₀^q₁)
      (show 1 ≤ 1+W+Csmall by linarith)).trans (le_add_of_nonneg_left (by positivity))
  refine ⟨small_background_mono hn₀ hCq hε.le hBH,
    fun s v hv y hy ↦ profiles_periodic hw hTube hΦ hε hεRρ₀ s hv hy,
    fun s v hv y hy hy' ↦ profiles_match hw hΦ hε hR hεRρ₀ s hv y hy hy',?_⟩
  have hSmallOrLarge : ε*H ≤ 1 ∨ 1 ≤ ε*H := le_total _ _
  have hMain : IsFieldSymbol w n (C*G^q*ε^2) (-2) 0 sSet R e := by
    rcases hSmallOrLarge with hSmall | hLarge'
    · have hΞ := hCorrection hε hR hRR₁ (hεR₁.trans hdε) hG hLog hSconv hS
        (hTube' (N+4) (by dsimp [n']; omega))
      have hStatic := hUpdate hs hKG hSmall
        (small_operator_mono hN₀ le_rfl hε.le hTH)
        (small_background_mono hN₀ le_rfl hε.le hBH) (show 0 ≤ ε*(D*G^p₁) by positivity)
        hΞ
      have h0 : C₀'*H^p₀*ε*(ε*(D*G^p₁)) ≤ max 0 C₀' * ε^2 * H^qΔ := by
        have hHp := pow_le_pow_right₀ hH₁ (le_max_left (p₀+1) p₂)
        calc
          _ ≤ max 0 C₀' * H^p₀ * ε*(ε*(D*G^p₁)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) hε.le) (by positivity)
          _ ≤ max 0 C₀' * H^p₀ * ε*(ε*H) := by gcongr
          _ = max 0 C₀' * ε^2 * H^(p₀+1) := by rw [pow_succ]; ring
          _ ≤ _ := by gcongr
      have hStatic' : IsFieldSymbol w n (max 0 C₀'*ε^2*H^qΔ) (-2) (-2) sSet R
          (fun v y ↦ stageResidual w (withoutTime T₀) S κ Ξ v y -
            stageResidual w (withoutTime T₀) S κ 0 v y - GLSolvability.linearizedOp w (Ξ v) y) :=
        ⟨hStatic.core.mono le_rfl h0,hStatic.phase.mono le_rfl h0,hStatic.amplitude.mono le_rfl h0⟩
      have hTime' := hTime hs hε' hRR₁ (hεR₁.trans hdε) hKG hLog ha
        (hTube' (n+5) (by dsimp [n']; omega)) (hVelocity' (n+5) (by dsimp [n']; omega))
        (small_operator_mono hn₀ le_rfl hε.le hTH)
        (small_background_mono hn₁ le_rfl hε.le hBH)
      have htRate : F*ε^2*H^p₂ ≤ F*ε^2*H^qΔ :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hH₁ (le_max_right _ _)) (by positivity)
      have hδ := correction_error_of_time_symbols hS (show 0 ≤ max 0 C₀'*ε^2*H^qΔ by positivity) hStatic'
        ⟨hTime'.core.mono le_rfl htRate,hTime'.phase.mono le_rfl htRate,hTime'.amplitude.mono le_rfl htRate⟩
      let Fδ := Δ*ε^2*H^qΔ
      have hδRate : max 0 C₀'*ε^2*H^qΔ+F*ε^2*H^qΔ = Fδ := by unfold Fδ Δ; ring
      rw [hδRate] at hδ
      have hRate' := (hRate ha₀ hT hρ₀ hK hKu
        (hTube' (n+6) (by dsimp [n']; omega)) (hVelocity' (n+5) (by dsimp [n']; omega)) hΦ hφSmooth).shrink
          (min_le_right 1 (min d₃ ρ₀))
      have hRest := ((hBound (n+2) (by dsimp [n']; omega)).rest).shrink hρ₀'
      have hBKG : (B*G^p)*G ≤ H := by
        rw [mul_assoc B,← pow_succ]
        exact hLe hB hBK (by dsimp [q₀]; omega)
      let Hc := H+E+E*((B*G^p)*G)+E*G
      have hHc : H ≤ Hc := by
        unfold Hc
        linarith [show 0 ≤ E*(B*G^p*G) by positivity,show 0 ≤ E*G by positivity]
      have hHc₁ := hH₁.trans hHc
      have hHcRate : E*G^2+E*(B*G^p)*G^2 ≤ Hc^2 := by
        have h₃ : E*G+E*((B*G^p)*G) ≤ Hc := by unfold Hc; linarith
        calc
          _ = (E*G+E*((B*G^p)*G))*G := by ring
          _ ≤ Hc*Hc := mul_le_mul h₃ (hKG.trans hHc) (by linarith) (by positivity)
          _ = _ := by ring
      have hHc' : Hc ≤ (2+2*E)*H := by
        have hE' := (le_mul_of_one_le_right hE hG).trans hEK'
        unfold Hc
        nlinarith [mul_le_mul_of_nonneg_left hBKG hE,mul_le_mul_of_nonneg_left hKG hE]
      have hCore' := hCore hSconv hS hε hε' hR (le_min (hεRρ.trans hρ₁) hεRρ) hρ₁ hG hLog
        (show 0 ≤ B*G^p by positivity) hHc₁ (hEK'.trans hHc) (hKG.trans hHc)
        (hBK'.trans hHc) hHcRate ha (hTube' (n+6) (by dsimp [n']; omega))
        hΦ.smooth_axis hRest hRate' (hu.of_le_order hn₀) hSpeed hFactor
        (small_operator_mono hn₀ le_rfl hε.le hTC) (small_operator_mono hn₀ hHc hε.le hTH)
        (small_background_mono hn₁ hHc hε.le hBH) (hPhase.mono (by omega) (le_mul_of_one_le_right (by positivity) hG))
      obtain ⟨hk,hb⟩ := hFrame hSconv hS (hTube' (n+4) (by dsimp [n']; omega)) hε hG hLog
      have hLogR₁ : Real.log R₁ ≤ G := by
        have HH := Real.log_nonpos (mul_nonneg hε.le (by linarith : 0 ≤ R₁)) (hεR₁.trans hdε)
        rw [Real.log_mul hε.ne' (by linarith : R₁ ≠ 0)] at HH
        linarith [neg_le_abs (Real.log ε)]
      have hAnn₁ := hAnn.trans (mul_le_mul_of_nonneg_left hRR₁ (by positivity : 0 ≤ G*ε))
      have hmom := hMoment hsSet (show 20 ≤ R₁ by linarith) hG hLogR₁ hε hAnn₁ hJk hk
        (b := frameDrift L ε lam γ e₁ e₂)
      have hIc := corrected_core_assembly hw hS hR hRR₁ hCore' hδ.core hmom
      have hV' : V ⊆ {y : ℝ² | 1 < ‖y‖ ∧ ‖y‖ < R} :=
        fun y hy ↦ ⟨(by norm_num : (1:ℝ) < 3).trans hy.1,hy.2⟩
      have hOuter' := hOuter hT hK hKu ha₀ hε hε' hR hRR₁ (hεR₁.trans hd₂') hεRρ₀ hG hKG hLog hLogR hAnn
        (hTube' (n+5) (by dsimp [n']; omega)) (hX (n+5) (by dsimp [n']; omega)) hΦ (hu.of_le_order hn₀)
        hSpeed hFactor hOp (small_operator_mono hn₀ le_rfl hε.le hTH)
        (small_background_mono hn₀ le_rfl hε.le hBH)
        (restrict_normal hδ.phase hV hV') (restrict_normal hδ.amplitude hV hV')
      let Ksmall := Cc*(2+2*E)^4+Δ+Jm*Jk+Y
      let Bsmall := Ksmall*ε^2*H^q₁
      have hKsmall : 0 ≤ Ksmall := by unfold Ksmall; positivity
      have hCoreRate : (1+28*(8:ℝ)^n+20*(4:ℝ)^n+8*(2:ℝ)^n)*ε^2*(36*max 1 ‖Complex.ofRealCLM‖*Hc)^4 ≤
          Cc*(2+2*E)^4*ε^2*H^q₁ := by
        rw [mul_pow]
        have H' := pow_le_pow_left₀ (show 0 ≤ Hc by linarith) hHc' 4
        rw [mul_pow] at H'
        have h₄ : H^4 ≤ H^q₁ := pow_le_pow_right₀ hH₁
          ((le_max_left 4 _).trans (le_max_right _ _))
        unfold Cc
        calc
          _ ≤ (1+28*(8:ℝ)^n+20*(4:ℝ)^n+8*(2:ℝ)^n)*ε^2*
              ((36*max 1 ‖Complex.ofRealCLM‖)^4*((2+2*E)^4*H^q₁)) := by
            have h := H'.trans (mul_le_mul_of_nonneg_left h₄ (by positivity))
            exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h (by positivity)) (by positivity)
          _ = _ := by ring
      have hδq : H^qΔ ≤ H^q₁ := pow_le_pow_right₀ hH₁
        ((le_max_left qΔ _).trans ((le_max_right 4 _).trans (le_max_right _ _)))
      have hmRate : Jm*Jk*G^pm*ε^3 ≤ Jm*Jk*ε^2*H^q₁ := by
        have hp : G^pm ≤ H^q₁ := (pow_le_pow_left₀ (by linarith) hKG _).trans
          (pow_le_pow_right₀ hH₁ ((le_max_left pm p₃).trans
            ((le_max_right qΔ _).trans ((le_max_right 4 _).trans (le_max_right _ _)))))
        have he : ε^3 ≤ ε^2 := by rw [show (3:ℕ) = 2+1 by norm_num,pow_succ]; exact mul_le_of_le_one_right (sq_nonneg _) hε₁
        calc
          _ = Jm*Jk*ε^3*G^pm := by ring
          _ ≤ _ := by gcongr
      have hOuterRate : Fδ+Y*ε^2*H^p₃ ≤ Bsmall := by
        have hp₃ : H^p₃ ≤ H^q₁ := pow_le_pow_right₀ hH₁ ((le_max_right pm p₃).trans
          ((le_max_right qΔ _).trans ((le_max_right 4 _).trans (le_max_right _ _))))
        have H' : Fδ+Y*ε^2*H^p₃ ≤ (Δ+Y)*ε^2*H^q₁ := calc
          _ ≤ Δ*ε^2*H^q₁+Y*ε^2*H^q₁ := add_le_add
            (mul_le_mul_of_nonneg_left hδq (mul_nonneg hΔ (sq_nonneg _)))
            (mul_le_mul_of_nonneg_left hp₃ (mul_nonneg hY (sq_nonneg _)))
          _ = _ := by ring
        have hSmallRate : Δ+Y ≤ Ksmall := by
          unfold Ksmall
          linarith [show 0 ≤ Cc*(2+2*E)^4 by positivity,mul_nonneg hJm hJk]
        exact H'.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hSmallRate (sq_nonneg _)) (by positivity))
      have hIcore : IsSymbol n Bsmall 0 sSet (ball 0 5) e := by
        refine hIc.mono le_rfl ?_
        calc
          _ ≤ Cc*(2+2*E)^4*ε^2*H^q₁+Δ*ε^2*H^q₁+Jm*Jk*ε^2*H^q₁ := by
            refine add_le_add (add_le_add hCoreRate ?_) hmRate
            exact mul_le_mul_of_nonneg_left hδq (by positivity)
          _ = (Cc*(2+2*E)^4+Δ+Jm*Jk)*ε^2*H^q₁ := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (le_add_of_nonneg_right hY) (sq_nonneg _)) (by positivity)
      have hGlue := hPatch hsSet (by unfold Bsmall; positivity) (show 5 ≤ R by linarith) hIcore
        (hOuter'.1.mono le_rfl hOuterRate) (hOuter'.2.mono le_rfl hOuterRate)
      have hRate : Cp*Bsmall ≤ C*G^q*ε^2 := by
        calc
          _ ≤ (max 0 Cp)*Bsmall := mul_le_mul_of_nonneg_right (le_max_right _ _) (by unfold Bsmall; positivity)
          _ = ((max 0 Cp)*Ksmall)*K₀^q₁*G^q*ε^2 := by unfold Bsmall; rw [hBig]; ring
          _ ≤ _ := by
            unfold C
            have hh : 0 ≤ (max 0 Cp)*Ksmall := by positivity
            have hS : ((max 0 Cp)*Ksmall)*K₀^q₁ ≤ K₀+(1+W+Csmall)*K₀^q₁ := by
              change Csmall*K₀^q₁ ≤ _
              have H : Csmall*K₀^q₁ ≤ (1+W+Csmall)*K₀^q₁ :=
                mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (by positivity)
              exact H.trans (le_add_of_nonneg_left (by positivity))
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hS (by positivity)) (sq_nonneg ε)
      exact ⟨hGlue.core.mono le_rfl hRate,hGlue.phase.mono le_rfl hRate,hGlue.amplitude.mono le_rfl hRate⟩
    · have hLarge'' := hLarge hs hε₁ hRR₁ (hεR.trans hdε) hLog hKG hLarge'
        (hTube' (n+4) (by dsimp [n']; omega)) (hX (n+4) (by dsimp [n']; omega))
        (small_operator_mono hn₀ le_rfl hε.le hTH)
        (small_background_mono hn₂ le_rfl hε.le hBH) (fun v hv y hy ↦ (hVal v hv y hy).2)
      have hRate : W*ε^2*H^(n+10) ≤ C*G^q*ε^2 := by
        calc
          _ ≤ W*ε^2*H^q₁ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hH₁ (le_max_left _ _)) (by positivity)
          _ = (W*K₀^q₁)*G^q*ε^2 := by rw [hBig]; ring
          _ ≤ _ := by
            have H : W*K₀^q₁ ≤ C :=
              (mul_le_mul_of_nonneg_right (show W ≤ 1+W+Csmall by linarith)
                (by positivity)).trans (le_add_of_nonneg_left (by positivity))
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right H (by positivity)) (sq_nonneg ε)
      exact ⟨hLarge''.core.mono le_rfl hRate,hLarge''.phase.mono le_rfl hRate,hLarge''.amplitude.mono le_rfl hRate⟩
  let e' (v : ℝ × (ℝ × P)) (y : ℝ²) := stageResidual w 𝒯 S κ Ξ v y -
    Complex.I*ε*fderiv ℝ (vortex w) y (ξ v)
  obtain ⟨_,_,hSS⟩ := complex_field_symbol (P := ℝ × P) hw n
  have hΞSmooth := (hSS hS (show 5 ≤ R by linarith) (show 0 ≤ ε*H by positivity)
    (small_background_mono hn₀ le_rfl hε.le hBH).correction).smooth
  have he (v : ℝ × (ℝ × P)) (hv : v ∈ sSet) (y : ℝ²) (hy : y ∈ ball 0 R) : e v y = e' v y := by
    have H := residual_eq_of_curveOperator hw hOp h𝒯 hBH.smooth hΞSmooth v.1 hv.2 hy
    simp only [e,e']
    rw [H]
  refine ⟨symbol_congr hMain.core (fun z hz ↦ he z.1 hz.1 z.2 (ball_subset_ball (by linarith) hz.2)),?_ ,?_⟩
  · exact symbol_congr hMain.phase (fun z hz ↦ congrArg Complex.re
      (congrArg (fun t : ℂ ↦ t / (Complex.I*GLSolvability.vortex w z.2)) (he z.1 hz.1 z.2 (mem_ball_zero_iff.mpr hz.2.2))))
  · exact symbol_congr hMain.amplitude (fun z hz ↦ congrArg Complex.im
      (congrArg (fun t : ℂ ↦ t / (Complex.I*GLSolvability.vortex w z.2)) (he z.1 hz.1 z.2 (mem_ball_zero_iff.mpr hz.2.2))))

/-- I8 (Lemma 5.2 and the first improvement in the tube), with the leading part of the first correction: the residual of the inner field is `i ε DW` of the defect of the
curve equation, up to terms of size `ε²`. This holds for slow and for radiative curves. Towards the outside the field is the phase of the curve. -/
theorem inner_residual {w : ℝ → ℝ} (hw : IsVortexProfile w) {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {L m : ℝ} (hL : 0 < L) (hm : 0 < m) (M C₀ : ℕ → ℝ) {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀) :
    ∃ d > 0, ∀ n : ℕ, ∃ (n' q : ℕ) (C : ℝ), ∀ {ε a R R₁ T G : ℝ} {K : Set P} {lam : ℝ × P → ℝ} {γ e₁ e₂ : ℝ → ℝ × P → ℝ³} {Φ : ℝ → ℝ × P → ℝ² → ℝ} {β : ℝ → ℝ × P → ℝ} {𝒯 : TubeCoefficients (ℝ × P)},
      0 < T → Convex ℝ K → UniqueDiffOn ℝ K → ε ≤ 1 / 2 → |Real.log ε| ≤ G → R ≤ R₁ → ε * R₁ ≤ d → a = 1 ∨ a = ε * |Real.log ε| / √2 → IsStageScale G ε R (Icc 0 T ×ˢ K) →
      IsTubeFamily L n' M m (Icc 0 T ×ˢ K) lam γ e₁ e₂ →
      (∀ f ∈ ({γ, e₁, e₂} : Set (ℝ → ℝ × P → ℝ³)), IsBoundedFamily n' M (Icc 0 T ×ˢ K) fun s v ↦ a⁻¹ • fderivWithin ℝ (f s) (Icc 0 T ×ˢ K) v (1, 0)) →
      IsRelativePhase L ρ₀ (Icc 0 T ×ˢ K) γ e₁ e₂ Φ β → IsPhaseBounded L ρ₀ n' (C₀ n') (Icc 0 T ×ˢ K) lam γ e₁ e₂ Φ β → IsCurveOperator ε a R T K γ e₁ e₂ 𝒯 →
      let κ := innerExponent w ε R Φ β
      let Ξ := cutProfile R (innerCorrection hw L ε R₁ lam γ e₁ e₂)
      let f : ℝ × (ℝ × P) → ℝ² := fun v ↦ curveDefect w L (lam v.2) ε R₁ (γ · v.2) (e₁ · v.2) (e₂ · v.2) (fun s ↦ a⁻¹ • fderivWithin ℝ (γ s) (Icc 0 T ×ˢ K) v.2 (1, 0)) v.1
      IsSmallBackground w n (C * G ^ q) ε (Icc 0 T ×ˢ K) R κ Ξ ∧
        (∀ s, ∀ v ∈ Icc 0 T ×ˢ K, ∀ y ∈ Metric.ball 0 R, κ (s + L, v) y = κ (s, v) y ∧ Ξ (s + L, v) y = Ξ (s, v) y) ∧
        (∀ s, ∀ v ∈ Icc 0 T ×ˢ K, ∀ y : ℝ², 15 / 32 * R ≤ ‖y‖ → ‖y‖ < R → Complex.exp (κ (s, v) y) * innerFactor w (Ξ (s, v)) y = loopPhase L (γ · v) (tubePoint (γ · v) (e₁ · v) (e₂ · v) s (ε • y))) ∧
        IsFieldSymbol w n (C * G ^ q * ε ^ 2) (-2) 0 (univ ×ˢ (Icc 0 T ×ˢ K)) R
          (fun v y ↦ stageResidual w 𝒯 (Icc 0 T ×ˢ K) κ Ξ v y - Complex.I * ε * fderiv ℝ (vortex w) y (f v)) := by
  obtain ⟨d, hd, h⟩ := inner_residual_order (P := P) hw hL hm M C₀ hρ₀
  refine ⟨d, hd, fun n ↦ ?_⟩
  obtain ⟨n', q, C, _, H⟩ := h n
  exact ⟨n', q, C, H⟩

end GPFilament
