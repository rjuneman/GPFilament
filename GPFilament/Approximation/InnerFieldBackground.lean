/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.InnerFieldSmooth
public import GPFilament.Approximation.InnerFieldLeadingPhase
public import GPFilament.Approximation.InnerFieldModulus
public import GPFilament.Approximation.InnerFieldCorrectionBounds
public import GPFilament.Approximation.InnerFieldExponentJets

/-! # Smallness of the exponent and the first cut-off correction -/

@[expose] public noncomputable section

open Set Metric Function
open scoped ContDiff

namespace GPFilament.InnerField

open LeadingProfile PhaseKernel SymbolCalculus WaveResidual ProfileUpdate

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

theorem boundedFamily_order {K : Set P} {g : ℝ → P → ℝ³} {M : ℕ → ℝ} {N n : ℕ}
    (h : IsBoundedFamily N M K g) (hn : n ≤ N) : IsBoundedFamily n M K g :=
  ⟨h.smooth,fun i hi ↦ h.bound i (hi.trans hn)⟩

theorem inner_background {w : ℝ → ℝ} (hw : IsVortexProfile w) {L m : ℝ} [Fact (0 < L)]
    (hm : 0 < m) (M : ℕ → ℝ) (C₀ ρ₀ : ℝ) (n : ℕ) :
    ∃ B ≥ 0, ∃ p : ℕ, ∀ {ε R R₁ G : ℝ} {K : Set P} {lam : P → ℝ}
      {γ e₁ e₂ : ℝ → P → ℝ³} {Φ : ℝ → P → ℝ² → ℝ} {β : ℝ → P → ℝ},
      ε ≤ 1/2 → |Real.log ε| ≤ G → R ≤ R₁ → ε*R₁ ≤ min 1 ρ₀ →
      IsStageScale G ε R K → IsTubeFamily L (n+5) M m K lam γ e₁ e₂ →
      IsRelativePhase L ρ₀ K γ e₁ e₂ Φ β → IsPhaseBounded L ρ₀ (n+5) C₀ K lam γ e₁ e₂ Φ β →
      IsSmallBackground w n (B*G^p) ε K R (innerExponent w ε R Φ β)
        (cutProfile R (innerCorrection hw L ε R₁ lam γ e₁ e₂)) ∧
      IsSymbol (n+1) (ε*(B*G^p)) 1 (univ ×ˢ K) (ball 0 R)
        (fun v y ↦ phaseCutoff y*(Φ v.1 v.2 (ε • y)-β v.1 v.2)) := by
  obtain ⟨A,hA,hFrame⟩ := frame_bounds (P := P) (L := L) hm (n+1) M
  obtain ⟨J,hJ,hLead⟩ := leadingPhase_symbol (P := P) (n+1)
  obtain ⟨D,hD,hMod⟩ := modulus_envelope (Q := ℝ × P) hw (n+1)
  obtain ⟨F,hF,p,hCorr⟩ := correction_bound (P := P) (L := L) hw n hm M
  let c := (max 0 C₀)*(6:ℝ)^(n+1)*(3:ℝ)^1 *
    (‖(ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ)‖ * (2:ℝ)^(n+1)) *
    (Classical.choose (phaseCutoff_envelope (P := ℝ × P) (n+1)))
  let E := ‖Complex.ofRealCLM‖ * (J*A + 2*c + 4*D)
  let c₀ := ‖Complex.ofRealCLM‖*max 0 C₀
  let B := max (max (2*E+c₀) (4*D)) F
  have hc : 0 ≤ c := by
    have H := (Classical.choose_spec (phaseCutoff_envelope (P := ℝ × P) (n+1))).1
    unfold c
    positivity
  have hE : 0 ≤ E := by unfold E; positivity
  have hc₀ : 0 ≤ c₀ := by unfold c₀; positivity
  have hB : 0 ≤ B := hF.trans (le_max_right _ _)
  let q := max 1 p
  refine ⟨B,hB,q,?_⟩
  intro ε R R₁ G K lam γ e₁ e₂ Φ β hε' hlog hRR₁ hρ' hs hTube hΦ hΦB
  obtain ⟨hG,hε,_,hR,_,hAnn,_⟩ := hs.scales
  have hR₀ : 0 < R := by linarith
  have hρ := (mul_le_mul_of_nonneg_left hRR₁ hε.le).trans hρ'
  have hεR : ε*R ≤ 1 := hρ.trans (min_le_left _ _)
  have hεR' : ε*(1+R) ≤ 2 := by linarith
  have hK := hs.unique
  let S : Set (ℝ × P) := univ ×ˢ K
  let V := ball (0:ℝ²) R
  let κ := innerExponent w ε R Φ β
  let k := frameCurvature lam γ e₁ e₂
  let b := frameDrift L ε lam γ e₁ e₂
  let l (v : ℝ × P) (y : ℝ²) := ε * leadingPhase (k v) (b v) y
  let f (s : ℝ) (v : P) (z : ℝ²) := Φ s v z - β s v - phaseJet L (lam v) (γ · v) (e₁ · v) (e₂ · v) s z
  let e (v : ℝ × P) (y : ℝ²) := phaseCutoff y * f v.1 v.2 (ε • y)
  let μ (y : ℝ²) := -(1-matchingCutoff (R/2) y)*Real.log (w ‖y‖)
  let g (v : ℝ × P) (y : ℝ²) := Complex.I * ((l v y + e v y : ℝ) : ℂ) + (μ y : ℂ)
  have hS : UniqueDiffOn ℝ S := uniqueDiffOn_univ.prod hK
  have hV : IsOpen V := isOpen_ball
  obtain ⟨hk,hb⟩ := hFrame hs.convex hK hTube hε hG hlog
  have hl := hLead hK hε hR hεR hG hlog hA hk hb
  have hf : IsTubeSymbol (n+1) C₀ (min 1 ρ₀) 2 1 K f := by
    have H := hΦB.rest
    refine ⟨H.smooth.mono (prod_mono_right (fun z hz ↦ ⟨hz.1,hz.2.trans_le (min_le_right _ _)⟩)),?_⟩
    exact fun i j hij s v hv z h0 hz ↦ H.bound i j (by omega) s v hv z h0 (hz.trans_le (min_le_right _ _))
  obtain ⟨B',_,he',hB'⟩ := phaseCutoff_tube_symbol hK hε hR hρ (min_le_left _ _) hG hlog hf
  change B' = c at hB'
  subst B'
  have he : IsSymbol (n+1) (c*ε^2*G) 2 S V e := by simpa only [smul_eq_mul,pow_one,Nat.cast_ofNat,e] using he'
  have he₁ : IsSymbol (n+1) (2*c*ε*G) 1 S V e := by
    refine (he.weaken (p' := 1) (by positivity) hR₀.le (Subset.rfl : V ⊆ ball 0 R)).mono le_rfl ?_
    norm_num
    calc
      _ = (ε*(1+R))*(c*ε*G) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_right hεR' (by positivity : 0 ≤ c*ε*G)).trans_eq (by ring)
  obtain ⟨_,hμ⟩ := hMod hR hS
  have hμ' := hμ hε hAnn
  have hμ₁ : IsSymbol (n+1) (4*D*ε*G) 1 S V (fun _ y ↦ μ y) := by
    exact Envelope.toSymbol ((Envelope.ofSymbol hμ').mono (by
      intro y hy
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (one_le_scale y) (by norm_num)) (by positivity)))
  let Li : ℝ →L[ℝ] ℂ := Complex.I • Complex.ofRealCLM
  have hLi : ‖Li‖ = ‖Complex.ofRealCLM‖ := by simp [Li,norm_smul]
  have hg : IsSymbol (n+1) (ε*E*G) 1 S V g := by
    have H := (SymbolCalculus.linear Li hS hV (hl.add hS hV he₁)).add hS hV
      (SymbolCalculus.linear Complex.ofRealCLM hS hV hμ₁)
    refine symbol_congr (H.mono le_rfl ?_) (by intro z hz; rfl)
    rw [hLi]
    unfold E
    ring_nf
    rfl
  have heq (v : ℝ × P) (hv : v ∈ S) (y : ℝ²) (_hy : y ∈ V) :
      κ v y = Complex.I * (β v.1 v.2 : ℂ) + g v y := by
    rw [show κ = innerExponent w ε R Φ β from rfl,exponent_split (lam := lam) (γ := γ) (e₁ := e₁) (e₂ := e₂) hε v
      (mul_pos (Fact.out : 0 < L) (hTube.framed v.2 hv.2).pos).ne']
    simp only [g,l,e,f,μ,k,b]
    push_cast
    ring
  have hΦs := relative_phase_smooth hm hs.convex hK hTube hΦ hΦB
  have hκ := exponent_smooth hw hε hR₀ (hρ.trans (min_le_right _ _)) hΦ.smooth_axis hΦs
  have hAxis := axis_complex_bound (n := n) hK hΦ.smooth_axis
    (fun i hi hi' v hv ↦ hΦB.axis i hi (by omega) v hv)
  obtain ⟨hN,hS',hP⟩ := exponent_derivative_symbols hK hR₀ hε hεR' hG hE
    (Li.contDiff.comp_contDiffOn hΦ.smooth_axis) hAxis hg heq
  have hq₁ : G ≤ G^q := by
    nth_rw 1 [← pow_one G]
    exact pow_le_pow_right₀ hG (le_max_left _ _)
  have hq₂ : G^p ≤ G^q := pow_le_pow_right₀ hG (le_max_right _ _)
  have hBig (x : ℝ) (hx : 0 ≤ x) (hxb : x ≤ B) : x*G ≤ B*G^q :=
    mul_le_mul hxb hq₁ (by positivity) hB
  have hm' : 4*D ≤ B := (le_max_right (2*E+c₀) _).trans (le_max_left _ _)
  have hd' : 2*E+c₀ ≤ B := (le_max_left _ (4*D)).trans (le_max_left _ _)
  have hmBound : 4*D*ε*G ≤ ε*(B*G^q) :=
    (le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_left (hBig _ (by positivity) hm') hε.le)
  have hCorrection := hCorr hε hR hRR₁ (hρ'.trans (min_le_left _ _)) hG hlog hs.convex hK
    (PhaseKernel.IsTubeFamily.of_le hTube (by omega : n+4 ≤ n+5))
  have hCorrRate : ε*(F*G^p) ≤ ε*(B*G^q) :=
    mul_le_mul_of_nonneg_left (mul_le_mul (le_max_right _ _) hq₂ (by positivity) hB) hε.le
  have hi : ‖Complex.imCLM‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    (fun z ↦ by simpa [Real.norm_eq_abs] using Complex.abs_im_le_norm z)
  have he' : E ≤ B := (show E ≤ 2*E+c₀ by linarith).trans hd'
  have hg' := SymbolCalculus.linear Complex.imCLM hS hV hg
  refine ⟨?_,symbol_congr (hg'.mono le_rfl ?_) ?_⟩
  · refine ⟨hκ,symbol_congr (hμ'.mono (Nat.le_succ n) hmBound) ?_,
      fun j ↦ (hN j).mono le_rfl ?_,hS'.mono le_rfl (hBig _ (by positivity) hd'),
      fun u hu ↦ (hP u hu).mono le_rfl (hBig _ (by positivity) hd'),?_⟩
    · intro z hz
      change μ z.2 = (innerExponent w ε R Φ β z.1 z.2).re
      simp [innerExponent,μ]
      ring
    · rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (hBig _ (by positivity) hd') hε.le
    · refine ⟨hCorrection.core.mono le_rfl hCorrRate,?_,hCorrection.amplitude.mono le_rfl hCorrRate⟩
      exact Envelope.toSymbol ((Envelope.ofSymbol (hCorrection.phase.mono le_rfl hCorrRate)).mono (by
        intro y hy
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (one_le_scale y) (by norm_num)) (by positivity)))
  · exact (mul_le_of_le_one_left (by positivity : 0 ≤ ε*E*G) hi).trans (by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (hBig _ hE he') hε.le)
  · intro z hz
    change (g z.1 z.2).im = phaseCutoff z.2*(Φ z.1.1 z.1.2 (ε • z.2)-β z.1.1 z.1.2)
    have H := congrArg Complex.im (heq z.1 hz.1 z.2 hz.2)
    simpa [innerExponent,κ,Complex.add_im,Complex.mul_im] using H.symm

end GPFilament.InnerField
