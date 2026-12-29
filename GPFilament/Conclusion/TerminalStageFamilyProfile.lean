/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Conclusion.TerminalStageFamilyCentre
public import GPFilament.Approximation.VariationData
public import GPFilament.Approximation.StageFamily
import GPFilament.Conclusion.TerminalFieldCore
public import GPFilament.Approximation.StageResidualFamilyBackground

/-! # Profile jets in the moving coordinates at fixed physical time -/

@[expose] public noncomputable section

open Set Metric Function Filter ContinuousLinearMap
open scoped ContDiff Topology

namespace GPFilament.TerminalStageFamily

open PhaseKernel

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

local notation "Joint" => (ℝ × (ℝ × P)) × ℝ²
local notation "Fibre" => ℝ × P × ℝ²

def ambientExponent (X : StageFamily P) (q : ℝ³ × (ℝ × P)) : ℂ :=
  Complex.I * (X.α q.2.2 q.1 q.2.1 : ℂ) - (X.β q.2.2 q.1 q.2.1 : ℂ)

def phaseRemainder (ε : ℝ) (Φ : ℝ → ℝ × P → ℝ² → ℝ) (β : ℝ → ℝ × P → ℝ)
    (v : ℝ × (ℝ × P)) (y : ℝ²) : ℝ :=
  phaseCutoff y*(Φ v.1 v.2 (ε • y)-β v.1 v.2)

theorem centred_identity {w : ℝ → ℝ} (hw : IsVortexProfile w) {L : ℝ}
    {V : Set P} {b : ℝ → Background} {S : SettingFamily P} {X : StageFamily P}
    {Φ : ℝ → ℝ × P → ℝ² → ℝ} {β : ℝ → ℝ × P → ℝ}
    (hc : 0 < S.c) (hR : 0 < S.R)
    (hField : ∀ p ∈ V, IsStageField hw L b (S.member p) (X.member p)
      (fun s τ ↦ Φ s (τ,p)) (fun s τ ↦ β s (τ,p)) (X.U p))
    {t s : ℝ} {p : P} (hp : p ∈ V) {y : ℝ²} (ht : t/S.c ∈ Icc 0 S.T) (hy : ‖y‖ < S.R/4) :
    let γ (s : ℝ) (q : ℝ × P) := (familyGeometry L b S X s q).1
    let e₁ (s : ℝ) (q : ℝ × P) := (familyGeometry L b S X s q).2.1
    let e₂ (s : ℝ) (q : ℝ × P) := (familyGeometry L b S X s q).2.2
    let D := stageTerminal L b (S.member p) (X.member p) (fun s τ ↦ β s (τ,p))
    D.profile S.ε s t y =
      Complex.exp (centredExponent S.ε γ e₁ e₂ (phaseRemainder S.ε Φ β)
        (ambientExponent X) ((s,t/S.c,p),y)) *
        innerFactor w (StageResidualFamily.correction hw L b S X (s,t/S.c,p)) y := by
  intro γ e₁ e₂ D
  have H := TerminalField.centred_identity hw (S := S.member p) (X := X.member p)
    (b := b) (L := L) hc hR (hField p hp) (s := s) ht hy
  have he' : (S.member p).ε = S.ε := rfl
  have hc' : (S.member p).c = S.c := rfl
  rw [he',hc'] at H
  have hΞ : stageCorrection hw L b (S.member p) (X.member p) (s,t/S.c) =
      StageResidualFamily.correction hw L b S X (s,t/S.c,p) := by
    funext a
    rfl
  change (stageTerminal L b (S.member p) (X.member p) (fun s τ ↦ β s (τ,p))).profile S.ε s t y = _
  rw [H,hΞ]
  congr 2
  let τ := t/S.c
  let q : Joint := ((s,τ,p),y)
  have h₀ : (material S.ε γ e₁ e₂ (q.1,0)).1 = γ s (τ,p) := by
    change tubePoint (γ · (τ,p)) (e₁ · (τ,p)) (e₂ · (τ,p)) s (S.ε • (0:ℝ²)) = _
    simp [tubePoint]
  have hP : (material S.ε γ e₁ e₂ q).1 =
      stagePoint L b (S.member p) (X.member p) (s,τ) y := rfl
  change TerminalField.centredExponent L b (S.member p) (X.member p)
      (fun s τ ↦ Φ s (τ,p)) (fun s τ ↦ β s (τ,p)) ((s,τ),y) =
    centredExponent S.ε γ e₁ e₂ (phaseRemainder S.ε Φ β) (ambientExponent X) q
  unfold centredExponent TerminalField.centredExponent
  have hAxis : (ambientExponent X (material S.ε γ e₁ e₂ (q.1,0))).im =
      X.α p (γ s (τ,p)) τ := by
    change (Complex.I * (X.α p (material S.ε γ e₁ e₂ (q.1,0)).1 τ : ℂ) -
      (X.β p (material S.ε γ e₁ e₂ (q.1,0)).1 τ : ℂ)).im = _
    rw [h₀]
    simp [Complex.mul_im]
  unfold axisImaginary
  change _ = _ + (_ - Complex.I * ((ambientExponent X (material S.ε γ e₁ e₂ (q.1,0))).im : ℂ))
  rw [hAxis]
  change Complex.I * (phaseRemainder S.ε Φ β q.1 q.2 : ℂ) +
    ambientExponent X (stagePoint L b (S.member p) (X.member p) (s,τ) y,τ,p) -
      Complex.I * (X.α p (γ s (τ,p)) τ : ℂ) = _
  rw [← hP]
  change _ + ambientExponent X (material S.ε γ e₁ e₂ q) - _ = _
  abel

theorem profile_bound {w : ℝ → ℝ} (hw : IsVortexProfile w) {L m₀ : ℝ}
    (M : ℕ → ℝ) (n : ℕ) :
    ∃ C ≥ 0, ∀ {V : Set P} {T₀ ϱ G H : ℝ} {S : SettingFamily P}
      {X : StageFamily P} {b : ℝ → Background} {Φ : ℝ → ℝ × P → ℝ² → ℝ}
      {β : ℝ → ℝ × P → ℝ},
      IsOpen V → Convex ℝ V → 0 < S.T → 0 < S.c → S.c*S.T = T₀ →
      0 < S.ε → S.ε ≤ 1 → 20 ≤ S.R → S.ε*S.R ≤ 1 → S.ε*S.R = 5*ϱ/4 →
      S.ε*(1+S.R) ≤ G → 1 ≤ G → 1 ≤ H → S.ε*H ≤ 1 →
      let K := Icc 0 S.T ×ˢ V
      let γ (s : ℝ) (q : ℝ × P) := (familyGeometry L b S X s q).1
      let e₁ (s : ℝ) (q : ℝ × P) := (familyGeometry L b S X s q).2.1
      let e₂ (s : ℝ) (q : ℝ × P) := (familyGeometry L b S X s q).2.2
      IsTubeFamily L (max 1 n) M m₀ K X.lam γ e₁ e₂ →
      IsFieldSymbol w n (S.ε*H) 0 (-1) (univ ×ˢ K) S.R (StageResidualFamily.correction hw L b S X) →
      IsSymbol n (S.ε*H) 1 (univ ×ˢ K) (ball 0 S.R) (phaseRemainder S.ε Φ β) →
      ContDiffOn ℝ ∞ (ambientExponent X) (univ ×ˢ K) →
      (∀ j, 1 ≤ j → j ≤ max 1 n → ∀ p ∈ (univ : Set ℝ³) ×ˢ K,
        ‖iteratedFDerivWithin ℝ j (ambientExponent X) (univ ×ˢ K) p‖ ≤ S.ε*H) →
      (∀ p ∈ (univ : Set ℝ³) ×ˢ K, |(ambientExponent X p).re| ≤ S.ε*H) →
      (∀ p ∈ V, IsStageField hw L b (S.member p) (X.member p)
        (fun s τ ↦ Φ s (τ,p)) (fun s τ ↦ β s (τ,p)) (X.U p)) →
      HasProfileBound w V T₀ (ϱ/4) n S.ε (C*(H*G)^n*H*S.ε)
        (fun p ↦ stageTerminal L b (S.member p) (X.member p) (fun s τ ↦ β s (τ,p))) := by
  obtain ⟨C,hC,h⟩ := centred_profile_jet (Q := ℝ × P) (L := L) (m₀ := m₀) hw M n
  refine ⟨2*C,by positivity,?_⟩
  intro V T₀ ϱ G H S X b Φ β ho hv hT hc hce he he₁ hR hεR hεR' hGR hG hH hεH K γ e₁ e₂
    hTube hΞ hΘ hO hOD hRe hField t ht s p hp y hy k hk
  let τ := t/S.c
  have hτ : τ ∈ Icc 0 S.T := FarResidual.div_mem hc (hce.symm ▸ ht)
  let r := min (S.R/4) (‖y‖+1)
  have hy₀ : ‖y‖ < S.R/4 := by
    apply (lt_of_mul_lt_mul_left _ he.le)
    have hϱ : 0 < ϱ := by linarith only [hεR',mul_pos he (show 0 < S.R by linarith)]
    nlinarith only [hy,hεR',hϱ]
  have hr : 0 < r := lt_min (by linarith) (by positivity)
  have hrR : r ≤ S.R := (min_le_left _ _).trans (by linarith)
  have hy' : y ∈ ball (0:ℝ²) r := mem_ball_zero_iff.mpr (lt_min hy₀ (by linarith))
  have hK : UniqueDiffOn ℝ K := (uniqueDiffOn_Icc hT).prod ho.uniqueDiffOn
  have hKc : Convex ℝ K := (convex_Icc 0 S.T).prod hv
  have J := h hK hKc he he₁ hR hεR hGR hG hH hεH hr hrR hTube hΞ hΘ hO hOD hRe
  let D (p : P) := stageTerminal L b (S.member p) (X.member p) (fun s τ ↦ β s (τ,p))
  let f (z : Fibre) := (D z.2.1).profile S.ε z.1 t z.2.2 - GLSolvability.vortex w z.2.2
  let L₀ : Fibre →L[ℝ] Joint :=
    ((fst ℝ ℝ (P × ℝ²)).prod ((inr ℝ ℝ P).comp ((fst ℝ P ℝ²).comp (snd ℝ ℝ (P × ℝ²))))).prod
      ((snd ℝ P ℝ²).comp (snd ℝ ℝ (P × ℝ²)))
  let A := L₀.toContinuousAffineMap + ContinuousAffineMap.const ℝ Fibre ((0,τ,0),0)
  have hA (z : Fibre) : A z = ((z.1,τ,z.2.1),z.2.2) := by
    change ((z.1+0,0+τ,z.2.1+0),z.2.2+0) = _
    simp
  have hAn : ‖A.contLinear‖ ≤ 1 := by
    change ‖L₀+0‖ ≤ 1
    rw [add_zero]
    refine L₀.opNorm_le_bound zero_le_one fun z ↦ ?_
    change ‖(((z.1,0,z.2.1),z.2.2) : Joint)‖ ≤ 1*‖z‖
    simp only [one_mul,Prod.norm_def,norm_zero,max_eq_right (norm_nonneg z.2.1)]
    exact max_le (max_le (le_max_left _ _) ((le_max_left _ _).trans (le_max_right _ _)))
      ((le_max_right _ _).trans (le_max_right _ _))
  let U : Set Fibre := (univ : Set ℝ) ×ˢ V ×ˢ ball 0 r
  let W : Set Fibre := (univ : Set ℝ) ×ˢ V ×ˢ univ
  have hU : UniqueDiffOn ℝ U := (isOpen_univ.prod (ho.prod isOpen_ball)).uniqueDiffOn
  have hm : MapsTo A U ((univ ×ˢ K) ×ˢ ball 0 r) := fun z hz ↦ by
    rw [hA]
    exact ⟨⟨mem_univ _,hτ,hz.2.1⟩,hz.2.2⟩
  let g (z : Joint) := Complex.exp (centredExponent S.ε γ e₁ e₂ (phaseRemainder S.ε Φ β)
    (ambientExponent X) z) * innerFactor w (StageResidualFamily.correction hw L b S X z.1) z.2 -
      GLSolvability.vortex w z.2
  have hJ := J.affine A ((uniqueDiffOn_univ.prod hK).prod isOpen_ball.uniqueDiffOn) hU hm hAn
  have heq : EqOn f (g ∘ A) U := by
    intro z hz
    change (D z.2.1).profile S.ε z.1 t z.2.2 - GLSolvability.vortex w z.2.2 = g (A z)
    rw [hA,centred_identity hw hc (by linarith : 0 < S.R) hField hz.2.1 hτ
      ((mem_ball_zero_iff.mp hz.2.2).trans_le (min_le_left _ _))]
  have hpU : (s,p,y) ∈ U := ⟨mem_univ _,hp,hy'⟩
  have hset : U =ᶠ[𝓝 (s,p,y)] W := by
    filter_upwards [((isOpen_ball (x := (0:ℝ²)) (ε := r)).preimage continuous_snd.snd).mem_nhds hy'] with z hz
    exact ⟨fun h ↦ ⟨h.1,h.2.1,mem_univ _⟩,fun h ↦ ⟨h.1,h.2.1,hz⟩⟩
  change ‖iteratedFDerivWithin ℝ k f W (s,p,y)‖ ≤ _
  rw [← iteratedFDerivWithin_congr_set hset k,heq.iteratedFDerivWithin k hpU]
  refine (hJ.bound k hk _ hpU).trans ?_
  have hrr : 1+r ≤ 2*(1+‖y‖) := by linarith only [min_le_right (S.R/4) (‖y‖+1),norm_nonneg y]
  exact (mul_le_mul_of_nonneg_left hrr (by positivity)).trans_eq (by ring)

end GPFilament.TerminalStageFamily

end
