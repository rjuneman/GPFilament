/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Conclusion.TerminalStageFamilyCentre
public import GPFilament.Approximation.FirstStageFamilyData
public import GPFilament.Approximation.VariationData
public import GPFilament.Approximation.StageFamily
public import GPFilament.Conclusion.TerminalStageFamilyProfile
import GPFilament.Conclusion.TerminalFieldCore
public import GPFilament.Approximation.StageResidualFamilyBackground

/-! # Profile jets in the moving coordinates at fixed physical time -/

@[expose] public noncomputable section

open Set Metric Function Filter ContinuousLinearMap
open scoped ContDiff Topology

namespace GPFilament.FirstStageFamily

open PhaseKernel TerminalStageFamily

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

local notation "Joint" => (ℝ × (ℝ × P)) × ℝ²
local notation "Fibre" => ℝ × P × ℝ²

/-- The ambient exponent of the first approximation. -/
def firstAmbient (α β : P → ℝ³ → ℝ → ℝ) (q : ℝ³ × (ℝ × P)) : ℂ :=
  Complex.I * (α q.2.2 q.1 q.2.1 : ℂ) - (β q.2.2 q.1 q.2.1 : ℂ)

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
/-- Inside the core the logarithm of the modulus drops out of the exponent. -/
theorem first_centred_identity {w : ℝ → ℝ} {ε R s t : ℝ} {p : P} {y : ℝ²}
    {γ e₁ e₂ : ℝ → ℝ × P → ℝ³} {α β : P → ℝ³ → ℝ → ℝ}
    {W : P → ℝ³ → ℝ → ℂ} {Φ : ℝ → ℝ × P → ℝ² → ℝ}
    {βₐ : ℝ → ℝ × P → ℝ} {Ξ : (ℝ × (ℝ × P)) → ℝ² → ℂ}
    (hR : 0 < R) (hy : ‖y‖ < R/4)
    (hW : W p (material ε γ e₁ e₂ ((s,t,p),y)).1 t =
      Complex.exp (innerExponent w ε R Φ βₐ (s,t,p) y +
        firstAmbient α β (material ε γ e₁ e₂ ((s,t,p),y))) * innerFactor w (Ξ (s,t,p)) y) :
    (terminalData γ e₁ e₂ βₐ W α p).profile ε s t y =
      Complex.exp (centredExponent ε γ e₁ e₂ (phaseRemainder ε Φ βₐ)
        (firstAmbient α β) ((s,t,p),y)) * innerFactor w (Ξ (s,t,p)) y := by
  have hcut : matchingCutoff (R/2) y = 1 :=
    Matching.cutoff_one (by positivity) (by linarith)
  have hAxis : (firstAmbient α β (material ε γ e₁ e₂ ((s,t,p),0))).im =
      α p (γ s (t,p)) t := by
    simp [firstAmbient, tubePoint, Complex.mul_im]
  unfold TerminalStage.profile
  change Complex.exp (-(Complex.I * ((βₐ s (t,p) + α p (γ s (t,p)) t : ℝ) : ℂ))) *
    W p (material ε γ e₁ e₂ ((s,t,p),y)).1 t = _
  rw [hW, ← mul_assoc, ← Complex.exp_add]
  congr 2
  unfold centredExponent innerExponent phaseRemainder
  change _ = Complex.I * ((phaseCutoff y * (Φ s (t,p) (ε • y) - βₐ s (t,p)) : ℝ) : ℂ) +
    (firstAmbient α β (material ε γ e₁ e₂ ((s,t,p),y)) -
      Complex.I * ((firstAmbient α β (material ε γ e₁ e₂ ((s,t,p),0))).im : ℂ))
  rw [hAxis, hcut]
  simp only [sub_self, zero_mul, Complex.ofReal_zero, sub_zero, Complex.ofReal_add]
  ring

/-- Transfer a centred profile estimate to derivatives at fixed physical time. -/
theorem first_profile_bound {w : ℝ → ℝ} (hw : IsVortexProfile w) {L m₀ : ℝ}
    (M : ℕ → ℝ) (n : ℕ) :
    ∃ C ≥ 0, ∀ {V : Set P} {T₀ ϱ G H c ε R : ℝ} {D : P → TerminalStage}
      {γ e₁ e₂ : ℝ → ℝ × P → ℝ³} {lam : ℝ × P → ℝ}
      {Ξ : (ℝ × (ℝ × P)) → ℝ² → ℂ}
      {Θ : (ℝ × (ℝ × P)) → ℝ² → ℝ} {O : ℝ³ × (ℝ × P) → ℂ},
      IsOpen V → Convex ℝ V → 0 < T₀/c → 0 < c →
      0 < ε → ε ≤ 1 → 20 ≤ R → ε*R ≤ 1 → ε*R = 5*ϱ/4 →
      ε*(1+R) ≤ G → 1 ≤ G → 1 ≤ H → ε*H ≤ 1 →
      let K := Icc 0 (T₀/c) ×ˢ V
      IsTubeFamily L (max 1 n) M m₀ K lam γ e₁ e₂ →
      IsFieldSymbol w n (ε*H) 0 (-1) (univ ×ˢ K) R Ξ →
      IsSymbol n (ε*H) 1 (univ ×ˢ K) (ball 0 R) Θ →
      ContDiffOn ℝ ∞ O (univ ×ˢ K) →
      (∀ j, 1 ≤ j → j ≤ max 1 n → ∀ p ∈ (univ : Set ℝ³) ×ˢ K,
        ‖iteratedFDerivWithin ℝ j O (univ ×ˢ K) p‖ ≤ ε*H) →
      (∀ p ∈ (univ : Set ℝ³) ×ˢ K, |(O p).re| ≤ ε*H) →
      (∀ p ∈ V, ∀ t ∈ Icc 0 T₀, ∀ s y, ‖y‖ < R/4 →
        (D p).profile ε s t y =
          Complex.exp (centredExponent ε γ e₁ e₂ Θ O ((s,t/c,p),y)) *
            innerFactor w (Ξ (s,t/c,p)) y) →
      HasProfileBound w V T₀ (ϱ/4) n ε (C*(H*G)^n*H*ε) D := by
  obtain ⟨C,hC,h⟩ := centred_profile_jet (Q := ℝ × P) (L := L) (m₀ := m₀) hw M n
  refine ⟨2*C,by positivity,?_⟩
  intro V T₀ ϱ G H c ε R D γ e₁ e₂ lam Ξ Θ O ho hv hT hc he he₁ hR hεR hεR' hGR hG hH hεH K
    hTube hΞ hΘ hO hOD hRe hField t ht s p hp y hy k hk
  let τ := t/c
  have hτ : τ ∈ Icc 0 (T₀/c) :=
    ⟨div_nonneg ht.1 hc.le, div_le_div_of_nonneg_right ht.2 hc.le⟩
  let r := min (R/4) (‖y‖+1)
  have hy₀ : ‖y‖ < R/4 := by
    apply (lt_of_mul_lt_mul_left _ he.le)
    have hϱ : 0 < ϱ := by linarith only [hεR',mul_pos he (show 0 < R by linarith)]
    nlinarith only [hy,hεR',hϱ]
  have hr : 0 < r := lt_min (by linarith) (by positivity)
  have hrR : r ≤ R := (min_le_left _ _).trans (by linarith)
  have hy' : y ∈ ball (0:ℝ²) r := mem_ball_zero_iff.mpr (lt_min hy₀ (by linarith))
  have hK : UniqueDiffOn ℝ K := (uniqueDiffOn_Icc hT).prod ho.uniqueDiffOn
  have hKc : Convex ℝ K := (convex_Icc 0 (T₀/c)).prod hv
  have J := h hK hKc he he₁ hR hεR hGR hG hH hεH hr hrR hTube hΞ hΘ hO hOD hRe
  let f (z : Fibre) := (D z.2.1).profile ε z.1 t z.2.2 - GLSolvability.vortex w z.2.2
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
  let g (z : Joint) := Complex.exp (centredExponent ε γ e₁ e₂ Θ O z) *
    innerFactor w (Ξ z.1) z.2 - GLSolvability.vortex w z.2
  have hJ := J.affine A ((uniqueDiffOn_univ.prod hK).prod isOpen_ball.uniqueDiffOn) hU hm hAn
  have heq : EqOn f (g ∘ A) U := by
    intro z hz
    change (D z.2.1).profile ε z.1 t z.2.2 - GLSolvability.vortex w z.2.2 = g (A z)
    rw [hA,hField z.2.1 hz.2.1 t ht z.1 z.2.2
      ((mem_ball_zero_iff.mp hz.2.2).trans_le (min_le_left _ _))]
  have hpU : (s,p,y) ∈ U := ⟨mem_univ _,hp,hy'⟩
  have hset : U =ᶠ[𝓝 (s,p,y)] W := by
    filter_upwards [((isOpen_ball (x := (0:ℝ²)) (ε := r)).preimage continuous_snd.snd).mem_nhds hy'] with z hz
    exact ⟨fun h ↦ ⟨h.1,h.2.1,mem_univ _⟩,fun h ↦ ⟨h.1,h.2.1,hz⟩⟩
  change ‖iteratedFDerivWithin ℝ k f W (s,p,y)‖ ≤ _
  rw [← iteratedFDerivWithin_congr_set hset k,heq.iteratedFDerivWithin k hpU]
  refine (hJ.bound k hk _ hpU).trans ?_
  have hrr : 1+r ≤ 2*(1+‖y‖) := by linarith only [min_le_right (R/4) (‖y‖+1),norm_nonneg y]
  exact (mul_le_mul_of_nonneg_left hrr (by positivity)).trans_eq (by ring)

end GPFilament.FirstStageFamily

end
