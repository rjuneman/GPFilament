/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Inner.FirstApproximationSymbols
public import GPFilament.Inner.FirstApproximationTransfer
public import GPFilament.Inner.FirstApproximationExterior
public import GPFilament.Inner.FirstApproximationScaled
public import GPFilament.Approximation.SeedField
import GPFilament.Approximation.StageResidualProfile
import GPFilament.Approximation.StageResidualExterior
import GPFilament.Approximation.MotionFamilyModel

/-! # Global scaled jets of the loop-phase carrier and its residual -/

@[expose] public noncomputable section

open Set Metric Function Filter
open scoped ContDiff Topology

namespace GPFilament.FirstApproximation

open PhaseKernel ProfileUpdate StageResidual FarSource SlowExterior CurveStep

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

structure IsCarrier (w : ℝ → ℝ) (L ε T R ϱ : ℝ) (γ e₁ e₂ : ℝ → ℝ → ℝ³)
    (κ Ξ : Family ℝ) (u : ℝ³ → ℝ → ℂ) : Prop where
  smooth : ContDiffOn ℝ ∞ (uncurry u) (univ ×ˢ Icc 0 T)
  inner : ∀ s t, t ∈ Icc 0 T → ∀ y ∈ ball 0 R,
    u (tubePoint (γ · t) (e₁ · t) (e₂ · t) s (ε • y)) t =
      Complex.exp (κ (s,t) y) * innerFactor w (Ξ (s,t)) y
  outer : ∀ x t, t ∈ Icc 0 T → (∀ s, 2/3*ϱ ≤ ‖x - γ s t‖) → u x t = loopPhase L (γ · t) x

theorem carrier_exists {w : ℝ → ℝ} (hw : IsVortexProfile w) {L m₀ : ℝ}
    (hL : 0 < L) (hm₀ : 0 < m₀) (M : ℕ → ℝ) :
    ∃ d > 0, ∀ {ε T R R₁ ϱ ρ G : ℝ} {lam : ℝ → ℝ} {γ e₁ e₂ : ℝ → ℝ → ℝ³}
      {Φ : ℝ → ℝ → ℝ² → ℝ} {β : ℝ → ℝ → ℝ},
      0 < T → 0 < ε → 0 < ϱ → 20 ≤ R → ε*R = 5*ϱ/4 → ε*R ≤ d → ε*R ≤ ρ →
      IsTubeFamily L 3 M m₀ (Icc 0 T) lam γ e₁ e₂ →
      IsRelativePhase L ρ (Icc 0 T) γ e₁ e₂ Φ β →
      let κ := innerExponent w ε R Φ β
      let Ξ := cutProfile R (innerCorrection hw L ε R₁ lam γ e₁ e₂)
      IsSmallBackground w 0 G ε (Icc 0 T) R κ Ξ →
      ∃ u, IsCarrier w L ε T R ϱ γ e₁ e₂ κ Ξ u := by
  obtain ⟨d,hd,h⟩ := Seed.global_field hw hL hm₀ M
  refine ⟨d,hd,?_⟩
  intro ε T R R₁ ϱ ρ G lam γ e₁ e₂ Φ β hT hε hϱ hR heR hd' hρ hTube hPhase κ Ξ hBg
  obtain ⟨u,_,hu,_,_,hin,hout⟩ := h (Θ := 0) hT hε hϱ hR heR hd' hρ hTube hPhase
    (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl) (by simpa only [add_zero] using hBg)
  refine ⟨u,hu,fun s t ht y hy ↦ ?_,fun x t ht hx ↦ (hout x t ht hx).2⟩
  simpa only [add_zero] using (hin (s,t) ⟨mem_univ _,ht⟩ y hy).1

set_option maxHeartbeats 1300000 in
theorem carrier_jets {w : ℝ → ℝ} (hw : IsVortexProfile w) {L m₀ : ℝ}
    (hL : 0 < L) (hm₀ : 0 < m₀) (M : ℕ → ℝ) :
    ∃ d > 0, ∀ {ϱ : ℝ}, 0 < ϱ → ∀ n : ℕ, ∃ C ≥ 1,
      ∀ {ε T R G B : ℝ} {lam : ℝ → ℝ} {γ e₁ e₂ : ℝ → ℝ → ℝ³}
        {κ Ξ : Family ℝ} {u : ℝ³ → ℝ → ℂ} {A : ℝ³},
        0 < T → 0 < ε → ε ≤ 1 → 5 ≤ R → ε*R = 5*ϱ/4 → ε*R ≤ d →
        1 ≤ G → |Real.log ε| ≤ G → ε*(C*G) ≤ 1 → 0 ≤ B →
        IsTubeFamily L (n+2) M m₀ (Icc 0 T) lam γ e₁ e₂ →
        (∀ t ∈ Icc 0 T, vectorArea L (γ · t) = A) →
        IsCarrier w L ε T R ϱ γ e₁ e₂ κ Ξ u → IsSmallBackground w n G ε (Icc 0 T) R κ Ξ →
        IsFieldSymbol w n B (-2) 0 (univ ×ˢ Icc 0 T) R
          (fun v y ↦ gpResidual ε T u (tubePoint (γ · v.2) (e₁ · v.2) (e₂ · v.2) v.1 (ε • y)) v.2 /
            Complex.exp (κ v y+logPart w (Ξ v) y)) →
        ScaledJet ε T n (uncurry u) (C*G^(n+1)) ∧
        ScaledJet ε T n (uncurry (gpResidual ε T u)) (C*G^(n+1)*(B+ε^2)) := by
  obtain ⟨d,hd,hTubeBound⟩ := slow_tube_transfer (E := ℂ) hL hm₀ M
  refine ⟨d,hd,?_⟩
  intro ϱ hϱ n
  let ρ := 2/3*ϱ
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  let E := max 2 (orderBound M (n+2))
  have hE : 2 ≤ E := le_max_left _ _
  have hE' : 0 ≤ E := by linarith
  obtain ⟨CB,hCB,hTrans⟩ := hTubeBound n
  obtain ⟨P,hP,hProfile⟩ := small_background_profile hw n
  obtain ⟨Q,hQ,hSym⟩ := residual_symbol (P := ℝ) hw n
  obtain ⟨H,hH,hExt⟩ := cubic_exterior_amplitude hL hρ hE n
  obtain ⟨D,hD,hPhase⟩ := exterior_phase_jet hρ hL hE' n
  let cod := ContinuousLinearMap.mul ℝ ℂ
  let C := 1 + P + CB*P + CB*(‖cod‖*(2:ℝ)^n*P*Q) +
    D + ‖cod‖*(2:ℝ)^n*D*H
  have hP₀ : 0 ≤ P := by linarith
  have h₁ : 0 ≤ CB*P := by positivity
  have h₂ : 0 ≤ CB*(‖cod‖*(2:ℝ)^n*P*Q) := by positivity
  have h₃ : 0 ≤ ‖cod‖*(2:ℝ)^n*D*H := by positivity
  have hC : 1 ≤ C := by dsimp [C]; linarith
  refine ⟨C,hC,?_⟩
  intro ε T R G B lam γ e₁ e₂ κ Ξ u A hT hε hε₁ hR heR hd' hG hl hGate hB hTube harea hu hBg hErr
  let S := (univ : Set ℝ³) ×ˢ Icc 0 T
  let K := Icc 0 T
  let Y (v : ℝ × ℝ) (y : ℝ²) := tubePoint (γ · v.2) (e₁ · v.2) (e₂ · v.2) v.1 (ε • y)
  let r := gpResidual ε T u
  let e (v : ℝ × ℝ) (y : ℝ²) := r (Y v y) v.2 / Complex.exp (κ v y+logPart w (Ξ v) y)
  have hG₀ : 0 ≤ G := by linarith
  have hK := uniqueDiffOn_Icc hT
  have hS : UniqueDiffOn ℝ S := uniqueDiffOn_univ.prod hK
  have hpC : P ≤ C := by dsimp [C]; linarith
  have hG' : ε*(P*G) ≤ 1 := (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hpC hG₀) hε.le).trans hGate
  obtain ⟨hExp,hVal⟩ := hProfile hT hε hε₁ hR hG hG' hBg
  have hDomain : UniqueDiffOn ℝ (((univ : Set ℝ) ×ˢ K) ×ˢ ball (0:ℝ²) R) :=
    (uniqueDiffOn_univ.prod hK).prod isOpen_ball.uniqueDiffOn
  have hErr' := symbol_jet le_rfl (show 0 ≤ Q*B by positivity)
    (uniqueDiffOn_univ.prod hK) isOpen_ball (hSym hK hR hB hErr)
  have hRprod := hExp.bilinear cod hErr' hDomain
  have hSmooth : ContDiffOn ℝ ∞ (uncurry r) S := CutSource.residual_smooth hT hu.smooth
  have htubeU := hTrans hε hε₁ hT hd' hTube hu.smooth hVal hu.inner
  have htubeR := hTrans hε hε₁ hT hd' hTube hSmooth hRprod (fun s t ht y hy ↦ by
    change r (Y (s,t) y) t = Complex.exp (κ (s,t) y+logPart w (Ξ (s,t)) y)*e (s,t) y
    rw [mul_comm,div_mul_cancel₀ _ (Complex.exp_ne_zero _)])
  have hJ : JetBound (n+2) ((univ : Set ℝ) ×ˢ Icc 0 T) (uncurry γ) E :=
    (family_orderBound hTube.curve).mono (le_max_right _ _)
  have hp (t : ℝ) (ht : t ∈ K) := (hTube.periodic t ht).1
  have hImag := hExt (ε := ε) hT hG hl (hJ.of_le_order (by omega)) hp harea
  let I := ε^2 • regularH |Real.log ε| (regularV ρ L γ)
    (regularP ρ L γ (FarPhase.timeRate T γ))
  have hI : JetBound n S (uncurry I) (H*G*ε^2) := ⟨hImag.2.1,hImag.1,fun k hk p hp ↦
    (hImag.2.2 k hk p.1 p.2 hp.2).trans (mul_le_of_le_one_right hImag.2.1 (weight_le_one p.1))⟩
  let P₀ (q : ℝ³ × ℝ) := loopPhase L (γ · q.2) q.1
  have hb (p : ℝ³ × ℝ) (hp₀ : p ∈ S) (k : ℕ) (hk : k ≤ n) :
      ‖iteratedFDerivWithin ℝ k (uncurry u) S p‖ ≤ C*G^(n+1)/ε^k ∧
      ‖iteratedFDerivWithin ℝ k (uncurry r) S p‖ ≤ C*G^(n+1)*(B+ε^2)/ε^k := by
    by_cases hnear : ∃ s, ‖p.1-γ s p.2‖ < ε*R
    · refine ⟨(htubeU _ _ hp₀.2 hnear k hk).trans ?_,(htubeR _ _ hp₀.2 hnear k hk).trans ?_⟩
      all_goals
        apply div_le_div_of_nonneg_right _ (by positivity)
      · have hbC : CB*P ≤ C := by dsimp [C]; linarith
        rw [← mul_assoc]
        exact mul_le_mul hbC (pow_le_pow_right₀ hG (Nat.le_succ _)) (by positivity) (by linarith)
      · have hbC : CB*(‖cod‖*(2:ℝ)^n*P*Q) ≤ C := by dsimp [C]; linarith
        change CB*(‖cod‖*(2:ℝ)^n*(P*G^n)*(Q*B)) ≤ _
        rw [show CB*(‖cod‖*(2:ℝ)^n*(P*G^n)*(Q*B)) =
          CB*(‖cod‖*(2:ℝ)^n*P*Q)*G^n*B by ring]
        have hBB : B ≤ B + ε^2 := le_add_of_nonneg_right (sq_nonneg ε)
        have hgPow := pow_le_pow_right₀ hG (Nat.le_succ n)
        gcongr
    · have hsep (s : ℝ) : ρ < ‖p.1-γ s p.2‖ := by
        have h := le_of_not_gt (fun he ↦ hnear ⟨s,he⟩)
        rw [heR] at h
        dsimp [ρ]; linarith
      obtain ⟨O,hO,hpO,hOsep⟩ := TubeCutoff.separated_neighborhood hL hTube.curve.smooth hp hp₀.2 hsep
      let S' := S ∩ O
      have hp' : p ∈ S' := ⟨hp₀,hpO⟩
      have hS' := hS.inter hO
      have hs : S' =ᶠ[𝓝 p] S := by
        filter_upwards [hO.mem_nhds hpO] with q hq
        exact ⟨fun h ↦ h.1,fun h ↦ ⟨h,hq⟩⟩
      have hP : JetBound n S' P₀ D :=
        (hPhase hT (hJ.of_le_order (by omega)) hp hO (fun q hq s ↦ (hOsep q hq s).le)).of_le_order (by omega)
      have he : EqOn (uncurry u) P₀ S' := fun q hq ↦ hu.outer _ _ hq.1.2
        (fun s ↦ (hOsep q hq s).le)
      have hRext : EqOn (uncurry r) (P₀ * ((↑(-Complex.ofRealCLM) : ℝ → ℂ) ∘ uncurry I)) S' := by
        intro q hq
        have hgerm : uncurry u =ᶠ[𝓝[S] q] P₀ := by
          filter_upwards [nhdsWithin_le_nhds (hO.mem_nhds hq.2),self_mem_nhdsWithin] with z hz hzS
          exact he ⟨hzS,hz⟩
        have haway (s : ℝ) : q.1 ≠ γ s q.2 :=
          sub_ne_zero.mp (norm_pos_iff.mp (hρ.trans (hOsep q hq s)))
        change r q.1 q.2 = _
        rw [show r q.1 q.2 = gpResidual ε T (fun x t ↦ loopPhase L (γ · t) x) q.1 q.2
          from FarResidual.residual_congr hq.1.2 hgerm,
          slow_exterior_residual hL hT hTube.curve.smooth hp hq.1.2 haway,
          regularImag_eq hρ γ (fun s ↦ (hOsep q hq s).le)]
        let W := loopPhase L (γ · q.2) q.1
        let a := regularH |Real.log ε| (regularV ρ L γ)
          (regularP ρ L γ (FarPhase.timeRate T γ)) q.1 q.2
        change Complex.I*W*(Complex.I*((ε^2*a:ℝ):ℂ)) = W*(-((ε^2*a:ℝ):ℂ))
        rw [mul_comm Complex.I W, mul_assoc W, ← mul_assoc Complex.I, Complex.I_mul_I]
        ring
      have hIp := (MotionFamily.jet_restrict hI hS' hS inter_subset_left).clm (-Complex.ofRealCLM) hS'
      have hIp' : JetBound n S' ((↑(-Complex.ofRealCLM) : ℝ → ℂ) ∘ uncurry I) (H*G*ε^2) := by
        simpa only [norm_neg, Complex.ofRealCLM_norm, one_mul] using hIp
      have hE := hP.bilinear cod hIp' hS'
      have hεk : 0 < ε^k := pow_pos hε _
      have hGk : G ≤ G^(n+1) := by
        simpa only [pow_one] using pow_le_pow_right₀ hG (show 1 ≤ n+1 by omega)
      have hPow : ε^k ≤ 1 := pow_le_one₀ hε.le hε₁
      rw [← iteratedFDerivWithin_congr_set (f := uncurry u) hs,
        ← iteratedFDerivWithin_congr_set (f := uncurry r) hs,
        he.iteratedFDerivWithin k hp', hRext.iteratedFDerivWithin k hp']
      constructor
      · refine (hP.bound k hk p hp').trans ((le_div_iff₀ hεk).mpr ?_)
        have hDC : D ≤ C := by dsimp [C]; linarith
        calc
          _ ≤ D := mul_le_of_le_one_right hD hPow
          _ ≤ C := hDC
          _ ≤ _ := le_mul_of_one_le_right (by linarith) (one_le_pow₀ hG)
      · refine (hE.bound k hk p hp').trans ((le_div_iff₀ hεk).mpr ?_)
        have hDC : ‖cod‖*(2:ℝ)^n*D*H ≤ C := by dsimp [C]; linarith
        calc
          _ ≤ ‖cod‖*(2:ℝ)^n*D*(H*G*ε^2) := mul_le_of_le_one_right (by positivity) hPow
          _ = (‖cod‖*(2:ℝ)^n*D*H)*G*ε^2 := by ring
          _ ≤ _ := by gcongr; linarith
  exact ⟨(scaled_jet_iff hε hT).mpr ⟨by positivity,hu.smooth,fun k hk p hp ↦ (hb p hp k hk).1⟩,
    (scaled_jet_iff hε hT).mpr ⟨by positivity,hSmooth,fun k hk p hp ↦ (hb p hp k hk).2⟩⟩

end GPFilament.FirstApproximation
