/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.TransferSymbol
public import GPFilament.Approximation.Stage
public import GPFilament.Wave.Cancellation
import GPFilament.Approximation.TransferSourceBounds
import GPFilament.Approximation.TransferSourcePullback
import GPFilament.Phase.IntegratedRest

/-! # Transfer of the tube contribution to the outer wave source -/

@[expose] public noncomputable section

open Set Function Metric Filter
open scoped ContDiff Gradient InnerProductSpace Real Topology

namespace GPFilament

open PhaseKernel ProfileUpdate SymbolCalculus TransferSource TubeOperator

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

set_option maxHeartbeats 1500000 in
/-- A5 (Lemma 6.3), second part: the source of the outer wave in the tube. The real part `H₁` of the residual has the size `B₁` and the order `a`, the imaginary part
`H₂` the size `B₂` and the order `b`. The derivatives are those in the point and in all parameters. The time is `t = c τ`, with `c = 1` for slow data. -/
theorem source_transfer {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {L m : ℝ} (hL : 0 < L) (hm : 0 < m) (M : ℕ → ℝ) {w : ℝ → ℝ} (hw : IsVortexProfile w) :
    ∃ d > 0, ∀ (k : ℕ) (a b : ℝ), (k : ℝ) ≤ a → (k : ℝ) + 2 ≤ b → ∃ (k' p : ℕ) (C : ℝ), ∀ {ε c R T G B₁ B₂ : ℝ} {K : Set P} {lam : ℝ × P → ℝ} {γ e₁ e₂ : ℝ → ℝ × P → ℝ³}
      {κ Ξ : ℝ × (ℝ × P) → ℝ² → ℂ} {U : P → ℝ³ → ℝ → ℂ} {H₁ H₂ : P → ℝ³ → ℝ → ℝ}, c = 1 ∨ c = ε * |Real.log ε| / √2 → 0 < T → ε ≤ 1 / 2 → ε * R ≤ d → |Real.log ε| ≤ G →
      IsStageScale G ε R (Icc 0 T ×ˢ K) → IsTubeFamily L (k' + 3) M m (Icc 0 T ×ˢ K) lam γ e₁ e₂ →
      (∀ f ∈ ({γ, e₁, e₂} : Set (ℝ → ℝ × P → ℝ³)), IsBoundedFamily k' M (Icc 0 T ×ˢ K) fun s v ↦ c⁻¹ • fderivWithin ℝ (f s) (Icc 0 T ×ˢ K) v (1, 0)) →
      IsSmallBackground w k' G ε (Icc 0 T ×ˢ K) R κ Ξ →
      let X : ℝ × (ℝ × P) → ℝ² → ℝ³ := fun v y ↦ tubePoint (γ · v.2) (e₁ · v.2) (e₂ · v.2) v.1 (ε • y)
      let S : Set (ℝ × (ℝ × P)) := univ ×ˢ (Icc 0 T ×ˢ K)
      (∀ v ∈ S, ∀ y ∈ Metric.ball 0 R, U v.2.2 (X v y) (c * v.2.1) = Complex.exp (κ v y) * innerFactor w (Ξ v) y) →
      IsSymbol k' B₁ a S {y | 5 < ‖y‖ ∧ ‖y‖ < R} (fun v y ↦ H₁ v.2.2 (X v y) (c * v.2.1)) →
      IsSymbol k' B₂ b S {y | 5 < ‖y‖ ∧ ‖y‖ < R} (fun v y ↦ H₂ v.2.2 (X v y) (c * v.2.1)) →
      let F : ℝ³ → ℝ × P → ℝ := fun x u ↦ fastDeriv ε (c * T) (H₂ u.2) x (c * u.1) / (√2 * ε)
        + ⟪phaseGradient (U u.2 · (c * u.1)) x, gradient (H₂ u.2 · (c * u.1)) x⟫_ℝ - H₁ u.2 x (c * u.1) / ε ^ 2
      ∀ v ∈ S, ∀ y : ℝ², 5 < ‖y‖ → ‖y‖ < R → ContDiffWithinAt ℝ ∞ (uncurry F) (univ ×ˢ (Icc 0 T ×ˢ K)) (X v y, v.2) ∧
        ∀ n ≤ k, ‖iteratedFDerivWithin ℝ n (uncurry F) (univ ×ˢ (Icc 0 T ×ˢ K)) (X v y, v.2)‖ ≤
          C * G ^ p * (B₁ * ε ^ (-a - 2) + B₂ * ε ^ (-b) * (1 + |Real.log ε| / c)) := by
  obtain ⟨ds,hds,hTransfer⟩ := symbol_transfer (P := ℝ × P) (E := ℝ) hL hm M
  obtain ⟨du,hdu,hTransferU⟩ := symbol_transfer (P := ℝ × P) (E := ℂ) hL hm M
  let dt := tubeRadius m M
  let d := min ds (min du dt)
  have hd : 0 < d := lt_min hds (lt_min hdu (tubeRadius_pos hm M))
  refine ⟨d,hd,?_⟩
  intro k a b hka hkb
  have hkb₁ : ((k+1:ℕ):ℝ) ≤ b := by push_cast; linarith
  have hkb₂ : (k:ℝ) ≤ b-2 := by linarith
  obtain ⟨Ca,hTa⟩ := hTransfer k a hka
  obtain ⟨Cb,hTb⟩ := hTransfer (k+1) b hkb₁
  obtain ⟨Ct,hTt⟩ := hTransfer k (b-2) hkb₂
  obtain ⟨_,hTu⟩ := hTransferU 0 0 (by norm_num)
  obtain ⟨Co,hCo,hOp⟩ := metricOperator_bounds (P := P) hL hm M (k+1)
  obtain ⟨Cg,hCg,hPair⟩ := pairing_bound (D := Co) (b := b) (N := k+1) (n := k) hw hCo le_rfl
  let C₁ := max Ca 0
  let C₂ := max Cb 0
  let C₃ := max Ct 0*Cg
  let C := C₁+C₂+C₃
  refine ⟨k+1,5,C,?_⟩
  intro ε c R T G B₁ B₂ K lam γ e₁ e₂ κ Ξ U H₁ H₂ hc hT hε' hεR hLog hScale hTube hVel hBg X S hU h₁ h₂ F v hv y hy₁ hy₂
  let Kt := Icc 0 T ×ˢ K
  let W := physicalSet T K
  let u := v.2
  let x := X v y
  let p := (x,u)
  let V := annulus R
  have hy : y ∈ V := ⟨hy₁,hy₂⟩
  have hpu : p ∈ W := ⟨mem_univ _,hv.2⟩
  have hW : UniqueDiffOn ℝ W := uniqueDiffOn_univ.prod hScale.unique
  have hε := hScale.scales.2.1
  have hG := hScale.scales.1
  have hε₁ : ε ≤ 1 := hε'.trans (by norm_num)
  have hc₀ := time_scale_pos hε hε' hc
  have hRs : ε*R ≤ ds := hεR.trans (min_le_left _ _)
  have hRu : ε*R ≤ du := hεR.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hRt : ε*R ≤ dt := hεR.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hB₁ : 0 ≤ B₁ := (mul_nonneg_iff_of_pos_right (Real.rpow_pos_of_pos (scale_pos y) a)).mp
    (bound_nonneg h₁ hv hy)
  have hB₂ : 0 ≤ B₂ := (mul_nonneg_iff_of_pos_right (Real.rpow_pos_of_pos (scale_pos y) b)).mp
    (bound_nonneg h₂ hv hy)
  let g₂ (z : ℝ × (ℝ × P)) (y : ℝ²) := physical c H₂ (X z y) z.2
  let h₂c (z : ℝ × (ℝ × P)) (y : ℝ²) : ℂ := g₂ z y
  let fu (x : ℝ³) (u : ℝ × P) := U u.2 x (c*u.1)
  let fg (x : ℝ³) (u : ℝ × P) := ⟪phaseGradient (fu · u) x, gradient (physical c H₂ · u) x⟫_ℝ
  let fs (x : ℝ³) (u : ℝ × P) := ε^2*fg x u
  let Tm := metricOperator ε c Kt γ e₁ e₂
  let input : Input :=
    { P := ℝ × P
      K := Kt
      G := G
      ε := ε
      R := R
      B := B₂
      T := Tm
      κ := κ
      Ξ := Ξ
      φ := h₂c
      scale := hScale
      nonneg_B := hB₂ }
  have h₂sym : IsSymbol (k+1) B₂ b S V h₂c := by
    have H := SymbolCalculus.linear Complex.ofRealCLM (uniqueDiffOn_univ.prod hScale.unique) (annulus_open R) h₂
    simpa only [Complex.ofRealCLM_norm,one_mul,Complex.ofRealCLM_apply] using H
  have hi : SourceData w (k+1) Co b input := ⟨hOp hScale hε' hRt hLog hTube hVel,hBg,h₂sym⟩
  have hF₁ := hTa (F := (physical c H₁)) hScale.convex hScale.unique hε hε₁ hRs (PhaseKernel.IsTubeFamily.of_le hTube (by omega))
    (h₁.mono (by omega) le_rfl) (fun _ _ _ _ _ _ ↦ rfl)
  have hF₂ := hTb (F := (physical c H₂)) hScale.convex hScale.unique hε hε₁ hRs hTube h₂ (fun _ _ _ _ _ _ ↦ rfl)
  have hU₀ := hTu (F := fu) hScale.convex hScale.unique hε hε₁ hRu (PhaseKernel.IsTubeFamily.of_le hTube (by omega))
    (background_value_bound hw input hi) (fun s u hu y hy₁ hy₂ ↦
      (hU (s,u) ⟨mem_univ _,hu⟩ y (mem_ball_zero_iff.mpr hy₂)).trans
        (background_eq w input (v := (s,u)) ⟨hy₁,hy₂⟩))
  have hPairEq : ∀ s, ∀ u ∈ Kt, ∀ y : ℝ², 5 < ‖y‖ → ‖y‖ < R →
      fs (X (s,u) y) u = pairing w input (s,u) y := by
    intro s u hu y hy₁ hy₂
    let v := (s,u)
    let x := X v y
    let H := metricAt (lam u) ε (γ · u) (e₁ · u) (e₂ · u) s y
    have hv : v ∈ uSet input.K := ⟨mem_univ _,hu⟩
    have hy : y ∈ shell input := ⟨hy₁,hy₂⟩
    have hFr := hTube.framed u hu
    have hF : 1/2 ≤ factor (sample c Kt γ e₁ e₂ v) (ε • y) := by
      apply factor_lower hL hm hScale.unique hTube hu
      rw [norm_smul,Real.norm_of_nonneg hε.le]
      exact (mul_le_mul_of_nonneg_left hy₂.le hε.le).trans hRt
    have hmetric := metric_sample (ε := ε) (a := c) (K := Kt) hFr s y
    have hH : 0 < H := by
      change 0 < metricAt (lam u) ε (γ · u) (e₁ · u) (e₂ · u) s y
      rw [hmetric]
      exact mul_pos hFr.pos ((by norm_num : (0:ℝ) < 1/2).trans_le hF)
    have hInv : invMetric (sample c Kt γ e₁ e₂ v) (ε • y) = H⁻¹ := (metric_inv_eq (a := c) (K := Kt) hFr s y).symm
    have hω : omega (sample c Kt γ e₁ e₂ v) = frameConnection (e₁ · u) (e₂ · u) s := rfl
    have hSpace {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {Q : ℝ³ → ℝ × P → E}
        (hQ : ContDiffWithinAt ℝ ∞ (uncurry Q) W (x,u)) : ContDiffAt ℝ ∞ (Q · u) x := by
      have hmap : MapsTo (fun z : ℝ³ ↦ (z,u)) univ W :=
        fun _ _ ↦ ⟨mem_univ _,hu⟩
      have H : ContDiffWithinAt ℝ ∞ (Q · u) univ x :=
        hQ.comp x (by fun_prop) hmap
      rwa [contDiffWithinAt_univ] at H
    have hfu := (hSpace (Q := fu) (hU₀ s u hu y hy₁ hy₂).1).differentiableAt (by simp)
    have hfg := (hSpace (Q := physical c H₂) (hF₂ s u hu y hy₁ hy₂).1).differentiableAt (by simp)
    have hnear : ∀ᶠ z : ℝ × ℝ² in 𝓝 (s,y), z.2 ∈ V :=
      continuous_snd.continuousAt.eventually (annulus_open R |>.mem_nhds hy)
    have hpu : (fun z : ℝ × ℝ² ↦ fu (X (z.1,u) z.2) u) =ᶠ[𝓝 (s,y)]
        fun z ↦ backgroundField w input (z.1,u) z.2 := by
      filter_upwards [hnear] with z hz
      exact (hU (z.1,u) ⟨mem_univ _,hu⟩ z.2 (mem_ball_zero_iff.mpr hz.2)).trans (background_eq w input hz)
    refine pairing_chart hw input hi hv hy hFr hfu hfg hpu (Filter.EventuallyEq.rfl) hH.ne'
      (a := ε^2*(H⁻¹)^2) ?_ ?_ ?_ rfl
    · change ε^2*invMetric (sample c Kt γ e₁ e₂ v) (ε • y)^2 = _
      rw [hInv]
    · intro j
      change -2*ε^2*invMetric (sample c Kt γ e₁ e₂ v) (ε • y)^2 *
        omega (sample c Kt γ e₁ e₂ v)*rotate y j = _
      rw [hInv,hω]
      ring
    · intro j l
      change ε^2*invMetric (sample c Kt γ e₁ e₂ v) (ε • y)^2 *
        omega (sample c Kt γ e₁ e₂ v)^2*rotate y j*rotate y l = _
      rw [hInv,hω]
  have hFs := hTt (F := fs) hScale.convex hScale.unique hε hε₁ hRs (PhaseKernel.IsTubeFamily.of_le hTube (by omega))
    (hPair input hi) hPairEq v.1 u hv.2 y hy₁ hy₂
  have hFa := hF₁ v.1 u hv.2 y hy₁ hy₂
  have hFb := hF₂ v.1 u hv.2 y hy₁ hy₂
  let A (z : ℝ³ × (ℝ × P)) := -((ε^2)⁻¹)*uncurry (physical c H₁) z
  let B (z : ℝ³ × (ℝ × P)) := (|Real.log ε|/(2*c))*materialTime T K (physical c H₂) z
  let D (z : ℝ³ × (ℝ × P)) := (ε^2)⁻¹*uncurry fs z
  have hScaleEq (z : ℝ³ × (ℝ × P)) : D z = uncurry fg z := by
    dsimp only [D,uncurry,fs]
    rw [← mul_assoc,inv_mul_cancel₀ (pow_ne_zero _ hε.ne'),one_mul]
  have hE : uncurry F =ᶠ[𝓝[W] p] fun z ↦ (A z+B z)+D z := by
    filter_upwards [physicalTime_eventually hc₀ hT hε hpu hFb.1] with z hz
    change fastDeriv ε (c*T) (H₂ z.2.2) z.1 (c*z.2.1)/(√2*ε) + uncurry fg z -
      uncurry (physical c H₁) z / ε^2 = (A z+B z)+D z
    rw [hz,hScaleEq]
    dsimp only [A,B]
    rw [div_eq_mul_inv]
    ring
  have haS : ContDiffWithinAt ℝ ∞ A W p := ContDiffWithinAt.const_smul (-((ε^2)⁻¹)) hFa.1
  have hbS : ContDiffWithinAt ℝ ∞ B W p := ContDiffWithinAt.const_smul (|Real.log ε|/(2*c))
    (materialTime_smooth hScale.unique hpu hFb.1)
  have hdS : ContDiffWithinAt ℝ ∞ D W p := ContDiffWithinAt.const_smul ((ε^2)⁻¹) hFs.1
  refine ⟨((haS.add hbS).add hdS).congr_of_eventuallyEq_of_mem hE hpu,?_⟩
  intro n hn
  change ‖iteratedFDerivWithin ℝ n (uncurry F) W p‖ ≤ _
  rw [hE.iteratedFDerivWithin_eq (hE.self_of_nhdsWithin hpu) n]
  let N := B₁*ε^(-a-2)
  let M := B₂*ε^(-b)
  let Lc := |Real.log ε|/c
  have hN : 0 ≤ N := mul_nonneg hB₁ (Real.rpow_nonneg hε.le _)
  have hM : 0 ≤ M := mul_nonneg hB₂ (Real.rpow_nonneg hε.le _)
  have hLc : 0 ≤ Lc := div_nonneg (abs_nonneg _) hc₀.le
  have hInv : (ε^2)⁻¹ = ε^(-2:ℝ) := by rw [Real.rpow_neg hε.le,Real.rpow_two]
  have hA : ‖iteratedFDerivWithin ℝ n A W p‖ ≤ C₁*N := by
    have h := hFa.2 n hn
    have h' := (scale_jet hW hpu hFa.1 (-((ε^2)⁻¹)) n).trans
      (mul_le_mul_of_nonneg_left ((h.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left Ca 0) hB₁) (Real.rpow_nonneg hε.le _)))) (abs_nonneg _))
    refine h'.trans_eq ?_
    rw [abs_neg,abs_of_nonneg (inv_nonneg.mpr (sq_nonneg _)),hInv]
    dsimp only [N]
    rw [show -a-2 = (-2:ℝ)+(-a) by ring,Real.rpow_add hε]
    ring
  have hB : ‖iteratedFDerivWithin ℝ n B W p‖ ≤ C₂*(M*Lc) := by
    have hm := materialTime_jet hScale.unique hpu hFb.1 n
    have h' := hFb.2 (n+1) (by omega)
    have hc' : abs (|Real.log ε|/(2*c)) ≤ Lc := by
      rw [abs_of_nonneg (div_nonneg (abs_nonneg _) (by positivity))]
      change _ ≤ |Real.log ε|/c
      exact div_le_div_of_nonneg_left (abs_nonneg _) hc₀ (by linarith)
    have hBound : ‖iteratedFDerivWithin ℝ n (materialTime T K (physical c H₂)) W p‖ ≤ C₂*M :=
      hm.trans (h'.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left Cb 0) hB₂)
        (Real.rpow_nonneg hε.le _)).trans_eq (by dsimp only [M]; ring)))
    refine (scale_jet hW hpu (materialTime_smooth hScale.unique hpu hFb.1) _ n).trans ?_
    exact (mul_le_mul hc' hBound (norm_nonneg _) hLc).trans_eq (by ring)
  have hD : ‖iteratedFDerivWithin ℝ n D W p‖ ≤ C₃*G^5*M := by
    have hs := hFs.2 n hn
    have hs' : ‖iteratedFDerivWithin ℝ n (uncurry fs) W p‖ ≤ C₃*G^5*B₂*ε^(-(b-2)) := by
      refine hs.trans ?_
      change Ct*(Cg*(G^5*B₂))*ε^(-(b-2)) ≤ _
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left Ct 0)
        (by positivity)) (Real.rpow_nonneg hε.le _)).trans_eq (by dsimp only [C₃]; ring)
    refine ((scale_jet hW hpu hFs.1 ((ε^2)⁻¹) n).trans
      (mul_le_mul_of_nonneg_left hs' (abs_nonneg _))).trans_eq ?_
    rw [abs_of_nonneg (inv_nonneg.mpr (sq_nonneg _)),hInv]
    dsimp only [M]
    rw [show -b = (-2:ℝ)+(-(b-2)) by ring,Real.rpow_add hε]
    ring
  refine ((sum_jet hW hpu (haS.add hbS) hdS n).trans (add_le_add (sum_jet hW hpu haS hbS n) le_rfl)).trans
    ((add_le_add (add_le_add hA hB) hD).trans ?_)
  change _ ≤ C*G^5*(N+M*(1+Lc))
  have hG' : 1 ≤ G^5 := one_le_pow₀ hG
  have hC₁ : 0 ≤ C₁ := le_max_right _ _
  have hC₂ : 0 ≤ C₂ := le_max_right _ _
  have hC₃ : 0 ≤ C₃ := mul_nonneg (le_max_right _ _) hCg
  have hU : 0 ≤ N+M*(1+Lc) := by positivity
  calc
    _ ≤ C₁*(G^5*(N+M*(1+Lc)))+C₂*(G^5*(N+M*(1+Lc)))+C₃*(G^5*(N+M*(1+Lc))) := by
      have hN' : N ≤ N+M*(1+Lc) := le_add_of_nonneg_right (by positivity)
      have hM' : M ≤ N+M*(1+Lc) := by nlinarith only [hN,mul_nonneg hM hLc]
      have hL' : M*Lc ≤ N+M*(1+Lc) := by nlinarith only [hN,hM]
      exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left (hN'.trans (le_mul_of_one_le_left hU hG')) hC₁)
        (mul_le_mul_of_nonneg_left (hL'.trans (le_mul_of_one_le_left hU hG')) hC₂))
        ((by ring : C₃*G^5*M = C₃*(G^5*M)).le.trans
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hM' (by positivity)) hC₃))
    _ = _ := by dsimp only [C]; ring

end GPFilament

end
