/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.SeedCurvePhase
import GPFilament.Approximation.SymbolIncrement
public import GPFilament.Approximation.SeedCurveCancel
import GPFilament.Approximation.TubeStepPhase
import GPFilament.Inner.RelativePhaseUnique

/-! # The change of the slow residual over the interpolation interval -/

@[expose] public noncomputable section

open Set Metric Function
open scoped ContDiff

namespace GPFilament.SeedCurve

open CurveStep PhaseKernel ProfileUpdate TubeComparison TubeStep TubeOperator SymbolCalculus

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

theorem sample_defect_congr {w : ℝ → ℝ} {ε L R₁ T : ℝ}
    {lam lam' : ℝ × Unit → ℝ} {γ γ' e₁ e₁' e₂ e₂' : ℝ → ℝ × Unit → ℝ³}
    (h : ∀ t ∈ tubeTimes T, lam t = lam' t ∧ (γ · t) = (γ' · t) ∧ (e₁ · t) = (e₁' · t) ∧ (e₂ · t) = (e₂' · t))
    {v : ℝ × (ℝ × Unit)} (hv : v ∈ uSet (tubeTimes T)) :
    tubeDefect w L ε R₁ T univ lam γ e₁ e₂ v =
      tubeDefect w L ε R₁ T univ lam' γ' e₁' e₂' v := by
  have H := h v.2 hv.2
  have ht (s : ℝ) : EqOn (γ s) (γ' s) (tubeTimes T) := fun t ht ↦ congrFun (h t ht).2.1 s
  have he : (SeedCurve.timeVelocity T (univ : Set Unit) γ · v.2) =
      (SeedCurve.timeVelocity T (univ : Set Unit) γ' · v.2) := by
    funext s
    unfold SeedCurve.timeVelocity
    rw [fderivWithin_congr (ht s) (ht s hv.2)]
  unfold tubeDefect slowDefect
  rw [H.1,H.2.1,H.2.2.1,H.2.2.2,he]

set_option maxHeartbeats 1500000 in
theorem old_slice_remainder {w : ℝ → ℝ} (hw : IsVortexProfile w) {ε L R R₁ T ρ m₀ : ℝ}
    (hε : 0 < ε) (hL : 0 < L) (hT : 0 < T) (hρ : 0 < ρ) (hm₀ : 0 < m₀) (hεR : ε*R ≤ ρ)
    {M : ℕ → ℝ} {lam lam' : ℝ × Unit → ℝ} {γ γ' u₁ u₂ u₁' u₂' : ℝ → ℝ × Unit → ℝ³}
    (h : ∀ t ∈ tubeTimes T, lam t = lam' t ∧ (γ · t) = (γ' · t) ∧ (u₁ · t) = (u₁' · t) ∧ (u₂ · t) = (u₂' · t))
    (hTube : IsTubeFamily L 7 M m₀ (tubeTimes T) lam γ u₁ u₂)
    {n n' : ℤ} {Φ Φ' : ℝ → ℝ × Unit → ℝ² → ℝ} {β β' : ℝ → ℝ × Unit → ℝ}
    {B B' : ℝ}
    :
    let e₁ (s : ℝ) (v : ℝ × Unit) := (turnFrame L n (u₁ · v) (u₂ · v)).1 s
    let e₂ (s : ℝ) (v : ℝ × Unit) := (turnFrame L n (u₁ · v) (u₂ · v)).2 s
    let e₁' (s : ℝ) (v : ℝ × Unit) := (turnFrame L n' (u₁' · v) (u₂' · v)).1 s
    let e₂' (s : ℝ) (v : ℝ × Unit) := (turnFrame L n' (u₁' · v) (u₂' · v)).2 s
    IsRelativePhase L ρ (tubeTimes T) γ e₁ e₂ Φ β →
    IsRelativePhase L ρ (tubeTimes T) γ' e₁' e₂' Φ' β' →
    IsPhaseBounded L ρ 0 B (tubeTimes T) lam γ e₁ e₂ Φ β →
    IsPhaseBounded L ρ 0 B' (tubeTimes T) lam' γ' e₁' e₂' Φ' β' →
    EqOn (tubeDefect w L ε R₁ T univ lam γ e₁ e₂) 0 (uSet (tubeTimes T)) →
    let op := coefficients ε 1 (sample 1 (tubeTimes T) γ e₁ e₂)
    let op' := coefficients ε 1 (sample 1 (tubeTimes T) γ' e₁' e₂')
    let κ := innerExponent w ε R Φ β
    let κ' := innerExponent w ε R Φ' β'
    let Ξ := cutProfile R (innerCorrection hw L ε R₁ lam γ e₁ e₂)
    let Ξ' := cutProfile R (innerCorrection hw L ε R₁ lam' γ' e₁' e₂')
    n = n' ∧ EqOn (uncurry (slowRemainder w ε R₁ L T univ op' lam' γ' e₁' e₂' κ' Ξ'))
      (uncurry (stageResidual w op (tubeTimes T) κ Ξ)) (uSet (tubeTimes T) ×ˢ ball 0 R) := by
  intro e₁ e₂ e₁' e₂' hΦ hΦ' hB hB' hDef op op' κ κ' Ξ Ξ'
  let f₁ (s : ℝ) (t : ℝ × Unit) := (turnFrame L n' (u₁ · t) (u₂ · t)).1 s
  let f₂ (s : ℝ) (t : ℝ × Unit) := (turnFrame L n' (u₁ · t) (u₂ · t)).2 s
  have H (t : ℝ × Unit) (ht : t ∈ tubeTimes T) :
      lam t = lam' t ∧ (γ · t) = (γ' · t) ∧ (f₁ · t) = (e₁' · t) ∧ (f₂ · t) = (e₂' · t) := by
    refine ⟨(h t ht).1,(h t ht).2.1,?_ ,?_⟩ <;> funext s
    · change (turnFrame L n' (u₁ · t) (u₂ · t)).1 s = _
      rw [(h t ht).2.2.1,(h t ht).2.2.2]
    · change (turnFrame L n' (u₁ · t) (u₂ · t)).2 s = _
      rw [(h t ht).2.2.1,(h t ht).2.2.2]
  obtain ⟨hΦ'',hB''⟩ := phase_congr H hΦ' hB'
  obtain ⟨hn,j,hj⟩ := relative_phase_unique hL hm₀ hρ (K := tubeTimes T) (n := n) (n' := n')
    ((convex_Icc 0 T).prod convex_univ) ⟨(0,()),⟨⟨le_rfl,hT.le⟩,mem_univ _⟩⟩
    (time_unique hT) hTube hΦ hΦ'' hB hB''
  have hFrame (v : ℝ × Unit) (hv : v ∈ tubeTimes T) :
      lam v = lam' v ∧ (γ · v) = (γ' · v) ∧ (e₁ · v) = (e₁' · v) ∧ (e₂ · v) = (e₂' · v) := by
    have H' := H v hv
    refine ⟨H'.1,H'.2.1,?_ ,?_⟩ <;> funext s
    · have h' := congrFun H'.2.2.1 s
      change (turnFrame L n (u₁ · v) (u₂ · v)).1 s = _
      rwa [hn]
    · have h' := congrFun H'.2.2.2 s
      change (turnFrame L n (u₁ · v) (u₂ · v)).2 s = _
      rwa [hn]
  have hκ : EqOn (fun z : (ℝ × (ℝ × Unit)) × ℝ² ↦ Complex.exp (κ' z.1 z.2))
      (fun z ↦ Complex.exp (κ z.1 z.2)) (uSet (tubeTimes T) ×ˢ ball 0 R) := by
    intro z hz
    exact inner_phase_exp_eq hε ((mul_lt_mul_of_pos_left (mem_ball_zero_iff.mp hz.2) hε).trans_le hεR)
      (hj z.1.1 z.1.2 hz.1.2).1 (hj z.1.1 z.1.2 hz.1.2).2
  have hΞ : EqOn (uncurry Ξ') (uncurry Ξ) (uSet (tubeTimes T) ×ˢ ball 0 R) := by
    intro z hz
    obtain ⟨hl,hγ,h₁,h₂⟩ := hFrame z.1.2 hz.1.2
    simp only [Ξ,Ξ',uncurry,cutProfile,innerCorrection,frameCurvature,frameDrift,hl,hγ,h₁,h₂]
  refine ⟨hn,?_⟩
  intro z hz
  have hD := (sample_defect_congr hFrame hz.1).symm.trans (hDef hz.1)
  have he := stageResidual_sample_congr (w := w) (ε := ε) (fun t ht ↦
    ⟨(hFrame t ht).2.1.symm,(hFrame t ht).2.2.1.symm,(hFrame t ht).2.2.2.symm⟩) hκ hΞ hz.1 hz.2
  unfold slowRemainder
  simp only [uncurry,hD,Pi.zero_apply,drift,map_zero,mul_zero,sub_zero]
  exact he


theorem slow_increment {w : ℝ → ℝ} (hw : IsVortexProfile w) (m : ℕ) :
    ∃ C : ℝ, ∀ {ε L R R₁ T A B : ℝ} {lam : Parameter → ℝ}
      {γ e₁ e₂ : ℝ → Parameter → ℝ³} {κ Ξ : Family Parameter}
      {op : TubeCoefficients Parameter} {op₀ op₁ : TubeCoefficients (ℝ × Unit)},
      0 < T → 0 < A → 5 ≤ R →
      ContDiffOn ℝ ∞ (uncurry γ) (uSet (params T A)) →
      IsCurveOperator ε 1 R T (univ ×ˢ Icc 0 A) γ e₁ e₂ op →
      IsCurveOperator ε 1 R T univ (fun s v ↦ γ s (endpointParam 0 v))
        (fun s v ↦ e₁ s (endpointParam 0 v)) (fun s v ↦ e₂ s (endpointParam 0 v)) op₀ →
      IsCurveOperator ε 1 R T univ (fun s v ↦ γ s (endpointParam A v))
        (fun s v ↦ e₁ s (endpointParam A v)) (fun s v ↦ e₂ s (endpointParam A v)) op₁ →
      Smooth (params T A) (ball 0 R) κ → Smooth (params T A) (ball 0 R) Ξ →
      IsFieldSymbol w (m+1) B (-2) 0 (uSet (params T A)) R
        (slowRemainder w ε R₁ L T (univ ×ˢ Icc 0 A) op lam γ e₁ e₂ κ Ξ) →
      let E (σ : ℝ) (op : TubeCoefficients (ℝ × Unit)) : Family (ℝ × Unit) :=
        slowRemainder w ε R₁ L T univ op (lam ∘ endpointParam σ)
          (fun s t ↦ γ s (endpointParam σ t)) (fun s t ↦ e₁ s (endpointParam σ t))
          (fun s t ↦ e₂ s (endpointParam σ t))
          (fun v y ↦ κ (TubeComparison.endpoint σ v) y)
          (fun v y ↦ Ξ (TubeComparison.endpoint σ v) y)
      IsFieldSymbol w m (C*A*B) (-2) 0 (uSet (tubeTimes T)) R (E A op₁-E 0 op₀) := by
  obtain ⟨C,H⟩ := symbol_increment w m (-2) 0
  refine ⟨C,?_⟩
  intro ε L R R₁ T A B lam γ e₁ e₂ κ Ξ op op₀ op₁ hT hA hR hγ hOp hOp₀ hOp₁ hκ hΞ hSym E
  have hi := H hT hA (convex_univ : Convex ℝ (univ : Set Unit)) uniqueDiffOn_univ hSym
  refine field_congr hi hR (fun v hv y hy ↦ ?_)
  have h₁ : E A op₁ v y = _ :=
    slow_remainder_endpoint hw hT hA ⟨hA.le,le_rfl⟩ hγ hOp hOp₁ hκ hΞ hv hy
  have h₀ : E 0 op₀ v y = _ :=
    slow_remainder_endpoint hw hT hA ⟨le_rfl,hA.le⟩ hγ hOp hOp₀ hκ hΞ hv hy
  exact congrArg₂ (· - ·) h₁.symm h₀.symm

set_option maxHeartbeats 1500000 in
theorem seed_source_budget {ℓ ε A E₀ E₁ E₂ C Cη CD I : ℝ} {p₀ p₁ p₂ q : ℕ}
    (hℓ : 1 ≤ ℓ) (hε : 0 ≤ ε) (hε₁ : ε ≤ 1) (hA : 0 ≤ A) (hC : 0 ≤ C)
    (hE₀ : 0 ≤ E₀) (hE₁ : 0 ≤ E₁) (hE₂ : 0 ≤ E₂) (hη : 0 ≤ Cη) (hD : 0 ≤ CD)
    (hp₂ : p₂ ≤ q) (hp₁ : p₁+p₀ ≤ q) (hpΔ : 2*p₀+1 ≤ q) :
    let H := (1+E₂+C*(E₂+A*E₀+CD)+C*(|I| * Cη*E₁+CD))*ℓ^q
    let B := A*(E₀*ℓ^p₀*ε^2)/ε + CD*ℓ^(2*p₀+1)*ε^2
    let U := I*(Cη*ℓ^p₀*ε)*(E₁*ℓ^p₁*ε^2)
    let Δ := CD*ℓ^(2*p₀+1)*ε^2
    E₂*ℓ^p₂*ε^2+ε*C*B ≤ ε^2*H ∧ C*(U+ε*Δ) ≤ ε^3*H := by
  intro H B U Δ
  have hp₀ : p₀ ≤ q := by omega
  have hL : 0 ≤ ℓ := zero_le_one.trans hℓ
  have hεsq : ε^2 ≤ ε := by rw [pow_two]; exact mul_le_of_le_one_right hε hε₁
  have h := fun j (hj : j ≤ q) ↦ pow_le_pow_right₀ hℓ hj
  have hH₁ : E₂+C*(A*E₀+CD) ≤ 1+E₂+C*(E₂+A*E₀+CD)+C*(|I| * Cη*E₁+CD) := by
    nlinarith [mul_nonneg hC hE₂,mul_nonneg hC (show 0 ≤ |I| * Cη*E₁+CD by positivity)]
  have hH₂ : C*(|I| * Cη*E₁+CD) ≤ 1+E₂+C*(E₂+A*E₀+CD)+C*(|I| * Cη*E₁+CD) :=
    le_add_of_nonneg_left (by positivity)
  have he : A*(E₀*ℓ^p₀*ε^2)/ε = A*E₀*ℓ^p₀*ε := by
    by_cases h : ε = 0
    · simp [h]
    · field_simp [h]
  refine ⟨?_,?_⟩
  · have hB : B ≤ (A*E₀+CD)*ℓ^q*ε := by
      unfold B
      rw [he]
      calc
        _ ≤ A*E₀*ℓ^q*ε + CD*ℓ^q*ε := by
          exact add_le_add (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (h _ hp₀) (mul_nonneg hA hE₀)) hε)
            (mul_le_mul (mul_le_mul_of_nonneg_left (h _ hpΔ) hD)
              hεsq (sq_nonneg _) (by positivity))
        _ = _ := by ring
    calc
      _ ≤ E₂*ℓ^q*ε^2+ε*C*((A*E₀+CD)*ℓ^q*ε) :=
        add_le_add (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (h _ hp₂) hE₂) (sq_nonneg _))
          (mul_le_mul_of_nonneg_left hB (mul_nonneg hε hC))
      _ = ε^2*((E₂+C*(A*E₀+CD))*ℓ^q) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hH₁ (pow_nonneg hL _)) (sq_nonneg _)
  · have hU : U ≤ |I| * Cη*E₁*ℓ^q*ε^3 := by
      calc
        _ ≤ |I| * (Cη*ℓ^p₀*ε)*(E₁*ℓ^p₁*ε^2) := by
          unfold U
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self I) (by positivity))
            (by positivity)
        _ = |I| * Cη*E₁*ℓ^(p₁+p₀)*ε^3 := by rw [pow_add]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (h _ hp₁) (by positivity)) (by positivity)
    have hΔ' : ε*Δ ≤ CD*ℓ^q*ε^3 := calc
      _ = CD*ℓ^(2*p₀+1)*ε^3 := by dsimp [Δ]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (h _ hpΔ) hD) (by positivity)
    calc
      _ ≤ C*(|I| * Cη*E₁*ℓ^q*ε^3+CD*ℓ^q*ε^3) := mul_le_mul_of_nonneg_left (add_le_add hU hΔ') hC
      _ = ε^3*(C*(|I| * Cη*E₁+CD)*ℓ^q) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hH₂ (pow_nonneg hL _)) (by positivity)


set_option maxHeartbeats 1500000 in
theorem prepare_log_source {w : ℝ → ℝ} (hw : IsVortexProfile w) (m : ℕ) :
    ∃ C ≥ 0, ∀ {K : Set (ℝ × Unit)} {ε R G₀ ℓ E₀ E₁ E₂ A Cη CD I H : ℝ}
      {p₀ p₁ p₂ q : ℕ} {op : TubeCoefficients (ℝ × Unit)} {κ Ξ e₀ e₁ : Family (ℝ × Unit)}
      {a a₀ : ℝ × (ℝ × Unit) → ℝ²},
      IsStageScale G₀ ε R K → 1 ≤ ℓ → ε ≤ 1 → 0 ≤ A → 0 ≤ E₀ → 0 ≤ E₁ → 0 ≤ E₂ →
      0 ≤ Cη → 0 ≤ CD → p₂ ≤ q → p₁+p₀ ≤ q → 2*p₀+1 ≤ q →
      (1+E₂+C*(E₂+A*E₀+CD)+C*(|I| * Cη*E₁+CD))*ℓ^q ≤ H →
      IsFieldSymbol w m (E₀*ℓ^p₀*ε^2) (-2) 0 (uSet K) R e₀ →
      IsFieldSymbol w m (E₂*ℓ^p₂*ε^2) (-2) 0 (uSet K) R e₁ →
      IsFieldSymbol w m (|I| * (Cη*ℓ^p₀*ε)*(E₁*ℓ^p₁*ε^2)) (-2) 0 (uSet K) R (e₁-e₀) →
      JetBound m (uSet K) a₀ (A*(E₀*ℓ^p₀*ε^2)/ε) →
      JetBound m (uSet K) (fun v ↦ a v-a₀ v) (CD*ℓ^(2*p₀+1)*ε^2) →
      EqOn a₀ (fun v ↦ cancelDrift w ε R (e₀ v)) (uSet K) →
      (∀ v ∈ uSet K, ∀ y ∈ ball 0 R, stageResidual w op K κ Ξ v y = e₁ v y + drift w ε (a v) y) →
      IsFieldSymbol w m (ε^2*H) (-2) 0 (uSet K) R (stageResidual w op K κ Ξ) ∧
        ∀ j, IsSymbol m (ε^3*H) 0 (uSet K) univ
          (fun v (_ : ℝ²) ↦ cutoffMoment w R (stageResidual w op K κ Ξ v) j) := by
  obtain ⟨C,hC,hPrepare⟩ := prepare_batch_source (P := ℝ × Unit) hw m
  -- The source of the slow batch is on the physical time slab.
  refine ⟨C,hC,?_⟩
  intro K ε R G₀ ℓ E₀ E₁ E₂ A Cη CD I H p₀ p₁ p₂ q op κ Ξ e₀ e₁ a a₀
    hs hℓ hε₁ hA hE₀ hE₁ hE₂ hη hD hp₂ hp₁ hpΔ hH he₀ he₁ heDiff ha₀ haD hCancel hResidual
  have hK := hs.unique
  have hε := hs.scales.2.1
  have hR := hs.scales.2.2.2.1
  have hL : 0 ≤ ℓ := zero_le_one.trans hℓ
  let d : ProfileUpdate.Input := ⟨ℝ × Unit,K,G₀,ε,R,1,op,κ,Ξ,0,hs,zero_le_one⟩
  have h₀ := EllipticBatch.smooth_full (d := d) hw he₀
  have h₁ := EllipticBatch.smooth_full (d := d) hw he₁
  have hd := EllipticBatch.smooth_full (d := d) hw heDiff
  have ha := (ha₀.add haD (uniqueDiffOn_univ.prod hK)).congr (g := a) (fun v _ ↦ by
    change a v = a₀ v + (a v-a₀ v)
    abel)
  have haD' := haD.congr (g := fun v ↦ a v-cancelDrift w ε R (e₀ v)) (fun v hv ↦ by
    change a v-cancelDrift w ε R (e₀ v) = a v-a₀ v
    rw [hCancel hv])
  obtain ⟨hr,hm⟩ := hPrepare hs.convex hK hε hR (by positivity)
    (fun v hv ↦ (smooth_section_left (f := e₀) h₀ hv).continuousOn)
    (fun v hv ↦ (smooth_section_left (f := e₁) h₁ hv).continuousOn) hd he₁ heDiff ha haD' hResidual
  have hb := seed_source_budget hℓ hε.le hε₁ hA hC hE₀ hE₁ hE₂ hη hD hp₂ hp₁ hpΔ (I := |I|)
  have hh : (1+E₂+C*(E₂+A*E₀+CD)+C*(|(|I|)| * Cη*E₁+CD))*ℓ^q ≤ H := by
    simpa only [abs_abs] using hH
  exact ⟨field_mono hr le_rfl (hb.1.trans (mul_le_mul_of_nonneg_left hh (sq_nonneg _))),
    fun j ↦ (hm j).mono le_rfl (hb.2.trans (mul_le_mul_of_nonneg_left hh (by positivity)))⟩

end GPFilament.SeedCurve
