/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.SeedCurveCompare
import GPFilament.Approximation.SymbolIncrement
public import GPFilament.Approximation.CurveStepFamilyPath
import GPFilament.Approximation.TubeStepPhase
import GPFilament.Inner.RelativePhaseUnique

/-! # Comparison of the slow seed residuals in a family -/

@[expose] public noncomputable section

open Set Metric Function
open scoped ContDiff

namespace GPFilament.SeedCurve

open CurveStep ModulationTime PhaseKernel ProfileUpdate TubeComparison TubeStep TubeOperator SymbolCalculus

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

theorem family_sample_defect_congr {w : ℝ → ℝ} {ε L R₁ T : ℝ} {V : Set P}
    {lam lam' : ℝ × P → ℝ} {γ γ' e₁ e₁' e₂ e₂' : ℝ → ℝ × P → ℝ³}
    (h : ∀ t ∈ (Icc 0 T ×ˢ V), lam t = lam' t ∧ (γ · t) = (γ' · t) ∧ (e₁ · t) = (e₁' · t) ∧ (e₂ · t) = (e₂' · t))
    {v : ℝ × (ℝ × P)} (hv : v ∈ uSet ((Icc 0 T ×ˢ V))) :
    tubeDefect w L ε R₁ T V lam γ e₁ e₂ v =
      tubeDefect w L ε R₁ T V lam' γ' e₁' e₂' v := by
  have H := h v.2 hv.2
  have ht (s : ℝ) : EqOn (γ s) (γ' s) ((Icc 0 T ×ˢ V)) := fun t ht ↦ congrFun (h t ht).2.1 s
  have he : (SeedCurve.timeVelocity T V γ · v.2) =
      (SeedCurve.timeVelocity T V γ' · v.2) := by
    funext s
    unfold SeedCurve.timeVelocity
    rw [fderivWithin_congr (ht s) (ht s hv.2)]
  unfold tubeDefect slowDefect
  rw [H.1,H.2.1,H.2.2.1,H.2.2.2,he]

set_option maxHeartbeats 1500000 in
theorem family_old_slice_remainder {w : ℝ → ℝ} (hw : IsVortexProfile w) {ε L R R₁ T ρ m₀ : ℝ}
    (hε : 0 < ε) (hL : 0 < L) (hT : 0 < T)
    {V : Set P} (hV : UniqueDiffOn ℝ V) (hVc : Convex ℝ V) (hVne : V.Nonempty) (hρ : 0 < ρ) (hm₀ : 0 < m₀) (hεR : ε*R ≤ ρ)
    {M : ℕ → ℝ} {lam lam' : ℝ × P → ℝ} {γ γ' u₁ u₂ u₁' u₂' : ℝ → ℝ × P → ℝ³}
    (h : ∀ t ∈ (Icc 0 T ×ˢ V), lam t = lam' t ∧ (γ · t) = (γ' · t) ∧ (u₁ · t) = (u₁' · t) ∧ (u₂ · t) = (u₂' · t))
    (hTube : IsTubeFamily L 7 M m₀ ((Icc 0 T ×ˢ V)) lam γ u₁ u₂)
    {n n' : ℤ} {Φ Φ' : ℝ → ℝ × P → ℝ² → ℝ} {β β' : ℝ → ℝ × P → ℝ}
    {B B' : ℝ}
    :
    let e₁ (s : ℝ) (v : ℝ × P) := (turnFrame L n (u₁ · v) (u₂ · v)).1 s
    let e₂ (s : ℝ) (v : ℝ × P) := (turnFrame L n (u₁ · v) (u₂ · v)).2 s
    let e₁' (s : ℝ) (v : ℝ × P) := (turnFrame L n' (u₁' · v) (u₂' · v)).1 s
    let e₂' (s : ℝ) (v : ℝ × P) := (turnFrame L n' (u₁' · v) (u₂' · v)).2 s
    IsRelativePhase L ρ ((Icc 0 T ×ˢ V)) γ e₁ e₂ Φ β →
    IsRelativePhase L ρ ((Icc 0 T ×ˢ V)) γ' e₁' e₂' Φ' β' →
    IsPhaseBounded L ρ 0 B ((Icc 0 T ×ˢ V)) lam γ e₁ e₂ Φ β →
    IsPhaseBounded L ρ 0 B' ((Icc 0 T ×ˢ V)) lam' γ' e₁' e₂' Φ' β' →
    EqOn (tubeDefect w L ε R₁ T V lam γ e₁ e₂) 0 (uSet ((Icc 0 T ×ˢ V))) →
    let op := coefficients ε 1 (sample 1 ((Icc 0 T ×ˢ V)) γ e₁ e₂)
    let op' := coefficients ε 1 (sample 1 ((Icc 0 T ×ˢ V)) γ' e₁' e₂')
    let κ := innerExponent w ε R Φ β
    let κ' := innerExponent w ε R Φ' β'
    let Ξ := cutProfile R (innerCorrection hw L ε R₁ lam γ e₁ e₂)
    let Ξ' := cutProfile R (innerCorrection hw L ε R₁ lam' γ' e₁' e₂')
    n = n' ∧ EqOn (uncurry (slowRemainder w ε R₁ L T V op' lam' γ' e₁' e₂' κ' Ξ'))
      (uncurry (stageResidual w op ((Icc 0 T ×ˢ V)) κ Ξ)) (uSet ((Icc 0 T ×ˢ V)) ×ˢ ball 0 R) := by
  intro e₁ e₂ e₁' e₂' hΦ hΦ' hB hB' hDef op op' κ κ' Ξ Ξ'
  let f₁ (s : ℝ) (t : ℝ × P) := (turnFrame L n' (u₁ · t) (u₂ · t)).1 s
  let f₂ (s : ℝ) (t : ℝ × P) := (turnFrame L n' (u₁ · t) (u₂ · t)).2 s
  have H (t : ℝ × P) (ht : t ∈ (Icc 0 T ×ˢ V)) :
      lam t = lam' t ∧ (γ · t) = (γ' · t) ∧ (f₁ · t) = (e₁' · t) ∧ (f₂ · t) = (e₂' · t) := by
    refine ⟨(h t ht).1,(h t ht).2.1,?_ ,?_⟩ <;> funext s
    · change (turnFrame L n' (u₁ · t) (u₂ · t)).1 s = _
      rw [(h t ht).2.2.1,(h t ht).2.2.2]
    · change (turnFrame L n' (u₁ · t) (u₂ · t)).2 s = _
      rw [(h t ht).2.2.1,(h t ht).2.2.2]
  obtain ⟨hΦ'',hB''⟩ := phase_congr H hΦ' hB'
  obtain ⟨hn,j,hj⟩ := relative_phase_unique hL hm₀ hρ (K := (Icc 0 T ×ˢ V)) (n := n) (n' := n')
    ((convex_Icc 0 T).prod hVc)
    ((show (Icc 0 T).Nonempty from ⟨0,le_rfl,hT.le⟩).prod hVne)
    ((uniqueDiffOn_Icc hT).prod hV) hTube hΦ hΦ'' hB hB''
  have hFrame (v : ℝ × P) (hv : v ∈ (Icc 0 T ×ˢ V)) :
      lam v = lam' v ∧ (γ · v) = (γ' · v) ∧ (e₁ · v) = (e₁' · v) ∧ (e₂ · v) = (e₂' · v) := by
    have H' := H v hv
    refine ⟨H'.1,H'.2.1,?_ ,?_⟩ <;> funext s
    · have h' := congrFun H'.2.2.1 s
      change (turnFrame L n (u₁ · v) (u₂ · v)).1 s = _
      rwa [hn]
    · have h' := congrFun H'.2.2.2 s
      change (turnFrame L n (u₁ · v) (u₂ · v)).2 s = _
      rwa [hn]
  have hκ : EqOn (fun z : (ℝ × (ℝ × P)) × ℝ² ↦ Complex.exp (κ' z.1 z.2))
      (fun z ↦ Complex.exp (κ z.1 z.2)) (uSet ((Icc 0 T ×ˢ V)) ×ˢ ball 0 R) := by
    intro z hz
    exact inner_phase_exp_eq hε ((mul_lt_mul_of_pos_left (mem_ball_zero_iff.mp hz.2) hε).trans_le hεR)
      (hj z.1.1 z.1.2 hz.1.2).1 (hj z.1.1 z.1.2 hz.1.2).2
  have hΞ : EqOn (uncurry Ξ') (uncurry Ξ) (uSet ((Icc 0 T ×ˢ V)) ×ˢ ball 0 R) := by
    intro z hz
    obtain ⟨hl,hγ,h₁,h₂⟩ := hFrame z.1.2 hz.1.2
    simp only [Ξ,Ξ',uncurry,cutProfile,innerCorrection,frameCurvature,frameDrift,hl,hγ,h₁,h₂]
  refine ⟨hn,?_⟩
  intro z hz
  have hD := (family_sample_defect_congr hFrame hz.1).symm.trans (hDef hz.1)
  have he := stageResidual_sample_congr (w := w) (ε := ε) (fun t ht ↦
    ⟨(hFrame t ht).2.1.symm,(hFrame t ht).2.2.1.symm,(hFrame t ht).2.2.2.symm⟩) hκ hΞ hz.1 hz.2
  unfold slowRemainder
  simp only [uncurry,hD,Pi.zero_apply,drift,map_zero,mul_zero,sub_zero]
  exact he


theorem family_defect_endpoint {w : ℝ → ℝ} {L ε R₁ T A σ : ℝ}
    (hT : 0 < T) {V : Set P} (hV : UniqueDiffOn ℝ V) (hσ : σ ∈ Icc 0 A)
    {lam : (ℝ × (P × ℝ)) → ℝ} {γ e₁ e₂ : ℝ → (ℝ × (P × ℝ)) → ℝ³}
    (hγ : ContDiffOn ℝ ∞ (uncurry γ) (uSet (familyParams V T A)))
    (v : ℝ × (ℝ × P)) (hv : v ∈ uSet ((Icc 0 T ×ˢ V))) :
    tubeDefect w L ε R₁ T V (lam ∘ endpointParam σ)
      (fun s p ↦ γ s (endpointParam σ p)) (fun s p ↦ e₁ s (endpointParam σ p))
      (fun s p ↦ e₂ s (endpointParam σ p)) v =
    tubeDefect w L ε R₁ T (V ×ˢ Icc 0 A) lam γ e₁ e₂ (TubeComparison.endpoint σ v) := by
  let E := endpointParam (P := P) σ
  have hm : MapsTo E ((Icc 0 T ×ˢ V)) (familyParams V T A) := fun _ h ↦ ⟨h.1,h.2,hσ⟩
  have hd (s : ℝ) :
      fderivWithin ℝ (fun p ↦ γ s (E p)) ((Icc 0 T ×ˢ V)) v.2 (1,0) =
      fderivWithin ℝ (γ s) (familyParams V T A) (E v.2) (1,0) := by
    have hSlice : ContDiffOn ℝ ∞ (γ s) (familyParams V T A) :=
      hγ.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun p hp ↦ ⟨mem_univ _,hp⟩)
    have H := (hSlice _ (hm hv.2)).differentiableWithinAt (by simp)
    exact congrArg (fun L : (ℝ × P) →L[ℝ] ℝ³ ↦ L (1,0))
      ((H.hasFDerivWithinAt.comp v.2 E.hasFDerivAt.hasFDerivWithinAt hm).fderivWithin
        (((uniqueDiffOn_Icc hT).prod hV) _ hv.2))
  unfold tubeDefect slowDefect timeVelocity
  have he : (fun s ↦ fderivWithin ℝ (fun p ↦ γ s (E p)) ((Icc 0 T ×ˢ V)) v.2 (1,0)) =
      (fun s ↦ fderivWithin ℝ (γ s) (familyParams V T A) (E v.2) (1,0)) := funext hd
  rw [he]
  rfl

theorem family_slow_remainder_endpoint {w : ℝ → ℝ} (hw : IsVortexProfile w)
    {L ε R R₁ T A σ : ℝ} (hT : 0 < T) {V : Set P} (hV : UniqueDiffOn ℝ V) (hσ : σ ∈ Icc 0 A)
    {lam : (ℝ × (P × ℝ)) → ℝ} {γ e₁ e₂ : ℝ → (ℝ × (P × ℝ)) → ℝ³}
    {κ Ξ : Family (ℝ × (P × ℝ))} {op : TubeCoefficients (ℝ × (P × ℝ))} {op' : TubeCoefficients (ℝ × P)}
    (hγ : ContDiffOn ℝ ∞ (uncurry γ) (uSet (familyParams V T A)))
    (hOp : IsCurveOperator ε 1 R T (V ×ˢ Icc 0 A) γ e₁ e₂ op)
    (hOp' : IsCurveOperator ε 1 R T V (fun s v ↦ γ s (endpointParam σ v))
      (fun s v ↦ e₁ s (endpointParam σ v)) (fun s v ↦ e₂ s (endpointParam σ v)) op')
    (hκ : Smooth (familyParams V T A) (ball 0 R) κ) (hΞ : Smooth (familyParams V T A) (ball 0 R) Ξ)
    {v : ℝ × (ℝ × P)} (hv : v ∈ uSet ((Icc 0 T ×ˢ V))) {y : ℝ²} (hy : y ∈ ball 0 R) :
    slowRemainder w ε R₁ L T V op' (lam ∘ endpointParam σ)
      (fun s p ↦ γ s (endpointParam σ p)) (fun s p ↦ e₁ s (endpointParam σ p))
      (fun s p ↦ e₂ s (endpointParam σ p))
      (fun x z ↦ κ (TubeComparison.endpoint σ x) z) (fun x z ↦ Ξ (TubeComparison.endpoint σ x) z) v y =
    slowRemainder w ε R₁ L T (V ×ˢ Icc 0 A) op lam γ e₁ e₂ κ Ξ (TubeComparison.endpoint σ v) y := by
  unfold slowRemainder
  rw [slice_residual hw hσ hOp hOp' hκ hΞ hv hy,family_defect_endpoint hT hV hσ hγ v hv]

theorem family_slow_increment {w : ℝ → ℝ} (hw : IsVortexProfile w) (m : ℕ) :
    ∃ C : ℝ, ∀ {V : Set P} {ε L R R₁ T A B : ℝ} {lam : (ℝ × (P × ℝ)) → ℝ}
      {γ e₁ e₂ : ℝ → (ℝ × (P × ℝ)) → ℝ³} {κ Ξ : Family (ℝ × (P × ℝ))}
      {op : TubeCoefficients (ℝ × (P × ℝ))} {op₀ op₁ : TubeCoefficients (ℝ × P)},
      0 < T → 0 < A → Convex ℝ V → UniqueDiffOn ℝ V → 5 ≤ R →
      ContDiffOn ℝ ∞ (uncurry γ) (uSet (familyParams V T A)) →
      IsCurveOperator ε 1 R T (V ×ˢ Icc 0 A) γ e₁ e₂ op →
      IsCurveOperator ε 1 R T V (fun s v ↦ γ s (endpointParam 0 v))
        (fun s v ↦ e₁ s (endpointParam 0 v)) (fun s v ↦ e₂ s (endpointParam 0 v)) op₀ →
      IsCurveOperator ε 1 R T V (fun s v ↦ γ s (endpointParam A v))
        (fun s v ↦ e₁ s (endpointParam A v)) (fun s v ↦ e₂ s (endpointParam A v)) op₁ →
      Smooth (familyParams V T A) (ball 0 R) κ → Smooth (familyParams V T A) (ball 0 R) Ξ →
      IsFieldSymbol w (m+1) B (-2) 0 (uSet (familyParams V T A)) R
        (slowRemainder w ε R₁ L T (V ×ˢ Icc 0 A) op lam γ e₁ e₂ κ Ξ) →
      let E (σ : ℝ) (op : TubeCoefficients (ℝ × P)) : Family (ℝ × P) :=
        slowRemainder w ε R₁ L T V op (lam ∘ endpointParam σ)
          (fun s t ↦ γ s (endpointParam σ t)) (fun s t ↦ e₁ s (endpointParam σ t))
          (fun s t ↦ e₂ s (endpointParam σ t))
          (fun v y ↦ κ (TubeComparison.endpoint σ v) y)
          (fun v y ↦ Ξ (TubeComparison.endpoint σ v) y)
      IsFieldSymbol w m (C*A*B) (-2) 0 (uSet ((Icc 0 T ×ˢ V))) R (E A op₁-E 0 op₀) := by
  obtain ⟨C,H⟩ := symbol_increment w m (-2) 0
  refine ⟨C,?_⟩
  intro V ε L R R₁ T A B lam γ e₁ e₂ κ Ξ op op₀ op₁ hT hA hVc hV hR hγ hOp hOp₀ hOp₁ hκ hΞ hSym E
  have hi := H hT hA hVc hV hSym
  refine field_congr hi hR (fun v hv y hy ↦ ?_)
  have h₁ : E A op₁ v y = _ :=
    family_slow_remainder_endpoint hw hT hV ⟨hA.le,le_rfl⟩ hγ hOp hOp₁ hκ hΞ hv hy
  have h₀ : E 0 op₀ v y = _ :=
    family_slow_remainder_endpoint hw hT hV ⟨le_rfl,hA.le⟩ hγ hOp hOp₀ hκ hΞ hv hy
  exact congrArg₂ (· - ·) h₁.symm h₀.symm

set_option maxHeartbeats 1500000 in
theorem prepare_family_log_source {w : ℝ → ℝ} (hw : IsVortexProfile w) (m : ℕ) :
    ∃ C ≥ 0, ∀ {K : Set (ℝ × P)} {ε R G₀ ℓ E₀ E₁ E₂ A Cη CD I H : ℝ}
      {p₀ p₁ p₂ q : ℕ} {op : TubeCoefficients (ℝ × P)} {κ Ξ e₀ e₁ : Family (ℝ × P)}
      {a a₀ : ℝ × (ℝ × P) → ℝ²},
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
  obtain ⟨C,hC,hPrepare⟩ := prepare_batch_source (P := ℝ × P) hw m
  -- The source of the slow batch is on the physical time slab.
  refine ⟨C,hC,?_⟩
  intro K ε R G₀ ℓ E₀ E₁ E₂ A Cη CD I H p₀ p₁ p₂ q op κ Ξ e₀ e₁ a a₀
    hs hℓ hε₁ hA hE₀ hE₁ hE₂ hη hD hp₂ hp₁ hpΔ hH he₀ he₁ heDiff ha₀ haD hCancel hResidual
  have hK := hs.unique
  have hε := hs.scales.2.1
  have hR := hs.scales.2.2.2.1
  have hL : 0 ≤ ℓ := zero_le_one.trans hℓ
  let d : ProfileUpdate.Input := ⟨ℝ × P,K,G₀,ε,R,1,op,κ,Ξ,0,hs,zero_le_one⟩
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

end
