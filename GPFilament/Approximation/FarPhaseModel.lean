/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.FarPhaseCurveJets
public import GPFilament.Approximation.FarPhaseUniform

@[expose] public noncomputable section

open Set Metric Function MeasureTheory
open scoped ContDiff InnerProductSpace

namespace GPFilament.FarPhase

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

theorem DirectionalBounds.compactIntegral {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {n : ℕ} {S U : Set H} (hS : Convex ℝ S) (hU : IsOpen U)
    (hu : UniqueDiffOn ℝ (S ∩ U)) {a b : ℝ} (hab : a < b)
    {F : H → ℝ → E} {u : H} {B D : H → ℝ}
    (hF : ContDiffOn ℝ ∞ (uncurry F) ((S ∩ U) ×ˢ Icc a b))
    (h : ∀ t ∈ Icc a b, DirectionalBounds n (S ∩ U) u (F · t) B D) :
    DirectionalBounds n (S ∩ U) u (fun x ↦ ∫ t in a..b, F x t)
      (fun x ↦ (b-a)*B x) (fun x ↦ (b-a)*D x) :=
  DirectionalBounds.integrate hS hU hu hab hF
    (direction_slices_smooth hu (uniqueDiffOn_Icc hab) hF u) h

theorem DirectionalBounds.doubleIntegral {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {n : ℕ} {S U : Set H} (hS : Convex ℝ S) (hU : IsOpen U)
    (hu : UniqueDiffOn ℝ (S ∩ U)) {a b c d : ℝ} (hab : a < b) (hcd : c < d)
    {F : H → ℝ → ℝ → E} {u : H} {B D : H → ℝ}
    (hF : ContDiffOn ℝ ∞ (fun z : (H × ℝ) × ℝ ↦ F z.1.1 z.1.2 z.2)
      (((S ∩ U) ×ˢ Icc a b) ×ˢ Icc c d))
    (h : ∀ t ∈ Icc a b, ∀ s ∈ Icc c d, DirectionalBounds n (S ∩ U) u (fun x ↦ F x t s) B D) :
    DirectionalBounds n (S ∩ U) u (fun x ↦ ∫ t in a..b, ∫ s in c..d, F x t s)
      (fun x ↦ (b-a)*((d-c)*B x)) (fun x ↦ (b-a)*((d-c)*D x)) := by
  have he : (S ∩ U) ×ˢ Icc a b = (S ×ˢ Icc a b) ∩ (U ×ˢ univ) := by
    rw [prod_inter_prod,inter_univ]
  apply DirectionalBounds.compactIntegral hS hU hu hab
  · rw [he]
    exact PhaseKernel.interval_integral_contDiffOn (hS.prod (convex_Icc a b))
      (hU.prod isOpen_univ) (he ▸ (hu.prod (uniqueDiffOn_Icc hab))) hcd (he ▸ hF)
  · intro t ht
    apply DirectionalBounds.compactIntegral hS hU hu hcd
    · exact hF.comp ((contDiff_fst.prodMk contDiff_const).prodMk contDiff_snd).contDiffOn
        (fun _ hx ↦ ⟨⟨hx.1,ht⟩,hx.2⟩)
    · exact h t ht

/-- The kernel in the scalar phase rate is linear in the displacement and
bilinear in the remaining factors. -/
theorem directional_rate {n : ℕ} :
    ∃ C ≥ 0, ∀ {S : Set H} {u : H} {g k v : H → ℝ³}
      {A ε B : ℝ}, 0 ≤ A → 0 ≤ ε → 0 ≤ B →
      UniqueDiffOn ℝ S →
      DirectionalBounds n S u g (fun _ ↦ A) (fun _ ↦ ε*A) →
      DirectionalBounds n S u k (fun _ ↦ B) (fun _ ↦ ε*B) →
      DirectionalBounds n S u v (fun _ ↦ B) (fun _ ↦ ε*B) →
      DirectionalBounds n S u (fun x ↦ ⟪Field.cross (g x) (k x),v x⟫_ℝ)
        (fun _ ↦ C*B^2*A) (fun _ ↦ 3*C*B^2*(ε*A)) := by
  let I : ℝ³ →L[ℝ] ℝ³ →L[ℝ] ℝ := innerSL ℝ
  let P := ‖Field.cross‖*(2:ℝ)^n
  let Q := ‖I‖*(2:ℝ)^n
  refine ⟨Q*P,by dsimp [Q,P]; positivity,?_⟩
  intro S u g k v A ε B _ _ _ hS hg hk hv
  exact ((hg.bilinear Field.cross hS hk).bilinear I hS hv).mono
    (fun _ _ ↦ by change Q*(P*A*B)*B ≤ _; ring_nf; rfl)
    (fun _ _ ↦ by change Q*(P*(ε*A)*B+P*A*(ε*B))*B+Q*(P*A*B)*(ε*B) ≤ _; ring_nf; rfl)

theorem shiftedCurve_bounds {T C D A ε σ : ℝ} {n : ℕ} (hT : 0 < T)
    {γ g : ℝ → ℝ → ℝ³}
    (hγ : CurveJets n T γ C D) (hg : CurveJets n T g A (ε*A))
    (hA : A ≤ 1) (hε : 0 ≤ ε) (hσ : σ ∈ Icc (0:ℝ) 1)
    {W : Set ℝ³} (hW : IsOpen W) (s : ℝ) :
    DirectionalBounds n (W ×ˢ Icc 0 T) (0,1)
      (fun z ↦ γ s z.2+σ • g s z.2) (fun _ ↦ C+1) (fun _ ↦ D+ε) ∧
    DirectionalBounds n (W ×ˢ Icc 0 T) (0,1)
      (fun z ↦ tangent γ s z.2+σ • tangent g s z.2) (fun _ ↦ C+1) (fun _ ↦ D+ε) := by
  have hS := hW.uniqueDiffOn.prod (uniqueDiffOn_Icc hT)
  obtain ⟨hγ₀,hγ₁⟩ := hγ.frozen hT hW s
  obtain ⟨hg₀,hg₁⟩ := hg.frozen hT hW s
  have hb : |σ| *A ≤ 1 := (mul_le_of_le_one_left hg.position.nonneg
    (by simpa only [abs_of_nonneg hσ.1] using hσ.2)).trans hA
  have hd : |σ| *(ε*A) ≤ ε := by
    calc
      _ = ε*(|σ| *A) := by ring
      _ ≤ ε := mul_le_of_le_one_right hε hb
  exact ⟨(hγ₀.add hS (hg₀.smul σ hS)).mono (fun _ _ ↦ add_le_add_right hb _)
      (fun _ _ ↦ add_le_add_right hd _),
    (hγ₁.add hS (hg₁.smul σ hS)).mono (fun _ _ ↦ add_le_add_right hb _)
      (fun _ _ ↦ add_le_add_right hd _)⟩

theorem tailData_bounds {n : ℕ} {S : Set (ℝ³ × ℝ)} (hS : UniqueDiffOn ℝ S)
    {B D μ : ℝ} (hB : 1 ≤ B) (hD : 0 ≤ D) (hμ : μ ∈ Icc 0 ((4*B)⁻¹))
    (hX : ∀ p ∈ S, p.1 ∈ scaledAnnulus) {c : ℝ³ × ℝ → ℝ³}
    (hc : DirectionalBounds n S (0,1) c (fun _ ↦ B) (fun _ ↦ D)) :
    DirectionalBounds n S (0,1) (fun z ↦ (z.1,μ,c z)) (fun _ ↦ max (5/4) B) (fun _ ↦ D) ∧
    MapsTo (fun z ↦ (z.1,μ,c z)) S (tailBox B) := by
  let X := ContinuousLinearMap.fst ℝ ℝ³ ℝ
  have hX' : DirectionalBounds n S (0,1) X (fun _ ↦ 5/4) (fun _ ↦ 0) := by
    have H := DirectionalBounds.linear (n := n) (u := ((0,1):ℝ³ × ℝ)) X hS
      ((ContinuousLinearMap.norm_fst_le ℝ ℝ³ ℝ).trans (by norm_num : (1:ℝ) ≤ 5/4))
      (fun p hp ↦ (hX p hp).2.le)
    simpa [X] using H
  have hμB : ‖μ‖ ≤ B := by
    rw [Real.norm_of_nonneg hμ.1]
    have h : (4*B)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    exact hμ.2.trans (h.trans hB)
  refine ⟨(hX'.pair hS ((DirectionalBounds.const (n := n) (u := ((0,1):ℝ³ × ℝ)) μ hS).pair hS hc)).mono
    (fun _ _ ↦ max_le_max le_rfl (max_le hμB le_rfl))
    (fun _ _ ↦ max_le hD (max_le hD le_rfl)),?_⟩
  intro z hz
  have h := hc.value.bound 0 (Nat.zero_le _) z hz
  rw [norm_iteratedFDerivWithin_zero] at h
  exact ⟨⟨mem_closedBall_zero_iff.mpr (hX z hz).2.le,
    fun hi ↦ (not_lt_of_ge (hX z hz).1.le) (mem_ball_zero_iff.mp hi)⟩,
    hμ,mem_closedBall_zero_iff.mpr h⟩

theorem directional_tail_model {n : ℕ} {B : ℝ} (hB : 1 ≤ B)
    {K : TailData → ℝ³} (hK : ContDiffOn ℝ ∞ K tailDomain)
    (hj : ∃ C ≥ 0, ∀ {S : Set (ℝ³ × ℝ)} {f : ℝ³ × ℝ → TailData},
      UniqueDiffOn ℝ S → MapsTo f S (tailBox B) → PhaseKernel.JetBound n S f (max (5/4) B) →
        PhaseKernel.JetBound n S (K ∘ f) C ∧ PhaseKernel.JetBound n S (fderiv ℝ K ∘ f) C) :
    ∃ C ≥ 0, ∀ {S : Set (ℝ³ × ℝ)} {D μ : ℝ} {c : ℝ³ × ℝ → ℝ³},
      UniqueDiffOn ℝ S → 0 ≤ D → μ ∈ Icc 0 ((4*B)⁻¹) →
      (∀ p ∈ S, p.1 ∈ scaledAnnulus) →
      DirectionalBounds n S (0,1) c (fun _ ↦ B) (fun _ ↦ D) →
      DirectionalBounds n S (0,1) (fun z ↦ K (z.1,μ,c z)) (fun _ ↦ C) (fun _ ↦ C*D) := by
  obtain ⟨C,hC,h⟩ := hj
  let I : (TailData →L[ℝ] ℝ³) →L[ℝ] TailData →L[ℝ] ℝ³ :=
    ContinuousLinearMap.flip (ContinuousLinearMap.apply ℝ ℝ³)
  let E := max C (‖I‖*(2:ℝ)^n*C)
  refine ⟨E,hC.trans (le_max_left _ _),?_⟩
  intro S D μ c hS hD hμ hX hc
  obtain ⟨hf,hm⟩ := tailData_bounds hS hB hD hμ hX hc
  obtain ⟨hv,hd⟩ := h hS hm ⟨by positivity,hf.value.smooth,hf.value.bound⟩
  exact (hf.smoothMap tailDomain_open hS hK (fun _ hx ↦ tailBox_subset (B := B) (by linarith) (hm hx))
    (Bounds.ofJetBound hv) (Bounds.ofJetBound hd)).mono (fun _ _ ↦ le_max_left _ _)
      (fun _ _ ↦ mul_le_mul_of_nonneg_right (le_max_right _ _) hD)

end GPFilament.FarPhase
