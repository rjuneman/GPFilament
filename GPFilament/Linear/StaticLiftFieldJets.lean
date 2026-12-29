/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.StaticLiftTubeJets
import GPFilament.Linear.LiftStaticAxialPhase

/-! # Second spatial jets of the background and of one normal derivative -/

@[expose] public noncomputable section

open Set Metric Function Filter
open scoped ContDiff Topology

namespace GPFilament.StaticLift

open LiftSize LiftStatic

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "Q" => ℝ × ℝ²

structure FieldJet (f : Q → ℂ) (s : ℝ) (y a : ℝ²) (M : ℝ) : Prop where
  field : JetAt 2 (f ∘ dilatedChart (1+‖y‖) y) (s,0) M
  normal : JetAt 2 (normalComponent a f ∘ dilatedChart (1+‖y‖) y) (s,0) (M/(1+‖y‖))

theorem eventuallyEq_dilated {E : Type} {f g : Q → E} {s d : ℝ} {y : ℝ²}
    (h : f =ᶠ[𝓝 (s,y)] g) : f ∘ dilatedChart d y =ᶠ[𝓝 (s,0)] g ∘ dilatedChart d y := by
  have hc : ContinuousAt (dilatedChart d y) (s,0) := (dilatedChart_smooth _ _).continuous.continuousAt
  have h₀ : dilatedChart d y (s,0) = (s,y) := by simp [dilatedChart]
  exact hc.tendsto.eventually (p := fun p ↦ f p = g p) (h₀.symm ▸ h)

theorem normal_slice_differentiable (p : Q) : DifferentiableAt ℝ (fun z : ℝ² ↦ (p.1,z)) p.2 :=
  ((hasFDerivAt_const _ _).prodMk (hasFDerivAt_id p.2)).differentiableAt

namespace FieldJet

variable {f g : Q → ℂ} {s : ℝ} {y a : ℝ²} {A B : ℝ}

theorem mono (hf : FieldJet f s y a A) (h : A ≤ B) : FieldJet f s y a B :=
  ⟨hf.field.mono le_rfl h,hf.normal.mono le_rfl (div_le_div_of_nonneg_right h (by positivity))⟩

theorem congr_nhds (hf : FieldJet f s y a A) (he : g =ᶠ[𝓝 (s,y)] f) : FieldJet g s y a A := by
  refine ⟨hf.field.congr_nhds (eventuallyEq_dilated he),?_⟩
  have hN : normalComponent a g =ᶠ[𝓝 (s,y)] normalComponent a f := by
    filter_upwards [he.eventuallyEq_nhds] with p hp
    have hg : (fun z ↦ g (p.1,z)) =ᶠ[𝓝 p.2] fun z ↦ f (p.1,z) :=
      (continuous_const.prodMk continuous_id).continuousAt.eventually hp
    unfold normalComponent
    rw [hg.fderiv_eq]
  exact hf.normal.congr_nhds (eventuallyEq_dilated hN)

theorem normal_mul {p : Q} (hf : DifferentiableAt ℝ (fun z ↦ f (p.1,z)) p.2)
    (hg : DifferentiableAt ℝ (fun z ↦ g (p.1,z)) p.2) :
    normalComponent a (f*g) p = f p * normalComponent a g p + g p * normalComponent a f p := by
  have h := (hf.hasFDerivAt.mul hg.hasFDerivAt).fderiv
  unfold normalComponent
  change (fderiv ℝ ((fun z ↦ f (p.1,z)) * fun z ↦ g (p.1,z)) p.2) a = _
  rw [h]
  rfl

theorem mul_jets {m : ℕ} {u v : Q → ℂ} {p : Q} (hu : JetAt m u p A) (hv : JetAt m v p B) :
    JetAt m (u*v) p ((2:ℝ)^m*A*B) :=
  (hu.bilinear hv (ContinuousLinearMap.mul ℝ ℂ)).mono le_rfl
    ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (ContinuousLinearMap.opNorm_mul_le ℝ ℂ) (by positivity))
      hu.nonneg) hv.nonneg).trans_eq (by ring))

theorem normal_smooth_from_scaled {a : ℝ²} {g : Q → ℂ} {s : ℝ} {y : ℝ²}
    {M : ℝ} (hf : FieldJet g s y a M) : ContDiffAt ℝ ∞ g (s,y) := by
  let d := 1+‖y‖
  let R (p : Q) : Q := (p.1,d⁻¹ • (p.2-y))
  have hR : ContDiff ℝ ∞ R :=
    contDiff_fst.prodMk ((contDiff_snd.sub contDiff_const).const_smul _)
  have hR₀ : R (s,y) = (s,0) := by simp [R]
  have hD : dilatedChart d y ∘ R = id := by
    funext p
    have hd : d ≠ 0 := by dsimp only [d]; positivity
    simp [dilatedChart,R,smul_smul,mul_inv_cancel₀ hd]
  have hSmooth := hf.field.smooth
  rw [← hR₀] at hSmooth
  have h := hSmooth.comp (s,y) hR.contDiffAt
  change ContDiffAt ℝ ∞ (g ∘ (dilatedChart d y ∘ R)) (s,y) at h
  exact h.congr_of_eventuallyEq (by rw [hD]; rfl)

theorem add (hf : FieldJet f s y a A) (hg : FieldJet g s y a B) :
    FieldJet (f+g) s y a (A+B) := by
  refine ⟨hf.field.add hg.field,?_⟩
  have H := hf.normal.add hg.normal
  rw [← add_div] at H
  refine H.congr_nhds ?_
  have hF := (hf.normal_smooth_from_scaled.of_le (by simp : (1:ℕ∞ω) ≤ ∞)).eventually (by norm_num)
  have hG := (hg.normal_smooth_from_scaled.of_le (by simp : (1:ℕ∞ω) ≤ ∞)).eventually (by norm_num)
  have he : normalComponent a (f+g) =ᶠ[𝓝 (s,y)] normalComponent a f + normalComponent a g := by
    filter_upwards [hF,hG] with p h₁ h₂
    have hp : DifferentiableAt ℝ (fun z ↦ (p.1,z)) p.2 := normal_slice_differentiable p
    unfold normalComponent
    change fderiv ℝ ((fun z ↦ f (p.1,z))+(fun z ↦ g (p.1,z))) p.2 a = _
    have h₁' : DifferentiableAt ℝ (fun z ↦ f (p.1,z)) p.2 := (h₁.differentiableAt (by simp)).comp p.2 hp
    have h₂' : DifferentiableAt ℝ (fun z ↦ g (p.1,z)) p.2 := (h₂.differentiableAt (by simp)).comp p.2 hp
    rw [(h₁'.hasFDerivAt.add h₂'.hasFDerivAt).fderiv]
    rfl
  exact eventuallyEq_dilated he

theorem mul (hf : FieldJet f s y a A) (hg : FieldJet g s y a B) :
    FieldJet (f*g) s y a (8*A*B) := by
  refine ⟨(mul_jets hf.field hg.field).mono le_rfl (by nlinarith only [mul_nonneg hf.field.nonneg hg.field.nonneg]),?_⟩
  have H := (mul_jets hf.field hg.normal).add (mul_jets hg.field hf.normal)
  refine (H.mono le_rfl (by ring_nf; rfl)).congr_nhds ?_
  have hF := (hf.normal_smooth_from_scaled.of_le (by simp : (1:ℕ∞ω) ≤ ∞)).eventually (by norm_num)
  have hG := (hg.normal_smooth_from_scaled.of_le (by simp : (1:ℕ∞ω) ≤ ∞)).eventually (by norm_num)
  have he : normalComponent a (f*g) =ᶠ[𝓝 (s,y)]
      f*normalComponent a g + g*normalComponent a f := by
    filter_upwards [hF,hG] with p h₁ h₂
    have hp : DifferentiableAt ℝ (fun z ↦ (p.1,z)) p.2 := normal_slice_differentiable p
    exact normal_mul ((h₁.differentiableAt (by simp)).comp p.2 hp) ((h₂.differentiableAt (by simp)).comp p.2 hp)
  exact eventuallyEq_dilated he

theorem exp_bound (A : ℝ) (hA : 0 ≤ A) : ∃ C ≥ 0, ∀ {f : Q → ℂ} {s y a},
    FieldJet f s y a A → FieldJet (Complex.exp ∘ f) s y a C := by
  have hExp : ContDiff ℝ ∞ Complex.exp := (Complex.contDiff_exp : ContDiff ℂ ∞ Complex.exp).restrict_scalars ℝ
  have hh (i : ℕ) : ∃ D, ∀ z ∈ closedBall (0:ℂ) A,
      ‖iteratedFDeriv ℝ i Complex.exp z‖ ≤ D :=
    (isCompact_closedBall _ _).exists_bound_of_continuousOn
      (hExp.continuous_iteratedFDeriv (by simp)).continuousOn
  choose D hD using hh
  let M := max 0 (max (D 0) (max (D 1) (D 2)))
  let E := 2*M*(max 1 A)^2
  have hM : 0 ≤ M := le_max_left _ _
  have hE : 0 ≤ E := by dsimp only [E]; positivity
  refine ⟨E+4*E*A,by positivity,?_⟩
  intro f s y a H
  let d := 1+‖y‖
  let Z := f ∘ dilatedChart d y
  have hZ : ‖Z (s,0)‖ ≤ A := H.field.value
  have hC : JetAt 2 Complex.exp (Z (s,0)) M := by
    refine ⟨hExp.contDiffAt,fun i hi ↦ ?_⟩
    refine (hD i _ (mem_closedBall_zero_iff.mpr hZ)).trans ?_
    interval_cases i <;> dsimp only [M] <;> exact le_max_of_le_right (by simp)
  have hP : JetAt 2 (Complex.exp ∘ Z) (s,0) E := H.field.comp hC
  refine ⟨hP.mono le_rfl (le_add_of_nonneg_right (by positivity)),?_⟩
  have hB : (2:ℝ)^2*E*(A/(1+‖y‖)) ≤ (E+4*E*A)/(1+‖y‖) := by
    rw [show (2:ℝ)^2 = 4 by norm_num,← mul_div_assoc]
    exact div_le_div_of_nonneg_right (le_add_of_nonneg_left hE) (by positivity)
  refine ((mul_jets hP H.normal).mono le_rfl hB).congr_nhds ?_
  have hF := (H.normal_smooth_from_scaled.of_le (by simp : (1:ℕ∞ω) ≤ ∞)).eventually (by norm_num)
  have he : normalComponent a (Complex.exp ∘ f) =ᶠ[𝓝 (s,y)] (Complex.exp ∘ f) * normalComponent a f := by
    filter_upwards [hF] with p h₁
    have hp : DifferentiableAt ℝ (fun z ↦ (p.1,z)) p.2 := normal_slice_differentiable p
    have h := (h₁.differentiableAt (by simp)).comp p.2 hp
    have hd := ((Complex.hasDerivAt_exp (f p)).hasFDerivAt.restrictScalars ℝ).comp p.2 h.hasFDerivAt
    unfold normalComponent
    change fderiv ℝ (Complex.exp ∘ f ∘ fun z ↦ (p.1,z)) p.2 a = _
    rw [hd.fderiv]
    simp [mul_comm,Function.comp_def]
  exact eventuallyEq_dilated he

theorem constMul (hf : FieldJet f s y a A) (z : ℂ) :
    FieldJet (fun q ↦ z*f q) s y a (‖z‖*A) := by
  let L : ℂ →L[ℝ] ℂ := ContinuousLinearMap.mul ℝ ℂ z
  have hL : ‖L‖ ≤ ‖z‖ := ContinuousLinearMap.opNorm_mul_apply_le ℝ ℂ z
  refine ⟨(hf.field.clm L).mono le_rfl (mul_le_mul_of_nonneg_right hL hf.field.nonneg),?_⟩
  have hF := (hf.normal_smooth_from_scaled.of_le (by simp : (1:ℕ∞ω) ≤ ∞)).eventually (by norm_num)
  have he : normalComponent a (fun q ↦ z*f q) =ᶠ[𝓝 (s,y)]
      L ∘ normalComponent a f := by
    filter_upwards [hF] with p h₁
    have hp : DifferentiableAt ℝ (fun v ↦ (p.1,v)) p.2 := normal_slice_differentiable p
    have hh := (h₁.differentiableAt (by simp)).comp p.2 hp
    exact congrArg (fun T : ℝ² →L[ℝ] ℂ ↦ T a) (L.hasFDerivAt.comp p.2 hh.hasFDerivAt).fderiv
  refine ((hf.normal.clm L).mono le_rfl ?_).congr_nhds ?_
  · simpa only [mul_div_assoc] using mul_le_mul_of_nonneg_right hL hf.normal.nonneg
  exact eventuallyEq_dilated he

theorem ofReal {f : Q → ℝ} (hf : ContDiffAt ℝ ∞ f (s,y))
    (h₀ : JetAt 2 (f ∘ dilatedChart (1+‖y‖) y) (s,0) A)
    (h₁ : JetAt 2 (normalComponent a f ∘ dilatedChart (1+‖y‖) y) (s,0) (A/(1+‖y‖))) :
    FieldJet (fun p ↦ (f p : ℂ)) s y a A := by
  constructor
  · change JetAt 2 (Complex.ofRealCLM ∘ (f ∘ dilatedChart (1+‖y‖) y)) (s,0) A
    simpa only [Complex.ofRealCLM_norm,one_mul] using h₀.clm Complex.ofRealCLM
  have hh : JetAt 2 (Complex.ofRealCLM ∘ (normalComponent a f ∘ dilatedChart (1+‖y‖) y))
      (s,0) (A/(1+‖y‖)) := by simpa only [Complex.ofRealCLM_norm,one_mul] using h₁.clm Complex.ofRealCLM
  refine hh.congr_nhds ?_
  have hF := (hf.of_le (by simp : (1:ℕ∞ω) ≤ ∞)).eventually (by norm_num)
  have he : normalComponent a (fun p ↦ (f p : ℂ)) =ᶠ[𝓝 (s,y)] Complex.ofRealCLM ∘ normalComponent a f := by
    filter_upwards [hF] with p h₁
    have hp : DifferentiableAt ℝ (fun v ↦ (p.1,v)) p.2 := normal_slice_differentiable p
    have hh := (h₁.differentiableAt (by simp)).comp p.2 hp
    exact congrArg (fun T : ℝ² →L[ℝ] ℂ ↦ T a) (Complex.ofRealCLM.hasFDerivAt.comp p.2 hh.hasFDerivAt).fderiv
  exact eventuallyEq_dilated he

end FieldJet

theorem lift_field_scaled_jet {w : ℝ → ℝ} (hw : IsVortexProfile w) (K : ℝ) (P : ℕ)
    (d₀ : ℝ) (hd₀ : d₀ ∈ Ioc 0 (1/4)) :
    ∃ C ≥ 0, ∀ {B μ t}, IsLiftBackground w K P B μ t → B.d = d₀ →
      B.ε ≤ 1 → B.c ≤ B.ε → B.ε^(3/4:ℝ) ≤ 1/2 → K*B.ε*|Real.log B.ε| ≤ 1 →
      ∀ s (y a : ℝ²), y ∈ ball 0 B.R → ‖a‖ ≤ 1 →
        FieldJet ((B.V · t) ∘ uncurry (B.point t)) s y a C := by
  obtain ⟨A,hA,hAB⟩ := axial_phase_second_bound hw K P d₀ hd₀
  obtain ⟨D,hD,hDB⟩ := vortex_scaled_jet hw
  let Q₀ := 4*((1+2*max 0 K)^3+12*max 0 K+A)
  let Q₁ := 4*(8*(max 0 K*(4*(P.factorial:ℝ)*Real.exp 1)+4))
  let Q₂ := 4*(1+2*max 0 K)^3
  have hQ₀ : 0 ≤ Q₀ := by dsimp only [Q₀]; positivity
  have hQ₁ : 0 ≤ Q₁ := by dsimp only [Q₁]; positivity
  have hQ₂ : 0 ≤ Q₂ := by dsimp only [Q₂]; positivity
  obtain ⟨E,hE,hEB⟩ := FieldJet.exp_bound Q₀ hQ₀
  obtain ⟨M,hM,hMB⟩ := FieldJet.exp_bound Q₁ hQ₁
  refine ⟨8*E*(D+Q₂+8*D*M),by positivity,?_⟩
  intro B μ t H hBd he hc hm hs s y a hy ha
  have hd := hBd.trans_le hd₀.2
  have hrR := (mem_ball_zero_iff.mp hy).le
  have hY := (gram_scaled_radius H (hd.trans (by norm_num : (1:ℝ)/4 ≤ 1)) hrR).2
  have hYball := mem_ball_zero_iff.mpr hY
  let Θ (q : Q) := B.Θ q.1 q.2 t
  let v (q : Q) := B.v q.1 q.2 t
  let W (q : Q) := GLSolvability.vortex w q.2
  let G (q : Q) := μ q.1 q.2 t
  have ht := H.scales.2.2.2.2.2.2.2.2
  have hΘ : ContDiffAt ℝ ∞ Θ (s,y) :=
    H.toIsRateBackground.toIsStaticBackground.smooth.1.contDiffAt
      ((isOpen_univ.prod isOpen_ball).mem_nhds ⟨mem_univ _,hYball⟩)
  obtain ⟨hP,hN⟩ := phase_scaled_jet H hd hs s hrR hA (hAB H hBd he hc hm hs s y hrR) a ha
  have hn : normalComponent a (fun q ↦ Θ q - Θ (s,y)) = normalComponent a Θ := by
    funext p
    unfold normalComponent
    rw [fderiv_sub_const]
  have hP' : FieldJet (fun q ↦ ((Θ q - Θ (s,y) : ℝ) : ℂ)) s y a Q₀ :=
    FieldJet.ofReal (hΘ.sub contDiffAt_const) hP (by rw [hn]; exact hN)
  have hP'' : FieldJet (fun q ↦ Complex.I*((Θ q - Θ (s,y) : ℝ) : ℂ)) s y a Q₀ := by
    simpa only [Complex.norm_I,one_mul] using hP'.constMul Complex.I
  let z := Complex.exp (Complex.I*(Θ (s,y) : ℂ))
  have hz : ‖z‖ = 1 := by simp [z,Complex.norm_exp,Complex.mul_re]
  have hP₀ : FieldJet (fun q ↦ Complex.exp (Complex.I*(Θ q : ℂ))) s y a E := by
    have hh := (hEB hP'').constMul z
    rw [hz,one_mul] at hh
    convert hh using 1
    funext q
    simp only [z,Function.comp_apply,← Complex.exp_add,Complex.ofReal_sub]
    congr 1
    ring
  have hW : FieldJet W s y a D := ⟨(hDB s y a ha).1,(hDB s y a ha).2⟩
  have hv : FieldJet v s y a (D+Q₂+8*D*M) := by
    by_cases hcore : ‖y‖ ≤ 2*B.r₁
    · obtain ⟨h₀,h₁⟩ := core_error_scaled_jet hw H hs s hcore a ha
      have hh : FieldJet (v-W) s y a Q₂ := ⟨h₀,h₁⟩
      have h := (hW.add hh).mono (le_add_of_nonneg_right (by positivity : 0 ≤ 8*D*M))
      refine h.congr_nhds (Eventually.of_forall (fun p ↦ ?_))
      change v p = W p + (v p - W p)
      abel
    · have hr : B.r₁ ≤ ‖y‖ := by linarith only [lt_of_not_ge hcore,H.scales.2.2.2.2.2.1]
      obtain ⟨h₀,h₁⟩ := modulus_scaled_jet H (hd.trans (by norm_num)) he s hr hrR a ha
      have hG : FieldJet G s y a Q₁ := ⟨h₀,h₁⟩
      have h := (hW.mul (hMB hG)).mono (le_add_of_nonneg_left (add_nonneg hD hQ₂))
      refine h.congr_nhds ?_
      have hyR : B.r₁/2 < ‖y‖ := by linarith only [hr,H.scales.2.2.2.2.2.1]
      have hnear : ∀ᶠ p : Q in 𝓝 (s,y), p.2 ∈ ball (0:ℝ²) (8*B.d/B.ε) ∧ B.r₁/2 < ‖p.2‖ :=
        (continuous_snd.continuousAt.eventually (isOpen_ball.mem_nhds hYball)).and
          (continuous_snd.continuousAt.eventually ((isOpen_lt continuous_const continuous_norm).mem_nhds hyR))
      filter_upwards [hnear] with p hp
      exact (H.tubeField t ht p.1 p.2 hp.1).2 hp.2
  refine (hP₀.mul hv).congr_nhds ?_
  filter_upwards [continuous_snd.continuousAt.eventually (isOpen_ball.mem_nhds hYball)] with p hp
  exact (H.tubeField t ht p.1 p.2 hp).1

end GPFilament.StaticLift

end
