/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.FarPhaseFarBounds
public import GPFilament.Approximation.FarPhaseDensity

@[expose] public noncomputable section

open Set Metric Function
open scoped ContDiff InnerProductSpace

namespace GPFilament.FarPhase

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

def timeSecond (T : ℝ) (f : ℝ → ℝ) := derivWithin (derivWithin f (Icc 0 T)) (Icc 0 T)

def dipoleCoeff (T C : ℝ) (q : Fin 3 → ℝ → ℝ) (j : Fin 3) (t : ℝ) :=
  -C⁻¹ * timeSecond T (q j) t

def dipoleRemainder (T C : ℝ) (q : Fin 3 → ℝ → ℝ) (Φ : ℝ³ → ℝ → ℝ) (x : ℝ³) (t : ℝ) :=
  timeSecond T (Φ x) t -
    ∑ j, dipoleCoeff T C q j t * fderiv ℝ (newtonPotential density) x (EuclideanSpace.single j 1)

theorem timeSecond_smooth {T : ℝ} (hT : 0 < T) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ ∞ f (Icc 0 T)) : ContDiffOn ℝ ∞ (timeSecond T f) (Icc 0 T) := by
  have hK := uniqueDiffOn_Icc hT
  exact (hf.derivWithin hK (by simp : (∞:WithTop ℕ∞)+1 ≤ ∞)).derivWithin hK (by simp)

theorem timeSecond_const_mul {T a : ℝ} (hT : 0 < T) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ ∞ f (Icc 0 T)) {t : ℝ} (ht : t ∈ Icc 0 T) :
    timeSecond T (fun t ↦ a * f t) t = a * timeSecond T f t := by
  have hK := uniqueDiffOn_Icc hT
  have h₁ := hf.derivWithin hK (by simp : (∞:WithTop ℕ∞)+1 ≤ ∞)
  have he : EqOn (derivWithin (fun t ↦ a * f t) (Icc 0 T))
      (fun t ↦ a * derivWithin f (Icc 0 T) t) (Icc 0 T) := by
    intro x hx
    exact derivWithin_const_mul a ((hf.differentiableOn (by simp) x hx))
  unfold timeSecond
  rw [time_jet_congr he ht,derivWithin_const_mul a (h₁.differentiableOn (by simp) t ht)]

theorem timeSecond_add {T : ℝ} (hT : 0 < T) {f g : ℝ → ℝ}
    (hf : ContDiffOn ℝ ∞ f (Icc 0 T)) (hg : ContDiffOn ℝ ∞ g (Icc 0 T))
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    timeSecond T (fun t ↦ f t+g t) t = timeSecond T f t+timeSecond T g t := by
  have hK := uniqueDiffOn_Icc hT
  have h₁ := hf.derivWithin hK (by simp : (∞:WithTop ℕ∞)+1 ≤ ∞)
  have h₂ := hg.derivWithin hK (by simp : (∞:WithTop ℕ∞)+1 ≤ ∞)
  have he : EqOn (derivWithin (fun t ↦ f t+g t) (Icc 0 T))
      (fun t ↦ derivWithin f (Icc 0 T) t+derivWithin g (Icc 0 T) t) (Icc 0 T) := by
    intro x hx
    exact derivWithin_fun_add (hf.differentiableOn (by simp) x hx) (hg.differentiableOn (by simp) x hx)
  unfold timeSecond
  rw [time_jet_congr he ht,derivWithin_fun_add (h₁.differentiableOn (by simp) t ht)
    (h₂.differentiableOn (by simp) t ht)]

theorem dipoleRemainder_exterior {T C a : ℝ} (hT : 0 < T) (hC : 0 < C)
    (hη : ∀ (x : ℝ³), 4 < ‖x‖ → ∀ j : Fin 3,
      fderiv ℝ (newtonPotential density) x (EuclideanSpace.single j 1) = -C*(inverseSquare x) j)
    {q : Fin 3 → ℝ → ℝ} (hq : ∀ j, ContDiffOn ℝ ∞ (q j) (Icc 0 T))
    {Φ : ℝ³ → ℝ → ℝ} {e : ℝ → ℝ} (he : ContDiffOn ℝ ∞ e (Icc 0 T))
    {x : ℝ³} (hx : 4 < ‖x‖)
    (hΦ : EqOn (Φ x) (fun t ↦ (∑ j, (inverseSquare x) j*q j t)+a*e t) (Icc 0 T))
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    dipoleRemainder T C q Φ x t = a*timeSecond T e t := by
  have h₁ : ∀ j : Fin 3, ContDiffOn ℝ ∞ (fun t ↦ (inverseSquare x) j*q j t) (Icc 0 T) :=
    fun j ↦ contDiffOn_const.mul (hq j)
  have h₂ : ContDiffOn ℝ ∞ (fun t ↦ ∑ j, (inverseSquare x) j*q j t) (Icc 0 T) :=
    ContDiffOn.sum (fun j _ ↦ h₁ j)
  have h₃ : ContDiffOn ℝ ∞ (fun t ↦ a*e t) (Icc 0 T) := contDiffOn_const.mul he
  unfold dipoleRemainder
  rw [show timeSecond T (Φ x) t = timeSecond T (fun t ↦ (∑ j, (inverseSquare x) j*q j t)+a*e t) t from
    time_jet_congr (time_jet_congr hΦ) ht,timeSecond_add hT h₂ h₃ ht,timeSecond_const_mul hT he ht]
  rw [show timeSecond T (fun t ↦ ∑ j, (inverseSquare x) j*q j t) t =
    ∑ j, timeSecond T (fun t ↦ (inverseSquare x) j*q j t) t from
      second_time_sum hT Finset.univ (fun j _ ↦ h₁ j) ht]
  have he' (j : Fin 3) : timeSecond T (fun t ↦ (inverseSquare x) j*q j t) t =
      (inverseSquare x) j*timeSecond T (q j) t := timeSecond_const_mul hT (hq j) ht
  simp only [he',hη x hx]
  have H (j : Fin 3) : (inverseSquare x) j*timeSecond T (q j) t =
      dipoleCoeff T C q j t * (-C*(inverseSquare x) j) := by
    unfold dipoleCoeff
    field_simp [hC.ne']
  simp_rw [← H]
  ring

theorem dipoleRemainder_near {C R : ℝ} (hC : 0 < C) (hR : 1 ≤ R) (n : ℕ) :
    ∃ D ≥ 0, ∀ {T B E : ℝ} {q : Fin 3 → ℝ → ℝ} {Φ : ℝ³ → ℝ → ℝ}, 0 < T → 0 ≤ B →
      (∀ j, Bounds n (slab T) (fun z ↦ timeSecond T (q j) z.2) (fun _ ↦ B)) →
      Bounds n (ball 0 R ×ˢ Icc 0 T) (uncurry fun x t ↦ timeSecond T (Φ x) t) (fun _ ↦ E) →
      Bounds n (ball 0 R ×ˢ Icc 0 T) (uncurry (dipoleRemainder T C q Φ))
        (fun _ ↦ E+D*B) := by
  let v (j : Fin 3) : ℝ³ := EuclideanSpace.single j 1
  let K (j : Fin 3) (x : ℝ³) := fderiv ℝ (newtonPotential density) x (v j)
  have hK j : ContDiff ℝ ∞ (K j) := potential_gradient_smooth (v j)
  have hh (j : Fin 3) := PhaseKernel.compose_compact_model (H := ℝ³ × ℝ)
    isOpen_univ (isCompact_closedBall (0:ℝ³) R) (subset_univ _) (hK j).contDiffOn n
    (show 0 ≤ R by linarith)
  choose H hH h using hh
  let I : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.mul ℝ ℝ
  let D := ∑ j : Fin 3, ‖I‖*(2:ℝ)^n*C⁻¹*H j
  refine ⟨D,Finset.sum_nonneg (fun j _ ↦ by have := hH j; positivity),?_⟩
  intro T B E q Φ hT hB hq hΦ
  let S := ball (0:ℝ³) R ×ˢ Icc 0 T
  have hS : UniqueDiffOn ℝ S := isOpen_ball.uniqueDiffOn.prod (uniqueDiffOn_Icc hT)
  have hX : PhaseKernel.JetBound n S (fun z ↦ z.1) R :=
    PhaseKernel.JetBound.linear (ContinuousLinearMap.fst ℝ ℝ³ ℝ) hS
      ((ContinuousLinearMap.norm_fst_le ℝ ℝ³ ℝ).trans hR) (fun _ hz ↦ (mem_ball_zero_iff.mp hz.1).le)
  have hProd j : Bounds n S (fun z ↦ -(dipoleCoeff T C q j z.2*K j z.1))
      (fun _ ↦ (‖I‖*(2:ℝ)^n*C⁻¹*H j)*B) := by
    have hc := ((hq j).restrict_open isOpen_ball).const_smul hS C⁻¹
    have hc' := hc.mono (fun _ _ ↦ by rw [abs_of_pos (inv_pos.mpr hC)])
    have hk := Bounds.ofJetBound (h j hS hX.mapsTo_ball hX)
    refine ((hc'.bilinear I hk hS).congr (fun z hz ↦ ?_)).mono (fun _ _ ↦ by ring_nf; rfl)
    change -(dipoleCoeff T C q j z.2*K j z.1) = C⁻¹*timeSecond T (q j) z.2*K j z.1
    unfold dipoleCoeff
    ring
  have hsum (J : Finset (Fin 3)) :
      Bounds n S (fun z ↦ ∑ j ∈ J, -(dipoleCoeff T C q j z.2*K j z.1))
        (fun _ ↦ (∑ j ∈ J, ‖I‖*(2:ℝ)^n*C⁻¹*H j)*B) := by
    classical
    induction J using Finset.induction_on with
    | empty => simpa using Bounds.ofJetBound (PhaseKernel.JetBound.const (N := n) (S := S) (0:ℝ))
    | insert j J hj ih =>
      simpa only [Finset.sum_insert hj,add_mul] using (hProd j).add ih hS
  refine (hΦ.add (hsum Finset.univ) hS).congr (fun z hz ↦ ?_)
  change timeSecond T (Φ z.1) z.2 - (∑ j, dipoleCoeff T C q j z.2*K j z.1) = _
  simp only [uncurry,Finset.sum_neg_distrib,sub_eq_add_neg]

theorem dipole_far_bounds {L B C : ℝ} (hL : 0 < L) (hB : 2 ≤ B) (hC : 0 < C) (n : ℕ)
    (hη : ∀ (x : ℝ³), 4 < ‖x‖ → ∀ j : Fin 3,
      fderiv ℝ (newtonPotential density) x (EuclideanSpace.single j 1) = -C*(inverseSquare x) j) :
    ∃ D ≥ 0, ∀ {T A ε r ρ' : ℝ} {γ g : ℝ → ℝ → ℝ³} {ζ : ℝ³ → ℝ → ℝ},
      0 < T → 0 ≤ ε → A ≤ 1 → 4*B < r → 2*ρ' < r →
      CurveJets (n+1) T γ (B-1) (ε*(B-1)) → CurveJets (n+1) T g A (ε*A) →
      (∀ x, ∀ t ∈ Icc 0 T, ρ' ≤ ‖x‖ → ζ x t = 1) →
      let Φ : ℝ³ → ℝ → ℝ := fun x t ↦ ζ x t * phaseIncrement L (γ · t) (g · t) x
      let q : Fin 3 → ℝ → ℝ := fun j t ↦ moment L (γ · t) (g · t) j
      Bounds n (((fun x : ℝ³ ↦ r⁻¹ • x) ⁻¹' scaledAnnulus) ×ˢ Icc 0 T)
        (uncurry (dipoleRemainder T C q Φ)) (fun _ ↦ D*(ε*A)*(r^3)⁻¹) := by
  obtain ⟨D,hD,h⟩ := phaseModel_tail_bounds hL hB (n+1) scaledTail_smooth
    (uniform_tail_jets B (by linarith) (n+1) (A := max (5/4) B) (by positivity))
  obtain ⟨Q,_hQ,hq⟩ := moment_coordinate_bounds hL hB (n+1)
  refine ⟨3*D,by positivity,?_⟩
  intro T A ε r ρ' γ g ζ hT hε hA hr hρ' hγ hg hζ Φ q
  have hr₀ : 0 < r := by linarith
  have hr₁ : 1 ≤ r := by linarith
  have hμ : |r⁻¹| ≤ 1 := by rw [abs_of_pos (inv_pos.mpr hr₀)]; exact inv_le_one_of_one_le₀ hr₁
  have hμ' : r⁻¹ ∈ Icc 0 ((4*B)⁻¹) :=
    ⟨inv_nonneg.mpr hr₀.le,inv_anti₀ (by linarith) hr.le⟩
  let f (z : ℝ³) (t : ℝ) := phaseModel L (fun x c ↦ scaledTail (x,r⁻¹,c)) γ g (z,t)
  let W := (fun x : ℝ³ ↦ r⁻¹ • x) ⁻¹' scaledAnnulus
  have hW : IsOpen W := scaledAnnulus_open.preimage
    ((continuous_const (y := r⁻¹)).smul continuous_id)
  have hS := hW.uniqueDiffOn.prod (uniqueDiffOn_Icc hT)
  have H := h hT hε hA hμ' hγ hg
  have HQ j : ContDiffOn ℝ ∞ (q j) (Icc 0 T) :=
    (time_jet_bounds hT (hq hT hε hA hγ hg j).value).1
  have HF := (h hT hε hA hμ' hγ hg).rescale_time hT hμ scaledAnnulus_open
  have HF' := (local_time_bounds (f := fun x t ↦ f (r⁻¹ • x) t) hT hW
    HF.value.smooth HF.directional).2
  have he : EqOn (uncurry (dipoleRemainder T C q Φ))
      (fun z : ℝ³ × ℝ ↦ (r^3)⁻¹ * timeSecond T (f (r⁻¹ • z.1)) z.2)
      (W ×ˢ Icc 0 T) := by
    intro z hz
    have hu : r⁻¹ • z.1 ∈ scaledAnnulus := hz.1
    have hfar := norm_lower_of_scaledAnnulus hr₀ hu
    have hf : ContDiffOn ℝ ∞ (f (r⁻¹ • z.1)) (Icc 0 T) := H.value.smooth.comp
      (contDiff_const.prodMk contDiff_id).contDiffOn (fun _ hp ↦ ⟨hu,hp⟩)
    apply dipoleRemainder_exterior hT hC hη HQ hf (by linarith) _ hz.2
    intro t ht
    have hc₁ : ContDiff ℝ ∞ (γ · t) := contDiffOn_univ.mp
      (hγ.position.smooth.comp (contDiff_id.prodMk contDiff_const).contDiffOn (fun _ hx ↦ ⟨hx,ht⟩))
    have hc₂ : ContDiff ℝ ∞ (g · t) := contDiffOn_univ.mp
      (hg.position.smooth.comp (contDiff_id.prodMk contDiff_const).contDiffOn (fun _ hx ↦ ⟨hx,ht⟩))
    have hγ₀ s : ‖γ s t‖ ≤ B-1 := curve_value_bound hγ.position s ht
    have hg₀ s : ‖g s t‖ ≤ A := curve_value_bound hg.position s ht
    have htail σ (hσ : σ ∈ Icc (0:ℝ) 1) s (_hs : s ∈ Icc 0 L) :
        ‖r⁻¹ • (γ s t+σ • g s t)‖ < ‖r⁻¹ • z.1‖ := by
      have hb : ‖γ s t+σ • g s t‖ ≤ B := by
        apply (norm_add_le _ _).trans
        rw [norm_smul,Real.norm_of_nonneg hσ.1]
        have hg₁ := mul_le_of_le_one_left (norm_nonneg (g s t)) hσ.2
        linarith [hγ₀ s,hg₀ s]
      have hμB : r⁻¹*B ≤ (1/4:ℝ) := by
        calc
          _ ≤ (4*B)⁻¹*B := mul_le_mul_of_nonneg_right hμ'.2 (by linarith)
          _ = _ := by field_simp [show B ≠ 0 by linarith]
      rw [norm_smul,Real.norm_of_nonneg hμ'.1]
      exact ((mul_le_mul_of_nonneg_left hb hμ'.1).trans hμB).trans_lt
        ((by norm_num : (1/4:ℝ) ≤ 3/4).trans_lt hu.1)
    change ζ z.1 t * phaseIncrement L (γ · t) (g · t) z.1 = _
    rw [hζ z.1 t ht (by linarith),one_mul,increment_exterior hL hr₀ hc₁ hc₂ htail,
      ← phaseModel_tail (r⁻¹ • z.1,t) hc₁ hc₂]
    simp [q,f,PiLp.inner_apply]
  exact ((HF'.const_smul hS (r^3)⁻¹).congr he).mono (fun _ _ ↦ by
    rw [abs_of_pos (inv_pos.mpr (pow_pos hr₀ _)),mul_comm])

end GPFilament.FarPhase
