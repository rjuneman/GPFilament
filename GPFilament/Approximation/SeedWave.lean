/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.SeedWaveExterior
public import GPFilament.Approximation.CycleWaveBounds

/-! # The first wave of the approximation -/

@[expose] public noncomputable section

open Set Filter Function MeasureTheory
open scoped ContDiff Topology InnerProductSpace Laplacian

namespace GPFilament

open CycleWave
open FarSource (Field Smooth slab jet)

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

private theorem sobolev_zero {T B : ℝ} {N : ℕ} (hB : 0 ≤ B) : HasSobolevBound T N B 0 := by
  refine ⟨hB,fun k _ t _ ↦ ?_⟩
  have H (x : ℝ³) : jet T 0 k x t = 0 := by
    change ‖iteratedFDerivWithin ℝ k (fun _ : ℝ³ × ℝ ↦ (0:ℝ)) (slab T) (x,t)‖ = 0
    by_cases hk : k = 0
    · subst k
      simp
    · rw [iteratedFDerivWithin_const_of_ne hk,Pi.zero_apply,norm_zero]
  change Integrable (fun x ↦ jet T 0 k x t ^ 2) ∧ (∫ x, jet T 0 k x t ^ 2) ≤ B^2
  simpa [H] using (sq_nonneg B)

set_option maxHeartbeats 1300000 in
/-- A6, A7: the first wave. Outside the tube the field is the phase of the slow curve `Γ`. The source has the size `ε²`, so the wave has the size `ε^(3/2)`. -/
theorem seed_wave {L m₀ : ℝ} (hL : 0 < L) (hm : 0 < m₀) (M : ℕ → ℝ) : ∃ d > 0, ∀ ϱ : ℝ, 0 < ϱ → ϱ ≤ d → ∀ m : ℕ, ∃ (n p : ℕ) (C : ℝ),
    ∀ {ε T G : ℝ} {lam : ℝ → ℝ} {Γ f₁ f₂ : ℝ → ℝ → ℝ³} {χ : ℝ³ → ℝ → ℝ} {U : ℝ³ → ℝ → ℂ},
      0 < ε → ε ≤ 1 / 2 → 0 < T → 1 ≤ G → |Real.log ε| ≤ G → ε * (1 + T) ≤ G → Real.log (2 + T) ≤ G →
      let c : ℝ := ε * |Real.log ε| / √2
      let γ : ℝ → ℝ → ℝ³ := fun s τ ↦ Γ s (c * τ)
      IsTubeFamily L (n + 3) M m₀ (Icc 0 (c * T)) lam Γ f₁ f₂ →
      ContDiffOn ℝ ∞ (uncurry U) (univ ×ˢ Icc 0 (c * T)) → ContDiffOn ℝ ∞ (uncurry χ) (univ ×ˢ Icc 0 (c * T)) →
      (∀ x, ∀ t ∈ Icc 0 (c * T), U x t = 0 → ∀ᶠ q in 𝓝[univ ×ˢ Icc 0 (c * T)] (x, t), uncurry χ q = 1) →
      IsExteriorField L T c (2 / 3 * ϱ) Γ γ 0 0 χ U →
      let H₁ : ℝ³ → ℝ → ℝ := fun x τ ↦ (cutResidual ε (c * T) χ U x (c * τ)).re
      let H₂ : ℝ³ → ℝ → ℝ := fun x τ ↦ (cutResidual ε (c * T) χ U x (c * τ)).im
      let F : ℝ³ → ℝ → ℝ := fun x τ ↦ cutSource ε (c * T) χ U x (c * τ)
      (∀ k ≤ n, ∀ x, ∀ τ ∈ Icc 0 T, (∃ s, ‖x - γ s τ‖ ≤ ϱ) → ‖iteratedFDerivWithin ℝ k (uncurry F) (univ ×ˢ Icc 0 T) (x, τ)‖ ≤ ε ^ 2 * G ∧
        ‖iteratedFDerivWithin ℝ k (uncurry H₂) (univ ×ˢ Icc 0 T) (x, τ)‖ ≤ ε ^ 2 * G ∧ ‖iteratedFDerivWithin ℝ k (uncurry (slabRate T H₂)) (univ ×ˢ Icc 0 T) (x, τ)‖ ≤ ε ^ 3 * G) →
      let a : ℝ³ → ℝ → ℝ := kirchhoff F
      let b : ℝ³ → ℝ → ℝ := fun x τ ↦ (H₂ x τ + √2 * ε * slabRate T a x τ) / 2
      IsOuterWave ε T m (C * G ^ p * (ε * √ε)) (C * G ^ p * ε ^ 2) (C * G ^ p * (ε ^ 2 * √ε)) F H₂ a b ∧
        ContDiffOn ℝ ∞ (uncurry H₂) (univ ×ˢ Icc 0 T) ∧ IsExteriorWave L T ε (3 / 4 * ϱ) Γ γ 0 0 H₁ H₂ a := by
  obtain ⟨d,hd,hCut⟩ := moving_cutoffs hL hm M
  obtain ⟨η,hη,hηc,hSlow⟩ := slow_exterior_source
  refine ⟨d,hd,?_⟩
  intro ϱ hϱ hϱd m
  let R := cycleBall M ϱ
  obtain ⟨N,pW,CW,hNext⟩ := next_wave hη hηc R m
  obtain ⟨K,hK,hCut'⟩ := hCut ϱ hϱ hϱd (N+8)
  let M' (k : ℕ) := max (M k) K
  obtain ⟨pS,CS,hSlow'⟩ := hSlow hL (half_pos hϱ) (cycleBall_pos M hϱ) M' N
  let n := N+9
  let q := max pS 1
  let p := pW+q
  let D := max |CS| 1
  let W := |CW| * K^pW * D
  let C := 1+2*W
  have hK₀ : 0 ≤ K := zero_le_one.trans hK
  have hD₁ : 1 ≤ D := le_max_right _ _
  have hD₀ : 0 ≤ D := zero_le_one.trans hD₁
  have hW₀ : 0 ≤ W := by dsimp [W]; positivity
  have hWC : W ≤ C := by dsimp [C]; linarith
  have hWC₂ : 2*W ≤ C := by dsimp [C]; linarith
  refine ⟨n,p,C,?_⟩
  intro ε T G lam Γ f₁ f₂ χ U hε hε₂ hT hG hlog hlen hlogT c γ hΓ hU hχ hz hE H₁ H₂ F hNear a b
  have hε₁ : ε < 1 := by linarith
  have hε₁' : ε ≤ 1 := hε₁.le
  have hc : 0 < c := FarResidual.scale_pos hε hε₁
  have hc₁ : c ≤ 1 := scale_le_one hε hε₁
  have hTd := mul_pos hc hT
  have hG₀ : 0 ≤ G := zero_le_one.trans hG
  let J := K*G
  have hGJ : G ≤ J := le_mul_of_one_le_left hG₀ hK
  have hJ : 1 ≤ J := hG.trans hGJ
  let S := D*G^q
  have hGS : G ≤ S := by
    have H : G^1 ≤ G^q := pow_le_pow_right₀ hG (le_max_right pS 1)
    rw [pow_one] at H
    exact H.trans (le_mul_of_one_le_left (pow_nonneg hG₀ _) hD₁)
  have hSS : CS*G^pS ≤ S := mul_le_mul ((le_abs_self CS).trans (le_max_left _ _))
    (pow_le_pow_right₀ hG (le_max_left pS 1)) (pow_nonneg hG₀ _) hD₀
  have hS₀ : 0 ≤ S := hG₀.trans hGS
  let A := ε*S
  let B₀ := ε^2*S
  let B₁ := ε^3*S
  have hA : 0 ≤ A := mul_nonneg hε.le hS₀
  have hB₀ : 0 ≤ B₀ := by dsimp [B₀]; positivity
  have hB₁ : 0 ≤ B₁ := by dsimp [B₁]; positivity
  obtain ⟨χ₁,_,hCutF⟩ := hCut' hc hc₁ hT hΓ
  have hΓ₁ : IsTubeFamily L ((N+8+1)+3) M m₀ (Icc 0 (1*(c*T))) lam Γ f₁ f₂ := by
    simpa only [one_mul] using hΓ
  obtain ⟨_,ζ,hCutS⟩ := hCut' (c := 1) (T := c*T) zero_lt_one le_rfl hTd hΓ₁
  have hpΓ (t : ℝ) (ht : t ∈ Icc 0 (c*T)) := (hΓ.periodic t ht).1
  have hΓM : IsBoundedFamily (N+8) M' (Icc 0 (c*T)) Γ :=
    family_mono hΓ.curve (by dsimp [n]; omega) (fun k _ ↦ le_max_left _ _)
  have hzM (k : ℕ) (hk : k ≤ N+8) (x : ℝ³) (t : ℝ) (ht : t ∈ Icc 0 (c*T)) :
      jet (c*T) ζ k x t ≤ M' k :=
    (hCutS.far_bound.2 k hk x t ht).trans (le_max_right _ _)
  have hsep (x : ℝ³) (t : ℝ) (ht : t ∈ Icc 0 (c*T)) (hx : ζ x t ≠ 0) (s : ℝ) :
      ϱ/2 ≤ ‖x - Γ s t‖ := by
    have H := hCutS.far_zero x t ht hx s
    rw [one_mul] at H
    linarith
  have hSlowResult := hSlow' (T := c*T) (γ := Γ) (ζ := ζ) hε hε₂ hTd hG hlog hpΓ hΓM
    hCutS.far_smooth hzM hsep hCutS.far_ball
  dsimp only at hSlowResult
  have htScale : c*T/(ε*|Real.log ε|/√2) = T := mul_div_cancel_time hc T
  rw [htScale] at hSlowResult
  let H' (x : ℝ³) (τ : ℝ) := ζ x (c*τ)*slowImag L (c*T) ε Γ x (c*τ)
  obtain ⟨hHs,hHsb,hHss,hHrb,hHrs,coeff,F₁,hcoeff,hF₁,hcoeffb,hF₁b,hSplit⟩ := hSlowResult
  obtain ⟨_,hH₂,hF⟩ := cut_fields_smooth hε hT hc hU hχ hz
  have hχ₁b := slab_mono hCutF.near_bound (show N ≤ N+8 by omega) (le_mul_of_one_le_right hK₀ hG)
  have hF₂b : HasSobolevBound T N (ε^2*A) 0 := sobolev_zero (by positivity)
  have hNear' (k : ℕ) (hk : k ≤ N) (x : ℝ³) (τ : ℝ) (ht : τ ∈ Icc 0 T)
      (hx : (x,τ) ∈ tsupport (uncurry χ₁)) :
      jet T F k x τ ≤ ε*A ∧ jet T H₂ k x τ ≤ B₀ ∧ jet T (slabRate T H₂) k x τ ≤ B₁ := by
    have h := hNear k (by dsimp [n]; omega) x τ ht (hCutF.support x τ ht hx).2
    have h₀ := mul_le_mul_of_nonneg_left hGS (sq_nonneg ε)
    have h₁ := mul_le_mul_of_nonneg_left hGS (pow_nonneg hε.le 3)
    refine ⟨h.1.trans (h₀.trans_eq ?_),h.2.1.trans h₀,h.2.2.trans h₁⟩
    dsimp [A]
    ring
  have hExt (x : ℝ³) (τ : ℝ) (ht : τ ∈ Icc 0 T) (hx : χ₁ x τ ≠ 1) :
      F x τ = F₁ x τ + (∑ j, coeff j τ * fderiv ℝ (newtonPotential η) x (EuclideanSpace.single j 1)) + (0:Field) x τ ∧
        H₂ x τ = H' x τ := by
    have he := hCutF.near_one x τ ht hx
    have ht' := FarResidual.mul_mem hc ht
    have hz' : ζ x (c*τ) = 1 := by
      apply hCutS.far_one x (c*τ) ht'
      intro s
      rw [one_mul]
      linarith [he s]
    obtain ⟨hI,hSource⟩ := SeedWave.slow_cut_agrees hL hc hT (by positivity : 0 < 2/3*ϱ)
      hΓ.curve.smooth hpΓ hE x (c*τ) ht' (fun s ↦ (by linarith : 2/3*ϱ < 7/8*ϱ).trans (he s))
    constructor
    · have h := hSplit x τ ht
      change ζ x (c*τ) * slowSource L (c*T) ε Γ x (c*τ) = _ at h
      rw [hz',one_mul] at h
      change cutSource ε (c*T) χ U x (c*τ) = _
      rw [hSource,h]
      simp only [Pi.zero_apply,add_zero]
      exact add_comm _ _
    · change _ = ζ x (c*τ)*slowImag L (c*T) ε Γ x (c*τ)
      rw [hz',one_mul]
      exact hI
  have hS₂ : CS*G^pS*ε^2 ≤ B₀ := by
    dsimp only [B₀]
    rw [mul_comm (ε^2) S]
    exact mul_le_mul_of_nonneg_right hSS (sq_nonneg ε)
  have hS₃ : CS*G^pS*ε^3 ≤ B₁ := by
    dsimp only [B₁]
    rw [mul_comm (ε^3) S]
    exact mul_le_mul_of_nonneg_right hSS (pow_nonneg hε.le 3)
  have hBA : B₀ = ε*A := by dsimp [B₀,A]; ring
  have hsm : ∀ f ∈ ({χ₁,F,F₁,0,H₂,H'} : Set Field), Smooth T f := by
    intro f hf
    simp only [mem_insert_iff,mem_singleton_iff] at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl|rfl
    exacts [hCutF.near_smooth,hF,hF₁,contDiffOn_const,hH₂,hHs]
  obtain ⟨ha,hb,hzero,hsolve,hAVal,hAD,hAt,hAtS,hBb,hBbS,hBbt,hBbtS⟩ :=
    hNext (G := J) (A := A) (h := B₀) (h' := B₁) hε hε₁' hT hJ (hlen.trans hGJ) (hlogT.trans hGJ)
      hA hB₀ hB₁ hsm hcoeff hχ₁b (fun x t ht hx ↦ (hCutF.support x t ht hx).1) hNear' hExt
      (cubic_mono hF₁b le_rfl (hS₂.trans_eq hBA))
      (fun j k hk t ht ↦ (hcoeffb j k hk t ht).trans (hS₂.trans_eq hBA))
      hF₂b (slab_mono hHsb le_rfl hS₂) (sobolev_mono hHss le_rfl hS₂)
      (slab_mono hHrb le_rfl hS₃) (sobolev_mono hHrs le_rfl hS₃)
  have hConst (u : ℝ) (hu : 0 ≤ u) : CW*J^pW*(S*u) ≤ W*G^p*u := by
    calc
      _ ≤ |CW| * J^pW*(S*u) := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_abs_self _) (pow_nonneg (hG₀.trans hGJ) _)) (mul_nonneg hS₀ hu)
      _ = _ := by simp only [J,S,W,p,mul_pow,pow_add]; ring
  have hPhase : CW*J^pW*(√ε*A) ≤ C*G^p*(ε*√ε) := by
    calc
      _ = CW*J^pW*(S*(ε*√ε)) := by dsimp [A]; ring
      _ ≤ W*G^p*(ε*√ε) := hConst _ (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hWC (pow_nonneg hG₀ _)) (by positivity)
  have hroot₁ : √ε ≤ 1 := Real.sqrt_le_one.mpr hε₁'
  have hrootε : ε ≤ √ε := (Real.le_sqrt hε.le hε.le).mpr (by nlinarith)
  have hε₃ : ε^3 ≤ ε^2*√ε := by
    rw [pow_succ]
    exact mul_le_mul_of_nonneg_left hrootε (sq_nonneg ε)
  have hAmp : CW*J^pW*(B₀+ε*(√ε*A)) ≤ C*G^p*ε^2 := by
    have H := mul_le_of_le_one_right (sq_nonneg ε) hroot₁
    calc
      _ = CW*J^pW*(S*(ε^2+ε^2*√ε)) := by dsimp [A,B₀]; ring
      _ ≤ W*G^p*(ε^2+ε^2*√ε) := hConst _ (by positivity)
      _ ≤ W*G^p*(2*ε^2) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = (2*W)*G^p*ε^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hWC₂ (pow_nonneg hG₀ _)) (sq_nonneg ε)
  have hAmpRate : CW*J^pW*(B₁+ε*(√ε*A)) ≤ C*G^p*(ε^2*√ε) := by
    calc
      _ = CW*J^pW*(S*(ε^3+ε^2*√ε)) := by dsimp [A,B₁]; ring
      _ ≤ W*G^p*(ε^3+ε^2*√ε) := hConst _ (by positivity)
      _ ≤ W*G^p*(2*(ε^2*√ε)) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = (2*W)*G^p*(ε^2*√ε) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hWC₂ (pow_nonneg hG₀ _)) (by positivity)
  refine ⟨⟨⟨ha,hb⟩,hzero,hsolve,(fun _ _ _ ↦ rfl),
    slab_mono hAVal le_rfl hPhase,
    (fun j ↦ ⟨slab_mono (hAD j).1 le_rfl hPhase,sobolev_mono (hAD j).2 le_rfl hPhase⟩),
    ⟨slab_mono hAt le_rfl hPhase,sobolev_mono hAtS le_rfl hPhase⟩,
    ⟨slab_mono hBb le_rfl hAmp,sobolev_mono hBbS le_rfl hAmp⟩,
    ⟨slab_mono hBbt le_rfl hAmpRate,sobolev_mono hBbtS le_rfl hAmpRate⟩⟩,hH₂,?_⟩
  have hγ : ContDiffOn ℝ ∞ (uncurry γ) (Set.univ ×ˢ Icc 0 T) := by
    let P (p : ℝ × ℝ) := (p.1,c*p.2)
    have hP : ContDiff ℝ ∞ P := contDiff_fst.prodMk (contDiff_const.mul contDiff_snd)
    exact hΓ.curve.smooth.comp hP.contDiffOn (fun p hp ↦ ⟨mem_univ _,FarResidual.mul_mem hc hp.2⟩)
  have hav (x : ℝ³) (τ : ℝ) (_ : τ ∈ Icc 0 T) (h : Exterior Γ c (3/4*ϱ) x τ) (s : ℝ) :
      x ≠ γ s τ := sub_ne_zero.mp (norm_pos_iff.mp ((by positivity : 0 < 3/4*ϱ).trans_le (h s)))
  exact exterior_wave_of_cut hL hε hε₁ hT (r := 2/3*ϱ) (r' := 3/4*ϱ) (by linarith)
    (Γ := Γ) (γ := γ) (α := 0) (β := 0) (χ := χ) (a := a) (U := U)
    hΓ.curve.smooth hpΓ hγ (fun τ ht ↦ hpΓ _ (FarResidual.mul_mem hc ht)) hav
    contDiffOn_const contDiffOn_const hU hχ hz hE hsolve

end GPFilament

end
