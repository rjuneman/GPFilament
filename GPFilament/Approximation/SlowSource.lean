/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.SlowSourceResidual

@[expose] public noncomputable section

open Set Function Filter MeasureTheory
open scoped ContDiff InnerProductSpace Laplacian Topology

namespace GPFilament

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

open SlowExterior FarSource FarPhase PhaseKernel

set_option maxHeartbeats 900000 in
/-- A5 (Lemma 6.3): the slow source outside the tube, in the fast time `τ = t / c`, `c = ε |log ε| / √2`. The imaginary part of the residual is bounded and square integrable, of the
size `ε²`, and its derivative in the fast time has the size `ε³`. The source of the wave is a sum of three fixed dipoles and of a part with cubic decay, both of the size `ε²`. -/
theorem slow_exterior_source : ∃ η : ℝ³ → ℝ, ContDiff ℝ ∞ η ∧ HasCompactSupport η ∧ ∀ {L ϱ ϱ' : ℝ}, 0 < L → 0 < ϱ → 0 < ϱ' → ∀ (M : ℕ → ℝ) (m : ℕ), ∃ (p : ℕ) (C : ℝ),
    ∀ {ε T G : ℝ} {γ : ℝ → ℝ → ℝ³} {ζ : ℝ³ → ℝ → ℝ}, 0 < ε → ε ≤ 1 / 2 → 0 < T → 1 ≤ G → |Real.log ε| ≤ G →
      (∀ t ∈ Icc 0 T, Periodic (γ · t) L) → IsBoundedFamily (m + 8) M (Icc 0 T) γ → ContDiffOn ℝ ∞ (uncurry ζ) (univ ×ˢ Icc 0 T) →
      (∀ k ≤ m + 8, ∀ x, ∀ t ∈ Icc 0 T, ‖iteratedFDerivWithin ℝ k (uncurry ζ) (univ ×ˢ Icc 0 T) (x, t)‖ ≤ M k) →
      (∀ x, ∀ t ∈ Icc 0 T, ζ x t ≠ 0 → ∀ s, ϱ ≤ ‖x - γ s t‖) → (∀ x, ∀ t ∈ Icc 0 T, ϱ' ≤ ‖x‖ → ζ x t = 1) →
        let c : ℝ := ε * |Real.log ε| / √2
        let H : ℝ³ → ℝ → ℝ := fun x τ ↦ ζ x (c * τ) * slowImag L T ε γ x (c * τ)
        ContDiffOn ℝ ∞ (uncurry H) (univ ×ˢ Icc 0 (T / c)) ∧
        HasSlabBound (T / c) m (C * G ^ p * ε ^ 2) H ∧ HasSobolevBound (T / c) m (C * G ^ p * ε ^ 2) H ∧
        HasSlabBound (T / c) m (C * G ^ p * ε ^ 3) (slabRate (T / c) H) ∧ HasSobolevBound (T / c) m (C * G ^ p * ε ^ 3) (slabRate (T / c) H) ∧
        ∃ (d : Fin 3 → ℝ → ℝ) (F₁ : ℝ³ → ℝ → ℝ), (∀ j, ContDiffOn ℝ ∞ (d j) (Icc 0 (T / c))) ∧ ContDiffOn ℝ ∞ (uncurry F₁) (univ ×ˢ Icc 0 (T / c)) ∧
          (∀ j, ∀ b ≤ m, ∀ τ ∈ Icc 0 (T / c), |iteratedDerivWithin b (d j) (Icc 0 (T / c)) τ| ≤ C * G ^ p * ε ^ 2) ∧ HasCubicDecay (T / c) m (C * G ^ p * ε ^ 2) F₁ ∧
          ∀ x, ∀ τ ∈ Icc 0 (T / c), ζ x (c * τ) * slowSource L T ε γ x (c * τ) = (∑ j, d j τ * fderiv ℝ (newtonPotential η) x (EuclideanSpace.single j 1)) + F₁ x τ := by
  refine ⟨density,density_smooth,density_compact,?_⟩
  intro L ϱ ϱ' hL hϱ hϱ' M m
  obtain ⟨a,ha,ha'⟩ := potential_gradient_exterior
  obtain ⟨K,hK,hK'⟩ := boundedFamily_jetBound (m+8) M (H := ℝ) (E := ℝ³)
  let B := max 2 K
  have hB : 2 ≤ B := le_max_left _ _
  have hKB : K ≤ B := le_max_right _ _
  obtain ⟨D,hD,hD'⟩ := regular_weighted hϱ hL hB ha (m+1) ha'
  obtain ⟨Q,hQ,hQ'⟩ := coefficient_bounds hL ha (by linarith : 0 ≤ B) (m+1)
  obtain ⟨E,hE,hE'⟩ := cutoffCorrection_cubic hϱ' m
  let Kζ := ∑ i ∈ Finset.range (m+8+1), |M i|
  have hKζ : 0 ≤ Kζ := Finset.sum_nonneg (fun _ _ ↦ abs_nonneg _)
  let A := max Kζ (max D Q)
  have hA : 0 ≤ A := hKζ.trans (le_max_left _ _)
  have hKA : Kζ ≤ A := le_max_left _ _
  have hDA : D ≤ A := (le_max_left _ _).trans (le_max_right _ _)
  have hQA : Q ≤ A := (le_max_right _ _).trans (le_max_right _ _)
  let N := A+3*((2:ℝ)^(m+1)*A*A)
  let H₀ := (2:ℝ)^(m+1)*A*N
  let F₀ := (2:ℝ)^m*A*(N+3*((2:ℝ)^m*A*N))+E*(A+1)*A
  let U := √(∫ x, quadraticWeight x^2)
  have hU₀ : 0 ≤ ∫ x, quadraticWeight x^2 := integral_nonneg (fun _ ↦ sq_nonneg _)
  have hU : 0 ≤ U := Real.sqrt_nonneg _
  have hU₂ : (∫ x, quadraticWeight x^2) ≤ U^2 := (Real.sq_sqrt hU₀).ge
  have hH₀ : 0 ≤ H₀ := by dsimp [H₀,N]; positivity
  have hF₀ : 0 ≤ F₀ := by dsimp [F₀,N]; positivity
  let C := H₀+H₀*U+F₀+A
  have hC₀ : H₀ ≤ C := by dsimp [C]; linarith [mul_nonneg hH₀ hU]
  have hC₁ : H₀*U ≤ C := by dsimp [C]; linarith
  have hC₂ : F₀ ≤ C := by dsimp [C]; linarith [mul_nonneg hH₀ hU]
  have hC₃ : A ≤ C := by dsimp [C]; linarith [mul_nonneg hH₀ hU]
  refine ⟨2,C,?_⟩
  intro ε T G γ ζ hε hε' hT hG hlog hp hγ hζ hζb hsep hcut c H
  let ℓ := |Real.log ε|
  have hℓ : 0 ≤ ℓ := abs_nonneg _
  have hG₀ : 0 ≤ G := by linarith
  have hG₂ : G ≤ G^2 := by rw [pow_two]; exact le_mul_of_one_le_right hG₀ hG
  have ⟨hc,hc'⟩ := fast_factor hε hε'
  have hcG : c ≤ ε*G := by
    change ε*ℓ/√2 ≤ ε*G
    have Hs : (1:ℝ) ≤ √2 := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
    calc
      _ ≤ ε*ℓ := div_le_self (mul_nonneg hε.le hℓ) Hs
      _ ≤ _ := mul_le_mul_of_nonneg_left hlog hε.le
  let v := timeRate T γ
  have hγ₀ := (hK' hγ).mono hKB
  have hγ₁ : JetBound (m+2) (univ ×ˢ Icc 0 T) (uncurry γ) B := hγ₀.of_le_order (by omega)
  have hv : JetBound (m+1) (univ ×ˢ Icc 0 T) (uncurry v) B := by
    have H₁ := (Bounds.ofJetBound hγ₁).dir (uniqueDiffOn_univ.prod (uniqueDiffOn_Icc hT))
      ((0,1):ℝ × ℝ)
    have H₂ := H₁.congr (g := uncurry v) (fun z hz ↦ time_slice hT hγ.smooth hz.2 z.1)
    exact ⟨by linarith,H₂.smooth,by simpa only [Prod.norm_def,norm_zero,norm_one,max_eq_right zero_le_one,
      one_mul] using H₂.bound⟩
  let V := regularV ϱ L γ
  let P := regularP ϱ L γ v
  let R := regularR ϱ L a γ v
  let q := coefficient L a γ v
  have hζ₀ : Bounded T (m+1) A ζ := by
    refine ⟨hζ,hA,fun k hk x t ht ↦ ?_⟩
    rw [Pi.one_apply,mul_one]
    have hmem : k ∈ Finset.range (m+8+1) := Finset.mem_range.mpr (by omega)
    exact (((hζb k (by omega) x t ht).trans (le_abs_self _)).trans
      (Finset.single_le_sum (f := fun i ↦ |M i|) (fun i _ ↦ abs_nonneg _) hmem)).trans hKA
  obtain ⟨hV,hP,hR⟩ := hD' (T := T) (γ := γ) (v := v) hT hγ₁ hv hp
  have hV' : Bounds (m+1) (FarPhase.slab T) (uncurry V) (fun z ↦ A*Wave.weight z.1) :=
    ⟨hV.smooth,fun k hk z hz ↦ (hV.bound k hk z hz).trans
      (mul_le_mul_of_nonneg_right hDA (Wave.weight_nonneg z.1))⟩
  have hP' : Weighted T (m+1) A quadraticWeight P :=
    ⟨hP.1,hA,fun k hk x t ht ↦ (hP.2.2 k hk x t ht).trans
      (mul_le_mul_of_nonneg_right hDA (quadratic_pos x).le)⟩
  have hR' : Cubic T (m+1) A R :=
    ⟨hR.1,hA,fun k hk x t ht ↦ (hR.2.2 k hk x t ht).trans
      (mul_le_mul_of_nonneg_right hDA (Wave.weight_nonneg x))⟩
  have hq (j : Fin 3) : Bounds (m+1) (FarPhase.slab T) (fun z ↦ q j z.2) (fun _ ↦ A) :=
    (hQ' (T := T) (γ := γ) (v := v) hT hγ₁ hv j).mono (C := fun _ ↦ A) (fun _ _ ↦ hQA)
  have hqS (j : Fin 3) : ContDiffOn ℝ ∞ (q j) (Icc 0 T) :=
    (time_jet_bounds (f := q j) hT (hq j)).1
  let dq (j : Fin 3) (t : ℝ) := (ℓ^2/2)*derivWithin (q j) (Icc 0 T) t
  have hdq (j : Fin 3) : Bounds m (FarPhase.slab T) (fun z ↦ dq j z.2) (fun _ ↦ A*G^2) := by
    have J := (coefficient_rate_bounds hT hq j).const_smul
      (uniqueDiffOn_univ.prod (uniqueDiffOn_Icc hT)) (ℓ^2/2)
    refine J.mono (fun _ _ ↦ ?_)
    rw [abs_of_nonneg (by positivity : 0 ≤ ℓ^2/2),mul_comm]
    apply mul_le_mul_of_nonneg_left _ hA
    exact (div_le_self (sq_nonneg ℓ) (by norm_num)).trans (pow_le_pow_left₀ hℓ hlog _)
  obtain ⟨HH,HF⟩ := normalized_bounds hT hA hG hℓ hlog hV' hP' hR' hζ₀
  let HH₀ := ζ * regularH ℓ V P
  have HH₁ : Weighted T (m+1) (H₀*G) quadraticWeight HH₀ := HH
  have heH : ∀ x τ, τ ∈ Icc 0 (T/c) → H x τ = ε^2*HH₀ x (c*τ) := by
    intro x τ hτ
    have ht := physical_mem hc hτ
    change ζ x (c*τ)*slowImag L T ε γ x (c*τ) =
      ε^2*(ζ x (c*τ)*regularH ℓ V P x (c*τ))
    by_cases h : ζ x (c*τ) = 0
    · rw [h,zero_mul,zero_mul,mul_zero]
    · rw [regularImag_eq hϱ γ (hsep x _ ht h)]
      ring
  obtain ⟨hHraw,hHrraw⟩ := weighted_scaled_fast hT hc hc' (sq_nonneg ε)
    (fun x ↦ (quadratic_pos x).le) HH₁ heH
  have hH : Weighted (T/c) (m+1) (H₀*G*ε^2) quadraticWeight H :=
    hHraw.mono le_rfl (by rw [mul_comm]) (fun x ↦ (quadratic_pos x).le)
  have hHr : Weighted (T/c) m (H₀*G^2*ε^3) quadraticWeight (slabRate (T/c) H) := by
    refine hHrraw.mono le_rfl ?_ (fun x ↦ (quadratic_pos x).le)
    calc
      _ ≤ (ε^2*(ε*G))*(H₀*G) := by gcongr
      _ = _ := by ring
  have hB₀ : Bounded (T/c) m (C*G^2*ε^2) H :=
    (hH.weight_mono quadratic_le_one).mono (Nat.le_succ _) (by gcongr) (fun _ ↦ zero_le_one)
  have hB₁ : Bounded (T/c) m (C*G^2*ε^3) (slabRate (T/c) H) :=
    (hHr.weight_mono quadratic_le_one).mono le_rfl (by gcongr) (fun _ ↦ zero_le_one)
  have hS₀' : HasSobolevBound (T/c) m (C*G^2*ε^2) H := by
    have J := square_of_weighted quadratic_integrable hU hU₂ hH
    apply (J.mono (Nat.le_succ _) ?_).sobolevBound (div_pos hT hc)
    calc
      _ = (H₀*U)*G*ε^2 := by ring
      _ ≤ _ := by gcongr
  have hS₁' : HasSobolevBound (T/c) m (C*G^2*ε^3) (slabRate (T/c) H) := by
    have J := square_of_weighted quadratic_integrable hU hU₂ hHr
    apply (J.mono le_rfl ?_).sobolevBound (div_pos hT hc)
    calc
      _ = (H₀*U)*G^2*ε^3 := by ring
      _ ≤ _ := by gcongr
  let F := ζ * coreR T ℓ V P R + cutoffCorrection ζ dq
  have Htr := weighted_mul hT (hζ₀.mono (Nat.le_succ _) le_rfl (fun _ ↦ zero_le_one)) HF
    (fun _ ↦ zero_le_one) Wave.weight_nonneg
  have HF₀ : Cubic T m (F₀*G^2) F := by
    have J := weighted_add hT (Htr.weight_mono (fun x ↦ by simp))
      (hE' hT hA (by positivity) (hζ₀.mono (Nat.le_succ _) le_rfl (fun _ ↦ zero_le_one)) hdq hcut)
    exact J.mono le_rfl (by dsimp [F₀,N]; ring_nf; rfl) Wave.weight_nonneg
  let F₁ := (ε^2:ℝ) • fastTime c F
  have HF₁ : Cubic (T/c) m (C*G^2*ε^2) F₁ := by
    refine (weighted_scale (div_pos hT hc) (ε^2) (weighted_time hT hc hc' HF₀)).mono le_rfl ?_ Wave.weight_nonneg
    rw [abs_of_nonneg (sq_nonneg ε)]
    calc
      _ = F₀*G^2*ε^2 := by ring
      _ ≤ _ := by gcongr
  let d (j : Fin 3) (τ : ℝ) := ε^2*dq j (c*τ)
  have hd j : ContDiffOn ℝ ∞ (d j) (Icc 0 (T/c)) ∧
      ∀ b ≤ m, ∀ τ ∈ Icc 0 (T/c), |iteratedDerivWithin b (d j) (Icc 0 (T/c)) τ| ≤ C*G^2*ε^2 := by
    have J : Bounded T m (A*G^2) (fun _ t ↦ dq j t) :=
      ⟨(hdq j).smooth,by positivity,fun k hk x t ht ↦ by
        rw [Pi.one_apply,mul_one]
        change ‖iteratedFDerivWithin ℝ k (fun z : ℝ³ × ℝ ↦ dq j z.2) (FarPhase.slab T) (x,t)‖ ≤ _
        exact (hdq j).bound k hk (x,t) ⟨mem_univ _,ht⟩⟩
    have J' := weighted_scale (div_pos hT hc) (ε^2) (weighted_time hT hc hc' J)
    have JD : Bounds m (FarPhase.slab (T/c)) (fun z ↦ d j z.2) (fun _ ↦ C*G^2*ε^2) := by
      refine ⟨J'.1,fun k hk z hz ↦ ((J'.slabBound).2 k hk z.1 z.2 hz.2).trans ?_⟩
      rw [abs_of_nonneg (sq_nonneg ε)]
      calc
        _ = A*G^2*ε^2 := by ring
        _ ≤ _ := by gcongr
    exact time_jet_bounds (div_pos hT hc) JD
  refine ⟨hH.1,hB₀.slabBound,hS₀',hB₁.slabBound,hS₁',d,F₁,fun j ↦ (hd j).1,HF₁.1,
    fun j ↦ (hd j).2,HF₁.2.2,?_⟩
  intro x τ hτ
  have ht := physical_mem hc hτ
  have hrH : Smooth T (regularH ℓ V R) := (contDiffOn_const.mul hR.1).add
    (normField_cubic hT hA hV').1
  have he : P = R+dipoleSum q := by funext x t; unfold P R q regularR dipoleSum; simp
  rw [cutoff_source_eq hϱ hT hε hζ hsep x (c*τ) ht]
  have J := normalized_split hT hqS hrH he (ζ := ζ) x ht
  change ε^2 * (ζ x (c*τ)*regularF T ℓ V P x (c*τ)) =
    (∑ j, (ε^2*dq j (c*τ))*dipole j x)+ε^2*F x (c*τ)
  rw [J,mul_add]
  simp only [dipoleSum,Finset.mul_sum,mul_assoc,dq,F,c]

end GPFilament
