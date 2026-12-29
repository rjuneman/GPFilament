/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.FarPhaseIncrement
public import GPFilament.Approximation.FarPhaseExterior
public import GPFilament.Approximation.FarPhaseUniform
public import GPFilament.Approximation.FarPhaseDensity
public import GPFilament.Approximation.FarPhaseModel
public import GPFilament.Approximation.FarPhaseDipoleBounds

@[expose] public noncomputable section

open Set Metric Function
open scoped ContDiff

namespace GPFilament

open FarPhase PhaseKernel

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

set_option maxHeartbeats 1500000 in
/-- A7, the far field (Lemma 6.4): the gradient of the phase of the curve has cubic decay. Under a displacement `g` of the size `A` the gradient of the change of the phase has cubic decay with
the size `A`, its time derivative has quadratic decay with the size `ε A`, and the second time derivative is a sum of three fixed dipoles, with coefficients of the size `ε A`, and of a part with cubic
decay. -/
theorem far_phase : ∃ η : ℝ³ → ℝ, ContDiff ℝ ∞ η ∧ HasCompactSupport η ∧ ∀ {L ϱ ϱ' : ℝ}, 0 < L → 0 < ϱ → 0 < ϱ' → ∀ (M : ℕ → ℝ) (m : ℕ), ∃ (p : ℕ) (C : ℝ),
    ∀ {ε T G A : ℝ} {γ g : ℝ → ℝ → ℝ³} {ζ : ℝ³ → ℝ → ℝ}, 0 < ε → 0 < T → 1 ≤ G → 0 ≤ A → ε * G ≤ 1 → A * G ≤ 1 →
      (∀ t ∈ Icc 0 T, Periodic (γ · t) L ∧ Periodic (g · t) L) → IsBoundedFamily (m + 6) M (Icc 0 T) γ → IsBoundedFamily (m + 6) (fun _ ↦ A * G) (Icc 0 T) g →
      IsBoundedFamily (m + 6) (fun _ ↦ ε * G) (Icc 0 T) (fun s ↦ derivWithin (γ s) (Icc 0 T)) → IsBoundedFamily (m + 6) (fun _ ↦ ε * A * G) (Icc 0 T) (fun s ↦ derivWithin (g s) (Icc 0 T)) →
      ContDiffOn ℝ ∞ (uncurry ζ) (univ ×ˢ Icc 0 T) →
      (∀ k ≤ m + 6, ∀ x, ∀ t ∈ Icc 0 T, ‖iteratedFDerivWithin ℝ k (uncurry ζ) (univ ×ˢ Icc 0 T) (x, t)‖ ≤ G ∧
        ‖iteratedFDerivWithin ℝ k (uncurry fun x ↦ derivWithin (ζ x) (Icc 0 T)) (univ ×ˢ Icc 0 T) (x, t)‖ ≤ ε * G) →
      (∀ x, ∀ t ∈ Icc 0 T, ζ x t ≠ 0 → ∀ s, ∀ σ ∈ Icc (0 : ℝ) 1, ϱ ≤ ‖x - (γ s t + σ • g s t)‖) → (∀ x, ∀ t ∈ Icc 0 T, ϱ' ≤ ‖x‖ → ζ x t = 1) →
        let V : ℝ³ → ℝ → ℝ³ := fun x t ↦ ζ x t • loopBiotSavart L (γ · t) x
        let Φ : ℝ³ → ℝ → ℝ := fun x t ↦ ζ x t * phaseIncrement L (γ · t) (g · t) x
        ContDiffOn ℝ ∞ (uncurry V) (univ ×ˢ Icc 0 T) ∧ ContDiffOn ℝ ∞ (uncurry Φ) (univ ×ˢ Icc 0 T) ∧
        (∀ j, HasCubicDecay T (m + 4) (C * G ^ p) fun x t ↦ V x t j) ∧
        (∀ j : Fin 3, HasCubicDecay T (m + 4) (C * G ^ p * A) fun x t ↦ fderiv ℝ (Φ · t) x (EuclideanSpace.single j 1)) ∧
        (∀ k ≤ m + 4, ∀ x, ∀ t ∈ Icc 0 T, ‖iteratedFDerivWithin ℝ k (uncurry fun x ↦ derivWithin (Φ x) (Icc 0 T)) (univ ×ˢ Icc 0 T) (x, t)‖ ≤ C * G ^ p * (ε * A) * (1 + ‖x‖ ^ 2)⁻¹) ∧
        ∃ (c : Fin 3 → ℝ → ℝ) (R : ℝ³ → ℝ → ℝ), (∀ j, ContDiffOn ℝ ∞ (c j) (Icc 0 T)) ∧ ContDiffOn ℝ ∞ (uncurry R) (univ ×ˢ Icc 0 T) ∧
          (∀ j, ∀ b ≤ m + 1, ∀ t ∈ Icc 0 T, |iteratedDerivWithin b (c j) (Icc 0 T) t| ≤ C * G ^ p * (ε * A)) ∧
          (∀ x, ∀ t ∈ Icc 0 T, derivWithin (derivWithin (Φ x) (Icc 0 T)) (Icc 0 T) t = (∑ j, c j t * fderiv ℝ (newtonPotential η) x (EuclideanSpace.single j 1)) + R x t) ∧
          HasCubicDecay T m (C * G ^ p * (ε * A)) R := by
  refine ⟨density,density_smooth,density_compact,?_⟩
  intro L ϱ ϱ' hL hϱ hϱ' M m
  obtain ⟨K,hK,hK'⟩ := boundedFamily_jetBound (m+6) M (H := ℝ) (E := ℝ³)
  obtain ⟨a,ha,ha'⟩ := potential_gradient_exterior
  let B := max 2 (K+1)
  have hB : 2 ≤ B := le_max_left _ _
  have hKB : K ≤ B-1 := by linarith [le_max_right 2 (K+1)]
  let R := max (4*B) (2*ϱ')
  have hR : 1 ≤ R := by linarith [le_max_left (4*B) (2*ϱ')]
  let W := ball (0:ℝ³) (R+1)
  have hW : IsOpen W := isOpen_ball
  obtain ⟨C₀,hC₀,hnearV⟩ := biot_cutoff_near hL hϱ (by linarith : 1 ≤ R+1)
    (by linarith : 0 ≤ B) (m+4)
  obtain ⟨C₁,hC₁,hfarV⟩ := biot_cutoff_far hL hB (m+4)
  obtain ⟨C₂,hC₂,hnearΦ⟩ := phase_cutoff_bounds hL hϱ (by linarith : 1 ≤ R+1) hB (m+5)
  obtain ⟨C₃,hC₃,hfarΦ⟩ := phase_far_bounds hL hB (m+4)
  obtain ⟨C₄,hC₄,hq⟩ := moment_coordinate_bounds hL hB (m+5)
  obtain ⟨C₅,hC₅,hnearR⟩ := dipoleRemainder_near ha (by linarith : 1 ≤ R+1) m
  obtain ⟨C₆,hC₆,hfarR⟩ := dipole_far_bounds hL hB ha m ha'
  let H₀ := max C₀ C₁
  let H₁ := max C₂ C₃
  let H₂ := max (4*C₂) C₃
  let H₃ := 3*a⁻¹*C₄
  let H₄ := max (4*C₂+C₅*(3*C₄)) C₆
  have hH₀ : 0 ≤ H₀ := hC₀.trans (le_max_left _ _)
  have hH₁ : 0 ≤ H₁ := hC₂.trans (le_max_left _ _)
  have hH₂ : 0 ≤ H₂ := hC₃.trans (le_max_right _ _)
  have hH₃ : 0 ≤ H₃ := by dsimp [H₃]; positivity
  have hH₄ : 0 ≤ H₄ := hC₆.trans (le_max_right _ _)
  let C := (2*R)^3*H₀+(2*R)^3*H₁+(2*R)^2*H₂+H₃+(2*R)^3*H₄
  refine ⟨3,C,?_⟩
  intro ε T G A γ g ζ hε hT hG hA hεG hAG hp hγ hg hγt hgt hζ hζb hsep hcut V Φ
  let κ := ε*G
  let U := A*G
  have hG₀ : 0 ≤ G := by linarith
  have hκ : 0 ≤ κ := mul_nonneg hε.le hG₀
  have hU : 0 ≤ U := mul_nonneg hA hG₀
  have hG₂ : G ≤ G^2 := by nlinarith
  have hG₃ : G^2 ≤ G^3 := by
    rw [show G^3 = G^2*G from rfl]
    exact le_mul_of_one_le_right (sq_nonneg G) hG
  have hg' : CurveJets (m+5) T g U (κ*U) := by
    refine (curveJets (m+5) hT hU (by positivity) hg hgt).mono le_rfl ?_
    change ε*A*G ≤ (ε*G)*(A*G)
    calc
      _ ≤ (ε*A*G)*G := le_mul_of_one_le_right (by positivity) hG
      _ = _ := by ring
  have hγ' : CurveJets (m+5) T γ (B-1) (κ*(B-1)) := by
    refine ⟨(hK' hγ).mono hKB,?_⟩
    exact (⟨hκ,hγt.smooth,hγt.bound⟩ : JetBound (m+6) (univ ×ˢ Icc 0 T)
      (uncurry (timeRate T γ)) κ).mono
      (le_mul_of_one_le_right hκ (by linarith))
  have hζ₀ : Bounds (m+5) (slab T) (uncurry ζ) (fun _ ↦ G) :=
    ⟨hζ,fun k hk z hz ↦ (hζb k (by omega) z.1 z.2 hz.2).1⟩
  have hζ₁ : Bounds (m+5) (slab T) (directionWithin (slab T) (0,1) (uncurry ζ))
      (fun _ ↦ κ*G) := by
    have H := (hζ₀.of_le_order (k := m+4) (by omega)).dir (uniqueDiffOn_univ.prod (uniqueDiffOn_Icc hT)) (0,1)
    refine ⟨H.smooth,fun k hk z hz ↦ ?_⟩
    have he : EqOn (directionWithin (slab T) (0,1) (uncurry ζ))
        (uncurry fun x ↦ derivWithin (ζ x) (Icc 0 T)) (slab T) :=
      fun z hz ↦ (time_slice hT hζ hz.2 z.1).symm
    rw [he.iteratedFDerivWithin k hz]
    exact ((hζb k (by omega) z.1 z.2 hz.2).2).trans (le_mul_of_one_le_right hκ hG)
  have hζ₂ : DirectionalBounds (m+5) (W ×ˢ Icc 0 T) (0,1) (uncurry ζ)
      (fun _ ↦ G) (fun _ ↦ κ*G) := by
    refine ⟨hζ₀.restrict_open hW,(hζ₁.restrict_open hW).congr (fun z hz ↦ ?_)⟩
    rw [← time_slice hT hζ hz.2 z.1]
    exact (time_slice_open hT hW (hζ₀.restrict_open hW).smooth hz.1 hz.2).symm
  obtain ⟨hV,hΦ⟩ := cutoff_smooth hϱ hL hT hγ.smooth hg.smooth hζ hsep
  have hγB : JetBound (m+5) (univ ×ˢ Icc 0 T) (uncurry γ) B :=
    (hγ'.position.of_le_order (Nat.le_succ _)).mono (by linarith)
  have NV := hnearV hT hγB ((hζ₀.restrict_open hW).of_le_order (Nat.le_succ _)) hsep
  have NΦ := hnearΦ hT hκ hAG hγ' hg' hζ₂ hsep
  have NΦ₁ : Bounds (m+4) (W ×ˢ Icc 0 T)
      (uncurry fun x ↦ derivWithin (Φ x) (Icc 0 T)) (fun _ ↦ 4*C₂*G*(κ*U)) :=
    (local_time_bounds (n := m+3) hT hW (f := Φ) NΦ.value.smooth
      (NΦ.directional.of_le_order (Nat.le_succ _))).1
  let q (j : Fin 3) (t : ℝ) := moment L (γ · t) (g · t) j
  let c := dipoleCoeff T a q
  let Rem := dipoleRemainder T a q Φ
  have Q j : Bounds (m+4) (slab T) (fun z ↦ timeSecond T (q j) z.2)
      (fun _ ↦ 3*C₄*(κ*U)) :=
    (local_time_bounds (W := univ) (f := fun _ t ↦ q j t) hT isOpen_univ
      (hq hT hκ hAG hγ' hg' j).value.smooth (hq hT hκ hAG hγ' hg' j).directional).2
  have hQ j : ContDiffOn ℝ ∞ (c j) (Icc 0 T) := by
    have h := (time_jet_bounds hT (Q j)).1
    exact contDiffOn_const.mul h
  have NΦ₂ : Bounds m (W ×ˢ Icc 0 T) (uncurry fun x t ↦ timeSecond T (Φ x) t)
      (fun _ ↦ 4*C₂*G*(κ*U)) :=
    (local_time_bounds (n := m+4) hT hW (f := Φ) NΦ.value.smooth NΦ.directional).2.of_le_order
      (by omega)
  have NR := hnearR hT (by positivity : 0 ≤ 3*C₄*(κ*U))
    (fun j ↦ (Q j).of_le_order (by omega)) NΦ₂
  have htΩ : ContDiffOn ℝ ∞ (uncurry fun x t ↦ timeSecond T (Φ x) t) (slab T) := by
    let S := slab T
    have hS : UniqueDiffOn ℝ S := uniqueDiffOn_univ.prod (uniqueDiffOn_Icc hT)
    have h₁ := (hΦ.fderivWithin hS (by simp : (∞:WithTop ℕ∞)+1 ≤ ∞)).clm_apply
      (contDiffOn_const (c := ((0,1):ℝ³ × ℝ)))
    have hh := h₁.congr (f₁ := uncurry fun x ↦ derivWithin (Φ x) (Icc 0 T))
      (fun z hz ↦ time_slice hT hΦ hz.2 z.1)
    have h₂ := (hh.fderivWithin hS (by simp : (∞:WithTop ℕ∞)+1 ≤ ∞)).clm_apply
      (contDiffOn_const (c := ((0,1):ℝ³ × ℝ)))
    exact h₂.congr (fun z hz ↦ time_slice hT hh hz.2 z.1)
  have hRem : ContDiffOn ℝ ∞ (uncurry Rem) (slab T) := by
    change ContDiffOn ℝ ∞ (fun z : ℝ³ × ℝ ↦ timeSecond T (Φ z.1) z.2 -
      ∑ j, c j z.2 * fderiv ℝ (newtonPotential density) z.1 (EuclideanSpace.single j 1)) (slab T)
    apply htΩ.sub
    exact ContDiffOn.sum (fun j _ ↦ ((hQ j).comp contDiff_snd.contDiffOn
      (show MapsTo Prod.snd (slab T) (Icc 0 T) from fun _ hz ↦ hz.2)).mul
      ((potential_gradient_smooth (EuclideanSpace.single j 1)).comp contDiff_fst).contDiffOn)
  have hWmem x (hx : ‖x‖ ≤ R) : x ∈ W := mem_ball_zero_iff.mpr (by linarith)
  have hfar (x : ℝ³) (hx : R < ‖x‖) : 4*B < ‖x‖ ∧ 2*ϱ' < ‖x‖ ∧ 0 < ‖x‖ :=
    ⟨(le_max_left _ _).trans_lt hx,(le_max_right _ _).trans_lt hx,by linarith⟩
  have hFarOpen (r : ℝ) : IsOpen ((fun x : ℝ³ ↦ r⁻¹ • x) ⁻¹' scaledAnnulus) :=
    scaledAnnulus_open.preimage ((continuous_const (y := r⁻¹)).smul continuous_id)
  have hcut₀ : ∀ x, ∀ t ∈ Icc 0 T, ϱ' ≤ ‖x‖ → ζ x t = 1 := hcut
  have hh₀ : 0 ≤ (2*R)^3*H₀ := by positivity
  have hh₁ : 0 ≤ (2*R)^3*H₁ := by positivity
  have hh₂ : 0 ≤ (2*R)^2*H₂ := by positivity
  have hh₄ : 0 ≤ (2*R)^3*H₄ := by positivity
  have hC₀' : (2*R)^3*H₀ ≤ C := by dsimp [C]; linarith
  have hC₁' : (2*R)^3*H₁ ≤ C := by dsimp [C]; linarith
  have hC₂' : (2*R)^2*H₂ ≤ C := by dsimp [C]; linarith
  have hC₃' : H₃ ≤ C := by dsimp [C]; linarith
  have hC₄' : (2*R)^3*H₄ ≤ C := by dsimp [C]; linarith
  refine ⟨hV,hΦ,?_,?_,?_,c,Rem,hQ,hRem,?_,?_,?_⟩
  · intro j
    let J : ℝ³ →L[ℝ] ℝ := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) j
    have hJ : ‖J‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦
      (PiLp.norm_apply_le x j).trans_eq (one_mul _).symm
    have hv (r : ℝ) (hr : 4*B < r) (hr' : 2*ϱ' < r) :=
      hfarV hT hr hr' hγB (fun t ht ↦ (hp t ht).1) hcut₀
    have H := weighted_bound (d := 3) (f := uncurry fun x t ↦ V x t j)
      (B := H₀*G^3) (mul_nonneg hH₀ (by positivity)) hR
      (fun k hk x hx t ht ↦ localBound hW
        ((NV.clm J (hW.uniqueDiffOn.prod (uniqueDiffOn_Icc hT))).mono
          (fun _ _ ↦ by
            calc
              _ ≤ C₀*G := by simpa using mul_le_mul_of_nonneg_right hJ (mul_nonneg hC₀ hG₀)
              _ ≤ _ := mul_le_mul (le_max_left _ _) (hG₂.trans hG₃) hG₀ hH₀))
          (hWmem x hx) ht hk) (fun k hk x hx t ht ↦ by
      obtain ⟨hr,hr',hr₀⟩ := hfar x hx
      exact localBound (hFarOpen ‖x‖)
        (((hv ‖x‖ hr hr').clm J ((hFarOpen ‖x‖).uniqueDiffOn.prod (uniqueDiffOn_Icc hT))).mono
          (fun _ _ ↦ by
            have hd : 0 ≤ (‖x‖^3)⁻¹ := by positivity
            calc
              _ ≤ C₁*(‖x‖^3)⁻¹ := by simpa using mul_le_mul_of_nonneg_right hJ (mul_nonneg hC₁ hd)
              _ ≤ H₀*(‖x‖^3)⁻¹ := by dsimp [H₀]; gcongr; exact le_max_right _ _
              _ ≤ _ := by
                apply mul_le_mul_of_nonneg_right _ hd
                exact le_mul_of_one_le_right hH₀ (one_le_pow₀ hG)))
        (point_in_scaledAnnulus hr₀) ht hk)
    intro k hk x t ht
    exact (H k hk x t ht).trans (by rw [← mul_assoc]; gcongr)
  · intro j
    have nj : ‖(EuclideanSpace.single j 1 : ℝ³)‖ = 1 := EuclideanSpace.orthonormal_single.1 _
    have H := weighted_bound (d := 3)
      (f := uncurry fun x t ↦ fderiv ℝ (Φ · t) x (EuclideanSpace.single j 1))
      (B := H₁*G^3*A) (by positivity) hR
      (fun k hk x hx t ht ↦ localBound hW
        ((local_space_bounds hT hW NΦ.value (EuclideanSpace.single j 1)).mono
          (fun _ _ ↦ by
            rw [nj,one_mul]
            calc
              C₂*G*U = C₂*G^2*A := by dsimp [U]; ring
              _ ≤ _ := by dsimp [H₁]; gcongr; exact le_max_left _ _))
        (hWmem x hx) ht hk)
      (fun k hk x hx t ht ↦ by
        obtain ⟨hr,hr',hr₀⟩ := hfar x hx
        exact localBound (hFarOpen ‖x‖)
          (((hfarΦ hT hκ hAG hr hr' hγ' hg' hcut₀).1 j).mono (fun _ _ ↦ by
            calc
              C₃*U*(‖x‖^3)⁻¹ = C₃*G*A*(‖x‖^3)⁻¹ := by dsimp [U]; ring
              _ ≤ _ := mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right (mul_le_mul (le_max_right _ _) (hG₂.trans hG₃) hG₀ hH₁) hA)
                (by positivity)))
          (point_in_scaledAnnulus hr₀) ht hk)
    intro k hk x t ht
    exact (H k hk x t ht).trans (by rw [← mul_assoc,← mul_assoc]; gcongr)
  · have H := weighted_bound (d := 2) (f := uncurry fun x ↦ derivWithin (Φ x) (Icc 0 T))
      (B := H₂*G^3*(ε*A)) (by positivity) hR
      (fun k hk x hx t ht ↦ localBound hW
        (NΦ₁.mono (fun _ _ ↦ by
          calc
            _ = (4*C₂)*G^3*(ε*A) := by dsimp [κ,U]; ring
            _ ≤ _ := by dsimp [H₂]; gcongr; exact le_max_left _ _))
        (hWmem x hx) ht hk)
      (fun k hk x hx t ht ↦ by
        obtain ⟨hr,hr',hr₀⟩ := hfar x hx
        exact localBound (hFarOpen ‖x‖)
          ((hfarΦ hT hκ hAG hr hr' hγ' hg' hcut₀).2.mono (fun _ _ ↦ by
            calc
              _ = C₃*G^2*(ε*A)*(‖x‖^2)⁻¹ := by dsimp [κ,U]; ring
              _ ≤ _ := by dsimp [H₂]; gcongr; exact le_max_right _ _))
          (point_in_scaledAnnulus hr₀) ht hk)
    intro k hk x t ht
    have E := H k hk x t ht
    rw [Real.sq_sqrt (by positivity : 0 ≤ 1+‖x‖^2)] at E
    apply E.trans
    calc
      _ = ((2*R)^2*H₂)*G^3*(ε*A)*(1+‖x‖^2)⁻¹ := by ring
      _ ≤ _ := by gcongr
  · intro j k hk t ht
    have H := (Q j).const_smul (uniqueDiffOn_univ.prod (uniqueDiffOn_Icc hT)) (-a⁻¹)
    have H' := (time_jet_bounds (f := c j) hT (H.of_le_order (k := m+1) (by omega))).2 k hk t ht
    apply H'.trans
    rw [abs_neg,abs_of_pos (inv_pos.mpr ha)]
    calc
      _ = H₃*G^2*(ε*A) := by dsimp [H₃,κ,U]; ring
      _ ≤ _ := by gcongr
  · intro x t ht
    change timeSecond T (Φ x) t = _
    unfold Rem dipoleRemainder
    ring
  · have H := weighted_bound (d := 3) (f := uncurry Rem)
      (B := H₄*G^3*(ε*A)) (by positivity) hR
      (fun k hk x hx t ht ↦ localBound hW
        (NR.mono (fun _ _ ↦ by
          calc
            _ = (4*C₂)*G^3*(ε*A)+(C₅*(3*C₄))*G^2*(ε*A) := by dsimp [κ,U]; ring
            _ ≤ (4*C₂+C₅*(3*C₄))*G^3*(ε*A) := by
              rw [add_mul,add_mul]; gcongr
            _ ≤ _ := by dsimp [H₄]; gcongr; exact le_max_left _ _))
        (hWmem x hx) ht hk)
      (fun k hk x hx t ht ↦ by
        obtain ⟨hr,hr',hr₀⟩ := hfar x hx
        exact localBound (hFarOpen ‖x‖)
          ((hfarR hT hκ hAG hr hr' (hγ'.of_le_order (by omega)) (hg'.of_le_order (by omega)) hcut₀).mono
            (fun _ _ ↦ by
              calc
                _ = C₆*G^2*(ε*A)*(‖x‖^3)⁻¹ := by dsimp [κ,U]; ring
                _ ≤ _ := by dsimp [H₄]; gcongr; exact le_max_right _ _))
          (point_in_scaledAnnulus hr₀) ht hk)
    intro k hk x t ht
    apply (H k hk x t ht).trans
    calc
      _ = ((2*R)^3*H₄)*G^3*(ε*A)*(√(1+‖x‖^2)^3)⁻¹ := by ring
      _ ≤ _ := by gcongr

end GPFilament
