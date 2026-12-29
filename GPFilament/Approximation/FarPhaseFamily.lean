/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.FarPhase
public import GPFilament.Approximation.FarPhaseFamilyAssembly

/-! # The far phase and its dipoles for a smooth family of curves -/

@[expose] public noncomputable section

open Set Metric Function
open scoped ContDiff InnerProductSpace

namespace GPFilament

open FarPhase PhaseKernel FarPhaseFamily

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "X" => ℝ³ × ℝ
local notation "Slab" W:arg T:arg => Set.prod W (Icc (0:ℝ) T)

set_option maxHeartbeats 1200000 in
/-- A11: `far_phase` for a family of curves. The bounds of the phase of the curve and of its change hold for the derivatives in the parameter up to the order `q`, and the coefficients of the dipoles and the rest
are smooth families too. -/
theorem far_phase_family {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] : ∃ η : ℝ³ → ℝ, ContDiff ℝ ∞ η ∧ HasCompactSupport η ∧ ∀ {L ϱ ϱ' : ℝ}, 0 < L → 0 < ϱ → 0 < ϱ' → ∀ (M : ℕ → ℝ) (m q : ℕ), ∃ (n : ℕ) (C : ℝ),
    ∀ {V : Set P} {ε T G A : ℝ} {γ g : ℝ → ℝ × P → ℝ³} {ζ : P → ℝ³ → ℝ → ℝ}, IsOpen V → Convex ℝ V → 0 < ε → 0 < T → 1 ≤ G → 0 ≤ A → ε * G ≤ 1 → A * G ≤ 1 →
      (∀ v ∈ Icc 0 T ×ˢ V, Periodic (γ · v) L ∧ Periodic (g · v) L) → IsBoundedFamily (m + q + 6) M (Icc 0 T ×ˢ V) γ → IsBoundedFamily (m + q + 6) (fun _ ↦ A * G) (Icc 0 T ×ˢ V) g →
      IsBoundedFamily (m + q + 6) (fun _ ↦ ε * G) (Icc 0 T ×ˢ V) (fun s v ↦ derivWithin (fun t ↦ γ s (t, v.2)) (Icc 0 T) v.1) →
      IsBoundedFamily (m + q + 6) (fun _ ↦ ε * A * G) (Icc 0 T ×ˢ V) (fun s v ↦ derivWithin (fun t ↦ g s (t, v.2)) (Icc 0 T) v.1) →
      IsSmoothSlabFamily V T ζ → OnJets V q ζ (fun f ↦ HasSlabBound T (m + 6) G f ∧ HasSlabBound T (m + 6) (ε * G) (slabRate T f)) →
      (∀ p ∈ V, ∀ x, ∀ t ∈ Icc 0 T, ζ p x t ≠ 0 → ∀ s, ∀ σ ∈ Icc (0 : ℝ) 1, ϱ ≤ ‖x - (γ s (t, p) + σ • g s (t, p))‖) → (∀ p ∈ V, ∀ x, ∀ t ∈ Icc 0 T, ϱ' ≤ ‖x‖ → ζ p x t = 1) →
        let W : Fin 3 → P → ℝ³ → ℝ → ℝ := fun i p x t ↦ (ζ p x t • loopBiotSavart L (γ · (t, p)) x) i
        let Φ : P → ℝ³ → ℝ → ℝ := fun p x t ↦ ζ p x t * phaseIncrement L (γ · (t, p)) (g · (t, p)) x
        (∀ i, IsSmoothSlabFamily V T (W i) ∧ OnJets V q (W i) (HasCubicDecay T (m + 4) (C * G ^ n))) ∧ IsSmoothSlabFamily V T Φ ∧
        OnJets V q Φ (fun f ↦ (∀ i, HasCubicDecay T (m + 4) (C * G ^ n * A) (slabDeriv f i)) ∧
          ∀ k ≤ m + 4, ∀ x, ∀ t ∈ Icc 0 T, ‖iteratedFDerivWithin ℝ k (uncurry (slabRate T f)) (univ ×ˢ Icc 0 T) (x, t)‖ ≤ C * G ^ n * (ε * A) * (1 + ‖x‖ ^ 2)⁻¹) ∧
        ∃ (c : Fin 3 → P → ℝ → ℝ) (R : P → ℝ³ → ℝ → ℝ), (∀ i, ContDiffOn ℝ ∞ (uncurry (c i)) (V ×ˢ Icc 0 T)) ∧ IsSmoothSlabFamily V T R ∧
          (∀ i, ∀ j ≤ q, ∀ p ∈ V, ∀ v : Fin j → P, (∀ i, ‖v i‖ ≤ 1) → ∀ k ≤ m + 1, ∀ t ∈ Icc 0 T, |iteratedDerivWithin k (fun t ↦ iteratedFDerivWithin ℝ j (fun q ↦ c i q t) V p v) (Icc 0 T) t| ≤ C * G ^ n * (ε * A)) ∧
          (∀ p ∈ V, ∀ x, ∀ t ∈ Icc 0 T, slabRate T (slabRate T (Φ p)) x t = (∑ i, c i p t * fderiv ℝ (newtonPotential η) x (EuclideanSpace.single i 1)) + R p x t) ∧
          OnJets V q R (HasCubicDecay T m (C * G ^ n * (ε * A))) := by
  refine ⟨density,density_smooth,density_compact,?_⟩
  intro L ϱ ϱ' hL hϱ hϱ' M m q
  let k := m+5
  let N := k+q
  obtain ⟨K₀,hK₀,hK₀'⟩ := boundedFamily_jetBound (m+q+6) M (H := ℝ × P) (E := ℝ³)
  obtain ⟨a,ha,ha'⟩ := potential_gradient_exterior
  let B := max 2 (K₀+1)
  have hB : 2 ≤ B := le_max_left _ _
  have hKB : K₀ ≤ B-1 := by linarith [le_max_right 2 (K₀+1)]
  let R := max (4*B) (2*ϱ')
  have hR : 1 ≤ R := by linarith [le_max_left (4*B) (2*ϱ')]
  let U := ball (0:ℝ³) (R+1)
  have hU : IsOpen U := isOpen_ball
  obtain ⟨C₀,hC₀,hnearW⟩ := FarPhaseFamily.biotModel_regular_bounds (Q := ℝ × P) hL hϱ
    (by linarith : 1 ≤ R+1) (by linarith : 0 ≤ B) N
  obtain ⟨C₁,hC₁,hfarW⟩ := FarPhaseFamily.biotModel_tail_bounds (Q := ℝ × P) hL (by linarith : 1 ≤ B) N
  obtain ⟨C₂,hC₂,hnearΦ⟩ := FarPhaseFamily.phaseModel_regular_bounds (Q := ℝ × P) hL hϱ
    (by linarith : 1 ≤ R+1) hB N
  obtain ⟨C₃,hC₃,hfarΦ⟩ := FarPhaseFamily.phaseModel_tail_bounds (Q := ℝ × P) hL hB N
    shiftedKernel_smooth (uniform_shifted_jets B (by linarith) N (A := max (5/4) B) (by positivity))
  obtain ⟨C₄,hC₄,hmoment⟩ := FarPhaseFamily.moment_coordinate_bounds (Q := ℝ × P) hL hB N
  obtain ⟨C₅,hC₅,hfarR⟩ := FarPhaseFamily.phaseModel_tail_bounds (Q := ℝ × P) hL hB N
    scaledTail_smooth (uniform_tail_jets B (by linarith) N (A := max (5/4) B) (by positivity))
  choose D hD hDip using fun i : Fin 3 ↦ mixed_spatial_model (P := P)
    (f := fun x ↦ fderiv ℝ (newtonPotential density) x (EuclideanSpace.single i 1))
    (by linarith : 1 ≤ R+1) m q (potential_gradient_smooth (EuclideanSpace.single i 1))
  let I := ContinuousLinearMap.mul ℝ ℝ
  let E := ‖I‖*(2:ℝ)^N
  let HW := E*C₀+C₁
  let HP := E*C₂+C₃
  let HT := 4*E*C₂+3*C₃
  let HC := a⁻¹*(3*C₄)
  let HR := 4*E*C₂ + (‖I‖*(2:ℝ)^(m+q)*HC*(∑ i, D i)) + 3*C₅
  have hE : 0 ≤ E := by positivity
  have hHW : 0 ≤ HW := by dsimp [HW]; positivity
  have hHP : 0 ≤ HP := by dsimp [HP]; positivity
  have hHT : 0 ≤ HT := by dsimp [HT]; positivity
  have hHC : 0 ≤ HC := by dsimp [HC]; positivity
  have hDS : 0 ≤ ∑ i, D i := Finset.sum_nonneg fun i _ ↦ hD i
  have hHR : 0 ≤ HR := by dsimp [HR]; positivity
  let C := (2*R)^3*HW+(2*R)^3*HP+(2*R)^2*HT+HC+(2*R)^3*HR
  have hpW : 0 ≤ (2*R)^3*HW := by positivity
  have hpP : 0 ≤ (2*R)^3*HP := by positivity
  have hpT : 0 ≤ (2*R)^2*HT := by positivity
  have hpR : 0 ≤ (2*R)^3*HR := by positivity
  have hCW : (2*R)^3*HW ≤ C := by dsimp only [C]; linarith
  have hCP : (2*R)^3*HP ≤ C := by dsimp only [C]; linarith
  have hCT : (2*R)^2*HT ≤ C := by dsimp only [C]; linarith
  have hCC : HC ≤ C := by dsimp only [C]; linarith
  have hCR : (2*R)^3*HR ≤ C := by dsimp only [C]; linarith
  refine ⟨3,C,?_⟩
  intro V ε T G A γ g ζ hV hVC hε hT hG hA hεG hAG hp hγ hg hγt hgt hζ hζb hsep hcut W Φ
  let K := Icc 0 T ×ˢ V
  let κ := ε*G
  let A₁ := A*G
  let Bε := G^3*(ε*A)
  have hG₀ : 0 ≤ G := by linarith
  have hκ : 0 ≤ κ := by positivity
  have hA₁ : 0 ≤ A₁ := by positivity
  have hBε : 0 ≤ Bε := by positivity
  have hG₂ : G ≤ G^2 := by nlinarith
  have hG₃ : G^2 ≤ G^3 := by
    rw [show G^3 = G^2*G from rfl]
    exact le_mul_of_one_le_right (sq_nonneg G) hG
  have hG₃' : 1 ≤ G^3 := one_le_pow₀ hG
  have hκA : κ*A₁ ≤ Bε := by
    rw [show κ*A₁ = G^2*(ε*A) by dsimp [κ,A₁]; ring]
    exact mul_le_mul_of_nonneg_right hG₃ (by positivity)
  have hκAG : G*(κ*A₁) = Bε := by dsimp [κ,A₁,Bε]; ring
  have hv : UniqueDiffOn ℝ V := hV.uniqueDiffOn
  have ht := uniqueDiffOn_Icc hT
  have hk : UniqueDiffOn ℝ K := ht.prod hv
  have hkc : Convex ℝ K := (convex_Icc 0 T).prod hVC
  have hki : K ⊆ closure (interior K) := parameter_interior hV hT
  have hu : UniqueDiffOn ℝ (Slab U T) := hU.uniqueDiffOn.prod ht
  have hn : N+1 = m+q+6 := by dsimp [N,k]; omega
  have hγJ := ((hK₀' hγ).mono hKB).of_le_order (by omega : N+1 ≤ m+q+6)
  have hgJ : JetBound (N+1) (univ ×ˢ K) (uncurry g) A₁ :=
    ⟨hA₁,hg.smooth,fun i hi z hz ↦ hg.bound i (by omega) z hz⟩
  have hγV : JetBound (N+1) (univ ×ˢ K) (uncurry (velocity K (1,0) γ)) κ :=
    (show JetBound (N+1) (univ ×ˢ K) (uncurry fun s v ↦ derivWithin
      (fun t ↦ γ s (t,v.2)) (Icc 0 T) v.1) κ from
      ⟨hκ,hγt.smooth,fun i hi z hz ↦ hγt.bound i (by omega) z hz⟩).congr
        (curve_velocity_eq hV hT hγ.smooth)
  have hgV : JetBound (N+1) (univ ×ˢ K) (uncurry (velocity K (1,0) g)) (ε*A*G) :=
    (show JetBound (N+1) (univ ×ˢ K) (uncurry fun s v ↦ derivWithin
      (fun t ↦ g s (t,v.2)) (Icc 0 T) v.1) (ε*A*G) from
      ⟨by positivity,hgt.smooth,fun i hi z hz ↦ hgt.bound i (by omega) z hz⟩).congr
        (curve_velocity_eq hV hT hg.smooth)
  have hγC : FarPhaseFamily.CurveJets N K (1,0) γ (B-1) (κ*(B-1)) :=
    ⟨hγJ,hγV.mono (le_mul_of_one_le_right hκ (by linarith))⟩
  have hgC : FarPhaseFamily.CurveJets N K (1,0) g A₁ (κ*A₁) := by
    refine ⟨hgJ,hgV.mono ?_⟩
    rw [show κ*A₁ = (ε*A*G)*G by dsimp [κ,A₁]; ring]
    exact le_mul_of_one_le_right (by positivity) hG
  have hγB := hγJ.mono (show B-1 ≤ B by linarith)
  have ζb : OnJets V q ζ (HasSlabBound T k G) :=
    fun j hj p hp v hv ↦ ⟨hG₀,fun i hi x t ht ↦ (hζb j hj p hp v hv).1.2 i (by dsimp [k] at hi; omega) x t ht⟩
  have ζr : OnJets V q (fun p ↦ slabRate T (ζ p)) (HasSlabBound T k κ) := by
    intro j hj p hp v hv
    refine ⟨hκ,fun i hi x t ht ↦ ?_⟩
    have he : EqOn (uncurry (paramJet V (fun p ↦ slabRate T (ζ p)) j v p))
        (uncurry (slabRate T (paramJet V ζ j v p))) (Slab (univ : Set ℝ³) T) :=
      fun z hz ↦ paramJet_slabRate hζ hV hT j v hp z.1 hz.2
    change ‖iteratedFDerivWithin ℝ i (uncurry (paramJet V (fun p ↦ slabRate T (ζ p)) j v p))
      (Slab (univ : Set ℝ³) T) (x,t)‖ ≤ κ
    rw [he.iteratedFDerivWithin i (show (x,t) ∈ Slab (univ : Set ℝ³) T from ⟨mem_univ _,ht⟩)]
    exact (hζb j hj p hp v hv).2.2 i (by dsimp [k] at hi; omega) x t ht
  have hζn := (mixedCutoff hV hT hζ ζb).restrict hU
  have hζr := (mixedCutoff hV hT (hζ.slabRate hv hT) ζr).restrict hU
  have HnearW (i : Fin 3) : Mixed k q (Slab U T) V (fun z ↦ W i z.2 z.1.1 z.1.2) (HW*G^3) := by
    let J : ℝ³ →L[ℝ] ℝ := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) i
    have hJ : ‖J‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦
      (PiLp.norm_apply_le x i).trans_eq (one_mul _).symm
    have H := ((hnearW hkc hk hγB).clm J (hU.uniqueDiffOn.prod hk)).mono
      (fun _ _ ↦ (mul_le_mul_of_nonneg_right hJ hC₀).trans_eq (one_mul _))
    have HB := FarPhaseFamily.Bounds.toMixed (k := k) (q := q) hU hV hT hC₀ H
    refine ((hζn.bilinear I hu hv HB).congr (fun z hz ↦ ?_)).mono le_rfl le_rfl ?_
    · exact congrArg J ((cutoff_eq (L := L) (γ := fun s t ↦ γ s (t,z.2))
        (g := fun s t ↦ g s (t,z.2)) (ζ := ζ z.2) hϱ
        (fun x t ht hn s σ hs ↦ hsep z.2 hz.2 x t ht hn s σ hs)).1 ⟨mem_univ _,hz.1.2⟩)
    · calc
        _ = (E*C₀)*G := by dsimp [E,N]; ring
        _ ≤ _ := mul_le_mul (by dsimp [HW]; linarith) (hG₂.trans hG₃) hG₀ hHW
  let φ₀ (p : P) (x : ℝ³) (t : ℝ) :=
    FarPhaseFamily.phaseModel L (fun x c ↦ regularKernel ϱ (x-c)) γ g (x,t,p)
  have NΦ := hnearΦ hkc hk hki hκ hAG hγC hgC
  have Hraw := FarPhaseFamily.Bounds.toMixed (k := k) (q := q) hU hV hT (mul_nonneg hC₂ hA₁) NΦ.value
  have HrawR := toMixedRate (k := k) (q := q) hU hV hT (by positivity : 0 ≤ 3*C₂*(κ*A₁))
    NΦ.value.smooth NΦ.directional
  have eqNear : EqOn (fun z : X × P ↦ Φ z.2 z.1.1 z.1.2)
      (fun z ↦ ζ z.2 z.1.1 z.1.2 * φ₀ z.2 z.1.1 z.1.2) (Slab U T ×ˢ V) := by
    intro z hz
    have htz : (z.1.2,z.2) ∈ K := ⟨hz.1.2,hz.2⟩
    change Φ z.2 z.1.1 z.1.2 = ζ z.2 z.1.1 z.1.2 *
      FarPhaseFamily.phaseModel L (fun x c ↦ regularKernel ϱ (x-c)) γ g (z.1.1,z.1.2,z.2)
    rw [phaseModel_regular_eq _ (curve_smooth_at hγ.smooth htz) (curve_smooth_at hg.smooth htz)]
    exact (cutoff_eq (L := L) (γ := fun s t ↦ γ s (t,z.2))
      (g := fun s t ↦ g s (t,z.2)) (ζ := ζ z.2) hϱ
      (fun x t ht hn s σ hs ↦ hsep z.2 hz.2 x t ht hn s σ hs)).2 ⟨mem_univ _,hz.1.2⟩
  have HnearΦ : Mixed k q (Slab U T) V (fun z ↦ Φ z.2 z.1.1 z.1.2) (HP*G^3*A) :=
    ((hζn.bilinear I hu hv Hraw).congr eqNear).mono le_rfl le_rfl (by
      change E*G*(C₂*A₁) ≤ _
      rw [show E*G*(C₂*A₁) = (E*C₂)*G^2*A by dsimp [A₁]; ring]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul (by dsimp [HP]; linarith) hG₃ (sq_nonneg _) hHP) hA)
  have HnearRate : Mixed k q (Slab U T) V
      (fun z ↦ slabRate T (Φ z.2) z.1.1 z.1.2) ((4*E*C₂)*Bε) :=
    ((Mixed.mulRate (f := ζ) (g := φ₀) hU hV hT hζn Hraw hζr HrawR).congr
      (rate_congr_on (f := Φ) (g := fun p x t ↦ ζ p x t * φ₀ p x t) eqNear)).mono le_rfl le_rfl (by
      change E*κ*(C₂*A₁) + E*G*(3*C₂*(κ*A₁)) ≤ _
      have h := mul_le_mul_of_nonneg_left hκA (show 0 ≤ E*C₂ by positivity)
      calc
        _ = (E*C₂)*(κ*A₁) + (3*E*C₂)*Bε := by rw [← hκAG]; ring
        _ ≤ _ := by nlinarith)
  let momentAt (i : Fin 3) (p : P) (t : ℝ) := moment L (γ · (t,p)) (g · (t,p)) i
  let c (i : Fin 3) (p : P) (t : ℝ) := dipoleCoeff T a (fun i ↦ momentAt i p) i t
  let Rest (p : P) := dipoleRemainder T a (fun i ↦ momentAt i p) (Φ p)
  have momentRaw (i : Fin 3) := hmoment hkc hk hki hκ hAG hγC hgC i
  have hMoment (i : Fin 3) : Mixed k q (Slab (univ : Set ℝ³) T) V
      (fun z ↦ slabRate T (fun _ t ↦ momentAt i z.2 t) z.1.1 z.1.2) (3*C₄*(κ*A₁)) :=
    toMixedRate (k := k) (q := q) isOpen_univ hV hT (by positivity)
      (momentRaw i).value.smooth (momentRaw i).directional
  have hCmix (i : Fin 3) : Mixed (m+1) q (Slab (univ : Set ℝ³) T) V (fun z ↦ c i z.2 z.1.2) (HC*Bε) := by
    have H := Mixed.rate (f := fun p _ t ↦ slabRate T (fun _ s ↦ momentAt i p s) 0 t)
      isOpen_univ hV hT ((hMoment i).mono (by dsimp [k]; omega : (m+1)+1 ≤ k) le_rfl le_rfl)
    refine (mixed_scale (uniqueDiffOn_univ.prod ht) hv H (-a⁻¹)).mono le_rfl le_rfl ?_
    rw [abs_neg,abs_of_pos (inv_pos.mpr ha)]
    exact (by dsimp [HC]; calc
      _ = (a⁻¹*(3*C₄))*(κ*A₁) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hκA (by positivity))
  have hCs (i : Fin 3) : ContDiffOn ℝ ∞ (uncurry (c i)) (V ×ˢ Icc 0 T) := by
    let J (z : P × ℝ) : X × P := ((0,z.2),z.1)
    have hJ : ContDiff ℝ ∞ J := (contDiff_const.prodMk contDiff_snd).prodMk contDiff_fst
    have hm : MapsTo J (V ×ˢ Icc 0 T) (Slab (univ : Set ℝ³) T ×ˢ V) :=
      fun _ hz ↦ ⟨⟨mem_univ _,hz.2⟩,hz.1⟩
    have H : ContDiffOn ℝ ∞ ((fun z : X × P ↦ c i z.2 z.1.2) ∘ J) (V ×ˢ Icc 0 T) :=
      (hCmix i).smooth.comp (f := J) hJ.contDiffOn hm
    exact H.congr (fun _ _ ↦ rfl)
  have hCQ (i : Fin 3) (p : P) (hp : p ∈ V) : ContDiffOn ℝ ∞ (fun t ↦ momentAt i p t) (Icc 0 T) := by
    let J (t : ℝ) : ℝ³ × ℝ × P := (0,t,p)
    have hJ : ContDiff ℝ ∞ J := contDiff_const.prodMk (contDiff_id.prodMk contDiff_const)
    have hm : MapsTo J (Icc 0 T) ((univ : Set ℝ³) ×ˢ K) := fun _ ht ↦ ⟨mem_univ _,ht,hp⟩
    have H := (momentRaw i).value.smooth.comp (f := J) hJ.contDiffOn hm
    exact H.congr (fun _ _ ↦ rfl)
  have HnearR : Mixed m q (Slab U T) V (fun z ↦ Rest z.2 z.1.1 z.1.2) (HR*Bε) := by
    have NRate := Mixed.rate (f := fun p ↦ slabRate T (Φ p)) hU hV hT
      (HnearRate.mono (by dsimp [k]; omega : m+1 ≤ k) le_rfl le_rfl)
    have HD (i : Fin 3) := (((hCmix i).restrict hU).mono (Nat.le_succ _) le_rfl le_rfl).bilinear
      I hu hv (hDip i hV hT)
    have HD' (i : Fin 3) := mixed_scale hu hv (HD i) (-1)
    have HS := mixed_sum hu hv HD'
    refine ((NRate.add hu hv HS).congr (fun z hz ↦ ?_)).mono le_rfl le_rfl ?_
    · change timeSecond T (Φ z.2 z.1.1) z.1.2 - (∑ i, c i z.2 z.1.2 *
        fderiv ℝ (newtonPotential density) z.1.1 (EuclideanSpace.single i 1)) = _
      simp only [I,ContinuousLinearMap.mul_apply',neg_one_mul,Finset.sum_neg_distrib,sub_eq_add_neg,
        timeSecond,slabRate]
      rfl
    · change (4*E*C₂)*Bε + (∑ i, |(-1:ℝ)| *
          (‖I‖*(2:ℝ)^(m+q)*(HC*Bε)*D i)) ≤ HR*Bε
      have es : (∑ i : Fin 3, |(-1:ℝ)| * (‖I‖*(2:ℝ)^(m+q)*(HC*Bε)*D i)) =
          (‖I‖*(2:ℝ)^(m+q)*HC*(∑ i, D i))*Bε := by
        simp only [abs_neg,abs_one,one_mul,← Finset.mul_sum]
        ring
      rw [es]
      dsimp [HR]
      nlinarith [mul_nonneg hC₅ hBε]
  have farNorm {r : ℝ} (hr : R < r) : 4*B < r ∧ 2*ϱ' < r ∧ 0 < r :=
    ⟨(le_max_left _ _).trans_lt hr,(le_max_right _ _).trans_lt hr,by linarith⟩
  have farCut {r : ℝ} (hr : R < r) {x : ℝ³} (hx : x ∈ annulusAt r) {p : P} (hp : p ∈ V)
      {t : ℝ} (ht : t ∈ Icc 0 T) : ζ p x t = 1 :=
    hcut p hp x t ht (by linarith [(farNorm hr).2.1,norm_lower_of_scaledAnnulus (farNorm hr).2.2 hx])
  have HfarW (r : ℝ) (hr : R < r) (i : Fin 3) :
      Mixed (m+4) q (Slab (annulusAt r) T) V (fun z ↦ W i z.2 z.1.1 z.1.2) (HW*G^3*(r^3)⁻¹) := by
    obtain ⟨hrB,_,hr₀⟩ := farNorm hr
    let J : ℝ³ →L[ℝ] ℝ := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) i
    have hJ : ‖J‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦
      (PiLp.norm_apply_le x i).trans_eq (one_mul _).symm
    have H := FarPhaseFamily.Bounds.rescaleFamily hk (tail_scale hB hrB) scaledAnnulus_open
      (hfarW hkc hk (tail_parameter hB hrB) hγB)
    have HJ := (H.clm J ((annulusAt_open r).uniqueDiffOn.prod hk)).mono
      (fun _ _ ↦ (mul_le_mul_of_nonneg_right hJ hC₁).trans_eq (one_mul _))
    have HB := FarPhaseFamily.Bounds.toMixed (k := k) (q := q) (annulusAt_open r) hV hT hC₁ HJ
    have HH := mixed_scale ((annulusAt_open r).uniqueDiffOn.prod ht) hv HB (r^3)⁻¹
    refine (HH.congr (fun z hz ↦ ?_)).mono (by dsimp [k]; omega) le_rfl ?_
    · have htz : (z.1.2,z.2) ∈ K := ⟨hz.1.2,hz.2⟩
      change (ζ z.2 z.1.1 z.1.2 • loopBiotSavart L (γ · (z.1.2,z.2)) z.1.1) i = _
      rw [farCut hr hz.1.1 hz.2 hz.1.2,one_smul]
      have he := biot_tail_eq hL hB hrB hγB (fun v hv ↦ (hp v hv).1)
        (z := (z.1.1,z.1.2,z.2)) ⟨hz.1.1,htz⟩
      exact congrArg J he
    · rw [abs_of_pos (by positivity)]
      have hc : C₁ ≤ HW*G^3 :=
        ((show C₁ ≤ HW by dsimp [HW]; linarith [mul_nonneg hE hC₀])).trans
          (le_mul_of_one_le_right hHW hG₃')
      exact (mul_le_mul_of_nonneg_left hc (by positivity)).trans_eq (mul_comm _ _)
  have HfarPhase (r : ℝ) (hr : R < r) :
      ContDiffOn ℝ ∞ (fun z : X × P ↦ Φ z.2 z.1.1 z.1.2) (Slab (annulusAt r) T ×ˢ V) ∧
      (∀ i, Mixed (m+4) q (Slab (annulusAt r) T) V (fun z ↦ slabDeriv (Φ z.2) i z.1.1 z.1.2)
        (HP*G^3*A*(r^3)⁻¹)) ∧
      Mixed (m+4) q (Slab (annulusAt r) T) V (fun z ↦ slabRate T (Φ z.2) z.1.1 z.1.2)
        (HT*Bε*(r^2)⁻¹) := by
    obtain ⟨hrB,_,hr₀⟩ := farNorm hr
    have hW := annulusAt_open r
    have hs := hW.uniqueDiffOn.prod ht
    let F (z : ℝ³ × ℝ × P) :=
      FarPhaseFamily.phaseModel L (fun x c ↦ shiftedKernel (x,r⁻¹,c)) γ g (r⁻¹ • z.1,z.2)
    let f (p : P) (x : ℝ³) (t : ℝ) := F (x,t,p)
    let f' (p : P) (x : ℝ³) (t : ℝ) := (r^2)⁻¹ * f p x t
    have H := hfarΦ hkc hk hki hκ hAG (tail_parameter hB hrB) hγC hgC
    have Hs := FarPhaseFamily.DirectionalBounds.rescaleFamily_time hk (tail_scale hB hrB) scaledAnnulus_open H
    have He : EqOn (fun z : X × P ↦ Φ z.2 z.1.1 z.1.2) (fun z ↦ f' z.2 z.1.1 z.1.2)
        (Slab (annulusAt r) T ×ˢ V) := by
      intro z hz
      have htz : (z.1.2,z.2) ∈ K := ⟨hz.1.2,hz.2⟩
      change ζ z.2 z.1.1 z.1.2 * phaseIncrement L (γ · (z.1.2,z.2)) (g · (z.1.2,z.2)) z.1.1 = _
      rw [farCut hr hz.1.1 hz.2 hz.1.2,one_mul]
      exact phaseModel_shifted_eq hr₀ (z.1.1,z.1.2,z.2)
        (curve_smooth_at hγ.smooth htz) (curve_smooth_at hg.smooth htz)
    have hF := FarPhaseFamily.Bounds.toMixed (k := k) (q := q) hW hV hT (by positivity : 0 ≤ C₃*A₁) Hs.value
    have hF' := mixed_scale hs hv hF (r^2)⁻¹
    refine ⟨(hF'.congr He).smooth,fun i ↦ ?_,?_⟩
    · let u : ℝ³ := EuclideanSpace.single i 1
      have hu₁ : ‖u‖ = 1 := EuclideanSpace.orthonormal_single.1 _
      have HV := H.value.of_le_order (show (m+4+q)+1 ≤ N by dsimp [N,k]; omega)
      have HB := FarPhaseFamily.DirectionalBounds.rescaleFamily_space hk (tail_scale hB hrB)
        scaledAnnulus_open HV u
      have HB' := HB.mono (fun _ _ ↦ le_of_eq (by rw [hu₁,abs_of_pos (by positivity),mul_one]))
      have HM := toMixedSpatial (k := m+4) (q := q) hW hV hT
        (by positivity : 0 ≤ r⁻¹*(C₃*A₁)) Hs.value.smooth i HB'
      have HS := mixed_scale hs hv HM (r^2)⁻¹
      have he' : EqOn (fun z : X × P ↦ slabDeriv (f' z.2) i z.1.1 z.1.2)
          (fun z ↦ (r^2)⁻¹ * slabDeriv (f z.2) i z.1.1 z.1.2) (Slab (annulusAt r) T ×ˢ V) := by
        intro z hz
        have htz : (z.1.2,z.2) ∈ K := ⟨hz.1.2,hz.2⟩
        have hsx : ContDiffOn ℝ ∞ (fun x ↦ f z.2 x z.1.2) (annulusAt r) :=
          Hs.value.smooth.comp (contDiff_id.prodMk contDiff_const).contDiffOn (fun _ hx ↦ ⟨hx,htz⟩)
        have hd := ((hsx.contDiffAt (hW.mem_nhds hz.1.1)).differentiableAt (by simp))
        exact congrArg (fun D : ℝ³ →L[ℝ] ℝ ↦ D u) (fderiv_const_mul hd (r^2)⁻¹)
      refine (HS.congr ((spatial_congr_on hW He i).trans he')).mono le_rfl le_rfl ?_
      rw [abs_of_pos (by positivity)]
      have e : (r^2)⁻¹ * (r⁻¹*(C₃*A₁)) = (C₃*G*A)*(r^3)⁻¹ := by
        dsimp [A₁]
        field_simp [hr₀.ne']
      rw [e]
      gcongr
      · dsimp [HP]
        linarith [mul_nonneg hE hC₂]
      · exact hG₂.trans hG₃
    · have HT' := Hs.smul (r^2)⁻¹ (hW.uniqueDiffOn.prod hk)
      have HH := toMixedRate (k := k) (q := q) hW hV hT
        (mul_nonneg (abs_nonneg _) (by positivity : 0 ≤ 3*C₃*(κ*A₁))) HT'.value.smooth HT'.directional
      refine (HH.congr (rate_congr_on He)).mono (by dsimp [k]; omega) le_rfl ?_
      rw [abs_of_pos (by positivity)]
      calc
        _ = (3*C₃)*(κ*A₁)*(r^2)⁻¹ := by ring
        _ ≤ _ := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact mul_le_mul (by dsimp [HT]; nlinarith [mul_nonneg hE hC₂]) hκA (by positivity) hHT
  have HfarRem (r : ℝ) (hr : R < r) :
      Mixed m q (Slab (annulusAt r) T) V (fun z ↦ Rest z.2 z.1.1 z.1.2) (HR*Bε*(r^3)⁻¹) := by
    obtain ⟨hrB,_,hr₀⟩ := farNorm hr
    have hW := annulusAt_open r
    have hs := hW.uniqueDiffOn.prod ht
    let e (p : P) (x : ℝ³) (t : ℝ) :=
      FarPhaseFamily.phaseModel L (fun x c ↦ scaledTail (x,r⁻¹,c)) γ g (r⁻¹ • x,t,p)
    have H := hfarR hkc hk hki hκ hAG (tail_parameter hB hrB) hγC hgC
    have Hs := FarPhaseFamily.DirectionalBounds.rescaleFamily_time hk (tail_scale hB hrB) scaledAnnulus_open H
    have Hrate := toMixedRate (k := k) (q := q) hW hV hT (by positivity : 0 ≤ 3*C₅*(κ*A₁))
      Hs.value.smooth Hs.directional
    have H₂ := Mixed.rate (f := fun p ↦ slabRate T (e p)) hW hV hT
      (Hrate.mono (by dsimp [k]; omega : m+1 ≤ k) le_rfl le_rfl)
    refine ((mixed_scale hs hv H₂ (r^3)⁻¹).congr (fun z hz ↦ ?_)).mono le_rfl le_rfl ?_
    · have ht' : (z.1.2,z.2) ∈ K := ⟨hz.1.2,hz.2⟩
      have hfar := norm_lower_of_scaledAnnulus hr₀ hz.1.1
      let J (t : ℝ) : ℝ³ × ℝ × P := (z.1.1,t,z.2)
      have hJ : ContDiff ℝ ∞ J := contDiff_const.prodMk (contDiff_id.prodMk contDiff_const)
      have hm : MapsTo J (Icc 0 T) (annulusAt r ×ˢ K) := fun _ ht ↦ ⟨hz.1.1,ht,hz.2⟩
      have hes : ContDiffOn ℝ ∞ (e z.2 z.1.1) (Icc 0 T) :=
        (Hs.value.smooth.comp (f := J) hJ.contDiffOn hm).congr (fun _ _ ↦ rfl)
      have heΦ : EqOn (Φ z.2 z.1.1)
          (fun t ↦ (∑ i, (inverseSquare z.1.1) i * momentAt i z.2 t) +
            (r^3)⁻¹ * e z.2 z.1.1 t) (Icc 0 T) := by
        intro t ht
        change ζ z.2 z.1.1 t * phaseIncrement L (γ · (t,z.2)) (g · (t,z.2)) z.1.1 = _
        rw [farCut hr hz.1.1 hz.2 ht,one_mul]
        exact phase_tail_eq hL hB hrB hAG hγJ hgJ (z := (z.1.1,t,z.2)) ⟨hz.1.1,ht,hz.2⟩
      have hRem := dipoleRemainder_exterior (T := T) (C := a) (a := (r^3)⁻¹)
        (q := fun i ↦ momentAt i z.2) (Φ := Φ z.2) (e := e z.2 z.1.1)
        hT ha ha' (fun i ↦ hCQ i z.2 hz.2) hes (by linarith) heΦ hz.1.2
      exact hRem
    · rw [abs_of_pos (by positivity)]
      have hc : 3*C₅ ≤ HR := by
        dsimp [HR]
        nlinarith [mul_nonneg hE hC₂,mul_nonneg (mul_nonneg (mul_nonneg (norm_nonneg I)
          (pow_nonneg (by norm_num : (0:ℝ) ≤ 2) (m+q))) hHC) hDS]
      exact (mul_le_mul_of_nonneg_left (mul_le_mul hc hκA (by positivity) hHR) (by positivity)).trans_eq
        (mul_comm _ _)
  have cover (x : ℝ³) : x ∈ U ∨ ∃ r > R, x ∈ annulusAt r := by
    by_cases h : ‖x‖ ≤ R
    · exact .inl (mem_ball_zero_iff.mpr (by linarith))
    · have h' := lt_of_not_ge h
      exact .inr ⟨‖x‖,h',point_in_scaledAnnulus (by linarith)⟩
  have hWs (i : Fin 3) : IsSmoothSlabFamily V T (W i) := by
    apply slabFamilySmooth
    apply smoothOn_of_slab_cover
    intro x
    rcases cover x with hx | ⟨r,hr,hx⟩
    · exact ⟨U,hU,hx,(HnearW i).smooth⟩
    · exact ⟨annulusAt r,annulusAt_open r,hx,(HfarW r hr i).smooth⟩
  have hΦs : IsSmoothSlabFamily V T Φ := by
    apply slabFamilySmooth
    apply smoothOn_of_slab_cover
    intro x
    rcases cover x with hx | ⟨r,hr,hx⟩
    · exact ⟨U,hU,hx,HnearΦ.smooth⟩
    · exact ⟨annulusAt r,annulusAt_open r,hx,(HfarPhase r hr).1⟩
  have hRs : IsSmoothSlabFamily V T Rest := by
    apply slabFamilySmooth
    apply smoothOn_of_slab_cover
    intro x
    rcases cover x with hx | ⟨r,hr,hx⟩
    · exact ⟨U,hU,hx,HnearR.smooth⟩
    · exact ⟨annulusAt r,annulusAt_open r,hx,(HfarRem r hr).smooth⟩
  refine ⟨fun i ↦ ⟨hWs i,?_⟩,hΦs,?_,c,Rest,hCs,hRs,?_,?_,?_⟩
  · intro j hj p hp v hv
    have H := weightedLocal (d := 3) (mul_nonneg hHW (by positivity)) hR
      ((HnearW i).mono (by dsimp [k]; omega : m+4 ≤ k) le_rfl le_rfl)
      (fun r hr ↦ HfarW r hr i) j hj p hp v hv
    intro l hl x t ht
    exact (H l hl x t ht).trans (by rw [← mul_assoc]; gcongr)
  · intro j hj p hp v hv
    constructor
    · intro i
      have H := weightedLocal (f := fun p x t ↦ slabDeriv (Φ p) i x t) (T := T) (m := m+4)
        (d := 3) (by positivity : 0 ≤ HP*G^3*A) hR
        (HnearΦ.spatial hU hV hT i) (fun r hr ↦ (HfarPhase r hr).2.1 i)
        j hj p hp v hv
      intro l hl x t ht
      have he : EqOn (uncurry (slabDeriv (paramJet V Φ j v p) i))
          (uncurry (paramJet V (fun p x t ↦ slabDeriv (Φ p) i x t) j v p)) (Slab (univ : Set ℝ³) T) :=
        fun z hz ↦ (parameterJet_spatial hV hT hΦs j v hp i z.1 hz.2).symm
      change ‖iteratedFDerivWithin ℝ l (uncurry (slabDeriv (paramJet V Φ j v p) i))
        (Slab (univ : Set ℝ³) T) (x,t)‖ ≤ _
      rw [he.iteratedFDerivWithin l (show (x,t) ∈ Slab (univ : Set ℝ³) T from ⟨mem_univ _,ht⟩)]
      exact (H l hl x t ht).trans (by rw [← mul_assoc,← mul_assoc]; gcongr)
    · intro l hl x t ht
      have H := weightedLocal (f := fun p ↦ slabRate T (Φ p)) (T := T) (m := m+4)
        (d := 2) (mul_nonneg hHT hBε) hR
        (HnearRate.mono (show m+4 ≤ k by dsimp [k]; omega) le_rfl
          (mul_le_mul_of_nonneg_right (by dsimp [HT]; linarith) hBε))
        (fun r hr ↦ (HfarPhase r hr).2.2) j hj p hp v hv l hl x t ht
      have he : EqOn (uncurry (slabRate T (paramJet V Φ j v p)))
          (uncurry (paramJet V (fun p ↦ slabRate T (Φ p)) j v p)) (Slab (univ : Set ℝ³) T) :=
        fun z hz ↦ (paramJet_slabRate hΦs hV hT j v hp z.1 hz.2).symm
      change ‖iteratedFDerivWithin ℝ l (uncurry (slabRate T (paramJet V Φ j v p)))
        (Slab (univ : Set ℝ³) T) (x,t)‖ ≤ _
      rw [he.iteratedFDerivWithin l (show (x,t) ∈ Slab (univ : Set ℝ³) T from ⟨mem_univ _,ht⟩)]
      rw [Real.sq_sqrt (by positivity : 0 ≤ 1+‖x‖^2)] at H
      refine H.trans ?_
      rw [show (2*R)^2*(HT*Bε) = ((2*R)^2*HT)*G^3*(ε*A) by dsimp [Bε]; ring]
      gcongr
  · intro i j hj p hp v hv l hl t ht
    have H := (hCmix i).bound j hj p hp v hv
    have Hb : FarPhase.Bounds (m+1) (Slab (univ : Set ℝ³) T)
        (fun z : X ↦ iteratedFDerivWithin ℝ j (fun q ↦ c i q z.2) V p v) (fun _ ↦ HC*Bε) :=
      FarPhase.Bounds.ofJetBound H
    have H' := (time_jet_bounds
      (f := fun t ↦ iteratedFDerivWithin ℝ j (fun q ↦ c i q t) V p v) hT Hb).2 l hl t ht
    exact H'.trans (by dsimp [Bε]; rw [← mul_assoc]; gcongr)
  · intro p hp x t ht
    change timeSecond T (Φ p x) t = _
    unfold Rest dipoleRemainder
    ring
  · intro j hj p hp v hv
    have H := weightedLocal (d := 3) (mul_nonneg hHR hBε) hR HnearR HfarRem j hj p hp v hv
    intro l hl x t ht
    refine (H l hl x t ht).trans ?_
    rw [show (2*R)^3*(HR*Bε) = ((2*R)^3*HR)*G^3*(ε*A) by dsimp [Bε]; ring]
    gcongr

end GPFilament
