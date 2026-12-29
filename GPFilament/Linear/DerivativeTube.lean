/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.RegionalIntegratedWeights

/-! # Integrating estimates on the normal discs -/

@[expose] public noncomputable section

open MeasureTheory Set Metric Function
open scoped ContDiff

namespace GPFilament.Derivative

open Regional Exterior

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

abbrev tubeSet (B : FilamentData) (t : ℝ) : Set ℝ³ := {x | B.dist t x < B.R}
abbrev headSet (B : FilamentData) (t : ℝ) : Set ℝ³ := {x | B.dist t x < 4*B.r₁}

abbrev energy (B : FilamentData) (t : ℝ) (w : ℝ → ℝ) (h : ℝ³ → ℂ) : ℝ :=
  B.transverseEnergy t w h+B.longForm t h

abbrev headDiscMass (B : FilamentData) (t : ℝ) (w : ℝ → ℝ) (h : ℝ³ → ℂ) : ℝ :=
  B.ε⁻¹*(∫ s in (0:ℝ)..B.L, ∫ y in ball (0:ℝ²) (4*B.r₁), ‖B.reduced t w h s y‖^2)

def headWeight (B : FilamentData) (z : ℝ² → ℂ) : ℝ² → ℝ :=
  (ball (0:ℝ²) (4*B.r₁)).indicator (fun y ↦ ‖z y‖^2)

variable {w : ℝ → ℝ} {K : ℝ} {B : FilamentData} {t : ℝ}

theorem tubeSet_measurable : MeasurableSet (tubeSet B t) :=
  (isOpen_lt (continuous_axisDist (B.curve t)) continuous_const).measurableSet

theorem headSet_measurable : MeasurableSet (headSet B t) :=
  (isOpen_lt (continuous_axisDist (B.curve t)) continuous_const).measurableSet

theorem energy_nonneg (H : IsStaticBackground w K B t) (h : ℝ³ → ℂ) : 0 ≤ energy B t w h :=
  add_nonneg (transverseEnergy_nonneg H h) (longForm_nonneg H h)

theorem headDiscMass_nonneg (H : IsStaticBackground w K B t) (h : ℝ³ → ℂ) :
    0 ≤ headDiscMass B t w h := mul_nonneg (inv_nonneg.mpr (scales H).2.1.le)
      (intervalIntegral.integral_nonneg H.scales.1.le fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)

theorem headWeight_integrable (H : IsStaticBackground w K B t) (hw : IsVortexProfile w)
    (he : B.ε^(3/4:ℝ) ≤ 1/2) {h : ℝ³ → ℂ} (hh : ContDiff ℝ ∞ h) :
    let S := ball (0:ℝ²) B.R
    let z := B.reduced t w h
    (∀ s ∈ Icc 0 B.L, IntegrableOn (headWeight B (z s)) S) ∧
      IntervalIntegrable (fun s ↦ ∫ y in S, headWeight B (z s) y) volume 0 B.L ∧
      (∫ s in (0:ℝ)..B.L, ∫ y in S, headWeight B (z s) y) =
        ∫ s in (0:ℝ)..B.L, ∫ y in ball (0:ℝ²) (4*B.r₁), ‖z s y‖^2 := by
  intro S z
  let A := ball (0:ℝ²) (4*B.r₁)
  have hR₄ : 4*B.r₁ ≤ B.R := by linarith [(scales H).2.2.2.2.2,(scales H).2.2.1]
  have hSA : S ∩ A = A := inter_eq_right.mpr (ball_subset_ball hR₄)
  obtain ⟨Z,hZ,hZZ⟩ := extend_reduced H hw he hh
  have hM : Continuous (fun p : ℝ × ℝ² ↦ ‖Z p‖^2) := hZ.continuous.norm.pow 2
  have hEq (s : ℝ) : EqOn (fun y ↦ ‖Z (s,y)‖^2) (fun y ↦ ‖z s y‖^2) A :=
    fun y hy ↦ congrArg (fun u : ℂ ↦ ‖u‖^2) (hZZ s (ball_subset_closedBall (ball_subset_ball hR₄ hy)))
  have hInt (s : ℝ) : (∫ y in S, headWeight B (z s) y) = ∫ y in A, ‖z s y‖^2 := by
    unfold headWeight
    rw [indicator_disc_integral measurableSet_ball measurableSet_ball,hSA]
  have hrewrite (s : ℝ) : (∫ y in S, headWeight B (z s) y) = ∫ y in A, ‖Z (s,y)‖^2 :=
    (hInt s).trans (setIntegral_congr_fun measurableSet_ball (hEq s)).symm
  refine ⟨?_,?_,congrArg (fun f : ℝ → ℝ ↦ ∫ s in (0:ℝ)..B.L, f s) (funext hInt)⟩
  · intro s _
    unfold headWeight
    rw [integrableOn_indicator_iff measurableSet_ball.nullMeasurableSet,inter_comm A S,hSA]
    exact (DiscCoercivity.continuous_integrable_ball
      (hM.comp (continuous_const.prodMk continuous_id)) _).congr_fun (hEq s) measurableSet_ball
  · rw [funext hrewrite]
    exact (continuous_ballIntegral hM (4*B.r₁)).intervalIntegrable _ _

set_option maxHeartbeats 1000000 in
theorem tube_control (hw : IsVortexProfile w) (K : ℝ) :
    ∃ C ≥ 0, ∀ {B : FilamentData} {t : ℝ}, IsStaticBackground w K B t →
      B.ε^(3/4:ℝ) ≤ 1/2 → ∀ {h : ℝ³ → ℂ}, IsSobolevSmooth h →
      IntervalIntegrable (fun s ↦ splitEnergy w B.R (B.reduced t w h s)) volume 0 B.L →
      ∀ {f : ℝ³ → ℝ}, Continuous f → (∀ x, 0 ≤ f x) →
      ∀ {p q r m : ℝ}, 0 ≤ p → 0 ≤ q → 0 ≤ r → 0 ≤ m →
      (∀ s y, ‖y‖ < B.R → f (B.point t s y) ≤ p*tangentialDensity B t h s y +
        q*coreErrorDensity B (B.reduced t w h s) y + r*phaseErrorDensity w (B.reduced t w h s) y +
          m*headWeight B (B.reduced t w h s) y) →
      (∫ x in tubeSet B t, f x) ≤ C*((p+q+r)*energy B t w h+(q+m)*headDiscMass B t w h) := by
  obtain ⟨D,hD,hDisc⟩ := disc_error_weight_bounds hw
  obtain ⟨a,ha,hA⟩ := lower_V_off_core hw
  let C := 3+2*|K| *(1+D)
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  intro B t H he h hh hEi f hf hfn p q r m hp hq hr hm hb
  let S := ball (0:ℝ²) B.R
  let z := B.reduced t w h
  let J (s : ℝ) (y : ℝ²) := jac B t (s,y)*f (B.point t s y)
  let T := tangentialDensity B t h
  let G (s : ℝ) := coreErrorDensity B (z s)
  let P (s : ℝ) := phaseErrorDensity w (z s)
  let M (s : ℝ) := headWeight B (z s)
  let hd := (3/2:ℝ)*lam B t
  have hL := H.scales.1.le
  have hR := (scales H).2.2.2.1
  have hRR : B.R ≤ radius B := by rw [(scales H).2.2.2.2.1]; linarith
  have hhd : 0 ≤ hd := by dsimp [hd]; positivity [H.tube.framed.pos]
  have hc : Continuous (fun u : ℝ × ℝ² ↦ J u.1 u.2) :=
    (tubeJacobian_continuous H.tube.framed).mul (hf.comp (point_smooth H).continuous)
  have hblock : IntegrableOn (fun u : ℝ × ℝ² ↦ J u.1 u.2) (Ico 0 B.L ×ˢ S) := by
    exact (hc.continuousOn.integrableOn_compact (isCompact_Icc.prod (isCompact_closedBall _ _))).mono_set
      (prod_mono Ico_subset_Icc_self ball_subset_closedBall)
  have hJ : IntervalIntegrable (fun s ↦ ∫ y in S, J s y) volume 0 B.L :=
    intervalIntegrable_closed_discs hL hc.continuousOn
  obtain ⟨hTs,hTi,hTb⟩ := tube_tangential_mass H ha (hA H he) hh
  obtain ⟨hGP,hGi,hPi,_⟩ := error_weights_integrable hw H he hh.1
  obtain ⟨hMs,hMi,hMb⟩ := headWeight_integrable H hw he hh.1
  have hSlice (s : ℝ) (hs : s ∈ Icc 0 B.L) :
      (∫ y in S, J s y) ≤ hd*(p*(∫ y in S, T s y)+q*(∫ y in S, G s y)+
        r*(∫ y in S, P s y)+m*(∫ y in S, M s y)) := by
    obtain ⟨hGs,hPs,_⟩ := hGP s hs
    have h₁ : IntegrableOn (fun y ↦ p*T s y) S := (hTs s hs).const_mul p
    have h₂ : IntegrableOn (fun y ↦ q*G s y) S := hGs.const_mul q
    have h₃ : IntegrableOn (fun y ↦ r*P s y) S := hPs.const_mul r
    have h₄ : IntegrableOn (fun y ↦ m*M s y) S := (hMs s hs).const_mul m
    have h₁₂ : IntegrableOn (fun y ↦ p*T s y+q*G s y) S := h₁.add h₂
    have h₁₂₃ : IntegrableOn (fun y ↦ p*T s y+q*G s y+r*P s y) S := h₁₂.add h₃
    have hfInt : IntegrableOn (J s) S := slice_closed_integrable hs hc.continuousOn
    calc
      _ ≤ ∫ y in S, hd*(p*T s y+q*G s y+r*P s y+m*M s y) :=
        setIntegral_mono_on hfInt ((h₁₂₃.add h₄).const_mul hd) measurableSet_ball fun y hy ↦ by
          have hJac := tubeJacobian_bounds H.tube (s,y) ((mem_ball_zero_iff.mp hy).le.trans hRR)
          exact mul_le_mul hJac.2 (hb s y (mem_ball_zero_iff.mp hy)) (hfn _) hhd
      _ = _ := by
        rw [integral_const_mul,integral_add h₁₂₃ h₄,integral_add h₁₂ h₃,integral_add h₁ h₂]
        simp only [integral_const_mul]
  change (∫ x in {x | axisDist (B.curve t) x < B.R}, f x) ≤ _
  rw [integral_tube_nested H.tube hR hRR hblock,integral_Ico_eq_interval hL]
  change (∫ s in (0:ℝ)..B.L, ∫ y in S, J s y) ≤ _
  have hTi' := hTi.const_mul p
  have hGi' := hGi.const_mul q
  have hPi' := hPi.const_mul r
  have hMi' := hMi.const_mul m
  have hi := intervalIntegral.integral_mono_on hL hJ
    ((((hTi'.add hGi').add hPi').add hMi').const_mul hd) hSlice
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add ((hTi'.add hGi').add hPi') hMi',
    intervalIntegral.integral_add (hTi'.add hGi') hPi',intervalIntegral.integral_add hTi' hGi',
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at hi
  obtain ⟨hGb,hPb⟩ := hDisc H he hh.1 hEi
  let N := B.transverseEnergy t w h
  let L := B.longForm t h
  let A := headDiscMass B t w h
  let I := ∫ s in (0:ℝ)..B.L, splitEnergy w B.R (z s)
  let U := ∫ s in (0:ℝ)..B.L, ∫ y in ball (0:ℝ²) (4*B.r₁), ‖z s y‖^2
  have hrw : lam B t*I ≤ |K| *N := by
    have hI : B.ε⁻¹*I ≤ N := by
      change inEnergy B t w h ≤ B.transverseEnergy t w h
      rw [transverseEnergy_eq]
      exact le_add_of_nonneg_right (outEnergy_nonneg B t h)
    calc
      _ = speed B.γ t*(B.ε⁻¹*I) := by unfold lam; ring
      _ ≤ _ := mul_le_mul (H.speed_mem.2.trans (le_abs_self K)) hI (inEnergy_nonneg H h) (abs_nonneg _)
  have hMu : lam B t*U ≤ |K| *A := by
    calc
      _ = speed B.γ t*A := by unfold lam A headDiscMass U; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (H.speed_mem.2.trans (le_abs_self _)) (headDiscMass_nonneg H h)
  have hQ : lam B t*(∫ s in (0:ℝ)..B.L, ∫ y in S, G s y) ≤ D*(|K| *N+|K| *A) := by
    refine (mul_le_mul_of_nonneg_left hGb H.tube.framed.pos.le).trans ?_
    calc
      _ = D*(lam B t*I+lam B t*U) := by change lam B t*(D*(I+U)) = _; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add hrw hMu) hD
  have hP : lam B t*(∫ s in (0:ℝ)..B.L, ∫ y in S, P s y) ≤ D*(|K| *N) := by
    refine (mul_le_mul_of_nonneg_left hPb H.tube.framed.pos.le).trans ?_
    calc
      _ = D*(lam B t*I) := by change lam B t*(D*I) = _; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hrw hD
  have hM : lam B t*(∫ s in (0:ℝ)..B.L, ∫ y in S, M s y) ≤ |K| *A := by rw [hMb]; exact hMu
  have hN := transverseEnergy_nonneg H h
  have hLong := longForm_nonneg H h
  have hF := headDiscMass_nonneg H h
  have hk := abs_nonneg K
  refine hi.trans ?_
  dsimp only [hd]
  change _ ≤ C*((p+q+r)*(N+L)+(q+m)*A)
  have hTC := mul_le_mul_of_nonneg_left hTb (show 0 ≤ (3/2:ℝ)*p by positivity)
  have hQC := mul_le_mul_of_nonneg_left hQ (show 0 ≤ (3/2:ℝ)*q by positivity)
  have hPC := mul_le_mul_of_nonneg_left hP (show 0 ≤ (3/2:ℝ)*r by positivity)
  have hMC := mul_le_mul_of_nonneg_left hM (show 0 ≤ (3/2:ℝ)*m by positivity)
  let E := N+L
  have hNE : N ≤ E := le_add_of_nonneg_right hLong
  have hLE : L ≤ E := le_add_of_nonneg_left hN
  have hC₁ : 3 ≤ C := le_add_of_nonneg_right (by positivity)
  have hC₂ : (3/2:ℝ)*|K| *D ≤ C := by dsimp [C]; nlinarith only [hk,mul_nonneg hk hD]
  have hC₃ : (3/2:ℝ)*|K| ≤ C := by dsimp [C]; nlinarith only [hk,mul_nonneg hk hD]
  have hPterm : 3*(p*L) ≤ C*(p*E) :=
    mul_le_mul hC₁ (mul_le_mul_of_nonneg_left hLE hp) (mul_nonneg hp hLong) (hC₁.trans' (by norm_num))
  have hQterm : (3/2:ℝ)*|K| *D*((q+r)*N+q*A) ≤ C*((q+r)*E+q*A) :=
    mul_le_mul hC₂ (add_le_add (mul_le_mul_of_nonneg_left hNE (add_nonneg hq hr)) le_rfl)
      (add_nonneg (mul_nonneg (add_nonneg hq hr) hN) (mul_nonneg hq hF)) (hC₁.trans' (by norm_num))
  have hMterm : (3/2:ℝ)*|K| *(m*A) ≤ C*(m*A) := mul_le_mul_of_nonneg_right hC₃ (mul_nonneg hm hF)
  calc
    _ = (3/2:ℝ)*p*(lam B t*(∫ s in (0:ℝ)..B.L, ∫ y in S, T s y)) +
        (3/2:ℝ)*q*(lam B t*(∫ s in (0:ℝ)..B.L, ∫ y in S, G s y)) +
        (3/2:ℝ)*r*(lam B t*(∫ s in (0:ℝ)..B.L, ∫ y in S, P s y)) +
        (3/2:ℝ)*m*(lam B t*(∫ s in (0:ℝ)..B.L, ∫ y in S, M s y)) := by ring
    _ ≤ _ := add_le_add (add_le_add (add_le_add hTC hQC) hPC) hMC
    _ = 3*(p*L) + (3/2:ℝ)*|K| *D*((q+r)*N+q*A) + (3/2:ℝ)*|K| *(m*A) := by ring
    _ ≤ C*(p*E)+C*((q+r)*E+q*A)+C*(m*A) := add_le_add (add_le_add hPterm hQterm) hMterm
    _ = C*((p+q+r)*(N+L)+(q+m)*A) := by dsimp only [E]; ring

end GPFilament.Derivative

end
