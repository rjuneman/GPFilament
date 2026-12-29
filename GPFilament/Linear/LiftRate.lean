/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.LiftRateBudget
public import GPFilament.Linear.LiftRatePairings
public import GPFilament.Linear.LiftRateConnectionBound
public import GPFilament.Linear.LiftRateSecondPairing
public import GPFilament.Linear.LiftRateMaterialBound
public import GPFilament.Linear.LiftRateJacobiDecomposition
public import GPFilament.Linear.LiftRateCommutatorBound
import GPFilament.Linear.MovingOperator
import GPFilament.Linear.ProjectionsAuxiliary
import GPFilament.Linear.RegionalGeometry
import GPFilament.Linear.RegionalAuxiliary

/-! # Reduction of the two lift rate bounds to the material pairings -/

@[expose] public noncomputable section

open Set Function MeasureTheory
open scoped ContDiff InnerProductSpace

namespace GPFilament.LiftRate

open Moving

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-- The derivative of the connection fits the diagonal coefficient energy. -/
theorem connection_rate_energy_bound {w : ℝ → ℝ} (hw : IsVortexProfile w) (K : ℝ) (P : ℕ) :
    ∃ C ≥ 0, ∃ ε₀ > 0, ∀ {B μ}
      (_H : ∀ t ∈ Icc 0 B.T, IsLiftBackground w K P B μ t) {t : ℝ} (_ht : t ∈ Icc 0 B.T)
      {a : ℝ → ℝ²}, ContDiff ℝ ∞ a → Periodic a B.L → B.d ≤ 1 → B.ε ≤ ε₀ →
      1 ≤ |Real.log B.ε| → |derivWithin (connection B a) (Icc 0 B.T) t| ≤ C * energy B a := by
  obtain ⟨C,hC,ε₀,hε₀,hConn⟩ := connection_rate_bound hw K P
  refine ⟨C,hC,ε₀,hε₀,?_⟩
  intro B μ H t ht a ha hp hd he hlog
  have Ht := H t ht
  have he₀ := Ht.scales.2.2.2.1.le
  have hL := Ht.scales.1.le
  have hc : 0 ≤ B.c := by unfold FilamentData.c; positivity
  have ha₀ := Projections.coeffSq_nonneg he₀ hL a
  have hda₀ := Projections.coeffSq_nonneg he₀ hL (fun s ↦ B.ε • deriv a s)
  have hE : B.c * B.coeffSq a ≤ energy B a := by
    unfold energy
    exact (le_mul_of_one_le_left (mul_nonneg hc ha₀) hlog).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hda₀) (abs_nonneg _))
  exact (hConn H ht ha hp hd he).trans
    (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hE hC)

/-- The diagonal needs the two paired Jacobi estimates and the connection derivative.
The mixed identity uses the dual estimates and the form against the material lift. -/
theorem lift_rate_from_pairings {w K P B μ}
    (H : ∀ t ∈ Icc 0 B.T, IsLiftBackground w K P B μ t) {t : ℝ} (ht : t ∈ Icc 0 B.T)
    {a : ℝ → ℝ²} (ha : ContDiff ℝ ∞ a) (hp : Periodic a B.L) (C : ℝ) :
    let Z := timeLift B a
    let J := LiftStatic.jacobiSource B a
    let DJ := fun x ↦ movingDeriv B.T B.Y B.θ J x t
    let DZ := fun x ↦ Complex.I * (B.c : ℂ) * movingDeriv B.T B.Y B.θ Z x t
    let E := energy B a
    let b := movingForm B.c (B.V · t) (B.Y · t) (B.θ · t)
    let r := formRate B.c B.T B.V B.Y B.θ t
    |∫ x, ⟪DJ x,B.lift t a x⟫_ℝ| ≤ C * E →
    |∫ x, ⟪J x t,Z x t⟫_ℝ| ≤ C * E →
    |derivWithin (connection B a) (Icc 0 B.T) t| ≤ C * E →
    (∀ {u : ℝ³ → ℂ}, IsSobolevSmooth u →
      |∫ x, ⟪DJ x,u x⟫_ℝ| + |∫ x, ⟪DZ x,u x⟫_ℝ| + |b (Z · t) u| ≤
        C * (B.auxEnergy t w u + E)) →
    |r (B.lift t a)| ≤ 3*C*E ∧
      ∀ {u : ℝ³ → ℂ}, IsSobolevSmooth u →
        |r (fun x ↦ B.lift t a x + u x) - r (B.lift t a) - r u| ≤
          2*C*(B.auxEnergy t w u + E) := by
  intro Z J DJ DZ E b r hDj hJz hC hMixed
  have Ht := H t ht
  have hT := Ht.toIsMovingTube.positive.2.1
  constructor
  · have he := lift_rate_diagonal_identity H ht ha hp
    change r (B.lift t a) = (∫ x, ⟪DJ x,B.lift t a x⟫_ℝ) -
      (∫ x, ⟪J x t,Z x t⟫_ℝ) + derivWithin (connection B a) (Icc 0 B.T) t at he
    rw [he]
    exact ((abs_add_le ..).trans (add_le_add (abs_sub ..) le_rfl)).trans
      ((add_le_add (add_le_add hDj hJz) hC).trans_eq (by ring))
  · intro u hu
    have hh := lift_slab Ht ha hp
    have hJ := jacobiSource_slab H ht ha hp
    have hZ := timeLift_slab Ht ha hp
    have hDi := l1_inner (movingDeriv_firstOrder hT Ht.data ht hJ).value (l2 hu)
    have hZi := l1_inner ((movingDeriv_firstOrder hT Ht.data ht hZ).value.const_mul
      (Complex.I * (B.c : ℂ))) (l2 hu)
    have h := (formRate_polar (c := B.c) hT Ht.data hh ht hu).2
    change (r (fun x ↦ B.lift t a x + u x) - r (B.lift t a) - r u)/2 =
      (∫ x, ⟪movingDeriv B.T B.Y B.θ (liftOperator B a) x t,u x⟫_ℝ) - b (Z · t) u at h
    have he (x : ℝ³) : movingDeriv B.T B.Y B.θ (liftOperator B a) x t = DJ x + DZ x :=
      movingDeriv_liftOperator_eq H ha hp ht x
    simp_rw [he,inner_add_left] at h
    rw [integral_add hDi hZi] at h
    have hδ := ((abs_sub ..).trans (add_le_add (abs_add_le ..) le_rfl)).trans (hMixed hu)
    rw [← h,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)] at hδ
    exact ((div_le_iff₀ (by norm_num : (0:ℝ) < 2)).mp hδ).trans_eq (by ring)

/-- Eliminate the connection and the twice-differentiated lift from the remaining pairing estimates. -/
theorem lift_rate_from_jacobi_and_material_form {w : ℝ → ℝ} (hw : IsVortexProfile w) (K : ℝ) (P : ℕ) :
    ∃ d₀ > 0, ∀ d ∈ Ioc 0 d₀, ∃ C ≥ 0, ∃ ε₀ > 0, ∀ {B μ}
      (_H : ∀ t ∈ Icc 0 B.T, IsLiftBackground w K P B μ t) {t : ℝ} (_ht : t ∈ Icc 0 B.T)
      {a : ℝ → ℝ²}, ContDiff ℝ ∞ a → Periodic a B.L → B.d = d → B.ε ≤ ε₀ →
      ∀ J ≥ 0, let Z := timeLift B a
      let S := LiftStatic.jacobiSource B a
      let DS := fun x ↦ movingDeriv B.T B.Y B.θ S x t
      let E := energy B a
      let b := movingForm B.c (B.V · t) (B.Y · t) (B.θ · t)
      let r := formRate B.c B.T B.V B.Y B.θ t
      |∫ x, ⟪DS x,B.lift t a x⟫_ℝ| ≤ J*E →
      |∫ x, ⟪S x t,Z x t⟫_ℝ| ≤ J*E →
      (∀ {u : ℝ³ → ℂ}, IsSobolevSmooth u → |∫ x, ⟪DS x,u x⟫_ℝ| + |b (Z · t) u| ≤
        J*(B.auxEnergy t w u+E)) →
      |r (B.lift t a)| ≤ 3*(J+C)*E ∧
        ∀ {u : ℝ³ → ℂ}, IsSobolevSmooth u →
          |r (fun x ↦ B.lift t a x+u x)-r (B.lift t a)-r u| ≤ 2*(J+C)*(B.auxEnergy t w u+E) := by
  obtain ⟨D,hD,e₁,he₁,hConn⟩ := connection_rate_energy_bound hw K P
  obtain ⟨d₀,hd₀,hSecond⟩ := second_material_pairing_bound hw K P
  obtain ⟨m,hm,hM⟩ := Regional.lower_V_off_core hw
  refine ⟨min 1 d₀,lt_min zero_lt_one hd₀,?_⟩
  intro d hd
  obtain ⟨M,hM₀,e₂,he₂,hPair⟩ := hSecond d ⟨hd.1,hd.2.trans (min_le_right _ _)⟩
  let e := min (1/4) (min (Real.exp (-1)) (min e₁ e₂))
  refine ⟨D+M,add_nonneg hD hM₀,e,lt_min (by norm_num) (lt_min (Real.exp_pos _) (lt_min he₁ he₂)),?_⟩
  intro B μ H t ht a ha hp hBd he J hJ Z S DS E b r hPair₁ hPair₂ hMixed
  have Ht := H t ht
  have Hs := Ht.toIsRateBackground.toIsStaticBackground
  have he₀ := Ht.scales.2.2.2.1
  have heq : B.ε ≤ 1/4 := he.trans (min_le_left _ _)
  have hε₁ : B.ε ≤ 1 := heq.trans (by norm_num)
  have hm' : B.ε^(3/4:ℝ) ≤ 1/2 := by
    calc
      _ ≤ B.ε^(1/2:ℝ) := Real.rpow_le_rpow_of_exponent_ge he₀ hε₁ (by norm_num)
      _ = √B.ε := (Real.sqrt_eq_rpow _).symm
      _ ≤ 1/2 := (Real.sqrt_le_sqrt heq).trans_eq (by norm_num)
  have hd' : B.d ≤ 1 := hBd.trans_le (hd.2.trans (min_le_left _ _))
  have hlog : 1 ≤ |Real.log B.ε| := by
    have hε := he.trans ((min_le_right _ _).trans (min_le_left _ _))
    have h := Real.log_le_log he₀ hε
    rw [Real.log_exp] at h
    exact (by linarith : 1 ≤ -Real.log B.ε).trans (neg_le_abs _)
  have hE : 0 ≤ E := energy_nonneg Hs a
  have hConn' := hConn H ht ha hp hd' (he.trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _)))) hlog
  have hSecond' {u : ℝ³ → ℂ} (hu : IsSobolevSmooth u) :=
    (hPair H ht ha hp hBd (he.trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_right _ _)))) hu).trans
      (mixed_pairing_young Hs hm (hM Hs hm') hM₀ hlog a hu.1)
  have hC : 0 ≤ D+M := add_nonneg hD hM₀
  refine lift_rate_from_pairings H ht ha hp (J+(D+M))
    (hPair₁.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hC) hE))
    (hPair₂.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hC) hE))
    (hConn'.trans (mul_le_mul_of_nonneg_right (by linarith) hE)) ?_
  intro u hu
  have h₀ := hMixed hu
  have h₁ := hSecond' hu
  have hU := Regional.auxEnergy_nonneg Hs u
  change |∫ x, ⟪DS x,u x⟫_ℝ| + |∫ x, ⟪secondMaterialSource B a t x,u x⟫_ℝ| + |b (Z · t) u| ≤ _
  change |∫ x, ⟪secondMaterialSource B a t x,u x⟫_ℝ| ≤ M * (B.auxEnergy t w u+E) at h₁
  nlinarith only [h₀,h₁,mul_nonneg hD (add_nonneg hU hE)]

/-- The two form-rate estimates reduce to pairings of the differentiated Jacobi source. -/
theorem lift_rate_from_jacobi {w : ℝ → ℝ} (hw : IsVortexProfile w) (K : ℝ) (P : ℕ) :
    ∃ d₀ > 0, ∀ d ∈ Ioc 0 d₀, ∃ C ≥ 0, ∃ ε₀ > 0, ∀ {B μ}
      (_H : ∀ t ∈ Icc 0 B.T, IsLiftBackground w K P B μ t) {t : ℝ} (_ht : t ∈ Icc 0 B.T)
      {a : ℝ → ℝ²}, ContDiff ℝ ∞ a → Periodic a B.L → B.d = d → B.ε ≤ ε₀ →
      ∀ J ≥ 0, let S := LiftStatic.jacobiSource B a
      let DS := fun x ↦ movingDeriv B.T B.Y B.θ S x t
      let E := energy B a
      let r := formRate B.c B.T B.V B.Y B.θ t
      |∫ x, ⟪DS x,B.lift t a x⟫_ℝ| ≤ J*E →
      (∀ {u : ℝ³ → ℂ}, IsSobolevSmooth u → |∫ x, ⟪DS x,u x⟫_ℝ| ≤
        J*(B.auxEnergy t w u+E)) →
      |r (B.lift t a)| ≤ 3*(J+C)*E ∧
        ∀ {u : ℝ³ → ℂ}, IsSobolevSmooth u →
          |r (fun x ↦ B.lift t a x + u x)-r (B.lift t a)-r u| ≤ 2*(J+C)*(B.auxEnergy t w u+E) := by
  obtain ⟨ds,hds,hMain⟩ := lift_rate_from_jacobi_and_material_form hw K P
  obtain ⟨dm,hdm,hForm⟩ := material_form_bound hw K P
  refine ⟨min ds dm,lt_min hds hdm,?_⟩
  intro d hd
  obtain ⟨C,hC,e,he,hR⟩ := hMain d ⟨hd.1,hd.2.trans (min_le_left _ _)⟩
  obtain ⟨M,hM,f,hf,hF⟩ := hForm d ⟨hd.1,hd.2.trans (min_le_right _ _)⟩
  refine ⟨M+C,add_nonneg hM hC,min e f,lt_min he hf,?_⟩
  intro B μ H t ht a ha hp hBd hε J hJ S DS E r h₁ h₃
  have hE := energy_nonneg (H t ht).toIsRateBackground.toIsStaticBackground a
  have hJ' : J ≤ J+M := le_add_of_nonneg_right hM
  have hM' : M ≤ J+M := le_add_of_nonneg_left hJ
  obtain ⟨hF₁,hF₂⟩ := hF H ht hBd (hε.trans (min_le_right _ _)) ha hp
  have h := hR H ht ha hp hBd (hε.trans (min_le_left _ _)) (J+M) (add_nonneg hJ hM)
    (h₁.trans (mul_le_mul_of_nonneg_right hJ' hE)) (hF₁.trans (mul_le_mul_of_nonneg_right hM' hE))
    (fun {_} hu ↦ (add_le_add (h₃ hu) (hF₂ hu)).trans_eq (by ring))
  simpa only [add_assoc] using h

/-- It suffices to bound the first material derivative of the spatial and frame commutators. -/
theorem lift_rate_from_commutators {w : ℝ → ℝ} (hw : IsVortexProfile w) (K : ℝ) (P : ℕ) :
    ∃ d₀ > 0, ∀ d ∈ Ioc 0 d₀, ∃ C ≥ 0, ∃ ε₀ > 0, ∀ {B μ}
      (_H : ∀ t ∈ Icc 0 B.T, IsLiftBackground w K P B μ t) {t : ℝ} (_ht : t ∈ Icc 0 B.T)
      {a : ℝ → ℝ²}, ContDiff ℝ ∞ a → Periodic a B.L → B.d = d → B.ε ≤ ε₀ →
      ∀ J ≥ 0, let S := jacobiComm B a
      let DS := fun x ↦ movingDeriv B.T B.Y B.θ S x t
      let E := energy B a
      let r := formRate B.c B.T B.V B.Y B.θ t
      |∫ x, ⟪DS x,B.lift t a x⟫_ℝ| ≤ J*E →
      (∀ {u : ℝ³ → ℂ}, IsSobolevSmooth u → |∫ x, ⟪DS x,u x⟫_ℝ| ≤
        J*(B.auxEnergy t w u+E)) →
      |r (B.lift t a)| ≤ 3*(J+C)*E ∧
        ∀ {u : ℝ³ → ℂ}, IsSobolevSmooth u →
          |r (fun x ↦ B.lift t a x + u x)-r (B.lift t a)-r u| ≤ 2*(J+C)*(B.auxEnergy t w u+E) := by
  obtain ⟨ds,hds,hMain⟩ := lift_rate_from_jacobi hw K P
  obtain ⟨dr,hdr,hRes⟩ := residual_rate_pairings hw K P
  refine ⟨min ds dr,lt_min hds hdr,?_⟩
  intro d hd
  obtain ⟨C,hC,e,he,hR⟩ := hMain d ⟨hd.1,hd.2.trans (min_le_left _ _)⟩
  obtain ⟨M,hM,f,hf,hF⟩ := hRes d ⟨hd.1,hd.2.trans (min_le_right _ _)⟩
  refine ⟨M+C,add_nonneg hM hC,min e f,lt_min he hf,?_⟩
  intro B μ H t ht a ha hp hBd hε J hJ S DS E r h₁ h₃
  have Ht := H t ht
  have hT := Ht.toIsMovingTube.positive.2.1
  have hLift := slab_smooth_slice hT (lift_slab Ht ha hp) ht
  obtain ⟨hF₁,_,hF₃⟩ := hF H ht hBd (hε.trans (min_le_right _ _)) ha hp
  have h := hR H ht ha hp hBd (hε.trans (min_le_left _ _)) (J+M) (add_nonneg hJ hM) ?_ ?_
  · simpa only [add_assoc] using h
  · rw [(jacobi_pairings_eq_comm_add H ht ha hp hLift).1]
    exact ((abs_add_le ..).trans (add_le_add h₁ hF₁)).trans_eq (by ring)
  · intro u hu
    rw [(jacobi_pairings_eq_comm_add H ht ha hp hu).1]
    exact ((abs_add_le ..).trans (add_le_add (h₃ hu) (hF₃ hu))).trans_eq (by ring)

end GPFilament.LiftRate

namespace GPFilament

open LiftRate Moving

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-- L11, L12 (`linear-eq-dotdiagonal`, `linear-eq-dotmixed`): the coefficient derivative of the form on the lifts, for a coefficient `a` that does not depend on the time. -/
theorem lift_rate {w : ℝ → ℝ} (hw : IsVortexProfile w) (K : ℝ) (P : ℕ) : ∃ d₀ > 0, ∀ d ∈ Ioc 0 d₀, ∃ C, ∃ ε₀ > 0, ∀ {B : FilamentData} {μ : ℝ → ℝ² → ℝ → ℂ},
    (∀ t ∈ Icc 0 B.T, IsLiftBackground w K P B μ t) → B.d = d → B.ε ≤ ε₀ → ∀ t ∈ Icc 0 B.T, ∀ {a : ℝ → ℝ²}, ContDiff ℝ ∞ a → Periodic a B.L →
      let E : ℝ := |Real.log B.ε| * (B.coeffSq (fun s ↦ B.ε • deriv a s) + B.c * B.coeffSq a)
      let 𝔯 : (ℝ³ → ℂ) → ℝ := formRate B.c B.T B.V B.Y B.θ t
      |𝔯 (B.lift t a)| ≤ C * E ∧ ∀ {u : ℝ³ → ℂ}, IsSobolevSmooth u → |𝔯 (fun x ↦ B.lift t a x + u x) - 𝔯 (B.lift t a) - 𝔯 u| ≤ C * (B.auxEnergy t w u + E) := by
  obtain ⟨ds,hds,hMain⟩ := lift_rate_from_commutators hw K P
  obtain ⟨dj,hdj,hJacobi⟩ := commutator_rate_pairings hw K P
  refine ⟨min ds dj,lt_min hds hdj,?_⟩
  intro d hd
  obtain ⟨C,hC,e,he,hApply⟩ := hMain d ⟨hd.1,hd.2.trans (min_le_left _ _)⟩
  obtain ⟨J,hJ,f,hf,hPair⟩ := hJacobi d ⟨hd.1,hd.2.trans (min_le_right _ _)⟩
  refine ⟨3*(J+C),min e f,lt_min he hf,?_⟩
  intro B μ H hBd he t ht a ha hp E r
  obtain ⟨h₁,h₂⟩ := hPair H ht hBd (he.trans (min_le_right _ _)) ha hp
  obtain ⟨hD,hM⟩ := hApply H ht ha hp hBd (he.trans (min_le_left _ _)) J hJ h₁ h₂
  refine ⟨hD,?_⟩
  intro u hu
  refine (hM hu).trans ?_
  have Hs := (H t ht).toIsRateBackground.toIsStaticBackground
  have h := add_nonneg (Regional.auxEnergy_nonneg Hs u) (energy_nonneg Hs a)
  exact mul_le_mul_of_nonneg_right (by nlinarith only [hC,hJ] : 2*(J+C) ≤ 3*(J+C)) h

end GPFilament

end
