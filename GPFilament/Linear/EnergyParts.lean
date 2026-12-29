/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.Regional
public import GPFilament.Linear.Moving
import GPFilament.Linear.EnergyPartsDensity
import GPFilament.Linear.EnergyPartsMoment
import GPFilament.Linear.RegionalAuxiliary

/-! # Norm comparisons and the mass and forcing contributions to the energy rate -/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped InnerProductSpace

namespace GPFilament

open EnergyParts Regional

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

set_option maxHeartbeats 650000 in
private theorem energyParts_bounds {w : ℝ → ℝ} (hw : IsVortexProfile w) (K : ℝ) :
    ∃ A ≥ 1, ∃ d₀ > 0, ∀ d ∈ Ioc 0 d₀, ∃ ε₀ > 0, ∀ {B : FilamentData} {t : ℝ},
      IsStaticBackground w K B t → (∀ x, B.c * |B.θ x t| ≤ K) → B.d = d → B.ε ≤ ε₀ →
      let X := B.auxEnergy t w
      let b := movingForm B.c (B.V · t) (B.Y · t) (B.θ · t)
      0 < B.c ∧ B.c ≤ 1 ∧
        (∀ {h k : ℝ³ → ℂ}, IsSobolevSmooth h → IsSobolevSmooth k → |b h k| ≤ A * √(X h) * √(X k)) ∧
        ∀ {h : ℝ³ → ℂ}, IsSobolevSmooth h →
          B.c ^ 2 * hNorm 1 h ^ 2 ≤ A * X h ∧ X h ≤ A * hNorm 1 h ^ 2 ∧
          B.c * |b h (fun x ↦ Complex.I * h x)| ≤ A * X h := by
  obtain ⟨κ,hκ,C,d₀,hd₀,hreg⟩ :=
    regional_form hw momentCut_continuous momentCut_nonneg (by norm_num [momentCut])
      (ϱ := 1) (fun _ hr ↦ momentCut_zero hr) K
  obtain ⟨P,hP,hPbound⟩ := core_moments_le_mass hw K
  obtain ⟨ε₁,hε₁,hsmall⟩ := small_scales
  let J := 13+ |K|
  let N := 1+ |C|+(6 * |C|+1+6*J)+(1+κ⁻¹*(4+J+ |C| * (P+1)))
  have hJ : 0 ≤ J := by dsimp [J]; positivity
  have hN : 1 ≤ N := by
    have H₁ : 0 ≤ 6 * |C|+1+6*J := by positivity
    have H₂ : 0 ≤ 1+κ⁻¹*(4+J+ |C| * (P+1)) := by positivity
    dsimp [N]
    linarith [abs_nonneg C]
  have hN' : 0 ≤ N := zero_le_one.trans hN
  have hNN : N ≤ N^2 := by nlinarith only [mul_nonneg hN' (sub_nonneg.mpr hN)]
  refine ⟨N^2,hN.trans hNN,d₀,hd₀,?_⟩
  intro d hd
  obtain ⟨ε₂,hε₂,hreg'⟩ := hreg d hd
  refine ⟨min ε₁ ε₂,lt_min hε₁ hε₂,?_⟩
  intro B t H hθ hdB hε
  obtain ⟨hc,hc₁,hε₃,hε₇⟩ := hsmall (scales H).2.1 (hε.trans (min_le_left _ _))
  obtain ⟨hbil,hcoer⟩ := hreg' H hdB (hε.trans (min_le_right _ _))
  let X := B.auxEnergy t w
  let b := movingForm B.c (B.V · t) (B.Y · t) (B.θ · t)
  have hnC : |C| ≤ N := by
    have H₁ : 0 ≤ 6 * |C|+1+6*J := by positivity
    have H₂ : 0 ≤ 1+κ⁻¹*(4+J+ |C| * (P+1)) := by positivity
    dsimp [N]
    linarith
  have hb (h k : ℝ³ → ℂ) (hh : IsSobolevSmooth h) (hk : IsSobolevSmooth k) :
      |b h k| ≤ N * √(X h) * √(X k) :=
    (hbil hh hk).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right ((le_abs_self C).trans hnC) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))
  have hnorm (h : ℝ³ → ℂ) (hh : IsSobolevSmooth h) :
      B.c^2 * hNorm 1 h^2 ≤ N * X h ∧ X h ≤ N * hNorm 1 h^2 := by
    obtain ⟨hDiag₁,hDiag₂⟩ := diagonal_bounds hw H hc.le hθ hε₃ hε₇ hh
    let M := mass h
    let Q := derivativeEnergy h
    let Z := B.transverseEnergy t w h+B.longForm t h
    let W := B.ε⁻¹ * (∑ j, ∫ s in (0:ℝ)..B.L, B.coreMoment t w momentCut h j s^2)
    have hX : X h = Z+B.c^2*M := rfl
    have hM : 0 ≤ M := integral_nonneg fun _ ↦ sq_nonneg _
    have hQ : 0 ≤ Q := integral_nonneg fun _ ↦ sq_nonneg _
    have hW : 0 ≤ W := by
      exact mul_nonneg (inv_nonneg.mpr (scales H).2.1.le)
        (Finset.sum_nonneg fun _ _ ↦ intervalIntegral.integral_nonneg H.scales.1.le (fun _ _ ↦ sq_nonneg _))
    have hZW : W ≤ P*M := hPbound H hε₃ hh
    have hMass := mass_le_aux H h
    have hXn := auxEnergy_nonneg H h
    have hc₂ : B.c^2 ≤ 1 := pow_le_one₀ hc.le hc₁
    have hMass' : B.c^2*M ≤ M := mul_le_of_le_one_left hM hc₂
    have hbh : b h h ≤ |C| * X h := by
      have hb₀ := (le_abs_self (b h h)).trans (hbil hh hh)
      rw [mul_assoc,Real.mul_self_sqrt hXn] at hb₀
      exact hb₀.trans (mul_le_mul_of_nonneg_right (le_abs_self _) hXn)
    change Q ≤ 6*(b h h+J*M) at hDiag₁
    change b h h ≤ 4*Q+J*M at hDiag₂
    rw [hNorm_one_sq]
    change B.c^2*(M+Q) ≤ N*X h ∧ X h ≤ N*(M+Q)
    constructor
    · have hD : Q ≤ 6*(|C| * X h+J*M) := hDiag₁.trans (by gcongr)
      have hD' := mul_le_mul_of_nonneg_left hD (sq_nonneg B.c)
      have hcoef : B.c^2*(|C| * X h) ≤ |C| * X h := mul_le_of_le_one_left (by positivity) hc₂
      have hJm := mul_le_mul_of_nonneg_left hMass hJ
      have H₁ : 0 ≤ 1+κ⁻¹*(4+J+ |C| * (P+1)) := by positivity
      have H₂ : 6 * |C|+1+6*J ≤ N := by dsimp [N]; linarith [abs_nonneg C]
      exact (show B.c^2*(M+Q) ≤ (6 * |C|+1+6*J)*X h by
        nlinarith only [hD',hMass,hcoef,hJm]).trans (mul_le_mul_of_nonneg_right H₂ hXn)
    · have hco := hcoer hh
      change κ*Z-C*W-C*B.c^2*M ≤ b h h at hco
      have hCW : C*W ≤ |C| * (P*M) :=
        (mul_le_mul_of_nonneg_right (le_abs_self C) hW).trans (mul_le_mul_of_nonneg_left hZW (abs_nonneg _))
      have hCM : C*(B.c^2*M) ≤ |C| * M :=
        (mul_le_mul_of_nonneg_right (le_abs_self C) (mul_nonneg (sq_nonneg _) hM)).trans
          (mul_le_mul_of_nonneg_left hMass' (abs_nonneg _))
      have hR : κ*Z ≤ (4+J+ |C| * (P+1))*(M+Q) := by
        have h₁ := mul_nonneg hJ hQ
        have h₂ := mul_nonneg (mul_nonneg (abs_nonneg C) hP) hQ
        have h₃ := mul_nonneg (abs_nonneg C) hQ
        nlinarith only [hco,hCW,hCM,hDiag₂,hM,h₁,h₂,h₃]
      have hZb : Z ≤ κ⁻¹*((4+J+ |C| * (P+1))*(M+Q)) := by
        rw [← div_eq_inv_mul]
        apply (le_div_iff₀ hκ).2
        simpa only [mul_comm Z κ] using hR
      have H₁ : 0 ≤ 6 * |C|+1+6*J := by positivity
      have H₂ : 1+κ⁻¹*(4+J+ |C| * (P+1)) ≤ N := by dsimp [N]; linarith [abs_nonneg C]
      rw [hX]
      exact (show Z+B.c^2*M ≤ (1+κ⁻¹*(4+J+ |C| * (P+1)))*(M+Q) by
        nlinarith only [hZb,hMass',hQ]).trans (mul_le_mul_of_nonneg_right H₂ (add_nonneg hM hQ))
  refine ⟨hc,hc₁,fun {h k} hh hk ↦ (hb h k hh hk).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hNN (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)),?_⟩
  intro h hh
  obtain ⟨hlo,hup⟩ := hnorm h hh
  have hXn : 0 ≤ X h := auxEnergy_nonneg H h
  have hI := sobolev_I_mul hh
  have hXI := (hnorm _ hI).2
  rw [hNorm_I_mul hh] at hXI
  -- The upper comparison for i h and the lower comparison for h absorb the factor c.
  have hscale : B.c*√(X (fun x ↦ Complex.I*h x)) ≤ N*√(X h) := by
    apply (sq_le_sq₀ (mul_nonneg hc.le (Real.sqrt_nonneg _))
      (mul_nonneg hN' (Real.sqrt_nonneg _))).mp
    have hXIn : 0 ≤ X (fun x ↦ Complex.I*h x) := auxEnergy_nonneg H _
    change (B.c*√(X (fun x ↦ Complex.I*h x)))^2 ≤ (N*√(X h))^2
    calc
      _ = B.c^2 * X (fun x ↦ Complex.I*h x) := by rw [mul_pow B.c _ 2,Real.sq_sqrt hXIn]
      _ ≤ B.c^2 * (N*hNorm 1 h^2) := mul_le_mul_of_nonneg_left hXI (sq_nonneg _)
      _ = N*(B.c^2*hNorm 1 h^2) := by ring
      _ ≤ N*(N*X h) := mul_le_mul_of_nonneg_left hlo hN'
      _ = _ := by rw [mul_pow N _ 2,Real.sq_sqrt hXn]; ring
  refine ⟨hlo.trans (mul_le_mul_of_nonneg_right hNN hXn),
    hup.trans (mul_le_mul_of_nonneg_right hNN (sq_nonneg _)),?_⟩
  calc
    _ ≤ B.c*(N*√(X h)*√(X (fun x ↦ Complex.I*h x))) := mul_le_mul_of_nonneg_left (hb h _ hh hI) hc.le
    _ = (N*√(X h))*(B.c*√(X (fun x ↦ Complex.I*h x))) := by ring
    _ ≤ (N*√(X h))*(N*√(X h)) := mul_le_mul_of_nonneg_left hscale (by positivity)
    _ = N^2*X h := by rw [← sq,mul_pow,Real.sq_sqrt hXn]

/-- L16, first part (`linear-eq-Qintrocomparisons`, `linear-eq-smallmassrate`): the auxiliary norm lies between `c` times the norm of `H¹` and the norm of `H¹`, and the form of
`h` and `i h` costs one factor `c⁻¹`. -/
theorem aux_comparison {w : ℝ → ℝ} (hw : IsVortexProfile w) (K : ℝ) : ∃ C, ∃ d₀ > 0, ∀ d ∈ Ioc 0 d₀, ∃ ε₀ > 0, ∀ {B : FilamentData} {t : ℝ},
    IsStaticBackground w K B t → (∀ x, B.c * |B.θ x t| ≤ K) → B.d = d → B.ε ≤ ε₀ → ∀ {h : ℝ³ → ℂ}, IsSobolevSmooth h →
      B.c ^ 2 * hNorm 1 h ^ 2 ≤ C * B.auxEnergy t w h ∧ B.auxEnergy t w h ≤ C * hNorm 1 h ^ 2 ∧
        B.c * |movingForm B.c (B.V · t) (B.Y · t) (B.θ · t) h (fun x ↦ Complex.I * h x)| ≤ C * B.auxEnergy t w h := by
  obtain ⟨A,_,d₀,hd₀,H⟩ := energyParts_bounds hw K
  refine ⟨A,d₀,hd₀,fun d hd ↦ ?_⟩
  obtain ⟨ε₀,hε₀,H'⟩ := H d hd
  refine ⟨ε₀,hε₀,?_⟩
  intro B t Hs hθ he hε h hh
  exact (H' Hs hθ he hε).2.2.2 hh

/-- L16, first part: along the linearised equation the form with the mass term changes at the rate of its coefficients, up to the auxiliary norm and one pairing with the forcing. -/
theorem energy_rate {w : ℝ → ℝ} (hw : IsVortexProfile w) (K : ℝ) : ∃ C, ∃ d₀ > 0, ∀ d ∈ Ioc 0 d₀, ∃ ε₀ > 0, ∀ {B : FilamentData} {F Φ : ℝ³ → ℝ → ℂ},
    IsSlabSobolev B.T F → IsSlabSobolev B.T Φ → IsSchrodingerSolution B.c B.T (fun x t ↦ 1 - 2 * ‖B.V x t‖ ^ 2) (fun x t ↦ -B.V x t ^ 2) F Φ → B.d = d → B.ε ≤ ε₀ →
      ∀ {t : ℝ}, IsStaticBackground w K B t → (∀ x, B.c * |B.θ x t| ≤ K) → ∀ g ≥ 0, ∃ Q' : ℝ,
        HasDerivWithinAt (fun t ↦ movingForm B.c (B.V · t) (B.Y · t) (B.θ · t) (Φ · t) (Φ · t) + g * B.c ^ 2 * ∫ x, ‖Φ x t‖ ^ 2) Q' (Icc 0 B.T) t ∧
          |Q' - formRate B.c B.T B.V B.Y B.θ t (Φ · t)| ≤ C * (1 + g) * (B.auxEnergy t w (Φ · t) + B.c⁻¹ * √(B.auxEnergy t w (Φ · t)) * hNorm 1 (F · t)) := by
  obtain ⟨A,hA,d₀,hd₀,H⟩ := energyParts_bounds hw K
  refine ⟨2*(A^2+A+1),d₀,hd₀,fun d hd ↦ ?_⟩
  obtain ⟨ε₀,hε₀,H'⟩ := H d hd
  refine ⟨ε₀,hε₀,?_⟩
  intro B F Φ hF hΦ hsol hdB hε t Hs hθ g hg
  obtain ⟨hc,hc₁,hb,hn⟩ := H' Hs hθ hdB hε
  have ht := time_mem Hs
  have hT := Hs.scales.2.2.1
  have hφ := Moving.slab_smooth_slice hT hΦ ht
  have hf := Moving.slab_smooth_slice hT hF ht
  let X := B.auxEnergy t w (Φ · t)
  let U := B.c⁻¹ * √X * hNorm 1 (F · t)
  let b := movingForm B.c (B.V · t) (B.Y · t) (B.θ · t) (Φ · t)
  let p := b (fun x ↦ Complex.I * F x t)
  let q := b (fun x ↦ Complex.I * Φ x t)
  let m := ∫ x, ⟪F x t,Complex.I * Φ x t⟫_ℝ
  have hX : 0 ≤ X := auxEnergy_nonneg Hs _
  have hAn : 0 ≤ A := zero_le_one.trans hA
  have hF₁ := Sobolev.hNorm_nonneg 1 (F · t)
  have hU : 0 ≤ U := mul_nonneg (mul_nonneg (inv_nonneg.mpr hc.le) (Real.sqrt_nonneg _)) hF₁
  have hIf := sobolev_I_mul hf
  have hIbound := (hn hIf).2.1
  rw [hNorm_I_mul hf] at hIbound
  have hnorm : √(B.auxEnergy t w (fun x ↦ Complex.I * F x t)) ≤ A * hNorm 1 (F · t) := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (mul_nonneg hAn hF₁)).mp
    rw [Real.sq_sqrt (auxEnergy_nonneg Hs _),mul_pow]
    exact hIbound.trans (mul_le_mul_of_nonneg_right (by nlinarith [mul_nonneg hAn (sub_nonneg.mpr hA)]) (sq_nonneg _))
  have hp : B.c⁻¹ * |p| ≤ A^2 * U := by
    calc
      _ ≤ B.c⁻¹ * (A * √X * √(B.auxEnergy t w (fun x ↦ Complex.I * F x t))) :=
        mul_le_mul_of_nonneg_left (hb hφ hIf) (inv_nonneg.mpr hc.le)
      _ ≤ B.c⁻¹ * (A * √X * (A * hNorm 1 (F · t))) := by gcongr
      _ = _ := by dsimp [U]; ring
  have hq : B.c * |q| ≤ A*X := (hn hφ).2.2
  have hci : 1 ≤ B.c⁻¹ := (one_le_inv₀ hc).2 hc₁
  have hm : B.c * |m| ≤ U := by
    calc
      _ ≤ B.c*(√(mass (F · t))*√(mass (Φ · t))) :=
        mul_le_mul_of_nonneg_left (forcing_pair_le hφ hf) hc.le
      _ = (B.c * √(mass (Φ · t)))*√(mass (F · t)) := by ring
      _ ≤ √X * hNorm 1 (F · t) := mul_le_mul (scaled_sqrt_mass_le_aux Hs hc.le _) (sqrt_mass_le_hNorm _)
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      _ ≤ U := by dsimp [U]; rw [mul_assoc]; exact le_mul_of_one_le_left (by positivity) hci
  let R := formRate B.c B.T B.V B.Y B.θ t (Φ · t)
  obtain ⟨hb',hm'⟩ := moving_energy hc hT Hs.data hF hΦ hsol ht
  refine ⟨R-2/B.c*p+(g*B.c^2)*(2/B.c*(q+m)),hb'.add (hm'.const_mul _),?_⟩
  have he : R-2/B.c*p+(g*B.c^2)*(2/B.c*(q+m))-R =
      -(2*B.c⁻¹*p)+2*g*B.c*q+2*g*B.c*m := by field_simp [hc.ne']; ring
  rw [he]
  have h1 : U ≤ (1+g)*(X+U) := by nlinarith only [hX,mul_nonneg hg hX,mul_nonneg hg hU]
  have h2 : g*X ≤ (1+g)*(X+U) := by nlinarith only [hX,hU,mul_nonneg hg hU]
  have h3 : g*U ≤ (1+g)*(X+U) := by nlinarith only [hX,hU,mul_nonneg hg hX]
  calc
    _ ≤ |-(2*B.c⁻¹*p)|+ |2*g*B.c*q|+ |2*g*B.c*m| :=
      (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ = 2*(B.c⁻¹ * |p|)+2*g*(B.c * |q|)+2*g*(B.c * |m|) := by
      rw [abs_neg]
      simp only [abs_mul,abs_of_nonneg hc.le,abs_of_nonneg (inv_nonneg.mpr hc.le),abs_of_nonneg hg]
      norm_num
      ring
    _ ≤ 2*(A^2*U)+2*g*(A*X)+2*g*U := by gcongr
    _ ≤ 2*(A^2+A+1)*(1+g)*(X+U) := by
      nlinarith only [mul_le_mul_of_nonneg_left h1 (sq_nonneg A),mul_le_mul_of_nonneg_left h2 hAn,h3]

end GPFilament
