/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Inner.FirstApproximationWave
import GPFilament.Approximation.FarResidual
public import GPFilament.Inner.FirstApproximationFarLaplacian
import GPFilament.Approximation.FarSourceDerivatives

/-! # Bounds for the exterior wave coefficients and Laplacian -/

@[expose] public noncomputable section

open Set Metric Function
open scoped ContDiff Laplacian InnerProductSpace

namespace GPFilament.FirstApproximation

open FarSource InnerProductSpace PhaseKernel

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

theorem weighted_space_two {T A : ℝ} (hT : 0 < T) {w : ℝ³ → ℝ} {a : FarSource.Field}
    (ha : Weighted T 2 A w a) {x : ℝ³} {t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖gradient (a · t) x‖ ≤ A*w x ∧ ‖(Δ (a · t)) x‖ ≤ 3*(A*w x) := by
  have hh (k : ℕ) (hk : k ≤ 2) : ‖iteratedFDeriv ℝ k (a · t) x‖ ≤ A*w x := by
    have H := spatial_jet_of_affine (μ := 1) hT ht isOpen_univ
      (show (1:ℝ) • x ∈ univ from mem_univ _) ha.1
      (by simpa only [one_smul] using ha.2.2 k hk x t ht)
      (g := (a · t)) (fun y _ ↦ by simp [uncurry])
    simpa only [abs_one, one_pow, mul_one] using H
  refine ⟨?_,(laplacian_le_jet _ _).trans (mul_le_mul_of_nonneg_left (hh 2 le_rfl) (by norm_num))⟩
  have H := hh 1 (by decide)
  rw [norm_iteratedFDeriv_one] at H
  change ‖(toDual ℝ ℝ³).symm (fderiv ℝ (a · t) x)‖ ≤ _
  rw [LinearIsometryEquiv.norm_map]
  exact H

theorem far_coefficients_bound {ε w A a b : ℝ} {v da db dr : ℝ³} {lap : ℝ}
    (hε : 0 < ε) (hε₁ : ε ≤ 1) (hw : 0 ≤ w) (hw₁ : w ≤ 1)
    (hA : 1 ≤ A) (_ha : |a| ≤ ε^2*A*w)
    (hv : ‖v‖ ≤ A*w^3) (hda : ‖da‖ ≤ ε^2*A*w) (hdb : ‖db‖ ≤ ε^2*A*w)
    (hdr : ‖dr‖ ≤ ε^2*A*w)
    (hb : |b| ≤ ε^2*A*(w^3 + ε*w)) (hsmall : 2*|b| ≤ 1)
    (hLap : |lap| ≤ A*(ε^2*w^4 + ε^3*w)) :
    let R₁ := -√2*ε^3*⟪v,dr⟫_ℝ - 2*ε^2*⟪da,db⟫_ℝ
    let R₂ := ε^2*lap + 2*ε^2*⟪v,da⟫_ℝ +
      ε^2*(‖da‖^2-‖db‖^2) -(1-Real.exp (-2*b)-2*b)
    |R₁|+|R₂| ≤ 40*A^2*(ε^4*w^4+ε^5*w) := by
  intro R₁ R₂
  have hA₀ : 0 ≤ A := by linarith
  have hw₂ : w^2 ≤ w := by nlinarith [mul_nonneg hw (sub_nonneg.mpr hw₁)]
  have hw₆ : w^6 ≤ w^4 := pow_le_pow_of_le_one hw hw₁ (by decide)
  have he₂ : ε^2 ≤ ε := by nlinarith [mul_nonneg hε.le (sub_nonneg.mpr hε₁)]
  have hDecay : ε^6*w^2 ≤ ε^5*w := by
    calc
      _ = ε^5*(ε*w^2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        ((mul_le_of_le_one_left (sq_nonneg _) hε₁).trans hw₂) (by positivity)
  have hDr (d : ℝ³) (hd : ‖d‖ ≤ ε^2*A*w) :
      |⟪v,d⟫_ℝ| ≤ ε^2*A^2*w^4 := by
    refine (abs_real_inner_le_norm _ _).trans ?_
    exact (mul_le_mul hv hd (norm_nonneg _) (by positivity)).trans_eq (by ring)
  have hD₁ : |⟪da,db⟫_ℝ| ≤ ε^4*A^2*w^2 := by
    exact ((abs_real_inner_le_norm _ _).trans
      (mul_le_mul hda hdb (norm_nonneg _) (by positivity))).trans_eq (by ring)
  have hD₂ : |‖da‖^2-‖db‖^2| ≤ 2*ε^4*A^2*w^2 := by
    have H (d : ℝ³) (hd : ‖d‖ ≤ ε^2*A*w) : |‖d‖^2| ≤ (ε^2*A*w)^2 := by
      rw [abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) hd 2
    exact ((abs_sub _ _).trans (add_le_add (H _ hda) (H _ hdb))).trans_eq (by ring)
  have hExp : |1-Real.exp (-2*b)-2*b| ≤ 8*A^2*(ε^4*w^4 + ε^5*w) := by
    have hsmall' : |-2*b| ≤ 1 := by rw [abs_mul,abs_of_nonpos (by norm_num : (-2:ℝ) ≤ 0),neg_neg]; exact hsmall
    have hTaylor := Real.abs_exp_sub_one_sub_id_le hsmall'
    rw [show 1-Real.exp (-2*b)-2*b = -(Real.exp (-2*b)-1-(-2*b)) by ring,abs_neg]
    refine hTaylor.trans ?_
    have hbs := pow_le_pow_left₀ (abs_nonneg _) hb 2
    rw [sq_abs] at hbs
    have hsplit : (w^3+ε*w)^2 ≤ 2*(w^6+ε^2*w^2) := by
      nlinarith [sq_nonneg (w^3-ε*w)]
    calc
      _ = 4*b^2 := by ring
      _ ≤ 4*((ε^2*A)^2*(w^3+ε*w)^2) := by rw [← mul_pow]; gcongr
      _ ≤ 4*((ε^2*A)^2*(2*(w^6+ε^2*w^2))) := by gcongr
      _ = 8*A^2*(ε^4*w^6+ε^6*w^2) := by ring
      _ ≤ _ := by gcongr
  have hs : √(2:ℝ) ≤ 2 := by norm_num
  have hR₁ : |R₁| ≤ 2*A^2*(ε^4*w^4 + ε^5*w) := by
    dsimp [R₁]
    refine (abs_sub _ _).trans ?_
    have hneg : |(-√(2:ℝ))*ε^3| = √2*ε^3 := by
      rw [abs_mul,abs_neg,abs_of_nonneg (Real.sqrt_nonneg _),abs_of_nonneg (pow_nonneg hε.le _)]
    rw [abs_mul (-√2*ε^3) _, abs_mul (2*ε^2) _, hneg,
      abs_of_nonneg (by positivity : 0 ≤ 2*ε^2)]
    calc
      _ ≤ (2*ε^3)*(ε^2*A^2*w^4)+(2*ε^2)*(ε^4*A^2*w^2) := by gcongr; exact hDr _ hdr
      _ = 2*A^2*(ε^5*w^4+ε^6*w^2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add
        (mul_le_mul_of_nonneg_right
          (pow_le_pow_of_le_one hε.le hε₁ (by decide : 4 ≤ 5)) (by positivity)) hDecay)
        (by positivity)
  have hR₂ : |R₂| ≤ 13*A^2*(ε^4*w^4 + ε^5*w) := by
    let L := ε^2*lap
    let V := 2*ε^2*⟪v,da⟫_ℝ
    let D := ε^2*(‖da‖^2-‖db‖^2)
    let E := 1-Real.exp (-2*b)-2*b
    have triangle (a b : ℝ) : |a+b| ≤ |a|+|b| := by
      simpa only [Real.norm_eq_abs] using norm_add_le a b
    change |L+V+D-E| ≤ _
    refine ((abs_sub (L+V+D) E).trans (add_le_add
      ((triangle (L+V) D).trans (add_le_add (triangle L V) le_rfl)) le_rfl)).trans ?_
    dsimp [L,V,D,E]
    rw [abs_mul (ε^2) lap,abs_mul (2*ε^2) _,abs_mul (ε^2) (_-_),
      abs_of_nonneg (sq_nonneg ε),abs_of_nonneg (by positivity : 0 ≤ 2*ε^2)]
    have hDr' := hDr _ hda
    have hLap₁ : ε^2 * |lap| ≤ A^2*(ε^4*w^4+ε^5*w) := by
      calc
        _ ≤ ε^2*(A*(ε^2*w^4+ε^3*w)) := by gcongr
        _ = A*(ε^4*w^4+ε^5*w) := by ring
        _ ≤ _ := by gcongr; nlinarith
    have hD₃ : ε^2*|‖da‖^2-‖db‖^2| ≤ 2*A^2*(ε^5*w) := by
      calc
        _ ≤ ε^2*(2*ε^4*A^2*w^2) := by gcongr
        _ = 2*A^2*(ε^6*w^2) := by ring
        _ ≤ _ := by gcongr
    have hF : (2*ε^2)*|⟪v,da⟫_ℝ| ≤ 2*A^2*(ε^4*w^4) := by
      calc
        _ ≤ (2*ε^2)*(ε^2*A^2*w^4) := by gcongr
        _ = _ := by ring
    linarith only [hLap₁,hF,hD₃,hExp,show 0 ≤ A^2*(ε^4*w^4) by positivity,
      show 0 ≤ A^2*(ε^5*w) by positivity]
  exact (add_le_add hR₁ hR₂).trans (by ring_nf; gcongr <;> norm_num)

set_option maxHeartbeats 1300000 in
theorem far_value_of_bounds {ε T G : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1) (hT : 0 < T)
    (hG : 1 ≤ G) (hsmall : 2*ε^2*G ≤ 1)
    {H F : FarSource.Field} {v : ℝ³ → ℝ → ℝ³} {x : ℝ³} {τ : ℝ} (ht : τ ∈ Icc 0 T)
    (hH : Cubic T 0 (ε^2*G) H)
    (hΔ : ‖(Δ (H · τ)) x‖ ≤ ε^2*G*((Wave.bracket x)⁻¹)^4)
    (hv : ‖v x τ‖ ≤ G*Wave.weight x)
    (ha : Weighted T 3 (ε^2*G) (fun x ↦ (Wave.bracket x)⁻¹) (kirchhoff F))
    (hb : Weighted T 2 (ε^2*G) (fun x ↦ (Wave.bracket x)⁻¹) (waveAmplitude ε T H F)) :
    let a := kirchhoff F
    let b := waveAmplitude ε T H F
    |farReal ε T v 0 0 a b 0 x τ| + |farImag ε T v 0 0 a b 0 x τ| ≤
      6000*G^2*(ε^4/(1+‖x‖)^4 + ε^5/(1+‖x‖)) := by
  intro a b
  let w := (Wave.bracket x)⁻¹
  have hw : 0 ≤ w := inv_nonneg.mpr (Wave.bracket_pos x).le
  have hw₁ : w ≤ 1 := inv_le_one_of_one_le₀ (Wave.one_le_bracket x)
  have hwc : Wave.weight x = w^3 := by simp [Wave.weight,w,inv_pow]
  have hG₀ : 0 ≤ G := by linarith
  have hεG : 0 ≤ ε^2*G := by positivity
  have hA₀ : 1 ≤ 3*G := by linarith
  have hAa := ha.2.2 0 (by decide) x τ ht
  have hBa := hb.2.2 0 (by decide) x τ ht
  have hBr := (ha.rate hT).2.2 0 (by decide) x τ ht
  simp only [jet,norm_iteratedFDerivWithin_zero,uncurry_def,Real.norm_eq_abs] at hAa hBa hBr
  have hH₀ := hH.2.2 0 le_rfl x τ ht
  simp only [jet,norm_iteratedFDerivWithin_zero,uncurry_def,Real.norm_eq_abs,hwc] at hH₀
  have hR₂ := weighted_space_two hT (ha.rate hT) ht (x := x)
  have hDa := (weighted_space_two hT (ha.mono (by decide : 2 ≤ 3) le_rfl
    (fun x ↦ inv_nonneg.mpr (Wave.bracket_pos x).le)) ht (x := x)).1
  have hDb := (weighted_space_two hT hb ht (x := x)).1
  have hBb : |b x τ| ≤ ε^2*(3*G)*(w^3 + ε*w) := by
    change |(H x τ + √2*ε*slabRate T a x τ)/2| ≤ _
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    have hs : √(2:ℝ) ≤ 2 := by norm_num
    have H' : |√2*ε*slabRate T a x τ| ≤ (2*ε)*(ε^2*G*w) := by
      rw [abs_mul (√2*ε),abs_of_nonneg (by positivity : 0 ≤ √2*ε)]
      exact mul_le_mul (mul_le_mul_of_nonneg_right hs hε.le) hBr (abs_nonneg _) (by positivity)
    have HD : |H x τ + √2*ε*slabRate T a x τ| ≤ |H x τ|+|√2*ε*slabRate T a x τ| :=
      by simpa only [Real.norm_eq_abs] using norm_add_le (H x τ) (√2*ε*slabRate T a x τ)
    have H := HD.trans (add_le_add hH₀ H')
    apply (div_le_iff₀ (by norm_num : (0:ℝ) < 2)).mpr
    refine H.trans ?_
    have h₀ : 0 ≤ ε^2*G*w^3 := by positivity
    have h₁ : 0 ≤ ε^3*G*w := by positivity
    nlinarith only [h₀,h₁]
  have hΔB : |(Δ (b · τ)) x| ≤ (3*G)*(ε^2*w^4+ε^3*w) := by
    have hHB : ContDiffAt ℝ 2 (H · τ) x :=
      (FarResidual.space_slice hH.1 ht).contDiffAt.of_le (by simp)
    have hAτ : ContDiffAt ℝ 2 ((slabRate T a) · τ) x :=
      (FarResidual.space_slice (ha.rate hT).1 ht).contDiffAt.of_le (by simp)
    have hsm : ContDiffAt ℝ 2 ((√2*ε) • ((slabRate T a) · τ)) x := hAτ.const_smul (√2*ε)
    have he : (b · τ) = (1/2 : ℝ) • ((H · τ) + (√2*ε) • ((slabRate T a) · τ)) := by
      funext y
      simp only [Pi.smul_apply,Pi.add_apply,smul_eq_mul]
      change (_ + _)/2 = (1/2:ℝ) * (_ + √2*ε*slabRate T a y τ)
      ring
    have hsum : ContDiffAt ℝ 2 ((H · τ) + (√2*ε) • ((slabRate T a) · τ)) x :=
      hHB.add hsm
    have Hsum := hHB.laplacian_add hsm
    rw [he,laplacian_smul (1/2 : ℝ) hsum,Hsum,laplacian_smul _ hAτ]
    change |(1/2:ℝ)*((Δ (H · τ)) x + √2*ε*(Δ (slabRate T a · τ)) x)| ≤ _
    rw [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
    have Hsum' := norm_add_le ((Δ (H · τ)) x) (√2*ε*(Δ (slabRate T a · τ)) x)
    simp only [Real.norm_eq_abs] at Hsum'
    have hLap₁ : |(Δ (H · τ)) x| ≤ ε^2*G*w^4 := hΔ
    have hLap₂ : |(Δ (slabRate T a · τ)) x| ≤ 3*(ε^2*G*w) := hR₂.2
    have hs : √(2:ℝ) ≤ 2 := by norm_num
    have hL₂ := mul_le_mul (mul_le_mul_of_nonneg_right hs hε.le) hLap₂ (abs_nonneg _) (by positivity)
    rw [abs_mul (√2*ε) _,abs_of_nonneg (by positivity : 0 ≤ √2*ε)] at Hsum'
    exact (mul_le_mul_of_nonneg_left (Hsum'.trans (add_le_add hLap₁ hL₂)) (by norm_num)).trans
      (by nlinarith only [show 0 ≤ ε^2*G*w^4 by positivity])
  have htiny : 2*|b x τ| ≤ 1 :=
    (mul_le_mul_of_nonneg_left (hBa.trans (mul_le_of_le_one_right hεG hw₁)) (by norm_num)).trans (by simpa only [mul_assoc] using hsmall)
  have B := far_coefficients_bound hε hε₁ hw hw₁ hA₀
    (a := a x τ) (b := b x τ) (v := v x τ) (da := gradient (a · τ) x)
    (db := gradient (b · τ) x) (dr := gradient (slabRate T a · τ) x) (lap := (Δ (b · τ)) x)
    (by simpa only [w] using hAa.trans (by gcongr; linarith))
    (by rw [hwc] at hv; exact hv.trans (by gcongr; linarith))
    (hDa.trans (by gcongr; linarith)) (hDb.trans (by gcongr; linarith))
    (hR₂.1.trans (by gcongr; linarith)) hBb htiny hΔB
  have hzero : gradient (fun _ : ℝ³ ↦ (0:ℝ)) x = 0 := gradient_const x 0
  have hDir : slabRate T (0 : FarSource.Field) x τ = 0 := by
    unfold slabRate
    change derivWithin (fun _ : ℝ ↦ (0:ℝ)) (Icc 0 T) τ = 0
    simp
  have hBr₀ : 1 + ‖x‖ ≤ 2*Wave.bracket x := by
    have hx : ‖x‖ ≤ Wave.bracket x := by
      unfold Wave.bracket
      rw [Real.le_sqrt (norm_nonneg _) (by positivity)]
      linarith
    linarith [Wave.one_le_bracket x]
  have hwt : w ≤ 2/(1+‖x‖) := by
    dsimp [w]
    rw [← one_div]
    exact (div_le_div_iff₀ (Wave.bracket_pos x) (by positivity)).mpr (by simpa only [one_mul] using hBr₀)
  have hwt₄ : w^4 ≤ 16/(1+‖x‖)^4 := by
    simpa only [div_pow,show (2:ℝ)^4 = 16 by norm_num] using pow_le_pow_left₀ hw hwt 4
  have HB : |farReal ε T v 0 0 a b 0 x τ| + |farImag ε T v 0 0 a b 0 x τ| ≤
      40*(3*G)^2*(ε^4*w^4+ε^5*w) := by
    simpa [farReal,farImag,Pi.zero_apply,hzero,hDir] using B
  exact HB.trans (by
    have H₄ := mul_le_mul_of_nonneg_left hwt₄ (pow_nonneg hε.le 4)
    have H₁ := mul_le_mul_of_nonneg_left hwt (pow_nonneg hε.le 5)
    have HH₄ := div_nonneg (pow_nonneg hε.le 4) (by positivity : 0 ≤ (1+‖x‖)^4)
    have HH₁ := div_nonneg (pow_nonneg hε.le 5) (by positivity : 0 ≤ 1+‖x‖)
    exact le_trans (mul_le_mul_of_nonneg_left (add_le_add H₄ H₁) (by positivity))
      (by
        calc
          _ = G^2*(5760*(ε^4/(1+‖x‖)^4)+720*(ε^5/(1+‖x‖))) := by ring
          _ ≤ _ := by
            rw [mul_comm (6000:ℝ),mul_assoc]
            exact mul_le_mul_of_nonneg_left (by linarith only [HH₄,HH₁]) (sq_nonneg G)))

set_option maxHeartbeats 1300000 in
theorem far_amplitude_laplacian {L ρ D : ℝ} (hL : 0 < L) (hρ : 0 < ρ) (hD : 2 ≤ D) :
    ∃ C ≥ 0, ∀ {ε T G : ℝ} {γ : ℝ → ℝ → ℝ³} {A : ℝ³}, 0 < T → 1 ≤ G → |Real.log ε| ≤ G →
      JetBound 3 (univ ×ˢ Icc 0 T) (uncurry γ) D →
      (∀ t ∈ Icc 0 T, Periodic (γ · t) L) →
      (∀ t ∈ Icc 0 T, vectorArea L (γ · t) = A) →
      let h := ε^2 • SlowExterior.regularH |Real.log ε| (SlowExterior.regularV ρ L γ)
        (SlowExterior.regularP ρ L γ (FarPhase.timeRate T γ))
      ∀ x t, t ∈ Icc 0 T →
        ‖(Δ (h · t)) x‖ ≤ ε^2*(C*G)*((Wave.bracket x)⁻¹)^4 := by
  obtain ⟨K,hK,hLap⟩ := phase_rate_laplacian hL hρ hD
  obtain ⟨B,hB,hPhase⟩ := cubic_phase_data hL hρ hD 2
  let C := K+9*(4*B*B)
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  intro ε T G γ A hT hG hlog hγ hper harea h x t ht
  let V := SlowExterior.regularV ρ L γ
  let P := SlowExterior.regularP ρ L γ (FarPhase.timeRate T γ)
  obtain ⟨hV,hP⟩ := hPhase hT hγ hper harea
  have H (j : Fin 3) := SlowExterior.vector_coordinate hT hB hV j
  have J j := weighted_mul hT (H j) (H j) Wave.weight_nonneg Wave.weight_nonneg
  have hnorm : Weighted T 2 (3*(4*B*B)) (fun y ↦ Wave.weight y * Wave.weight y)
      (SlowExterior.normField V) :=
    ((SlowExterior.weighted_sum hT (show 0 ≤ (2:ℝ)^2*B*B by positivity) J).congr
      (fun x t _ ↦ by
        rw [SlowExterior.normField,← real_inner_self_eq_norm_sq,PiLp.inner_apply]
        rfl)).mono le_rfl (by norm_num)
      (fun y ↦ mul_nonneg (Wave.weight_nonneg y) (Wave.weight_nonneg y))
  have hN := (weighted_space_two hT hnorm ht (x := x)).2
  let w := (Wave.bracket x)⁻¹
  have hw : 0 ≤ w := inv_nonneg.mpr (Wave.bracket_pos x).le
  have hw₁ : w ≤ 1 := inv_le_one_of_one_le₀ (Wave.one_le_bracket x)
  have he : Wave.weight x * Wave.weight x = w^6 := by simp [Wave.weight,w,inv_pow]; ring
  have hp := hLap hT hγ hper x t ht
  have hs₁ : ContDiffAt ℝ 2 (P · t) x :=
    (FarResidual.space_slice hP.1 ht).contDiffAt.of_le (by simp)
  have hs₂ : ContDiffAt ℝ 2 (SlowExterior.normField V · t) x :=
    (FarResidual.space_slice hnorm.1 ht).contDiffAt.of_le (by simp)
  have hlap : (Δ (h · t)) x =
      ε^2 * (|Real.log ε| * (Δ (P · t)) x + (Δ (SlowExterior.normField V · t)) x) := by
    change (Δ (ε^2 • (|Real.log ε| • (P · t)+(SlowExterior.normField V · t)))) x = _
    have hs : ContDiffAt ℝ 2 (|Real.log ε| • (P · t)) x := hs₁.const_smul |Real.log ε|
    have hsum : ContDiffAt ℝ 2 ((|Real.log ε| • (P · t)) + (SlowExterior.normField V · t)) x :=
      hs.add hs₂
    have Hsum := hs.laplacian_add hs₂
    rw [laplacian_smul (ε^2) hsum,Hsum,laplacian_smul _ hs₁]
    rfl
  rw [hlap,norm_mul,Real.norm_of_nonneg (sq_nonneg _)]
  rw [he] at hN
  have hbound : ‖|Real.log ε| * (Δ (P · t)) x + (Δ (SlowExterior.normField V · t)) x‖ ≤
      (C*G)*w^4 := calc
    _ ≤ G*(K*w^4) + 3*(3*(4*B*B)*w^6) := by
      refine (norm_add_le _ _).trans (add_le_add ?_ hN)
      rw [norm_mul,Real.norm_of_nonneg (abs_nonneg _)]
      refine mul_le_mul hlog ?_ (norm_nonneg _) (by linarith)
      simpa only [w,inv_pow] using hp
    _ ≤ G*(K*w^4) + 3*(3*(4*B*B)*w^4) := by
      exact add_le_add_right (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hw hw₁ (by decide : 4 ≤ 6))
          (show 0 ≤ 3*(4*B*B) by positivity)) (show (0:ℝ) ≤ 3 by norm_num)) _
    _ ≤ _ := by
      dsimp [C]
      nlinarith only [mul_le_mul_of_nonneg_left hG (show 0 ≤ 9*(4*B*B)*w^4 by positivity)]
  simpa only [w,mul_assoc] using mul_le_mul_of_nonneg_left hbound (sq_nonneg ε)

end GPFilament.FirstApproximation
