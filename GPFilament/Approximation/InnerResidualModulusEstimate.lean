/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.InnerResidualModulusOperator
public import GPFilament.Approximation.InnerResidualModulusPotential

/-! # Phase and amplitude estimates for the exterior matching-modulus change -/

@[expose] public noncomputable section

open Set Metric Function
open scoped ContDiff

namespace GPFilament.InnerField

open WaveResidual SymbolCalculus ProfileUpdate

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

theorem exterior_modulus_change_bound {w : ℝ → ℝ} (hw : IsVortexProfile w) (n : ℕ) {H : ℝ} (hH : 0 ≤ H) :
    ∃ B ≥ 0, ∀ {K : Set P} {R ε A J : ℝ} {μ : ℝ² → ℝ} {κ : Family P} {T : TubeCoefficients P},
      UniqueDiffOn ℝ K → 5 ≤ R → 0 < ε → ε ≤ 1 → ε*R ≤ 1 → 0 ≤ A → 1 ≤ J → A ≤ J →
      ‖T.τ‖ ≤ 1 →
      let S := uSet K
      let V := exteriorDisc R
      let U : Family P := fun _ y ↦ (μ y : ℂ)
      Smooth K V κ → (∀ v ∈ S, ∀ y ∈ V, (κ v y).re = 0) →
      (∀ y ∈ V, |μ y| ≤ H) →
      IsSymbol (n+2) A 0 S V (fun _ y ↦ μ y) →
      (∀ j, IsSymbol n (ε*J) 0 S V (fun v y ↦ (T.a₁ j v y : ℂ))) →
      (∀ j k, IsSymbol n J 0 S V (fun v y ↦ (T.a₂ j k v y : ℂ))) →
      (∀ j, IsSymbol n (ε*J) 0 S V (T.b₁ j)) →
      (∀ j, IsSymbol n (ε*J) 0 S V (ProfileUpdate.D K T.τ (.normal j) κ)) →
      IsSymbol n J 0 S V (ProfileUpdate.D K T.τ .along κ) →
      let F : Family P := fun v y ↦ stageResidual w T K (κ+U) 0 v y-stageResidual w T K κ 0 v y
      IsSymbol n (B*A*J^(n+2)) (-2) S V (fun v y ↦ (GLSolvability.psi w (F v) y).re) ∧
        IsSymbol n (B*A*J^(n+2)) 0 S V (fun v y ↦ (GLSolvability.psi w (F v) y).im) := by
  obtain ⟨C,hC,hInv⟩ := reciprocal_vortex_symbol (P := P) hw n
  obtain ⟨D,hD,hVortex⟩ := vortex_family_symbol (P := P) hw (n+1)
  obtain ⟨E,hE,hPot⟩ := modulus_potential_symbol (P := P) hw n hH
  let c : ℝ := (2:ℝ)^n
  let B₀ := c*C*(4*c+8*c*c)*D + 2+8*c + 8*c+20*c*c + (4*c+8*c*c)
  let B := B₀+E*2^n
  have hc : 0 ≤ c := by unfold c; positivity
  have hB₀ : 0 ≤ B₀ := by unfold B₀; positivity
  refine ⟨B,by unfold B; positivity,?_⟩
  intro K R ε A J μ κ T hK hR hε hε' hεR hA hJ hAJ hτ
  dsimp only
  intro hκ hPure hμV hμ ha₁ ha₂ hb hN hL
  let S := uSet K
  let V := exteriorDisc R
  let U : Family P := fun _ y ↦ (μ y : ℂ)
  let W := vortexFamily (P := P) w
  let F : Family P := fun v y ↦ stageResidual w T K (κ+U) 0 v y-stageResidual w T K κ 0 v y
  have hS : UniqueDiffOn ℝ S := uniqueDiffOn_univ.prod hK
  have hV := exteriorDisc_open R
  have hJ₀ : 0 ≤ J := zero_le_one.trans hJ
  have hεScale (y : ℝ²) (hy : y ∈ V) : ε*scale y ≤ 2 := by
    unfold scale
    rw [mul_add,mul_one]
    linarith [(mul_le_mul_of_nonneg_left hy.2.le hε.le).trans hεR]
  have hU : IsSymbol (n+2) A 0 S V U := Envelope.toSymbol ((Envelope.ofSymbol hμ).ofReal hS hV)
  have hDU {m : ℕ} {a : ℝ} {g : Family P} (hg : IsSymbol (m+1) A a S V g) (j : Fin 2) :
      IsSymbol m A (a-1) S V (ProfileUpdate.D K T.τ (.normal j) g) := by
    simpa only [Direction.normalCount,Nat.cast_one] using directional_symbol hK hV hA hτ hg (.normal j)
  have U₁ (j : Fin 2) : IsSymbol (n+1) A (-1) S V (ProfileUpdate.D K T.τ (.normal j) U) := by
    simpa only [zero_sub] using hDU hU j
  have U₂ (j k : Fin 2) : IsSymbol n A (-2) S V (ProfileUpdate.D K T.τ (.normal j) (ProfileUpdate.D K T.τ (.normal k) U)) := by
    simpa only [show (-1:ℝ)-1 = -2 by norm_num] using hDU (U₁ k) j
  have U₁' (j : Fin 2) := (U₁ j).mono (Nat.le_succ n) le_rfl
  have hW : IsSymbol (n+1) D 0 S V W := restrict_normal (hVortex hK) hV (exteriorDisc_subset R)
  have W₁ (j : Fin 2) : IsSymbol n D (-1) S V (ProfileUpdate.D K T.τ (.normal j) W) := by
    simpa only [Direction.normalCount,Nat.cast_one,zero_sub] using
      directional_symbol hK hV hD hτ hW (.normal j)
  have ho := fixed_normal_op_bound hK hV hε hA hJ₀ hεScale ha₂ hb U₁' U₂
  have hg := fixed_normal_gamma_bound hK hV hε hA hJ₀ hεScale ha₁ ha₂ hN hL U₁'
  have hgW := fixed_normal_gamma_decay_bound hK hV ha₂ W₁ U₁'
  have hgU := fixed_normal_gamma_decay_bound hK hV ha₂ U₁' U₁'
  let k₀ : Family P := fun v y ↦
    symGamma T K U W v y / GLSolvability.vortex w y + op T K U v y +
      symGamma T K κ U v y + gamma T K U U v y
  have hFirst := (Envelope.ofSymbol hgW).mul hS hV
    (Envelope.ofSymbol (hInv hK hV (fun y hy ↦ hy.1)))
  have hGamma : Envelope n S V (gamma T K U U)
      (fun y ↦ ((4*c+8*c*c*J)*A*A)*scale y^(-2:ℝ)) := by
    refine (((Envelope.ofSymbol hgU).scalar hS hV (1/2:ℂ)).congr ?_).mono ?_
    · intro z hz
      simp only [uncurry,symGamma]
      ring
    · intro y hy
      rw [show ‖(1/2:ℂ)‖ = 1/2 by norm_num]
      have h : 0 ≤ ((4*c+8*c*c*J)*A*A)*scale y^(-2:ℝ) := by positivity [scale_pos y]
      change (1/2:ℝ)*((4*c+8*c^2*J)*A*A*scale y^(-2:ℝ)) ≤ _
      calc
        _ = (1/2:ℝ)*((4*c+8*c*c*J)*A*A*scale y^(-2:ℝ)) := by ring
        _ ≤ _ := (mul_le_mul_of_nonneg_right (by norm_num : (1/2:ℝ) ≤ 1) h).trans_eq (one_mul _)

  have hk₀ : Envelope n S V k₀ (fun y ↦ (B₀*A*J^(n+2))*scale y^(-2:ℝ)) := by
    have H' := (((hFirst.add hS hV (Envelope.ofSymbol ho)).add hS hV (Envelope.ofSymbol hg)).add hS hV hGamma)
    refine (H'.congr ?_).mono ?_
    · intro z hz
      simp only [uncurry,k₀,U,W,symGamma,div_eq_mul_inv]
      ring_nf
      unfold vortexFamily
      ring
    · intro y hy
      simp only [Real.rpow_zero,mul_one]
      have hJ₂ : J^2 ≤ J^(n+2) := pow_le_pow_right₀ hJ (by omega)
      have hJ' : J ≤ J^(n+2) := le_self_pow₀ hJ (by omega)
      have hJ₁ : 1 ≤ J^(n+2) := one_le_pow₀ hJ
      have hy₀ : 0 ≤ scale y^(-2:ℝ) := Real.rpow_nonneg (scale_pos y).le _
      calc
        _ = (c*C*(4*c+8*c*c*J)*D*A+(2*A+8*c*J*A)+(8*c*J+20*c^2*J^2)*A+
            (4*c+8*c*c*J)*A*A)*scale y^(-2:ℝ) := by unfold c; ring
        _ ≤ (c*C*(4*c*J^(n+2)+8*c*c*J^(n+2))*D*A+
            (2*A*J^(n+2)+8*c*J^(n+2)*A)+(8*c*J^(n+2)+20*c^2*J^(n+2))*A+
            (4*c*J^(n+2)+8*c*c*J^(n+2))*A)*scale y^(-2:ℝ) := by
          apply mul_le_mul_of_nonneg_right _ hy₀
          have hJJ : J*J ≤ J^(n+2) := by simpa only [pow_two] using hJ₂
          have hterm : (4*c+8*c*c*J)*A*A ≤ (4*c*J^(n+2)+8*c*c*J^(n+2))*A := by
            apply mul_le_mul_of_nonneg_right _ hA
            calc
              _ ≤ (4*c+8*c*c*J)*J := mul_le_mul_of_nonneg_left hAJ (by positivity)
              _ = 4*c*J+8*c*c*(J*J) := by ring
              _ ≤ _ := by gcongr
          apply add_le_add _ hterm
          apply add_le_add
          · apply add_le_add
            · apply mul_le_mul_of_nonneg_right _ hA
              apply mul_le_mul_of_nonneg_right _ hD
              apply mul_le_mul_of_nonneg_left _ (show 0 ≤ c*C by positivity)
              exact add_le_add (le_mul_of_one_le_right (by positivity) hJ₁)
                (mul_le_mul_of_nonneg_left hJ' (by positivity))
            · exact add_le_add (le_mul_of_one_le_right (by positivity) hJ₁)
                (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hJ' (by positivity)) hA)
          · apply mul_le_mul_of_nonneg_right _ hA
            exact add_le_add (mul_le_mul_of_nonneg_left hJ' (by positivity))
              (mul_le_mul_of_nonneg_left hJ₂ (by positivity))
        _ = _ := by unfold B₀; ring
  have hP := hPot hK hR hA hμV (hμ.mono (show n ≤ n+2 by omega) le_rfl)
  have hP' : IsSymbol n (E*2^n*A*J^(n+2)) 0 S V
      (fun _ y ↦ (Real.exp (2*μ y) - 1) * ‖vortex w y‖^2) := by
    refine hP.mono le_rfl ?_
    have hMax : max 1 (2*A) ≤ 2*J := max_le (by linarith) (by linarith)
    calc
      _ ≤ E*A*(2*J)^n := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (zero_le_one.trans (le_max_left _ _)) hMax _) (by positivity)
      _ ≤ _ := by
        rw [mul_pow]
        have hJ₁ : J^n ≤ J^(n+2) := pow_le_pow_right₀ hJ (by omega)
        calc
          _ = E*2^n*A*J^n := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left hJ₁ (by positivity)
  have hEq (v : ℝ × P) (hv : v ∈ S) (y : ℝ²) (hy : y ∈ V) :
      GLSolvability.psi w (F v) y = -Complex.I*k₀ v y +
        Complex.I * ((Real.exp (2*μ y)-1)*‖vortex w y‖^2 : ℝ) := by
    have hy₀ := norm_pos_iff.mp ((by norm_num : (0:ℝ) < 3).trans hy.1)
    have hW₀ := hw.toGL.vortex_ne_zero hy₀
    change F v y / (Complex.I * GLSolvability.vortex w y) = _
    unfold F
    rw [residual_modulus_change hw hK hV hκ hU.smooth hv hy]
    have hμre : (U v y).re = μ y := Complex.ofReal_re _
    rw [Complex.add_re,hPure v hv y hy,hμre,zero_add,
      mul_zero,Real.exp_zero]
    rw [vortex_eq]
    unfold k₀ W vortexFamily
    field_simp [hW₀,Complex.I_ne_zero]
    ring_nf
    rw [Complex.I_sq]
    push_cast
    ring
  have hKRe := ((hk₀.scalar hS hV (-Complex.I)).re hS hV)
  have hKIm := ((hk₀.scalar hS hV (-Complex.I)).im hS hV)
  refine ⟨Envelope.toSymbol ((hKRe.congr ?_).mono ?_),
    Envelope.toSymbol (((hKIm.add hS hV (Envelope.ofSymbol hP')).congr ?_).mono ?_)⟩
  · intro z hz
    change (-Complex.I*k₀ z.1 z.2).re = (GLSolvability.psi w (F z.1) z.2).re
    rw [hEq _ hz.1 _ hz.2]
    simp only [Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,
      zero_mul,mul_zero,sub_zero,add_zero]
  · intro y hy
    simp only [norm_neg,Complex.norm_I,one_mul]
    exact mul_le_mul_of_nonneg_right (by unfold B; gcongr; exact le_add_of_nonneg_right (by positivity))
      (Real.rpow_nonneg (scale_pos y).le _)
  · intro z hz
    change (-Complex.I*k₀ z.1 z.2).im + (Real.exp (2*μ z.2)-1)*‖vortex w z.2‖^2 =
      (GLSolvability.psi w (F z.1) z.2).im
    rw [hEq _ hz.1 _ hz.2]
    simp only [Complex.add_im,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,
      mul_zero,zero_add,one_mul]
  · intro y hy
    simp only [norm_neg,Complex.norm_I,one_mul,Real.rpow_zero,mul_one]
    have h := Real.rpow_le_rpow_of_exponent_le (one_le_scale y) (by norm_num : (-2:ℝ) ≤ 0)
    rw [Real.rpow_zero] at h
    calc
      _ ≤ B₀*A*J^(n+2)+E*2^n*A*J^(n+2) :=
        add_le_add ((mul_le_mul_of_nonneg_left h (by positivity)).trans_eq (mul_one _)) le_rfl
      _ = _ := by unfold B; ring

end GPFilament.InnerField
