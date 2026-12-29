/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.InnerResidualModulus
public import GPFilament.Approximation.InnerResidualCoarseOperator

/-! # Normal operator estimates for the radial matching modulus -/

@[expose] public noncomputable section

open Set Metric Function
open scoped ContDiff

namespace GPFilament.InnerField

open WaveResidual SymbolCalculus ProfileUpdate

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
variable {K : Set P} {V : Set ℝ²} {n : ℕ}

theorem fixed_normal_op (T : TubeCoefficients P) (K : Set P) (f : ℝ² → ℂ)
    (v : ℝ × P) (y : ℝ²) :
    let F : Family P := fun _ ↦ f
    op T K F v y =
      (∑ j, D K T.τ (.normal j) (D K T.τ (.normal j) F) v y) +
      (∑ j, ∑ k, T.a₂ j k v y * D K T.τ (.normal j) (D K T.τ (.normal k) F) v y) +
      ∑ j, T.b₁ j v y * D K T.τ (.normal j) F v y := by
  dsimp only
  have ha (g : ℝ² → ℂ) : D K T.τ .along (fun _ ↦ g) = 0 := by
    funext v z
    change deriv (fun _ : ℝ ↦ g z) v.1 = _
    simp
  have ht (g : ℝ² → ℂ) : D K T.τ .time (fun _ ↦ g) = 0 := by
    funext v z
    simp [D,paramDeriv]
  have hz : D K T.τ .along (0 : Family P) = 0 := ha (fun _ ↦ 0)
  unfold op secondSum firstSum
  simp only [ha,ht,Pi.zero_apply,mul_zero,add_zero,zero_add,hz]
  show _ + (∑ j, T.a₁ j v y * D K T.τ .along
    (fun _ z ↦ fderiv ℝ f z (EuclideanSpace.single j 1)) v y) + _ + _ = _
  rw [show (∑ j, T.a₁ j v y * D K T.τ .along
      (fun _ z ↦ fderiv ℝ f z (EuclideanSpace.single j 1)) v y) = 0 by simp [ha],add_zero]

theorem fixed_normal_gamma (T : TubeCoefficients P) (K : Set P) (μ : ℝ² → ℂ)
    (f : Family P) (v : ℝ × P) (y : ℝ²) :
    let F : Family P := fun _ ↦ μ
    symGamma T K f F v y =
      (∑ j, 2 * D K T.τ (.normal j) f v y * D K T.τ (.normal j) F v y) +
      (∑ j, T.a₁ j v y * D K T.τ .along f v y * D K T.τ (.normal j) F v y) +
      ∑ j, ∑ k, T.a₂ j k v y * (D K T.τ (.normal j) f v y * D K T.τ (.normal k) F v y +
        D K T.τ (.normal j) F v y * D K T.τ (.normal k) f v y) := by
  dsimp only
  have ha : D K T.τ .along (fun _ ↦ μ) = 0 := by
    funext v z
    change deriv (fun _ : ℝ ↦ μ z) v.1 = _
    simp
  unfold symGamma gamma secondSum
  simp only [ha,Pi.zero_apply,mul_zero,zero_mul,add_zero,Finset.sum_const_zero,
    Finset.sum_add_distrib,mul_add]
  simp only [Fin.sum_univ_two]
  ring

theorem fixed_normal_op_bound {T : TubeCoefficients P} {μ : ℝ² → ℂ} {ε A B : ℝ}
    (hK : UniqueDiffOn ℝ K) (hV : IsOpen V) (hε : 0 < ε) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hr : ∀ y ∈ V, ε*scale y ≤ 2)
    (ha₂ : ∀ j k, IsSymbol n B 0 (uSet K) V (fun v y ↦ (T.a₂ j k v y : ℂ)))
    (hb : ∀ j, IsSymbol n (ε*B) 0 (uSet K) V (T.b₁ j))
    (hμ₁ : ∀ j, IsSymbol n A (-1) (uSet K) V (D K T.τ (.normal j) (fun _ ↦ μ)))
    (hμ₂ : ∀ j k, IsSymbol n A (-2) (uSet K) V
      (D K T.τ (.normal j) (D K T.τ (.normal k) (fun _ ↦ μ)))) :
    IsSymbol n (2*A+8*(2:ℝ)^n*B*A) (-2) (uSet K) V (op T K (fun _ ↦ μ)) := by
  let S := uSet K
  have hS : UniqueDiffOn ℝ S := uniqueDiffOn_univ.prod hK
  have hDrift (j : Fin 2) : IsSymbol n (2*(2:ℝ)^n*B*A) (-2) S V
      (fun v y ↦ T.b₁ j v y * D K T.τ (.normal j) (fun _ ↦ μ) v y) := by
    have H : IsSymbol n ((2:ℝ)^n*(ε*B)*A) (-1) S V _ := Envelope.toSymbol
      (((Envelope.ofSymbol (hb j)).mul hS hV (Envelope.ofSymbol (hμ₁ j))).mono
        (by intro y hy; simp only [Real.rpow_zero,mul_one]; ring_nf; rfl))
    refine (lower_symbol_order (by positivity) (by norm_num : (-2:ℝ) ≤ -1) hε hr H).mono le_rfl ?_
    rw [show (-1:ℝ)- -2 = 1 by norm_num,Real.rpow_one]
    apply le_of_eq
    field_simp [hε.ne']
  have mulBound (j k : Fin 2) := (Envelope.ofSymbol (ha₂ j k)).mul hS hV (Envelope.ofSymbol (hμ₂ j k))
  have H₁ := Envelope.sum Finset.univ hS hV (fun (j : Fin 2) _ ↦ Envelope.ofSymbol (hμ₂ j j))
  have H₂ := Envelope.sum Finset.univ hS hV (fun (j : Fin 2) _ ↦
    Envelope.sum Finset.univ hS hV (fun (k : Fin 2) _ ↦ mulBound j k))
  have H₃ := Envelope.sum Finset.univ hS hV (fun (j : Fin 2) _ ↦ Envelope.ofSymbol (hDrift j))
  refine Envelope.toSymbol ((((H₁.add hS hV H₂).add hS hV H₃).congr ?_).mono ?_)
  · intro z hz
    exact (fixed_normal_op T K μ z.1 z.2).symm
  · intro y hy
    simp only [Finset.sum_const,Finset.card_fin,nsmul_eq_mul,Real.rpow_zero,mul_one]
    ring_nf
    rfl

theorem fixed_normal_gamma_bound {T : TubeCoefficients P} {μ : ℝ² → ℂ} {f : Family P} {ε A B : ℝ}
    (hK : UniqueDiffOn ℝ K) (hV : IsOpen V) (hε : 0 < ε) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hr : ∀ y ∈ V, ε*scale y ≤ 2)
    (ha₁ : ∀ j, IsSymbol n (ε*B) 0 (uSet K) V (fun v y ↦ (T.a₁ j v y : ℂ)))
    (ha₂ : ∀ j k, IsSymbol n B 0 (uSet K) V (fun v y ↦ (T.a₂ j k v y : ℂ)))
    (hF₁ : ∀ j, IsSymbol n (ε*B) 0 (uSet K) V (D K T.τ (.normal j) f))
    (hF₀ : IsSymbol n B 0 (uSet K) V (D K T.τ .along f))
    (hμ₁ : ∀ j, IsSymbol n A (-1) (uSet K) V (D K T.τ (.normal j) (fun _ ↦ μ))) :
    IsSymbol n ((8*(2:ℝ)^n*B+20*((2:ℝ)^n)^2*B^2)*A) (-2) (uSet K) V
      (fun v y ↦ symGamma T K f (fun _ ↦ μ) v y) := by
  let S := uSet K
  let c : ℝ := (2:ℝ)^n
  have hc : 0 ≤ c := by unfold c; positivity
  have hS : UniqueDiffOn ℝ S := uniqueDiffOn_univ.prod hK
  have lower {C : ℝ} {g : Family P} (hC : 0 ≤ C)
      (hg : Envelope n S V g (fun y ↦ ε*C*scale y^(-1:ℝ))) :
      Envelope n S V g (fun y ↦ 2*C*scale y^(-2:ℝ)) := Envelope.ofSymbol
    ((lower_symbol_order (by positivity) (by norm_num : (-2:ℝ) ≤ -1) hε hr
      (Envelope.toSymbol hg)).mono le_rfl (by
        rw [show (-1:ℝ)- -2 = 1 by norm_num,Real.rpow_one]
        apply le_of_eq
        field_simp [hε.ne']))
  have H₁ (j : Fin 2) :
      Envelope n S V (fun v y ↦ 2*D K T.τ (.normal j) f v y * D K T.τ (.normal j) (fun _ ↦ μ) v y)
        (fun y ↦ 2*(2*c*B*A)*scale y^(-2:ℝ)) := by
    refine lower (by positivity) (((((Envelope.ofSymbol (hF₁ j)).mul hS hV
      (Envelope.ofSymbol (hμ₁ j))).scalar hS hV 2).congr ?_).mono ?_)
    · intro z hz
      simp only [uncurry]
      ring
    · intro y hy
      simp only [Real.rpow_zero,mul_one,Complex.norm_ofNat,c]
      ring_nf
      rfl
  have H₂ (j : Fin 2) :
      Envelope n S V (fun v y ↦ T.a₁ j v y * D K T.τ .along f v y * D K T.τ (.normal j) (fun _ ↦ μ) v y)
        (fun y ↦ 2*(c*c*B*B*A)*scale y^(-2:ℝ)) := by
    refine lower (by positivity) ((((Envelope.ofSymbol (ha₁ j)).mul hS hV
      (Envelope.ofSymbol hF₀)).mul hS hV (Envelope.ofSymbol (hμ₁ j))).mono ?_)
    intro y hy
    simp only [Real.rpow_zero,mul_one,c]
    ring_nf
    rfl
  have H₃ (j k : Fin 2) :
      Envelope n S V (fun v y ↦ T.a₂ j k v y *
        (D K T.τ (.normal j) f v y * D K T.τ (.normal k) (fun _ ↦ μ) v y +
          D K T.τ (.normal j) (fun _ ↦ μ) v y * D K T.τ (.normal k) f v y))
        (fun y ↦ 2*(2*c*c*B*B*A)*scale y^(-2:ℝ)) := by
    refine lower (by positivity) (((Envelope.ofSymbol (ha₂ j k)).mul hS hV
      (((Envelope.ofSymbol (hF₁ j)).mul hS hV (Envelope.ofSymbol (hμ₁ k))).add hS hV
        ((Envelope.ofSymbol (hμ₁ j)).mul hS hV (Envelope.ofSymbol (hF₁ k))))).mono ?_)
    intro y hy
    simp only [Real.rpow_zero,mul_one,c]
    ring_nf
    rfl
  have h₁ := Envelope.sum Finset.univ hS hV (fun (j : Fin 2) _ ↦ H₁ j)
  have h₂ := Envelope.sum Finset.univ hS hV (fun (j : Fin 2) _ ↦ H₂ j)
  have h₃ := Envelope.sum Finset.univ hS hV (fun (j : Fin 2) _ ↦
    Envelope.sum Finset.univ hS hV (fun (k : Fin 2) _ ↦ H₃ j k))
  refine Envelope.toSymbol ((((h₁.add hS hV h₂).add hS hV h₃).congr ?_).mono ?_)
  · intro z hz
    exact (fixed_normal_gamma T K μ f z.1 z.2).symm
  · intro y hy
    simp only [Finset.sum_const,Finset.card_fin,nsmul_eq_mul,c]
    ring_nf
    rfl

theorem fixed_normal_gamma_decay_bound {T : TubeCoefficients P} {μ f : ℝ² → ℂ} {A B C : ℝ}
    (hK : UniqueDiffOn ℝ K) (hV : IsOpen V)
    (ha₂ : ∀ j k, IsSymbol n C 0 (uSet K) V (fun v y ↦ (T.a₂ j k v y : ℂ)))
    (hf₁ : ∀ j, IsSymbol n B (-1) (uSet K) V (D K T.τ (.normal j) (fun _ ↦ f)))
    (hμ₁ : ∀ j, IsSymbol n A (-1) (uSet K) V (D K T.τ (.normal j) (fun _ ↦ μ))) :
    IsSymbol n ((4*(2:ℝ)^n+8*((2:ℝ)^n)^2*C)*B*A) (-2) (uSet K) V
      (fun v y ↦ symGamma T K (fun _ ↦ f) (fun _ ↦ μ) v y) := by
  let S := uSet K
  let F : Family P := fun _ ↦ f
  let U : Family P := fun _ ↦ μ
  have hS : UniqueDiffOn ℝ S := uniqueDiffOn_univ.prod hK
  have h := Envelope.sum Finset.univ hS hV (fun (j : Fin 2) _ ↦
    (((Envelope.ofSymbol (hf₁ j)).mul hS hV (Envelope.ofSymbol (hμ₁ j))).scalar hS hV (2:ℂ)))
  have h' := Envelope.sum Finset.univ hS hV (fun (j : Fin 2) _ ↦
    Envelope.sum Finset.univ hS hV (fun (k : Fin 2) _ ↦
    (Envelope.ofSymbol (ha₂ j k)).mul hS hV
      (((Envelope.ofSymbol (hf₁ j)).mul hS hV (Envelope.ofSymbol (hμ₁ k))).add hS hV
        ((Envelope.ofSymbol (hμ₁ j)).mul hS hV (Envelope.ofSymbol (hf₁ k))))))
  refine Envelope.toSymbol (((h.add hS hV h').congr ?_).mono ?_)
  · intro z hz
    have H := fixed_normal_gamma T K μ F z.1 z.2
    have ha : D K T.τ .along F = 0 := by
      funext v z
      change deriv (fun _ : ℝ ↦ f z) v.1 = _
      simp
    rw [ha] at H
    simp only [Pi.zero_apply,mul_zero,zero_mul,Finset.sum_const_zero,add_zero] at H
    simp only [uncurry]
    rw [H]
    simp only [F]
    ring_nf
  · intro y hy
    simp only [Finset.sum_const,Finset.card_fin,nsmul_eq_mul,Complex.norm_ofNat,Real.rpow_zero,mul_one]
    rw [show (-2:ℝ) = -1 + -1 by norm_num,Real.rpow_add (scale_pos y)]
    ring_nf
    rfl

end GPFilament.InnerField
