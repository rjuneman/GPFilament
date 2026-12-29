/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.InnerResidualCore
public import GPFilament.Approximation.WaveResidualEnvelope

/-! # Symbol bookkeeping for the core residual -/

@[expose] public noncomputable section

open Set Metric Function
open scoped ContDiff

namespace GPFilament.InnerField

open ProfileUpdate SymbolCalculus WaveResidual

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
variable {K : Set P} {V : Set ℝ²} {n : ℕ}

theorem symbol_sum₀ {J : Type} (s : Finset J) (hK : UniqueDiffOn ℝ K) (hV : IsOpen V)
    {f : J → P → ℝ² → ℂ} {B : ℝ} (h : ∀ i ∈ s, IsSymbol n B 0 K V (f i)) :
    IsSymbol n ((s.card : ℝ)*B) 0 K V (fun v y ↦ ∑ i ∈ s, f i v y) :=
  Envelope.toSymbol ((Envelope.sum s hK hV fun i hi ↦ Envelope.ofSymbol (h i hi)).mono
    (by intro y hy; simp [nsmul_eq_mul]))

theorem symbol_mul₀ (hK : UniqueDiffOn ℝ K) (hV : IsOpen V)
    {A B : ℝ} {f g : P → ℝ² → ℂ} (hf : IsSymbol n A 0 K V f) (hg : IsSymbol n B 0 K V g) :
    IsSymbol n ((2:ℝ)^n*A*B) 0 K V (fun v y ↦ f v y * g v y) :=
  Envelope.toSymbol (((Envelope.ofSymbol hf).mul hK hV (Envelope.ofSymbol hg)).mono
    (by intro y hy; simp))

theorem core_secondTail_bound {𝒯 : TubeCoefficients P} {A B : ℝ}
    (hK : UniqueDiffOn ℝ K) (hV : IsOpen V)
    (ha : IsSymbol n A 0 (uSet K) V (fun v y ↦ (𝒯.a v y : ℂ)))
    (ha₁ : ∀ j, IsSymbol n A 0 (uSet K) V (fun v y ↦ (𝒯.a₁ j v y : ℂ)))
    (ha₂ : ∀ j k, IsSymbol n A 0 (uSet K) V (fun v y ↦ (𝒯.a₂ j k v y : ℂ)))
    (f : Direction → Direction → Family P)
    (hF : ∀ i j, IsSymbol n B 0 (uSet K) V (f i j)) :
    IsSymbol n (7*(2:ℝ)^n*A*B) 0 (uSet K) V
      (fun v y ↦ secondTail 𝒯 v y (fun i j ↦ f i j v y)) := by
  have hS : UniqueDiffOn ℝ (uSet K) := uniqueDiffOn_univ.prod hK
  have h₀ := symbol_mul₀ hS hV ha (hF .along .along)
  have h₁ (j : Fin 2) := symbol_mul₀ hS hV (ha₁ j) (hF .along (.normal j))
  have h₂ (j k : Fin 2) := symbol_mul₀ hS hV (ha₂ j k) (hF (.normal j) (.normal k))
  have hm := symbol_sum₀ (Finset.univ : Finset (Fin 2)) hS hV (fun j _ ↦ h₁ j)
  have hn := symbol_sum₀ (Finset.univ : Finset (Fin 2)) hS hV
    (fun j _ ↦ symbol_sum₀ (Finset.univ : Finset (Fin 2)) hS hV (fun k _ ↦ h₂ j k))
  have H := (h₀.add hS hV hm).add hS hV hn
  change IsSymbol n (7*2^n*A*B) 0 (uSet K) V
    (fun v y ↦ (𝒯.a v y : ℂ)*f .along .along v y +
      ∑ j : Fin 2, (𝒯.a₁ j v y : ℂ)*f .along (.normal j) v y +
      ∑ j : Fin 2, ∑ k : Fin 2, (𝒯.a₂ j k v y : ℂ)*f (.normal j) (.normal k) v y)
  convert H using 1
  norm_num
  ring

theorem core_gammaError_bound {𝒯 : TubeCoefficients P} {A B C : ℝ} {f g : Family P}
    (hK : UniqueDiffOn ℝ K) (hV : IsOpen V)
    (ha : IsSymbol n A 0 (uSet K) V (fun v y ↦ (𝒯.a v y : ℂ)))
    (ha₁ : ∀ j, IsSymbol n A 0 (uSet K) V (fun v y ↦ (𝒯.a₁ j v y : ℂ)))
    (ha₂ : ∀ j k, IsSymbol n A 0 (uSet K) V (fun v y ↦ (𝒯.a₂ j k v y : ℂ)))
    (hF : ∀ i, IsSymbol n B 0 (uSet K) V (D K 𝒯.τ i f))
    (hG : ∀ i, IsSymbol n C 0 (uSet K) V (D K 𝒯.τ i g)) :
    IsSymbol n (7*4^n*A*B*C) 0 (uSet K) V (gammaError 𝒯 K f g) := by
  have hS : UniqueDiffOn ℝ (uSet K) := uniqueDiffOn_univ.prod hK
  have H := core_secondTail_bound hK hV ha ha₁ ha₂
    (fun i j v y ↦ D K 𝒯.τ i f v y * D K 𝒯.τ j g v y)
    (fun i j ↦ symbol_mul₀ hS hV (hF i) (hG j))
  refine symbol_congr (H.mono le_rfl ?_) (fun x hx ↦ (gammaError_formula 𝒯 K f g x.1 x.2).symm)
  rw [show (4:ℝ) = 2*2 by norm_num,mul_pow]
  ring_nf
  rfl

theorem core_opError_bound {𝒯 : TubeCoefficients P} {A B C F J : ℝ} {f : Family P}
    (hK : UniqueDiffOn ℝ K) (hV : IsOpen V)
    (ha : IsSymbol n A 0 (uSet K) V (fun v y ↦ (𝒯.a v y : ℂ)))
    (ha₁ : ∀ j, IsSymbol n A 0 (uSet K) V (fun v y ↦ (𝒯.a₁ j v y : ℂ)))
    (ha₂ : ∀ j k, IsSymbol n A 0 (uSet K) V (fun v y ↦ (𝒯.a₂ j k v y : ℂ)))
    (hB : ∀ i, IsSymbol n A 0 (uSet K) V (𝒯.b i))
    (hD : ∀ j, IsSymbol n B 0 (uSet K) V (𝒯.b₁ j))
    (hF : ∀ i j, IsSymbol n C 0 (uSet K) V (D K 𝒯.τ i (D K 𝒯.τ j f)))
    (h₁ : IsSymbol n C 0 (uSet K) V (D K 𝒯.τ .along f))
    (h₂ : IsSymbol n C 0 (uSet K) V (D K 𝒯.τ .time f))
    (h₃ : ∀ j, IsSymbol n F 0 (uSet K) V (D K 𝒯.τ (.normal j) f))
    (hTime : IsSymbol n J 0 (uSet K) V (fun v y ↦ Complex.I * 𝒯.σ * D K 𝒯.τ .time f v y)) :
    IsSymbol n ((2:ℝ)^n*(9*A*C+2*B*F)+J) 0 (uSet K) V (opError 𝒯 K f) := by
  have hS : UniqueDiffOn ℝ (uSet K) := uniqueDiffOn_univ.prod hK
  have hTail := core_secondTail_bound hK hV ha ha₁ ha₂ _ hF
  have hP₀ := symbol_mul₀ hS hV (hB 0) h₁
  have hP₁ := symbol_mul₀ hS hV (hB 1) h₂
  have hDrift := symbol_sum₀ (Finset.univ : Finset (Fin 2)) hS hV
    (fun i _ ↦ symbol_mul₀ hS hV (hD i) (h₃ i))
  have H := ((hTail.add hS hV (hP₀.add hS hV hP₁)).add hS hV hDrift).add hS hV hTime
  refine symbol_congr (H.mono le_rfl ?_) (fun z hz ↦ (opError_formula 𝒯 K f z.1 z.2).symm)
  norm_num
  ring_nf
  rfl

end GPFilament.InnerField
