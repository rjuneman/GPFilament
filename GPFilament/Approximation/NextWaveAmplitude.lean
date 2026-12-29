/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.NextWaveEstimates

/-! # The amplitude obtained from the next wave -/

@[expose] public noncomputable section

open Set Filter Function
open scoped ContDiff Topology

namespace GPFilament.NextWave

open FarSource

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

theorem rate_off_support {T : ℝ} {χ f g : Field}
    (he : ∀ x t, t ∈ Icc 0 T → (x,t) ∉ tsupport (uncurry χ) → f x t = g x t)
    (x : ℝ³) {t : ℝ} (ht : t ∈ Icc 0 T) (hx : (x,t) ∉ tsupport (uncurry χ)) :
    slabRate T f x t = slabRate T g x t := by
  let U := (tsupport (uncurry χ))ᶜ
  have ho : IsOpen U := (isClosed_closure (s := Function.support (uncurry χ))).isOpen_compl
  have hm : U ∈ 𝓝 (x,t) := ho.mem_nhds hx
  have H : ContinuousAt (fun s : ℝ ↦ (x,s)) t :=
    (continuous_const.prodMk continuous_id).continuousAt
  have he' : ∀ᶠ s in 𝓝 t, (x,s) ∈ U := H.tendsto hm
  have hs : f x =ᶠ[𝓝[Icc 0 T] t] g x := by
    filter_upwards [he'.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with s hU hs
    exact he x s hs hU
  exact hs.derivWithin_eq_of_mem ht

theorem half_add {T A B q : ℝ} (hT : 0 < T) {n : ℕ} {f g : Field}
    (hf : Bounded T n A f) (hfS : Square T n A f)
    (hg : Bounded T n B g) (hgS : Square T n B g) :
    Bounded T n (A + |q| * B) (fun x t ↦ (f x t + q*g x t)/2) ∧
    Square T n (A + |q| * B) (fun x t ↦ (f x t + q*g x t)/2) := by
  have hA := add_nonneg hf.2.1 (mul_nonneg (abs_nonneg q) hg.2.1)
  have he : ∀ x t, t ∈ Icc 0 T → (f x t + q*g x t)/2 =
      ((1/2 : ℝ) • (f + q • g)) x t := by
    intro x t _
    change _ = (1/2 : ℝ) * (f x t + q*g x t)
    ring
  have h := (weighted_scale hT (1/2 : ℝ) (weighted_add hT hf (weighted_scale hT q hg))).congr he
  refine ⟨h.mono le_rfl (by rw [abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]; linarith) (fun _ ↦ zero_le_one), ?_⟩
  have hS := (square_scale hT (1/2 : ℝ) (square_add hT hfS (square_scale hT q hgS))).congr he
  convert hS using 2
  rw [abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
  ring

theorem half_add_rate {T q : ℝ} (hT : 0 < T) {f g : Field} (hf : Smooth T f) (hg : Smooth T g)
    (x : ℝ³) {t : ℝ} (ht : t ∈ Icc 0 T) :
    slabRate T (fun x t ↦ (f x t + q*g x t)/2) x t = (slabRate T f x t + q*slabRate T g x t)/2 := by
  have H := ((time_derivative hT hf x ht).add ((time_derivative hT hg x ht).const_mul q)).div_const 2
  exact H.derivWithin (uniqueDiffOn_Icc hT t ht)

end GPFilament.NextWave
