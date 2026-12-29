/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.TubeOperatorIdentity
public import GPFilament.Phase.Residual

/-! # The physical-time slices of an inner-stage tube family -/

@[expose] public noncomputable section

open Set Metric Function
open scoped ContDiff

namespace GPFilament.InnerField

open PhaseKernel TubeOperator

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

theorem chord_injective {L m : ℝ} (hL : 0 < L) (hm : 0 < m) {c : ℝ → ℝ³}
    (hp : Periodic c L)
    (hC : ∀ s h, |h| ≤ L/2 → m*|h| ≤ ‖c (s+h)-c s‖) : InjOn c (Ico 0 L) := by
  intro s hs t ht he
  let d := toIcoMod hL (-(L/2)) (t-s)
  let j := toIcoDiv hL (-(L/2)) (t-s)
  have hd := toIcoMod_mem_Ico hL (-(L/2)) (t-s)
  have hd' : |d| ≤ L/2 := abs_le.mpr ⟨hd.1,by linarith [hd.2]⟩
  have ht' : t = (s+d)+j • L := by
    rw [add_assoc,show d+j • L = t-s from toIcoMod_add_toIcoDiv_zsmul hL _ _]
    ring
  have hc : c (s+d) = c s := by
    rw [ht',hp.zsmul] at he
    exact he.symm
  have h := hC s d hd'
  rw [hc,sub_self,norm_zero] at h
  have hd₀ : d = 0 := abs_eq_zero.mp (le_antisymm (nonpos_of_mul_nonpos_right h hm) (abs_nonneg _))
  have hmod : t = s+j • L := by simpa [hd₀] using ht'
  have hj₁ : -(1:ℝ) < (j:ℝ) := by
    rw [zsmul_eq_mul] at hmod
    have H : -L < (j:ℝ)*L := by linarith [hs.1,hs.2,ht.1,ht.2]
    exact lt_of_mul_lt_mul_right (by simpa using H) hL.le
  have hj₂ : (j:ℝ) < 1 := by
    rw [zsmul_eq_mul] at hmod
    have H : (j:ℝ)*L < L := by linarith [hs.1,hs.2,ht.1,ht.2]
    exact lt_of_mul_lt_mul_right (by simpa using H) hL.le
  have hj₀ : j = 0 := by
    have h₁ : (-1:ℤ) < j := by exact_mod_cast hj₁
    have h₂ : j < (1:ℤ) := by exact_mod_cast hj₂
    omega
  simpa [hj₀] using hmod.symm

theorem physical_family {L m T a : ℝ} (hL : 0 < L) (hm : 0 < m) (ha : 0 < a)
    {K : Set P} {q : P} (hq : q ∈ K) {lam : ℝ × P → ℝ}
    {N : ℕ} {M : ℕ → ℝ} {γ e₁ e₂ : ℝ → ℝ × P → ℝ³}
    (hf : IsTubeFamily L N M m (Icc 0 T ×ˢ K) lam γ e₁ e₂) :
    let Γ := fun s t ↦ γ s (t/a,q)
    let E₁ := fun s t ↦ e₁ s (t/a,q)
    let E₂ := fun s t ↦ e₂ s (t/a,q)
    IsConstantSpeedFamily L (a*T) Γ ∧ IsOrientedNormalFrame L (a*T) Γ E₁ E₂ := by
  dsimp only
  have ht (t : ℝ) (ht : t ∈ Icc 0 (a*T)) : (t/a,q) ∈ Icc 0 T ×ˢ K :=
    ⟨⟨div_nonneg ht.1 ha.le,(div_le_iff₀ ha).mpr (by simpa [mul_comm] using ht.2)⟩,hq⟩
  have hs {f : ℝ → ℝ × P → ℝ³} (h : ContDiffOn ℝ ∞ (uncurry f) (univ ×ˢ (Icc 0 T ×ˢ K))) :
      ContDiffOn ℝ ∞ (uncurry (fun s t ↦ f s (t/a,q))) (univ ×ˢ Icc 0 (a*T)) :=
    h.comp (show ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ (p.1,(p.2/a,q))) from by fun_prop).contDiffOn
      (fun p hp ↦ ⟨mem_univ _,ht _ hp.2⟩)
  have hspeed (t : ℝ) (h : t ∈ Icc 0 (a*T)) :
      speed (fun s t ↦ γ s (t/a,q)) t = lam (t/a,q) :=
    (hf.framed (t/a,q) (ht t h)).speed 0
  refine ⟨⟨⟨hs hf.curve.smooth,fun t h ↦ (hf.periodic _ (ht t h)).1,
    fun t h ↦ chord_injective hL hm (hf.periodic _ (ht t h)).1 (hf.chord _ (ht t h)),?_⟩,?_⟩,
    ⟨⟨hs hf.fst.smooth,hs hf.snd.smooth⟩,fun t h ↦ (hf.periodic _ (ht t h)).2,
      fun t h ↦ (hf.framed _ (ht t h)).orthonormal,?_⟩⟩
  · intro t h s
    exact norm_ne_zero_iff.mp ((hf.framed _ (ht t h)).speed s |>.trans_ne (hf.framed _ (ht t h)).pos.ne')
  · intro t h s
    exact ((hf.framed _ (ht t h)).speed s).trans (hspeed t h).symm
  · intro t h s
    have H := hf.framed _ (ht t h)
    rw [show ‖deriv (fun x ↦ γ x (t/a,q)) s‖ = lam (t/a,q) from H.speed s]
    exact H.cross_eq s

end GPFilament.InnerField
