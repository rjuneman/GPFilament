/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.StageResidualAssembly
public import GPFilament.Approximation.StageResidualFamilyNorm

/-! # Square majorants for parameter jets of the compact core -/

@[expose] public noncomputable section

open Set Metric Function Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff Topology

namespace GPFilament.StageResidualFamily

open StageResidual (ComplexSquare)
open FarSource (Field Square)
open PhaseKernel

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "slab" T => Set.prod (Set.univ : Set ℝ³) (Set.Icc (0 : ℝ) T)
local notation "Point" => ℝ³ × ℝ

theorem complexSquare_add {T : ℝ} {n : ℕ} {B D : ℝ} {f g : Point → ℂ} (hT : 0 < T)
    (hf : ComplexSquare T n B f) (hg : ComplexSquare T n D g) :
    ComplexSquare T n (2*(B+D)) (f+g) := by
  refine ⟨hf.1.add hg.1,by positivity [hf.2.1,hg.2.1],?_⟩
  intro t ht
  obtain ⟨a,ha,hA,hh⟩ := hf.2.2 t ht
  obtain ⟨b,hb,hB,hb'⟩ := hg.2.2 t ht
  have ha₀ (x) := (norm_nonneg _).trans (hh 0 (Nat.zero_le n) x)
  have hb₀ (x) := (norm_nonneg _).trans (hb' 0 (Nat.zero_le n) x)
  have hma : AEStronglyMeasurable a :=
    (Real.continuous_sqrt.comp_aestronglyMeasurable ha.aestronglyMeasurable).congr
      (.of_forall fun x ↦ Real.sqrt_sq (ha₀ x))
  have hmb : AEStronglyMeasurable b :=
    (Real.continuous_sqrt.comp_aestronglyMeasurable hb.aestronglyMeasurable).congr
      (.of_forall fun x ↦ Real.sqrt_sq (hb₀ x))
  have hmaj (x : ℝ³) : (a x+b x)^2 ≤ 2*(a x^2+b x^2) := by nlinarith only [sq_nonneg (a x-b x)]
  have hi := (ha.add hb).const_mul 2
  have hab := hi.mono' ((hma.add hmb).pow 2) (.of_forall fun x ↦
    (Real.norm_of_nonneg (sq_nonneg _)).trans_le (hmaj x))
  refine ⟨fun x ↦ a x+b x,hab,?_,?_⟩
  · have H := integral_mono hab hi hmaj
    rw [integral_const_mul] at H
    change _ ≤ 2*∫ x, a x^2+b x^2 at H
    rw [integral_add ha hb] at H
    exact H.trans (by nlinarith only [hA,hB,sq_nonneg B,sq_nonneg D,mul_nonneg hf.2.1 hg.2.1])
  · intro k hk x
    have hp : (x,t) ∈ slab T := ⟨mem_univ _,ht⟩
    rw [iteratedFDerivWithin_add_apply ((hf.1 _ hp).of_le (by simp))
      ((hg.1 _ hp).of_le (by simp)) (Wave.slab_uniqueDiff hT) hp]
    exact (norm_add_le ..).trans (add_le_add (hh k hk x) (hb' k hk x))

theorem complexSquare_of_real {T : ℝ} {n : ℕ} {B : ℝ} {f : Field}
    (hT : 0 < T) (h : Square T n B f) (L : ℝ →L[ℝ] ℂ) :
    ComplexSquare T n (‖L‖*B) (L ∘ uncurry f) := by
  refine ⟨L.contDiff.comp_contDiffOn h.1,by positivity [h.2.1],?_⟩
  intro t ht
  obtain ⟨a,ha,hA,hh⟩ := h.2.2 t ht
  refine ⟨fun x ↦ ‖L‖*a x,by simpa only [mul_pow] using ha.const_mul (‖L‖^2),?_,?_⟩
  · simp_rw [mul_pow,integral_const_mul]
    exact mul_le_mul_of_nonneg_left hA (by positivity)
  · intro k hk x
    have hp : (x,t) ∈ slab T := ⟨mem_univ _,ht⟩
    exact (L.norm_iteratedFDerivWithin_comp_left (h.1 _ hp) (Wave.slab_uniqueDiff hT) hp
      (by simp : (k : ℕ∞ω) ≤ ∞)).trans (mul_le_mul_of_nonneg_left (hh k hk x) (by positivity))

theorem complexSquare_mul {T : ℝ} {n : ℕ} {B D : ℝ} {f g : Point → ℂ}
    (hT : 0 < T) (hf : JetBound n (slab T) f B) (hg : ComplexSquare T n D g) :
    ComplexSquare T n (‖(ContinuousLinearMap.mul ℝ ℂ)‖*(2:ℝ)^n*B*D) (f*g) := by
  let L : ℂ →L[ℝ] ℂ →L[ℝ] ℂ := ContinuousLinearMap.mul ℝ ℂ
  let C := ‖L‖*(2:ℝ)^n*B
  have hC : 0 ≤ C := by dsimp [C]; positivity [hf.nonneg]
  refine ⟨hf.smooth.mul hg.1,mul_nonneg hC hg.2.1,?_⟩
  intro t ht
  obtain ⟨a,ha,hA,hh⟩ := hg.2.2 t ht
  refine ⟨fun x ↦ C*a x,by simpa only [mul_pow] using ha.const_mul (C^2),?_,?_⟩
  · simp_rw [mul_pow,integral_const_mul]
    simpa only [C,L,mul_pow] using mul_le_mul_of_nonneg_left hA (sq_nonneg C)
  · intro k hk x
    have hp : (x,t) ∈ slab T := ⟨mem_univ _,ht⟩
    have h := bilinear_iterated_bound L (Wave.slab_uniqueDiff hT) hp
      (hf.smooth.of_le (by simp)) (hg.1.of_le (by simp)) hf.nonneg ((norm_nonneg _).trans (hh 0 (Nat.zero_le _) x))
      (fun j hj ↦ hf.bound j (hj.trans hk) _ hp) (fun j hj ↦ hh j (hj.trans hk) x) (N := k)
    refine h.trans ?_
    dsimp [C]
    have ha₀ : 0 ≤ a x := (norm_nonneg _).trans (hh 0 (Nat.zero_le n) x)
    have hb₀ := hf.nonneg
    have hpow : (2:ℝ)^k ≤ 2^n := pow_le_pow_right₀ (by norm_num) hk
    gcongr

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- The parameter jets of a square family have square-integrable slab derivatives. -/
def ComplexJetSquare (V : Set P) (T : ℝ) (q n : ℕ) (B : ℝ) (f : P → ℝ³ → ℝ → ℂ) : Prop :=
  Smooth V T f ∧ ∀ j ≤ q, ∀ p ∈ V, ∀ v : Fin j → P, (∀ l, ‖v l‖ ≤ 1) →
    ComplexSquare T n B (uncurry (jet V f j v p))

theorem complexSquare_congr {T : ℝ} {n : ℕ} {B : ℝ} {f g : Point → ℂ}
    (h : ComplexSquare T n B f) (he : EqOn g f (slab T)) : ComplexSquare T n B g := by
  refine ⟨h.1.congr he,h.2.1,?_⟩
  intro t ht
  obtain ⟨a,ha,hA,hh⟩ := h.2.2 t ht
  exact ⟨a,ha,hA,fun k hk x ↦ by
    change ‖iteratedFDerivWithin ℝ k g (slab T) (x,t)‖ ≤ _
    rw [he.iteratedFDerivWithin k (show (x,t) ∈ slab T from ⟨mem_univ _,ht⟩)]
    exact hh k hk x⟩

theorem jet_congr_family {V : Set P} {T : ℝ} {f g : P → ℝ³ → ℝ → ℂ} {p : P}
    (hp : p ∈ V) (j : ℕ) (v : Fin j → P)
    (h : ∀ p ∈ V, ∀ x t, t ∈ Icc 0 T → g p x t = f p x t)
    (x : ℝ³) {t : ℝ} (ht : t ∈ Icc 0 T) : jet V g j v p x t = jet V f j v p x t := by
  have he : EqOn (fun p ↦ g p x t) (fun p ↦ f p x t) V := fun p hp ↦ h p hp x t ht
  unfold jet
  rw [he.iteratedFDerivWithin j hp]

theorem ComplexJetSquare.congr {V : Set P} {T : ℝ} {q n : ℕ} {B : ℝ} {f g : P → ℝ³ → ℝ → ℂ}
    (hf : ComplexJetSquare V T q n B f)
    (h : ∀ p ∈ V, ∀ x t, t ∈ Icc 0 T → g p x t = f p x t) : ComplexJetSquare V T q n B g :=
  ⟨hf.1.congr_family h,fun j hj p hp v hv ↦ complexSquare_congr (hf.2 j hj p hp v hv)
    (fun z hz ↦ jet_congr_family hp j v h z.1 hz.2)⟩

set_option maxHeartbeats 600000 in
/-- The compact support assertion persists after differentiation in the parameter because the
physical ball is uniform across the family. -/
theorem core_family_square {R : ℝ} :
    ∃ C ≥ 0, ∀ {V : Set P}, IsOpen V → ∀ {ε T B : ℝ}, 0 < ε → ε ≤ 1 → 0 < T →
      ∀ {q n : ℕ} {F : P → ℝ³ → ℝ → ℂ},
      JetBound (q+n) (V ×ˢ slab T) (fun z : P × ℝ³ × ℝ ↦ F z.1 z.2.1 z.2.2) B →
      (∀ p ∈ V, ∀ x t, t ∈ Icc 0 T → R < ‖ε • x‖ → F p x t = 0) →
      ComplexJetSquare V T q n (C*ε⁻¹^2*B) F := by
  obtain ⟨C,hC,h⟩ := StageResidual.core_square_compressed (R := R)
  refine ⟨C,hC,?_⟩
  intro V hV ε T B hε he hT q n F hf hz
  have hFs : Smooth V T F := hf.smooth
  refine ⟨hFs,fun j hj p hp v hv ↦ ?_⟩
  have hjet : JetBound n (slab T) (uncurry (jet V F j v p)) B :=
    ⟨hf.nonneg,(hFs.jet hV.uniqueDiffOn hT j v).slice hp,fun k hk z hz ↦
      (norm_mixed_jet_le hFs hV.uniqueDiffOn hT hp z.1 hz.2 j k v hv).trans
        (hf.bound (j+k) (by omega) _ ⟨hp,hz⟩)⟩
  refine h hε he hf.nonneg hjet ?_
  intro k hk x τ hτ hx
  let O : Set Point := {z | R < ‖ε • z.1‖}
  have hO : IsOpen O := isOpen_lt continuous_const (continuous_fst.const_smul ε).norm
  have hloc : EqOn (uncurry (jet V F j v p)) (fun _ ↦ 0) ((slab T) ∩ O) := by
    intro z hz'
    have he : EqOn (fun p ↦ F p z.1 z.2) (fun _ ↦ (0:ℂ)) V :=
      fun p hp ↦ hz p hp z.1 z.2 hz'.1.2 hz'.2
    change iteratedFDerivWithin ℝ j (fun p ↦ F p z.1 z.2) V p v = 0
    rw [he.iteratedFDerivWithin j hp]
    simp
  have hset : (slab T) ∩ O =ᶠ[𝓝 (x,τ)] slab T := by
    filter_upwards [hO.mem_nhds hx] with z hz
    exact ⟨fun h ↦ h.1,fun h ↦ ⟨h,hz⟩⟩
  change iteratedFDerivWithin ℝ k (uncurry (jet V F j v p)) (slab T) (x,τ) = 0
  rw [← iteratedFDerivWithin_congr_set hset,
    hloc.iteratedFDerivWithin k (show (x,τ) ∈ (slab T) ∩ O from ⟨⟨mem_univ _,hτ⟩,hx⟩)]
  simp

end GPFilament.StageResidualFamily

end
