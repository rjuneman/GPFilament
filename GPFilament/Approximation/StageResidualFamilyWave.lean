/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.FarSourceFamilyUniform
public import GPFilament.Approximation.StageResidualWave

/-! # Square bounds for the differentiated exterior wave terms -/

@[expose] public noncomputable section

open Set Function
open scoped ContDiff

namespace GPFilament.StageResidualFamily

open FarSource (Field Square Bounded Weighted)
open FarSourceFamily

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- Spatial compression of a family preserves the parameter directions. -/
theorem square_compress {V : Set P} {ε T A : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1) (hT : 0 < T)
    {m q : ℕ} {f : P → Field} (hf : JetBound V T q (Square T m A) f) :
    JetBound V T q (Square T m (ε⁻¹^2*A)) (fun p ↦ StageResidual.scaledSpace ε (f p)) := by
  let L (z : P × ℝ³ × ℝ) := (z.1,ε • z.2.1,z.2.2)
  have hL : ContDiff ℝ ∞ L := by unfold L; fun_prop
  refine ⟨ContDiffOn.comp hf.1 hL.contDiffOn (fun z hz ↦ ⟨hz.1,mem_univ _,hz.2.2⟩),?_⟩
  intro j hj p hp v hv
  exact StageResidual.square_scaledSpace hε hε₁ hT (hf.2 j hj p hp v hv)

theorem square_family_rate {V : Set P} (hV : IsOpen V) {T A : ℝ} (hT : 0 < T)
    {m q : ℕ} {f : P → Field} (h : JetBound V T q (Square T (m+1) A) f) :
    JetBound V T q (Square T m A) (fun p ↦ slabRate T (f p)) :=
  ⟨h.1.slabRate hV.uniqueDiffOn hT,fun i hi p hp v hv ↦ ((h.2 i hi p hp v hv).rate hT).congr
    (fun x _ ht ↦ paramJet_slabRate h.1 hV hT i v hp x ht)⟩

theorem square_family_dx {V : Set P} (hV : IsOpen V) {T A : ℝ} (hT : 0 < T)
    {m q : ℕ} {f : P → Field} (h : JetBound V T q (Square T (m+1) A) f) (j : Fin 3) :
    JetBound V T q (Square T m A) (fun p ↦ slabDeriv (f p) j) :=
  ⟨smooth_slabDeriv h.1 hV.uniqueDiffOn hT j,fun i hi p hp v hv ↦ ((h.2 i hi p hp v hv).dx hT j).congr
    (fun x _ ht ↦ paramJet_slabDeriv h.1 hV hT j i v hp x ht)⟩

theorem square_family_scale {V : Set P} (hV : IsOpen V) {T A : ℝ} (hT : 0 < T)
    {m q : ℕ} {f : P → Field} (h : JetBound V T q (Square T m A) f) (a : ℝ) :
    JetBound V T q (Square T m (|a| * A)) (a • f) :=
  ⟨contDiffOn_const.mul h.1,fun i hi p hp v hv ↦ (FarSource.square_scale hT a (h.2 i hi p hp v hv)).congr
    (fun x _ ht ↦ jet_scale hV h.1 hp i v a x ht)⟩

theorem square_family_add {V : Set P} (hV : IsOpen V) {T A B : ℝ} (hT : 0 < T)
    {m q : ℕ} {f g : P → Field} (hf : JetBound V T q (Square T m A) f)
    (hg : JetBound V T q (Square T m B) g) :
    JetBound V T q (Square T m (2*(A+B))) (f+g) :=
  hf.add hV hg (FarSource.square_add hT) (fun h e ↦ h.congr e)

/-- The wave budgets give square bounds for the normalized imaginary residual and for the
combination of source, rate and drift that equals the normalized real residual. -/
theorem wave_cut_square {V : Set P} (hV : IsOpen V) {ε T A B D J : ℝ}
    (hε : 0 < ε) (hε₁ : ε ≤ 1) (hT : 0 < T) (hJ : 0 ≤ J) (hA : 0 ≤ A) (hB : 0 ≤ B)
    {m q : ℕ} {F H a b : P → Field} {K : Fin 3 → P → Field}
    (hw : IsOuterWaveFamily V q ε T (m+1) A B D F H a b)
    (hF : IsSmoothSlabFamily V T F) (hH : IsSmoothSlabFamily V T H)
    (hK : ∀ i, JetBound V T q (Bounded T m J) (K i)) :
    let Q := 2 * ((2:ℝ) * (m+2)*B + (√2 * ε) * (m+2)*A)
    let L := ε⁻¹^2*Q
    let F₀ := ε⁻¹^2*(30*(m+2)*A)
    let D₀ := (4:ℝ)^q*((2:ℝ)^m*J*L)
    let scale (f : P → Field) := fun p ↦ StageResidual.scaledSpace ε (f p)
    let H₁ := (ε / √2) • scale (fun p ↦ slabRate T (H p)) +
      (-ε^2) • scale F +
      ((K 0 * scale (fun p ↦ slabDeriv (H p) 0) +
        K 1 * scale (fun p ↦ slabDeriv (H p) 1)) +
        K 2 * scale (fun p ↦ slabDeriv (H p) 2))
    JetBound V T q (Square T m (24*(L+F₀+D₀))) H₁ ∧
      JetBound V T q (Square T m L) (scale H) := by
  intro Q L F₀ D₀ scale H₁
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hF₀ : 0 ≤ F₀ := by dsimp [F₀]; positivity
  have hD₀ : 0 ≤ D₀ := by dsimp [D₀]; positivity
  have hHw : JetBound V T q (Square T (m+1) Q) H :=
    ⟨hH,fun i hi p hp v hv ↦ by
      simpa only [Q,Nat.cast_add,Nat.cast_one,add_assoc,show (1:ℝ)+1 = 2 by norm_num] using
        StageResidual.outerImag_square hε.le hT (hw i hi p hp v hv)⟩
  have hFw : JetBound V T q (Square T m (30*(m+2)*A)) F :=
    ⟨hF,fun i hi p hp v hv ↦ StageResidual.outerSource_square hT (hw i hi p hp v hv)⟩
  have hτ := square_family_scale hV hT
    (square_compress hε hε₁ hT (square_family_rate hV hT hHw)) (ε/√2)
  have hεrt : |ε/√2| ≤ 1 := by
    rw [abs_of_nonneg (by positivity)]
    exact (div_le_one (by positivity)).mpr (hε₁.trans (Real.one_le_sqrt.mpr (by norm_num)))
  have hτ' := hτ.mono (Q' := Square T m L) (fun _ h ↦ h.mono le_rfl (mul_le_of_le_one_left hL hεrt))
  have hsrc := square_family_scale hV hT (square_compress hε hε₁ hT hFw) (-ε^2)
  have hεsq : |-ε^2| ≤ 1 := by
    rw [abs_neg,abs_of_nonneg (sq_nonneg _)]
    exact pow_le_one₀ hε.le hε₁
  have hsrc' := hsrc.mono (Q' := Square T m F₀) (fun _ h ↦ h.mono le_rfl (mul_le_of_le_one_left hF₀ hεsq))
  have hd (i : Fin 3) := square_product hV hT hJ hL (hK i)
    (square_compress hε hε₁ hT (square_family_dx hV hT hHw i))
  have hd' := square_family_add hV hT (square_family_add hV hT (hd 0) (hd 1)) (hd 2)
  have hsum := square_family_add hV hT (square_family_add hV hT hτ' hsrc') hd'
  exact ⟨hsum.mono (fun _ h ↦ h.mono le_rfl (by dsimp only [D₀] at hD₀ ⊢; linarith)),
    (square_compress hε hε₁ hT hHw).mono (fun _ h ↦ h.mono (Nat.le_succ m) le_rfl)⟩

end GPFilament.StageResidualFamily

end
