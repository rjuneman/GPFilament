/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.FarSourceFamilyBounds

/-! # Uniform calculus for the coefficients of the far source with a parameter -/

@[expose] public noncomputable section

open Set Function MeasureTheory Real
open scoped ContDiff

namespace GPFilament.FarSourceFamily

open FarSource (Field Weighted Bounded Cubic Square weighted_add weighted_scale square_add square_scale
  square_of_weighted weight_le_one dx rate)

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-- The parameter domain for each member of a collection and the common jet order. -/
class Domain (ι P : Type) [NormedAddCommGroup P] [NormedSpace ℝ P] where
  set : ι → Set P
  isOpen : ∀ i, IsOpen (set i)
  nonempty : ∀ i, (set i).Nonempty
  order : ℕ

variable {ι P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [Domain ι P]

abbrev dom (i : ι) : Set P := Domain.set i
abbrev ord (ι P : Type) [NormedAddCommGroup P] [NormedSpace ℝ P] [Domain ι P] : ℕ := Domain.order ι P

def UW (T : ι → ℝ) (m : ℕ) (u : ι → ℝ) (w : ℝ³ → ℝ) (f : ι → P → Field) : Prop :=
  ∃ C ≥ 0, ∀ i, JetBound (dom i) (T i) (ord ι P) (Weighted (T i) m (C*u i) w) (f i)

def US (T : ι → ℝ) (m : ℕ) (u : ι → ℝ) (f : ι → P → Field) : Prop :=
  ∃ C ≥ 0, ∀ i, JetBound (dom i) (T i) (ord ι P) (Square (T i) m (C*u i)) (f i)

abbrev UB (T : ι → ℝ) (m : ℕ) (u : ι → ℝ) (f : ι → P → Field) := UW T m u 1 f
abbrev UY (T : ι → ℝ) (m : ℕ) (u : ι → ℝ) (f : ι → P → Field) := UW T m u Wave.weight f

variable {T : ι → ℝ} {m : ℕ} {u v z : ι → ℝ} {f g : ι → P → Field} {w w' : ℝ³ → ℝ}

theorem UW.congr (h : UW T m u w f)
    (he : ∀ i, ∀ p ∈ dom i, ∀ x t, t ∈ Icc 0 (T i) → g i p x t = f i p x t) : UW T m u w g := by
  obtain ⟨C,hC,h⟩ := h
  exact ⟨C,hC,fun i ↦ (h i).congr (fun h e ↦ h.congr e) (he i)⟩

theorem US.congr (h : US T m u f)
    (he : ∀ i, ∀ p ∈ dom i, ∀ x t, t ∈ Icc 0 (T i) → g i p x t = f i p x t) : US T m u g := by
  obtain ⟨C,hC,h⟩ := h
  exact ⟨C,hC,fun i ↦ (h i).congr (fun h e ↦ h.congr e) (he i)⟩

theorem UW.le (h : UW T m u w f) (hw : ∀ x, 0 ≤ w x) (huz : ∀ i, u i ≤ z i) : UW T m z w f := by
  obtain ⟨C,hC,h⟩ := h
  exact ⟨C,hC,fun i ↦ (h i).mono fun _ h ↦ h.mono le_rfl (mul_le_mul_of_nonneg_left (huz i) hC) hw⟩

theorem US.le (h : US T m u f) (huz : ∀ i, u i ≤ z i) : US T m z f := by
  obtain ⟨C,hC,h⟩ := h
  exact ⟨C,hC,fun i ↦ (h i).mono fun _ h ↦ h.mono le_rfl (mul_le_mul_of_nonneg_left (huz i) hC)⟩

theorem UW.restrict {n : ℕ} (h : UW T m u w f) (hn : n ≤ m) (hw : ∀ x, 0 ≤ w x) : UW T n u w f := by
  obtain ⟨C,hC,h⟩ := h
  exact ⟨C,hC,fun i ↦ (h i).mono fun _ h ↦ h.mono hn le_rfl hw⟩

theorem US.restrict {n : ℕ} (h : US T m u f) (hn : n ≤ m) : US T n u f := by
  obtain ⟨C,hC,h⟩ := h
  exact ⟨C,hC,fun i ↦ (h i).mono fun _ h ↦ h.mono hn le_rfl⟩

theorem UW.lower (h : UW T (m+1) u w f) (hw : ∀ x, 0 ≤ w x) : UW T m u w f :=
  h.restrict (Nat.le_succ m) hw

theorem US.lower (h : US T (m+1) u f) : US T m u f :=
  h.restrict (Nat.le_succ m)

theorem UW.weight_mono (h : UW T m u w f) (hw : ∀ x, w x ≤ w' x) : UW T m u w' f := by
  obtain ⟨C,hC,h⟩ := h
  exact ⟨C,hC,fun i ↦ (h i).mono fun _ h ↦ h.weight_mono hw⟩

theorem UY.bounded (h : UY T m u f) : UB T m u f := h.weight_mono weight_le_one

theorem UW.add_same (hT : ∀ i, 0 < T i) (hw : ∀ x, 0 ≤ w x)
    (hf : UW T m u w f) (hg : UW T m u w g) : UW T m u w (f+g) := by
  obtain ⟨A,hA,hf⟩ := hf
  obtain ⟨B,hB,hg⟩ := hg
  refine ⟨A+B,by positivity,fun i ↦ JetBound.add (Domain.isOpen i) (hf i) (hg i) ?_ (fun h e ↦ h.congr e)⟩
  intro F H hF hH
  exact (weighted_add (hT i) hF hH).mono le_rfl (by rw [add_mul]) hw

theorem US.add (hT : ∀ i, 0 < T i) (hf : US T m u f) (hg : US T m u g) : US T m u (f+g) := by
  obtain ⟨A,hA,hf⟩ := hf
  obtain ⟨B,hB,hg⟩ := hg
  refine ⟨2*(A+B),by positivity,fun i ↦ JetBound.add (Domain.isOpen i) (hf i) (hg i) ?_ (fun h e ↦ h.congr e)⟩
  intro F H hF hH
  exact (square_add (hT i) hF hH).mono le_rfl (by apply le_of_eq; ring)

theorem UW.scale (hT : ∀ i, 0 < T i) (hf : UW T m u w f) (c : ι → ℝ)
    (hw : ∀ x, 0 ≤ w x) : UW T m (fun i ↦ |c i| * u i) w (fun i ↦ c i • f i) := by
  obtain ⟨C,hC,hf⟩ := hf
  refine ⟨C,hC,fun i ↦ ⟨contDiffOn_const.mul (hf i).1,?_⟩⟩
  intro j hj p hp v hv
  exact ((weighted_scale (hT i) (c i) ((hf i).2 j hj p hp v hv)).congr
    (fun x _ ht ↦ jet_scale (Domain.isOpen i) (hf i).1 hp j v (c i) x ht)).mono
      le_rfl (by rw [mul_left_comm]) hw

theorem US.scale (hT : ∀ i, 0 < T i) (hf : US T m u f) (c : ι → ℝ) :
    US T m (fun i ↦ |c i| * u i) (fun i ↦ c i • f i) := by
  obtain ⟨C,hC,hf⟩ := hf
  refine ⟨C,hC,fun i ↦ ⟨contDiffOn_const.mul (hf i).1,?_⟩⟩
  intro j hj p hp v hv
  exact ((square_scale (hT i) (c i) ((hf i).2 j hj p hp v hv)).congr
    (fun x _ ht ↦ jet_scale (Domain.isOpen i) (hf i).1 hp j v (c i) x ht)).mono
      le_rfl (by rw [mul_left_comm])

theorem UW.scale_pos (hT : ∀ i, 0 < T i) (h : UW T m u w f) (c : ι → ℝ)
    (hc : ∀ i, 0 ≤ c i) (hw : ∀ x, 0 ≤ w x) : UW T m (c*u) w (fun i ↦ c i • f i) := by
  change UW T m (fun i ↦ c i*u i) w _
  simpa only [abs_of_nonneg (hc _)] using h.scale hT c hw

theorem US.scale_pos (hT : ∀ i, 0 < T i) (h : US T m u f) (c : ι → ℝ)
    (hc : ∀ i, 0 ≤ c i) : US T m (c*u) (fun i ↦ c i • f i) := by
  change US T m (fun i ↦ c i*u i) _
  simpa only [abs_of_nonneg (hc _)] using h.scale hT c

theorem UW.constScale (hT : ∀ i, 0 < T i) (h : UW T m u w f) (c : ℝ)
    (hw : ∀ x, 0 ≤ w x := by positivity) : UW T m u w (c • f) := by
  obtain ⟨C,hC,h⟩ := h.scale hT (fun _ ↦ c) hw
  exact ⟨C * |c|,by positivity,fun i ↦ by simpa only [mul_assoc,Pi.smul_apply] using h i⟩

theorem US.constScale (hT : ∀ i, 0 < T i) (h : US T m u f) (c : ℝ) : US T m u (c • f) := by
  obtain ⟨C,hC,h⟩ := h.scale hT (fun _ ↦ c)
  exact ⟨C * |c|,by positivity,fun i ↦ by simpa only [mul_assoc,Pi.smul_apply] using h i⟩

private theorem w_nonneg {i : ι} {A : ℝ}
    (h : JetBound (dom i) (T i) (ord ι P) (Weighted (T i) m A w) (f i)) : 0 ≤ A := by
  obtain ⟨p,hp⟩ := Domain.nonempty (P := P) i
  exact (h.2 0 (Nat.zero_le _) p hp (fun j ↦ Fin.elim0 j) (fun j ↦ Fin.elim0 j)).2.1

theorem UW.mul (hT : ∀ i, 0 < T i) (hf : UW T m u w f) (hg : UW T m v w' g)
    (hw : ∀ x, 0 ≤ w x) (hw' : ∀ x, 0 ≤ w' x) : UW T m (u*v) (w*w') (f*g) := by
  obtain ⟨A,hA,hf⟩ := hf
  obtain ⟨B,hB,hg⟩ := hg
  refine ⟨(2:ℝ)^(ord ι P)*(2:ℝ)^m*A*B,by positivity,fun i ↦ ?_⟩
  have hh := weighted_product (Domain.isOpen i) (hT i) hw hw' (w_nonneg (hf i)) (w_nonneg (hg i)) (hf i) (hg i)
  exact hh.mono fun _ h ↦ h.mono le_rfl (by simp only [Pi.mul_apply]; apply le_of_eq; ring)
    (fun x ↦ mul_nonneg (hw x) (hw' x))

theorem US.mul (hT : ∀ i, 0 < T i) (hf : UB T m u f) (hg : US T m v g) : US T m (u*v) (f*g) := by
  obtain ⟨A,hA,hf⟩ := hf
  obtain ⟨B,hB,hg⟩ := hg
  refine ⟨(4:ℝ)^(ord ι P)*(2:ℝ)^m*A*B,by positivity,fun i ↦ ?_⟩
  obtain ⟨p,hp⟩ := Domain.nonempty (P := P) i
  have hb := ((hg i).2 0 (Nat.zero_le _) p hp (fun j ↦ Fin.elim0 j) (fun j ↦ Fin.elim0 j)).2.1
  have hh := square_product (Domain.isOpen i) (hT i) (w_nonneg (hf i)) hb (hf i) (hg i)
  exact hh.mono fun _ h ↦ h.mono le_rfl (by simp only [Pi.mul_apply]; apply le_of_eq; ring)

theorem UB.mulW (hT : ∀ i, 0 < T i) (hf : UB T m u f) (hg : UW T m v w g) (hw : ∀ x, 0 ≤ w x) :
    UW T m (u*v) w (f*g) :=
  by simpa only [one_mul] using hf.mul hT hg (fun _ ↦ zero_le_one) hw

theorem UB.mulS (hT : ∀ i, 0 < T i) (hf : UB T m u f) (hg : US T m v g) : US T m (u*v) (f*g) :=
  US.mul hT hf hg

theorem US.mulB (hT : ∀ i, 0 < T i) (hf : US T m u f) (hg : UB T m v g) : US T m (u*v) (f*g) :=
  by simpa only [mul_comm] using US.mul hT hg hf

theorem UW.rate (hT : ∀ i, 0 < T i) (hf : UW T (m+1) u w f) :
    UW T m u w (fun i p ↦ rate (T i) (f i p)) := by
  obtain ⟨C,hC,hf⟩ := hf
  refine ⟨C,hC,fun i ↦ ⟨(hf i).1.slabRate (Domain.isOpen i).uniqueDiffOn (hT i),?_⟩⟩
  intro j hj p hp v hv
  exact (((hf i).2 j hj p hp v hv).rate (hT i)).congr
    (fun x _ ht ↦ paramJet_slabRate (hf i).1 (Domain.isOpen i) (hT i) j v hp x ht)

theorem US.rate (hT : ∀ i, 0 < T i) (hf : US T (m+1) u f) :
    US T m u (fun i p ↦ rate (T i) (f i p)) := by
  obtain ⟨C,hC,hf⟩ := hf
  refine ⟨C,hC,fun i ↦ ⟨(hf i).1.slabRate (Domain.isOpen i).uniqueDiffOn (hT i),?_⟩⟩
  intro j hj p hp v hv
  exact (((hf i).2 j hj p hp v hv).rate (hT i)).congr
    (fun x _ ht ↦ paramJet_slabRate (hf i).1 (Domain.isOpen i) (hT i) j v hp x ht)

theorem UW.dx (hT : ∀ i, 0 < T i) (hf : UW T (m+1) u w f) (k : Fin 3) :
    UW T m u w (fun i p ↦ dx k (f i p)) := by
  obtain ⟨C,hC,hf⟩ := hf
  refine ⟨C,hC,fun i ↦ ⟨smooth_slabDeriv (hf i).1 (Domain.isOpen i).uniqueDiffOn (hT i) k,?_⟩⟩
  intro j hj p hp v hv
  exact (((hf i).2 j hj p hp v hv).dx (hT i) k).congr
    (fun x _ ht ↦ paramJet_slabDeriv (hf i).1 (Domain.isOpen i) (hT i) k j v hp x ht)

theorem US.dx (hT : ∀ i, 0 < T i) (hf : US T (m+1) u f) (k : Fin 3) :
    US T m u (fun i p ↦ dx k (f i p)) := by
  obtain ⟨C,hC,hf⟩ := hf
  refine ⟨C,hC,fun i ↦ ⟨smooth_slabDeriv (hf i).1 (Domain.isOpen i).uniqueDiffOn (hT i) k,?_⟩⟩
  intro j hj p hp v hv
  exact (((hf i).2 j hj p hp v hv).dx (hT i) k).congr
    (fun x _ ht ↦ paramJet_slabDeriv (hf i).1 (Domain.isOpen i) (hT i) k j v hp x ht)

theorem UW.square (hf : UW T m u w f) (hi : Integrable (fun x ↦ w x^2)) : US T m u f := by
  obtain ⟨C,hC,hf⟩ := hf
  let K := √(∫ x, w x^2)
  have hK : 0 ≤ K := Real.sqrt_nonneg _
  have hwi : (∫ x, w x^2) ≤ K^2 := (Real.sq_sqrt (integral_nonneg (fun _ ↦ sq_nonneg _))).symm.le
  exact ⟨C*K,by positivity,fun i ↦ (hf i).mono fun _ h ↦
    (square_of_weighted hi hK hwi h).mono le_rfl (by apply le_of_eq; ring)⟩

abbrev VectorFamily (ι P : Type) := Fin 3 → ι → P → Field

def dot (f g : VectorFamily ι P) : ι → P → Field :=
  f 0*g 0 + f 1*g 1 + f 2*g 2

theorem dotW (hT : ∀ i, 0 < T i) {f g : VectorFamily ι P}
    (hf : ∀ j, UB T m u (f j)) (hg : ∀ j, UW T m v w (g j)) (hw : ∀ x, 0 ≤ w x) :
    UW T m (u*v) w (dot f g) :=
  ((hf 0 |>.mulW hT (hg 0) hw).add_same hT hw (hf 1 |>.mulW hT (hg 1) hw)).add_same hT hw
    (hf 2 |>.mulW hT (hg 2) hw)

theorem dotS (hT : ∀ i, 0 < T i) {f g : VectorFamily ι P}
    (hf : ∀ j, UB T m u (f j)) (hg : ∀ j, US T m v (g j)) : US T m (u*v) (dot f g) :=
  ((hf 0 |>.mulS hT (hg 0)).add hT (hf 1 |>.mulS hT (hg 1))).add hT (hf 2 |>.mulS hT (hg 2))

def lap (f : ι → P → Field) : ι → P → Field :=
  (fun i p ↦ dx 0 (dx 0 (f i p))) + (fun i p ↦ dx 1 (dx 1 (f i p))) +
    (fun i p ↦ dx 2 (dx 2 (f i p)))

theorem lapW (hT : ∀ i, 0 < T i) (hf : UW T (m+2) u w f) (hw : ∀ x, 0 ≤ w x) :
    UW T m u w (lap f) :=
  (((hf.dx hT 0).dx hT 0).add_same hT hw ((hf.dx hT 1).dx hT 1)).add_same hT hw
    ((hf.dx hT 2).dx hT 2)

theorem lapS (hT : ∀ i, 0 < T i) (hf : US T (m+2) u f) : US T m u (lap f) :=
  (((hf.dx hT 0).dx hT 0).add hT ((hf.dx hT 1).dx hT 1)).add hT ((hf.dx hT 2).dx hT 2)

end GPFilament.FarSourceFamily

end
