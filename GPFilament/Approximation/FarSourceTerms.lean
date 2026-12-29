/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.FarSourceAnalytic

/-! # The exterior terms and their coefficient budgets -/

@[expose] public noncomputable section

open Set Function MeasureTheory Real InnerProductSpace
open scoped ContDiff Laplacian InnerProductSpace

namespace GPFilament.FarSource

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

structure Input (m : ℕ) where
  (ε T G A B β₀ : ℝ)
  V : ℝ³ → ℝ → ℝ³
  (α β a b Φ D R : Field)
  ep : 0 < ε
  e₁ : ε ≤ 1
  tp : 0 < T
  g₁ : 1 ≤ G
  eg : ε*G ≤ 1
  an : 0 ≤ A
  ae : A ≤ ε
  be : B ≤ ε^2*G
  ba : B ≤ A*G
  βe : β₀ ≤ ε^2*G
  βb : β₀*B ≤ ε^3*A*G
  sv : ContDiffOn ℝ ∞ (uncurry V) (slab T)
  sf : ∀ f ∈ ({α, β, a, b, Φ, R} : Set Field), Smooth T f
  vj : ∀ j, HasCubicDecay T (m+4) G (fun x t ↦ V x t j)
  αj : ∀ j, HasSlabBound T (m+4) (ε*G) (dx j α)
  βj : HasSlabBound T (m+4) β₀ β
  aj : ∀ j, HasSlabBound T (m+4) A (dx j a) ∧ HasSobolevBound T (m+4) A (dx j a)
  atB : HasSlabBound T (m+4) A (rate T a)
  atS : HasSobolevBound T (m+4) A (rate T a)
  bJ : HasSlabBound T (m+4) B b
  bS : HasSobolevBound T (m+4) B b
  btB : HasSlabBound T (m+4) (ε*A*G) (rate T b)
  btS : HasSobolevBound T (m+4) (ε*A*G) (rate T b)
  Φj : ∀ j, HasCubicDecay T (m+4) (A*G) (dx j Φ)
  Φt : ∀ k ≤ m+4, ∀ x t, t ∈ Icc 0 T → jet T (rate T Φ) k x t ≤ ε*A*G*quadraticWeight x
  Φtt : ∀ x t, t ∈ Icc 0 T → rate T (rate T Φ) x t = D x t + R x t
  Rj : HasCubicDecay T m (ε*A*G) R

section Operations

variable {ι : Type} {T : ι → ℝ} {m : ℕ} {u v z : ι → ℝ} {w : ℝ³ → ℝ} {f : ι → Field}

theorem UW.scale_pos (hT : ∀ i, 0 < T i) (h : UW T m u w f) (c : ι → ℝ)
    (hc : ∀ i, 0 ≤ c i) (hw : ∀ x, 0 ≤ w x) :
    UW T m (c*u) w (fun i ↦ c i • f i) := by
  change UW T m (fun i ↦ c i*u i) w _
  simpa only [abs_of_nonneg (hc _)] using h.scale hT c hw

theorem US.scale_pos (hT : ∀ i, 0 < T i) (h : US T m u f) (c : ι → ℝ) (hc : ∀ i, 0 ≤ c i) :
    US T m (c*u) (fun i ↦ c i • f i) := by
  change US T m (fun i ↦ c i*u i) _
  simpa only [abs_of_nonneg (hc _)] using h.scale hT c

theorem UW.constScale (hT : ∀ i, 0 < T i) (h : UW T m u w f) (c : ℝ) :
    UW T m u w (c • f) := by
  obtain ⟨C,hC,h⟩ := h
  exact ⟨|c| * C,mul_nonneg (abs_nonneg _) hC,fun i ↦ by
    simpa only [mul_assoc,Pi.smul_apply] using weighted_scale (hT i) c (h i)⟩

theorem US.constScale (hT : ∀ i, 0 < T i) (h : US T m u f) (c : ℝ) :
    US T m u (c • f) := by
  obtain ⟨C,hC,h⟩ := h
  exact ⟨|c| * C,mul_nonneg (abs_nonneg _) hC,fun i ↦ by
    simpa only [mul_assoc,Pi.smul_apply] using square_scale (hT i) c (h i)⟩

theorem UW.add_same (hT : ∀ i, 0 < T i) (hu : ∀ x, 0 ≤ w x)
    {f g : ι → Field} (hf : UW T m u w f) (hg : UW T m u w g) : UW T m u w (f+g) := by
  obtain ⟨A,hA,hf⟩ := hf
  obtain ⟨B,hB,hg⟩ := hg
  refine ⟨A+B,by positivity,fun i ↦ (weighted_add (hT i) (hf i) (hg i)).mono le_rfl ?_ hu⟩
  rw [add_mul]

theorem UB.mulW (hT : ∀ i, 0 < T i) {f g : ι → Field}
    (hf : UB T m u f) (hg : UW T m v w g) (hw : ∀ x, 0 ≤ w x) :
    UW T m (u*v) w (f*g) := by
  simpa only [one_mul] using hf.mul hT hg (fun _ ↦ zero_le_one) hw

theorem UB.mulS (hT : ∀ i, 0 < T i) {f g : ι → Field}
    (hf : UB T m u f) (hg : US T m v g) : US T m (u*v) (f*g) :=
  US.mul hT hf hg

theorem US.mulB (hT : ∀ i, 0 < T i) {f g : ι → Field}
    (hf : US T m u f) (hg : UB T m v g) : US T m (u*v) (f*g) := by
  simpa only [mul_comm] using US.mul hT hg hf

abbrev VectorFamily (ι : Type) := Fin 3 → ι → Field

def dot (f g : VectorFamily ι) : ι → Field :=
  f 0*g 0 + f 1*g 1 + f 2*g 2

theorem dot_apply (f g : VectorFamily ι) (i : ι) (x : ℝ³) (t : ℝ) :
    dot f g i x t = ∑ j : Fin 3, f j i x t*g j i x t := by
  simp [dot,Fin.sum_univ_three,add_assoc]

theorem dotW (hT : ∀ i, 0 < T i) {f g : VectorFamily ι}
    (hf : ∀ j, UB T m u (f j)) (hg : ∀ j, UW T m v w (g j)) (hw : ∀ x, 0 ≤ w x) :
    UW T m (u*v) w (dot f g) :=
  ((hf 0 |>.mulW hT (hg 0) hw).add_same hT hw (hf 1 |>.mulW hT (hg 1) hw)).add_same hT hw
    (hf 2 |>.mulW hT (hg 2) hw)

theorem dotS (hT : ∀ i, 0 < T i) {f g : VectorFamily ι}
    (hf : ∀ j, UB T m u (f j)) (hg : ∀ j, US T m v (g j)) : US T m (u*v) (dot f g) :=
  ((hf 0 |>.mulS hT (hg 0)).add hT (hf 1 |>.mulS hT (hg 1))).add hT (hf 2 |>.mulS hT (hg 2))

def lap (f : ι → Field) : ι → Field :=
  (fun i ↦ dx 0 (dx 0 (f i))) + (fun i ↦ dx 1 (dx 1 (f i))) + (fun i ↦ dx 2 (dx 2 (f i)))

theorem lapW (hT : ∀ i, 0 < T i) (hf : UW T (m+2) u w f) (hw : ∀ x, 0 ≤ w x) :
    UW T m u w (lap f) :=
  (((hf.dx hT 0).dx hT 0).add_same hT hw ((hf.dx hT 1).dx hT 1)).add_same hT hw
    ((hf.dx hT 2).dx hT 2)

theorem lapS (hT : ∀ i, 0 < T i) (hf : US T (m+2) u f) : US T m u (lap f) :=
  (((hf.dx hT 0).dx hT 0).add hT ((hf.dx hT 1).dx hT 1)).add hT ((hf.dx hT 2).dx hT 2)

end Operations

variable {m : ℕ}

abbrev ε (i : Input m) := i.ε
abbrev A (i : Input m) := i.A
abbrev B (i : Input m) := i.B
abbrev G (i : Input m) := i.G
abbrev β₀ (i : Input m) := i.β₀
abbrev T (i : Input m) := i.T

abbrev E (i : Input m) := i.ε ^ 2*i.A*i.G^2
abbrev Etime (i : Input m) := i.ε ^ 3*i.A*i.G^2
abbrev Ysize (i : Input m) := i.ε*i.A*i.G^2
abbrev Final (i : Input m) := i.ε ^ 2*i.A*i.G^3

abbrev derivs (f : Input m → Field) : VectorFamily (Input m) := fun j i ↦ dx j (f i)
abbrev timed (f : Input m → Field) (i : Input m) : Field := rate i.T (f i)
abbrev aTime (i : Input m) := rate i.T i.a
abbrev bt (i : Input m) := rate i.T i.b
abbrev Φt (i : Input m) := rate i.T i.Φ

abbrev V (j : Fin 3) (i : Input m) : Field := fun x t ↦ i.V x t j
abbrev dα := derivs (@Input.α m)
abbrev dβ := derivs (@Input.β m)
abbrev da := derivs (@Input.a m)
abbrev db := derivs (@Input.b m)
abbrev dΦ := derivs (@Input.Φ m)
abbrev dat := derivs (@aTime m)
abbrev W : VectorFamily (Input m) := fun j ↦ V j + dα j + da j + dΦ j

theorem ep (i : Input m) : 0 ≤ i.ε := i.ep.le
theorem gp (i : Input m) : 0 ≤ i.G := zero_le_one.trans i.g₁
theorem bp (i : Input m) : 0 ≤ i.B := i.bJ.1
theorem βp (i : Input m) : 0 ≤ i.β₀ := i.βj.1
theorem b₁ (i : Input m) : i.B ≤ 1 := i.be.trans ((mul_le_mul_of_nonneg_right
  (show i.ε^2 ≤ i.ε by nlinarith [i.ep.le,i.e₁]) (gp i)).trans i.eg)
theorem β₁ (i : Input m) : i.β₀ ≤ 1 := i.βe.trans ((mul_le_mul_of_nonneg_right
  (show i.ε^2 ≤ i.ε by nlinarith [i.ep.le,i.e₁]) (gp i)).trans i.eg)
theorem an (i : Input m) : 0 ≤ i.A := i.an
theorem a₁ (i : Input m) : i.A ≤ 1 := i.ae.trans i.e₁
theorem g_le_sq (i : Input m) : i.G ≤ i.G^2 := by
  simpa only [pow_one] using pow_le_pow_right₀ i.g₁ (by norm_num : 1 ≤ 2)

theorem g_le_cube (i : Input m) : i.G ≤ i.G^3 := by
  simpa only [pow_one] using pow_le_pow_right₀ i.g₁ (by norm_num : 1 ≤ 3)

theorem e3le2 (i : Input m) : i.ε^3 ≤ i.ε^2 :=
  pow_le_pow_of_le_one (ep i) i.e₁ (by norm_num)

theorem beta_b_E (i : Input m) : i.β₀*i.B ≤ E i :=
  i.βb.trans (mul_le_mul (mul_le_mul_of_nonneg_right (e3le2 i) i.an) (g_le_sq i)
    (gp i) (mul_nonneg (sq_nonneg _) i.an))

theorem b_squared_E (i : Input m) : i.B*i.B ≤ E i :=
  (mul_le_mul i.be i.ba (bp i) (by positivity [gp i])).trans_eq (by unfold E; ring)

theorem e2_b_E (i : Input m) : i.ε^2*i.B ≤ E i := by
  calc
    _ ≤ i.ε^2*(i.A*i.G) := mul_le_mul_of_nonneg_left i.ba (sq_nonneg _)
    _ = i.ε^2*i.A*i.G := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (g_le_sq i) (by positivity [an i])

theorem tp (i : Input m) : 0 < T i := i.tp
theorem sb (i : Input m) : Smooth i.T i.b := i.sf _ (by simp)
theorem sβ (i : Input m) : Smooth i.T i.β := i.sf _ (by simp)

theorem ub_β : UB (@T m) (m+4) β₀ (@Input.β m) :=
  ⟨1,zero_le_one,fun i ↦ by simpa only [one_mul,Pi.mul_apply] using weighted_of_slab (sβ i) i.βj⟩
theorem ub_b : UB (@T m) (m+4) B (@Input.b m) :=
  ⟨1,zero_le_one,fun i ↦ by simpa only [one_mul,Pi.mul_apply] using weighted_of_slab (sb i) i.bJ⟩
theorem us_b : US (@T m) (m+4) B (@Input.b m) :=
  ⟨((m+4:ℕ):ℝ)+1,by positivity,fun i ↦ square_of_sobolev i.tp (sb i) i.bS⟩
theorem us_bt : US (@T m) (m+4) (ε*A*G) (@bt m) :=
  ⟨((m+4:ℕ):ℝ)+1,by positivity,fun i ↦ square_of_sobolev i.tp (smooth_rate i.tp (sb i)) i.btS⟩
theorem ub_da (j : Fin 3) : UB (@T m) (m+4) A (da j) :=
  ⟨1,zero_le_one,fun i ↦ by simpa only [one_mul,Pi.mul_apply] using (
      weighted_of_slab (smooth_dx i.tp (i.sf i.a (by simp)) j) (i.aj j).1)⟩
theorem us_da (j : Fin 3) : US (@T m) (m+4) A (da j) :=
  ⟨((m+4:ℕ):ℝ)+1,by positivity,fun i ↦
    square_of_sobolev i.tp (smooth_dx i.tp (i.sf i.a (by simp)) j) (i.aj j).2⟩
theorem us_dat (j : Fin 3) : US (@T m) (m+3) A (dat j) :=
  (show US (@T m) (m+4) A (@aTime m) from ⟨((m+4:ℕ):ℝ)+1,by positivity,fun i ↦
    square_of_sobolev i.tp (smooth_rate i.tp (i.sf i.a (by simp))) i.atS⟩).dx tp j
theorem ub_dα (j : Fin 3) : UB (@T m) (m+4) (ε*G) (dα j) :=
  ⟨1,zero_le_one,fun i ↦ by simpa only [one_mul,Pi.mul_apply] using (
      weighted_of_slab (smooth_dx i.tp (i.sf i.α (by simp)) j) (i.αj j))⟩
theorem uy_V (j : Fin 3) : UY (@T m) (m+4) G (V j) :=
  ⟨1,zero_le_one,fun i ↦ by simpa only [one_mul,Pi.mul_apply] using (
      weighted_of_cubic i.tp (f := V j i) ((EuclideanSpace.proj j : ℝ³ →L[ℝ] ℝ).contDiff.comp_contDiffOn i.sv) (i.vj j))⟩
theorem uy_dΦ (j : Fin 3) : UY (@T m) (m+4) (A*G) (dΦ j) :=
  ⟨1,zero_le_one,fun i ↦ by simpa only [one_mul,Pi.mul_apply] using (
      weighted_of_cubic i.tp (smooth_dx i.tp (i.sf i.Φ (by simp)) j) (i.Φj j))⟩
theorem uw_Φt : UW (@T m) (m+4) (ε*A*G) quadraticWeight (@Φt m) :=
  ⟨1,zero_le_one,fun i ↦ by simpa only [one_mul,Pi.mul_apply] using
    (show Weighted i.T (m+4) (i.ε*i.A*i.G) quadraticWeight (Φt i) from
      ⟨smooth_rate i.tp (i.sf i.Φ (by simp)),by positivity [ep i,an i,gp i],i.Φt⟩)⟩
theorem uy_R : UY (@T m) m (ε*A*G) (@Input.R m) :=
  ⟨1,zero_le_one,fun i ↦ by simpa only [one_mul,Pi.mul_apply] using (
      weighted_of_cubic i.tp (i.sf i.R (by simp)) i.Rj)⟩

theorem ub_W (j : Fin 3) : UB (@T m) (m+4) G (W j) :=
  (((uy_V j).bounded.add_same tp (fun _ ↦ zero_le_one)
    ((ub_dα j).le (fun _ ↦ zero_le_one) (fun i ↦ by
      exact mul_le_of_le_one_left (gp i) i.e₁))).add_same tp (fun _ ↦ zero_le_one)
    ((ub_da j).le (fun _ ↦ zero_le_one) (fun i ↦ (a₁ i).trans i.g₁))).add_same tp
    (fun _ ↦ zero_le_one) ((uy_dΦ j).bounded.le (fun _ ↦ zero_le_one) (fun i ↦ mul_le_of_le_one_left (gp i) (a₁ i)))

end GPFilament.FarSource
