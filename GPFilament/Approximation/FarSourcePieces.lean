/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.FarSourceTerms

/-! # The square-integrable and spatially decaying parts of the residual -/

@[expose] public noncomputable section

open Set Real

namespace GPFilament.FarSource

variable {m : ℕ}

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

local notation "I" => Input m
local notation "ε₂" => (fun i : I ↦ i.ε^2)
local notation "eps" => (@ε m)
local notation "aa" => (@A m)
local notation "bb" => (@B m)
local notation "gg" => (@G m)
local notation "be" => (@β₀ m)
local notation "tt" => (@T m)

abbrev Expβ (i : I) : Field := fun x t ↦ ampExp (i.β x t)
abbrev Firstβ (i : I) : Field := fun x t ↦ ampFirst (i.β x t)
abbrev Firstb (i : I) : Field := fun x t ↦ ampFirst (i.b x t)
abbrev Secondb (i : I) : Field := fun x t ↦ ampSecond (i.b x t)
abbrev expTerm : I → Field := Expβ*Secondb
abbrev firstTerm : I → Field := Firstβ*Input.b

def geo : I → Field :=
  (-2 : ℝ) • dot dβ db + (2 : ℝ) • dot dα da + dot da da + (-1 : ℝ) • dot db db

def decRaw : I → Field :=
  (2 : ℝ) • dot da V + (2 : ℝ) • dot W dΦ + (-1 : ℝ) • dot dΦ dΦ

def loc : I → Field :=
  (-2 : ℝ) • firstTerm + (fun i ↦ i.ε^2 • lap Input.b i) +
    (fun i ↦ i.ε^2 • geo i) + (-1 : ℝ) • expTerm

def dec (i : I) : Field := i.ε^2 • decRaw i

def imag (i : I) : Field := loc i + dec i + (√2*i.ε) • Φt i

theorem bound_β_exp : UB tt (m+4) 1 Expβ :=
  uniform_comp tp (fun i ↦ weighted_of_slab (sβ i) i.βj) β₁ ampExp_smooth

theorem bound_β_first : UB tt (m+4) be Firstβ :=
  by simpa only [mul_one] using
    (((ub_β (m := m)).mulW tp (uniform_comp tp (fun i ↦ weighted_of_slab (sβ i) i.βj) β₁
      dividedFirst_smooth) (fun _ ↦ zero_le_one)).congr (fun i x t _ ↦ ampFirst_eq (i.β x t)))

theorem bound_b_first : UB tt (m+4) bb Firstb :=
  by simpa only [mul_one] using
    (((ub_b (m := m)).mulW tp (uniform_comp tp (fun i ↦ weighted_of_slab (sb i) i.bJ) b₁
      dividedFirst_smooth) (fun _ ↦ zero_le_one)).congr (fun i x t _ ↦ ampFirst_eq (i.b x t)))

theorem square_b_second : US tt (m+4) (bb*bb) Secondb :=
  by simpa only [one_mul] using
    (((uniform_comp tp (fun i ↦ weighted_of_slab (sb i) i.bJ) b₁ dividedSecond_smooth).mulS tp
      ((ub_b (m := m)).mulS tp (us_b (m := m)))).congr (fun i x t _ ↦ (ampSecond_eq (i.b x t)).trans (by
        simp only [Pi.mul_apply]; ring)))

theorem square_expTerm : US tt (m+4) (bb*bb) expTerm :=
  by simpa only [one_mul] using (bound_β_exp (m := m)).mulS tp (square_b_second (m := m))

theorem square_firstTerm : US tt (m+4) (be*bb) firstTerm := (bound_β_first (m := m)).mulS tp (us_b (m := m))

private theorem scale_loc {u : I → ℝ} {f : I → Field} (h : US tt (m+1) u f)
    (hu : ∀ i, i.ε^2*u i ≤ E i) : US tt (m+1) E (fun i ↦ i.ε^2 • f i) :=
  (h.scale_pos tp ε₂ (fun _ ↦ sq_nonneg _)).le hu

theorem geom_square : US tt (m+2) (eps*aa*gg^2) geo := by
  have hβ (j : Fin 3) := ((ub_β (m := m)).dx tp j).lower (fun _ ↦ zero_le_one)
  have hb (j : Fin 3) := ((us_b (m := m)).dx tp j).lower
  have hα (j : Fin 3) := (((ub_dα (m := m)) j).lower (fun _ ↦ zero_le_one)).lower (fun _ ↦ zero_le_one)
  have ha (j : Fin 3) := (((us_da (m := m)) j).lower).lower
  have haB (j : Fin 3) := (((ub_da (m := m)) j).lower (fun _ ↦ zero_le_one)).lower (fun _ ↦ zero_le_one)
  have hbB (j : Fin 3) := ((ub_b (m := m)).dx tp j).lower (fun _ ↦ zero_le_one)
  have h₁ := (dotS tp hβ hb).le (show ∀ i : I, i.β₀*i.B ≤ i.ε*i.A*i.G^2 from fun i ↦ by
    refine i.βb.trans ?_
    have he : i.ε^3 ≤ i.ε := by
      simpa only [pow_one] using pow_le_pow_of_le_one (ep i) i.e₁ (by norm_num : 1 ≤ 3)
    have hG : i.G ≤ i.G^2 := by simpa only [pow_one] using pow_le_pow_right₀ i.g₁ (by norm_num : 1 ≤ 2)
    gcongr <;> positivity [ep i,an i,gp i])
  have h₂ := (dotS tp hα ha).le (show ∀ i : I, (i.ε*i.G)*i.A ≤ i.ε*i.A*i.G^2 from fun i ↦ by
    have hg : i.G ≤ i.G^2 := by simpa only [pow_one] using pow_le_pow_right₀ i.g₁ (by norm_num : 1 ≤ 2)
    calc
      _ = i.ε*i.A*i.G := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hg (by positivity [ep i,an i]))
  have h₃ := (dotS tp haB ha).le (show ∀ i : I, i.A*i.A ≤ i.ε*i.A*i.G^2 from fun i ↦
    (mul_le_mul_of_nonneg_right i.ae (an i)).trans (le_mul_of_one_le_right
      (mul_nonneg (ep i) (an i)) (one_le_pow₀ i.g₁)))
  have h₄ := (dotS tp hbB hb).le (show ∀ i : I, i.B*i.B ≤ i.ε*i.A*i.G^2 from fun i ↦ by
    calc
      _ ≤ (i.ε^2*i.G)*(i.A*i.G) := mul_le_mul i.be i.ba (bp i) (by positivity [gp i])
      _ = i.ε^2*i.A*i.G^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by nlinarith [i.ep.le,i.e₁]) (an i)) (sq_nonneg _))
  exact (((h₁.constScale tp (-2)).add tp (h₂.constScale tp 2)).add tp h₃).add tp (h₄.constScale tp (-1))

theorem square_loc : US tt (m+1) E loc := by
  have h₁ := (((square_firstTerm (m := m)).lower.lower.lower).constScale tp (-2)).le
    beta_b_E
  have h₂ := scale_loc (lapS tp ((us_b (m := m)).lower)) e2_b_E
  have h₃ := scale_loc (geom_square (m := m)).lower (fun i ↦ by
    change i.ε^2*(i.ε*i.A*i.G^2) ≤ E i
    unfold E
    calc
      _ = i.ε^2*i.A*i.G^2*i.ε := by ring
      _ ≤ _ := mul_le_of_le_one_right (by positivity [an i]) i.e₁)
  have h₄ := ((square_expTerm (m := m)).lower.lower.lower.constScale tp (-1)).le
    b_squared_E
  exact ((h₁.add tp h₂).add tp h₃).add tp h₄

theorem square_rate_firstTerm : US tt m Etime (timed firstTerm) := by
  have Hb := (bound_β_first (m := m)).restrict (n := m+1) (by omega) (fun _ ↦ zero_le_one)
  have Hb' := Hb.lower (fun _ ↦ zero_le_one)
  have F : US tt m Etime (timed Firstβ * Input.b) :=
    (UB.mulS tp (Hb.rate tp) (us_b (m := m)).lower.lower.lower.lower).le (fun i ↦
      i.βb.trans (mul_le_mul_of_nonneg_left (g_le_sq i) (by positivity [an i,ep i])))
  have H := (UB.mulS tp Hb' (us_bt (m := m)).lower.lower.lower.lower).le
    (show ∀ i : I, i.β₀*(i.ε*i.A*i.G) ≤ Etime i from fun i ↦
      (mul_le_mul_of_nonneg_right i.βe (by positivity [an i,gp i,ep i])).trans_eq (by unfold Etime; ring))
  refine (F.add tp H).congr (fun i x t ht ↦ rate_mul i.tp ?_ (sb i) x ht)
  obtain ⟨_,_,h⟩ := bound_β_first (m := m)
  exact (h i).1

theorem bound_rate_Expβ : UB tt m be (timed Expβ) := by
  have hβ := ((ub_β (m := m)).restrict (n := m+1) (by omega) (fun _ ↦ zero_le_one)).rate tp
  have hE := (bound_β_exp (m := m)).restrict (n := m) (by omega) (fun _ ↦ zero_le_one)
  have h := (UB.mulW tp hE hβ (fun _ ↦ zero_le_one)).constScale tp (-2)
  have h' : UB tt m be ((-2:ℝ) • (Expβ * timed Input.β)) := by simpa only [one_mul] using h
  refine h'.congr (fun i x t ht ↦ ?_)
  change rate i.T (fun x t ↦ ampExp (i.β x t)) x t = _
  rw [rate_comp i.tp (sβ i) ampExp_deriv x ht]
  simp only [Expβ,Pi.smul_apply,Pi.mul_apply,smul_eq_mul]
  ring

theorem square_rate_Secondb : US tt m (bb*(eps*aa*gg)) (timed Secondb) := by
  have hB := (bound_b_first (m := m)).restrict (n := m) (by omega) (fun _ ↦ zero_le_one)
  refine ((UB.mulS tp hB (us_bt (m := m)).lower.lower.lower.lower).constScale tp 2).congr (fun i x t ht ↦ ?_)
  change rate i.T (fun x t ↦ ampSecond (i.b x t)) x t = _
  rw [rate_comp i.tp (sb i) ampSecond_deriv x ht]
  simp only [Firstb,bt,Pi.smul_apply,Pi.mul_apply,smul_eq_mul]
  ring

theorem square_rate_expTerm : US tt m Etime (timed expTerm) := by
  have h₁ := ((bound_rate_Expβ (m := m)).mulS tp (square_b_second (m := m)).lower.lower.lower.lower).le
    (show ∀ i : I, i.β₀*(i.B*i.B) ≤ Etime i from fun i ↦ by
      have h := mul_le_mul_of_nonneg_right i.βb (bp i)
      calc
        _ = i.β₀*i.B*i.B := by ring
        _ ≤ (i.ε^3*i.A*i.G)*i.B := h
        _ ≤ (i.ε^3*i.A*i.G)*i.G := mul_le_mul_of_nonneg_left ((b₁ i).trans i.g₁) (by positivity [an i,gp i,ep i])
        _ = _ := by unfold Etime; ring)
  have hE := (bound_β_exp (m := m)).restrict (n := m) (by omega) (fun _ ↦ zero_le_one)
  have h₂ := (UB.mulS tp hE (square_rate_Secondb (m := m))).le
    (show ∀ i : I, 1*(i.B*(i.ε*i.A*i.G)) ≤ Etime i from fun i ↦ by
      rw [one_mul]
      exact (mul_le_mul_of_nonneg_right i.be (by positivity [an i,gp i,ep i])).trans_eq (by unfold Etime; ring))
  refine (h₁.add tp h₂).congr (fun i x t ht ↦ rate_mul i.tp ?_ ?_ x ht)
  · obtain ⟨_,_,h⟩ := (bound_β_exp (m := m))
    exact (h i).1
  · obtain ⟨_,_,h⟩ := (square_b_second (m := m))
    exact (h i).1

theorem rate_lap {i : I} (x : ℝ³) {t : ℝ} (ht : t ∈ Icc 0 i.T) :
    rate i.T (lap Input.b i) x t = lap bt i x t := by
  unfold lap
  have hs (j : Fin 3) := smooth_dx i.tp (smooth_dx i.tp (sb i) j) j
  simp only [Pi.add_apply]
  have h₀₁ : Smooth i.T (dx 0 (dx 0 i.b)+dx 1 (dx 1 i.b)) := (hs 0).add (hs 1)
  rw [rate_add i.tp h₀₁ (hs 2) x ht,rate_add i.tp (hs 0) (hs 1) x ht]
  have h (j : Fin 3) : rate i.T (dx j (dx j i.b)) x t = dx j (dx j (bt i)) x t := by
    rw [rate_dx i.tp (smooth_dx i.tp (sb i) j) j x ht]
    have he : (rate i.T (dx j i.b) · t) = (dx j (bt i) · t) :=
      funext fun y ↦ rate_dx i.tp (sb i) j y ht
    change fderiv ℝ (rate i.T (dx j i.b) · t) x (EuclideanSpace.single j 1) = _
    rw [he]
    rfl
  rw [h 0,h 1,h 2]

theorem square_rate_loc : US tt m Etime (timed loc) := by
  have hL := lapS tp ((us_bt (m := m)).lower.lower)
  have h₁ := (square_rate_firstTerm (m := m)).constScale tp (-2)
  have h₂ := ((hL.scale_pos tp ε₂ (fun _ ↦ sq_nonneg _)).le (show ∀ i : I,
    i.ε^2*(i.ε*i.A*i.G) ≤ Etime i from fun i ↦ by
      calc
        _ = i.ε^3*i.A*i.G := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (g_le_sq i) (by positivity [an i,ep i]))).congr
      (g := timed (fun i ↦ i.ε^2 • lap Input.b i)) (fun i x t ht ↦ by
        obtain ⟨_,_,h⟩ := lapS tp ((us_b (m := m)).lower.lower)
        change rate i.T (i.ε^2 • lap Input.b i) x t = _
        rw [rate_scale i.tp _ (h i).1 x ht,rate_lap x ht]
        rfl)
  have h₃ := (((geom_square (m := m)).lower.rate tp).scale_pos tp ε₂ (fun _ ↦ sq_nonneg _)).le
    (show ∀ i : I, i.ε^2*(i.ε*i.A*i.G^2) ≤ Etime i from fun i ↦ by unfold Etime; apply le_of_eq; ring)
  have h₄ := (square_rate_expTerm (m := m)).constScale tp (-1)
  refine (((h₁.add tp h₂).add tp h₃).add tp h₄).congr (fun i x t ht ↦ ?_)
  obtain ⟨_,_,hf⟩ := (square_firstTerm (m := m))
  obtain ⟨_,_,hl⟩ := lapS tp ((us_b (m := m)).lower.lower)
  obtain ⟨_,_,hg⟩ := (geom_square (m := m))
  obtain ⟨_,_,he⟩ := (square_expTerm (m := m))
  have sf : Smooth i.T ((-2:ℝ) • firstTerm i) := contDiffOn_const.mul (hf i).1
  have sl : Smooth i.T (i.ε^2 • lap Input.b i) := contDiffOn_const.mul (hl i).1
  have sg : Smooth i.T (i.ε^2 • geo i) := contDiffOn_const.mul (hg i).1
  have se : Smooth i.T ((-1:ℝ) • expTerm i) := contDiffOn_const.mul (he i).1
  change rate i.T (((-2:ℝ) • firstTerm i + i.ε^2 • lap Input.b i) + i.ε^2 • geo i + (-1:ℝ) • expTerm i) x t = _
  have hfl : Smooth i.T ((-2:ℝ) • firstTerm i + i.ε^2 • lap Input.b i) := sf.add sl
  have hflg : Smooth i.T (((-2:ℝ) • firstTerm i + i.ε^2 • lap Input.b i) + i.ε^2 • geo i) := hfl.add sg
  rw [rate_add i.tp hflg se x ht,rate_add i.tp hfl sg x ht,
    rate_add i.tp sf sl x ht,rate_scale i.tp (-2) (hf i).1 x ht,rate_scale i.tp _ (hg i).1 x ht,
    rate_scale i.tp (-1) (he i).1 x ht]
  rfl

theorem decRaw_decay : UY tt (m+4) (aa*gg^2) decRaw := by
  have h₁ := ((dotW tp (ub_da (m := m)) (uy_V (m := m)) Wave.weight_nonneg).constScale tp 2).le Wave.weight_nonneg
    (show ∀ i : I, i.A*i.G ≤ i.A*i.G^2 from fun i ↦ mul_le_mul_of_nonneg_left
      (g_le_sq i) i.an)
  have h₂ := ((dotW tp (ub_W (m := m)) (uy_dΦ (m := m)) Wave.weight_nonneg).constScale tp 2).le Wave.weight_nonneg
    (show ∀ i : I, i.G*(i.A*i.G) ≤ i.A*i.G^2 from fun _ ↦ by apply le_of_eq; ring)
  have h₃ := ((dotW tp (fun j ↦ ((uy_dΦ (m := m)) j).bounded) (uy_dΦ (m := m)) Wave.weight_nonneg).constScale tp (-1)).le
    Wave.weight_nonneg (show ∀ i : I, (i.A*i.G)*(i.A*i.G) ≤ i.A*i.G^2 from fun i ↦ by
      calc
        _ = i.A*i.G^2*i.A := by ring
        _ ≤ _ := mul_le_of_le_one_right (by positivity [an i]) (a₁ i))
  exact (h₁.add_same tp Wave.weight_nonneg h₂).add_same tp Wave.weight_nonneg h₃

theorem dec_decay : UY tt (m+4) E dec :=
  ((decRaw_decay (m := m)).scale_pos tp ε₂ (fun _ ↦ sq_nonneg _) Wave.weight_nonneg).le Wave.weight_nonneg
    (fun i ↦ by change i.ε^2*(i.A*i.G^2) ≤ E i; unfold E; apply le_of_eq; ring)

theorem imag_square : US tt (m+1) E imag := by
  have hphase := ((((uw_Φt (m := m)).square quadratic_integrable).lower.lower.lower).scale_pos tp
    (fun i ↦ i.ε) ep).constScale tp (√2)
  have hphase' := hphase.le (show ∀ i : I, i.ε*(i.ε*i.A*i.G) ≤ E i from fun i ↦ by
    calc
      _ = i.ε^2*i.A*i.G := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (g_le_sq i) (by positivity [an i]))
  exact (((square_loc (m := m)).add tp ((dec_decay (m := m)).square cubic_integrable).lower.lower.lower).add tp hphase').congr
    (fun i x t _ ↦ by simp only [imag,Pi.add_apply,Pi.smul_apply,smul_eq_mul]; ring)

end GPFilament.FarSource
