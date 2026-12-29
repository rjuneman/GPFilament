/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.FarSourceFamilyTerms
import GPFilament.Approximation.FarSourceSplit

/-! # The real, imaginary and differentiated exterior terms for a family -/

@[expose] public noncomputable section

open Set Real Function
open scoped ContDiff

namespace GPFilament.FarSourceFamily

open FarSource (Field Smooth dx rate ampExp ampFirst ampSecond dividedFirst dividedSecond ampExp_smooth
  dividedFirst_smooth dividedSecond_smooth ampFirst_eq ampSecond_eq ampExp_deriv ampSecond_deriv
  rate_comp rate_mul quadratic_pos quadratic_le_one quadratic_integrable cubic_integrable)

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {m q : ℕ}
local notation "I" => Input P m q
local notation "tt" => (T : I → ℝ)
local notation "eps" => (ε : I → ℝ)
local notation "aa" => (A : I → ℝ)
local notation "bb" => (B : I → ℝ)
local notation "gg" => (G : I → ℝ)
local notation "be" => (β₀ : I → ℝ)
local notation "ε₂" => (fun i : I ↦ i.ε^2)

abbrev Expβ (i : I) : P → Field := fun p x t ↦ ampExp (i.β p x t)
abbrev Firstβ (i : I) : P → Field := fun p x t ↦ ampFirst (i.β p x t)
abbrev Firstb (i : I) : P → Field := fun p x t ↦ ampFirst (i.b p x t)
abbrev Secondb (i : I) : P → Field := fun p x t ↦ ampSecond (i.b p x t)
abbrev expTerm : I → P → Field := Expβ*Secondb
abbrev firstTerm : I → P → Field := Firstβ*Input.b

def geo : I → P → Field :=
  (-2 : ℝ) • dot dβ db + (2 : ℝ) • dot dα da + dot da da + (-1 : ℝ) • dot db db

def decRaw : I → P → Field :=
  (2 : ℝ) • dot da V + (2 : ℝ) • dot W dΦ + (-1 : ℝ) • dot dΦ dΦ

def loc : I → P → Field :=
  (-2 : ℝ) • firstTerm + (fun i ↦ i.ε^2 • lap Input.b i) +
    (fun i ↦ i.ε^2 • geo i) + (-1 : ℝ) • expTerm

def dec (i : I) : P → Field := i.ε^2 • decRaw i

def imag (i : I) : P → Field := loc i + dec i + (√2*i.ε) • Φt i

private theorem βJet (i : I) : JetBound i.U i.T q (FarSource.Bounded i.T (m+4) i.β₀) i.β :=
  ⟨sβ i,fun k hk p hp v hv ↦ FarSource.weighted_of_slab
    (((sβ i).paramJet i.openU.uniqueDiffOn i.tp k v).slice hp) (i.βj k hk p hp v hv)⟩

private theorem bJet (i : I) : JetBound i.U i.T q (FarSource.Bounded i.T (m+4) i.B) i.b :=
  ⟨sb i,fun k hk p hp v hv ↦ FarSource.weighted_of_slab
    (((sb i).paramJet i.openU.uniqueDiffOn i.tp k v).slice hp) (i.bj k hk p hp v hv).1⟩

theorem bound_β_exp : UB tt (m+4) 1 Expβ :=
  uniform_comp tp βJet β₁ ampExp_smooth

theorem bound_β_first : UB tt (m+4) be Firstβ :=
  by simpa only [mul_one] using
    (((ub_β (P := P) (m := m) (q := q)).mulW tp (uniform_comp tp βJet β₁
      dividedFirst_smooth) (fun _ ↦ zero_le_one)).congr (fun i p _ x t _ ↦ ampFirst_eq (i.β p x t)))

theorem bound_b_first : UB tt (m+4) bb Firstb :=
  by simpa only [mul_one] using
    (((ub_b (P := P) (m := m) (q := q)).mulW tp (uniform_comp tp bJet b₁
      dividedFirst_smooth) (fun _ ↦ zero_le_one)).congr (fun i p _ x t _ ↦ ampFirst_eq (i.b p x t)))

theorem bound_b_second : UB tt (m+4) (bb*bb) Secondb :=
  by simpa only [one_mul] using
    (((uniform_comp tp bJet b₁ dividedSecond_smooth).mulW tp
      ((ub_b (P := P) (m := m) (q := q)).mulW tp ub_b (fun _ ↦ zero_le_one)) (fun _ ↦ zero_le_one)).congr
        (fun i p _ x t _ ↦ (ampSecond_eq (i.b p x t)).trans (by simp only [Pi.mul_apply]; ring)))

theorem square_b_second : US tt (m+4) (bb*bb) Secondb :=
  by simpa only [one_mul] using
    (((uniform_comp tp bJet b₁ dividedSecond_smooth).mulS tp
      ((ub_b (P := P) (m := m) (q := q)).mulS tp us_b)).congr
        (fun i p _ x t _ ↦ (ampSecond_eq (i.b p x t)).trans (by simp only [Pi.mul_apply]; ring)))

theorem square_expTerm : US tt (m+4) (bb*bb) expTerm :=
  by simpa only [one_mul] using (bound_β_exp (P := P) (m := m) (q := q)).mulS tp (square_b_second (P := P) (m := m) (q := q))

theorem square_firstTerm : US tt (m+4) (be*bb) firstTerm := (bound_β_first (P := P) (m := m) (q := q)).mulS tp (us_b (P := P) (m := m) (q := q))

private theorem scale_loc {u : I → ℝ} {f : I → P → Field} (h : US tt (m+1) u f)
    (hu : ∀ i, i.ε^2*u i ≤ E i) : US tt (m+1) E (fun i ↦ i.ε^2 • f i) :=
  (h.scale_pos tp ε₂ (fun _ ↦ sq_nonneg _)).le hu

theorem geom_square : US tt (m+2) (eps*aa*gg^2) geo := by
  have hβ (j : Fin 3) := ((ub_β (P := P) (m := m) (q := q)).dx tp j).lower (fun _ ↦ zero_le_one)
  have hb (j : Fin 3) := ((us_b (P := P) (m := m) (q := q)).dx tp j).lower
  have hα (j : Fin 3) := (((ub_dα (P := P) (m := m) (q := q)) j).lower (fun _ ↦ zero_le_one)).lower (fun _ ↦ zero_le_one)
  have ha (j : Fin 3) := (((us_da (P := P) (m := m) (q := q)) j).lower).lower
  have haB (j : Fin 3) := (((ub_da (P := P) (m := m) (q := q)) j).lower (fun _ ↦ zero_le_one)).lower (fun _ ↦ zero_le_one)
  have hbB (j : Fin 3) := ((ub_b (P := P) (m := m) (q := q)).dx tp j).lower (fun _ ↦ zero_le_one)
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
  have h₁ := (((square_firstTerm (P := P) (m := m) (q := q)).lower.lower.lower).constScale tp (-2)).le
    beta_b_E
  have h₂ := scale_loc (lapS tp ((us_b (P := P) (m := m) (q := q)).lower)) e2_b_E
  have h₃ := scale_loc (geom_square (P := P) (m := m) (q := q)).lower (fun i ↦ by
    change i.ε^2*(i.ε*i.A*i.G^2) ≤ E i
    unfold E
    calc
      _ = i.ε^2*i.A*i.G^2*i.ε := by ring
      _ ≤ _ := mul_le_of_le_one_right (by positivity [an i]) i.e₁)
  have h₄ := ((square_expTerm (P := P) (m := m) (q := q)).lower.lower.lower.constScale tp (-1)).le
    b_squared_E
  exact ((h₁.add tp h₂).add tp h₃).add tp h₄

theorem square_rate_firstTerm : US tt m Etime (timed firstTerm) := by
  have Hb := (bound_β_first (P := P) (m := m) (q := q)).restrict (n := m+1) (by omega) (fun _ ↦ zero_le_one)
  have Hb' := Hb.lower (fun _ ↦ zero_le_one)
  have F : US tt m Etime (timed Firstβ * Input.b) :=
    (UB.mulS tp (Hb.rate tp) (us_b (P := P) (m := m) (q := q)).lower.lower.lower.lower).le (fun i ↦
      i.βb.trans (mul_le_mul_of_nonneg_left (g_le_sq i) (by positivity [an i,ep i])))
  have H := (UB.mulS tp Hb' (us_bt (P := P) (m := m) (q := q)).lower.lower.lower.lower).le
    (show ∀ i : I, i.β₀*(i.ε*i.A*i.G) ≤ Etime i from fun i ↦
      (mul_le_mul_of_nonneg_right i.βe (by positivity [an i,gp i,ep i])).trans_eq (by unfold Etime; ring))
  refine (F.add tp H).congr (fun i p hp x t ht ↦ rate_mul i.tp ?_ ((sb i).slice hp) x ht)
  obtain ⟨_,_,h⟩ := bound_β_first (P := P) (m := m) (q := q)
  exact (h i).1.slice hp

theorem bound_rate_Expβ : UB tt m be (timed Expβ) := by
  have hβ := ((ub_β (P := P) (m := m) (q := q)).restrict (n := m+1) (by omega) (fun _ ↦ zero_le_one)).rate tp
  have hE := (bound_β_exp (P := P) (m := m) (q := q)).restrict (n := m) (by omega) (fun _ ↦ zero_le_one)
  have h := (UB.mulW tp hE hβ (fun _ ↦ zero_le_one)).constScale tp (-2) (fun _ ↦ zero_le_one)
  have h' : UB tt m be ((-2:ℝ) • (Expβ * timed Input.β)) := by simpa only [one_mul] using h
  refine h'.congr (fun i p hp x t ht ↦ ?_)
  change rate i.T (fun x t ↦ ampExp (i.β p x t)) x t = _
  rw [rate_comp i.tp ((sβ i).slice hp) ampExp_deriv x ht]
  simp only [Expβ,Pi.smul_apply,Pi.mul_apply,smul_eq_mul]
  ring

theorem square_rate_Secondb : US tt m (bb*(eps*aa*gg)) (timed Secondb) := by
  have hB := (bound_b_first (P := P) (m := m) (q := q)).restrict (n := m) (by omega) (fun _ ↦ zero_le_one)
  refine ((UB.mulS tp hB (us_bt (P := P) (m := m) (q := q)).lower.lower.lower.lower).constScale tp 2).congr (fun i p hp x t ht ↦ ?_)
  change rate i.T (fun x t ↦ ampSecond (i.b p x t)) x t = _
  rw [rate_comp i.tp ((sb i).slice hp) ampSecond_deriv x ht]
  simp only [Firstb,bt,Pi.smul_apply,Pi.mul_apply,smul_eq_mul]
  ring

theorem square_rate_expTerm : US tt m Etime (timed expTerm) := by
  have h₁ := ((bound_rate_Expβ (P := P) (m := m) (q := q)).mulS tp (square_b_second (P := P) (m := m) (q := q)).lower.lower.lower.lower).le
    (show ∀ i : I, i.β₀*(i.B*i.B) ≤ Etime i from fun i ↦ by
      have h := mul_le_mul_of_nonneg_right i.βb (bp i)
      calc
        _ = i.β₀*i.B*i.B := by ring
        _ ≤ (i.ε^3*i.A*i.G)*i.B := h
        _ ≤ (i.ε^3*i.A*i.G)*i.G := mul_le_mul_of_nonneg_left ((b₁ i).trans i.g₁) (by positivity [an i,gp i,ep i])
        _ = _ := by unfold Etime; ring)
  have hE := (bound_β_exp (P := P) (m := m) (q := q)).restrict (n := m) (by omega) (fun _ ↦ zero_le_one)
  have h₂ := (UB.mulS tp hE (square_rate_Secondb (P := P) (m := m) (q := q))).le
    (show ∀ i : I, 1*(i.B*(i.ε*i.A*i.G)) ≤ Etime i from fun i ↦ by
      rw [one_mul]
      exact (mul_le_mul_of_nonneg_right i.be (by positivity [an i,gp i,ep i])).trans_eq (by unfold Etime; ring))
  refine (h₁.add tp h₂).congr (fun i p hp x t ht ↦ rate_mul i.tp ?_ ?_ x ht)
  · obtain ⟨_,_,h⟩ := (bound_β_exp (P := P) (m := m) (q := q))
    exact (h i).1.slice hp
  · obtain ⟨_,_,h⟩ := (square_b_second (P := P) (m := m) (q := q))
    exact (h i).1.slice hp

theorem square_rate_loc : US tt m Etime (timed loc) := by
  have hL := lapS tp ((us_bt (P := P) (m := m) (q := q)).lower.lower)
  have h₁ := (square_rate_firstTerm (P := P) (m := m) (q := q)).constScale tp (-2)
  have h₂ := ((hL.scale_pos tp ε₂ (fun _ ↦ sq_nonneg _)).le (show ∀ i : I,
    i.ε^2*(i.ε*i.A*i.G) ≤ Etime i from fun i ↦ by
      calc
        _ = i.ε^3*i.A*i.G := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (g_le_sq i) (by positivity [an i,ep i]))).congr
      (g := timed (fun i ↦ i.ε^2 • lap Input.b i)) (fun i p hp x t ht ↦ by
        obtain ⟨_,_,h⟩ := lapS tp ((us_b (P := P) (m := m) (q := q)).lower.lower)
        change rate i.T (i.ε^2 • lap Input.b i p) x t = _
        rw [FarSource.rate_scale i.tp _ ((h i).1.slice hp) x ht]
        have he := FarSource.rate_lap (i := i.at p hp) x ht
        exact congrArg (fun y : ℝ ↦ i.ε^2 * y) he)
  have h₃ := (((geom_square (P := P) (m := m) (q := q)).lower.rate tp).scale_pos tp ε₂ (fun _ ↦ sq_nonneg _)).le
    (show ∀ i : I, i.ε^2*(i.ε*i.A*i.G^2) ≤ Etime i from fun i ↦ by unfold Etime; apply le_of_eq; ring)
  have h₄ := (square_rate_expTerm (P := P) (m := m) (q := q)).constScale tp (-1)
  refine (((h₁.add tp h₂).add tp h₃).add tp h₄).congr (fun i p hp x t ht ↦ ?_)
  obtain ⟨_,_,hf⟩ := (square_firstTerm (P := P) (m := m) (q := q))
  obtain ⟨_,_,hl⟩ := lapS tp ((us_b (P := P) (m := m) (q := q)).lower.lower)
  obtain ⟨_,_,hg⟩ := (geom_square (P := P) (m := m) (q := q))
  obtain ⟨_,_,he⟩ := (square_expTerm (P := P) (m := m) (q := q))
  have sf : Smooth i.T ((-2:ℝ) • firstTerm i p) := contDiffOn_const.mul ((hf i).1.slice hp)
  have sl : Smooth i.T (i.ε^2 • lap Input.b i p) := contDiffOn_const.mul ((hl i).1.slice hp)
  have sg : Smooth i.T (i.ε^2 • geo i p) := contDiffOn_const.mul ((hg i).1.slice hp)
  have se : Smooth i.T ((-1:ℝ) • expTerm i p) := contDiffOn_const.mul ((he i).1.slice hp)
  change rate i.T (((-2:ℝ) • firstTerm i p + i.ε^2 • lap Input.b i p) + i.ε^2 • geo i p + (-1:ℝ) • expTerm i p) x t = _
  have sfl : Smooth i.T ((-2:ℝ) • firstTerm i p + i.ε^2 • lap Input.b i p) := sf.add sl
  have sflg : Smooth i.T (((-2:ℝ) • firstTerm i p + i.ε^2 • lap Input.b i p) + i.ε^2 • geo i p) := sfl.add sg
  rw [FarSource.rate_add i.tp sflg se x ht,
    FarSource.rate_add i.tp sfl sg x ht,FarSource.rate_add i.tp sf sl x ht,
    FarSource.rate_scale i.tp (-2) ((hf i).1.slice hp) x ht,
    FarSource.rate_scale i.tp _ ((hg i).1.slice hp) x ht,
    FarSource.rate_scale i.tp (-1) ((he i).1.slice hp) x ht]
  rfl

theorem decRaw_decay : UY tt (m+4) (aa*gg^2) decRaw := by
  have h₁ := ((dotW tp (ub_da (P := P) (m := m) (q := q)) (uy_V (P := P) (m := m) (q := q)) Wave.weight_nonneg).constScale tp 2 Wave.weight_nonneg).le Wave.weight_nonneg
    (show ∀ i : I, i.A*i.G ≤ i.A*i.G^2 from fun i ↦ mul_le_mul_of_nonneg_left
      (g_le_sq i) i.an)
  have h₂ := ((dotW tp (ub_W (P := P) (m := m) (q := q)) (uy_dΦ (P := P) (m := m) (q := q)) Wave.weight_nonneg).constScale tp 2 Wave.weight_nonneg).le Wave.weight_nonneg
    (show ∀ i : I, i.G*(i.A*i.G) ≤ i.A*i.G^2 from fun _ ↦ by apply le_of_eq; ring)
  have h₃ := ((dotW tp (fun j ↦ ((uy_dΦ (P := P) (m := m) (q := q)) j).bounded) (uy_dΦ (P := P) (m := m) (q := q)) Wave.weight_nonneg).constScale tp (-1) Wave.weight_nonneg).le
    Wave.weight_nonneg (show ∀ i : I, (i.A*i.G)*(i.A*i.G) ≤ i.A*i.G^2 from fun i ↦ by
      calc
        _ = i.A*i.G^2*i.A := by ring
        _ ≤ _ := mul_le_of_le_one_right (by positivity [an i]) (a₁ i))
  exact (h₁.add_same tp Wave.weight_nonneg h₂).add_same tp Wave.weight_nonneg h₃

theorem dec_decay : UY tt (m+4) E dec :=
  ((decRaw_decay (P := P) (m := m) (q := q)).scale_pos tp ε₂ (fun _ ↦ sq_nonneg _) Wave.weight_nonneg).le Wave.weight_nonneg
    (fun i ↦ by change i.ε^2*(i.A*i.G^2) ≤ E i; unfold E; apply le_of_eq; ring)

theorem imag_square : US tt (m+1) E imag := by
  have hphase := ((((uw_Φt (P := P) (m := m) (q := q)).square quadratic_integrable).lower.lower.lower).scale_pos tp
    (fun i ↦ i.ε) ep).constScale tp (√2)
  have hphase' := hphase.le (show ∀ i : I, i.ε*(i.ε*i.A*i.G) ≤ E i from fun i ↦ by
    calc
      _ = i.ε^2*i.A*i.G := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (g_le_sq i) (by positivity [an i]))
  exact (((square_loc (P := P) (m := m) (q := q)).add tp ((dec_decay (P := P) (m := m) (q := q)).square cubic_integrable).lower.lower.lower).add tp hphase').congr
    (fun i p _ x t _ ↦ by simp only [imag,Pi.add_apply,Pi.smul_apply,smul_eq_mul]; ring)

end GPFilament.FarSourceFamily

end
