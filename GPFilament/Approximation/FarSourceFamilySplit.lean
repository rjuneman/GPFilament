/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.FarSourceFamilyPieces
import GPFilament.Approximation.FarSourceSplit

/-! # The spatially decaying and square-integrable parts of a far-source family -/

@[expose] public noncomputable section

open Set Real Function
open scoped ContDiff

namespace GPFilament.FarSourceFamily

open FarSource (Field Smooth dx rate quadraticWeight quadratic_pos quadratic_le_one)

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {m q : ℕ}
local notation "I" => Input P m q
local notation "tt" => (T : I → ℝ)
local notation "eps" => (ε : I → ℝ)
local notation "aa" => (A : I → ℝ)
local notation "bb" => (B : I → ℝ)
local notation "gg" => (G : I → ℝ)
local notation "be" => (β₀ : I → ℝ)
local notation "ε₂" => (fun i : I ↦ i.ε^2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

theorem bound_loc : UB tt (m+1) E loc := by
  have hc : ∀ i : I, 0 ≤ i.ε^2 := fun _ ↦ sq_nonneg _
  have hβ (j : Fin 3) := ((ub_β (P := P) (m := m) (q := q)).dx tp j).lower (fun _ ↦ zero_le_one) |>.lower (fun _ ↦ zero_le_one)
  have hb (j : Fin 3) := ((ub_b (P := P) (m := m) (q := q)).dx tp j).lower (fun _ ↦ zero_le_one) |>.lower (fun _ ↦ zero_le_one)
  have hα (j : Fin 3) := (((ub_dα (P := P) (m := m) (q := q)) j).lower (fun _ ↦ zero_le_one)).lower (fun _ ↦ zero_le_one) |>.lower (fun _ ↦ zero_le_one)
  have ha (j : Fin 3) := (((ub_da (P := P) (m := m) (q := q)) j).lower (fun _ ↦ zero_le_one)).lower (fun _ ↦ zero_le_one) |>.lower (fun _ ↦ zero_le_one)
  have hfirst := (bound_β_first (P := P) (m := m) (q := q)).restrict (n := m+1) (by omega) (fun _ ↦ zero_le_one)
  have hB := (ub_b (P := P) (m := m) (q := q)).restrict (n := m+1) (by omega) (fun _ ↦ zero_le_one)
  have h₁ := (UB.mulW tp hfirst hB (fun _ ↦ zero_le_one)).constScale tp (-2) (fun _ ↦ zero_le_one)
  have h₁' := h₁.le (fun _ ↦ zero_le_one) beta_b_E
  have h₂ := ((lapW tp ((ub_b (P := P) (m := m) (q := q)).lower (fun _ ↦ zero_le_one)) (fun _ ↦ zero_le_one)).scale_pos tp ε₂ hc
    (fun _ ↦ zero_le_one)).le (fun _ ↦ zero_le_one) e2_b_E
  have hsmall (i : I) : i.ε^2*i.A*i.G ≤ E i :=
    mul_le_mul_of_nonneg_left (g_le_sq i) (by positivity [an i])
  have bSq := (b_squared_E (P := P) (m := m) (q := q))
  have hgeo (i : I) : i.ε^2 ≤ 1 := pow_le_one₀ (ep i) i.e₁
  have h₃a := (((dotW tp hβ hb (fun _ ↦ zero_le_one)).constScale tp (-2) (fun _ ↦ zero_le_one)).scale_pos tp ε₂ hc
    (fun _ ↦ zero_le_one)).le (fun _ ↦ zero_le_one)
    (show ∀ i : I, i.ε^2*(i.β₀*i.B) ≤ E i from fun i ↦
      (mul_le_of_le_one_left (mul_nonneg (βp i) (bp i)) (hgeo i)).trans (beta_b_E i))
  have h₃b := (((dotW tp hα ha (fun _ ↦ zero_le_one)).constScale tp 2 (fun _ ↦ zero_le_one)).scale_pos tp ε₂ hc
    (fun _ ↦ zero_le_one)).le (fun _ ↦ zero_le_one)
    (show ∀ i : I, i.ε^2*((i.ε*i.G)*i.A) ≤ E i from fun i ↦ by
      calc
        _ = (i.ε^2*i.A*i.G)*i.ε := by ring
        _ ≤ _ := (mul_le_of_le_one_right (by positivity [an i,gp i,ep i]) i.e₁).trans (hsmall i))
  have h₃c := ((dotW tp ha ha (fun _ ↦ zero_le_one)).scale_pos tp ε₂ hc (fun _ ↦ zero_le_one)).le
    (fun _ ↦ zero_le_one) (show ∀ i : I, i.ε^2*(i.A*i.A) ≤ E i from fun i ↦
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ((a₁ i).trans i.g₁) i.an)
        (sq_nonneg _)).trans (by simpa only [mul_assoc] using hsmall i))
  have h₃d := (((dotW tp hb hb (fun _ ↦ zero_le_one)).constScale tp (-1) (fun _ ↦ zero_le_one)).scale_pos tp ε₂ hc
    (fun _ ↦ zero_le_one)).le (fun _ ↦ zero_le_one) (show ∀ i : I, i.ε^2*(i.B*i.B) ≤ E i from fun i ↦
      (mul_le_of_le_one_left (mul_nonneg (bp i) (bp i)) (hgeo i)).trans (bSq i))
  have h₄inner : UB tt (m+4) (bb*bb) Secondb := bound_b_second
  have h₄ := ((bound_β_exp (P := P) (m := m) (q := q)).mulW tp h₄inner (fun _ ↦ zero_le_one)).constScale tp (-1) (fun _ ↦ zero_le_one)
  have h₄' := (h₄.le (fun _ ↦ zero_le_one) (show ∀ i : I, 1*(i.B*i.B) ≤ E i from fun i ↦
      (one_mul _).trans_le (bSq i))).lower (fun _ ↦ zero_le_one) |>.lower (fun _ ↦ zero_le_one) |>.lower (fun _ ↦ zero_le_one)
  have h₃ := ((h₃a.add_same tp (fun _ ↦ zero_le_one) h₃b).add_same tp (fun _ ↦ zero_le_one) h₃c).add_same
    tp (fun _ ↦ zero_le_one) h₃d
  exact (((h₁'.add_same tp (fun _ ↦ zero_le_one) h₂).add_same tp (fun _ ↦ zero_le_one) h₃).add_same
    tp (fun _ ↦ zero_le_one) h₄').congr
    (fun i p hp x t _ ↦ by simp only [loc,geo,Pi.add_apply,Pi.smul_apply,smul_eq_mul]; ring)

theorem imag_bound : UB tt (m+1) E imag := by
  have hphase := ((((uw_Φt (P := P) (m := m) (q := q)).lower (fun x ↦ (quadratic_pos x).le) |>.lower (fun x ↦ (quadratic_pos x).le) |>.lower (fun x ↦ (quadratic_pos x).le)).weight_mono quadratic_le_one))
  have h := (hphase.scale_pos tp eps ep (fun _ ↦ zero_le_one)).constScale tp (√2) (fun _ ↦ zero_le_one)
  have h' := h.le (fun _ ↦ zero_le_one) (show ∀ i : I, i.ε*(i.ε*i.A*i.G) ≤ E i from fun i ↦ by
    calc
      _ = i.ε^2*i.A*i.G := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (g_le_sq i) (by positivity [an i]))
  exact (((bound_loc (P := P) (m := m) (q := q)).add_same tp (fun _ ↦ zero_le_one)
    ((dec_decay (P := P) (m := m) (q := q)).bounded.lower (fun _ ↦ zero_le_one) |>.lower (fun _ ↦ zero_le_one) |>.lower (fun _ ↦ zero_le_one))).add_same
      tp (fun _ ↦ zero_le_one) h').congr
    (fun i p hp x t _ ↦ by simp only [imag,Pi.add_apply,Pi.smul_apply,smul_eq_mul]; ring)

def realY : I → P → Field :=
  (fun i ↦ (√2*i.ε) • dot dat V i) + (2 : ℝ) • dot (dβ+db) dΦ

def realS : I → P → Field :=
  (2 : ℝ) • dot dβ da + (fun i ↦ (√2*i.ε) • dot dα dat i) + (2 : ℝ) • dot db da

def partY : I → P → Field :=
  (fun i ↦ (i.ε/√2) • timed decRaw i) + Input.R + realY

def partS : I → P → Field :=
  (fun i ↦ (√2*i.ε)⁻¹ • timed loc i) + dot W (derivs imag) + realS

theorem realY_bound : UY tt m Ysize realY := by
  have hw := Wave.weight_nonneg
  have hdatB (j : Fin 3) : UB tt (m+3) aa (dat j) := ub_aTime.dx tp j
  have h₁ := (dotW tp (fun j ↦ hdatB j |>.lower (fun _ ↦ zero_le_one) |>.lower (fun _ ↦ zero_le_one) |>.lower (fun _ ↦ zero_le_one))
    (fun j ↦ (uy_V (P := P) (m := m) (q := q)) j |>.lower hw |>.lower hw |>.lower hw |>.lower hw) hw).scale_pos tp eps ep hw
  have h₁' := h₁.constScale tp (√2) hw |>.le hw (show ∀ i : I, i.ε*(i.A*i.G) ≤ Ysize i from fun i ↦ by
    calc
      _ = i.ε*i.A*i.G := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (g_le_sq i) (by positivity [ep i,an i]))
  have h₁'' := h₁'.congr (g := fun i ↦ (√2*i.ε) • dot dat V i)
    (fun _ _ _ _ _ _ ↦ by simp only [Pi.smul_apply,smul_eq_mul]; ring)
  have hβ (j : Fin 3) := (ub_β (P := P) (m := m) (q := q)).dx tp j |>.lower (fun _ ↦ zero_le_one) |>.lower (fun _ ↦ zero_le_one) |>.lower (fun _ ↦ zero_le_one)
  have hb (j : Fin 3) := (ub_b (P := P) (m := m) (q := q)).dx tp j |>.lower (fun _ ↦ zero_le_one) |>.lower (fun _ ↦ zero_le_one) |>.lower (fun _ ↦ zero_le_one)
  have hsum (j : Fin 3) : UB tt m (ε₂*gg) ((dβ (P := P) (m := m) (q := q)) j + (db (P := P) (m := m) (q := q)) j) :=
    ((hβ j).le (fun _ ↦ zero_le_one) (fun i ↦ i.βe)).add_same tp (fun _ ↦ zero_le_one)
      ((hb j).le (fun _ ↦ zero_le_one) (fun i ↦ i.be))
  have h₂ := (dotW tp hsum (fun j ↦ (uy_dΦ (P := P) (m := m) (q := q)) j |>.lower hw |>.lower hw |>.lower hw |>.lower hw) hw).constScale tp 2 hw
  exact h₁''.add_same tp hw (h₂.le hw (show ∀ i : I, (i.ε^2*i.G)*(i.A*i.G) ≤ Ysize i from fun i ↦ by
    calc
      _ = i.ε*i.A*i.G^2*i.ε := by ring
      _ ≤ _ := mul_le_of_le_one_right (by positivity [ep i,an i]) i.e₁))

theorem realS_bound : US tt m Final realS := by
  have wz (x : ℝ³) : 0 ≤ (1 : ℝ³ → ℝ) x := zero_le_one
  have hβ (j : Fin 3) := (ub_β (P := P) (m := m) (q := q)).dx tp j |>.lower wz |>.lower wz |>.lower wz
  have hb (j : Fin 3) := (ub_b (P := P) (m := m) (q := q)).dx tp j |>.lower wz |>.lower wz |>.lower wz
  have ha (j : Fin 3) := (us_da (P := P) (m := m) (q := q)) j |>.lower |>.lower |>.lower |>.lower
  have hα (j : Fin 3) := (ub_dα (P := P) (m := m) (q := q)) j |>.lower wz |>.lower wz |>.lower wz |>.lower wz
  have h₁ := ((dotS tp hβ ha).constScale tp 2).le (show ∀ i : I, i.β₀*i.A ≤ Final i from fun i ↦ by
    calc
      _ ≤ i.ε^2*i.G*i.A := mul_le_mul_of_nonneg_right i.βe i.an
      _ = i.ε^2*i.A*i.G := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (g_le_cube i) (by positivity [an i]))
  have h₂ := ((dotS tp hα (fun j ↦ (us_dat (P := P) (m := m) (q := q)) j |>.lower |>.lower |>.lower)).scale_pos tp eps ep).constScale tp (√2)
  have h₂' := (h₂.le (show ∀ i : I, i.ε*((i.ε*i.G)*i.A) ≤ Final i from fun i ↦ by
    calc
      _ = i.ε^2*i.A*i.G := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (g_le_cube i) (by positivity [an i]))).congr
    (g := fun i ↦ (√2*i.ε) • dot dα dat i) (fun _ _ _ _ _ _ ↦ by simp only [Pi.smul_apply,smul_eq_mul]; ring)
  have h₃ := ((dotS tp hb ha).constScale tp 2).le (show ∀ i : I, i.B*i.A ≤ Final i from fun i ↦ by
    calc
      _ ≤ i.ε^2*i.G*i.A := mul_le_mul_of_nonneg_right i.be i.an
      _ = i.ε^2*i.A*i.G := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (g_le_cube i) (by positivity [an i]))
  exact (h₁.add tp h₂').add tp h₃

theorem partY_bound : UY tt m Ysize partY := by
  have hw := Wave.weight_nonneg
  have h := ((decRaw_decay (P := P) (m := m) (q := q)).lower hw |>.lower hw |>.lower hw |>.rate tp).scale_pos tp
    (fun i ↦ i.ε/√2) (fun i ↦ by positivity [ep i]) hw
  have hs : (1:ℝ) ≤ √2 := by simp
  have h' := h.le hw (show ∀ i : I, (i.ε/√2)*(i.A*i.G^2) ≤ Ysize i from fun i ↦
    (mul_le_mul_of_nonneg_right (div_le_self (ep i) hs) (by positivity [an i])).trans_eq (by unfold Ysize; ring))
  have hR := (uy_R (P := P) (m := m) (q := q)).le hw (show ∀ i : I, i.ε*i.A*i.G ≤ Ysize i from fun i ↦ by
    exact mul_le_mul_of_nonneg_left (g_le_sq i) (mul_nonneg (ep i) (an i)))
  exact (h'.add_same tp hw hR).add_same tp hw (realY_bound (P := P) (m := m) (q := q))

theorem partS_bound : US tt m Final partS := by
  have h := (square_rate_loc (P := P) (m := m) (q := q)).scale_pos tp (fun i ↦ (√2*i.ε)⁻¹) (fun i ↦ by positivity [ep i])
  have hs : (1:ℝ) ≤ √2 := by simp
  have h' := h.le (show ∀ i : I, (√2*i.ε)⁻¹*Etime i ≤ Final i from fun i ↦ by
    calc
      _ = (i.ε^2*i.A*i.G^2)/√2 := by unfold Etime; field_simp [i.ep.ne']
      _ ≤ i.ε^2*i.A*i.G^2 := div_le_self (by positivity [an i]) hs
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ i.g₁ (by norm_num : 2 ≤ 3)) (by positivity [an i]))
  have hW (j : Fin 3) := (ub_W (P := P) (m := m) (q := q)) j |>.lower (fun _ ↦ zero_le_one) |>.lower (fun _ ↦ zero_le_one)
    |>.lower (fun _ ↦ zero_le_one) |>.lower (fun _ ↦ zero_le_one)
  have h₂ := (dotS tp hW ((imag_square (P := P) (m := m) (q := q)).dx tp)).le (show ∀ i : I, i.G*E i ≤ Final i from fun _ ↦ by
    unfold E Final; apply le_of_eq; ring)
  exact (h'.add tp h₂).add tp (realS_bound (P := P) (m := m) (q := q))

theorem imag_eq (i : I) (p : P) (hp : p ∈ i.U) (x : ℝ³) {t : ℝ} (ht : t ∈ Icc 0 i.T) :
    farImag i.ε i.T (i.V p) (i.α p) (i.β p) (i.a p) (i.b p) (i.Φ p) x t = imag i p x t :=
  FarSource.imag_eq (i.at p hp) x ht

theorem source_eq (i : I) (p : P) (hp : p ∈ i.U) (x : ℝ³) {t : ℝ} (ht : t ∈ Icc 0 i.T) :
    farSource i.ε i.T (i.V p) (i.α p) (i.β p) (i.a p) (i.b p) (i.Φ p) x t =
      partY i p x t + i.D p x t + partS i p x t :=
  FarSource.source_eq (i.at p hp) x ht

theorem family_source_bounds :
    ∃ C ≥ 0, ∀ i : I,
      let H : P → Field := fun p ↦ farImag i.ε i.T (i.V p) (i.α p) (i.β p) (i.a p) (i.b p) (i.Φ p)
      IsSmoothSlabFamily i.U i.T H ∧ OnJets i.U q H
        (fun f ↦ HasSlabBound i.T (m+1) (C*i.G^3*(i.ε^2*i.A)) f ∧
          HasSobolevBound i.T (m+1) (C*i.G^3*(i.ε^2*i.A)) f) ∧
      JetBound i.U i.T q (HasCubicDecay i.T m (C*i.G^3*(i.ε*i.A))) (partY i) ∧
      JetBound i.U i.T q (HasSobolevBound i.T m (C*i.G^3*(i.ε^2*i.A))) (partS i) := by
  obtain ⟨Cb,hCb,hbnd⟩ := imag_bound (P := P) (m := m) (q := q)
  obtain ⟨Cs,hCs,hsob⟩ := imag_square (P := P) (m := m) (q := q)
  obtain ⟨Cy,hCy,hy⟩ := partY_bound (P := P) (m := m) (q := q)
  obtain ⟨Cf,hCf,hf⟩ := partS_bound (P := P) (m := m) (q := q)
  let C := Cb+Cs+Cy+Cf
  refine ⟨C,by dsimp only [C]; positivity,?_⟩
  intro i H
  have hg : i.G^2 ≤ i.G^3 := pow_le_pow_right₀ i.g₁ (by norm_num)
  have hc (a : ℝ) (ha : a ≤ C) (k : ℕ) :
      a*(i.ε^k*i.A*i.G^2) ≤ C*i.G^3*(i.ε^k*i.A) := by
    have hu : 0 ≤ i.ε^k*i.A := by positivity [ep i,an i]
    exact (mul_le_mul ha (mul_le_mul_of_nonneg_left hg hu) (by positivity [gp i,ep i,an i]) (by dsimp only [C]; positivity)).trans_eq (by ring)
  have hFb := ((hbnd i).congr (fun h e ↦ h.congr e) (fun p hp x t ht ↦ imag_eq i p hp x ht)).mono
    (fun _ h ↦ (h.mono le_rfl (hc Cb (by dsimp only [C]; linarith) 2) (fun _ ↦ zero_le_one)).slabBound)
  have hFs := ((hsob i).congr (fun h e ↦ h.congr e) (fun p hp x t ht ↦ imag_eq i p hp x ht)).mono
    (fun _ h ↦ (h.mono le_rfl (hc Cs (by dsimp only [C]; linarith) 2)).sobolevBound i.tp)
  have hySize : Cy * Ysize i ≤ C * i.G^3 * (i.ε*i.A) := by
    simpa only [Ysize,pow_one] using hc Cy (by dsimp only [C]; linarith) 1
  refine ⟨hFb.1,fun j hj p hp v hv ↦ ⟨hFb.2 j hj p hp v hv,hFs.2 j hj p hp v hv⟩,
    (hy i).mono (fun _ h ↦ (h.mono le_rfl hySize Wave.weight_nonneg).2.2),?_⟩
  exact (hf i).mono (fun _ h ↦ (h.mono le_rfl (by
    have hh := mul_le_mul_of_nonneg_right (show Cf ≤ C by dsimp only [C]; linarith)
      (show 0 ≤ Final i by positivity [ep i,an i,gp i])
    exact hh.trans_eq (by unfold Final; ring))).sobolevBound i.tp)

end GPFilament.FarSourceFamily

end
