/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.FarSourcePieces

/-! # The source split in physical space -/

@[expose] public noncomputable section

open Set Real InnerProductSpace
open scoped ContDiff Laplacian InnerProductSpace

namespace GPFilament.FarSource

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

variable {m : ℕ}

local notation "I" => Input m
local notation "ε₂" => (fun i : I ↦ i.ε^2)
local notation "eps" => (@ε m)
local notation "aa" => (@A m)
local notation "bb" => (@B m)
local notation "gg" => (@G m)
local notation "be" => (@β₀ m)
local notation "tt" => (@T m)

theorem bound_loc : UB tt (m+1) E loc := by
  have hc : ∀ i : I, 0 ≤ i.ε^2 := fun _ ↦ sq_nonneg _
  have hβ (j : Fin 3) := ((ub_β (m := m)).dx tp j).lower (fun _ ↦ zero_le_one) |>.lower (fun _ ↦ zero_le_one)
  have hb (j : Fin 3) := ((ub_b (m := m)).dx tp j).lower (fun _ ↦ zero_le_one) |>.lower (fun _ ↦ zero_le_one)
  have hα (j : Fin 3) := (((ub_dα (m := m)) j).lower (fun _ ↦ zero_le_one)).lower (fun _ ↦ zero_le_one) |>.lower (fun _ ↦ zero_le_one)
  have ha (j : Fin 3) := (((ub_da (m := m)) j).lower (fun _ ↦ zero_le_one)).lower (fun _ ↦ zero_le_one) |>.lower (fun _ ↦ zero_le_one)
  have hfirst := (bound_β_first (m := m)).restrict (n := m+1) (by omega) (fun _ ↦ zero_le_one)
  have hB := (ub_b (m := m)).restrict (n := m+1) (by omega) (fun _ ↦ zero_le_one)
  have h₁ := (UB.mulW tp hfirst hB (fun _ ↦ zero_le_one)).constScale tp (-2)
  have h₁' := h₁.le (fun _ ↦ zero_le_one) beta_b_E
  have h₂ := ((lapW tp ((ub_b (m := m)).lower (fun _ ↦ zero_le_one)) (fun _ ↦ zero_le_one)).scale_pos tp ε₂ hc
    (fun _ ↦ zero_le_one)).le (fun _ ↦ zero_le_one) e2_b_E
  have hsmall (i : I) : i.ε^2*i.A*i.G ≤ E i :=
    mul_le_mul_of_nonneg_left (g_le_sq i) (by positivity [an i])
  have bSq := @b_squared_E m
  have hgeo (i : I) : i.ε^2 ≤ 1 := pow_le_one₀ (ep i) i.e₁
  have h₃a := (((dotW tp hβ hb (fun _ ↦ zero_le_one)).constScale tp (-2)).scale_pos tp ε₂ hc
    (fun _ ↦ zero_le_one)).le (fun _ ↦ zero_le_one)
    (show ∀ i : I, i.ε^2*(i.β₀*i.B) ≤ E i from fun i ↦
      (mul_le_of_le_one_left (mul_nonneg (βp i) (bp i)) (hgeo i)).trans (beta_b_E i))
  have h₃b := (((dotW tp hα ha (fun _ ↦ zero_le_one)).constScale tp 2).scale_pos tp ε₂ hc
    (fun _ ↦ zero_le_one)).le (fun _ ↦ zero_le_one)
    (show ∀ i : I, i.ε^2*((i.ε*i.G)*i.A) ≤ E i from fun i ↦ by
      calc
        _ = (i.ε^2*i.A*i.G)*i.ε := by ring
        _ ≤ _ := (mul_le_of_le_one_right (by positivity [an i,gp i,ep i]) i.e₁).trans (hsmall i))
  have h₃c := ((dotW tp ha ha (fun _ ↦ zero_le_one)).scale_pos tp ε₂ hc (fun _ ↦ zero_le_one)).le
    (fun _ ↦ zero_le_one) (show ∀ i : I, i.ε^2*(i.A*i.A) ≤ E i from fun i ↦
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ((a₁ i).trans i.g₁) i.an)
        (sq_nonneg _)).trans (by simpa only [mul_assoc] using hsmall i))
  have h₃d := (((dotW tp hb hb (fun _ ↦ zero_le_one)).constScale tp (-1)).scale_pos tp ε₂ hc
    (fun _ ↦ zero_le_one)).le (fun _ ↦ zero_le_one) (show ∀ i : I, i.ε^2*(i.B*i.B) ≤ E i from fun i ↦
      (mul_le_of_le_one_left (mul_nonneg (bp i) (bp i)) (hgeo i)).trans (bSq i))
  have h₄inner : UB tt (m+4) (bb*bb) Secondb :=
    by simpa only [one_mul] using
      (((uniform_comp tp (fun i ↦ weighted_of_slab (sb i) i.bJ) b₁ dividedSecond_smooth).mulW tp
        ((ub_b (m := m)).mulW tp (ub_b (m := m)) (fun _ ↦ zero_le_one)) (fun _ ↦ zero_le_one)).congr
          (fun i x t _ ↦ (ampSecond_eq (i.b x t)).trans (by simp only [Pi.mul_apply]; ring)))
  have h₄ := ((bound_β_exp (m := m)).mulW tp h₄inner (fun _ ↦ zero_le_one)).constScale tp (-1)
  have h₄' := (h₄.le (fun _ ↦ zero_le_one) (show ∀ i : I, 1*(i.B*i.B) ≤ E i from fun i ↦
      (one_mul _).trans_le (bSq i))).lower (fun _ ↦ zero_le_one) |>.lower (fun _ ↦ zero_le_one) |>.lower (fun _ ↦ zero_le_one)
  have h₃ := ((h₃a.add_same tp (fun _ ↦ zero_le_one) h₃b).add_same tp (fun _ ↦ zero_le_one) h₃c).add_same
    tp (fun _ ↦ zero_le_one) h₃d
  exact (((h₁'.add_same tp (fun _ ↦ zero_le_one) h₂).add_same tp (fun _ ↦ zero_le_one) h₃).add_same
    tp (fun _ ↦ zero_le_one) h₄').congr
    (fun i x t _ ↦ by simp only [loc,geo,Pi.add_apply,Pi.smul_apply,smul_eq_mul]; ring)

theorem imag_bound : UB tt (m+1) E imag := by
  have hphase := ((((uw_Φt (m := m)).lower (fun x ↦ (quadratic_pos x).le) |>.lower (fun x ↦ (quadratic_pos x).le) |>.lower (fun x ↦ (quadratic_pos x).le)).weight_mono quadratic_le_one))
  have h := (hphase.scale_pos tp eps ep (fun _ ↦ zero_le_one)).constScale tp (√2)
  have h' := h.le (fun _ ↦ zero_le_one) (show ∀ i : I, i.ε*(i.ε*i.A*i.G) ≤ E i from fun i ↦ by
    calc
      _ = i.ε^2*i.A*i.G := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (g_le_sq i) (by positivity [an i]))
  exact (((bound_loc (m := m)).add_same tp (fun _ ↦ zero_le_one)
    ((dec_decay (m := m)).bounded.lower (fun _ ↦ zero_le_one) |>.lower (fun _ ↦ zero_le_one) |>.lower (fun _ ↦ zero_le_one))).add_same
      tp (fun _ ↦ zero_le_one) h').congr
    (fun i x t _ ↦ by simp only [imag,Pi.add_apply,Pi.smul_apply,smul_eq_mul]; ring)

def realY : I → Field :=
  (fun i ↦ (√2*i.ε) • dot dat V i) + (2 : ℝ) • dot (dβ+db) dΦ

def realS : I → Field :=
  (2 : ℝ) • dot dβ da + (fun i ↦ (√2*i.ε) • dot dα dat i) + (2 : ℝ) • dot db da

def partY : I → Field :=
  (fun i ↦ (i.ε/√2) • timed decRaw i) + Input.R + realY

def partS : I → Field :=
  (fun i ↦ (√2*i.ε)⁻¹ • timed loc i) + dot W (derivs imag) + realS

theorem realY_bound : UY tt m Ysize realY := by
  have hw := Wave.weight_nonneg
  have hdatB : ∀ j, UB tt (m+3) aa (dat j) := by
    intro j
    exact (show UB tt (m+4) aa (@aTime m) from ⟨1,zero_le_one,fun i ↦ by
      simpa only [one_mul] using weighted_of_slab (smooth_rate i.tp (i.sf i.a (by simp))) i.atB⟩).dx tp j
  have h₁ := (dotW tp (fun j ↦ hdatB j |>.lower (fun _ ↦ zero_le_one) |>.lower (fun _ ↦ zero_le_one) |>.lower (fun _ ↦ zero_le_one))
    (fun j ↦ (uy_V (m := m)) j |>.lower hw |>.lower hw |>.lower hw |>.lower hw) hw).scale_pos tp eps ep hw
  have h₁' := h₁.constScale tp (√2) |>.le hw (show ∀ i : I, i.ε*(i.A*i.G) ≤ Ysize i from fun i ↦ by
    calc
      _ = i.ε*i.A*i.G := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (g_le_sq i) (by positivity [ep i,an i]))
  have h₁'' := h₁'.congr (g := fun i ↦ (√2*i.ε) • dot dat V i)
    (fun _ _ _ _ ↦ by simp only [Pi.smul_apply,smul_eq_mul]; ring)
  have hβ (j : Fin 3) := (ub_β (m := m)).dx tp j |>.lower (fun _ ↦ zero_le_one) |>.lower (fun _ ↦ zero_le_one) |>.lower (fun _ ↦ zero_le_one)
  have hb (j : Fin 3) := (ub_b (m := m)).dx tp j |>.lower (fun _ ↦ zero_le_one) |>.lower (fun _ ↦ zero_le_one) |>.lower (fun _ ↦ zero_le_one)
  have hsum (j : Fin 3) : UB tt m (ε₂*gg) ((dβ (m := m)) j + (db (m := m)) j) :=
    ((hβ j).le (fun _ ↦ zero_le_one) (fun i ↦ i.βe)).add_same tp (fun _ ↦ zero_le_one)
      ((hb j).le (fun _ ↦ zero_le_one) (fun i ↦ i.be))
  have h₂ := (dotW tp hsum (fun j ↦ (uy_dΦ (m := m)) j |>.lower hw |>.lower hw |>.lower hw |>.lower hw) hw).constScale tp 2
  exact h₁''.add_same tp hw (h₂.le hw (show ∀ i : I, (i.ε^2*i.G)*(i.A*i.G) ≤ Ysize i from fun i ↦ by
    calc
      _ = i.ε*i.A*i.G^2*i.ε := by ring
      _ ≤ _ := mul_le_of_le_one_right (by positivity [ep i,an i]) i.e₁))

theorem realS_bound : US tt m Final realS := by
  have wz (x : ℝ³) : 0 ≤ (1 : ℝ³ → ℝ) x := zero_le_one
  have hβ (j : Fin 3) := (ub_β (m := m)).dx tp j |>.lower wz |>.lower wz |>.lower wz
  have hb (j : Fin 3) := (ub_b (m := m)).dx tp j |>.lower wz |>.lower wz |>.lower wz
  have ha (j : Fin 3) := (us_da (m := m)) j |>.lower |>.lower |>.lower |>.lower
  have hα (j : Fin 3) := (ub_dα (m := m)) j |>.lower wz |>.lower wz |>.lower wz |>.lower wz
  have h₁ := ((dotS tp hβ ha).constScale tp 2).le (show ∀ i : I, i.β₀*i.A ≤ Final i from fun i ↦ by
    calc
      _ ≤ i.ε^2*i.G*i.A := mul_le_mul_of_nonneg_right i.βe i.an
      _ = i.ε^2*i.A*i.G := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (g_le_cube i) (by positivity [an i]))
  have h₂ := ((dotS tp hα (fun j ↦ (us_dat (m := m)) j |>.lower |>.lower |>.lower)).scale_pos tp eps ep).constScale tp (√2)
  have h₂' := (h₂.le (show ∀ i : I, i.ε*((i.ε*i.G)*i.A) ≤ Final i from fun i ↦ by
    calc
      _ = i.ε^2*i.A*i.G := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (g_le_cube i) (by positivity [an i]))).congr
    (g := fun i ↦ (√2*i.ε) • dot dα dat i) (fun _ _ _ _ ↦ by simp only [Pi.smul_apply,smul_eq_mul]; ring)
  have h₃ := ((dotS tp hb ha).constScale tp 2).le (show ∀ i : I, i.B*i.A ≤ Final i from fun i ↦ by
    calc
      _ ≤ i.ε^2*i.G*i.A := mul_le_mul_of_nonneg_right i.be i.an
      _ = i.ε^2*i.A*i.G := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (g_le_cube i) (by positivity [an i]))
  exact (h₁.add tp h₂').add tp h₃

theorem partY_bound : UY tt m Ysize partY := by
  have hw := Wave.weight_nonneg
  have h := ((decRaw_decay (m := m)).lower hw |>.lower hw |>.lower hw |>.rate tp).scale_pos tp
    (fun i ↦ i.ε/√2) (fun i ↦ by positivity [ep i]) hw
  have hs : (1:ℝ) ≤ √2 := by simp
  have h' := h.le hw (show ∀ i : I, (i.ε/√2)*(i.A*i.G^2) ≤ Ysize i from fun i ↦
    (mul_le_mul_of_nonneg_right (div_le_self (ep i) hs) (by positivity [an i])).trans_eq (by unfold Ysize; ring))
  have hR := (uy_R (m := m)).le hw (show ∀ i : I, i.ε*i.A*i.G ≤ Ysize i from fun i ↦ by
    exact mul_le_mul_of_nonneg_left (g_le_sq i) (mul_nonneg (ep i) (an i)))
  exact (h'.add_same tp hw hR).add_same tp hw (realY_bound (m := m))

theorem partS_bound : US tt m Final partS := by
  have h := (square_rate_loc (m := m)).scale_pos tp (fun i ↦ (√2*i.ε)⁻¹) (fun i ↦ by positivity [ep i])
  have hs : (1:ℝ) ≤ √2 := by simp
  have h' := h.le (show ∀ i : I, (√2*i.ε)⁻¹*Etime i ≤ Final i from fun i ↦ by
    calc
      _ = (i.ε^2*i.A*i.G^2)/√2 := by unfold Etime; field_simp [i.ep.ne']
      _ ≤ i.ε^2*i.A*i.G^2 := div_le_self (by positivity [an i]) hs
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ i.g₁ (by norm_num : 2 ≤ 3)) (by positivity [an i]))
  have hW (j : Fin 3) := (ub_W (m := m)) j |>.lower (fun _ ↦ zero_le_one) |>.lower (fun _ ↦ zero_le_one)
    |>.lower (fun _ ↦ zero_le_one) |>.lower (fun _ ↦ zero_le_one)
  have h₂ := (dotS tp hW ((imag_square (m := m)).dx tp)).le (show ∀ i : I, i.G*E i ≤ Final i from fun _ ↦ by
    unfold E Final; apply le_of_eq; ring)
  exact (h'.add tp h₂).add tp (realS_bound (m := m))

theorem imag_eq (i : I) (x : ℝ³) {t : ℝ} (ht : t ∈ Icc 0 i.T) :
    farImag i.ε i.T i.V i.α i.β i.a i.b i.Φ x t = imag i x t := by
  rw [farImag,lap_eq (sb i) x ht]
  simp only [← real_inner_self_eq_norm_sq,PiLp.inner_apply,Real.inner_apply,PiLp.add_apply,grad_coord,
    imag,loc,dec,geo,decRaw,dot,expTerm,firstTerm,Expβ,Firstβ,Secondb,ampExp,ampFirst,ampSecond,
    W,lap,Pi.add_apply,Pi.mul_apply,Pi.smul_apply,smul_eq_mul,Fin.sum_univ_three]
  ring

theorem real_eq (i : I) (x : ℝ³) (t : ℝ) :
    -farReal i.ε i.T i.V i.α i.β i.a i.b i.Φ x t / i.ε^2 = realY i x t + realS i x t := by
  simp only [farReal,PiLp.inner_apply,Real.inner_apply,PiLp.add_apply,grad_coord,
    realY,realS,dot,Pi.add_apply,Pi.mul_apply,Pi.smul_apply,smul_eq_mul,Fin.sum_univ_three]
  field_simp [i.ep.ne']
  ring

theorem source_eq (i : I) (x : ℝ³) {t : ℝ} (ht : t ∈ Icc 0 i.T) :
    farSource i.ε i.T i.V i.α i.β i.a i.b i.Φ x t = partY i x t + i.D x t + partS i x t := by
  have hd : slabRate i.T (farImag i.ε i.T i.V i.α i.β i.a i.b i.Φ) x t = slabRate i.T (imag i) x t :=
    rate_congr (f := farImag i.ε i.T i.V i.α i.β i.a i.b i.Φ) (g := imag i) (fun y _ hs ↦ imag_eq i y hs) x ht
  have hs (j : Fin 3) : dx j (farImag i.ε i.T i.V i.α i.β i.a i.b i.Φ) x t = dx j (imag i) x t := by
    change fderiv ℝ (farImag i.ε i.T i.V i.α i.β i.a i.b i.Φ · t) x (EuclideanSpace.single j 1) =
      fderiv ℝ (imag i · t) x (EuclideanSpace.single j 1)
    rw [show (farImag i.ε i.T i.V i.α i.β i.a i.b i.Φ · t) = (imag i · t) from
      funext fun y ↦ imag_eq i y ht]
  have hl : Smooth i.T (loc i) := by obtain ⟨_,_,h⟩ := (square_loc (m := m)); exact (h i).1
  have hc : Smooth i.T (decRaw i) := by obtain ⟨_,_,h⟩ := (decRaw_decay (m := m)); exact (h i).1
  have hφ := smooth_rate i.tp (i.sf i.Φ (by simp))
  have hImag : rate i.T (imag i) x t =
      timed loc i x t + i.ε^2 * timed decRaw i x t + (√2*i.ε)*(i.D x t+i.R x t) := by
    unfold imag dec
    have hs₁ : Smooth i.T (i.ε^2 • decRaw i) := contDiffOn_const.mul hc
    have hs₂ : Smooth i.T ((√2*i.ε) • Φt i) := contDiffOn_const.mul hφ
    have hlc : Smooth i.T (loc i + i.ε^2 • decRaw i) := hl.add hs₁
    rw [rate_add i.tp hlc hs₂ x ht,rate_add i.tp hl hs₁ x ht,rate_scale i.tp _ hc x ht,
      rate_scale i.tp _ hφ x ht,i.Φtt x t ht]
  change slabRate i.T (imag i) x t = _ at hImag
  unfold farSource
  rw [hd,hImag]
  have hReal := real_eq i x t
  rw [neg_div] at hReal
  rw [sub_eq_add_neg,hReal]
  simp only [PiLp.inner_apply,Real.inner_apply,PiLp.add_apply,grad_coord,hs,derivs,
    partY,partS,dot,W,Pi.add_apply,Pi.mul_apply,Pi.smul_apply,smul_eq_mul,Fin.sum_univ_three]
  field_simp [i.ep.ne',(Real.sqrt_pos.2 (by norm_num : 0 < (2:ℝ))).ne']
  ring

end GPFilament.FarSource
