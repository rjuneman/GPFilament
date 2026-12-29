/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.NextWaveAmplitude

/-! # Gluing the next source and estimating its outer wave -/

@[expose] public noncomputable section

open Set MeasureTheory Function Real
open scoped ContDiff Laplacian

namespace GPFilament

open FarSource NextWave

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-- A7 (Lemma 6.4): the source near the curve and the source far from it together, and the wave with this source. A source of the size `ε A`, with a square integrable part of the size `ε² A`,
gives a phase `a` of the size `ε^(1/2) A`, up to powers of `G`, and the amplitude `b = ½ (H + √2 ε a_τ)`. -/
theorem next_wave {η : ℝ³ → ℝ} (hη : ContDiff ℝ ∞ η) (hs : HasCompactSupport η) (ϱ : ℝ) (m : ℕ) : ∃ (m' p : ℕ) (C : ℝ),
    ∀ {ε T G A h h' : ℝ} {χ F F₁ F₂ H H' : ℝ³ → ℝ → ℝ} {c : Fin 3 → ℝ → ℝ}, 0 < ε → ε ≤ 1 → 0 < T → 1 ≤ G → ε * (1 + T) ≤ G → Real.log (2 + T) ≤ G → 0 ≤ A → 0 ≤ h → 0 ≤ h' →
      (∀ f ∈ ({χ, F, F₁, F₂, H, H'} : Set (ℝ³ → ℝ → ℝ)), ContDiffOn ℝ ∞ (uncurry f) (univ ×ˢ Icc 0 T)) → (∀ j, ContDiffOn ℝ ∞ (c j) (Icc 0 T)) →
      HasSlabBound T m' G χ → (∀ x, ∀ t ∈ Icc 0 T, (x, t) ∈ tsupport (uncurry χ) → ‖x‖ ≤ ϱ) →
      (∀ k ≤ m', ∀ x, ∀ t ∈ Icc 0 T, (x, t) ∈ tsupport (uncurry χ) → ‖iteratedFDerivWithin ℝ k (uncurry F) (univ ×ˢ Icc 0 T) (x, t)‖ ≤ ε * A ∧
        ‖iteratedFDerivWithin ℝ k (uncurry H) (univ ×ˢ Icc 0 T) (x, t)‖ ≤ h ∧ ‖iteratedFDerivWithin ℝ k (uncurry (slabRate T H)) (univ ×ˢ Icc 0 T) (x, t)‖ ≤ h') →
      (∀ x, ∀ t ∈ Icc 0 T, χ x t ≠ 1 → F x t = F₁ x t + (∑ j, c j t * fderiv ℝ (newtonPotential η) x (EuclideanSpace.single j 1)) + F₂ x t ∧ H x t = H' x t) →
      HasCubicDecay T m' (ε * A) F₁ → (∀ j, ∀ b ≤ m', ∀ t ∈ Icc 0 T, |iteratedDerivWithin b (c j) (Icc 0 T) t| ≤ ε * A) → HasSobolevBound T m' (ε ^ 2 * A) F₂ →
      HasSlabBound T m' h H' → HasSobolevBound T m' h H' → HasSlabBound T m' h' (slabRate T H') → HasSobolevBound T m' h' (slabRate T H') →
        let a : ℝ³ → ℝ → ℝ := kirchhoff F
        let b : ℝ³ → ℝ → ℝ := fun x t ↦ (H x t + √2 * ε * slabRate T a x t) / 2
        ContDiffOn ℝ ∞ (uncurry a) (univ ×ˢ Icc 0 T) ∧ ContDiffOn ℝ ∞ (uncurry b) (univ ×ˢ Icc 0 T) ∧ (∀ x, a x 0 = 0 ∧ slabRate T a x 0 = 0) ∧
        (∀ x, ∀ t ∈ Icc 0 T, -slabRate T (slabRate T a) x t + (Δ (a · t)) x = F x t) ∧
        HasSlabBound T m (C * G ^ p * (√ε * A)) a ∧
        (∀ j, HasSlabBound T m (C * G ^ p * (√ε * A)) (slabDeriv a j) ∧ HasSobolevBound T m (C * G ^ p * (√ε * A)) (slabDeriv a j)) ∧
        HasSlabBound T m (C * G ^ p * (√ε * A)) (slabRate T a) ∧ HasSobolevBound T m (C * G ^ p * (√ε * A)) (slabRate T a) ∧
        HasSlabBound T m (C * G ^ p * (h + ε * (√ε * A))) b ∧ HasSobolevBound T m (C * G ^ p * (h + ε * (√ε * A))) b ∧
        HasSlabBound T m (C * G ^ p * (h' + ε * (√ε * A))) (slabRate T b) ∧ HasSobolevBound T m (C * G ^ p * (h' + ε * (√ε * A))) (slabRate T b) := by
  let n := m+2
  let N := n+5
  choose D hD hd using dipole_source_bound hη hs N
  choose E hE he using fun j : Fin 3 ↦ dipole_scaled hη hs j n
  let K := D 0 + D 1 + D 2
  let L := (cubicFactor ϱ * (1+K) + 2) * (2:ℝ)^N
  let S := 2 * (2:ℝ)^N * ((N:ℝ)+1)
  obtain ⟨M,hM,hm⟩ := mixed_scaled n L S (by positivity [cubicFactor_nonneg ϱ, hD 0, hD 1, hD 2])
    (by positivity)
  let W := 8*(M+E 0) + 4*E 1 + 2*E 2
  let J := 2 * (2 * ballSize ϱ + ((N:ℝ)+1))
  let C := (1 + J + 2*((m:ℝ)+2)) * (1+W)
  have hW : 0 ≤ W := by positivity [hE 0, hE 1, hE 2]
  have hJ : 1 ≤ J := by
    dsimp [J,ballSize]
    nlinarith [ENNReal.toReal_nonneg (a := volume (Metric.closedBall (0 : ℝ³) ϱ))]
  have hm0 : 0 ≤ (m:ℝ) := Nat.cast_nonneg _
  have hJ0 : 0 ≤ J := by linarith
  have hC2 : 2*(((m:ℝ)+2)*W) ≤ C := by
    unfold C
    rw [← mul_assoc]
    exact mul_le_mul (by linarith) (by linarith) hW (by positivity)
  have hCW : ((m:ℝ)+2)*W ≤ C :=
    (le_mul_of_one_le_left (by positivity) (show (1:ℝ) ≤ 2 by norm_num)).trans hC2
  have hCJ : J ≤ C := by
    unfold C
    calc
      J ≤ 1 + J + 2*((m:ℝ)+2) := by linarith
      _ ≤ _ := le_mul_of_one_le_right (by positivity) (by linarith)
  refine ⟨N,3,C,?_⟩
  intro ε T G A h h' χ F F₁ F₂ H H' c hε hε₁ hT hG hlen hlog hA hh hh' hsm hc hχ hr hn hext hf₁ hcb hf₂ hh₁ hh₂ hr₁ hr₂
  have hG0 : 0 ≤ G := by linarith
  have hχs : Smooth T χ := hsm _ (by simp)
  have hFs : Smooth T F := hsm _ (by simp)
  have hF₁ : Smooth T F₁ := hsm _ (by simp)
  have hF₂ : Smooth T F₂ := hsm _ (by simp)
  have hHs : Smooth T H := hsm _ (by simp)
  have hH' : Smooth T H' := hsm _ (by simp)
  have hχB := weighted_of_slab hχs hχ
  have hcut := (bounded_sub hT (bounded_one N) hχB).mono le_rfl
    (show 1+G ≤ 2*G by linarith) (fun _ ↦ zero_le_one)
  let d := dipoleSource η c
  let Dsum := d 0 + d 1 + d 2
  have hdB (j : Fin 3) : Bounded T N (D j*(ε*A)) (d j) :=
    hd j hT (by positivity) (hc j) (hcb j)
  have hDB : Bounded T N (K*(ε*A)) Dsum := by
    convert weighted_add hT (weighted_add hT (hdB 0) (hdB 1)) (hdB 2) using 1
    unfold K
    ring
  let f := χ*F + (1-χ)*F₁ + (-1 : ℝ) • (χ*Dsum)
  let g := (1-χ)*F₂
  have hnear := cutoff_product hT hχB hFs (mul_nonneg hε.le hA) hr (fun k hk x t ht hx ↦ (hn k hk x t ht hx).1)
  have hfar := weighted_mul hT hcut (weighted_of_cubic hT hF₁ hf₁) (fun _ ↦ zero_le_one) Wave.weight_nonneg
  have hfar' : Cubic T N ((2:ℝ)^N*(2*G)*(ε*A)) ((1-χ)*F₁) := by simpa only [one_mul] using hfar
  have hDcut := cutoff_product hT hχB hDB.1 hDB.2.1 hr
    (fun k hk x t ht _ ↦ by simpa only [Pi.one_apply,mul_one] using hDB.2.2 k hk x t ht)
  have hloc : Cubic T N (L*G*(ε*A)) f := by
    convert weighted_add hT (weighted_add hT hnear hfar') (weighted_scale hT (-1) hDcut) using 1
    dsimp [L]
    rw [abs_neg,abs_one,one_mul]
    ring
  have hglob : Square T N (S*G*(ε^2*A)) g := by
    convert square_mul hT hcut (square_of_sobolev hT hF₂ hf₂) using 1
    unfold S
    ring
  have hsplit (x : ℝ³) (t : ℝ) (ht : t ∈ Icc 0 T) : F x t = (f+g+Dsum) x t := by
    have hprod : (1-χ x t)*F x t = (1-χ x t)*(F₁ x t + Dsum x t + F₂ x t) := by
      by_cases hx : χ x t = 1
      · simp [hx]
      · congr 1
        simpa only [Dsum,d,dipoleSource,Pi.add_apply,Fin.sum_univ_three] using (hext x t ht hx).1
    simp only [f,g,Pi.add_apply,Pi.mul_apply,Pi.sub_apply,Pi.one_apply,Pi.smul_apply,smul_eq_mul]
    linear_combination hprod
  have hwM := hm hε hε₁ hT hG hlen hlog hA hloc hglob
  have hwD (j : Fin 3) := he j hε hT hG hlen hA (hc j) (hcb j)
  have hsum := ((hwM.add hT (hwD 0)).add hT (hwD 1)).add hT (hwD 2)
  let a := kirchhoff F
  let B := W*G^3*(√ε*A)
  have hB : 0 ≤ B := by positivity
  have hphase : WaveBounds T n B a := by
    have hq : ∀ x t, t ∈ Icc 0 T →
        a x t = (((kirchhoff (f+g) + kirchhoff (d 0)) + kirchhoff (d 1)) + kirchhoff (d 2)) x t := by
      intro x t ht
      change kirchhoff F x t = _
      rw [wave_congr hsplit x ht, wave_add (f := f+g) hT (hloc.1.add hglob.1) hDB.1 x ht]
      have hD01 : Smooth T (d 0 + d 1) := (hdB 0).1.add (hdB 1).1
      rw [show kirchhoff Dsum x t = kirchhoff (d 0 + d 1) x t + kirchhoff (d 2) x t from
        wave_add hT hD01 (hdB 2).1 x ht, wave_add hT (hdB 0).1 (hdB 1).1 x ht]
      simp only [Pi.add_apply]
      ring
    convert hsum.congr hq using 1
    unfold B W
    ring
  have hphase' : WaveBounds T (m+2) B a := hphase
  let B₁ := ((m:ℝ)+2)*B
  have hBa := hphase'.bounded
  have hB₁cast : (((m+1:ℕ):ℝ)+1)*B = B₁ := by
    push_cast
    dsimp [B₁]
    ring
  have hdx (j : Fin 3) : Square T (m+1) B₁ (dx j a) := by
    rw [← hB₁cast]
    exact (hphase'.square_direction hT (Wave.norm_spatial j).le).congr
      (fun x _ ht ↦ dx_direction hT hBa.1 j x ht)
  have hrate : Square T (m+1) B₁ (rate T a) := by
    rw [← hB₁cast]
    exact (hphase'.square_direction hT Wave.norm_temporal.le).congr (fun x _ ht ↦ rate_direction hT hBa.1 x ht)
  have hrate₂ := hrate.rate hT
  have hB₁ : B ≤ B₁ := le_mul_of_one_le_left hB (by linarith)
  have hBd (j : Fin 3) := (hBa.dx hT j).mono (show m ≤ m+1 by omega)
    hB₁ (fun _ ↦ zero_le_one)
  have hBr := (hBa.rate hT).mono (show m ≤ m+1 by omega)
    hB₁ (fun _ ↦ zero_le_one)
  have hBrr := ((hBa.rate hT).rate hT).mono le_rfl
    hB₁ (fun _ ↦ zero_le_one)
  have heH (x : ℝ³) (t : ℝ) (ht : t ∈ Icc 0 T) (hx : (x,t) ∉ tsupport (uncurry χ)) :
      H x t = H' x t := (hext x t ht (by
        rw [show χ x t = 0 from image_eq_zero_of_notMem_tsupport (f := uncurry χ) hx]; norm_num)).2
  obtain ⟨HB,HS⟩ := glue_amplitude hT hHs (weighted_of_slab hH' hh₁) hh₂ hr
    (fun k hk x t ht hx ↦ (hn k hk x t ht hx).2.1) heH
  obtain ⟨HR,HRS⟩ := glue_amplitude hT (smooth_rate hT hHs) (weighted_of_slab (smooth_rate hT hH') hr₁) hr₂ hr
    (fun k hk x t ht hx ↦ (hn k hk x t ht hx).2.2) (fun x t ht hx ↦ rate_off_support heH x ht hx)
  let q := √2 * ε
  have hq0 : 0 ≤ q := by positivity
  let b := fun x t ↦ (H x t + q*rate T a x t)/2
  have hmn : m ≤ N := by dsimp [N,n]; omega
  obtain ⟨bB,bS⟩ := half_add (q := q) hT (HB.mono hmn (show h ≤ J*h from le_mul_of_one_le_left hh hJ) (fun _ ↦ zero_le_one))
    (HS.mono hmn le_rfl) hBr (hrate.mono (by omega) le_rfl)
  obtain ⟨brB,brS⟩ := half_add (q := q) hT (HR.mono hmn (show h' ≤ J*h' from le_mul_of_one_le_left hh' hJ) (fun _ ↦ zero_le_one))
    (HRS.mono hmn le_rfl) hBrr hrate₂
  have hbcon (x : ℝ³) (t : ℝ) (ht : t ∈ Icc 0 T) :
      rate T b x t = (rate T H x t + q*rate T (rate T a) x t)/2 :=
    half_add_rate hT hHs (smooth_rate hT hBa.1) x ht
  have hsize : B₁ ≤ C*G^3*(√ε*A) := by
    unfold B₁ B
    calc
      _ = (((m:ℝ)+2)*W)*G^3*(√ε*A) := by ring
      _ ≤ _ := by gcongr
  have hsize' (s : ℝ) (hs : 0 ≤ s) : J*s + |q| * B₁ ≤ C*G^3*(s+ε*(√ε*A)) := by
    have hG3 : 1 ≤ G^3 := one_le_pow₀ hG
    have hq2 : q ≤ 2*ε := by
      exact mul_le_mul_of_nonneg_right (by rw [Real.sqrt_le_iff]; norm_num) hε.le
    rw [abs_of_nonneg hq0]
    calc
      _ ≤ (C*G^3)*s + (2*ε)*B₁ := by
        gcongr
        exact hCJ.trans (le_mul_of_one_le_right (by linarith) hG3)
      _ = (C*G^3)*s + (2*(((m:ℝ)+2)*W))*G^3*(ε*(√ε*A)) := by unfold B₁ B; ring
      _ ≤ _ := by
        rw [mul_add (C*G^3) s (ε*(√ε*A))]
        exact add_le_add_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hC2 (show 0 ≤ G^3 by positivity))
          (show 0 ≤ ε*(√ε*A) by positivity)) _
  have hsolve x := kirchhoff_solves hT hFs x
  exact ⟨hBa.1,bB.1,fun x ↦ ⟨(hsolve x).1,(hsolve x).2.1⟩,fun x ↦ (hsolve x).2.2,
    (hBa.mono (show m ≤ m+2 by omega) (hB₁.trans hsize) (fun _ ↦ zero_le_one)).slabBound,
    fun j ↦ ⟨((hBd j).mono le_rfl hsize (fun _ ↦ zero_le_one)).slabBound,
      ((hdx j).mono (by omega) hsize).sobolevBound hT⟩,
    (hBr.mono le_rfl hsize (fun _ ↦ zero_le_one)).slabBound,
    (hrate.mono (by omega) hsize).sobolevBound hT,
    (bB.mono le_rfl (hsize' h hh) (fun _ ↦ zero_le_one)).slabBound,
    (bS.mono le_rfl (hsize' h hh)).sobolevBound hT,
    ((brB.congr hbcon).mono le_rfl (hsize' h' hh') (fun _ ↦ zero_le_one)).slabBound,
    ((brS.congr hbcon).mono le_rfl (hsize' h' hh')).sobolevBound hT⟩

end GPFilament
