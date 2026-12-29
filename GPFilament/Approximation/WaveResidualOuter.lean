/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.WaveResidualOuterJets
public import GPFilament.Approximation.WaveResidualAssembly

@[expose] public noncomputable section

open Set Metric Function

namespace GPFilament.WaveResidual

open ProfileUpdate SymbolCalculus

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
variable {w : ℝ → ℝ} {k : ℕ} (d : Data P w k)

theorem Data.outer_gradient_sizes {B : ℝ} (hB : d.C ≤ B)
    (hW₀ : Envelope k (uSet d.S) d.V₁ (d.Wlog .along) (fun _ ↦ 0))
    (hW₁ : ∀ i, Envelope k (uSet d.S) d.V₁ (d.Wlog (.normal i)) (fun y ↦ B*(SymbolCalculus.scale y)⁻¹))
    (hWr : ∀ i, Envelope k (uSet d.S) d.V₁ (jetRe d.Wlog (.normal i)) (fun y ↦ B*(SymbolCalculus.scale y)⁻¹^3))
    (hμ : ScaledJets k d.S d.V₁ d.ε (d.jet d.mu) (fun _ ↦ B*d.ε*d.G))
    (hμr : ScaledJets k d.S d.V₁ d.ε (jetRe (d.jet d.mu)) (fun y ↦ B*d.ε*d.G/SymbolCalculus.scale y)) :
    Envelope k (uSet d.S) d.V₁ (fun v y ↦ (d.linearTail v y).re)
      (fun y ↦ 32*(2:ℝ)^(2*k)*B^2*d.G^4*d.ε^2*d.A*(SymbolCalculus.scale y)⁻¹) ∧
    Envelope k (uSet d.S) d.V₁ (fun v y ↦ (d.linearTail v y).im)
      (fun _ ↦ 32*(2:ℝ)^(2*k)*B^2*d.G^4*d.ε^2*d.A) ∧
    Envelope k (uSet d.S) d.V₁ (fun v y ↦ -(√2*d.ε/2)*(d.quot (d.f d.J) v y).im)
      (fun y ↦ 36*(2:ℝ)^(2*k)*B^2*d.G^5*d.ε^2*d.A*(SymbolCalculus.scale y)⁻¹) ∧
    Envelope k (uSet d.S) d.V₁ (fun v y ↦ (d.quot (d.f d.b) v y).re)
      (fun _ ↦ 144*(2:ℝ)^(2*k)*B^2*d.G^6*d.ε^2*d.A) := by
  let V := d.V₁
  have hv := d.V₁_open
  have hK := d.scale.unique
  have hu : UniqueDiffOn ℝ (uSet d.S) := uniqueDiffOn_univ.prod hK
  have hε := d.scale.scales.2.1
  have hG := d.scale.scales.1
  have hb₀ : 0 ≤ B := zero_le_one.trans (d.hC.trans hB)
  have he (y : ℝ²) (hy : y ∈ V) := d.scale_at (d.V₁_sub hy)
  obtain ⟨ta,tb,tc,_,_⟩ := metric_envelopes (m := k) (by omega) d.op hv d.V₁_sub
  have hA := (d.ajets.restrict hv d.V₁_sub).mono (k' := k+1) (by omega) hε.le d.hA hB
  have hJ := (d.Jjets.restrict hv d.V₁_sub).mono (k' := k+1) (by omega) hε.le d.hA hB
  have ha := phase_scaled_jets hε hb₀ d.hA d.op.time.2 hK hv hA
  have hj := phase_scaled_jets hε hb₀ d.hA d.op.time.2 hK hv hJ
  have ha' (i : Fin 2) : Envelope k (uSet d.S) V (normalGap (d.jet (d.f d.a)) (.normal i))
      (fun y ↦ B*d.ε^2*d.A*SymbolCalculus.scale y) := by
    have H := Envelope.ofSymbol ((hA.normal_gap i).mono (show k ≤ k+1 by omega) le_rfl)
    exact (H.congr (g := normalGap (d.jet (d.f d.a)) (.normal i)) (fun _ _ ↦ rfl)).mono
      (fun y hy ↦ by rw [Real.rpow_one])
  have haIm {v : ℝ × (ℝ × P)} (hv' : v ∈ uSet d.S) {y : ℝ²} (hy : y ∈ V) (i : Direction) :
      (d.jet (d.f d.a) i v y).im = 0 :=
    D_im_zero hK hv hA.value.smooth (fun _ _ _ _ ↦ Complex.ofReal_im _) hv' hy _ i
  have hbIm {v : ℝ × (ℝ × P)} (hv' : v ∈ uSet d.S) {y : ℝ²} (hy : y ∈ V) (i : Direction) :
      (d.jet (d.f d.b) i v y).im = 0 :=
    D_im_zero hK hv (d.bsmooth.mono (prod_mono_right d.V₁_sub))
      (fun _ _ _ _ ↦ Complex.ofReal_im _) hv' hy _ i
  have hGap {v : ℝ × (ℝ × P)} (hv' : v ∈ uSet d.S) {y : ℝ²} (hy : y ∈ V) (i : Direction) :
      (normalGap (d.jet (d.f d.a)) i v y).im = 0 := by
    have hR : 0 < d.R := (by norm_num : (0:ℝ) < 20).trans_le d.scale.scales.2.2.2.1
    have H := D_im_zero hK isOpen_ball d.ajets.value.smooth (fun _ _ _ _ ↦ Complex.ofReal_im _)
      hv' (mem_ball_self hR) d.co.τ i
    simp only [normalGap,frozenNormals,Complex.sub_im,haIm hv' hy,H,sub_self]
  have hW₀r := (hW₀.re hu hv).ofReal hu hv
  have hWr' (i : Fin 2) : Envelope k (uSet d.S) V (jetRe d.Wlog (.normal i))
      (fun y ↦ B/(SymbolCalculus.scale y*SymbolCalculus.scale y^1)) := by
    refine (hWr i).mono (fun y hy ↦ ?_)
    rw [pow_one,le_div_iff₀ (mul_pos (scale_pos y) (scale_pos y))]
    have h := (inv_le_one₀ (scale_pos y)).mpr (one_le_scale y)
    calc
      _ = B*(SymbolCalculus.scale y)⁻¹ := by field_simp [(scale_pos y).ne']
      _ ≤ _ := mul_le_of_le_one_right hb₀ h
  have hW₁' (i : Fin 2) : Envelope k (uSet d.S) V (d.Wlog (.normal i))
      (fun y ↦ B/(SymbolCalculus.scale y*SymbolCalculus.scale y^0)) := by simpa only [pow_zero,mul_one,div_eq_mul_inv] using hW₁ i
  have hm : ScaledJets k d.S V d.ε (d.jet d.mu) (fun y ↦ B*d.ε*d.G/SymbolCalculus.scale y^0) := by
    simpa only [pow_zero,div_one] using hμ
  have HR := outer_linear_wave (s := 1) hK hv hε hG d.hA hb₀ he hW₀r hWr'
    (by simpa only [pow_one] using hμr) ha ha' ta tb tc
  have HI := outer_linear_wave (s := 0) hK hv hε hG d.hA hb₀ he hW₀ hW₁' hm ha ha' ta tb tc
  have shift : ScaledJets k d.S V d.ε d.Wlog (fun y ↦ B*(SymbolCalculus.scale y)⁻¹) :=
    ⟨fun y hy ↦ mul_nonneg hb₀ (inv_nonneg.mpr (scale_pos y).le),
      hW₀.mono (fun y hy ↦ div_nonneg (mul_nonneg hb₀ (inv_nonneg.mpr (scale_pos y).le)) hε.le),hW₁⟩
  have ht := phase_time_gradient hK hv hε hG d.hA hb₀ he
    (show ScaledJets k d.S V d.ε (fun j v y ↦ d.Wlog j v y+d.jet d.mu j v y)
      (fun y ↦ B*((SymbolCalculus.scale y)⁻¹+d.ε*d.G)) from
      (shift.add hK hv hμ).mono hε.le (fun _ _ ↦ by rw [mul_add,mul_assoc])) hj ta tb tc
  have quot_eq (f : Family (ℝ × P)) (v : ℝ × (ℝ × P)) (y : ℝ²) :
      d.quot f v y = pairMetric d.co (fun j v y ↦ d.Wlog j v y+d.jet d.mu j v y) (d.jet f) v y := by
    simp only [outerQuotient,← d.pair_eq,pairMetric,add_div,pairFlat_div_left,pairError_div_left]
    simp only [Data.Wlog,logJets,pairFlat,pairError,secondTail,Fin.sum_univ_two]
    ring
  have hWr₁ (i : Fin 2) : Envelope k (uSet d.S) V (jetRe d.Wlog (.normal i)) (fun y ↦ B*(SymbolCalculus.scale y)⁻¹) :=
    (hWr i).mono (fun y hy ↦ mul_le_mul_of_nonneg_left
      (by have H := (inv_le_one₀ (scale_pos y)).mpr (one_le_scale y)
          have h := inv_nonneg.mpr (scale_pos y).le
          nlinarith only [mul_nonneg (sub_nonneg.mpr H) (sq_nonneg ((SymbolCalculus.scale y)⁻¹)),
            mul_nonneg (sub_nonneg.mpr H) h]) hb₀)
  have sr : ScaledJets k d.S V d.ε (jetRe d.Wlog) (fun y ↦ B*(SymbolCalculus.scale y)⁻¹) :=
    ⟨shift.nonneg,hW₀r.mono (fun y hy ↦ div_nonneg (shift.nonneg y hy) hε.le),hWr₁⟩
  have sr' : ScaledJets k d.S V d.ε
      (fun j v y ↦ jetRe d.Wlog j v y+jetRe (d.jet d.mu) j v y)
      (fun y ↦ (2*B)*d.G/SymbolCalculus.scale y) := by
    refine (sr.add hK hv hμr).mono hε.le (fun y hy ↦ ?_)
    rw [← div_eq_mul_inv,← add_div,div_le_div_iff_of_pos_right (scale_pos y)]
    have H := mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hb₀ d.hε) (zero_le_one.trans hG)
    have H' := mul_le_mul_of_nonneg_left hG hb₀
    linarith only [H,H']
  obtain ⟨_,hb,hb',_⟩ := d.bjet_bounds
  have hb₀' : Envelope k (uSet d.S) V (d.jet (d.f d.b) .along) d.B₀ := by
    simpa only [ite_true] using ((hb 0).order (show k ≤ k+1 by omega)).restrict hv d.V₁_sub
  have ha'₀ := scaled_amplitude_jets hε hG d.hA d.hA' (zero_le_one.trans d.hC) he hb₀'
    (fun j ↦ ((hb' j).order (show k ≤ k+1 by omega)).restrict hv d.V₁_sub)
  have hbS := ha'₀.mono hε.le (H := fun y ↦ (2*B)*(d.ε^2*d.A+d.ε^4*d.A'*d.G^2*SymbolCalculus.scale y))
    (fun y hy ↦ by
      have hR := (scale_pos y).le
      have hA := d.hA
      have hA' := d.hA'
      exact mul_le_mul_of_nonneg_right (show d.C ≤ 2*B by linarith) (by positivity))
  have HP := outer_amplitude_transport hK hv hε hG d.hA (by positivity) d.hprev he sr' hbS ta tb tc
  refine ⟨?_,?_,?_,?_⟩
  · have HR' := HR.re hu hv
    refine (HR'.congr (fun z hz ↦ ?_)).mono (fun y hy ↦ by rw [pow_one,div_eq_mul_inv])
    have Hr := (pairMetric_project d.co (d.jet d.mu) (d.jet (d.f d.a)) z.1 z.2 (haIm hz.1 hz.2)).1
    have He := (pairError_project d.co d.Wlog (d.jet (d.f d.a)) z.1 z.2 (haIm hz.1 hz.2)).1
    have Hf := (pairFlat_project d.Wlog (normalGap (d.jet (d.f d.a))) z.1 z.2 (hGap hz.1 hz.2)).1
    change (_+_+_ : ℂ).re = (d.linearTail z.1 z.2).re
    unfold Data.linearTail
    simp only [Complex.add_re,← Hr,← He,← Hf,Complex.ofReal_re]
  · have HI' := HI.im hu hv
    exact (HI'.mono (fun y hy ↦ by rw [pow_zero,div_one])).congr (fun _ _ ↦ rfl)
  · let L : ℝ →L[ℝ] ℝ := (-√2/2:ℝ) • ContinuousLinearMap.id ℝ ℝ
    have hL : ‖L‖ ≤ 1 := by
      have H : √(2:ℝ) ≤ 2 := Real.sqrt_le_iff.mpr (by norm_num)
      simp [L,norm_smul,ContinuousLinearMap.norm_id,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)]
      linarith
    have H := (ht.im hu hv).linear hu hv L
    refine (H.congr (fun z hz ↦ ?_)).mono (fun y hy ↦ ?_)
    · change L (((d.ε:ℂ)*pairMetric d.co _ _ z.1 z.2).im) = _
      rw [← quot_eq,Complex.mul_im]
      simp only [Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero]
      change (-√2/2)*(d.ε*(d.quot (d.f d.J) z.1 z.2).im) =
        -(√2*d.ε/2)*(d.quot (d.f d.J) z.1 z.2).im
      ring
    · have hA := d.hA
      have hG' := zero_le_one.trans hG
      have hR := inv_nonneg.mpr (scale_pos y).le
      exact mul_le_of_le_one_left (by positivity) hL
  · refine ((HP.re hu hv).congr (fun z hz ↦ ?_)).mono (fun y hy ↦ by ring_nf; exact le_rfl)
    rw [show (uncurry fun v y ↦ (d.quot (d.f d.b) v y).re) z =
      (d.quot (d.f d.b) z.1 z.2).re from rfl,quot_eq]
    have H := (pairMetric_project d.co (fun j v y ↦ d.Wlog j v y+d.jet d.mu j v y)
      (d.jet (d.f d.b)) z.1 z.2 (hbIm hz.1 hz.2)).1
    have He : jetRe (fun j v y ↦ d.Wlog j v y+d.jet d.mu j v y) =
        (fun j v y ↦ jetRe d.Wlog j v y+jetRe (d.jet d.mu) j v y) := by
      funext j v y
      simp [jetRe]
    rw [He] at H
    exact (congrArg Complex.re H).symm

end GPFilament.WaveResidual
