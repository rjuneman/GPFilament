/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.WaveResidualCommon
public import GPFilament.Approximation.WaveResidualCoreBounds
public import GPFilament.Approximation.WaveResidualAssembly

@[expose] public noncomputable section

open Set Metric Function
open scoped ContDiff

namespace GPFilament.WaveResidual

open ProfileUpdate SymbolCalculus

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
variable {w : ℝ → ℝ} {k : ℕ} (d : Data P w k)

structure CoreJets (d : Data P w k) (B : ℝ) : Prop where
  cut : Envelope k (uSet d.S) d.V₀ (cutPart d.Ξ) (fun _ ↦ B*d.ε*d.G)
  h : Envelope k (uSet d.S) d.V₀ d.h (fun _ ↦ B)
  W₀ : Envelope k (uSet d.S) d.V₀ (d.jet d.W .along) (fun _ ↦ 0)
  W₁ : ∀ i, Envelope k (uSet d.S) d.V₀ (d.jet d.W (.normal i)) (fun _ ↦ B)
  u₀ : Envelope k (uSet d.S) d.V₀ (d.jet (cutPart d.Ξ) .along) (fun _ ↦ B*d.G)
  u₁ : ∀ i, Envelope k (uSet d.S) d.V₀ (d.jet (cutPart d.Ξ) (.normal i)) (fun _ ↦ B*d.ε*d.G)
  μ₀ : Envelope k (uSet d.S) d.V₀ (d.jet d.mu .along) (fun _ ↦ B*d.G)
  μ₁ : ∀ i, Envelope k (uSet d.S) d.V₀ (d.jet d.mu (.normal i)) (fun _ ↦ B*d.ε*d.G)

theorem core_jet_bounds (hw : IsVortexProfile w) (k : ℕ) :
    ∃ B ≥ 0, ∀ d : Data P w k, CoreJets d B := by
  let S := Good w (k+2) 0 (-1)
  obtain ⟨W,hW,HW⟩ := coreW_bound (S := S) (m := k) hw
  obtain ⟨C,hC,HC⟩ := cutPart_bound (core_hyp_Ξ (w := w) (a := 0) (b := -1) (show k ≤ k+2 by omega))
  obtain ⟨U,hU,HU⟩ := core_cut_jets (w := w) (k := k) (N := k+2) (by omega) .along
  obtain ⟨M,hM,HM⟩ := exponent_along_core hw (k := k) (N := k+2) (by omega)
  choose X hX HX using fun i : Fin 2 ↦ core_cut_jets (w := w) (k := k) (N := k+2) (by omega) (.normal i)
  choose Y hY HY using fun i : Fin 2 ↦ exponent_normal_core (a := 0) (b := -1) hw (m := k) (N := k+2) (by omega) i
  choose Z hZ HZ using fun i : Fin 2 ↦ core_fixed (S := S) (m := k)
    (((hw.toGL.contDiff_vortex.fderiv_right (by simp : (∞:WithTop ℕ∞)+1 ≤ ∞)).clm_apply
      (contDiff_const (c := (EuclideanSpace.single i 1 : ℝ²)))))
  let B := W+C+U+M+X 0+X 1+Y 0+Y 1+Z 0+Z 1
  have hx₀ := hX 0
  have hx₁ := hX 1
  have hy₀ := hY 0
  have hy₁ := hY 1
  have hz₀ := hZ 0
  have hz₁ := hZ 1
  refine ⟨B,by dsimp [B]; linarith,fun d ↦ ?_⟩
  have εG := d.scale.scales.2.2.1
  have hε := d.scale.scales.2.1
  have hG := d.scale.scales.1
  have hu : UniqueDiffOn ℝ (uSet d.S) := uniqueDiffOn_univ.prod d.scale.unique
  have norm (i : ℝ) (hi : i ≤ B) : i*(d.ε*d.G) ≤ B*d.ε*d.G := by
    have := mul_le_mul_of_nonneg_right hi (mul_nonneg hε.le (zero_le_one.trans hG))
    linarith only [this]
  have hw₀ : Envelope k (uSet d.S) d.V₀ d.W (fun _ ↦ W) := by
    have H := Envelope.ofSymbol (HW d.input d.good)
    exact (H.congr (g := d.W) (fun _ _ ↦ rfl)).mono
      (fun y hy ↦ by change W*1*SymbolCalculus.scale y^0 ≤ W; rw [Real.rpow_zero,mul_one,mul_one])
  have hc : Envelope k (uSet d.S) d.V₀ (cutPart d.Ξ) (fun _ ↦ C*(d.ε*d.G)) := by
    have H := Envelope.ofSymbol (HC d.input d.good)
    exact H.mono (fun y hy ↦ by change C*(d.ε*d.G)*SymbolCalculus.scale y^0 ≤ _; rw [Real.rpow_zero,mul_one])
  refine ⟨hc.mono (fun _ _ ↦ norm C (by dsimp [B]; linarith)), ?_,?_,fun i ↦ ?_,?_,fun i ↦ ?_,?_,fun i ↦ ?_⟩
  · exact (hw₀.add hu isOpen_ball hc).mono (fun y hy ↦ by
      have := mul_le_of_le_one_right hC εG
      dsimp [B]
      linarith)
  · refine ((Envelope.const (Q := ℝ × (ℝ × P)) (S := uSet d.S) (D := d.V₀) (m := k) (0:ℂ)).congr
      (fun z hz ↦ (vortex_jets_eq d.S d.co.τ z.1 z.2).1.symm)).mono (fun _ _ ↦ by simp)
  · refine (Envelope.ofSymbol (HZ i d.input d.good)).mono (fun y hy ↦ ?_)
    change Z i*1*SymbolCalculus.scale y^0 ≤ B
    rw [Real.rpow_zero,mul_one,mul_one]
    fin_cases i <;> dsimp [B] <;> linarith
  · refine (Envelope.ofSymbol (HU d.input d.good)).mono (fun y hy ↦ ?_)
    change U*(d.ε*d.G)*SymbolCalculus.scale y^0 ≤ B*d.G
    rw [Real.rpow_zero,mul_one]
    have H := mul_le_mul_of_nonneg_right (show U ≤ B by dsimp [B]; linarith) (zero_le_one.trans hG)
    have H' := mul_le_of_le_one_right hU d.hε
    nlinarith only [H,mul_le_mul_of_nonneg_right H' (zero_le_one.trans hG)]
  · refine (Envelope.ofSymbol (HX i d.input d.good)).mono (fun y hy ↦ ?_)
    change X i*(d.ε*d.G)*SymbolCalculus.scale y^0 ≤ _
    rw [Real.rpow_zero,mul_one]
    exact norm (X i) (by fin_cases i <;> dsimp [B] <;> linarith)
  · refine (Envelope.ofSymbol (HM d.input d.good)).mono (fun y hy ↦ ?_)
    change M*d.G*SymbolCalculus.scale y^0 ≤ _
    rw [Real.rpow_zero,mul_one]
    exact mul_le_mul_of_nonneg_right (by dsimp [B]; linarith) (zero_le_one.trans hG)
  · refine (Envelope.ofSymbol (HY i d.input d.good)).mono (fun y hy ↦ ?_)
    change Y i*(d.ε*d.G)*SymbolCalculus.scale y^0 ≤ _
    rw [Real.rpow_zero,mul_one]
    exact norm (Y i) (by fin_cases i <;> dsimp [B] <;> linarith)

theorem Data.core_spatial_size {B : ℝ} (hB : d.C ≤ B) (h : CoreJets d B) :
    Envelope k (uSet d.S) d.V₀ d.spatialCore
      (fun _ ↦ 256*(2:ℝ)^(3*k)*(1+B)^3*d.G^4*d.ε^2*d.A) := by
  have hε := d.scale.scales.2.1
  have hG := d.scale.scales.1
  have hb₀ : 0 ≤ B := zero_le_one.trans (d.hC.trans hB)
  have hu : UniqueDiffOn ℝ (uSet d.S) := uniqueDiffOn_univ.prod d.scale.unique
  have ha := (d.ajets.restrict isOpen_ball d.V₀_sub).mono (k' := k+1) (by omega) hε.le d.hA hB
  have hJ := (d.Jjets.restrict isOpen_ball d.V₀_sub).mono (k' := k+2) le_rfl hε.le d.hA hB
  have H := phase_scaled_jets hε hb₀ d.hA d.op.time.2 d.scale.unique isOpen_ball ha
  have ha₀ : Envelope k (uSet d.S) d.V₀ (d.jet (d.f d.a) .along) (fun _ ↦ B*d.A) := by
    convert H.along using 1
    funext y
    field_simp [hε.ne']
  have hg (i : Fin 2) : Envelope k (uSet d.S) d.V₀ (normalGap (d.jet (d.f d.a)) (.normal i))
      (fun y ↦ B*d.ε^2*d.A*SymbolCalculus.scale y) := by
    have H := Envelope.ofSymbol ((ha.normal_gap i).mono (show k ≤ k+1 by omega) le_rfl)
    exact (H.congr (g := normalGap (d.jet (d.f d.a)) (.normal i)) (fun _ _ ↦ rfl)).mono
      (fun y hy ↦ by rw [Real.rpow_one])
  have hz : IsSymbol (k+2) (d.ε^4*0*d.G) 2 (uSet d.S) d.V₀ (d.f d.H₂) := by
    apply Envelope.toSymbol
    have H := Envelope.const (Q := ℝ × (ℝ × P)) (S := uSet d.S) (D := d.V₀) (m := k+2) (0:ℂ)
    simpa only [mul_zero,zero_mul,norm_zero] using H.congr d.hzero.symm
  have hb := amplitude_symbols hε hG d.hA (A' := 0) le_rfl (d.hC.trans hB) d.scale.unique isOpen_ball d.op.time.2 hJ hz
  simp only [← d.b_eq,mul_zero,zero_mul,add_zero] at hb
  have hb₁ : Envelope k (uSet d.S) d.V₀ (d.jet (d.f d.b) .along) (fun _ ↦ B*d.ε*d.A) := by
    simpa only [ite_true,mul_assoc] using (hb.2.1 0).order (show k ≤ k+1 by omega)
  have hb₂ (i : Fin 2) : Envelope k (uSet d.S) d.V₀ (d.jet (d.f d.b) (.normal i)) (fun _ ↦ B*d.ε^2*d.A) := by
    simpa only [mul_assoc] using (hb.2.2.1 i).order (show k ≤ k+1 by omega)
  obtain ⟨ta,tb,tc,_,_⟩ := metric_envelopes (m := k) (by omega) d.op isOpen_ball d.V₀_sub
  exact core_spatial_tail d.scale.unique hε d.hε hG d.hA hb₀ (fun y hy ↦ d.scale_at (d.V₀_sub hy))
    h.W₀ h.W₁ ha₀ H.normal hg hb₁ hb₂ h.u₀ h.u₁ h.μ₀ h.μ₁ h.h ta tb tc

end GPFilament.WaveResidual
