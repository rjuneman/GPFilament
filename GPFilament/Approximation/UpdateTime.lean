/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.UpdateVortex
public import GPFilament.Approximation.UpdateExterior

/-! # The time term in the exterior phase and amplitude -/

@[expose] public noncomputable section

open Set Metric Function
open scoped ContDiff

namespace GPFilament.ProfileUpdate

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

open SymbolCalculus

variable {w : ℝ → ℝ} {a b : ℝ} {m : ℕ}

def timeTerm (w : ℝ → ℝ) : Field ℂ :=
  fun d v y ↦ Complex.I*d.T.σ*paramOp (uSet d.K) (0,d.T.τ) (psiFamily w d.φ) v y

def normalizedDefect (w : ℝ → ℝ) : Field ℂ := fun d ↦ psiFamily w (defect w d)

theorem outer_psi_smooth {f : Field ℂ} {A : Rate} {p : ℝ} {S : Input → Prop}
    (h : Estimate S m outer A p (fun d ↦ psiFamily w (f d))) (d : Input) (hd : S d) :
    Smooth d.K (outer d) (psiFamily w (f d)) := by
  obtain ⟨_,_,u⟩ := h
  exact (u d hd).smooth

theorem outer_original_smooth {f : Field ℂ} {A : Rate} {p : ℝ} {S : Input → Prop}
    (hw : IsVortexProfile w) (h : Estimate S m outer A p (fun d ↦ psiFamily w (f d)))
    (d : Input) (hd : S d) : Smooth d.K (outer d) (f d) := by
  have hW : Smooth d.K (outer d) (fun _ y ↦ Complex.I*GLSolvability.vortex w y) :=
    (contDiff_const.mul (hw.toGL.contDiff_vortex.comp contDiff_snd)).contDiffOn
  have H := hW.mul (outer_psi_smooth h d hd)
  refine H.congr (fun z hz ↦ ?_)
  change f d z.1 z.2 = Complex.I*GLSolvability.vortex w z.2*(f d z.1 z.2/(Complex.I*GLSolvability.vortex w z.2))
  have hn := GLSolvability.IsVortexProfile.vortex_ne_zero hw.toGL (show z.2 ≠ 0 from fun e ↦ by
    have H := hz.2.1
    norm_num [e] at H)
  exact (mul_div_cancel₀ _ (mul_ne_zero Complex.I_ne_zero hn)).symm

theorem outer_defect_eq (hw : IsVortexProfile w) (d : Input) (hd : StageGood w m a b d) :
    EqOn (uncurry (normalizedDefect w d)) (uncurry (normalizedTail w d + timeTerm w d))
      (uSet d.K ×ˢ outer d) := by
  intro z hz
  have hψ := outer_φ (w := w) (a := a) (b := b) (N := m+2) (m := m) (by omega)
  have hζ := outer_Ξ (w := w) (a := a) (b := b) (N := m+2) (m := m) (by omega)
  have hφ := outer_original_smooth hw hψ d hd
  have hΞ := outer_original_smooth hw hζ d hd
  have hs := outer_psi_smooth hψ d hd
  have houter (y : ℝ²) (hy : y ∈ outer d) : 2 ≤ ‖y‖ := by linarith [hy.1]
  have H := exterior_eq (T := d.T) hw d.scale.unique (outer_open d) houter (kappa_smooth outer_full d hd)
    hΞ hφ hz.1 hz.2
  have he := D_congr (outer_open d) (logFamily_outer houter d.K w d.φ) d.T.τ .time hz
  change D d.K d.T.τ .time (logFamily w d.φ) z.1 z.2 =
    D d.K d.T.τ .time ((fun _ _ ↦ Complex.I)*psiFamily w d.φ) z.1 z.2 at he
  have hi : Smooth d.K (outer d) (fun _ _ ↦ Complex.I) := contDiffOn_const
  rw [D_mul d.scale.unique (outer_open d) hi hs hz.1 hz.2 d.T.τ .time,
    D_const (K := d.K) d.T.τ .time Complex.I z.1 z.2, mul_zero,add_zero] at he
  change _ = Complex.I * D d.K d.T.τ .time (psiFamily w d.φ) z.1 z.2 at he
  change _ = Complex.I * paramDeriv d.K d.T.τ (psiFamily w d.φ) z.1 z.2 at he
  rw [time_eq_paramOp d.scale.unique (outer_open d) hs hz.1 hz.2 d.T.τ] at he
  rw [he] at H
  let W := GLSolvability.vortex w z.2
  have hW : W ≠ 0 := GLSolvability.IsVortexProfile.vortex_ne_zero hw.toGL (show z.2 ≠ 0 from fun e ↦ by
    have H := hz.2.1
    norm_num [e] at H)
  change remainder w d.T d.K d.κ d.Ξ d.φ z.1 z.2/(Complex.I*W) =
    exteriorTail w d.T d.K d.κ d.Ξ d.φ z.1 z.2/(Complex.I*W) + timeTerm w d z.1 z.2
  rw [H]
  change (_+Complex.I*(d.T.σ:ℂ)*(Complex.I*paramOp (uSet d.K) (0,d.T.τ) (psiFamily w d.φ) z.1 z.2)*W) /
    (Complex.I*W) = _+Complex.I*(d.T.σ:ℂ)*paramOp (uSet d.K) (0,d.T.τ) (psiFamily w d.φ) z.1 z.2
  rw [add_div,add_right_inj]
  apply (div_eq_iff (mul_ne_zero Complex.I_ne_zero hW)).mpr
  ring

private theorem estimate_time {A : Rate} {p : ℝ} {f : Field ℝ}
    (h : Estimate (StageGood w m a b) (m+1) outer A p f)
    (hA : ∀ d, StageGood w m a b d → 0 ≤ A d) :
    Estimate (StageGood w m a b) m outer A p (fun d ↦ paramOp (uSet d.K) (0,d.T.τ) (f d)) := by
  obtain ⟨C,hC,H⟩ := h
  refine ⟨C,hC,fun d hd ↦ ?_⟩
  let L : ((ℝ × d.P) →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (0,d.T.τ)
  have ht : ‖((0:ℝ),d.T.τ)‖ ≤ 1 := by simpa [Prod.norm_def] using good_tau d hd
  have hL : ‖L‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun B ↦
      (B.le_opNorm _).trans ((mul_le_of_le_one_right (norm_nonneg B) ht).trans_eq (one_mul _).symm)
  exact (SymbolCalculus.linear L d.unique (outer_open d) ((H d hd).fderiv_param d.unique (outer_open d))).mono
    le_rfl (mul_le_of_le_one_left (mul_nonneg hC (hA d hd)) hL)

private theorem paramOp_component (d : Input) {f : Family d.P} (L : ℂ →L[ℝ] ℝ)
    (hs : Smooth d.K (outer d) f) {z : (ℝ × d.P) × ℝ²} (hz : z ∈ uSet d.K ×ˢ outer d) :
    paramOp (uSet d.K) (0,d.T.τ) (fun v y ↦ L (f v y)) z.1 z.2 =
    L (paramOp (uSet d.K) (0,d.T.τ) f z.1 z.2) := by
  have h := ((smooth_section_right (f := f) hs hz.2).differentiableOn (by simp)) z.1 hz.1
  exact congrArg (fun B : (ℝ × d.P) →L[ℝ] ℝ ↦ B (0,d.T.τ))
    ((L.hasFDerivAt.comp_hasFDerivWithinAt z.1 h.hasFDerivWithinAt).fderivWithin (d.unique z.1 hz.1))

theorem outer_time_components :
    Estimate (StageGood w m a b) m outer (errorRate 6 amp) b (fun d v y ↦ (timeTerm w d v y).re) ∧
    Estimate (StageGood w m a b) m outer (errorRate 6 amp) a (fun d v y ↦ (timeTerm w d v y).im) := by
  have okA (d : Input) (_ : StageGood w m a b d) := okAmp d
  have hs := outer_φ (w := w) (a := a) (b := b) (m := m) (N := m+2) (by omega)
  have hσ := (good_sigma (w := w) (a := a) (b := b) (N := m+2) (m := m) outer_open).linear
    outer_open Complex.reCLM
  have hR := estimate_time (outer_φ_amp (w := w) (a := a) (b := b) (show m+1 ≤ m+2 by omega)) okA
  have hI := estimate_time (outer_φ_phase (w := w) (a := a) (b := b) (show m+1 ≤ m+2 by omega)) okA
  have lift {f : Field ℝ} {p : ℝ} (h : Estimate (StageGood w m a b) m outer
      (fun d ↦ d.ε*amp d) p f) : Estimate (StageGood w m a b) m outer (errorRate 6 amp) p f :=
    h.scale (c := 1) zero_le_one (fun d _ ↦ by
      simpa only [one_mul,mul_one,pow_zero] using errorRate_mono (by decide : 0 ≤ 6) d.nonneg_B d)
  refine ⟨(lift ((Estimate.mul_real outer_open hσ hR).reindex (fun _ _ ↦ rfl) (zero_add _)) |>.linear outer_open
    (-ContinuousLinearMap.id ℝ ℝ)).congr ?_,
    (lift ((Estimate.mul_real outer_open hσ hI).reindex (fun _ _ ↦ rfl) (zero_add _))).congr ?_⟩
  · intro d hd z hz
    change -(d.T.σ*paramOp (uSet d.K) (0,d.T.τ)
      (fun v y ↦ Complex.imCLM (psiFamily w d.φ v y)) z.1 z.2) = (timeTerm w d z.1 z.2).re
    rw [paramOp_component d Complex.imCLM (outer_psi_smooth hs d hd) hz]
    simp [timeTerm,Complex.mul_re,Complex.mul_im]
  · intro d hd z hz
    change d.T.σ*paramOp (uSet d.K) (0,d.T.τ)
      (fun v y ↦ Complex.reCLM (psiFamily w d.φ v y)) z.1 z.2 = (timeTerm w d z.1 z.2).im
    rw [paramOp_component d Complex.reCLM (outer_psi_smooth hs d hd) hz]
    simp [timeTerm,Complex.mul_re,Complex.mul_im]

end GPFilament.ProfileUpdate
