/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.UpdateVortex
public import GPFilament.Approximation.UpdateCore
public import GPFilament.Approximation.UpdateExteriorIdentity

/-! # The exterior bound with one gain in normal order -/

@[expose] public noncomputable section

open Set Metric Function
open scoped ContDiff InnerProductSpace

namespace GPFilament.ProfileUpdate

variable {w : ℝ → ℝ} {a b : ℝ} {m : ℕ}

private theorem lower_to_target {A : Rate} {p : ℝ} {f : Field ℂ}
    (h : Estimate (StageGood w m a b) m outer A p f) (hp : p ≤ max a b-1)
    (hA : ∀ d, StageGood w m a b d → 0 ≤ A d)
    (hBA : ∀ d, StageGood w m a b d → A d ≤ errorRate 6 amp d) :
    Estimate (StageGood w m a b) m outer (errorRate 6 amp) (max a b-1) f :=
  (h.order hp hA).scale (c := 1) zero_le_one (fun d hd ↦ by simpa only [one_mul] using hBA d hd)

private theorem ep_nonneg (d : Input) (k : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ d.ε*d.G^k*x := mul_nonneg (mul_nonneg d.eps_pos.le (pow_nonneg d.G_pos.le k)) hx

private theorem outer_exp_error :
    Estimate (StageGood w m a b) m outer (fun d ↦ small d*amp d) (max a b-1)
      (fun d v y ↦ (expError (exponent w d v y) (logCorrection w d v y) : ℂ)) := by
  let p := max a b
  let S := StageGood w m a b
  have okA (d : Input) (_ : S d) := okAmp d
  have okS (d : Input) (_ : S d) := okSmall d
  have unit {f : Field ℝ} (h : Estimate S m outer small (-1) f) : Estimate S m outer uniform 0 f :=
    (h.order (by norm_num) okS).scale (c := 1) zero_le_one
      (fun d _ ↦ by simpa only [one_mul] using d.scale.scales.2.2.1)
  have hu := exponent_re_outer (w := w) (a := a) (b := b) (show m ≤ m+2 by omega)
  have hl := log_outer_re w (outer_φ_amp_small (w := w) (a := a) (b := b) (show m ≤ m+2 by omega))
  have hlB := (log_outer_re w (outer_φ_amp (w := w) (a := a) (b := b) (show m ≤ m+2 by omega))).order
    (q := p) (le_max_right _ _) okA
  have hE := Estimate.smoothMap outer_open (fun x : ℝ ↦ Real.exp (2*x)) (by fun_prop) (unit hu)
  have hE₁ := Estimate.real_factor outer_open hu (r := 2) (by norm_num) okS (fun d _ ↦ d.scale.scales.2.2.1)
  let L : ℝ →L[ℝ] ℝ := (2:ℝ) • ContinuousLinearMap.id ℝ ℝ
  have hls := hl.linear outer_open L
  have hlb := hlB.linear outer_open L
  have hR := Estimate.smoothMap outer_open expTwo expTwo_smooth (unit hls)
  have hQ := Estimate.mul_real outer_open (Estimate.mul_real outer_open hls hlb) hR
  have hD := (Estimate.mul_real outer_open hE hQ).reindex
    (B := fun d ↦ small d*amp d) (fun _ _ ↦ by simp only [mul_one,one_mul])
    (show (0:ℝ)+(-1+p+0)=p-1 by ring)
  have hL := (Estimate.mul_real outer_open hE₁ hlb).reindex (fun _ _ ↦ rfl)
    (show (-1:ℝ)+p=p-1 by ring)
  refine ((hL.add outer_open hD).linear outer_open Complex.ofRealCLM).congr (fun d _ z _ ↦ ?_)
  let u := (exponent w d z.1 z.2).re
  let l := (logCorrection w d z.1 z.2).re
  change (((Real.exp (2*u)-1)*(2*l) + Real.exp (2*u)*((2*l*(2*l))*expTwo (2*l)) : ℝ) : ℂ) =
    (expError (exponent w d z.1 z.2) (logCorrection w d z.1 z.2) : ℂ)
  congr 1
  rw [← pow_two,expTwo_mul]
  change _ = Real.exp (2*u)*(Real.exp (2*l)-1)-2*l
  ring

private theorem outer_background_gamma (hw : IsVortexProfile w) :
    Estimate (StageGood w m a b) m outer (errorRate 6 amp) (max a b-1)
      (fun d ↦ symGamma d.T d.K (exponent w d) (logCorrection w d)) := by
  have hμ := log_outer w (outer_Ξ (w := w) (a := a) (b := b) (show m+1 ≤ m+2 by omega))
  have hl := log_outer w (outer_φ (w := w) (a := a) (b := b) (show m+1 ≤ m+2 by omega))
  have jμ := exponent_jet hw outer_open outer_full (show m ≤ m+2 by omega) hμ
  have jl := jet_order outer_open hl (fun d _ ↦ okAmp d)
  have jμn (i : Fin 2) : Estimate (StageGood w m a b) m outer small (1-1) (J (.normal i) (exponent w)) := by
    have H := Estimate.add outer_open
      (kappa_normal (w := w) (a := a) (b := b) outer_open outer_full (show m ≤ m+2 by omega) i)
      ((jet_order outer_open hμ (fun d _ ↦ okSmall d) (.normal i)).order (q := 0)
        (by simp [Direction.normalCount]) (fun d _ ↦ okSmall d))
    refine (H.reindex (fun _ _ ↦ rfl) (show (0:ℝ)=1-1 by norm_num)).congr (fun d hd z hz ↦ ?_)
    obtain ⟨_,_,u⟩ := hμ
    exact (D_add d.scale.unique (outer_open d) (kappa_smooth outer_full d hd) (u d hd).smooth
      hz.1 hz.2 d.T.τ _).symm
  have jln (i : Fin 2) := (jl (.normal i)).reindex (fun _ _ ↦ rfl)
    (show max a b-(Direction.normal i).normalCount = max a b-1 by simp [Direction.normalCount])
  have hF := flatGamma_bound outer_open (fun d _ ↦ okSmall d) (fun d _ ↦ okAmp d) jμn jln
  have hF' := flatGamma_bound outer_open (fun d _ ↦ okAmp d) (fun d _ ↦ okSmall d) jln jμn
  have hE := gammaError_bound outer_open outer_full (show m ≤ m+2 by omega)
    (fun d _ ↦ okG2 d) (fun d _ ↦ okAmp d) jμ jl
  have hE' := gammaError_bound outer_open outer_full (show m ≤ m+2 by omega)
    (fun d _ ↦ okAmp d) (fun d _ ↦ okG2 d) jl jμ
  exact sym_of_gamma outer_open
    (gamma_with_flat outer_open
      (lower_to_target hF (by linarith) (fun d _ ↦ mul_nonneg (okSmall d) (okAmp d))
        (fun d _ ↦ small_le_error d d.nonneg_B))
      (lower_to_target hE (by linarith) (fun d _ ↦ mul_nonneg (ep_nonneg d 2 (okG2 d)) (okAmp d))
        (fun d _ ↦ (show d.ε*d.G^2*bgG2 d*amp d = errorRate 4 amp d by dsimp [errorRate,bgG2]; ring).le.trans
          (errorRate_mono (by decide : 4 ≤ 6) d.nonneg_B d))))
    (gamma_with_flat outer_open
      (lower_to_target hF' (by linarith) (fun d _ ↦ mul_nonneg (okAmp d) (okSmall d))
        (fun d _ ↦ (mul_comm _ _).le.trans (small_le_error d d.nonneg_B)))
      (lower_to_target hE' (by linarith) (fun d _ ↦ mul_nonneg (ep_nonneg d 2 (okAmp d)) (okG2 d))
        (fun d _ ↦ (show d.ε*d.G^2*amp d*bgG2 d = errorRate 4 amp d by dsimp [errorRate,bgG2]; ring).le.trans
          (errorRate_mono (by decide : 4 ≤ 6) d.nonneg_B d))))

private theorem outer_tail_bound (hw : IsVortexProfile w) :
    Estimate (StageGood w m a b) m outer (errorRate 6 amp) (max a b-1)
      (fun d ↦ exteriorTail w d.T d.K d.κ d.Ξ d.φ) := by
  let S := StageGood w m a b
  have okA (d : Input) (_ : S d) := okAmp d
  have okS (d : Input) (_ : S d) := okSmall d
  have okU (d : Input) (_ : S d) : 0 ≤ (1:ℝ) := zero_le_one
  have hW := outerW_bound (S := S) (m := m+1) hw
  have hW' := hW.mono (Nat.le_succ m) le_rfl okU (fun _ _ ↦ le_rfl)
  have hl := log_outer w (outer_φ (w := w) (a := a) (b := b) (m := m+2) (N := m+2) le_rfl)
  have hls := log_outer w (outer_φ_small (w := w) (a := a) (b := b) (show m+1 ≤ m+2 by omega))
  have jl := jet_order outer_open (hl.mono (show m+1 ≤ m+2 by omega) le_rfl okA (fun _ _ ↦ le_rfl)) okA
  have jls := jet_order outer_open hls okS
  have h₁ := lower_to_target (gamma_sym_error_bound outer_open outer_full (show m ≤ m+2 by omega)
    okA okU jl (jet_order outer_open hW okU)) (by linarith)
    (fun d _ ↦ mul_nonneg (ep_nonneg d 2 d.nonneg_B) (zero_le_one))
    (fun d _ ↦ by simpa only [uniform,mul_one] using errorRate_mono (by decide : 2 ≤ 6) d.nonneg_B d)
  have h₂ := lower_to_target (noTime_for outer_open outer_full (show m ≤ m+2 by omega) okA hl)
    le_rfl (fun d _ ↦ ep_nonneg d 2 d.nonneg_B)
    (fun d _ ↦ errorRate_mono (by decide : 2 ≤ 6) d.nonneg_B d)
  have h₃ := outer_background_gamma (m := m) (a := a) (b := b) hw
  have jln (i : Fin 2) := (jl (.normal i)).reindex (fun _ _ ↦ rfl)
    (show max a b-(Direction.normal i).normalCount = max a b-1 by simp [Direction.normalCount])
  have jlsn (i : Fin 2) := (jls (.normal i)).reindex (fun _ _ ↦ rfl)
    (show (0:ℝ)-(Direction.normal i).normalCount = 0-1 by simp [Direction.normalCount])
  have h₄a := flatGamma_bound outer_open okS okA jlsn jln
  have h₄b := gammaError_bound outer_open outer_full (show m ≤ m+2 by omega) okS okA jls jl
  have h₄ := gamma_with_flat outer_open
    (lower_to_target h₄a (by linarith) (fun d _ ↦ mul_nonneg (okSmall d) (d.nonneg_B))
      (fun d _ ↦ small_le_error d d.nonneg_B))
    (lower_to_target h₄b (by linarith) (fun d _ ↦ mul_nonneg (ep_nonneg d 2 (okSmall d)) (d.nonneg_B))
      (fun d _ ↦ (show d.ε*d.G^2*small d*amp d = small d*(d.ε*d.G^2*d.B) by dsimp [amp]; ring).le.trans
        ((mul_le_of_le_one_left (ep_nonneg d 2 d.nonneg_B) d.scale.scales.2.2.1).trans
          (errorRate_mono (by decide : 2 ≤ 6) d.nonneg_B d))))
  have hL := ((Estimate.mul outer_open ((h₂.add outer_open h₃).add outer_open h₄) hW').reindex
    (fun _ _ ↦ mul_one _) (add_zero _))
  have hW₂ := (Estimate.bilinear outer_open (innerSL ℝ (E := ℂ)) hW' hW').reindex
    (fun _ _ ↦ mul_one _) (zero_add _)
  have hW₂' := (hW₂.linear outer_open Complex.ofRealCLM).congr
    (g := fun _ v y ↦ ((‖vortexFamily w v y‖^2 : ℝ) : ℂ))
    (fun _ _ z _ ↦ congrArg Complex.ofReal (real_inner_self_eq_norm_sq (vortexFamily w z.1 z.2)))
  have hC := (Estimate.mul outer_open hW₂' hW').reindex (fun _ _ ↦ mul_one _) (zero_add _)
  have h₅ := lower_to_target (outer_exp_error (w := w) (a := a) (b := b) (m := m)) le_rfl
    (fun d _ ↦ mul_nonneg (okSmall d) (d.nonneg_B)) (fun d _ ↦ small_le_error d d.nonneg_B)
  have hR := (Estimate.mul outer_open h₅ hC).reindex (fun _ _ ↦ mul_one _) (add_zero _)
  exact ((h₁.add outer_open hL).add outer_open (hR.scalar outer_open (-1))).congr
    (fun d _ z _ ↦ by simp [uncurry,exteriorTail,expError,cubic,logCorrection,exponent,logBackground,sub_eq_add_neg])

def normalizedTail (w : ℝ → ℝ) : Field ℂ :=
  fun d v y ↦ GLSolvability.psi w (exteriorTail w d.T d.K d.κ d.Ξ d.φ v) y

theorem outer_normalized_tail (hw : IsVortexProfile w) :
    Estimate (StageGood w m a b) m outer (errorRate 6 amp) (max a b-1) (normalizedTail w) := by
  have hW := (outerWinv_bound (S := StageGood w m a b) (m := m) hw).scalar outer_open (-Complex.I)
  have H := (Estimate.mul outer_open (outer_tail_bound (a := a) (b := b) hw) hW).reindex
    (fun _ _ ↦ mul_one _) (add_zero _)
  refine H.congr (fun d _ z _ ↦ ?_)
  change exteriorTail w d.T d.K d.κ d.Ξ d.φ z.1 z.2 * (-Complex.I*(GLSolvability.vortex w z.2)⁻¹) =
    exteriorTail w d.T d.K d.κ d.Ξ d.φ z.1 z.2 / (Complex.I*GLSolvability.vortex w z.2)
  rw [div_eq_mul_inv,mul_inv,show (Complex.I : ℂ)⁻¹ = -Complex.I from RCLike.inv_I]

end GPFilament.ProfileUpdate
