/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.UpdateVortex
public import GPFilament.Approximation.UpdateJetBounds
public import GPFilament.Approximation.UpdateNonlinear

/-! # The bound for the unnormalized increment in the core -/

@[expose] public noncomputable section

open Set Metric Function
open scoped ContDiff

namespace GPFilament.ProfileUpdate

variable {w : ℝ → ℝ} {a b : ℝ} {m : ℕ}

abbrev StageGood (w : ℝ → ℝ) (m : ℕ) (a b : ℝ) := Good w (m+2) a b

def defect (w : ℝ → ℝ) : Field ℂ := fun d ↦ remainder w d.T d.K d.κ d.Ξ d.φ

private theorem toRate {S : Input → Prop} {V : Region} {A : Rate} {p : ℝ} {f : Field ℂ}
    (h : Estimate S m V A p f) (hr : ∀ d, S d → A d ≤ errorRate 6 amp d) :
    Estimate S m V (errorRate 6 amp) p f :=
  h.scale (c := 1) zero_le_one (fun d hd ↦ by simpa only [one_mul] using hr d hd)

private theorem flatCore {S : Input → Prop} {A : Rate} {p : ℝ} {f : Field ℂ}
    (h : Estimate S m core A p f) (hp : p ≤ 0) (hA : ∀ d, S d → 0 ≤ A d) :
    CoreBound S m A f := h.order hp hA

private theorem error_nonneg (d : Input) (k : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ d.ε*d.G^k*x := mul_nonneg (mul_nonneg d.eps_pos.le (pow_nonneg d.G_pos.le k)) hx

private theorem small_error (d : Input) (k : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    small d * (d.ε*d.G^k*x) ≤ d.ε*d.G^k*x :=
  mul_le_of_le_one_left (error_nonneg d k hx) d.scale.scales.2.2.1

private theorem gamma_core_generic {A B : Rate} {f g : Field ℂ}
    (hA : ∀ d, StageGood w m a b d → 0 ≤ A d)
    (hB : ∀ d, StageGood w m a b d → 0 ≤ B d)
    (hf : CoreBound (StageGood w m a b) (m+1) A f)
    (hg : CoreBound (StageGood w m a b) (m+1) B g)
    (h₁ : ∀ d, StageGood w m a b d → A d*B d ≤ errorRate 6 amp d)
    (h₂ : ∀ d, StageGood w m a b d → d.ε*d.G^2*A d*B d ≤ errorRate 6 amp d) :
    CoreBound (StageGood w m a b) m (errorRate 6 amp) (fun d ↦ gamma d.T d.K (f d) (g d)) := by
  have jf := jet_order core_open hf hA
  have jg := jet_order core_open hg hB
  have jf' (i : Fin 2) := (jf (.normal i)).reindex (fun _ _ ↦ rfl)
    (show (0:ℝ)-(Direction.normal i).normalCount = 0-1 by simp [Direction.normalCount])
  have jg' (i : Fin 2) := (jg (.normal i)).reindex (fun _ _ ↦ rfl)
    (show (0:ℝ)-(Direction.normal i).normalCount = 0-1 by simp [Direction.normalCount])
  have H := flatGamma_bound core_open hA hB jf' jg'
  have H' := gammaError_bound core_open core_full (show m ≤ m+2 by omega) hA hB jf jg
  exact gamma_with_flat core_open
    (toRate (flatCore H (by norm_num) (fun d hd ↦ mul_nonneg (hA d hd) (hB d hd))) h₁)
    (toRate (flatCore H' (by norm_num) (fun d hd ↦ mul_nonneg (error_nonneg d 2 (hA d hd)) (hB d hd))) h₂)

private theorem gamma_core_bg {A : Rate} {f : Field ℂ}
    (hw : IsVortexProfile w) (hA : ∀ d, StageGood w m a b d → 0 ≤ A d)
    (hf : CoreBound (StageGood w m a b) (m+1) A f)
    (h₁ : ∀ d, StageGood w m a b d → small d*A d ≤ errorRate 6 A d) :
    CoreBound (StageGood w m a b) m (errorRate 6 A)
      (fun d ↦ symGamma d.T d.K (exponent w d) (f d)) := by
  have hL := logPart_bound hw (core_hyp_Ξ (w := w) (a := a) (b := b) (m := m+1) (N := m+2) (by omega))
  have jμ := exponent_jet hw core_open core_full (show m ≤ m+2 by omega) hL
  have jμn := exponent_normal_core (w := w) (a := a) (b := b) hw (show m+1 ≤ m+2 by omega)
  have jf := jet_order core_open hf hA
  have jfn (i : Fin 2) := (jf (.normal i)).order (q := (1:ℝ)-1)
    (by simp [Direction.normalCount]) hA
  have jμn' (i : Fin 2) := (jμn i).reindex (fun _ _ ↦ rfl) (show (0:ℝ)=1-1 by norm_num)
  have hFlat := flatGamma_bound core_open (fun d _ ↦ okSmall d) hA jμn' jfn
  have hFlat' := flatGamma_bound core_open hA (fun d _ ↦ okSmall d) jfn jμn'
  have hE := gammaError_bound core_open core_full (show m ≤ m+2 by omega)
    (fun d _ ↦ okG2 d) hA jμ jf
  have hE' := gammaError_bound core_open core_full (show m ≤ m+2 by omega)
    hA (fun d _ ↦ okG2 d) jf jμ
  have reduce {f : Field ℂ} {B : Rate} {p : ℝ}
      (h : Estimate (StageGood w m a b) m core B p f) (hp : p ≤ 0)
      (hB : ∀ d, StageGood w m a b d → 0 ≤ B d)
      (hBA : ∀ d, StageGood w m a b d → B d ≤ errorRate 6 A d) :
      CoreBound (StageGood w m a b) m (errorRate 6 A) f :=
    (h.order hp hB).scale (c := 1) zero_le_one (fun d hd ↦ by simpa only [one_mul] using hBA d hd)
  have E (d : Input) (hd : StageGood w m a b d) := errorRate_mono (by decide : 4 ≤ 6) (hA d hd) d
  exact sym_of_gamma core_open
    (gamma_with_flat core_open
      (reduce hFlat (by norm_num) (fun d hd ↦ mul_nonneg (okSmall d) (hA d hd)) h₁)
      (reduce hE (by norm_num) (fun d hd ↦ mul_nonneg (error_nonneg d 2 (okG2 d)) (hA d hd))
        (fun d hd ↦ (show d.ε*d.G^2*bgG2 d*A d = errorRate 4 A d by dsimp [errorRate,bgG2]; ring).le.trans (E d hd))))
    (gamma_with_flat core_open
      (reduce hFlat' (by norm_num) (fun d hd ↦ mul_nonneg (hA d hd) (okSmall d))
        (fun d hd ↦ (mul_comm _ _).le.trans (h₁ d hd)))
      (reduce hE' (by norm_num) (fun d hd ↦ mul_nonneg (error_nonneg d 2 (hA d hd)) (okG2 d))
        (fun d hd ↦ (show d.ε*d.G^2*A d*bgG2 d = errorRate 4 A d by dsimp [errorRate,bgG2]; ring).le.trans (E d hd))))

private theorem core_backgroundOp (hw : IsVortexProfile w) :
    CoreBound (StageGood w m a b) m (errorRate 6 uniform)
      (fun d v y ↦ op d.T d.K (exponent w d) v y + gamma d.T d.K (exponent w d) (exponent w d) v y) := by
  have hn := exponent_normal_core (a := a) (b := b) hw (show m+1+1 ≤ m+2 by omega)
  have hn' := exponent_normal_core (a := a) (b := b) hw (show m+1 ≤ m+2 by omega)
  have hj := exponent_jet hw core_open core_full (show m+1 ≤ m+2 by omega)
    (logPart_bound hw (core_hyp_Ξ (w := w) (a := a) (b := b) (m := m+2) (N := m+2) le_rfl))
  have hj' (i : Direction) := (hj i).mono (Nat.le_succ m) le_rfl (fun d _ ↦ okG2 d) (fun _ _ ↦ le_rfl)
  have reduce {f : Field ℂ} {B : Rate} {p : ℝ}
      (h : Estimate (StageGood w m a b) m core B p f) (hp : p ≤ 0)
      (hB : ∀ d, StageGood w m a b d → 0 ≤ B d)
      (hBA : ∀ d, StageGood w m a b d → B d ≤ errorRate 6 uniform d) :
      CoreBound (StageGood w m a b) m (errorRate 6 uniform) f :=
    (h.order hp hB).scale (c := 1) zero_le_one (fun d hd ↦ by simpa only [one_mul] using hBA d hd)
  have h₁ := reduce (flat_normal_op core_open (fun d _ ↦ okSmall d) hn) (by norm_num)
    (fun d _ ↦ okSmall d) (fun d _ ↦ by simpa only [mul_one] using small_le_error d zero_le_one)
  have h₂ := reduce (noTime_of_jet core_open core_full (show m ≤ m+2 by omega) (fun d _ ↦ okG2 d) hj)
    (by norm_num) (fun d _ ↦ error_nonneg d 2 (okG2 d))
    (fun d _ ↦ (show errorRate 2 bgG2 d = errorRate 4 uniform d by dsimp [errorRate,bgG2,uniform]; ring).le.trans
      (errorRate_mono (by decide : 4 ≤ 6) zero_le_one d))
  have h₃ := reduce (timeOp_bound core_open (hj' .time)) (by simp [Direction.normalCount])
    (fun d _ ↦ mul_nonneg d.eps_pos.le (okG2 d))
    (fun d _ ↦ by simpa only [mul_one] using errorRate_mono (by decide : 2 ≤ 6) zero_le_one d)
  have hn'' (i : Fin 2) := (hn' i).reindex (fun _ _ ↦ rfl) (show (0:ℝ)=1-1 by norm_num)
  have h₄ := reduce (flatGamma_bound core_open (fun d _ ↦ okSmall d) (fun d _ ↦ okSmall d) hn'' hn'')
    (by norm_num) (fun d _ ↦ mul_nonneg (okSmall d) (okSmall d))
    (fun d _ ↦ (mul_le_of_le_one_left (okSmall d) d.scale.scales.2.2.1).trans
      (by simpa only [mul_one] using small_le_error d zero_le_one))
  have h₅ := reduce (gammaError_bound core_open core_full (show m ≤ m+2 by omega)
    (fun d _ ↦ okG2 d) (fun d _ ↦ okG2 d) hj' hj') (by norm_num)
    (fun d _ ↦ mul_nonneg (error_nonneg d 2 (okG2 d)) (okG2 d))
    (fun d _ ↦ by dsimp [bgG2,errorRate,uniform]; ring_nf; rfl)
  exact (CoreBound.add (CoreBound.add (CoreBound.add h₁ h₂) h₃) (gamma_with_flat core_open h₄ h₅)).congr
    (fun d _ z _ ↦ by
      change ((op flat d.K (exponent w d) z.1 z.2 + nonTimeOp d.T d.K (exponent w d) z.1 z.2) + _) + _ = _
      have h := opError_formula d.T d.K (exponent w d) z.1 z.2
      simp only [uncurry,J]
      simp only [opError,Pi.sub_apply] at h
      linear_combination -h)

theorem core_defect (hw : IsVortexProfile w) :
    CoreBound (StageGood w m a b) m (errorRate 6 amp) (defect w) := by
  have hφ := core_hyp_φ (w := w) (a := a) (b := b) (N := m+2) le_rfl
  have hφs := core_hyp_φ_small (w := w) (a := a) (b := b) (N := m+2) le_rfl
  have hΞ := core_hyp_Ξ (w := w) (a := a) (b := b) (N := m+2) le_rfl
  have hk := cutPart_bound hφ
  have hks := cutPart_bound hφs
  have hk₀ := cutPart_bound hΞ
  have hl := logPart_bound hw hφ
  have hls := logPart_bound hw hφs
  have hW := coreW_bound (S := StageGood w m a b) (m := m+2) hw
  have okA (d : Input) (_ : StageGood w m a b d) := okAmp d
  have okS (d : Input) (_ : StageGood w m a b d) := okSmall d
  have okU (d : Input) (_ : StageGood w m a b d) : 0 ≤ (1:ℝ) := zero_le_one
  have down {A : Rate} {f : Field ℂ} (h : CoreBound (StageGood w m a b) (m+2) A f)
      (hA : ∀ d, StageGood w m a b d → 0 ≤ A d) : CoreBound (StageGood w m a b) m A f :=
    h.mono (by omega) le_rfl hA (fun _ _ ↦ le_rfl)
  have down' {A : Rate} {f : Field ℂ} (h : CoreBound (StageGood w m a b) (m+2) A f)
      (hA : ∀ d, StageGood w m a b d → 0 ≤ A d) : CoreBound (StageGood w m a b) (m+1) A f :=
    h.mono (by omega) le_rfl hA (fun _ _ ↦ le_rfl)
  have hsum := CoreBound.add hk₀ hks
  have h₁ := toRate (opError_for_core (by omega) okA hk)
    (fun d _ ↦ errorRate_mono (by decide : 2 ≤ 6) (d.nonneg_B) d)
  have h₂ := gamma_core_bg hw okA (down' hk okA) (fun d _ ↦ small_le_error d d.nonneg_B)
  have h₃' := gamma_sym_error_bound core_open core_full (show m ≤ m+2 by omega) okA okU
    (jet_order core_open (down' hl okA) okA) (jet_order core_open (down' hW okU) okU)
  have h₃ := toRate (flatCore h₃' (by norm_num) (fun d _ ↦ by
    simpa only [uniform,mul_one] using error_nonneg d 2 d.nonneg_B))
    (fun d _ ↦ by simpa only [uniform,mul_one] using errorRate_mono (by decide : 2 ≤ 6) d.nonneg_B d)
  have hMix {f g : Field ℂ}
      (hf : CoreBound (StageGood w m a b) (m+1) amp f)
      (hg : CoreBound (StageGood w m a b) (m+1) small g) :
      CoreBound (StageGood w m a b) m (errorRate 6 amp)
        (fun d ↦ symGamma d.T d.K (f d) (g d)) := by
    apply sym_of_gamma core_open
    · exact gamma_core_generic okA okS hf hg
        (fun d _ ↦ (mul_comm _ _).le.trans (small_le_error d d.nonneg_B))
        (fun d _ ↦ (mul_comm _ _).le.trans
          ((small_error d 2 d.nonneg_B).trans (errorRate_mono (by decide : 2 ≤ 6) d.nonneg_B d)))
    · exact gamma_core_generic okS okA hg hf (fun d _ ↦ small_le_error d d.nonneg_B)
        (fun d _ ↦ (show d.ε*d.G^2*small d*amp d = small d*(d.ε*d.G^2*amp d) by ring).le.trans
          ((small_error d 2 d.nonneg_B).trans (errorRate_mono (by decide : 2 ≤ 6) d.nonneg_B d)))
  have h₄ := hMix (down' hl okA) (down' hsum okS)
  have h₅ := (CoreBound.mul (core_backgroundOp (m := m) (a := a) (b := b) hw) (down hk okA)).reindex
    (B := errorRate 6 amp) (fun d _ ↦ by simp [errorRate,uniform]) rfl
  have h₆ := CoreBound.prod_one (CoreBound.mul
    (toRate (opError_for_core (by omega) okA hl)
      (fun d _ ↦ errorRate_mono (by decide : 2 ≤ 6) d.nonneg_B d)) (down hW okU))
  have h₇a := CoreBound.mul (flatCore (flatOp_for core_open okA hl) (by norm_num) okA) (down hsum okS)
  have h₇b := CoreBound.mul (opError_for_core (by omega) okA hl) (down hsum okS)
  have h₇ := (CoreBound.add
    (toRate h₇a (fun d _ ↦ (mul_comm _ _).le.trans (small_le_error d d.nonneg_B)))
    (toRate h₇b (fun d _ ↦ (mul_comm _ _).le.trans
      ((small_error d 2 d.nonneg_B).trans (errorRate_mono (by decide : 2 ≤ 6) d.nonneg_B d))))).congr
    (g := fun d v y ↦ op d.T d.K (logCorrection w d) v y * (cutPart d.Ξ v y + cutPart d.φ v y))
    (fun d _ z _ ↦ by
      change op flat d.K (logCorrection w d) z.1 z.2 * _ + opError d.T d.K (logCorrection w d) z.1 z.2 * _ = _
      simp only [uncurry,opError,Pi.sub_apply]
      ring)
  have h₈a := gamma_core_bg hw okA (down' hl okA) (fun d _ ↦ small_le_error d d.nonneg_B)
  have h₈b := gamma_core_generic okA okS (down' hl okA) (down' hls okS)
    (fun d _ ↦ (mul_comm _ _).le.trans (small_le_error d d.nonneg_B))
    (fun d _ ↦ (mul_comm _ _).le.trans
      ((small_error d 2 d.nonneg_B).trans (errorRate_mono (by decide : 2 ≤ 6) d.nonneg_B d)))
  have hTotal := CoreBound.add (CoreBound.add (down hW okU) (down hk₀ okS).unit_of_small)
    (down hks okS).unit_of_small
  have h₈ := CoreBound.prod_one (CoreBound.mul (CoreBound.add h₈a h₈b) hTotal)
  have h₉ := toRate (CoreBound.potentialRemainder (down hW okU) (down hk₀ okS) (down hks okS) (down hk okA)
    (exponent_re_core hw (by omega)) (down hls okS) (down hl okA))
    (fun d _ ↦ small_le_error d d.nonneg_B)
  have H := CoreBound.add (CoreBound.add (CoreBound.add (CoreBound.add
    (CoreBound.add (CoreBound.add (CoreBound.add (CoreBound.add h₁ h₂) h₃) h₄) h₅) h₆) h₇) h₈) h₉
  refine H.congr (fun d hd z hz ↦ ?_)
  obtain ⟨_,_,uΞ⟩ := hΞ
  obtain ⟨_,_,uφ⟩ := hφ
  exact (remainder_eq hw d.scale.unique (core_open d) (kappa_smooth core_full d hd)
    (uΞ d hd).smooth (uφ d hd).smooth hz.1 hz.2).symm

end GPFilament.ProfileUpdate
