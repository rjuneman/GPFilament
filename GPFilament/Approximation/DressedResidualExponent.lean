/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.DressedResidualBounds
import GPFilament.Approximation.UpdateJetBounds

/-! # Residual change under multiplication by the outer exponential -/

@[expose] public noncomputable section

open Set Metric Function
open scoped ContDiff InnerProductSpace

namespace GPFilament.DressedResidual

open ProfileUpdate SymbolCalculus

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "Fields" => ProfileUpdate.Field

def baseField (w : ℝ → ℝ) : Fields ℂ := fun d ↦ vortexFamily w + cutPart d.Ξ
def timeField : Fields ℂ := fun d v y ↦ Complex.I * d.T.σ * J .time added d v y

def spatial (w : ℝ → ℝ) : Fields ℂ := fun d v y ↦
  (op flat d.K d.φ v y + nonTimeOp d.T d.K d.φ v y + gamma d.T d.K d.φ d.φ v y +
    symGamma d.T d.K d.φ (exponent w d) v y) * baseField w d v y +
    symGamma d.T d.K d.φ (baseField w d) v y

def potentialChange (w : ℝ → ℝ) : Fields ℂ := fun d v y ↦
  -(Real.exp (2*(exponent w d v y).re) * (Real.exp (2*(d.φ v y).re)-1) *
    ‖baseField w d v y‖^2 : ℝ) * baseField w d v y

def changeExponent (w : ℝ → ℝ) : Fields ℂ := fun d v y ↦
  stageResidual w d.T d.K (d.κ+d.φ) d.Ξ v y - stageResidual w d.T d.K d.κ d.Ξ v y

theorem eq_change {w : ℝ → ℝ} (hw : IsVortexProfile w) {N : ℕ} (d : Input)
    (hd : Valid w N d) {v : ℝ × d.P} {y : ℝ²} (hv : v ∈ uSet d.K) (hy : y ∈ full d) :
    changeExponent w d v y = spatial w d v y + timeField d v y * baseField w d v y +
      potentialChange w d v y := by
  have hK := d.scale.unique
  have hV := full_open d
  have hκ : Smooth d.K (full d) d.κ := hd.good.2.1.smooth
  have hΞ : Smooth d.K (full d) d.Ξ := by
    -- The core and the punctured exterior give smoothness on their union.
    intro z hz
    by_cases hz₅ : ‖z.2‖ < 5
    · have h := hd.good.2.1.correction.core.smooth z ⟨hz.1,mem_ball_zero_iff.mpr hz₅⟩
      exact h.congr_set (prod_eventuallyEq isOpen_ball (core_full d) z.1 (mem_ball_zero_iff.mpr hz₅))
    · have hVo : IsOpen (outer d) := outer_open d
      have hzo : z.2 ∈ outer d := ⟨by linarith [le_of_not_gt hz₅],mem_ball_zero_iff.mp hz.2⟩
      have hs := (hd.good.2.1.correction.phase.smooth.prodMk hd.good.2.1.correction.amplitude.smooth).mono
        (prod_mono_right (show outer d ⊆ {y | 1 < ‖y‖ ∧ ‖y‖ < d.R} from fun y hy ↦ ⟨by linarith [hy.1],hy.2⟩))
      let F (z : (ℝ × d.P) × ℝ²) : ℂ :=
        GLSolvability.psi w (d.Ξ z.1) z.2
      have hF : ContDiffOn ℝ ∞ F (uSet d.K ×ˢ outer d) := by
        exact (Complex.equivRealProdCLM.symm.contDiff.comp_contDiffOn hs)
      have hW : ContDiffOn ℝ ∞ (fun z : (ℝ × d.P) × ℝ² ↦ Complex.I * GLSolvability.vortex w z.2)
          (uSet d.K ×ˢ outer d) :=
        contDiffOn_const.mul (hw.toGL.contDiff_vortex.comp contDiff_snd).contDiffOn
      have H := (hF.mul hW).congr (fun q hq ↦ by
        change d.Ξ q.1 q.2 = F q * (Complex.I * GLSolvability.vortex w q.2)
        change _ = (d.Ξ q.1 q.2 / _) * _
        rw [div_mul_cancel₀ _ (mul_ne_zero Complex.I_ne_zero
          (hw.toGL.vortex_ne_zero (norm_ne_zero_iff.mp (by linarith [hq.2.1] : ‖q.2‖ ≠ 0))))])
      exact (H z ⟨hz.1,hzo⟩).congr_set (prod_eventuallyEq hVo (outer_full d) z.1 hzo)
  have he : Smooth d.K (full d) (exponent w d) := hκ.add (logFamily_smooth hw hV hΞ)
  have hh : Smooth d.K (full d) (baseField w d) :=
    ((hw.toGL.contDiff_vortex.comp contDiff_snd).contDiffOn).add (cutPart_smooth hΞ)
  change stageResidual w d.T d.K _ _ _ _ - stageResidual w d.T d.K _ _ _ _ = _
  have hκφ : Smooth d.K (full d) (d.κ+d.φ) := hκ.add hd.smooth
  rw [stageResidual_eq hw hK hV hκφ hΞ hv hy,stageResidual_eq hw hK hV hκ hΞ hv hy]
  have hEq : d.κ + d.φ + logFamily w d.Ξ = exponent w d + d.φ := by
    unfold exponent logBackground
    abel
  rw [hEq]
  change residualForm d.T d.K (exponent w d+d.φ) (baseField w d) v y -
    residualForm d.T d.K (exponent w d) (baseField w d) v y = _
  simp only [residualForm,symGamma,op_add hK hV he hd.smooth hv hy,
    gamma_add_left hK hV he hd.smooth hv hy,gamma_add_right hK hV he hd.smooth hv hy]
  have hop := opError_formula d.T d.K d.φ v y
  change op d.T d.K d.φ v y - op flat d.K d.φ v y =
    nonTimeOp d.T d.K d.φ v y + timeField d v y at hop
  have hop' := sub_eq_iff_eq_add.mp hop
  rw [hop']
  simp only [spatial,potentialChange,potential,symGamma,Pi.add_apply,Complex.add_re, mul_add,Real.exp_add,
    Complex.ofReal_mul,Complex.ofReal_sub,Complex.ofReal_one]
  change _ = _
  ring

variable {w : ℝ → ℝ} {N m : ℕ} {V : Region}

theorem core_h (hw : IsVortexProfile w) (hm : m ≤ N) :
    Estimate (Valid w N) m core uniform 0 (baseField w) :=
  (coreW_bound hw).add core_open ((cutPart_bound (lift (core_hyp_Ξ hm))).mono le_rfl le_rfl
    (fun d _ ↦ okSmall d) (fun d _ ↦ d.scale.scales.2.2.1))

theorem outer_h (hw : IsVortexProfile w) :
    Estimate (Valid w N) m outer uniform 0 (baseField w) :=
  (outerW_bound hw).congr (fun d _ z hz ↦ by
    change _ = vortexFamily w z.1 z.2 + coreCut z.2 * d.Ξ z.1 z.2
    rw [coreCut_zero (by linarith [hz.2.1])]
    simp [uncurry])

theorem exponent_core (hw : IsVortexProfile w) (hm : m+1 ≤ N) (i : Direction) :
    Estimate (Valid w N) m core bgG2 (0-i.normalCount) (J i (exponent w)) :=
  lift (exponent_jet hw core_open core_full (Nat.le_succ m |>.trans hm)
    (logPart_bound hw (core_hyp_Ξ hm)) i)

theorem exponent_outer (hw : IsVortexProfile w) (hm : m+1 ≤ N) (i : Direction) :
    Estimate (Valid w N) m outer bgG2 (0-i.normalCount) (J i (exponent w)) :=
  lift (exponent_jet hw outer_open outer_full (Nat.le_succ m |>.trans hm)
    (log_outer w (outer_Ξ hm)) i)

set_option maxHeartbeats 850000 in
theorem spatial_bound (hV : ∀ d, IsOpen (V d)) (hsub : ∀ d, V d ⊆ full d)
    (hm : m+1 ≤ N) (hh : Estimate (Valid w N) (m+1) V uniform 0 (baseField w))
    (hk : ∀ i, Estimate (Valid w N) m V bgG2 (0-i.normalCount) (J i (exponent w))) :
    Estimate (Valid w N) m V target (-1) (spatial w) := by
  have hN := Nat.le_succ m |>.trans hm
  have okE (d : Input) (_ : Valid w N d) : 0 ≤ eps2 d := mul_nonneg (sq_nonneg _) d.G_pos.le
  have okV (d : Input) (_ : Valid w N d) : 0 ≤ epsG2 d := mul_nonneg d.eps_pos.le (sq_nonneg _)
  have okU (d : Input) (_ : Valid w N d) : 0 ≤ uniform d := zero_le_one
  have okG (d : Input) (_ : Valid w N d) : 0 ≤ bgG2 d := sq_nonneg _
  have okT (d : Input) (_ : Valid w N d) : 0 ≤ target d :=
    mul_nonneg (sq_nonneg _) (pow_nonneg d.G_pos.le _)
  have hμ (i : Direction) := added_jet (w := w) hV hsub hN i
  have hn := normal_added (w := w) hV hsub hm
  have hflat := Estimate.sum hV (fun j (_ : j ∈ (Finset.univ : Finset (Fin 2))) ↦
    (Estimate.derivative hV (hn j) okE tau (.normal j)).reindex (fun _ _ ↦ rfl)
      (show (0:ℝ)-(Direction.normal j).normalCount = -1 by simp [Direction.normalCount])) okE
  have hflat : Estimate (Valid w N) m V eps2 (-1) (fun d ↦ op flat d.K (added d)) :=
    hflat.congr (fun d hd z hz ↦ by
      change (∑ i, J (.normal i) (J (.normal i) added) d z.1 z.2) = _
      simp [uncurry,J,op,secondSum,firstSum,flat,D])
  have hs₁ := finish hflat le_rfl okE (fun d _ ↦ by simpa only [eps2,pow_one,target] using size_mono d (by decide : 1 ≤ 6))
  have hs₂ := finish (non_time (w := w) hV hsub hm) le_rfl
    (fun d _ ↦ mul_nonneg (sq_nonneg _) (pow_nonneg d.G_pos.le _)) (fun d _ ↦ size_mono d (by decide : 4 ≤ 6))
  have jh (i : Direction) := Estimate.derivative hV hh okU tau i
  have hμn (i : Fin 2) := (normal_added (w := w) hV hsub hN i).reindex
    (fun _ _ ↦ rfl) (show (0:ℝ)=1-1 by norm_num)
  have G {f : Fields ℂ}
      (hf : ∀ i, Estimate (Valid w N) m V bgG2 (0-i.normalCount) (J i f)) :
      Estimate (Valid w N) m V target (-1) (fun d ↦ symGamma d.T d.K (added d) (f d)) := by
    have Hf (i : Fin 2) := (hf (.normal i)).reindex (fun _ _ ↦ rfl)
      (show (0:ℝ)-(Direction.normal i).normalCount=0-1 by simp [Direction.normalCount])
    have h₁ := flatGamma_bound hV okE okG hμn Hf
    have h₂ := flatGamma_bound hV okG okE Hf hμn
    have t₁ := gamma_tail hV hsub hN okV okG hμ hf
    have t₂ := gamma_tail hV hsub hN okG okV hf hμ
    have q₁ := finish h₁ (by norm_num : (1:ℝ)+0-2 ≤ -1) (fun d hd ↦ mul_nonneg (okE d hd) (okG d hd))
      (fun d _ ↦ by rw [show eps2 d*bgG2 d = d.ε^2*d.G^3 by dsimp [eps2,bgG2]; ring]; exact size_mono d (by decide : 3 ≤ 6))
    have q₂ := finish h₂ (by norm_num : (0:ℝ)+1-2 ≤ -1) (fun d hd ↦ mul_nonneg (okG d hd) (okE d hd))
      (fun d _ ↦ by rw [show bgG2 d*eps2 d = d.ε^2*d.G^3 by dsimp [eps2,bgG2]; ring]; exact size_mono d (by decide : 3 ≤ 6))
    have s₁ := finish t₁ (by norm_num : (0:ℝ)+0-1 ≤ -1)
      (fun d hd ↦ mul_nonneg (mul_nonneg (okV d hd) (okV d hd)) (okG d hd))
      (fun d _ ↦ le_of_eq (by dsimp [epsG2,bgG2,target]; ring))
    have s₂ := finish t₂ (by norm_num : (0:ℝ)+0-1 ≤ -1)
      (fun d hd ↦ mul_nonneg (mul_nonneg (okV d hd) (okG d hd)) (okV d hd))
      (fun d _ ↦ le_of_eq (by dsimp [epsG2,bgG2,target]; ring))
    -- Combine each flat term with its coefficient error.
    have H₁ := (q₁.add hV s₁).congr (g := fun d ↦ gamma d.T d.K (added d) (f d))
      (fun d _ z _ ↦ by simp [uncurry,gammaError])
    have H₂ := (q₂.add hV s₂).congr (g := fun d ↦ gamma d.T d.K (f d) (added d))
      (fun d _ z _ ↦ by simp [uncurry,gammaError])
    exact (H₁.add hV H₂).congr (fun _ _ _ _ ↦ rfl)
  have ug (d : Input) (_ : Valid w N d) : uniform d ≤ bgG2 d := one_le_pow₀ d.scale.scales.1
  have amg (d : Input) (_ : Valid w N d) : epsG2 d ≤ bgG2 d :=
    mul_le_of_le_one_left (sq_nonneg _) d.eps_le_one
  have H := G (fun i ↦ (jh i).mono le_rfl le_rfl okU ug)
  have K := G hk
  have Q := G (fun i ↦ (hμ i).mono le_rfl le_rfl okV amg)
  have Q' := (Q.scalar hV (1/2:ℂ)).congr (g := fun d ↦ gamma d.T d.K (added d) (added d))
    (fun d _ z _ ↦ by
      change (1/2:ℂ) * symGamma d.T d.K d.φ d.φ z.1 z.2 = _
      change (1/2:ℂ) * (gamma d.T d.K d.φ d.φ z.1 z.2 + gamma d.T d.K d.φ d.φ z.1 z.2) = _
      change _ = gamma d.T d.K d.φ d.φ z.1 z.2
      ring)
  have h := (Estimate.mul hV (((hs₁.add hV hs₂).add hV Q').add hV K)
    (hh.mono (Nat.le_succ m) le_rfl okU (fun _ _ ↦ le_rfl))).reindex
    (fun _ _ ↦ mul_one _) (add_zero _)
  exact (h.add hV H).congr (fun _ _ _ _ ↦ rfl)

theorem potential_factor (hV : ∀ d, IsOpen (V d)) (hsub : ∀ d, V d ⊆ full d)
    (hm : m ≤ N) {p : ℝ} (hp : p ≤ 0)
    (hh : Estimate (Valid w N) m V uniform 0 (baseField w))
    (hk : Estimate (Valid w N) m V small p (fun d v y ↦ (exponent w d v y).re)) :
    Estimate (Valid w N) m V eps2 0 (fun d v y ↦
      -(Real.exp (2*(exponent w d v y).re) * (Real.exp (2*(d.φ v y).re)-1) *
        ‖baseField w d v y‖^2)) := by
  have okS (d : Input) (_ : Valid w N d) := okSmall d
  have hS (d : Input) (_ : Valid w N d) := d.scale.scales.2.2.1
  have hr := (Estimate.of_symbol (fun d (hd : Valid w N d) ↦ hd.re.mono hm le_rfl)).restrict hV hsub
  have hr' := Estimate.real_factor hV hr (r := 2) le_rfl (fun d _ ↦ mul_nonneg (sq_nonneg _) d.G_pos.le)
    (fun d _ ↦ (show eps2 d = d.ε * small d by dsimp [eps2,small]; ring).le.trans
      ((mul_le_of_le_one_left (okSmall d) d.eps_le_one).trans d.scale.scales.2.2.1))
  have he := (hk.mono le_rfl hp okS hS).smoothMap hV (fun x : ℝ ↦ Real.exp (2*x)) (by fun_prop)
  have hh' := (Estimate.bilinear hV (innerSL ℝ (E := ℂ)) hh hh).reindex
    (fun _ _ ↦ one_mul _) (show (0:ℝ)+0=0 by norm_num)
  have hh' := hh'.congr (g := fun d v y ↦ ‖baseField w d v y‖^2)
    (fun d _ z _ ↦ real_inner_self_eq_norm_sq (baseField w d z.1 z.2))
  have H := (Estimate.mul_real hV (Estimate.mul_real hV he hr') hh').reindex
    (B := eps2) (fun _ _ ↦ by simp [uniform]) (show (0:ℝ)+0+0=0 by norm_num)
  exact (H.linear hV (-ContinuousLinearMap.id ℝ ℝ)).congr (fun _ _ _ _ ↦ rfl)

end GPFilament.DressedResidual

end
