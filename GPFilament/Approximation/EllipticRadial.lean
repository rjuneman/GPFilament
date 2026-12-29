/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.UpdateVortex
public import GPFilament.Approximation.EllipticRadialJets
public import GPFilament.Approximation.EllipticSlow

/-! # The initial radial amplitude correction -/

@[expose] public noncomputable section

open Set Metric Function
open scoped ContDiff InnerProductSpace Topology

namespace GPFilament.EllipticBatch

open ProfileUpdate SymbolCalculus

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "Fields" => ProfileUpdate.Field

theorem normal_model {w : ℝ → ℝ} {S : Input → Prop} {m : ℕ} {a b B : ℝ} {f : Input → ℝ² → ℂ}
    (hw : IsVortexProfile w) (hB : 0 ≤ B)
    (hs : ∀ d, ContDiff ℝ ∞ (f d))
    (h : ∀ d, S d → ∀ v ∈ uSet d.K, HasOrder w m B a b 0 (f d)) :
    FieldBound w S m uniform a b radius (fun d _ ↦ f d) := by
  have H (p : ℝ) (L : ℂ →L[ℝ] ℝ)
      (hJ : ∀ d, S d → ∀ v ∈ uSet d.K, ∀ k ≤ m, ∀ y, 1 ≤ ‖y‖ →
        ‖iteratedFDeriv ℝ k (fun y ↦ L (GLSolvability.psi w (f d) y)) y‖ ≤ B*‖y‖^(p-(k:ℝ))) :
      Estimate S m (annulus radius) uniform p (fun d _ y ↦ L (GLSolvability.psi w (f d) y)) := by
    let D := (2:ℝ)^max ((m:ℝ)-p) 0
    have hD : 0 ≤ D*B := by positivity
    refine ⟨(2:ℝ)^m*(D*B),by positivity,fun d hd ↦ ?_⟩
    rw [mul_one]
    have hU : annulus radius d ⊆ ({0}ᶜ : Set ℝ²) := fun y hy ↦ mem_compl_singleton_iff.mpr (by
      intro e
      have hh := hy.1
      norm_num [e] at hh)
    refine symbol_of_mixed_bounds d.unique (annulus_open radius d)
      (((L.contDiff.comp_contDiffOn (contDiffOn_psi_smooth hw (hs d))).mono hU).comp
        contDiff_snd.contDiffOn (fun _ hz ↦ hz.2)) ?_
    intro j k hjk v hv y hy
    cases j with
    | zero =>
      rw [norm_iteratedFDerivWithin_zero]
      have hk : (k:ℝ) ≤ m := by exact_mod_cast (show k ≤ m by omega)
      have hr := FamilyInverse.from_radial hy.1.le (show -(p-(k:ℝ)) ≤ (m:ℝ)-p by linarith)
      exact (hJ d hd v hv k (by omega) y hy.1.le).trans
        ((mul_le_mul_of_nonneg_left hr hB).trans_eq (by dsimp [D]; ring))
    | succ j =>
      rw [iteratedFDerivWithin_const_of_ne (Nat.succ_ne_zero _),Pi.zero_apply,norm_zero]
      positivity
  have hC : Estimate S m core uniform 0 (fun d _ ↦ f d) := by
    refine ⟨(2:ℝ)^m*(B*6^m),by positivity,fun d hd ↦ ?_⟩
    rw [mul_one]
    refine symbol_of_mixed_bounds d.unique (core_open d) ((hs d).comp contDiff_snd).contDiffOn ?_
    intro j k hjk v hv y hy
    cases j with
    | zero =>
      rw [norm_iteratedFDerivWithin_zero]
      refine ((h d hd v hv).core k (by omega) y (mem_ball_zero_iff.mp hy).le).trans ?_
      rw [zero_sub,Real.rpow_neg (by positivity),Real.rpow_natCast,← div_eq_mul_inv,le_div_iff₀ (by positivity)]
      exact mul_le_mul_of_nonneg_left
        ((pow_le_pow_left₀ (by positivity) (show 1+‖y‖ ≤ 6 by linarith [mem_ball_zero_iff.mp hy]) k).trans
          (pow_le_pow_right₀ (by norm_num) (show k ≤ m by omega))) hB
    | succ j =>
      rw [iteratedFDerivWithin_const_of_ne (Nat.succ_ne_zero _),Pi.zero_apply,norm_zero]
      positivity
  refine FieldBound.assemble hC (H a Complex.reCLM ?_) (H b Complex.imCLM ?_) (fun _ _ ↦ zero_le_one)
  · intro d hd v hv k hk y hy
    simpa only [pow_zero,mul_one,Complex.reCLM_apply] using (h d hd v hv).phase k hk y hy
  · intro d hd v hv k hk y hy
    simpa only [pow_zero,mul_one,Complex.imCLM_apply] using (h d hd v hv).amplitude k hk y hy

theorem radial_inverse (w : ℝ → ℝ) (hw : IsVortexProfile w) (m : ℕ) (p : ℝ) :
    ∃ g : Input → ℝ² → ℂ, (∀ d, ContDiff ℝ ∞ (g d) ∧ g d 0 = 0 ∧
      ∀ y, GLSolvability.linearizedOp w (g d) y = -cutSource (fun _ _ ↦ radialProfile w) d (0,0) y) ∧
      ∀ S : Input → Prop, FieldBound w S m uniform p (-2) radius (fun d _ ↦ g d) := by
  obtain ⟨I,hI,_,hRad,_⟩ := polynomial_inverse hw 0
  obtain ⟨C,H⟩ := hRad (-2) m
  let f : Fields ℂ := fun _ _ ↦ radialProfile w
  let F : Input → ℝ² → ℂ := fun d ↦ cutSource f d (0,0)
  let g : Input → ℝ² → ℂ := fun d ↦ -I (asSource (F d))
  have hs (d : Input) : F d ∈ planarSource := by
    have hs : ContDiff ℝ ∞ (F d) := (Complex.ofRealCLM.contDiff.comp (Matching.cutoff_smooth _)).mul
      (radialProfile_smooth hw)
    exact ⟨hs,HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:ℝ²) d.R)
      (fun y hy ↦ mem_closedBall_zero_iff.mpr (le_of_not_gt fun h ↦ hy
        (cutSource_support f d (0,0) (by linarith [radius_pos d]))))⟩
  refine ⟨g,fun d ↦ ⟨(hI (asSource (F d))).1.neg,?_,?_⟩,?_⟩
  · change -I (asSource (F d)) 0 = 0
    rw [(hI _).2.2.1,neg_zero]
  · intro y
    change GLSolvability.linearizedOp w (-I (asSource (F d))) y = -F d y
    rw [linear_op_neg,(hI _).2.1 y,congrFun (asSource_eq (hs d)) y]
  · intro S
    obtain ⟨B,hB,hOrd⟩ := radialProfile_order hw (4*m+20)
    have hField := cutSource_bound (fixed_order_field (S := S) hw
      (radialProfile_smooth hw) hB (hOrd 0) radius) (fun d _ ↦ zero_le_one)
    obtain ⟨D,hD,HD⟩ := hField
    let E := max ((5:ℝ)^(4*m+20)) (max ((2:ℝ)^max (0:ℝ) 0) ((2:ℝ)^max (-2:ℝ) 0))
    let J (d : Input) : FamilyInverse.SourceFamily (uSet d.K) d.R :=
      ⟨fun _ ↦ asSource (F d), ((hs d).1.comp contDiff_snd).contDiffOn.congr
          (fun z hz ↦ congrFun (asSource_eq (hs d)) z.2),
        fun v hv y hy ↦ (congrFun (asSource_eq (hs d)) y).trans
          (cutSource_support f d (0,0) (by linarith [radius_pos d]))⟩
    apply normal_model (B := max C 0*(E*(D*1))) hw (by dsimp [E]; positivity) (fun d ↦ (hI _).1.neg)
    intro d hd v hv
    have hh : IsFieldSymbol w (4*m+20) (D*1) 0 (-2) (uSet d.K) (2*d.R) (J d).eval := by
      have He (z : (ℝ × d.P) × ℝ²) : cutSource f d z.1 z.2 = (J d).eval z.1 z.2 :=
        (congrFun (asSource_eq (hs d)) z.2).symm
      exact ⟨symbol_congr (HD d hd).core (fun z hz ↦ He z),
        symbol_congr (HD d hd).phase (fun z hz ↦ congrArg (fun c : ℂ ↦
          (c/(Complex.I*GLSolvability.vortex w z.2)).re) (He z)),
        symbol_congr (HD d hd).amplitude (fun z hz ↦ congrArg (fun c : ℂ ↦
          (c/(Complex.I*GLSolvability.vortex w z.2)).im) (He z))⟩
    have ho := FamilyInverse.source_jet_order (n := 4*m+20) hw (J d) d.unique (radius_ge_twenty d)
      (show 0+(4*m+20) ≤ 4*m+20 by omega) (mul_nonneg hD zero_le_one) hh hv Fin.elim0
    have ho' : HasOrder w (4*m+20) (E*(D*1)) 0 (-2) 0 (asSource (F d)) := by
      simpa only [Nat.cast_ofNat,sub_self,Fin.prod_univ_zero,mul_one,FamilyInverse.SourceFamily.jet,J,E] using ho
    have hShape (y : ℝ²) :
        (asSource (F d) : ℝ² → ℂ) y = Complex.I*GLSolvability.vortex w y*
          (Complex.I*((matchingCutoff d.R (EuclideanSpace.single 0 ‖y‖)*(1-w ‖y‖^2):ℝ):ℂ)) := by
      rw [congrFun (asSource_eq (hs d)) y]
      change (matchingCutoff d.R y : ℂ)*radialProfile w y = _
      rw [radialProfile_eq hw]
      have H : matchingCutoff d.R (EuclideanSpace.single 0 ‖y‖) = matchingCutoff d.R y := by
        simp [matchingCutoff,EuclideanSpace.single,PiLp.norm_single]
      rw [H]
      push_cast
      ring
    obtain ⟨hO,hShape'⟩ := H (asSource (F d))
      (fun r ↦ matchingCutoff d.R (EuclideanSpace.single 0 r)*(1-w r^2)) (E*(D*1)) hShape ho'
    have hO' := hO.mono le_rfl (mul_le_mul_of_nonneg_right (le_max_left C 0) (by dsimp [E]; positivity))
    have hg₀ := hO'.smul hw (hI _).1 (-1)
    have hg₁ : HasOrder w m (max C 0*(E*(D*1))) 0 (-2) 0 (g d) := by
      simpa only [abs_neg,abs_one,one_mul,neg_one_smul,g] using hg₀
    refine ⟨hg₁.core,?_,hg₁.amplitude⟩
    intro j hj y hy
    obtain ⟨η,hη⟩ := hShape'
    have he : (fun z ↦ (GLSolvability.psi w (g d) z).re) =ᶠ[𝓝 y] (0 : ℝ² → ℝ) := by
      filter_upwards [isOpen_compl_singleton.mem_nhds
        (mem_compl_singleton_iff.mpr (norm_pos_iff.mp (zero_lt_one.trans_le hy)))] with z hz
      have hz0 := mul_ne_zero Complex.I_ne_zero (hw.toGL.vortex_ne_zero (mem_compl_singleton_iff.mp hz))
      change ((-I (asSource (F d)) z)/(Complex.I*GLSolvability.vortex w z)).re = 0
      rw [hη,neg_div,mul_div_cancel_left₀ _ hz0,Complex.neg_re,Complex.mul_re]
      simp
    change ‖iteratedFDeriv ℝ j (fun z ↦ (GLSolvability.psi w (g d) z).re) y‖ ≤ _
    rw [(he.iteratedFDeriv ℝ j).eq_of_nhds,iteratedFDeriv_zero,Pi.zero_apply,norm_zero]
    dsimp [E]
    positivity

end GPFilament.EllipticBatch
