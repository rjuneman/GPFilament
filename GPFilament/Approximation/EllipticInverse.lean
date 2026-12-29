/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.UpdateVortex
public import GPFilament.Approximation.EllipticSymbols
public import GPFilament.Approximation.EllipticPeriodic
import GPFilament.Approximation.FamilyInverseMoments

/-! # Cutoff extensions and the planar inverse on a batch -/

@[expose] public noncomputable section

open Set Metric Function
open scoped ContDiff

namespace GPFilament.EllipticBatch

open ProfileUpdate SymbolCalculus

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "Fields" => ProfileUpdate.Field

def cutSource (f : Fields ℂ) : Fields ℂ :=
  fun d v y ↦ (matchingCutoff d.R y : ℂ)*f d v y

theorem cutSource_support (f : Fields ℂ) (d : Input) (v : ℝ × d.P) {y : ℝ²}
    (hy : 15/16*d.R ≤ ‖y‖) : cutSource f d v y = 0 := by
  simp [cutSource,Matching.cutoff_zero (radius_pos d) hy]

theorem cutSource_periodic {f : Fields ℂ} {d : Input} {u : ℝ}
    (h : PeriodicOn d.K (full d) u (f d)) :
    PeriodicOn d.K univ u (cutSource f d) := by
  intro z hz
  change cutSource f d (z.1.1+u,z.1.2) z.2 = cutSource f d z.1 z.2
  by_cases H : z.2 ∈ full d
  · have he : f d (z.1.1+u,z.1.2) z.2 = f d z.1 z.2 :=
      h (x := z) ⟨hz.1,H⟩
    simp [cutSource,he]
  · have hr : d.R ≤ ‖z.2‖ := le_of_not_gt (fun hl ↦ H (mem_ball_zero_iff.mpr hl))
    have hr' : 15/16*d.R ≤ ‖z.2‖ := by linarith [radius_pos d]
    rw [cutSource_support f d _ hr',cutSource_support f d _ hr']

theorem zero_symbol {m : ℕ} {d : Input} {B p : ℝ} {V : Set ℝ²} {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (hB : 0 ≤ B) :
    IsSymbol m B p (uSet d.K) V (fun _ _ ↦ (0:E)) := by
  refine ⟨contDiffOn_const,fun v hv y hy n hn ↦ ?_⟩
  have H := mul_nonneg hB (Real.rpow_nonneg (scale_pos y).le p)
  cases n with
  | zero => simpa only [norm_iteratedFDerivWithin_zero,norm_zero,scale] using H
  | succ n =>
    rw [iteratedFDerivWithin_const_of_ne (Nat.succ_ne_zero _),Pi.zero_apply,norm_zero]
    exact H

theorem cutSource_bound {w : ℝ → ℝ} {S : Input → Prop} {m : ℕ} {A : Rate} {a b : ℝ} {f : Fields ℂ}
    (h : FieldBound w S m A a b radius f) (hA : ∀ d, S d → 0 ≤ A d) :
    FieldBound w S m A a b extended (cutSource f) := by
  have h₀ := cutoff_bound (S := S) (m := m) core_open
    (fun d y hy ↦ by linarith [mem_ball_zero_iff.mp hy,radius_ge_twenty d]) 1 one_pos
  have h₁ := cutoff_bound (S := S) (m := m) (annulus_open radius)
    (fun d y hy ↦ by have H : ‖y‖ < d.R := hy.2; linarith [radius_pos d]) 1 one_pos
  have hc : FieldBound w S m A a b radius (cutSource f) :=
    ((h.realMul h₀ h₁ (fun d hd ↦ by simpa only [uniform,one_mul] using hA d hd)).reindex
      (fun _ _ ↦ one_mul _) rfl rfl).congr
        (fun _ _ _ _ ↦ by simp [cutSource,uncurry]) (fun _ _ _ _ ↦ by simp [cutSource,uncurry])
  obtain ⟨C,hC,H⟩ := hc
  refine ⟨C,hC,fun d hd ↦ ?_⟩
  let V := {y : ℝ² | 15/16*d.R < ‖y‖ ∧ ‖y‖ < 2*d.R}
  have hV : IsOpen V := (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hcV : annulus radius d ∪ V = annulus extended d := by
    ext y
    constructor
    · rintro (hy|hy)
      · exact ⟨hy.1,by change ‖y‖ < 2*d.R; linarith [show ‖y‖ < d.R from hy.2,radius_pos d]⟩
      · exact ⟨by linarith [hy.1,radius_ge_twenty d],hy.2⟩
    · intro hy
      by_cases h : ‖y‖ < d.R
      · exact Or.inl ⟨hy.1,h⟩
      · exact Or.inr ⟨by linarith [le_of_not_gt h,radius_pos d],hy.2⟩
  have hz (L : ℂ →L[ℝ] ℝ) (p : ℝ) :
      IsSymbol m (C*A d) p (uSet d.K) V (fun v y ↦ L (psiFamily w (cutSource f d) v y)) := by
    refine symbol_congr (zero_symbol (mul_nonneg hC (hA d hd))) (fun z hz ↦ ?_)
    change 0 = L (cutSource f d z.1 z.2/(Complex.I*GLSolvability.vortex w z.2))
    rw [cutSource_support f d z.1 hz.2.1.le,zero_div,map_zero]
  refine ⟨(H d hd).core,?_,?_⟩
  · change IsSymbol m (C*A d) a (uSet d.K) (annulus extended d) _
    rw [← hcV]
    exact union_normal (H d hd).phase (hz Complex.reCLM a) (annulus_open radius d) hV
  · change IsSymbol m (C*A d) b (uSet d.K) (annulus extended d) _
    rw [← hcV]
    exact union_normal (H d hd).amplitude (hz Complex.imCLM b) (annulus_open radius d) hV

def asSource (h : ℝ² → ℂ) : planarSource := by
  classical
  exact if hh : h ∈ planarSource then ⟨h,hh⟩ else 0

theorem asSource_eq {h : ℝ² → ℂ} (hh : h ∈ planarSource) : (asSource h : ℝ² → ℂ) = h := by
  classical
  simp [asSource,hh]

def invert (I : planarSource →ₗ[ℝ] (ℝ² → ℂ)) (f : Fields ℂ) : Fields ℂ :=
  fun d v ↦ I (asSource (f d v))

theorem invert_periodic {I : planarSource →ₗ[ℝ] (ℝ² → ℂ)} {f : Fields ℂ} {d : Input} {u : ℝ}
    (h : PeriodicOn d.K univ u (f d)) :
    PeriodicOn d.K univ u (invert I f d) := by
  intro z hz
  have H : f d (z.1.1+u,z.1.2) = f d z.1 :=
    funext fun y ↦ h (x := (z.1,y)) ⟨hz.1,mem_univ _⟩
  change I (asSource (f d (z.1.1+u,z.1.2))) z.2 = _
  rw [H]
  rfl

theorem source_mem {d : Input} {f : Family d.P} (hs : Smooth d.K univ f)
    (h0 : ∀ v ∈ uSet d.K, ∀ y, d.R ≤ ‖y‖ → f v y = 0)
    {v : ℝ × d.P} (hv : v ∈ uSet d.K) : f v ∈ planarSource := by
  refine ⟨contDiffOn_univ.mp (smooth_section_left hs hv),?_⟩
  exact HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:ℝ²) d.R)
    (fun y hy ↦ mem_closedBall_zero_iff.mpr (le_of_not_gt fun h ↦ hy (h0 v hv y h.le)))

def Supported (S : Input → Prop) (f : Fields ℂ) : Prop :=
  ∀ d, S d → ∀ v ∈ uSet d.K, ∀ y, d.R ≤ ‖y‖ → f d v y = 0

theorem cutSource_supported {S : Input → Prop} (f : Fields ℂ) : Supported S (cutSource f) :=
  fun d _ v _ y hy ↦ cutSource_support f d v (by linarith [radius_pos d])

theorem global_smooth {w : ℝ → ℝ} {S : Input → Prop} {m : ℕ} {A : Rate} {a b : ℝ} {f : Fields ℂ}
    (hw : IsVortexProfile w) (h : FieldBound w S m A a b extended f) (h0 : Supported S f)
    (d : Input) (hd : S d) : Smooth d.K univ (f d) := by
  obtain ⟨C,hC,H⟩ := h
  exact field_family_smooth hw (radius_ge_twenty d) (H d hd) (h0 d hd)

theorem inverse_rule {w : ℝ → ℝ} (hw : IsVortexProfile w) (p : ℕ) (q : ℝ) (hq : q ≤ p) (m : ℕ) :
    ∃ (I : planarSource →ₗ[ℝ] (ℝ² → ℂ)) (N L : ℕ) (C : ℝ), 0 ≤ C ∧
    (∀ h, ContDiff ℝ ∞ (I h) ∧ (∀ y, GLSolvability.linearizedOp w (I h) y = (h : ℝ² → ℂ) y) ∧ I h 0 = 0) ∧
    FamilyInverse.SmoothFamilyInverse I ∧
    ∀ {S : Input → Prop} {A : Rate} {f : Fields ℂ},
      (∀ d, S d → 0 ≤ A d) → FieldBound w S N A ((p:ℝ)-2) q extended f → Supported S f →
      (1 ≤ p ∨ ∀ d, S d → ∀ v ∈ uSet d.K, GLSolvability.SatisfiesOrthogonality w (f d v)) →
      FieldBound w S m (fun d ↦ (1+Real.log d.R)^L*A d) p (max q ((p:ℝ)-2)) radius (invert I f) := by
  obtain ⟨I,hSol,hOrd,_,hF⟩ := polynomial_inverse hw p
  let W := max ((5:ℝ)^(4*m+20)) (max ((2:ℝ)^max ((p:ℝ)-2) 0) ((2:ℝ)^max q 0))
  obtain ⟨C₀,L,hC₀⟩ := hOrd q hq m
  obtain ⟨C,hC⟩ := FamilyInverse.solved_symbol hw I hF m p (max q ((p:ℝ)-2))
  refine ⟨I,m+(4*m+20),L,max (C*(max C₀ 0*W)) 0,le_max_right _ _,?_,hF,?_⟩
  · intro h
    exact ⟨(hSol h).1,(hSol h).2.1,(hSol h).2.2.1⟩
  · intro S A f hA h h0 ho
    obtain ⟨B,hB,H⟩ := h
    refine ⟨max (C*(max C₀ 0*W)) 0 * B,by positivity,fun d hd ↦ ?_⟩
    have hs := global_smooth hw ⟨B,hB,H⟩ h0 d hd
    let J : FamilyInverse.SourceFamily (uSet d.K) d.R :=
      ⟨fun v ↦ asSource (f d v),
        hs.congr (fun z hz ↦ (congrFun (asSource_eq (source_mem hs (h0 d hd) hz.1)) z.2)),
        fun v hv y hy ↦ (congrFun (asSource_eq (source_mem hs (h0 d hd) hv)) y).trans (h0 d hd v hv y hy)⟩
    have hh : IsFieldSymbol w (m+(4*m+20)) (B*A d) ((p:ℝ)-2) q (uSet d.K) (2*d.R) J.eval := by
      have he : ∀ v ∈ uSet d.K, ∀ y, f d v y = J.eval v y :=
        fun v hv y ↦ (congrFun (asSource_eq (source_mem hs (h0 d hd) hv)) y).symm
      exact ⟨symbol_congr (H d hd).core (fun z hz ↦ he z.1 hz.1 z.2),
        symbol_congr (H d hd).phase (fun z hz ↦ congrArg (fun c : ℂ ↦
          (c/(Complex.I*GLSolvability.vortex w z.2)).re) (he z.1 hz.1 z.2)),
        symbol_congr (H d hd).amplitude (fun z hz ↦ congrArg (fun c : ℂ ↦
          (c/(Complex.I*GLSolvability.vortex w z.2)).im) (he z.1 hz.1 z.2))⟩
    have hUc : Convex ℝ (uSet d.K) := convex_univ.prod d.scale.convex
    have hOrth : 1 ≤ p ∨ ∀ v ∈ uSet d.K, GLSolvability.SatisfiesOrthogonality w (J.source v) :=
      ho.imp_right (fun ho v hv ↦ (asSource_eq (source_mem hs (h0 d hd) hv)).symm ▸ ho d hd v hv)
    let D := max C₀ 0*W*(B*A d)
    have hD : 0 ≤ D := by dsimp [D,W]; positivity [hA d hd]
    have hJets (j : ℕ) (hj : j ≤ m) (u : Fin j → ℝ × d.P) (v : ℝ × d.P) (hv : v ∈ uSet d.K) :
        HasOrder w m (D*∏ i, ‖u i‖) p (max q ((p:ℝ)-2)) L (I ((J.jet d.unique j u).source v)) := by
      have hb := mul_nonneg hB (hA d hd)
      have h := FamilyInverse.source_jet_order hw J d.unique (radius_ge_twenty d)
        (show j+(4*m+20) ≤ m+(4*m+20) by omega) hb hh hv u
      have horth := hOrth.imp_right (fun hrs ↦ J.jet_orthogonal hw hUc d.unique hrs j u hv)
      refine (hC₀ _ (W*(B*A d)*∏ i, ‖u i‖) h horth).mono le_rfl ?_
      calc
        _ ≤ max C₀ 0*(W*(B*A d)*∏ i, ‖u i‖) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (by dsimp [W]; positivity)
        _ = _ := by dsimp [D]; ring
    have hI := hC J hUc d.unique ((by norm_num : (1:ℝ) ≤ 20).trans (radius_ge_twenty d)) hD hJets
    have hL : 0 ≤ (1+Real.log d.R)^L := pow_nonneg (by linarith [Real.log_nonneg ((by norm_num : (1:ℝ) ≤ 20).trans (radius_ge_twenty d))]) _
    have hbnd : C*(1+Real.log d.R)^L*D ≤ max (C*(max C₀ 0*W)) 0*B*((1+Real.log d.R)^L*A d) := by
      calc
        _ = (C*(max C₀ 0*W))*(B*((1+Real.log d.R)^L*A d)) := by dsimp [D]; ring
        _ ≤ _ := by
          exact (mul_le_mul_of_nonneg_right (le_max_left (C*(max C₀ 0*W)) 0)
            (mul_nonneg hB (mul_nonneg hL (hA d hd)))).trans_eq (by ring)
    exact ⟨hI.core.mono le_rfl hbnd,hI.phase.mono le_rfl hbnd,hI.amplitude.mono le_rfl hbnd⟩

end GPFilament.EllipticBatch
