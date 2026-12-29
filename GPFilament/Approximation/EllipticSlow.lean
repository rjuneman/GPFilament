/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.UpdateVortex
public import GPFilament.Approximation.EllipticChain
public import GPFilament.Approximation.EllipticMoments

/-! # The initial slow step with translation moments -/

@[expose] public noncomputable section

open Set Metric Function
open scoped ContDiff

namespace GPFilament.EllipticBatch

open ProfileUpdate SymbolCalculus

local notation "Fields" => ProfileUpdate.Field

def slowMomentRate : Rate := gPower 1 (epsPower 3 amp)

theorem inverse_poly {w : ℝ → ℝ} (hw : IsVortexProfile w) (p : ℕ) (q : ℝ) (hq : q ≤ p) (m : ℕ) :
    ∃ (I : planarSource →ₗ[ℝ] (EuclideanSpace ℝ (Fin 2) → ℂ)) (N : ℕ),
      ∀ {S : Input → Prop} {A : Rate} {f : Fields ℂ},
      (∀ d, S d → 0 ≤ A d) → PolyField w S N A ((p:ℝ)-2) q extended f → Supported S f →
      (1 ≤ p ∨ ∀ d, S d → ∀ v ∈ uSet d.K, GLSolvability.SatisfiesOrthogonality w (f d v)) →
      PolyField w S m A p (max q ((p:ℝ)-2)) radius (invert I f) ∧
        SmoothCentered S (invert I f) ∧
        (∀ d, S d → ∀ v ∈ uSet d.K, ∀ y, GLSolvability.linearizedOp w (invert I f d v) y = f d v y) := by
  obtain ⟨I,N,L,_,_,hI,hF,hB⟩ := inverse_rule hw p q hq m
  refine ⟨I,N,?_⟩
  intro S A f hA h h0 ho
  obtain ⟨k,h⟩ := h
  have hAk (d : Input) (hd : S d) := gPower_nonneg d k (hA d hd)
  have hInv := hB hAk h h0 ho
  obtain ⟨l,hInv'⟩ := hInv.log_to_poly hAk
  exact ⟨⟨l+k,hInv'.reindex (fun d hd ↦ by dsimp [gPower]; rw [pow_add]; ring) rfl rfl⟩,
    invert_properties hw hI hF h h0⟩

theorem poly_sub {w : ℝ → ℝ} {S : Input → Prop} {m : ℕ} {a b : ℝ}
    {A r : Rate} {f g : Fields ℂ} (h : PolyField w S m A a b r f) (h' : PolyField w S m A a b r g)
    (hA : ∀ d, S d → 0 ≤ A d) : PolyField w S m A a b r (f-g) := by
  simpa only [sub_eq_add_neg] using h.add (h'.neg hA) hA

theorem PolyField.congr {w : ℝ → ℝ} {S : Input → Prop} {m : ℕ} {a b : ℝ}
    {A r : Rate} {f g : Fields ℂ} (h : PolyField w S m A a b r f)
    (he : ∀ d, S d → ∀ v ∈ uSet d.K, ∀ y, f d v y = g d v y) :
    PolyField w S m A a b r g := by
  obtain ⟨k,h⟩ := h
  exact ⟨k,h.congr (fun d hd z hz ↦ he d hd z.1 hz.1 z.2)
    (fun d hd z hz ↦ he d hd z.1 hz.1 z.2)⟩

theorem linear_op_add (w : ℝ → ℝ) {f g : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (y : EuclideanSpace ℝ (Fin 2)) :
    GLSolvability.linearizedOp w (f+g) y = GLSolvability.linearizedOp w f y + GLSolvability.linearizedOp w g y := by
  unfold GLSolvability.linearizedOp
  rw [ContDiffAt.laplacian_add (hf.contDiffAt.of_le (by simp)) (hg.contDiffAt.of_le (by simp))]
  simp only [Pi.add_apply,inner_add_right,Complex.ofReal_add]
  ring

theorem solve_slow_cut {w : ℝ → ℝ} (hw : IsVortexProfile w) (m : ℕ) :
    ∃ N, ∀ {S : Input → Prop} {Ξ f : Fields ℂ},
      PolyField w S N (epsPower 2 amp) (-2) 0 radius f →
      (∀ j, Estimate S N (fun _ ↦ univ) slowMomentRate 0 (moment w f j)) →
      (∀ d, S d → ∀ u, IsStagePeriodic d.T d.K d.R u d.κ (Ξ d) → PeriodicOn d.K (full d) u (f d)) →
      ∃ g : Fields ℂ, PolyField w S m (epsPower 2 amp) 0 0 radius g ∧
        SmoothCentered S g ∧ PeriodicFamily S Ξ g ∧
        (∀ d, S d → ∀ v ∈ uSet d.K, ∀ y, GLSolvability.linearizedOp w (g d v) y = -cutSource f d v y) := by
  obtain ⟨I₀,N₀,H₀⟩ := inverse_poly hw 0 0 (by norm_num) m
  obtain ⟨I₁,N₁,H₁⟩ := inverse_poly hw 1 0 (by norm_num) m
  let N := max N₀ N₁
  refine ⟨N,?_⟩
  intro S Ξ f h hM hper
  have ok₂ (d : Input) (_ : S d) := epsPower_nonneg d 2 d.nonneg_B
  have ok₃ (d : Input) (_ : S d) := epsPower_nonneg d 3 d.nonneg_B
  have hMom (j : Fin 2) := (hM j).mono (show N₀ ≤ N from le_max_left _ _) le_rfl
    (fun d hd ↦ gPower_nonneg d 1 (ok₃ d hd)) (fun _ _ ↦ le_rfl)
  have hMom' (j : Fin 2) := (hM j).mono (show N₁ ≤ N from le_max_right _ _) le_rfl
    (fun d hd ↦ gPower_nonneg d 1 (ok₃ d hd)) (fun _ _ ↦ le_rfl)
  have hm₀ : PolyField w S N₀ (epsPower 3 amp) (-2) 0 extended (momentSource w f) :=
    ⟨1,momentSource_bound hw hMom (fun d hd ↦ gPower_nonneg d 1 (ok₃ d hd)) extended⟩
  have hm₁ : PolyField w S N₁ (epsPower 3 amp) ((↑(1:ℕ):ℝ)-2) 0 extended (momentSource w f) :=
    ⟨1,momentSource_bound hw hMom' (fun d hd ↦ gPower_nonneg d 1 (ok₃ d hd)) extended⟩
  have hm₂ := hm₀.mono le_rfl le_rfl le_rfl ok₃ (fun d hd ↦
    mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one d.eps_pos.le d.eps_le_one (by decide : 2 ≤ 3)) d.nonneg_B)
  obtain ⟨k,hk⟩ := h.mono (show N₀ ≤ N from le_max_left _ _) le_rfl le_rfl ok₂ (fun _ _ ↦ le_rfl)
  have hl := cutSource_bound hk (fun d hd ↦ gPower_nonneg d k (ok₂ d hd))
  have ho : PolyField w S N₀ (epsPower 2 amp) ((↑(0:ℕ):ℝ)-2) 0 extended (orthogonalSource w f) :=
    ((poly_sub ⟨k,hl⟩ hm₂ ok₂).congr (fun d hd v hv y ↦ rfl)).reindex
      (fun _ _ ↦ rfl) (by norm_num : (-2:ℝ)=(↑(0:ℕ):ℝ)-2) rfl
  have hs₀ : Supported S (orthogonalSource w f) := by
    intro d hd v hv y hy
    change cutSource f d v y - momentSource w f d v y = 0
    rw [cutSource_supported f d hd v hv y hy,momentSource_supported f d hd v hv y hy,sub_zero]
  obtain ⟨Hf,hfS,hfSol⟩ := H₀ (A := epsPower 2 amp) ok₂ ho hs₀ (Or.inr (orthogonalSource_orthogonal hw hl))
  obtain ⟨Hg,hgS,hgSol⟩ := H₁ (A := epsPower 3 amp) ok₃ hm₁ (momentSource_supported f) (Or.inl le_rfl)
  have HF := Hf.reindex (fun _ _ ↦ rfl) (by norm_num : (↑(0:ℕ):ℝ)=0)
    (by norm_num : max 0 ((↑(0:ℕ):ℝ)-2)=0)
  have HG : PolyField w S m (epsPower 2 amp) 0 0 radius (invert I₁ (momentSource w f)) :=
    (Hg.trade_partial (j := 1) (by decide : 1 ≤ 3) (fun d _ ↦ d.nonneg_B)).mono
      le_rfl (by norm_num) (by norm_num) ok₂ (fun _ _ ↦ le_rfl)
  let F := invert I₀ (orthogonalSource w f)
  let G := invert I₁ (momentSource w f)
  refine ⟨-(F+G),(HF.add HG ok₂).neg ok₂,(hfS.add hgS).neg,?_,?_⟩
  · intro d hd u hu z hz
    obtain ⟨hm,ho⟩ := moment_periodic (w := w) (cutSource_periodic (hper d hd u hu))
    exact congrArg Neg.neg (((invert_periodic (I := I₀) ho).add (invert_periodic (I := I₁) hm)) hz)
  · intro d hd v hv y
    have hF := contDiffOn_univ.mp (smooth_section_left (hfS d hd).1 hv)
    have hG := contDiffOn_univ.mp (smooth_section_left (hgS d hd).1 hv)
    change GLSolvability.linearizedOp w (-(F d v+G d v)) y = _
    rw [linear_op_neg,linear_op_add w hF hG,hfSol d hd v hv y,hgSol d hd v hv y]
    exact congrArg Neg.neg (congrFun (congrFun (split_source w f d) v) y)

theorem first_slow {w : ℝ → ℝ} (hw : IsVortexProfile w) (m : ℕ) :
    ∃ N, m ≤ N ∧ ∀ {S : Input → Prop},
      (∀ d, S d → StageData w N 0 d) →
      ready w S N 2 0 baseProfile →
      (∀ j, Estimate S N (fun _ ↦ univ) slowMomentRate 0 (moment w (residual w baseProfile) j)) →
      ∃ (f : Fields ℂ) (C : ℝ) (k : ℕ), 1 ≤ C ∧ 1 ≤ k ∧
        output w S m 0 baseProfile f ∧
        PolyField w S m smallRate 0 (-1) radius (baseProfile+cutCorrection f) ∧
        ready w (fun d ↦ S d ∧ Gate C k d) m 3 0 (baseProfile+cutCorrection f) := by
  obtain ⟨M,hM⟩ := nonlinear_step hw 0 0 (-1) 1 m (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let D := max (m+2) M
  obtain ⟨N,hN⟩ := solve_slow_cut hw D
  let N' := max N D
  have hmD : m ≤ D := (by omega : m ≤ m+2).trans (le_max_left _ _)
  have hD' : D ≤ N' := le_max_right _ _
  refine ⟨N',hmD.trans hD',?_⟩
  intro S hS hR hMom
  have ok₂ (d : Input) (_ : S d) := epsPower_nonneg d 2 d.nonneg_B
  have okS (d : Input) (_ : S d) : 0 ≤ smallRate d := by simpa [smallRate,epsPower,uniform] using d.eps_pos.le
  have hR₀ : PolyField w S N' (epsPower 2 amp) (-2) 0 radius (residual w baseProfile) := by
    simpa [ready,nextOrders,show (2:ℝ)-4 = -2 by norm_num] using hR
  obtain ⟨g,hg,hcent,hper,hsol⟩ := hN
    (hR₀.mono (show N ≤ N' from le_max_left _ _) le_rfl le_rfl ok₂ (fun _ _ ↦ le_rfl))
    (fun j ↦ (hMom j).mono (show N ≤ N' from le_max_left _ _) le_rfl
      (fun d _ ↦ gPower_nonneg d 1 (epsPower_nonneg d 3 d.nonneg_B)) (fun _ _ ↦ le_rfl))
    (fun d hd u hu ↦ periodic_stage hw (hS d hd).1.2.smooth (smooth_full hw (hS d hd).1.2.correction) hu)
  have hg' := hg.trade_partial (j := 1) (by decide : 1 ≤ 2) (fun d _ ↦ d.nonneg_B)
  have hs : PolyField w S D smallRate 0 (-1) radius g := hg'.mono le_rfl (by norm_num) (by norm_num)
    (fun d _ ↦ epsPower_nonneg d _ d.nonneg_B) (fun d hd ↦
      mul_le_mul_of_nonneg_left (hS d hd).2.1 (pow_nonneg d.eps_pos.le _))
  have hΞ := small_input (fun d hd ↦ (hS d hd).1)
  have hMD : M ≤ D := le_max_right _ _
  obtain ⟨C,k,hC,hk,hInc⟩ := hM (fun d hd ↦ stageOK_mono (hS d hd).1 (hMD.trans hD'))
    (fun d hd ↦ Or.inl ((hS d hd).2.2 rfl)) ok₂
    (hΞ.mono (hMD.trans hD') le_rfl le_rfl okS (fun _ _ ↦ le_rfl))
    (hs.mono hMD le_rfl le_rfl okS (fun _ _ ↦ le_rfl))
    (hg.mono hMD le_rfl le_rfl ok₂ (fun _ _ ↦ le_rfl))
  have hLin := common_linear hw
    (hR₀.mono (hmD.trans hD') le_rfl le_rfl ok₂ (fun _ _ ↦ le_rfl))
    (hg.mono (show m+2 ≤ D from le_max_left _ _) le_rfl le_rfl ok₂ (fun _ _ ↦ le_rfl))
    (p := 0) le_rfl le_rfl (by norm_num) (by norm_num) ok₂ (fun d hd ↦ (hS d hd).1.1.time.2) hsol
  have hLin' := hLin.reindex (B := epsPower 3 amp)
    (fun d _ ↦ by dsimp [epsPower]; ring) (show (-2:ℝ)+1 = -1 by norm_num) (zero_add _)
  have hInc' := hInc.reindex (B := epsPower 3 amp) (fun d _ ↦ by dsimp [epsPower]; ring) rfl rfl
  refine ⟨g,C,k,hC,hk,⟨hcent,hper,?_⟩,?_,?_⟩
  · simpa only [Nat.sub_zero,Nat.cast_zero,neg_zero] using hg.mono hmD le_rfl le_rfl ok₂ (fun _ _ ↦ le_rfl)
  · exact (hΞ.mono (hmD.trans hD') le_rfl le_rfl okS (fun _ _ ↦ le_rfl)).add
      ((hs.mono hmD le_rfl le_rfl okS (fun _ _ ↦ le_rfl)).cut okS) okS
  · suffices H : PolyField w (fun d ↦ S d ∧ Gate C k d) m (epsPower 3 amp) (-1) 1 radius
        (residual w (baseProfile+cutCorrection g)) by simpa [ready,nextOrders,show (3:ℝ)-4 = -1 by norm_num,show (3:ℝ)-2 = 1 by norm_num] using H
    exact update_residual (hLin'.narrow (fun d hd ↦ hd.1)) hInc'
      (poly_zero (fun d _ ↦ epsPower_nonneg d 3 d.nonneg_B)) (fun d _ ↦ epsPower_nonneg d 3 d.nonneg_B)
      (fun _ _ _ _ _ ↦ (add_zero _).symm)

end GPFilament.EllipticBatch
