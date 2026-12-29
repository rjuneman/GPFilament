/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.UpdateVortex
public import GPFilament.Approximation.EllipticRadiativeData

/-! # The initial step for radiative data -/

@[expose] public noncomputable section

open Set Metric Function InnerProductSpace
open scoped ContDiff InnerProductSpace Laplacian

namespace GPFilament.EllipticBatch

open ProfileUpdate SymbolCalculus

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "Fields" => ProfileUpdate.Field

theorem linear_op_real_mul (w : ℝ → ℝ) {f : ℝ² → ℂ} (hf : ContDiff ℝ ∞ f) (c : ℝ) (y : ℝ²) :
    GLSolvability.linearizedOp w (c • f) y = c • GLSolvability.linearizedOp w f y := by
  unfold GLSolvability.linearizedOp
  rw [laplacian_smul c (hf.contDiffAt.of_le (by simp))]
  simp only [Pi.smul_apply,real_inner_smul_right]
  simp only [Complex.real_smul,Complex.ofReal_mul]
  ring

theorem first_radiative {w : ℝ → ℝ} (hw : IsVortexProfile w) (m : ℕ) :
    ∃ N, m ≤ N ∧ ∀ {S : Input → Prop} {c : Fields ℝ},
      (∀ d, S d → StageData w N 1 d) →
      Estimate S N (fun _ ↦ univ) (gPower 1 amp) 0 c →
      FieldBound w S N (gPower 1 (epsPower 2 amp)) (-1) 0 radius (radiativeError w baseProfile c) →
      (∀ d v y, c d v y = c d v samplePoint) →
      ∃ (g : Fields ℂ) (C : ℝ) (k : ℕ), 1 ≤ C ∧ 1 ≤ k ∧
        output w S m 1 baseProfile g ∧
        PolyField w S m smallRate 0 (-1) radius (baseProfile+cutCorrection g) ∧
        ready w (fun d ↦ S d ∧ Gate C k d) m 2 1 (baseProfile+cutCorrection g) := by
  obtain ⟨M,hM⟩ := nonlinear_step hw (-2) (-2) (-1) 0 m
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let N := max (m+2) M
  have hmN : m ≤ N := (by omega : m ≤ m+2).trans (le_max_left _ _)
  have hMN : M ≤ N := le_max_right _ _
  refine ⟨N,hmN,?_⟩
  intro S c hS hc he hconst
  obtain ⟨⟨k,hfit⟩,hE⟩ := radiative_fit hw hc he hconst
  let R := fitted w baseProfile
  let A := epsPower 1 amp
  have hA (d : Input) (_ : S d) : 0 ≤ A d := epsPower_nonneg d 1 d.nonneg_B
  have hA' (d : Input) (hd : S d) := gPower_nonneg d k (hA d hd)
  have okS (d : Input) (_ : S d) : 0 ≤ smallRate d := by simpa [smallRate,epsPower,uniform] using d.eps_pos.le
  let f := scalarRadial w R
  let e := residual w baseProfile - f
  obtain ⟨P,hP,hO⟩ := radialProfile_order hw N
  have hRad := fixed_order_field (S := S) hw (radialProfile_smooth hw) hP (hO (-2)) radius
  have coeff {F : Fields ℂ} {a b : ℝ} (h : FieldBound w S N uniform a b radius F) :
      PolyField w S N A a b radius (fun d v y ↦ (R d v y : ℂ)*F d v y) :=
    ⟨k,(h.realMul (hfit.restrict core_open (fun _ ↦ subset_univ _))
      (hfit.restrict (annulus_open radius) (fun _ ↦ subset_univ _))
      (fun d hd ↦ by simpa only [uniform,mul_one] using hA' d hd)).reindex
      (fun _ _ ↦ mul_one _) rfl rfl⟩
  have hf : PolyField w S N A (-2) (-2) radius f := coeff hRad
  obtain ⟨F,hF,hFbound⟩ := radial_inverse w hw N (-2)
  let g : Fields ℂ := fun d v y ↦ (R d v y : ℂ)*F d y
  have hg : PolyField w S N A (-2) (-2) radius g := coeff (hFbound S)
  have hsol (d : Input) (hd : S d) (v : ℝ × d.P) (hv : v ∈ uSet d.K) (y : ℝ²) :
      GLSolvability.linearizedOp w (g d v) y = -cutSource f d v y := by
    change GLSolvability.linearizedOp w (R d v samplePoint • F d) y = _
    rw [linear_op_real_mul w (hF d).1,(hF d).2.2]
    simp only [Complex.real_smul,cutSource,f,scalarRadial,R,fitted]
    ring
  have hs : PolyField w S N smallRate 0 (-1) radius g := hg.mono le_rfl (by norm_num) (by norm_num)
    hA (fun d hd ↦ mul_le_mul_of_nonneg_left (hS d hd).2.1 (pow_nonneg d.eps_pos.le _))
  have hΞ := small_input (fun d hd ↦ (hS d hd).1)
  have hΨ : output w S m 1 baseProfile g := by
    refine ⟨?_,?_,?_⟩
    · intro d hd
      obtain ⟨C,hC,H⟩ := hfit
      have hR : ContDiffOn ℝ ∞ (uncurry (R d)) (uSet d.K ×ˢ univ) := (H d hd).smooth
      exact ⟨(Complex.ofRealCLM.contDiff.comp_contDiffOn hR).mul
        (((hF d).1.comp contDiff_snd).contDiffOn),fun v ↦ by simp [g,(hF d).2.1]⟩
    · intro d hd u hu z hz
      have hP := periodic_stage hw (hS d hd).1.2.smooth
        (smooth_full hw (hS d hd).1.2.correction) hu
      have he : residual w baseProfile d (z.1.1+u,z.1.2) samplePoint =
          residual w baseProfile d z.1 samplePoint :=
        hP (x := (z.1,samplePoint)) ⟨hz.1,mem_ball_zero_iff.mpr (by rw [norm_samplePoint]; linarith [radius_ge_twenty d])⟩
      change (sampleLinear w (residual w baseProfile d (z.1.1+u,z.1.2) samplePoint) : ℂ)*F d z.2 = _
      rw [he]
      rfl
    · exact hg.mono hmN (by norm_num) (by norm_num) hA (fun _ _ ↦ le_rfl)
  obtain ⟨C,j,hC,hj,hInc⟩ := hM (fun d hd ↦ stageOK_mono (hS d hd).1 hMN)
    (fun d hd ↦ Or.inr ⟨by norm_num,by norm_num⟩) hA
    (hΞ.mono hMN le_rfl le_rfl okS (fun _ _ ↦ le_rfl))
    (hs.mono hMN le_rfl le_rfl okS (fun _ _ ↦ le_rfl))
    (hg.mono hMN le_rfl le_rfl hA (fun _ _ ↦ le_rfl))
  have hLin := common_linear hw (hf.mono hmN le_rfl le_rfl hA (fun _ _ ↦ le_rfl))
    (hg.mono (show m+2 ≤ N from le_max_left _ _) le_rfl le_rfl hA (fun _ _ ↦ le_rfl))
    (p := -2) le_rfl le_rfl (by norm_num) (by norm_num) hA (fun d hd ↦ (hS d hd).1.1.time.2) hsol
  have hLin' := (hLin.reindex (B := epsPower 2 amp)
    (fun d _ ↦ by dsimp [A,epsPower]; ring) (show (-2:ℝ)+1 = -1 by norm_num) (show (-2:ℝ)+1 = -1 by norm_num)).mono
      le_rfl le_rfl (show (-1:ℝ) ≤ 0 by norm_num) (fun d _ ↦ epsPower_nonneg d 2 d.nonneg_B) (fun _ _ ↦ le_rfl)
  have hInc' := hInc.reindex (B := epsPower 2 amp) (fun d _ ↦ by dsimp [A,epsPower]; ring) rfl rfl
  refine ⟨g,C,j,hC,hj,hΨ,?_,?_⟩
  · exact (hΞ.mono hmN le_rfl le_rfl okS (fun _ _ ↦ le_rfl)).add
      ((hs.mono hmN le_rfl le_rfl okS (fun _ _ ↦ le_rfl)).cut okS) okS
  · suffices H : PolyField w (fun d ↦ S d ∧ Gate C j d) m (epsPower 2 amp) (-1) 0 radius
        (residual w (baseProfile+cutCorrection g)) by simpa [ready,nextOrders,show (2:ℝ)-4+1 = -1 by norm_num,show (2:ℝ)-2 = 0 by norm_num] using H
    exact update_residual (hLin'.narrow (fun d hd ↦ hd.1)) hInc'
      ((hE.mono hmN le_rfl le_rfl (fun d _ ↦ epsPower_nonneg d 2 d.nonneg_B) (fun _ _ ↦ le_rfl)).narrow
        (fun d hd ↦ hd.1)) (fun d _ ↦ epsPower_nonneg d 2 d.nonneg_B)
      (fun d hd v hv y ↦ by change _ = f d v y+(residual w baseProfile d v y-f d v y); ring)

end GPFilament.EllipticBatch
