/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.UpdateVortex
public import GPFilament.Approximation.EllipticFirstRadiative

/-! # Order-preserving bounds for individual radiative corrections -/

@[expose] public noncomputable section

open Set Metric Function
open scoped ContDiff

namespace GPFilament.EllipticBatch

open ProfileUpdate SymbolCalculus

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "Fields" => ProfileUpdate.Field

set_option maxHeartbeats 600000 in
/-- The higher-step proof with the orders supplied by the elliptic inverse. -/
theorem higher_step_orders {w : ℝ → ℝ} (hw : IsVortexProfile w) (n θ m : ℕ)
    (hn : 2 ≤ n) (hθ : θ ≤ 1) (hp : 1 ≤ n+θ-2) :
    ∃ N, m ≤ N ∧ ∀ {S : Input → Prop} {Ξ : Fields ℂ},
      (∀ d, S d → stageOK w N d ∧ d.B ≤ 1 ∧ (θ = 0 → d.T.σ = 0)) →
      PolyField w S N smallRate 0 (-1) radius Ξ →
      PolyField w S N (epsPower n amp) ((n:ℝ)-4+θ) ((n:ℝ)-2) radius (residual w Ξ) →
      ∃ (g : Fields ℂ) (C : ℝ) (k : ℕ), 1 ≤ C ∧ 1 ≤ k ∧
        SmoothCentered S g ∧ PeriodicFamily S Ξ g ∧
        PolyField w S m (epsPower n amp) ((n:ℝ)+θ-2) ((n:ℝ)-2) radius g ∧
        PolyField w S m smallRate 0 (-1) radius (Ξ+cutCorrection g) ∧
        PolyField w (fun d ↦ S d ∧ Gate C k d) m (epsPower (n+1) amp)
          ((n:ℝ)-3+θ) ((n:ℝ)-1) radius (residual w (Ξ+cutCorrection g)) := by
  let p := n+θ-2
  have hPn : (p:ℝ) = (n:ℝ)+θ-2 := by dsimp [p]; push_cast [Nat.cast_sub (show 2 ≤ n+θ by omega)]; ring
  have hQ : (n:ℝ)-2 ≤ p := by linarith
  have hθ' : (θ:ℝ) ≤ 1 := by exact_mod_cast hθ
  have hmax : max ((n:ℝ)-2) ((p:ℝ)-2) = (n:ℝ)-2 := max_eq_left (by linarith)
  have hp₁ : (p:ℝ)-1 = (n:ℝ)-3+θ := by linarith
  obtain ⟨M,hM⟩ := nonlinear_step hw (p:ℝ) ((n:ℝ)-2) ((n:ℝ)-3+θ) ((n:ℝ)-1) m
    (by linarith) (by linarith) (by linarith) (by linarith)
  let D := max (m+2) M
  obtain ⟨N,hN⟩ := solve_cut hw p ((n:ℝ)-2) hp hQ D
  let N' := max N D
  refine ⟨N',(show m ≤ D by dsimp [D]; omega).trans (le_max_right _ _),?_⟩
  intro S Ξ hS hΞ hR
  have okA (d : Input) (_ : S d) := epsPower_nonneg d n d.nonneg_B
  have okS (d : Input) (_ : S d) : 0 ≤ smallRate d := by simpa [smallRate,epsPower,uniform] using d.eps_pos.le
  have hN' : N ≤ N' := le_max_left _ _
  have hD' : D ≤ N' := le_max_right _ _
  have hMD : M ≤ D := le_max_right _ _
  have hmD : m ≤ D := (by omega : m ≤ m+2).trans (le_max_left _ _)
  have hres := (hR.mono hN' le_rfl le_rfl okA (fun _ _ ↦ le_rfl)).reindex
    (fun _ _ ↦ rfl) (by linarith : (n:ℝ)-4+θ = (p:ℝ)-2) rfl
  have hstage (d : Input) (hd : S d) (r : ℕ) (hr : r ≤ N') : stageOK w r d :=
    ⟨smallOperator_large hr le_rfl (hS d hd).1.1,smallBackground_large hr le_rfl (hS d hd).1.2⟩
  have hSmooth (d : Input) (hd : S d) : Smooth d.K (full d) (Ξ d) := by
    obtain ⟨_,_,_,_,H⟩ := pointwise_size hΞ
    exact smooth_full hw (H d hd)
  obtain ⟨g,hg,hcent,hper,hsol⟩ := hN okA hres (fun d hd u hu ↦
    periodic_stage hw (hS d hd).1.2.smooth (hSmooth d hd) hu)
  have hg := hg.reindex (fun _ _ ↦ rfl) rfl hmax
  have hOut : PolyField w S m (epsPower n amp) ((n:ℝ)+θ-2) ((n:ℝ)-2) radius g :=
    (hg.mono hmD le_rfl le_rfl okA (fun _ _ ↦ le_rfl)).reindex (fun _ _ ↦ rfl) hPn rfl
  have hs₀ := hg.trade_partial (j := n-1) (by omega) (fun d _ ↦ d.nonneg_B)
  have hs : PolyField w S D smallRate 0 (-1) radius g := by
    have hn' : (((n-1):ℕ):ℝ) = (n:ℝ)-1 := by exact_mod_cast Nat.cast_sub (show 1 ≤ n by omega)
    exact hs₀.mono le_rfl (by linarith) (by linarith)
      (fun d _ ↦ epsPower_nonneg d _ d.nonneg_B)
      (fun d hd ↦ by
        dsimp [epsPower,smallRate,uniform,amp]
        rw [show n-(n-1)=1 by omega,pow_one,mul_one]
        exact mul_le_of_le_one_right d.eps_pos.le (hS d hd).2.1)
  have hFit : ∀ d, S d → d.T.σ = 0 ∨ (n:ℝ)-2 ≤ (n:ℝ)-3+θ ∧ (p:ℝ) ≤ (n:ℝ)-1 := by
    intro d hd
    by_cases h : θ = 0
    · exact Or.inl ((hS d hd).2.2 h)
    · have h' : θ = 1 := by omega
      exact Or.inr ⟨by rw [h']; norm_num; linarith,by linarith⟩
  obtain ⟨C,k,hC,hk,hInc⟩ := hM (fun d hd ↦ hstage d hd M (hMD.trans hD')) hFit okA
    (hΞ.mono (hMD.trans hD') le_rfl le_rfl okS (fun _ _ ↦ le_rfl))
    (hs.mono hMD le_rfl le_rfl okS (fun _ _ ↦ le_rfl))
    (hg.mono hMD le_rfl le_rfl okA (fun _ _ ↦ le_rfl))
  have hLinear := common_linear hw
    (hR.mono (hmD.trans hD') le_rfl le_rfl okA (fun _ _ ↦ le_rfl))
    (hg.mono (show m+2 ≤ D from le_max_left _ _) le_rfl le_rfl okA (fun _ _ ↦ le_rfl))
    le_rfl hQ (by linarith) (by linarith) okA (fun d hd ↦ (hS d hd).1.1.time.2) hsol
  have H' := hLinear.reindex (B := epsPower (n+1) amp)
    (fun d _ ↦ by dsimp [epsPower]; rw [pow_succ]; ring) (by ring : (n:ℝ)-4+θ+1=(n:ℝ)-3+θ) (by ring : (n:ℝ)-2+1=(n:ℝ)-1)
  have I' := hInc.reindex (B := epsPower (n+1) amp)
    (fun d _ ↦ by dsimp [epsPower]; rw [pow_succ]; ring) rfl rfl
  let S' (d : Input) := S d ∧ Gate C k d
  have hZero : PolyField w S' m (epsPower (n+1) amp) ((n:ℝ)-3+θ) ((n:ℝ)-1) radius (fun _ _ _ ↦ 0) :=
    (FieldBound.of_symbol (fun d _ ↦ ⟨zero_symbol (epsPower_nonneg d _ d.nonneg_B),
      symbol_congr (zero_symbol (epsPower_nonneg d _ d.nonneg_B)) (fun _ _ ↦ by simp [uncurry,GLSolvability.psi]),
      symbol_congr (zero_symbol (epsPower_nonneg d _ d.nonneg_B)) (fun _ _ ↦ by simp [uncurry,GLSolvability.psi])⟩)).poly
  refine ⟨g,C,k,hC,hk,hcent,hper,hOut,?_,?_⟩
  · exact (hΞ.mono (hmD.trans hD') le_rfl le_rfl okS (fun _ _ ↦ le_rfl)).add
      ((hs.mono hmD le_rfl le_rfl okS (fun _ _ ↦ le_rfl)).cut okS) okS
  · exact update_residual (H'.narrow (fun d hd ↦ hd.1)) I' hZero
      (fun d _ ↦ epsPower_nonneg d _ d.nonneg_B) (fun _ _ _ _ _ ↦ (add_zero _).symm)

set_option maxHeartbeats 600000 in
/-- The initial radiative correction with its two decaying orders. -/
theorem first_radiative_orders {w : ℝ → ℝ} (hw : IsVortexProfile w) (m : ℕ) :
    ∃ N, m ≤ N ∧ ∀ {S : Input → Prop} {c : Fields ℝ},
      (∀ d, S d → StageData w N 1 d) →
      Estimate S N (fun _ ↦ univ) (gPower 1 amp) 0 c →
      FieldBound w S N (gPower 1 (epsPower 2 amp)) (-1) 0 radius (radiativeError w baseProfile c) →
      (∀ d v y, c d v y = c d v samplePoint) →
      ∃ (g : Fields ℂ) (C : ℝ) (k : ℕ), 1 ≤ C ∧ 1 ≤ k ∧
        SmoothCentered S g ∧ PeriodicFamily S baseProfile g ∧
        PolyField w S m (epsPower 1 amp) (-2) (-2) radius g ∧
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
  have hΨ : SmoothCentered S g ∧ PeriodicFamily S baseProfile g := by
    refine ⟨?_,?_⟩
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
  refine ⟨g,C,j,hC,hj,hΨ.1,hΨ.2,hg.mono hmN le_rfl le_rfl hA (fun _ _ ↦ le_rfl),?_,?_⟩
  · exact (hΞ.mono hmN le_rfl le_rfl okS (fun _ _ ↦ le_rfl)).add
      ((hs.mono hmN le_rfl le_rfl okS (fun _ _ ↦ le_rfl)).cut okS) okS
  · suffices H : PolyField w (fun d ↦ S d ∧ Gate C j d) m (epsPower 2 amp) (-1) 0 radius
        (residual w (baseProfile+cutCorrection g)) by simpa [ready,nextOrders,show (2:ℝ)-4+1 = -1 by norm_num,show (2:ℝ)-2 = 0 by norm_num] using H
    exact update_residual (hLin'.narrow (fun d hd ↦ hd.1)) hInc'
      ((hE.mono hmN le_rfl le_rfl (fun d _ ↦ epsPower_nonneg d 2 d.nonneg_B) (fun _ _ ↦ le_rfl)).narrow
        (fun d hd ↦ hd.1)) (fun d _ ↦ epsPower_nonneg d 2 d.nonneg_B)
      (fun d hd v hv y ↦ by change _ = f d v y+(residual w baseProfile d v y-f d v y); ring)

end GPFilament.EllipticBatch
