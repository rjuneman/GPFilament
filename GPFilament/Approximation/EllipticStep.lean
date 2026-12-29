/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.UpdateVortex
public import GPFilament.Approximation.EllipticPower

/-! # A single higher-order elliptic correction -/

@[expose] public noncomputable section

open Set Metric Function
open scoped ContDiff

namespace GPFilament.EllipticBatch

open ProfileUpdate SymbolCalculus

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "Fields" => ProfileUpdate.Field

def stageOK (w : ℝ → ℝ) (M : ℕ) (d : Input) : Prop :=
  IsSmallOperator M d.G d.ε d.K d.R d.T ∧ IsSmallBackground w M d.G d.ε d.K d.R d.κ d.Ξ

abbrev smallRate : Rate := epsPower 1 uniform

theorem small_input {w : ℝ → ℝ} {S : Input → Prop} {m : ℕ}
    (h : ∀ d, S d → stageOK w m d) :
    PolyField w S m smallRate 0 (-1) radius baseProfile := by
  refine ⟨1, FieldBound.of_symbol (fun d hd ↦ ?_)⟩
  have H := (h d hd).2.correction
  have eq : gPower 1 smallRate d = d.ε*d.G := by dsimp [gPower,smallRate,epsPower,uniform]; ring
  exact eq.symm ▸ H

theorem pointwise_size {w : ℝ → ℝ} {S : Input → Prop} {m : ℕ} {f : Fields ℂ}
    (h : PolyField w S m smallRate 0 (-1) radius f) :
    ∃ (C : ℝ) (k : ℕ), 1 ≤ C ∧ 1 ≤ k ∧
      ∀ d, S d → IsFieldSymbol w m (d.ε*Size C k d) 0 (-1) (uSet d.K) d.R (f d) := by
  obtain ⟨k,C,hC,H⟩ := h
  refine ⟨max C 1,max k 1,le_max_right _ _,le_max_right _ _,fun d hd ↦ ?_⟩
  refine field_mono_pointwise (H d hd) le_rfl ?_
  have h := size_mono hC (le_max_left C 1) (le_max_left k 1) d
  exact (by dsimp [gPower,smallRate,epsPower,uniform,Size]; ring :
    C*gPower k smallRate d = d.ε*Size C k d).le.trans (mul_le_mul_of_nonneg_left h d.eps_pos.le)

theorem smooth_full {w : ℝ → ℝ} {d : Input} {m : ℕ} {B a b : ℝ} {f : Family d.P}
    (hw : IsVortexProfile w) (h : IsFieldSymbol w m B a b (uSet d.K) d.R f) :
    Smooth d.K (full d) f := by
  let V := annulus radius d
  have hA := (Complex.ofRealCLM.contDiff.comp_contDiffOn h.phase.smooth).add
    ((contDiffOn_const (c := Complex.I)).mul (Complex.ofRealCLM.contDiff.comp_contDiffOn h.amplitude.smooth))
  have hW : Smooth d.K V (fun _ y ↦ Complex.I*GLSolvability.vortex w y) :=
    (contDiff_const.mul (hw.toGL.contDiff_vortex.comp contDiff_snd)).contDiffOn
  have hS : Smooth d.K V f := by
    refine (hW.mul hA).congr (fun z hz ↦ ?_)
    let ψ := psiFamily w f z.1 z.2
    have H : ((ψ.re : ℂ) + Complex.I*(ψ.im : ℂ)) = ψ := by rw [mul_comm]; exact Complex.re_add_im _
    change f z.1 z.2 = Complex.I*GLSolvability.vortex w z.2*((ψ.re : ℂ)+Complex.I*(ψ.im : ℂ))
    rw [H]
    have hn := hw.toGL.vortex_ne_zero (show z.2 ≠ 0 from fun e ↦ by
      have h := hz.2.1
      norm_num [e] at h)
    exact (mul_div_cancel₀ _ (mul_ne_zero Complex.I_ne_zero hn)).symm
  intro z hz
  by_cases hy : ‖z.2‖ < 5
  · have H := mem_ball_zero_iff.mpr hy
    exact (h.core.smooth z ⟨hz.1,H⟩).congr_set
      (prod_eventuallyEq isOpen_ball (core_full d) z.1 H)
  · have H : z.2 ∈ V := ⟨by linarith [le_of_not_gt hy],mem_ball_zero_iff.mp hz.2⟩
    exact (hS z ⟨hz.1,H⟩).congr_set
      (prod_eventuallyEq (annulus_open radius d) (fun _ hy ↦ mem_ball_zero_iff.mpr hy.2) z.1 H)

theorem invert_properties {w : ℝ → ℝ} {S : Input → Prop} {m : ℕ} {A : Rate} {a b : ℝ} {f : Fields ℂ}
    {I : planarSource →ₗ[ℝ] (ℝ² → ℂ)} (hw : IsVortexProfile w)
    (hI : ∀ h, ContDiff ℝ ∞ (I h) ∧ (∀ y, GLSolvability.linearizedOp w (I h) y = (h : ℝ² → ℂ) y) ∧ I h 0 = 0)
    (hF : FamilyInverse.SmoothFamilyInverse I)
    (h : FieldBound w S m A a b extended f) (h0 : Supported S f) :
    SmoothCentered S (invert I f) ∧
    ∀ d, S d → ∀ v ∈ uSet d.K, ∀ y, GLSolvability.linearizedOp w (invert I f d v) y = f d v y := by
  have hs (d : Input) (hd : S d) := global_smooth hw h h0 d hd
  have hE (d : Input) (hd : S d) (v : ℝ × d.P) (hv : v ∈ uSet d.K) :
      (asSource (f d v) : ℝ² → ℂ) = f d v := asSource_eq (source_mem (hs d hd) (h0 d hd) hv)
  refine ⟨fun d hd ↦ ⟨?_,fun v ↦ (hI (asSource (f d v))).2.2⟩,?_⟩
  · exact (hF ((convex_univ (𝕜 := ℝ) (E := ℝ)).prod d.scale.convex) d.unique
      ((hs d hd).congr (fun z hz ↦ congrFun (hE d hd z.1 hz.1) z.2))
      (fun v hv y hy ↦ (congrFun (hE d hd v hv) y).trans (h0 d hd v hv y hy))).1
  · intro d hd v hv y
    exact ((hI (asSource (f d v))).2.1 y).trans (congrFun (hE d hd v hv) y)

theorem linear_op_neg (w : ℝ → ℝ) (f : ℝ² → ℂ) (y : ℝ²) :
    GLSolvability.linearizedOp w (-f) y = -GLSolvability.linearizedOp w f y := by
  unfold GLSolvability.linearizedOp
  simp [InnerProductSpace.laplacian_neg]
  ring

theorem solve_cut {w : ℝ → ℝ} (hw : IsVortexProfile w) (p : ℕ) (q : ℝ)
    (hp : 1 ≤ p) (hq : q ≤ p) (m : ℕ) :
    ∃ N : ℕ, ∀ {S : Input → Prop} {A : Rate} {Ξ f : Fields ℂ},
      (∀ d, S d → 0 ≤ A d) →
      PolyField w S N A ((p:ℝ)-2) q radius f →
      (∀ d, S d → ∀ u, IsStagePeriodic d.T d.K d.R u d.κ (Ξ d) → PeriodicOn d.K (full d) u (f d)) →
      ∃ g : Fields ℂ, PolyField w S m A p (max q ((p:ℝ)-2)) radius g ∧
        SmoothCentered S g ∧ PeriodicFamily S Ξ g ∧
        (∀ d, S d → ∀ v ∈ uSet d.K, ∀ y, GLSolvability.linearizedOp w (g d v) y = -cutSource f d v y) := by
  obtain ⟨I,N,L,_,_,hI,hF,hB⟩ := inverse_rule hw p q hq m
  refine ⟨N,?_⟩
  intro S A Ξ f hA h hper
  obtain ⟨k,h⟩ := h
  have hAk (d : Input) (hd : S d) := gPower_nonneg d k (hA d hd)
  have hc := cutSource_bound h hAk
  have hInv := hB hAk hc (cutSource_supported f) (Or.inl hp)
  obtain ⟨l,hInv'⟩ := hInv.log_to_poly hAk
  have hBound : PolyField w S m A p (max q ((p:ℝ)-2)) radius (invert I (cutSource f)) :=
    ⟨l+k,hInv'.reindex (fun d hd ↦ by dsimp [gPower]; rw [pow_add]; ring) rfl rfl⟩
  obtain ⟨hs,hsol⟩ := invert_properties hw hI hF hc (cutSource_supported f)
  refine ⟨-invert I (cutSource f),hBound.neg hA,hs.neg,?_,?_⟩
  · intro d hd u hu z hz
    exact congrArg Neg.neg ((invert_periodic (I := I) (cutSource_periodic (hper d hd u hu))) hz)
  · intro d hd v hv y
    exact (linear_op_neg w _ y).trans (congrArg Neg.neg (hsol d hd v hv y))

theorem common_linear {w : ℝ → ℝ} {S : Input → Prop} {m : ℕ} {A : Rate}
    {a b α β p : ℝ} {f g : Fields ℂ} (hw : IsVortexProfile w)
    (hf : PolyField w S m A a b radius f) (hg : PolyField w S (m+2) A α β radius g)
    (ha : α ≤ p) (hb : β ≤ p) (hpa : p-2 ≤ a) (hpb : p-2 ≤ b)
    (hA : ∀ d, S d → 0 ≤ A d) (hτ : ∀ d, S d → ‖d.T.τ‖ ≤ 1)
    (hsol : ∀ d, S d → ∀ v ∈ uSet d.K, ∀ y, GLSolvability.linearizedOp w (g d v) y = -cutSource f d v y) :
    PolyField w S m (fun d ↦ d.ε*A d) (a+1) (b+1) radius (linearRemainder w f g) := by
  obtain ⟨k,H⟩ := hf
  obtain ⟨l,G⟩ := hg
  let i := max k l
  have hgrow (j : ℕ) (hj : j ≤ i) (d : Input) (hd : S d) : gPower j A d ≤ gPower i A d :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ d.scale.scales.1 hj) (hA d hd)
  have H' := H.mono le_rfl le_rfl le_rfl (fun d hd ↦ gPower_nonneg d k (hA d hd)) (hgrow k (le_max_left _ _))
  have G' := G.mono le_rfl le_rfl le_rfl (fun d hd ↦ gPower_nonneg d l (hA d hd)) (hgrow l (le_max_right _ _))
  exact ⟨i+1,(linear_cancel_bound hw H' G' ha hb hpa hpb
    (fun d hd ↦ gPower_nonneg d i (hA d hd)) hτ hsol).reindex
      (fun d hd ↦ by dsimp [gPower]; rw [pow_succ]; ring) rfl rfl⟩

theorem nonlinear_step {w : ℝ → ℝ} (hw : IsVortexProfile w) (a b p q : ℝ) (m : ℕ)
    (ha : a-1 ≤ p) (hb : b-1 ≤ p) (ha' : a-1 ≤ q) (hb' : b-1 ≤ q) :
    ∃ M, ∀ {S : Input → Prop} {A : Rate} {Ξ f : Fields ℂ},
      (∀ d, S d → stageOK w M d) →
      (∀ d, S d → d.T.σ = 0 ∨ b ≤ p ∧ a ≤ q) →
      (∀ d, S d → 0 ≤ A d) →
      PolyField w S M smallRate 0 (-1) radius Ξ →
      PolyField w S M smallRate 0 (-1) radius f →
      PolyField w S M A a b radius f →
      ∃ (C : ℝ) (k : ℕ), 1 ≤ C ∧ 1 ≤ k ∧
        PolyField w (fun d ↦ S d ∧ Gate C k d) m (fun d ↦ d.ε*A d) p q radius (increment w Ξ f) := by
  obtain ⟨M,j,H⟩ := update_rule hw a b p q m ha hb ha' hb'
  refine ⟨M,?_⟩
  intro S A Ξ f hS ht hA hΞ hsmall hbig
  have hn (d : Input) (_ : S d) : 0 ≤ smallRate d := by simpa [smallRate,epsPower,uniform] using d.eps_pos.le
  obtain ⟨C₀,k₀,hC₀,hk₀,H₀⟩ := pointwise_size hΞ
  obtain ⟨C₁,k₁,hC₁,hk₁,H₁⟩ := pointwise_size (hsmall.cut hn)
  let C := max C₀ C₁
  let k := max k₀ k₁
  let S' (d : Input) := S d ∧ Gate C k d
  let G := Size C k
  have hC : 1 ≤ C := hC₀.trans (le_max_left _ _)
  have hk : 1 ≤ k := hk₀.trans (le_max_left _ _)
  have hG (d : Input) := size_large hC hk d
  have hΞ' (d : Input) (hd : S' d) : IsFieldSymbol w M (d.ε*G d) 0 (-1) (uSet d.K) d.R (Ξ d) := field_mono_pointwise (H₀ d hd.1) le_rfl
    (mul_le_mul_of_nonneg_left (size_mono (zero_le_one.trans hC₀) (le_max_left C₀ C₁) (le_max_left k₀ k₁) d) d.eps_pos.le)
  have hf' (d : Input) (hd : S' d) : IsFieldSymbol w M (d.ε*G d) 0 (-1) (uSet d.K) d.R (cutCorrection f d) := field_mono_pointwise (H₁ d hd.1) le_rfl
    (mul_le_mul_of_nonneg_left (size_mono (zero_le_one.trans hC₁) (le_max_right C₀ C₁) (le_max_right k₀ k₁) d) d.eps_pos.le)
  obtain ⟨l,hφ⟩ := hbig.cut hA
  have H' := H (S := S') (G := G) (A := gPower l A)
    (fun d hd ↦ stageScale_large (hG d) hd.2)
    (fun d hd ↦ smallOperator_large le_rfl (hG d) (hS d hd.1).1)
    (fun d hd ↦ smallBackground_replace le_rfl (hG d) (hS d hd.1).2 (hΞ' d hd))
    (fun d hd ↦ ht d hd.1) (fun d hd ↦ gPower_nonneg d l (hA d hd.1)) hf'
    (hφ.narrow (fun d hd ↦ hd.1))
  refine ⟨C,k,hC,hk,k*j+l, H'.scale (c := C^j) (pow_nonneg (zero_le_one.trans hC) _) (fun d hd ↦ ?_)⟩
  dsimp [G,Size,gPower]
  rw [mul_pow,← pow_mul,pow_add]
  exact (by ring : _ = _).le

theorem update_residual {w : ℝ → ℝ} {S : Input → Prop} {m : ℕ} {A : Rate}
    {a b : ℝ} {Ξ f g e : Fields ℂ}
    (hl : PolyField w S m A a b radius (linearRemainder w f g))
    (hi : PolyField w S m A a b radius (increment w Ξ g))
    (he : PolyField w S m A a b radius e)
    (hA : ∀ d, S d → 0 ≤ A d)
    (heq : ∀ d, S d → ∀ v ∈ uSet d.K, ∀ y, residual w Ξ d v y = f d v y + e d v y) :
    PolyField w S m A a b radius (residual w (Ξ+cutCorrection g)) := by
  obtain ⟨k,H⟩ := (hl.add hi hA).add he hA
  have H' (d : Input) (hd : S d) (v : ℝ × d.P) (hv : v ∈ uSet d.K) (y : ℝ²) :
      (linearRemainder w f g+increment w Ξ g+e) d v y = residual w (Ξ+cutCorrection g) d v y := by
    change linearRemainder w f g d v y + increment w Ξ g d v y + e d v y = _
    unfold linearRemainder increment cutCorrection
    rw [heq d hd v hv y]
    ring
  exact ⟨k,H.congr (fun d hd z hz ↦ H' d hd z.1 hz.1 z.2)
    (fun d hd z hz ↦ H' d hd z.1 hz.1 z.2)⟩

theorem higher_step {w : ℝ → ℝ} (hw : IsVortexProfile w) (n θ m : ℕ)
    (hn : 2 ≤ n) (hθ : θ ≤ 1) (hp : 1 ≤ n+θ-2) :
    ∃ N, m ≤ N ∧ ∀ {S : Input → Prop} {Ξ : Fields ℂ},
      (∀ d, S d → stageOK w N d ∧ d.B ≤ 1 ∧ (θ = 0 → d.T.σ = 0)) →
      PolyField w S N smallRate 0 (-1) radius Ξ →
      PolyField w S N (epsPower n amp) ((n:ℝ)-4+θ) ((n:ℝ)-2) radius (residual w Ξ) →
      ∃ (g : Fields ℂ) (C : ℝ) (k : ℕ), 1 ≤ C ∧ 1 ≤ k ∧
        SmoothCentered S g ∧ PeriodicFamily S Ξ g ∧
        PolyField w S m (epsPower (2-θ) amp) 0 (-(θ:ℝ)) radius g ∧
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
  have hg₀ := hg.trade_partial (j := p) (by dsimp [p]; omega) (fun d _ ↦ d.nonneg_B)
  have hOut : PolyField w S m (epsPower (2-θ) amp) 0 (-(θ:ℝ)) radius g := by
    have H := hg₀.mono hmD le_rfl le_rfl (fun d _ ↦ epsPower_nonneg d _ d.nonneg_B) (fun _ _ ↦ le_rfl)
    exact H.reindex (fun d _ ↦ by rw [show n-p=2-θ by dsimp [p]; omega])
      (sub_self _) (by linarith)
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

end GPFilament.EllipticBatch
