/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.UpdateVortex
public import GPFilament.Approximation.EllipticRates

/-! # The planar equation after inserting the matching cutoff -/

@[expose] public noncomputable section

open Set Metric Function Filter InnerProductSpace
open scoped ContDiff InnerProductSpace Laplacian Topology

namespace GPFilament.EllipticBatch

open ProfileUpdate SymbolCalculus

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "Fields" => ProfileUpdate.Field

def halfCut : Fields ℂ := fun d _ y ↦ matchingCutoff (d.R/2) y

def cutoffError (f : Fields ℂ) : Fields ℂ :=
  fun d v y ↦ f d v y * op flat d.K (halfCut d) v y + symGamma flat d.K (halfCut d) (f d) v y

def linearRemainder (w : ℝ → ℝ) (f g : Fields ℂ) : Fields ℂ :=
  fun d v y ↦ f d v y + GLSolvability.linearizedOp w (cutProfile d.R (g d) v) y

theorem linear_cut_eq {w : ℝ → ℝ} (d : Input) {V : Set ℝ²} (hV : IsOpen V)
    {f : Fields ℂ} (hs : Smooth d.K V (f d)) {v : ℝ × d.P} (hv : v ∈ uSet d.K)
    {y : ℝ²} (hy : y ∈ V) :
    GLSolvability.linearizedOp w (cutProfile d.R (f d) v) y =
      halfCut d v y * GLSolvability.linearizedOp w (f d v) y + cutoffError f d v y := by
  have hc : Smooth d.K V (halfCut d) :=
    (Complex.ofRealCLM.contDiff.comp ((Matching.cutoff_smooth _).comp contDiff_snd)).contDiffOn
  have H := op_mul (T := flat) d.scale.unique hV hc hs hv hy
  rw [op_flat hV (hc.mul hs) hv hy,op_flat hV hs hv hy] at H
  unfold GLSolvability.linearizedOp cutoffError
  change Δ ((halfCut d * f d) v) y + _ - _ = _
  rw [H]
  simp only [cutProfile,halfCut]
  simp only [← Complex.real_smul,real_inner_smul_right]
  simp only [Complex.real_smul]
  push_cast
  ring

theorem shell_original {w : ℝ → ℝ} {S : Input → Prop} {m : ℕ} {A : Rate} {a b p : ℝ} {f : Fields ℂ}
    (hw : IsVortexProfile w) (h : FieldBound w S m A a b radius f) (ha : a ≤ p) (hb : b ≤ p)
    (hA : ∀ d, S d → 0 ≤ A d) : Estimate S m shell A p f := by
  obtain ⟨_,H₁,H₂⟩ := h.components
  have H := from_components shell_open
    (((H₁.restrict shell_open shell_annulus).order ha hA))
    (((H₂.restrict shell_open shell_annulus).order hb hA))
  have hW := ((outerW_bound (S := S) (m := m) hw).restrict shell_open shell_outer).scalar shell_open Complex.I
  refine ((Estimate.mul shell_open hW H).reindex (fun _ _ ↦ one_mul _) (zero_add _)).congr (fun d hd z hz ↦ ?_)
  change Complex.I*GLSolvability.vortex w z.2*(f d z.1 z.2/(Complex.I*GLSolvability.vortex w z.2)) = f d z.1 z.2
  have hy : z.2 ≠ 0 := by
    intro hy
    have H := (shell_outer d hz.2).1
    norm_num [hy] at H
  exact mul_div_cancel₀ _ (mul_ne_zero Complex.I_ne_zero (hw.toGL.vortex_ne_zero hy))

theorem shell_normalize {w : ℝ → ℝ} {S : Input → Prop} {m : ℕ} {A : Rate} {a : ℝ} {f : Fields ℂ}
    (hw : IsVortexProfile w) (h : Estimate S m shell A a f) :
    Estimate S m shell A a (fun d ↦ psiFamily w (f d)) := by
  have hW := ((outerWinv_bound (S := S) (m := m) hw).restrict shell_open shell_outer).scalar shell_open (-Complex.I)
  refine ((Estimate.mul shell_open h hW).reindex (fun _ _ ↦ mul_one _) (add_zero _)).congr (fun d hd z hz ↦ ?_)
  change f d z.1 z.2*(-Complex.I*(GLSolvability.vortex w z.2)⁻¹) =
    f d z.1 z.2/(Complex.I*GLSolvability.vortex w z.2)
  rw [div_eq_mul_inv,mul_inv,show (Complex.I : ℂ)⁻¹ = -Complex.I from RCLike.inv_I]

theorem cutoffError_bound {w : ℝ → ℝ} {S : Input → Prop} {m : ℕ} {A : Rate}
    {a b p : ℝ} {f : Fields ℂ}
    (hw : IsVortexProfile w) (h : FieldBound w S (m+2) A a b radius f) (ha : a ≤ p) (hb : b ≤ p)
    (hA : ∀ d, S d → 0 ≤ A d) (hτ : ∀ d, S d → ‖d.T.τ‖ ≤ 1) :
    Estimate S m shell A (p-2) (fun d ↦ psiFamily w (cutoffError f d)) := by
  have h₀ := shell_original hw h ha hb hA
  have hcR := cutoff_bound (S := S) (m := m+2) shell_open
    (fun d y hy ↦ by linarith [hy.2,radius_pos d]) (1/2) (by norm_num)
  have hc := (hcR.linear shell_open Complex.ofRealCLM).congr
    (g := halfCut) (fun d _ z _ ↦ by simp [uncurry,halfCut,div_eq_mul_inv,mul_comm (d.R)])
  have hU (d : Input) (_ : S d) : 0 ≤ uniform d := zero_le_one
  have down {B : Rate} {q : ℝ} {g : Fields ℂ} {n : ℕ}
      (h : Estimate S (m+2) shell B q g) (hn : n ≤ m+2) (hB : ∀ d, S d → 0 ≤ B d) :
      Estimate S n shell B q g := h.mono hn le_rfl hB (fun _ _ ↦ le_rfl)
  have hc₁ (i : Fin 2) := (Estimate.derivative shell_open (down hc (show m+1 ≤ m+2 by omega) hU)
    hU hτ (.normal i)).reindex (fun _ _ ↦ rfl)
      (show (0:ℝ)-(Direction.normal i).normalCount = 0-1 by simp [Direction.normalCount])
  have hf₁ (i : Fin 2) := (Estimate.derivative shell_open (down h₀ (show m+1 ≤ m+2 by omega) hA)
    hA hτ (.normal i)).reindex (fun _ _ ↦ rfl)
      (show p-(Direction.normal i).normalCount = p-1 by simp [Direction.normalCount])
  have hc₂ (i : Fin 2) := (Estimate.derivative shell_open
    ((Estimate.derivative (m := m+1) shell_open hc hU hτ (.normal i))) hU hτ (.normal i)).reindex
      (fun _ _ ↦ rfl) (show (0:ℝ)-(Direction.normal i).normalCount-(Direction.normal i).normalCount = -2 by simp [Direction.normalCount]; ring)
  have hΔ := (Estimate.sum shell_open (fun i (_ : i ∈ (Finset.univ : Finset (Fin 2))) ↦ hc₂ i) hU).congr
    (g := fun d ↦ op flat d.K (halfCut d)) (fun d _ z _ ↦ by simp [uncurry,op,secondSum,firstSum,flat,D])
  have h₁ := (Estimate.mul shell_open (down h₀ (show m ≤ m+2 by omega) hA) hΔ).reindex
    (fun _ _ ↦ mul_one _) (show p+(-2)=p-2 by ring)
  have h₂ := (flatGamma_bound shell_open hU hA hc₁ hf₁).reindex
    (fun _ _ ↦ one_mul _) (show 0+p-2=p-2 by ring)
  have h₃ := (flatGamma_bound shell_open hA hU hf₁ hc₁).reindex
    (fun _ _ ↦ mul_one _) (show p+0-2=p-2 by ring)
  exact shell_normalize hw (((h₁.add shell_open h₂).add shell_open h₃).congr
    (fun d _ z _ ↦ by simp [uncurry,cutoffError,symGamma,add_assoc]))

theorem linear_cancel_bound {w : ℝ → ℝ} {S : Input → Prop} {m : ℕ} {A : Rate}
    {a b α β p : ℝ} {f g : Fields ℂ} (hw : IsVortexProfile w)
    (hf : FieldBound w S m A a b radius f)
    (hg : FieldBound w S (m+2) A α β radius g)
    (ha : α ≤ p) (hb : β ≤ p) (hpa : p-2 ≤ a) (hpb : p-2 ≤ b)
    (hA : ∀ d, S d → 0 ≤ A d) (hτ : ∀ d, S d → ‖d.T.τ‖ ≤ 1)
    (hsol : ∀ d, S d → ∀ v ∈ uSet d.K, ∀ y, GLSolvability.linearizedOp w (g d v) y = -cutSource f d v y) :
    FieldBound w S m (fun d ↦ d.ε*d.G*A d) (a+1) (b+1) radius (linearRemainder w f g) := by
  have hs (d : Input) (hd : S d) : Smooth d.K (shell d) (g d) := by
    obtain ⟨C,hC,H⟩ := shell_original hw hg ha hb hA
    exact (H d hd).smooth
  have hEq (d : Input) (hd : S d) (v : ℝ × d.P) (hv : v ∈ uSet d.K)
      (y : ℝ²) (hy : y ∈ shell d) :
      linearRemainder w f g d v y =
        ((1-matchingCutoff (d.R/2) y*matchingCutoff d.R y : ℝ) : ℂ)*f d v y + cutoffError g d v y := by
    unfold linearRemainder
    rw [linear_cut_eq d (shell_open d) (hs d hd) hv hy, hsol d hd v hv y]
    simp only [cutSource,halfCut,Complex.ofReal_sub,Complex.ofReal_one,Complex.ofReal_mul]
    ring
  have hC := cutoffError_bound hw hg ha hb hA hτ
  have hc₁ := cutoff_bound (S := S) (m := m) shell_open
    (fun d y hy ↦ by linarith [hy.2,radius_pos d]) (1/2) (by norm_num)
  have hc₂ := cutoff_bound (S := S) (m := m) shell_open
    (fun d y hy ↦ by linarith [hy.2,radius_pos d]) 1 one_pos
  have hc := ((Estimate.mul_real shell_open hc₁ hc₂).reindex (fun _ _ ↦ mul_one _) (zero_add _)).linear
    shell_open (-ContinuousLinearMap.id ℝ ℝ)
  have hh := ((Estimate.const (S := S) (m := m) (V := shell) (1:ℝ)).add shell_open hc).congr
    (g := fun d _ y ↦ 1-matchingCutoff (d.R/2) y*matchingCutoff d.R y)
    (fun d _ z _ ↦ by simp [uncurry,sub_eq_add_neg,div_eq_mul_inv,mul_comm (d.R)])
  obtain ⟨_,hF₁,hF₂⟩ := hf.components
  have h₁ := (Estimate.mul_real shell_open hh (hF₁.restrict shell_open shell_annulus)).reindex
    (fun _ _ ↦ one_mul _) (zero_add _)
  have h₂ := (Estimate.mul_real shell_open hh (hF₂.restrict shell_open shell_annulus)).reindex
    (fun _ _ ↦ one_mul _) (zero_add _)
  have hR₁ := ((hC.linear shell_open Complex.reCLM).order hpa hA)
  have hR₂ := ((hC.linear shell_open Complex.imCLM).order hpb hA)
  have hPhase := (h₁.add shell_open hR₁).congr
    (g := fun d v y ↦ (psiFamily w (linearRemainder w f g d) v y).re)
    (fun d hd z hz ↦ by
      change _ = (linearRemainder w f g d z.1 z.2/(Complex.I*GLSolvability.vortex w z.2)).re
      rw [hEq d hd z.1 hz.1 z.2 hz.2,add_div,mul_div_assoc,Complex.add_re,Complex.mul_re]
      simp [uncurry,psiFamily,GLSolvability.psi])
  have hAmp := (h₂.add shell_open hR₂).congr
    (g := fun d v y ↦ (psiFamily w (linearRemainder w f g d) v y).im)
    (fun d hd z hz ↦ by
      change _ = (linearRemainder w f g d z.1 z.2/(Complex.I*GLSolvability.vortex w z.2)).im
      rw [hEq d hd z.1 hz.1 z.2 hz.2,add_div,mul_div_assoc,Complex.add_im,Complex.mul_im]
      simp [uncurry,psiFamily,GLSolvability.psi])
  refine join_zero_inside (shell_trade hPhase hA) (shell_trade hAmp hA) ?_
    (fun d hd ↦ mul_nonneg (okSmall d) (hA d hd))
  intro d hd v hv y hy
  have hhy (x : ℝ²) (hx : x ∈ inside d) : ‖x‖ < d.R/3 := mem_ball_zero_iff.mp hx
  have he : cutProfile d.R (g d) v =ᶠ[𝓝 y] g d v := by
    filter_upwards [isOpen_ball.mem_nhds hy] with x hx
    have h := Matching.cutoff_one (show 0 < d.R/2 by linarith [radius_pos d])
      (show ‖x‖ ≤ 7/8*(d.R/2) by linarith [hhy x hx,radius_pos d])
    simp [cutProfile,h]
  have hel : GLSolvability.linearizedOp w (cutProfile d.R (g d) v) y =
      GLSolvability.linearizedOp w (g d v) y := by
    unfold GLSolvability.linearizedOp
    simp only [laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
    rw [(he.iteratedFDeriv ℝ 2).eq_of_nhds,he.eq_of_nhds]
  have hχ := Matching.cutoff_one (radius_pos d)
    (show ‖y‖ ≤ 7/8*d.R by linarith [hhy y hy,radius_pos d])
  rw [linearRemainder,hel,hsol d hd v hv y]
  simp [cutSource,hχ]

end GPFilament.EllipticBatch
