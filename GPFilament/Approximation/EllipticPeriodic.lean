/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.UpdateVortex
public import GPFilament.Approximation.Update

/-! # Translation invariance of the stage residual -/

@[expose] public noncomputable section

open Set Metric Function
open scoped ContDiff

namespace GPFilament.EllipticBatch

open ProfileUpdate

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

def shift (u : ℝ) (f : Family P) : Family P := fun v ↦ f (v.1+u,v.2)

def PeriodicOn (K : Set P) (V : Set ℝ²) (u : ℝ) (f : Family P) : Prop :=
  EqOn (uncurry (shift u f)) (uncurry f) (uSet K ×ˢ V)

theorem shift_D (K : Set P) (τ : P) (i : Direction) (u : ℝ) (f : Family P) :
    D K τ i (shift u f) = shift u (D K τ i f) := by
  funext v y
  cases i with
  | along =>
    change deriv (fun s : ℝ ↦ f (s+u,v.2) y) v.1 = deriv (fun s : ℝ ↦ f (s,v.2) y) (v.1+u)
    exact deriv_comp_add_const (fun s : ℝ ↦ f (s,v.2) y) u v.1
  | time => rfl
  | normal j => rfl

theorem PeriodicOn.D {K : Set P} {V : Set ℝ²} {u : ℝ} {f : Family P}
    (h : PeriodicOn K V u f) (hV : IsOpen V) (τ : P) (i : Direction) :
    PeriodicOn K V u (D K τ i f) := by
  unfold PeriodicOn
  rw [← shift_D]
  exact D_congr hV h τ i

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
theorem PeriodicOn.add {K : Set P} {V : Set ℝ²} {u : ℝ} {f g : Family P}
    (h : PeriodicOn K V u f) (hg : PeriodicOn K V u g) : PeriodicOn K V u (f+g) := by
  intro z hz
  exact congrArg₂ (·+·) (h hz) (hg hz)

theorem periodic_stage {w : ℝ → ℝ} (hw : IsVortexProfile w) {T : TubeCoefficients P}
    {K : Set P} {R u : ℝ} {κ Ξ : Family P} 
    (hκ : Smooth K (ball 0 R) κ) (hΞ : Smooth K (ball 0 R) Ξ)
    (hper : IsStagePeriodic T K R u κ Ξ) :
    PeriodicOn K (ball 0 R) u (stageResidual w T K κ Ξ) := by
  let V : Set ℝ² := ball 0 R
  let μ := κ+logFamily w Ξ
  let h := vortexFamily w+cutPart Ξ
  let F : Family P := fun v y ↦ Complex.exp (κ v y)*innerFactor w (Ξ v) y
  have hΞp : PeriodicOn K V u Ξ :=
    fun z hz ↦ (hper z.1.1 z.1.2 hz.1.2 z.2 hz.2).2.2.2.2.2
  have he (v : ℝ × P) (hv : v ∈ uSet K) (y : ℝ²) (hy : y ∈ V) :
      Complex.exp (κ (v.1+u,v.2) y) = Complex.exp (κ v y) := by
    obtain ⟨n,hn⟩ := (hper v.1 v.2 hv.2 y hy).2.2.2.2.1
    rw [hn,Complex.exp_add,show 2*↑Real.pi*(n:ℂ)*Complex.I = n*(2*↑Real.pi*Complex.I) by ring,
      Complex.exp_int_mul_two_pi_mul_I,mul_one]
  have hF : PeriodicOn K V u F := by
    intro z hz
    change Complex.exp (κ (z.1.1+u,z.1.2) z.2) * innerFactor w (Ξ (z.1.1+u,z.1.2)) z.2 =
      Complex.exp (κ z.1 z.2) * innerFactor w (Ξ z.1) z.2
    have H : Ξ (z.1.1+u,z.1.2) z.2 = Ξ z.1 z.2 := hΞp hz
    rw [he _ hz.1 _ hz.2]
    simp only [innerFactor,logPart,H]
  have hFs : Smooth K V F := by
    have hh : Smooth K V h := (hw.toGL.contDiff_vortex.comp contDiff_snd).contDiffOn.add (cutPart_smooth hΞ)
    have hμ : Smooth K V μ := hκ.add (logFamily_smooth hw isOpen_ball hΞ)
    change ContDiffOn ℝ ∞ (uncurry F) _
    refine (Complex.contDiff_exp.comp_contDiffOn hμ |>.mul hh).congr (fun z hz ↦ ?_)
    change Complex.exp (κ z.1 z.2)*innerFactor w (Ξ z.1) z.2 =
      Complex.exp (μ z.1 z.2)*h z.1 z.2
    simp only [innerFactor,μ,h,Pi.add_apply,logFamily,cutPart,vortexFamily,Complex.exp_add]
    ring
  intro z hz
  let v := z.1
  let v' := (v.1+u,v.2)
  let y := z.2
  have hv : v ∈ uSet K := hz.1
  have hv' : v' ∈ uSet K := ⟨mem_univ _,hv.2⟩
  have hy : y ∈ V := hz.2
  have h₁ (i : Direction) : D K T.τ i F v' y = D K T.τ i F v y := hF.D isOpen_ball _ i hz
  have h₂ (i j : Direction) : D K T.τ i (D K T.τ j F) v' y =
      D K T.τ i (D K T.τ j F) v y := ((hF.D isOpen_ball _ j).D isOpen_ball _ i) hz
  obtain ⟨ha,hm,hn,hb,_,_⟩ := hper v.1 v.2 hv.2 y hy
  have hop : op T K F v' y = op T K F v y := by
    unfold op secondSum firstSum
    simp only [h₁,h₂]
    simp only [v',ha,hm,hn,fun j ↦ (hb j).1,fun j ↦ (hb j).2]
  have hf : F v' y = F v y := hF hz
  have hμe : Complex.exp (κ v' y + logPart w (Ξ v') y) = Complex.exp (κ v y + logPart w (Ξ v) y) := by
    have h : Ξ v' y = Ξ v y := hΞp hz
    rw [Complex.exp_add,Complex.exp_add,he v hv y hy]
    simp only [logPart,h]
  change stageResidual w T K κ Ξ v' y = stageResidual w T K κ Ξ v y
  change (T.apply K F v' y + ((1-‖F v' y‖^2 : ℝ) : ℂ)*F v' y) / Complex.exp (κ v' y + logPart w (Ξ v') y) =
    (T.apply K F v y + ((1-‖F v y‖^2 : ℝ) : ℂ)*F v y) / Complex.exp (κ v y + logPart w (Ξ v) y)
  rw [apply_eq_op isOpen_ball hFs hv' hy,apply_eq_op isOpen_ball hFs hv hy,hop,hμe,hf]

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
theorem periodic_update {T : TubeCoefficients P} {K : Set P} {R u : ℝ} {κ Ξ f : Family P}
    (h : IsStagePeriodic T K R u κ Ξ) (hf : PeriodicOn K (ball 0 R) u f) :
    IsStagePeriodic T K R u κ (Ξ+f) := by
  intro s q hq y hy
  obtain ⟨a,b,c,d,e,H⟩ := h s q hq y hy
  refine ⟨a,b,c,d,e,?_⟩
  change Ξ (s+u,q) y+f (s+u,q) y=Ξ (s,q) y+f (s,q) y
  exact congrArg₂ (·+·) H (hf (x := ((s,q),y)) ⟨⟨mem_univ _,hq⟩,hy⟩)

end GPFilament.EllipticBatch
