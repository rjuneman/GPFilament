/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.WaveResidualData

@[expose] public noncomputable section

open Set Metric Function
open scoped ContDiff

namespace GPFilament.WaveResidual

open ProfileUpdate SymbolCalculus

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
variable {w : ℝ → ℝ} {k : ℕ} (d : Data P w k)

abbrev Data.gradLead (v : ℝ × (ℝ × P)) (y : ℝ²) :=
  pairFlat (d.jet d.W) (frozenNormals (d.jet (d.f d.a))) v y

def Data.radial (v : ℝ × (ℝ × P)) (y : ℝ²) : ℝ :=
  √2*d.ε*d.F d.J v 0*(1-w ‖y‖^2)

def Data.residual : Family (ℝ × P) := fun v y ↦
  let x := materialPoint d.ε d.γ d.e₁ d.e₂ v y
  let t := d.c*v.2.1
  let q := v.2.2
  difference d.ε (d.c*d.T) (d.U q) (d.a q) (d.H₁ q) (d.H₂ q) x t (d.mu v y) -
    (Complex.I*d.gradLead v y+Complex.I*d.W v y*(Complex.I*(d.radial v y : ℂ)))

abbrev Data.lap (v : ℝ × (ℝ × P)) (y : ℝ²) : ℝ :=
  (ProfileUpdate.op d.co d.S (d.f d.b) v y).re

abbrev Data.cross (v : ℝ × (ℝ × P)) (y : ℝ²) : ℝ :=
  -(symGamma d.co d.S (d.f d.a) (d.f d.b) v y).re

def Data.squares (v : ℝ × (ℝ × P)) (y : ℝ²) : ℝ :=
  ((symGamma d.co d.S (d.f d.a) (d.f d.a) v y).re-
    (symGamma d.co d.S (d.f d.b) (d.f d.b) v y).re)/2

abbrev Data.expTerm (v : ℝ × (ℝ × P)) (y : ℝ²) :=
  nonlinearity (d.q v y) (d.F d.b v y)

def Data.amp (v : ℝ × (ℝ × P)) (y : ℝ²) :=
  amplitudeRemainder d.ε (d.q v y) (w ‖y‖^2) (d.F d.H₂ v y) (d.F d.b v y)
    (d.F d.J v y) (d.F d.J v 0)

def Data.linearTail : Family (ℝ × P) := fun v y ↦
  let a := d.jet (d.f d.a)
  let W := d.jet d.W
  let Wl := logJets d.W W
  pairMetric d.co (d.jet d.mu) a v y+pairError d.co Wl a v y+pairFlat Wl (normalGap a) v y

abbrev Data.quot (f : Family (ℝ × P)) := outerQuotient d.co d.S d.mu d.W f

def Data.realOuter (v : ℝ × (ℝ × P)) (y : ℝ²) : ℝ :=
  (d.linearTail v y).re - (√2*d.ε/2)*(d.quot (d.f d.J) v y).im+d.cross v y

def Data.imagOuter (v : ℝ × (ℝ × P)) (y : ℝ²) : ℝ :=
  d.amp v y+d.lap v y+((d.quot (d.f d.b) v y).re+(d.linearTail v y).im)+d.squares v y+d.expTerm v y

theorem Data.pair_eq (f g : Family (ℝ × P)) :
    pairMetric d.co (d.jet f) (d.jet g) = symGamma d.co d.S f g :=
  pairMetric_eq_symGamma d.co d.S f g

theorem Data.bsmooth : Smooth d.S d.V (d.f d.b) := by
  rw [d.b_eq]
  exact combine_smooth d.Jjets.value.smooth d.Hjets.smooth _ _

theorem Data.amp_eq (v : ℝ × (ℝ × P)) (y : ℝ²) :
    -2*(d.q v y-1)*d.F d.b v y-d.radial v y = d.amp v y := by
  have H : d.F d.b v y = (d.F d.H₂ v y+√2*d.ε*d.F d.J v y)/2 := rfl
  rw [Data.radial,Data.amp,H,amplitude_remainder_eq]

theorem Data.outer_eq (hw : IsVortexProfile w) :
    EqOn (uncurry d.residual)
      (uncurry fun v y ↦ Complex.I*d.W v y*(d.realOuter v y+Complex.I*(d.imagOuter v y : ℂ)))
      (uSet d.S ×ˢ d.V₁) := by
  intro z hz
  have iz := d.V₁_sub hz.2
  obtain ⟨hμ,hh,hU,he⟩ := d.background hw
  have he' : EqOn (uncurry (materialFamily d.ε d.c d.γ d.e₁ d.e₂ d.U))
      (uncurry fun v y ↦ Complex.exp (d.mu v y)*d.W v y) (uSet d.S ×ˢ d.V₁) := by
    intro z hz
    exact (he (x := z) ⟨hz.1,d.V₁_sub hz.2⟩).trans
      (congrArg (Complex.exp (d.mu z.1 z.2)*·) (d.hout (x := z) hz))
  have hW : Smooth d.S d.V₁ d.W := (hw.toGL.contDiff_vortex.comp contDiff_snd).contDiffOn
  have hn : d.W z.1 z.2 ≠ 0 := hw.toGL.vortex_ne_zero (by intro e; have H := hz.2.1; norm_num [e] at H)
  have H := material_outer_model d.scale.scales.2.1 d.hc d.hT d.scale.unique d.Usmooth d.aphysical d.Jphysical d.Hsmooth
    d.V₁_open (hμ.mono (prod_mono_right d.V₁_sub)) hW he' hz.1 hz.2 hn (d.transport z.1 hz.1 z.2 iz)
    hU d.ajets.value.smooth d.Jjets.value.smooth d.bsmooth (d.wave z.1 hz.1 z.2 iz)
  change difference d.ε (d.c*d.T) (d.U z.1.2.2) (d.a z.1.2.2) (d.H₁ z.1.2.2) (d.H₂ z.1.2.2)
      (materialPoint d.ε d.γ d.e₁ d.e₂ z.1 z.2) (d.c*z.1.2.1) (d.mu z.1 z.2) =
    Complex.I*d.W z.1 z.2*
      (((d.quot (d.f d.a) z.1 z.2).re-(√2*d.ε/2)*(d.quot (d.f d.J) z.1 z.2).im+d.cross z.1 z.2 : ℝ) +
        Complex.I*((-2*(d.q z.1 z.2-1)*d.F d.b z.1 z.2+d.lap z.1 z.2+(d.quot (d.f d.b) z.1 z.2).re+
          (d.quot (d.f d.a) z.1 z.2).im+d.squares z.1 z.2+d.expTerm z.1 z.2 : ℝ) : ℂ)) at H
  have Ho : d.quot (d.f d.a) z.1 z.2 = pairMetric d.co (d.jet d.W) (d.jet (d.f d.a)) z.1 z.2 / d.W z.1 z.2 +
      pairMetric d.co (d.jet d.mu) (d.jet (d.f d.a)) z.1 z.2 := by
    rw [d.pair_eq,d.pair_eq]
    rfl
  rw [Ho] at H
  have Hb : d.F d.b z.1 z.2 = (d.F d.H₂ z.1 z.2+√2*d.ε*d.F d.J z.1 z.2)/2 := rfl
  have E := exterior_leading_split d.co d.W (d.jet d.W) (d.jet d.mu) (d.jet (d.f d.a)) z.1 z.2
    d.ε (d.q z.1 z.2) (w ‖z.2‖^2) (d.F d.H₂ z.1 z.2) (d.F d.J z.1 z.2) (d.F d.J z.1 0)
    (-(√2*d.ε/2)*(d.quot (d.f d.J) z.1 z.2).im+d.cross z.1 z.2)
    (d.lap z.1 z.2+(d.quot (d.f d.b) z.1 z.2).re+d.squares z.1 z.2+d.expTerm z.1 z.2) hn
  simp only [← Hb] at E
  change d.residual z.1 z.2 = _
  dsimp only [Data.residual,uncurry]
  rw [H]
  simp only [Data.realOuter,Data.imagOuter,Data.radial,Data.amp,Data.linearTail]
  push_cast at E ⊢
  linear_combination E

def Data.spatialCore : Family (ℝ × P) := fun v y ↦
  let a := d.jet (d.f d.a)
  let b := d.jet (d.f d.b)
  let W := d.jet d.W
  let l := fun j v y ↦ Complex.I*a j v y-b j v y
  Complex.I*(pairError d.co W a v y+pairFlat W (normalGap a) v y)
    -pairMetric d.co W b v y+pairMetric d.co (d.jet (cutPart d.Ξ)) l v y+
      d.h v y*pairMetric d.co (d.jet d.mu) l v y

def Data.coreTerm : Family (ℝ × P) := fun v y ↦ d.spatialCore v y+
  Complex.I*d.h v y*(d.cross v y+Complex.I*((d.amp v y+d.lap v y+d.squares v y+d.expTerm v y : ℝ) : ℂ))+
  Complex.I*cutPart d.Ξ v y*(Complex.I*(d.radial v y : ℂ))

theorem Data.core_eq (hw : IsVortexProfile w) :
    EqOn (uncurry d.residual) (uncurry d.coreTerm) (uSet d.S ×ˢ d.V₀) := by
  intro z hz
  have iz := d.V₀_sub hz.2
  obtain ⟨hμ,hh,hU,he⟩ := d.background hw
  have hcut : Smooth d.S d.V₀ (cutPart d.Ξ) :=
    (cutPart_smooth (background_smooth hw d.bg)).mono (prod_mono_right d.V₀_sub)
  have hW : Smooth d.S d.V₀ d.W := (hw.toGL.contDiff_vortex.comp contDiff_snd).contDiffOn
  have ha := d.ajets.value.smooth.mono (prod_mono_right d.V₀_sub)
  have hb := d.bsmooth.mono (prod_mono_right d.V₀_sub)
  have hl (i : Direction) :
      d.jet (fun v y ↦ Complex.I*d.f d.a v y-d.f d.b v y) i z.1 z.2 =
        Complex.I*d.jet (d.f d.a) i z.1 z.2-d.jet (d.f d.b) i z.1 z.2 := by
    have H := D_combine d.scale.unique isOpen_ball ha hb Complex.I (-1) d.co.τ i
    have E : EqOn (uncurry fun v y ↦ Complex.I*d.f d.a v y-d.f d.b v y)
        (uncurry (combine Complex.I (-1) (d.f d.a) (d.f d.b))) (uSet d.S ×ˢ d.V₀) :=
      fun z hz ↦ by simp [uncurry,combine,sub_eq_add_neg]
    have H' := (D_congr isOpen_ball E d.co.τ i hz).trans (H hz)
    simpa [uncurry,combine,sub_eq_add_neg] using H'
  have H := material_core_model d.scale.scales.2.1 d.hc d.hT d.scale.unique d.Usmooth d.aphysical d.Jphysical d.Hsmooth
    isOpen_ball (hμ.mono (prod_mono_right d.V₀_sub)) (hh.mono (prod_mono_right d.V₀_sub))
    (he.mono (prod_mono_right d.V₀_sub)) hz.1 hz.2 (d.transport z.1 hz.1 z.2 iz) hU
    d.ajets.value.smooth d.Hjets.smooth d.bsmooth d.hzero (d.wave z.1 hz.1 z.2 iz)
  let l : Family (ℝ × P) := fun v y ↦ Complex.I*d.f d.a v y-d.f d.b v y
  change difference d.ε (d.c*d.T) (d.U z.1.2.2) (d.a z.1.2.2) (d.H₁ z.1.2.2) (d.H₂ z.1.2.2)
      (materialPoint d.ε d.γ d.e₁ d.e₂ z.1 z.2) (d.c*z.1.2.1) (d.mu z.1 z.2) =
    symGamma d.co d.S d.h l z.1 z.2 + d.h z.1 z.2 * symGamma d.co d.S d.mu l z.1 z.2 +
      Complex.I*d.h z.1 z.2*(d.cross z.1 z.2+Complex.I*
        ((-2*(d.q z.1 z.2-1)*d.F d.b z.1 z.2+d.lap z.1 z.2+d.squares z.1 z.2+d.expTerm z.1 z.2 : ℝ) : ℂ)) at H
  rw [← d.pair_eq,← d.pair_eq] at H
  have Hjet (i : Direction) : d.jet d.h i z.1 z.2 = d.jet d.W i z.1 z.2+d.jet (cutPart d.Ξ) i z.1 z.2 :=
    D_add d.scale.unique isOpen_ball hW hcut hz.1 hz.2 d.co.τ i
  have E := core_gradient_split d.co d.h (d.jet d.W) (d.jet (cutPart d.Ξ)) (d.jet d.mu)
    (d.jet (d.f d.a)) (d.jet (d.f d.b)) z.1 z.2
  change d.residual z.1 z.2 = d.coreTerm z.1 z.2
  dsimp only [Data.residual,uncurry]
  rw [H]
  have hl' (i : Direction) : d.jet l i z.1 z.2 =
      Complex.I*d.jet (d.f d.a) i z.1 z.2-d.jet (d.f d.b) i z.1 z.2 := hl i
  simp only [pairMetric,pairFlat,pairError,secondTail,Hjet,hl'] at E ⊢
  have Hr := core_radial_split (d.h z.1 z.2) (d.W z.1 z.2) (d.cross z.1 z.2)
    (-2*(d.q z.1 z.2-1)*d.F d.b z.1 z.2+d.lap z.1 z.2+d.squares z.1 z.2+d.expTerm z.1 z.2)
    (d.radial z.1 z.2)
  have hc : d.h z.1 z.2-d.W z.1 z.2 = cutPart d.Ξ z.1 z.2 := by
    change d.W z.1 z.2+cutPart d.Ξ z.1 z.2-d.W z.1 z.2 = _
    ring
  rw [hc] at Hr
  dsimp only [Data.coreTerm,Data.spatialCore,Data.gradLead,pairMetric,pairFlat,pairError,secondTail] at E ⊢
  have HA := congrArg Complex.ofReal (d.amp_eq z.1 z.2)
  push_cast at Hr HA ⊢
  linear_combination E + Hr + Complex.I*d.h z.1 z.2*Complex.I*HA

end GPFilament.WaveResidual
