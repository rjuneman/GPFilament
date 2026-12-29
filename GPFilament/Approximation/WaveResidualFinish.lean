/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.WaveResidualCoreJets
public import GPFilament.Approximation.WaveResidualOuter
public import GPFilament.Approximation.WaveResidualSources

@[expose] public noncomputable section

open Set Metric Function

namespace GPFilament.WaveResidual

open ProfileUpdate SymbolCalculus

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
variable {w : ℝ → ℝ} {k : ℕ} (d : Data P w k)

theorem CoreJets.mono {d : Data P w k} {B C : ℝ} (h : CoreJets d B) (hBC : B ≤ C) :
    CoreJets d C := by
  have hε := d.scale.scales.2.1.le
  have hG := zero_le_one.trans d.scale.scales.1
  have h₁ := mul_le_mul_of_nonneg_right hBC hG
  have h₂ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hBC hε) hG
  exact ⟨h.cut.mono (fun _ _ ↦ h₂),h.h.mono (fun _ _ ↦ hBC),h.W₀,
    fun j ↦ (h.W₁ j).mono (fun _ _ ↦ hBC),h.u₀.mono (fun _ _ ↦ h₁),
    fun j ↦ (h.u₁ j).mono (fun _ _ ↦ h₂),h.μ₀.mono (fun _ _ ↦ h₁),fun j ↦ (h.μ₁ j).mono (fun _ _ ↦ h₂)⟩

theorem Data.core_radial_size {B : ℝ} (hB : d.C ≤ B) (hc : CoreJets d B)
    (hm : MassEnvelopes d d.V₀ B) :
    Envelope k (uSet d.S) d.V₀
      (fun v y ↦ Complex.I*cutPart d.Ξ v y*(Complex.I*(d.radial v y : ℂ)))
      (fun _ ↦ 14*(2:ℝ)^(2*k)*B^3*d.G*d.ε^2*d.A) := by
  have hu : UniqueDiffOn ℝ (uSet d.S) := uniqueDiffOn_univ.prod d.scale.unique
  have hε := d.scale.scales.2.1
  have hG := zero_le_one.trans d.scale.scales.1
  have hA := d.hA
  have hBg := zero_le_one.trans (d.hC.trans hB)
  have hJ := (d.Jjets.restrict isOpen_ball d.V₀_sub).mono (k' := k) (by omega) hε.le hA hB
  have hv := (Envelope.ofSymbol hJ.value).re hu isOpen_ball
  let L : ℝ →L[ℝ] ℝ := (-1:ℝ) • ContinuousLinearMap.id ℝ ℝ
  have hg := ((Envelope.ofSymbol hJ.gap).re hu isOpen_ball).linear hu isOpen_ball L
  have hL : ‖L‖ = 1 := by simp [L,norm_smul,ContinuousLinearMap.norm_id]
  have ht : Envelope k (uSet d.S) d.V₀ (fun v _ ↦ d.F d.J v 0) (fun _ ↦ 7*B*d.A) := by
    refine ((hv.add hu isOpen_ball hg).congr (fun z hz ↦ ?_)).mono (fun y hy ↦ ?_)
    · change (d.f d.J z.1 z.2).re+L ((d.f d.J z.1 z.2-d.f d.J z.1 0).re) = d.F d.J z.1 0
      simp [L,complexCast,Complex.sub_re]
    · rw [hL,one_mul,Real.rpow_zero,Real.rpow_one,mul_one]
      have hr : SymbolCalculus.scale y ≤ 6 := by dsimp [SymbolCalculus.scale]; linarith [mem_ball_zero_iff.mp hy]
      have H := mul_le_mul_of_nonneg_left hr (show 0 ≤ B*d.ε*d.A by positivity)
      have H' := mul_le_mul_of_nonneg_left d.hε (show 0 ≤ B*d.A by positivity)
      nlinarith only [H,H']
  let c : ℂ := -(√2*d.ε : ℝ)
  have H := (hc.cut.mul hu isOpen_ball ((ht.ofReal hu isOpen_ball).mul hu isOpen_ball
    (hm.defect.ofReal hu isOpen_ball))).scalar hu isOpen_ball c
  refine (H.congr (fun z hz ↦ ?_)).mono (fun y hy ↦ ?_)
  · simp only [c,Data.radial,uncurry]
    push_cast
    rw [show ∀ x y : ℂ, Complex.I*x*(Complex.I*y) = -(x*y) from fun x y ↦ by
      calc
        _ = (Complex.I*Complex.I)*(x*y) := by ring
        _ = _ := by rw [Complex.I_mul_I,neg_one_mul]]
    ring
  · have Hε : ‖c‖ ≤ 2*d.ε := by
      dsimp [c]
      rw [norm_neg,Complex.norm_real,Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_right (Real.sqrt_le_iff.mpr (by norm_num)) hε.le
    have hr : (SymbolCalculus.scale y)⁻¹ ≤ 1 := (inv_le_one₀ (scale_pos y)).mpr (one_le_scale y)
    have hR : (SymbolCalculus.scale y)⁻¹^2 ≤ 1 := by
      simpa only [one_pow] using pow_le_pow_left₀ (inv_nonneg.mpr (scale_pos y).le) hr 2
    calc
      _ ≤ (2*d.ε)*(2^k*(B*d.ε*d.G)*(2^k*(7*B*d.A)*(B*1))) := by gcongr
      _ = _ := by ring

/-- Increase a constant and a nonnegative power of the logarithmic scale together. -/
theorem budget_le {G ε A c C : ℝ} {j n : ℕ} (hG : 1 ≤ G) (hA : 0 ≤ A)
    (hc : 0 ≤ c) (hC : c ≤ C) (hj : j ≤ n) :
    c*G^j*ε^2*A ≤ C*G^n*ε^2*A :=
  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul hC (pow_le_pow_right₀ hG hj) (pow_nonneg (zero_le_one.trans hG) _) (hc.trans hC))
    (sq_nonneg _)) hA

set_option maxHeartbeats 1200000 in
theorem Data.finish_size (hw : IsVortexProfile w) (C : ℝ) :
    ∃ B ≥ 0, ∀ d : Data P w k, d.C ≤ C → 4*C*d.G^3*d.ε ≤ 1 →
      IsFieldSymbol w k (B*d.G^9*d.ε^2*d.A) (-1) 0 (uSet d.S) d.R d.residual := by
  obtain ⟨Bc,hBc,Hc⟩ := core_jet_bounds (P := P) hw k
  obtain ⟨Bm,hBm,Hm⟩ := mass_envelopes (P := P) hw k
  obtain ⟨Bw,hBw,Hw⟩ := outer_log_bounds (P := P) hw k
  obtain ⟨Bu,hBu,Hu⟩ := outer_mu_bounds (P := P) hw k
  obtain ⟨E,hE,HE⟩ := exponential_envelope (P := ℝ × (ℝ × P)) k
  obtain ⟨D,HD⟩ := assemble_envelopes (P := ℝ × (ℝ × P)) hw k
  let L := max C 1+Bc+Bm+Bw+Bu
  have hL : 0 ≤ L := by dsimp [L]; positivity
  let Q : ℝ := 256*(2:ℝ)^(3*k)*(1+L)^3+14*2^(2*k)*L^3+90*2^(2*k)*L^2+
    26*2^k*L+8*2^k*L^2+4*E*L^3+36*2^(2*k)*L^2+32*2^(2*k)*L^2+144*2^(2*k)*L^2
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  have qp0 : 0 ≤ 256*(2:ℝ)^(3*k)*(1+L)^3 := by positivity
  have qp1 : 0 ≤ 14*(2:ℝ)^(2*k)*L^3 := by positivity
  have qp2 : 0 ≤ 90*(2:ℝ)^(2*k)*L^2 := by positivity
  have qp3 : 0 ≤ 26*(2:ℝ)^k*L := by positivity
  have qp4 : 0 ≤ 8*(2:ℝ)^k*L^2 := by positivity
  have qp5 : 0 ≤ 4*E*L^3 := by positivity
  have qp6 : 0 ≤ 36*(2:ℝ)^(2*k)*L^2 := by positivity
  have qp7 : 0 ≤ 32*(2:ℝ)^(2*k)*L^2 := by positivity
  have qp8 : 0 ≤ 144*(2:ℝ)^(2*k)*L^2 := by positivity
  let N := (8+16*(2:ℝ)^k*L)*Q
  have hN : 0 ≤ N := by dsimp [N]; positivity
  refine ⟨max D 1*N,by positivity,fun d hd hs ↦ ?_⟩
  have hCL : d.C ≤ L := hd.trans ((le_max_left _ _).trans (by dsimp [L]; linarith))
  have hGc := d.scale.scales.1
  have hG₀ : 0 ≤ d.G := zero_le_one.trans hGc
  have hε := d.scale.scales.2.1
  have hAc := d.hA
  have hsmall : 4*d.C*d.G^3*d.ε ≤ 1 := by
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hd (by norm_num : (0:ℝ) ≤ 4))
      (pow_nonneg (zero_le_one.trans hGc) _)) hε.le).trans hs
  have hc := (Hc d).mono (show Bc ≤ L by dsimp [L]; linarith [le_max_right C 1])
  have hm₀ := (Hm d).1.mono (show Bm ≤ L by dsimp [L]; linarith [le_max_right C 1])
  have hm₁ := (Hm d).2.mono (show Bm ≤ L by dsimp [L]; linarith [le_max_right C 1])
  have C₀ := d.source_envelopes isOpen_ball d.V₀_sub hCL hm₀.defect hm₀.perturbation hm₀.mass HE hE hsmall
  have C₁ := d.source_envelopes d.V₁_open d.V₁_sub hCL hm₁.defect hm₁.perturbation hm₁.mass HE hE hsmall
  have hu : UniqueDiffOn ℝ (uSet d.S) := uniqueDiffOn_univ.prod d.scale.unique
  have hC := zero_le_one.trans d.hC
  let b := Q*d.G^9*d.ε^2*d.A
  have nonneg : 0 ≤ b := by dsimp [b]; have := zero_le_one.trans hGc; positivity
  have up {u : ℝ} {j : ℕ} (h : 0 ≤ u) (h' : u ≤ Q) (hj : j ≤ 9) :
      u*d.G^j*d.ε^2*d.A ≤ b := budget_le hGc hAc h h' hj
  have up₁ {u : ℝ} {j : ℕ} (h : 0 ≤ u) (h' : u ≤ Q) (hj : j ≤ 9) (y : ℝ²) :
      u*d.G^j*d.ε^2*d.A*(SymbolCalculus.scale y)⁻¹ ≤ b*(SymbolCalculus.scale y)⁻¹ :=
    mul_le_mul_of_nonneg_right (up h h' hj) (inv_nonneg.mpr (scale_pos y).le)
  have amp (V : Set ℝ²) (h : Envelope k (uSet d.S) V d.amp (fun _ ↦ 8*2^k*L^2*d.G^3*d.ε^2*d.A)) :
      Envelope k (uSet d.S) V d.amp (fun _ ↦ b) :=
    h.mono (fun _ _ ↦ up (by positivity) (by dsimp only [Q]; linarith only [qp0,qp1,qp2,qp3,qp4,qp5,qp6,qp7,qp8]) (by decide))
  have exp (V : Set ℝ²) (h : Envelope k (uSet d.S) V d.expTerm (fun _ ↦ 4*E*L*d.C^2*d.G^6*d.ε^2*d.A)) :
      Envelope k (uSet d.S) V d.expTerm (fun _ ↦ b) := by
    refine h.mono (fun _ _ ↦ up (by positivity) ?_ (by decide))
    have hh := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hC hCL 2) (show 0 ≤ 4*E*L by positivity)
    have hQ' : 4*E*L^3 ≤ Q := by dsimp only [Q]; linarith only [qp0,qp1,qp2,qp3,qp4,qp5,qp6,qp7,qp8]
    nlinarith only [hh,hQ']
  have lap : Envelope k (uSet d.S) d.V d.lap (fun _ ↦ b) := by
    refine d.lap_envelope.mono (fun _ _ ↦ up (by positivity) ?_ (by decide))
    exact (mul_le_mul_of_nonneg_left hCL (by positivity)).trans (by dsimp only [Q]; linarith only [qp0,qp1,qp2,qp3,qp4,qp5,qp6,qp7,qp8])
  have cross := d.mixed_envelopes.1.mono (fun y hy ↦ up₁ (by positivity)
    (show 36*(2:ℝ)^(2*k)*d.C^2 ≤ Q from
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hC hCL 2) (by positivity)).trans (by dsimp only [Q]; linarith only [qp0,qp1,qp2,qp3,qp4,qp5,qp6,qp7,qp8]))
    (by decide) y)
  have squares := d.mixed_envelopes.2.mono (fun y hy ↦ up (by positivity)
    (show 90*(2:ℝ)^(2*k)*d.C^2 ≤ Q from
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hC hCL 2) (by positivity)).trans (by dsimp only [Q]; linarith only [qp0,qp1,qp2,qp3,qp4,qp5,qp6,qp7,qp8]))
    (by decide))
  have hcross₀ := (cross.restrict isOpen_ball d.V₀_sub).mono (fun y hy ↦
    mul_le_of_le_one_right nonneg ((inv_le_one₀ (scale_pos y)).mpr (one_le_scale y)))
  have spatial := (d.core_spatial_size hCL hc).mono (fun y hy ↦ up (by positivity) (by dsimp only [Q]; linarith only [qp0,qp1,qp2,qp3,qp4,qp5,qp6,qp7,qp8]) (by decide))
  have rad := (d.core_radial_size hCL hc hm₀).mono (fun y hy ↦
    by simpa only [pow_one] using up (u := 14*(2:ℝ)^(2*k)*L^3) (j := 1) (by positivity) (by dsimp only [Q]; linarith only [qp0,qp1,qp2,qp3,qp4,qp5,qp6,qp7,qp8]) (by decide))
  have him := (((amp d.V₀ C₀.1).add hu isOpen_ball (lap.restrict isOpen_ball d.V₀_sub)).add hu isOpen_ball
    (squares.restrict isOpen_ball d.V₀_sub)).add hu isOpen_ball (exp d.V₀ C₀.2)
  have him' := him.mono (fun y hy ↦ show b+b+b+b ≤ 4*b by ring_nf; exact le_rfl)
  have core := (core_component_sum hu isOpen_ball
    (spatial.mono (fun y hy ↦ by linarith only [nonneg])) hc.h
    (hcross₀.mono (fun y hy ↦ by linarith only [nonneg])) him').add hu isOpen_ball rad
  have Hcore : Envelope k (uSet d.S) d.V₀ d.coreTerm (fun _ ↦ N*d.G^9*d.ε^2*d.A) := by
    refine (core.congr (g := d.coreTerm) (fun _ _ ↦ rfl)).mono (fun y hy ↦ ?_)
    have Hcoef : (1+2*(2:ℝ)^k*L)*4+1 ≤ 8+16*(2:ℝ)^k*L := by
      have H : 0 ≤ (2:ℝ)^k*L := by positivity
      linarith only [H]
    calc
      _ = ((1+2*(2:ℝ)^k*L)*4+1)*b := by ring
      _ ≤ (8+16*(2:ℝ)^k*L)*b := mul_le_mul_of_nonneg_right Hcoef nonneg
      _ = _ := by dsimp only [N,b]; ring
  obtain ⟨W₀,W₁,Wr⟩ := Hw d
  obtain ⟨μ,μr⟩ := Hu d
  have hWL : Bw ≤ L := by dsimp [L]; linarith [le_max_right C 1]
  have hUL : Bu ≤ L := by dsimp [L]; linarith [le_max_right C 1]
  obtain ⟨gr,gi,t,p⟩ := d.outer_gradient_sizes hCL W₀
    (fun j ↦ (W₁ j).mono (fun y hy ↦ mul_le_mul_of_nonneg_right hWL (inv_nonneg.mpr (scale_pos y).le)))
    (fun j ↦ (Wr j).mono (fun y hy ↦ mul_le_mul_of_nonneg_right hWL (pow_nonneg (inv_nonneg.mpr (scale_pos y).le) _)))
    (μ.mono hε.le (fun y hy ↦ by gcongr))
    (μr.mono hε.le (fun y hy ↦ div_le_div_of_nonneg_right (by gcongr) (scale_pos y).le))
  have gr := gr.mono (fun y hy ↦ up₁ (by positivity) (by dsimp only [Q]; linarith only [qp0,qp1,qp2,qp3,qp4,qp5,qp6,qp7,qp8]) (by decide) y)
  have gi := gi.mono (fun y hy ↦ up (by positivity) (by dsimp only [Q]; linarith only [qp0,qp1,qp2,qp3,qp4,qp5,qp6,qp7,qp8]) (by decide))
  have t := t.mono (fun y hy ↦ up₁ (by positivity) (by dsimp only [Q]; linarith only [qp0,qp1,qp2,qp3,qp4,qp5,qp6,qp7,qp8]) (by decide) y)
  have p := p.mono (fun y hy ↦ up (by positivity) (by dsimp only [Q]; linarith only [qp0,qp1,qp2,qp3,qp4,qp5,qp6,qp7,qp8]) (by decide))
  have Hscale : 0 ≤ N*d.G^9*d.ε^2*d.A := by positivity
  have hNB : 6*b ≤ N*d.G^9*d.ε^2*d.A := by
    have Hcoef : (6:ℝ) ≤ 8+16*(2:ℝ)^k*L := by
      have : 0 ≤ 16*(2:ℝ)^k*L := by positivity
      linarith
    calc
      _ ≤ (8+16*(2:ℝ)^k*L)*b := mul_le_mul_of_nonneg_right Hcoef nonneg
      _ = _ := by dsimp only [N,b]; ring
  have HR : Envelope k (uSet d.S) d.V₁ d.realOuter (fun y ↦ N*d.G^9*d.ε^2*d.A*(SymbolCalculus.scale y)⁻¹) := by
    refine (((gr.add hu d.V₁_open t).add hu d.V₁_open (cross.restrict d.V₁_open d.V₁_sub)).congr
      (g := d.realOuter) (fun z hz ↦ ?_)).mono (fun y hy ↦ ?_)
    · simp only [uncurry,Data.realOuter]
      ring
    · have H := mul_le_mul_of_nonneg_right hNB (inv_nonneg.mpr (scale_pos y).le)
      have H' := mul_nonneg nonneg (inv_nonneg.mpr (scale_pos y).le)
      linarith only [H,H']
  have HI : Envelope k (uSet d.S) d.V₁ d.imagOuter (fun _ ↦ N*d.G^9*d.ε^2*d.A) := by
    refine ((((amp d.V₁ C₁.1).add hu d.V₁_open (lap.restrict d.V₁_open d.V₁_sub)).add hu d.V₁_open
      (p.add hu d.V₁_open gi)).add hu d.V₁_open (squares.restrict d.V₁_open d.V₁_sub)).add hu d.V₁_open
      (exp d.V₁ C₁.2) |>.mono (fun y hy ↦ ?_)
    linarith only [hNB]
  have main := HD hu ((by norm_num : (5:ℝ) ≤ 20).trans d.scale.scales.2.2.2.1)
    Hscale Hcore HR HI (d.core_eq hw) (d.outer_eq hw)
  have Hfinal : D*(N*d.G^9*d.ε^2*d.A) ≤ max D 1*N*d.G^9*d.ε^2*d.A := by
    calc
      _ ≤ max D 1*(N*d.G^9*d.ε^2*d.A) := mul_le_mul_of_nonneg_right (le_max_left _ _) Hscale
      _ = _ := by ring
  exact ⟨main.core.mono le_rfl Hfinal,main.phase.mono le_rfl Hfinal,main.amplitude.mono le_rfl Hfinal⟩

end GPFilament.WaveResidual
