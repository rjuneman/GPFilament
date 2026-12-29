/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Planar.PolarJets
import GLSolvability.Proof.Annulus.Operators
import GLSolvability.Proof.Annulus.AngularDeriv

/-! # The angular derivatives of the reduced equation in polar coordinates -/

@[expose] public section

open Set Function Filter
open scoped ContDiff Topology

set_option autoImplicit false

noncomputable section

namespace GPFilament

open GLSolvability

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-- Restriction of an angular jet to a fixed ray. -/
def polarRayJet (u : ℝ × ℝ → ℝ) (t : ℝ) (k : ℕ) (r : ℝ) : ℝ :=
  (polarPartial 1)^[k] u (r, t)

theorem contDiffOn_polarRayJet {u : ℝ × ℝ → ℝ} (hu : ContDiffOn ℝ ∞ u polarDomain) (t : ℝ) (k : ℕ) :
    ContDiffOn ℝ ∞ (polarRayJet u t k) (Ioi 0) := by
  refine (contDiffOn_iterate_polarPartial hu 1 k).comp (f := fun r => (r, t))
    (contDiff_id.prodMk contDiff_const).contDiffOn (fun r hr => ?_)
  exact hr

private def radialPullbackOp (drift mass : ℝ → ℝ) (u : ℝ × ℝ → ℝ) : ℝ × ℝ → ℝ :=
  polarPartial 0 (polarPartial 0 u) + (drift ∘ Prod.fst) * polarPartial 0 u - (mass ∘ Prod.fst) * u

private def polarForcing (f u v : ℝ × ℝ → ℝ) (τ : ℝ) : ℝ × ℝ → ℝ :=
  f + ((fun r : ℝ => r ^ (-2 : ℝ)) ∘ Prod.fst) * (-polarPartial 1 (polarPartial 1 u) + τ • polarPartial 1 v)

private theorem polarPartial_sub {u v : ℝ × ℝ → ℝ} {x : ℝ × ℝ}
    (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    polarPartial 1 (u - v) x = polarPartial 1 u x - polarPartial 1 v x := by simp [polarPartial, fderiv_sub hu hv]

private theorem polarPartial_neg {u : ℝ × ℝ → ℝ} {x : ℝ × ℝ} :
    polarPartial 1 (-u) x = -polarPartial 1 u x := by
  simp [polarPartial, fderiv_neg]

private theorem polarPartial_const_mul {u : ℝ × ℝ → ℝ} {x : ℝ × ℝ} (hu : DifferentiableAt ℝ u x) (a : ℝ) :
    polarPartial 1 (a • u) x = a * polarPartial 1 u x := by
  have h := (hu.hasFDerivAt.const_smul a).fderiv
  simp [polarPartial, h, smul_eq_mul]

private theorem polarPartial_radialPullbackOp {u : ℝ × ℝ → ℝ} (hu : ContDiffOn ℝ ∞ u polarDomain)
    {a b : ℝ → ℝ} (ha : ContDiffOn ℝ ∞ a (Ioi 0)) (hb : ContDiffOn ℝ ∞ b (Ioi 0)) :
    EqOn (polarPartial 1 (radialPullbackOp a b u)) (radialPullbackOp a b (polarPartial 1 u)) polarDomain := by
  rintro ⟨r, t⟩ hx
  have hr : 0 < r := hx
  have hd {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ ∞ f polarDomain) : DifferentiableAt ℝ f (r, t) :=
    (hf.contDiffAt (isOpen_polarDomain.mem_nhds hx)).differentiableAt (by simp)
  have ha' := (ha.contDiffAt (Ioi_mem_nhds hr)).differentiableAt (by simp)
  have hb' := (hb.contDiffAt (Ioi_mem_nhds hr)).differentiableAt (by simp)
  have hu₀ := hd hu
  have hu₁ := hd (contDiffOn_polarPartial hu 0)
  have hu₂ := hd (contDiffOn_polarPartial (contDiffOn_polarPartial hu 0) 0)
  have ha₁ : DifferentiableAt ℝ ((a ∘ Prod.fst) * polarPartial 0 u) (r, t) :=
    (ha'.comp (r, t) differentiableAt_fst).mul hu₁
  have hb₁ : DifferentiableAt ℝ ((b ∘ Prod.fst) * u) (r, t) := (hb'.comp (r, t) differentiableAt_fst).mul hu₀
  unfold radialPullbackOp
  rw [polarPartial_sub (hu₂.add ha₁) hb₁, polarPartial_add 1 hu₂ ha₁,
    polarPartial_radialFactor a hu₁ ha', polarPartial_radialFactor b hu₀ hb',
    polarPartial_comm (contDiffOn_polarPartial hu 0) 1 0 hx, polarPartial_comm hu 1 0 hx,
    polarPartial_congr hx (polarPartial_comm hu 1 0) 0]
  rfl

private theorem polarPartial_polarForcing {u v f : ℝ × ℝ → ℝ}
    (hu : ContDiffOn ℝ ∞ u polarDomain) (hv : ContDiffOn ℝ ∞ v polarDomain) (hf : ContDiffOn ℝ ∞ f polarDomain)
    (τ : ℝ) : EqOn (polarPartial 1 (polarForcing f u v τ))
      (polarForcing (polarPartial 1 f) (polarPartial 1 u) (polarPartial 1 v) τ) polarDomain := by
  rintro ⟨r, t⟩ hx
  have hr : 0 < r := hx
  have hd {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ ∞ f polarDomain) : DifferentiableAt ℝ f (r, t) :=
    (hf.contDiffAt (isOpen_polarDomain.mem_nhds hx)).differentiableAt (by simp)
  have hpow : DifferentiableAt ℝ (fun r : ℝ => r ^ (-2 : ℝ)) r :=
    (Real.contDiffAt_rpow_const_of_ne (n := 1) hr.ne').differentiableAt (by simp)
  have hu₂ := hd (contDiffOn_polarPartial (contDiffOn_polarPartial hu 1) 1)
  have hv₁ := hd (contDiffOn_polarPartial hv 1)
  have hmul := hu₂.neg.add (hv₁.const_smul τ)
  have hp : DifferentiableAt ℝ (((fun r : ℝ => r ^ (-2 : ℝ)) ∘ Prod.fst) *
      (-polarPartial 1 (polarPartial 1 u) + τ • polarPartial 1 v)) (r, t) := (hpow.comp (r, t) differentiableAt_fst).mul hmul
  unfold polarForcing
  rw [polarPartial_add 1 (hd hf) hp, polarPartial_radialFactor _ hmul hpow,
    polarPartial_add 1 hu₂.neg (hv₁.const_smul τ), polarPartial_neg, polarPartial_const_mul hv₁]
  rfl

private theorem iterate_polarEquation {u v f : ℝ × ℝ → ℝ} {drift mass : ℝ → ℝ}
    (hu : ContDiffOn ℝ ∞ u polarDomain) (hv : ContDiffOn ℝ ∞ v polarDomain) (hf : ContDiffOn ℝ ∞ f polarDomain)
    (ha : ContDiffOn ℝ ∞ drift (Ioi 0)) (hb : ContDiffOn ℝ ∞ mass (Ioi 0)) (τ : ℝ)
    (he : EqOn (radialPullbackOp drift mass u) (polarForcing f u v τ) polarDomain) (k : ℕ) :
    EqOn (radialPullbackOp drift mass ((polarPartial 1)^[k] u))
      (polarForcing ((polarPartial 1)^[k] f) ((polarPartial 1)^[k] u) ((polarPartial 1)^[k] v) τ) polarDomain := by
  induction k with
  | zero => exact he
  | succ k ih =>
    simp only [Function.iterate_succ_apply']
    intro x hx
    rw [← polarPartial_radialPullbackOp (contDiffOn_iterate_polarPartial hu 1 k) ha hb hx,
      polarPartial_congr hx ih 1, polarPartial_polarForcing (contDiffOn_iterate_polarPartial hu 1 k)
        (contDiffOn_iterate_polarPartial hv 1 k) (contDiffOn_iterate_polarPartial hf 1 k) τ hx]

private theorem radialPullbackOp_eq {u : ℝ × ℝ → ℝ} (hu : ContDiffOn ℝ ∞ u polarDomain)
    (a b : ℝ → ℝ) {r : ℝ} (hr : 0 < r) (t : ℝ) :
    radialPullbackOp a b u (r, t) = deriv (deriv (fun s => u (s, t))) r + a r * deriv (fun s => u (s, t)) r - b r * u (r, t) := by
  have h₁ := iterate_polarPartial_radial hu 1 hr t
  have h₂ := iterate_polarPartial_radial hu 2 hr t
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, iteratedDeriv_succ, iteratedDeriv_zero] at h₁ h₂
  simp only [radialPullbackOp, Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Function.comp_apply, h₁, h₂]

private theorem smooth_phasePullbacks {w : ℝ → ℝ} (hw : IsVortexProfile w) {u : ℝ² → ℂ}
    (hu : ContDiff ℝ ∞ u) :
    ContDiffOn ℝ ∞ (fun x : ℝ × ℝ => (psi w u (EuclideanSpace.polar x.1 x.2)).re) polarDomain ∧
    ContDiffOn ℝ ∞ (fun x : ℝ × ℝ => (psi w u (EuclideanSpace.polar x.1 x.2)).im) polarDomain :=
  ⟨contDiffOn_polarPullback (Complex.reCLM.contDiff.comp_contDiffOn (contDiffOn_psi_smooth hw hu)),
    contDiffOn_polarPullback (Complex.imCLM.contDiff.comp_contDiffOn (contDiffOn_psi_smooth hw hu))⟩

/-- The phase and amplitude equations for every angular jet, restricted to an arbitrary ray. -/
theorem radial_equations_polarRayJet {w : ℝ → ℝ} (hw : IsVortexProfile w) {u h : ℝ² → ℂ}
    (hu : ContDiff ℝ ∞ u) (hh : ContDiff ℝ ∞ h) (he : ∀ x, linearizedOp w u x = h x) (t : ℝ) :
    let U := polarRayJet (fun x : ℝ × ℝ => (psi w u (EuclideanSpace.polar x.1 x.2)).re) t
    let V := polarRayJet (fun x : ℝ × ℝ => (psi w u (EuclideanSpace.polar x.1 x.2)).im) t
    let F := polarRayJet (fun x : ℝ × ℝ => (psi w h (EuclideanSpace.polar x.1 x.2)).re) t
    let G := polarRayJet (fun x : ℝ × ℝ => (psi w h (EuclideanSpace.polar x.1 x.2)).im) t
    (∀ k r, 0 < r → deriv (deriv (U k)) r + radialDrift w r * deriv (U k) r =
      angularForcing (F k) (U (k + 2)) (V (k + 1)) 2 r) ∧
    (∀ k r, 0 < r → radialMassive w (V k) r = angularForcing (G k) (V (k + 2)) (U (k + 1)) (-2) r) := by
  let U (x : ℝ × ℝ) := (psi w u (EuclideanSpace.polar x.1 x.2)).re
  let V (x : ℝ × ℝ) := (psi w u (EuclideanSpace.polar x.1 x.2)).im
  let F (x : ℝ × ℝ) := (psi w h (EuclideanSpace.polar x.1 x.2)).re
  let G (x : ℝ × ℝ) := (psi w h (EuclideanSpace.polar x.1 x.2)).im
  let M := fun r => 2 * w r ^ 2
  obtain ⟨hU, hV⟩ := smooth_phasePullbacks hw hu
  obtain ⟨hF, hG⟩ := smooth_phasePullbacks hw hh
  have hm : ContDiffOn ℝ ∞ M (Ioi 0) := contDiffOn_const.mul (hw.contDiffOn_infty.pow 2)
  have hd : ContDiffOn ℝ ∞ (radialDrift w) (Ioi 0) :=
    (contDiffOn_id.inv (fun _ hx => (mem_Ioi.mp hx).ne')).add
      (ContDiffOn.const_smul (2 : ℝ) hw.toGL.contDiffOn_logDeriv)
  have he₀ : EqOn (radialPullbackOp (radialDrift w) 0 U) (polarForcing F U V 2) polarDomain ∧
      EqOn (radialPullbackOp (radialDrift w) M V) (polarForcing G V U (-2)) polarDomain := by
    have hbase (r s : ℝ) (hr : 0 < r) := by
      let x := EuclideanSpace.polar r s
      have hx := norm_pos_iff.mp (by rw [show ‖x‖ = r from EuclideanSpace.norm_polar_of_pos hr s]; exact hr)
      let ψ := psi w u
      have hψ := hw.toGL.contDiffAt_psi hx (hu.contDiffAt.of_le (by simp))
      have h := (linearizedOp_eq_iff hw.toGL hx (hu.contDiffAt.of_le (by simp))).mp (he x)
      have h₁ := congrArg Complex.re h
      have h₂ := congrArg Complex.im h
      rw [reducedOp_re_eq_annularScalarOp hψ, ← rotDeriv_im (hψ.differentiableAt (by simp))] at h₁
      rw [reducedOp_im_eq_annularScalarOp hψ, ← rotDeriv_re (hψ.differentiableAt (by simp))] at h₂
      change annularScalarOp w 0 _ (EuclideanSpace.polar r s) - 2 * (‖x‖ ^ 2)⁻¹ * _ = _ at h₁
      change annularScalarOp w 2 _ (EuclideanSpace.polar r s) + 2 * (‖x‖ ^ 2)⁻¹ * _ = _ at h₂
      rw [annularScalarOp_polar w 0 (v := fun y => (psi w u y).re) hr (Complex.reCLM.contDiff.contDiffAt.comp x hψ),
        show ‖x‖ = r from EuclideanSpace.norm_polar_of_pos hr s, rotDeriv_polar] at h₁
      rw [annularScalarOp_polar w 2 (v := fun y => (psi w u y).im) hr (Complex.imCLM.contDiff.contDiffAt.comp x hψ),
        show ‖x‖ = r from EuclideanSpace.norm_polar_of_pos hr s, rotDeriv_polar] at h₂
      have hu₁ := iterate_polarPartial_angular hU 1 hr s
      have hv₁ := iterate_polarPartial_angular hV 1 hr s
      have hu₂ := iterate_polarPartial_angular hU 2 hr s
      have hv₂ := iterate_polarPartial_angular hV 2 hr s
      simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, iteratedDeriv_succ, iteratedDeriv_zero] at hu₁ hv₁ hu₂ hv₂
      refine And.intro (show radialPullbackOp (radialDrift w) 0 U (r, s) = polarForcing F U V 2 (r, s) from ?_)
        (show radialPullbackOp (radialDrift w) M V (r, s) = polarForcing G V U (-2) (r, s) from ?_)
      · rw [radialPullbackOp_eq hU _ _ hr, polarForcing]
        simp only [Function.comp_apply, Pi.mul_apply, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul,
          Pi.zero_apply, zero_mul, sub_zero, Real.rpow_neg hr.le, Real.rpow_two]
        unfold U V F radialDrift
        rw [hu₂, hv₁]
        dsimp only [ψ, x] at h₁
        linarith
      · rw [radialPullbackOp_eq hV _ _ hr, polarForcing]
        simp only [Function.comp_apply, Pi.mul_apply, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul,
          Real.rpow_neg hr.le, Real.rpow_two]
        unfold V U G M radialDrift
        rw [hv₂, hu₁]
        dsimp only [ψ, x] at h₂
        linarith
    exact ⟨fun x hx => (hbase x.1 x.2 hx).1, fun x hx => (hbase x.1 x.2 hx).2⟩
  dsimp only [polarRayJet]
  constructor
  · intro k r hr
    unfold polarRayJet
    have h := iterate_polarEquation hU hV hF hd contDiffOn_const 2 he₀.1 k (show (r, t) ∈ polarDomain from hr)
    rw [radialPullbackOp_eq (contDiffOn_iterate_polarPartial hU 1 k) _ _ hr] at h
    change _ - (0 : ℝ) * _ = _ at h
    simpa [polarForcing, angularForcing, Function.iterate_add_apply, Nat.add_comm k 1, Nat.add_comm k 2] using h
  · intro k r hr
    unfold polarRayJet
    have h := iterate_polarEquation hV hU hG hd hm (-2) he₀.2 k (show (r, t) ∈ polarDomain from hr)
    rw [radialPullbackOp_eq (contDiffOn_iterate_polarPartial hV 1 k) _ _ hr] at h
    simpa [polarForcing, angularForcing, radialMassive, M, Function.iterate_add_apply,
      Nat.add_comm k 1, Nat.add_comm k 2] using h

end GPFilament
