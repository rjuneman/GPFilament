/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.PhaseFormCoefficients
import all GPFilament.Linear.PhaseFormCoefficients

/-! # Returning from the smooth extension to the original slab -/

@[expose] public noncomputable section

open MeasureTheory Set Function Filter InnerProductSpace
open scoped ContDiff Laplacian Topology

namespace GPFilament.PhaseForm

open Moving

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "P" => Spacetime
local notation "slab" T => Set.prod (Set.univ : Set ℝ³) (Icc (0 : ℝ) T)
local notation "e" => fun i : Fin 3 ↦ (EuclideanSpace.single i (1 : ℝ) : ℝ³)

private theorem mat_slice_general {T : ℝ} (hT : 0 < T) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ³ → ℝ → E} {Y : ℝ³ → ℝ → ℝ³} {g : P → E} {y : P → ℝ³} (he : EqOn (uncurry f) g (slab T))
    (hy : EqOn (uncurry Y) y (slab T)) {p : P} (hp : p.2 ∈ Icc 0 T) (hg : DifferentiableAt ℝ g p) :
    mat y g p = dt T f p.1 p.2 + fderiv ℝ (f · p.2) p.1 (Y p.1 p.2) := by
  have hel : (fun x ↦ g (x,p.2)) = (f · p.2) := funext fun x ↦ (he (x := (x,p.2)) ⟨mem_univ _,hp⟩).symm
  simp only [mat_expand,tm_slice hT he hp hg,← hy (x := p) ⟨mem_univ _,hp⟩,sp_slice hg,hel]
  rw [along_eq_sum (fderiv ℝ (f · p.2) p.1) (Y p.1 p.2)]
  rfl

private theorem local_slice {T : ℝ} {E : Type*} {f : ℝ³ → ℝ → E} {g : P → E} {v : P → ℂ}
    (hv : Continuous v) {p : P} (hp : p.2 ∈ Icc 0 T) (hn : v p ≠ 0)
    (he : ∀ p ∈ slab T, v p ≠ 0 → f p.1 p.2 = g p) : (f · p.2) =ᶠ[𝓝 p.1] fun x ↦ g (x,p.2) := by
  have hh : ContinuousAt (fun x ↦ v (x,p.2)) p.1 :=
    (hv.comp (continuous_id.prodMk continuous_const)).continuousAt
  exact (hh.eventually_ne hn).mono (fun x hx ↦ he (x,p.2) ⟨mem_univ _,hp⟩ hx)

private theorem sp_local {T : ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ³ → ℝ → E} {g : P → E} {v : P → ℂ} (hv : Continuous v) {p : P} (hp : p.2 ∈ Icc 0 T)
    (hn : v p ≠ 0) (he : ∀ p ∈ slab T, v p ≠ 0 → f p.1 p.2 = g p)
    (hg : DifferentiableAt ℝ g p) (i : Fin 3) : sp i g p = dx i (f · p.2) p.1 :=
  (sp_slice hg i).trans (congrArg (fun A : ℝ³ →L[ℝ] E ↦ A (e i)) (local_slice hv hp hn he).fderiv_eq).symm

private theorem mat_local {T : ℝ} (hT : 0 < T) {f : ℝ³ → ℝ → ℝ} {Y : ℝ³ → ℝ → ℝ³}
    {g : P → ℝ} {y : P → ℝ³} {v : P → ℂ} (hv : Continuous v)
    (he : ∀ p ∈ slab T, v p ≠ 0 → f p.1 p.2 = g p) (hy : EqOn (uncurry Y) y (slab T))
    {p : P} (hp : p.2 ∈ Icc 0 T) (hn : v p ≠ 0) (hg : DifferentiableAt ℝ g p) :
    mat y g p = scalarMotion T Y f p.1 p.2 := by
  have hloc : (f p.1) =ᶠ[𝓝[Icc 0 T] p.2] fun r ↦ g (p.1,r) := by
    have hl : ContinuousAt (fun r ↦ v (p.1,r)) p.2 := (hv.comp (continuous_const.prodMk continuous_id)).continuousAt
    filter_upwards [self_mem_nhdsWithin,(hl.eventually_ne hn).filter_mono nhdsWithin_le_nhds] with r hr hvr
    exact he (p.1,r) ⟨mem_univ _,hr⟩ hvr
  let L := (0 : ℝ →L[ℝ] ℝ³).prod (ContinuousLinearMap.id ℝ ℝ)
  have hs : HasFDerivAt (fun r : ℝ ↦ (p.1,r)) L p.2 :=
    (hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id p.2)
  have hd := ((hg.hasFDerivAt.comp p.2 hs).hasDerivAt).hasDerivWithinAt (s := Icc 0 T)
  have ht := ((hd.congr_of_eventuallyEq_of_mem hloc hp).derivWithin (uniqueDiffOn_Icc hT p.2 hp)).symm
  simp only [mat_expand,scalarMotion,show tm g p = dt T f p.1 p.2 from ht,sp_local hv hp hn he hg,
    ← hy (x := p) ⟨mem_univ _,hp⟩,along_eq_sum (fderiv ℝ (f · p.2) p.1) (Y p.1 p.2),dx]
  rfl

private theorem lap_local {T : ℝ} {f : ℝ³ → ℝ → ℝ} {g : P → ℝ} {v : P → ℂ} (hv : Continuous v)
    (he : ∀ p ∈ slab T, v p ≠ 0 → f p.1 p.2 = g p) {p : P} (hp : p.2 ∈ Icc 0 T) (hn : v p ≠ 0)
    (hg : ContDiffAt ℝ ∞ g p) : (Δ (f · p.2)) p.1 = ∑ i, sp i (sp i g) p := by
  rw [(InnerProductSpace.laplacian_congr_nhds (local_slice hv hp hn he)).eq_of_nhds]
  let u (x : ℝ³) := g (x,p.2)
  change (Δ u) p.1 = _
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis u (EuclideanSpace.basisFun (Fin 3) ℝ)]
  apply Finset.sum_congr rfl
  intro i _
  rw [EuclideanSpace.basisFun_apply, ← iteratedFDerivWithin_univ,
    iteratedFDerivWithin_two_apply _ uniqueDiffOn_univ (mem_univ _)]
  simp only [fderivWithin_univ,Matrix.cons_val_zero,Matrix.cons_val_one]
  have hu : ContDiffAt ℝ ∞ u p.1 := hg.comp p.1 (contDiff_id.prodMk contDiff_const).contDiffAt
  have hh : fderiv ℝ (dx i u) p.1 =
      (ContinuousLinearMap.apply ℝ ℝ (e i)).comp (fderiv ℝ (fderiv ℝ u) p.1) :=
    ((ContinuousLinearMap.apply ℝ ℝ (e i)).hasFDerivAt.comp p.1
      ((hu.fderiv_right (m := 1) (by simp)).differentiableAt (by simp)).hasFDerivAt).fderiv
  have hloc : (fun x ↦ sp i g (x,p.2)) =ᶠ[𝓝 p.1] dx i u := by
    obtain ⟨O,hO,hpO,hOdiff⟩ := hg.contDiffOn' (show (1 : ℕ∞ω) ≤ ∞ by simp) (by simp)
    have hgd : ∀ᶠ z in 𝓝 p, DifferentiableAt ℝ g z := by
      filter_upwards [hO.mem_nhds hpO] with z hz
      exact ((by simpa only [insert_eq_of_mem (mem_univ p),univ_inter] using hOdiff :
        ContDiffOn ℝ 1 g O).contDiffAt (hO.mem_nhds hz)).differentiableAt (by simp)
    have hpull := (continuous_id.prodMk (continuous_const (y := p.2))).continuousAt (x := p.1)
    exact (hpull.eventually hgd).mono fun x hx ↦ sp_slice hx i
  have h₂ := sp_slice ((pd_smooth hg (e i,0)).differentiableAt (by simp)) i
  exact ((congrArg (fun A : ℝ³ →L[ℝ] ℝ ↦ A (e i)) hh).symm.trans
    (congrArg (fun A : ℝ³ →L[ℝ] ℝ ↦ A (e i)) hloc.fderiv_eq).symm).trans h₂.symm

set_option maxHeartbeats 500000 in
/-- The coefficient identities on the original slab, including its endpoint derivatives. -/
theorem coefficient_bridge {c T : ℝ} (hT : 0 < T) {V : ℝ³ → ℝ → ℂ} {Y : ℝ³ → ℝ → ℝ³}
    {θ : ℝ³ → ℝ → ℝ} (H : IsMovingData T V Y θ) {t : ℝ} (ht : t ∈ Icc 0 T) {x : ℝ³} (hx : V x t ≠ 0) :
    mixedRate c T V Y θ x t = (∑ i, (dx i (fun x ↦ driftRate c T V Y θ x t (e i)) x +
      2 * modulusSlope (V · t) x (e i) * driftRate c T V Y θ x t (e i))) - 4 * ‖V x t‖^2 * phaseMotion T V Y θ x t ∧
    potentialRate c T V Y θ x t = c * dt T θ x t + 2 * ‖V x t‖^2 * sliceEll T V Y θ t x +
      (∑ i, ((2 * dx i (θ · t) x - c * dt T Y x t i) * phaseSlope (V · t) x (e i) -
        dx i (fieldDivergence (Y · t)) x * modulusSlope (V · t) x (e i))) -
      2 * (∑ i, ∑ j, fderiv ℝ (Y · t) x (e i) j * (modulusSlope (V · t) x (e i) * modulusSlope (V · t) x (e j) +
        phaseSlope (V · t) x (e i) * phaseSlope (V · t) x (e j))) -
      ∑ i, (dx i (rateFluxCoeff T V Y θ t i) x + 2 * modulusSlope (V · t) x (e i) * rateFluxCoeff T V Y θ t i x) := by
  obtain ⟨v,y,ϑ,hv,hy,hϑ,hV,hY,hθ⟩ := extend_moving hT H
  let p : P := (x,t)
  have hp : p ∈ slab T := ⟨mem_univ _,ht⟩
  have hn : v p ≠ 0 := (hV hp) ▸ hx
  have hVS (s : ℝ) (hs : s ∈ Icc 0 T) : (fun x ↦ v (x,s)) = (V · s) :=
    funext fun x ↦ (hV (x := (x,s)) ⟨mem_univ _,hs⟩).symm
  have hYS (s : ℝ) (hs : s ∈ Icc 0 T) : (fun x ↦ y (x,s)) = (Y · s) :=
    funext fun x ↦ (hY (x := (x,s)) ⟨mem_univ _,hs⟩).symm
  have hθS (s : ℝ) (hs : s ∈ Icc 0 T) : (fun x ↦ ϑ (x,s)) = (θ · s) :=
    funext fun x ↦ (hθ (x := (x,s)) ⟨mem_univ _,hs⟩).symm
  have hVE (z : P) (hz : z ∈ slab T) : V z.1 z.2 = v z := hV hz
  have hYE (z : P) (hz : z ∈ slab T) : Y z.1 z.2 = y z := hY hz
  have hθE (z : P) (hz : z ∈ slab T) : θ z.1 z.2 = ϑ z := hθ hz
  have hU (z : P) (hz : z ∈ slab T) (i : Fin 3) : U v i z = logJet (V · z.2) i z.1 := by
    unfold U logJet
    rw [sp_slice (hv.differentiable (by simp) z),hVS _ hz.2,← hVE z hz]
  have hstrain (z : P) (hz : z ∈ slab T) (i j : Fin 3) :
      strain y i j z = fderiv ℝ (Y · z.2) z.1 (e i) j := by
    have hd := (yc_smooth (hy.contDiffAt (x := z)) j).differentiableAt (by simp)
    rw [show strain y i j z = dx i (fun x ↦ y (x,z.2) j) z.1 from sp_slice hd i,
      show (fun x ↦ y (x,z.2) j) = fun x ↦ Y x z.2 j from funext (fun x ↦ congrArg (· j) (congrFun (hYS _ hz.2) x)),
      dx_coord ((smooth_velocity H hz.2).differentiable (by simp))]
  have hd (z : P) (hz : z ∈ slab T) : divY y z = fieldDivergence (Y · z.2) z.1 := by
    change (∑ i, strain y i i z) = _
    simp only [hstrain z hz,fieldDivergence]
  have hL (z : P) (hz : z ∈ slab T) (hnz : v z ≠ 0) :
      logMat v y z = backgroundDefect T V Y θ z.1 z.2 / V z.1 z.2 + Complex.I * θ z.1 z.2 := by
    unfold logMat backgroundDefect
    have hn' := (hVE z hz).symm ▸ hnz
    rw [mat_slice_general hT hV hY hz.2 (hv.differentiable (by simp) z),← hVE z hz,sub_div,
      mul_div_cancel_right₀ _ hn',sub_add_cancel]
  have hLr (z : P) (hz : z ∈ slab T) (hnz : v z ≠ 0) : sliceEll T V Y θ z.2 z.1 = ell v y z := by
    unfold sliceEll densityMotion ell
    rw [hL z hz hnz,Complex.add_re,real_div]
    simp [Complex.mul_re]
    ring
  have hq₀ (z : P) (hz : z ∈ slab T) (hnz : v z ≠ 0) : phaseMotion T V Y θ z.1 z.2 = q v y ϑ z := by
    unfold phaseMotion q
    rw [hL z hz hnz,Complex.add_im,imag_div,← hθE z hz]
    simp [Complex.mul_im]
  have hk₀ (z : P) (hz : z ∈ slab T) (hnz : v z ≠ 0) : densityMotion T V Y θ z.1 z.2 = k v y z := by
    change _ = 2 * ell v y z + divY y z
    rw [← hLr z hz hnz,hd z hz]
    unfold sliceEll
    ring
  have hA₀ (z : P) (hz : z ∈ slab T) (i : Fin 3) : A v i z = modulusSlope (V · z.2) z.1 (e i) := by
    rw [modulus_eq,show A v i z = (U v i z).re from rfl,hU z hz]
  have hB₀ (z : P) (hz : z ∈ slab T) (i : Fin 3) : B v i z = phaseSlope (V · z.2) z.1 (e i) := by
    rw [phase_eq,show B v i z = (U v i z).im from rfl,hU z hz]
  have hD₀ (z : P) (hz : z ∈ slab T) (i : Fin 3) : D c v y i z = phaseDrift c (V · z.2) (Y · z.2) z.1 (e i) := by
    simp only [D,yc,hB₀ z hz,← hYE z hz,phaseDrift,inner_basis]
  have hrr₀ (z : P) (hz : z ∈ slab T) (hnz : v z ≠ 0) : residualReal c T V z.1 z.2 = rr c v z := by
    have hvz : V z.1 z.2 ≠ 0 := (hVE z hz).symm ▸ hnz
    have hvs := smooth_at_time H.field.1 hz.2
    have hAi (i : Fin 3) : sp i (A v i) z = (dx i (logJet (V · z.2) i) z.1).re := by
      rw [sp_slice ((hA hv.contDiffAt hnz i).differentiableAt (by simp)),
        show (fun x ↦ A v i (x,z.2)) = fun x ↦ (logJet (V · z.2) i x).re from
          funext (fun x ↦ congrArg Complex.re (hU (x,z.2) ⟨mem_univ _,hz.2⟩ i)),
        dx_re_at ((smoothAt_logJet hvs hvz i).differentiableAt (by simp))]
    simp only [rr,residualReal_eq hvs hvz,hAi,hA₀ z hz,hB₀ z hz,modulus_eq,phase_eq,
      tm_slice hT hV hz.2 (hv.differentiable (by simp) z),← hVE z hz,logTime,wgt]
  have hri₀ (z : P) (hz : z ∈ slab T) (hnz : v z ≠ 0) : residualImag c T V z.1 z.2 = ri c v z := by
    have hvz : V z.1 z.2 ≠ 0 := (hVE z hz).symm ▸ hnz
    have hvs := smooth_at_time H.field.1 hz.2
    have hBi (i : Fin 3) : sp i (B v i) z = (dx i (logJet (V · z.2) i) z.1).im := by
      rw [sp_slice ((hB hv.contDiffAt hnz i).differentiableAt (by simp)),
        show (fun x ↦ B v i (x,z.2)) = fun x ↦ (logJet (V · z.2) i x).im from
          funext (fun x ↦ congrArg Complex.im (hU (x,z.2) ⟨mem_univ _,hz.2⟩ i)),
        dx_im_at ((smoothAt_logJet hvs hvz i).differentiableAt (by simp))]
    simp only [ri,residualImag_eq hvs hvz,hBi,hA₀ z hz,hB₀ z hz,modulus_eq,phase_eq,
      tm_slice hT hV hz.2 (hv.differentiable (by simp) z),← hVE z hz,logTime]
  have hF (z : P) (hz : z ∈ slab T) (i : Fin 3) : rateF c v y ϑ i z = driftRate c T V Y θ z.1 z.2 (e i) := by
    have hYt := tm_slice hT hY hz.2 (hy.differentiable (by simp) z)
    have hyt : tm (yc y i) z = dt T Y z.1 z.2 i :=
      (pd_map (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) i) (hy.differentiable (by simp) z)).trans
      (congrArg (· i) hYt)
    simp only [rateF,driftRate,hyt,hstrain z hz,hB₀ z hz,inner_basis,
      sp_slice (hϑ.differentiable (by simp) z),hθS _ hz.2,dx]
  have hC (z : P) (hz : z ∈ slab T) (hnz : v z ≠ 0) (i : Fin 3) :
      fluxC v y i z = rateFluxCoeff T V Y θ z.2 i z.1 := by
    have hℓ : sp i (ell v y) z = dx i (sliceEll T V Y θ z.2) z.1 :=
      sp_local hv.continuous hz.2 hnz (f := fun x t ↦ sliceEll T V Y θ t x) hLr
        ((hEll hv.contDiffAt hy.contDiffAt hnz).differentiableAt (by simp)) i
    simp only [fluxC,rateFluxCoeff,hℓ,hstrain z hz,hA₀ z hz]
  have hFd (i : Fin 3) : sp i (rateF c v y ϑ i) p = dx i (fun x ↦ driftRate c T V Y θ x t (e i)) x :=
    sp_local (p := p) (g := rateF c v y ϑ i) hv.continuous ht hn (f := fun x t ↦ driftRate c T V Y θ x t (e i))
      (fun z hz _ ↦ (hF z hz i).symm) ((hRateF hv.contDiffAt hy.contDiffAt hϑ.contDiffAt hn i).differentiableAt (by simp)) i
  have hCd (i : Fin 3) : sp i (fluxC v y i) p = dx i (rateFluxCoeff T V Y θ t i) x := by
    have hCf : DifferentiableAt ℝ (fluxC v y i) p := by
      apply DifferentiableAt.sub ((pd_smooth (hEll hv.contDiffAt hy.contDiffAt hn) _).differentiableAt (by simp))
      exact DifferentiableAt.fun_sum fun j _ ↦ (((pd_smooth (yc_smooth hy.contDiffAt j) _).differentiableAt (by simp)).add
        ((pd_smooth (yc_smooth hy.contDiffAt i) _).differentiableAt (by simp))).mul
        ((hA hv.contDiffAt hn j).differentiableAt (by simp))
    exact sp_local (p := p) (g := fluxC v y i) hv.continuous ht hn (f := fun x t ↦ rateFluxCoeff T V Y θ t i x)
      (fun z hz hh ↦ (hC z hz hh i).symm) hCf i
  have hq₁ (i : Fin 3) := sp_local (p := p) (g := q v y ϑ) hv.continuous ht hn hq₀
    ((hq hv.contDiffAt hy.contDiffAt hϑ.contDiffAt hn).differentiableAt (by simp)) i
  have hk₁ (i : Fin 3) := sp_local (p := p) (g := k v y) hv.continuous ht hn hk₀
    ((hk hv.contDiffAt hy.contDiffAt hn).differentiableAt (by simp)) i
  have hd₁ (i : Fin 3) := sp_local (p := p) (g := divY y) hv.continuous ht hn (f := fun x t ↦ fieldDivergence (Y · t) x)
    (fun z hz _ ↦ (hd z hz).symm) ((hdiv (hy.contDiffAt (x := p))).differentiableAt (by simp)) i
  have hθ₁ (i : Fin 3) : sp i ϑ p = dx i (θ · t) x := by
    have hs := sp_slice (hϑ.differentiable (by simp) p) i
    change _ = dx i (fun x ↦ ϑ (x,t)) x at hs
    rw [hs,hθS t ht]
  have hYt (i : Fin 3) : tm (yc y i) p = dt T Y x t i :=
    (pd_map (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) i) (hy.differentiable (by simp) p)).trans
      (congrArg (· i) (tm_slice hT hY ht (hy.differentiable (by simp) p)))
  have hkt : mat y (k v y) p = scalarMotion T Y (densityMotion T V Y θ) x t :=
    mat_local (p := p) (g := k v y) (f := densityMotion T V Y θ) hT hv.continuous hk₀ hY ht hn
    ((hk hv.contDiffAt hy.contDiffAt hn).differentiableAt (by simp))
  have hqt : mat y (q v y ϑ) p = scalarMotion T Y (phaseMotion T V Y θ) x t :=
    mat_local (p := p) (g := q v y ϑ) (f := phaseMotion T V Y θ) hT hv.continuous hq₀ hY ht hn
    ((hq hv.contDiffAt hy.contDiffAt hϑ.contDiffAt hn).differentiableAt (by simp))
  have hrit : mat y (ri c v) p = scalarMotion T Y (residualImag c T V) x t :=
    mat_local (p := p) (g := ri c v) (f := residualImag c T V) hT hv.continuous hri₀ hY ht hn
    ((hri hv.contDiffAt hn).differentiableAt (by simp))
  have hrrt : mat y (rr c v) p = scalarMotion T Y (residualReal c T V) x t :=
    mat_local (p := p) (g := rr c v) (f := residualReal c T V) hT hv.continuous hrr₀ hY ht hn
    ((hrr hv.contDiffAt hn).differentiableAt (by simp))
  have hqLap : (Δ (phaseMotion T V Y θ · t)) x = ∑ i, sp i (sp i (q v y ϑ)) p :=
    lap_local (p := p) (g := q v y ϑ) (f := phaseMotion T V Y θ) hv.continuous hq₀ ht hn
      (hq hv.contDiffAt hy.contDiffAt hϑ.contDiffAt hn)
  have hm := mixed_coefficient (c := c) hv hy hϑ hn
  have hpot := potential_coefficient (c := c) hv hy hϑ hn
  constructor
  · rw [mixedRate,hqLap]
    simp only [hFd,hF _ hp,hA₀ _ hp,hkt,hrit,hD₀ _ hp,hk₁,hq₁] at hm
    simp only [Fin.sum_univ_three,dx] at hm ⊢
    linear_combination hm.symm
  · simp only [hrrt,hqt,hD₀ _ hp,hq₁,tm_slice hT hθ ht (hϑ.differentiable (by simp) p),wgt,
      ← hVE p hp,← hLr p hp hn,hθ₁,hYt,hB₀ _ hp,hd₁,hA₀ _ hp,hstrain _ hp,hCd,hC _ hp hn] at hpot
    exact hpot

end GPFilament.PhaseForm
