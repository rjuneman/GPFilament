/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Inner.RelativePhaseJets
public import GPFilament.Inner.RelativePhaseLimit

/-! # The spatial field and phase derivative at a fixed transverse point -/

@[expose] public noncomputable section

open Set Function MeasureTheory
open scoped ContDiff InnerProductSpace Interval ComplexConjugate

namespace GPFilament.RelativePhase

open PhaseKernel NormalKernel

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

def tubeAnchor (γ e₁ e₂ : ℝ → P → ℝ³) (z : ℝ²) (p : ℝ × P) : ℝ³ :=
  tubePoint (γ · p.2) (e₁ · p.2) (e₂ · p.2) p.1 z

def frozenTime (t : ℝ) : (ℝ × P) →ᴬ[ℝ] (ℝ × P) :=
  { toFun := fun p ↦ (t,p.2)
    linear := (0 : (ℝ × P) →ₗ[ℝ] ℝ).prod (LinearMap.snd ℝ ℝ P)
    map_vadd' := fun p q ↦ by ext <;> simp
    cont := continuous_const.prodMk continuous_snd }

theorem frozenTime_norm (t : ℝ) : ‖(frozenTime (P := P) t).contLinear‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro p
  change ‖((0:ℝ),p.2)‖ ≤ 1 * ‖p‖
  simpa only [one_mul,Prod.norm_def,norm_zero,max_eq_right (norm_nonneg p.2)] using norm_snd_le p

theorem tubeAnchor_jet {K : Set P} (hu : UniqueDiffOn ℝ K) {N : ℕ} {C : ℝ}
    {γ e₁ e₂ : ℝ → P → ℝ³} {z : ℝ²}
    (hγ : JetBound N (univ ×ˢ K) (uncurry γ) C)
    (h₁ : JetBound N (univ ×ˢ K) (uncurry e₁) C)
    (h₂ : JetBound N (univ ×ˢ K) (uncurry e₂) C) :
    JetBound N (univ ×ˢ K) (tubeAnchor γ e₁ e₂ z)
      (C + ‖z 0 • ContinuousLinearMap.id ℝ ℝ³‖*C + ‖z 1 • ContinuousLinearMap.id ℝ ℝ³‖*C) := by
  have hS : UniqueDiffOn ℝ ((univ : Set ℝ) ×ˢ K) := uniqueDiffOn_univ.prod hu
  exact (hγ.add (h₁.clm (z 0 • ContinuousLinearMap.id ℝ ℝ³) hS) hS).add
    (h₂.clm (z 1 • ContinuousLinearMap.id ℝ ℝ³) hS) hS

/-- Two equivalent ways to evaluate the partial parameter derivative of the curve. -/
theorem frozenTime_curve_deriv {K : Set P} (hu : UniqueDiffOn ℝ K) {γ : ℝ → P → ℝ³}
    (hs : ContDiffOn ℝ ∞ (uncurry γ) (univ ×ˢ K))
    (t : ℝ) {v : P} (hv : v ∈ K) (w : ℝ × P) :
    fderivWithin ℝ (γ t) K v w.2 =
      fderivWithin ℝ (uncurry γ) (univ ×ˢ K) (t,v) (0,w.2) := by
  let A : P →L[ℝ] ℝ × P := ContinuousLinearMap.inr ℝ ℝ P
  have hm : MapsTo (fun q : P ↦ (t,q)) K (univ ×ˢ K) := fun _ hq ↦ ⟨mem_univ _,hq⟩
  have ha : HasFDerivWithinAt (fun q : P ↦ (t,q)) A K v :=
    (hasFDerivWithinAt_const t v K).prodMk (hasFDerivWithinAt_id v K)
  have h := ((hs (t,v) ⟨mem_univ _,hv⟩).differentiableWithinAt (by simp)).hasFDerivWithinAt.comp v ha hm
  exact DFunLike.congr_fun (h.fderivWithin (hu v hv)) w.2

def inverseCube (x : ℝ³) : ℝ := (‖x‖^3)⁻¹

theorem inverseCube_smooth : ContDiffOn ℝ ∞ inverseCube ({0}ᶜ : Set ℝ³) :=
  ((contDiff_id.contDiffOn (s := ({0}ᶜ : Set ℝ³))).norm ℝ fun _ hx ↦ hx).pow 3 |>.inv
    (fun _ hx ↦ pow_ne_zero _ (norm_ne_zero_iff.mpr hx))

def anchorKernel (γ e₁ e₂ : ℝ → P → ℝ³) (z : ℝ²) (p : ℝ × P) (t : ℝ) : ℝ³ :=
  let d := tubeAnchor γ e₁ e₂ z p - γ t p.2
  inverseCube d • Field.cross (deriv (γ · p.2) t) d

def anchorSlope (L : ℝ) (K : Set P) (γ e₁ e₂ : ℝ → P → ℝ³) (z : ℝ²) (p : ℝ × P) :
    (ℝ × P) →L[ℝ] ℝ :=
  (1/2:ℝ) • ∫ t in (0:ℝ)..L,
    (innerSL ℝ (anchorKernel γ e₁ e₂ z p t)).comp
      (fderivWithin ℝ (tubeAnchor γ e₁ e₂ z) (univ ×ˢ K) p -
        (fderivWithin ℝ (uncurry γ) (univ ×ˢ K) (t,p.2)).comp (frozenTime (P := P) t).contLinear)

set_option maxHeartbeats 1500000 in
set_option backward.isDefEq.respectTransparency false in
theorem anchor_bounds {L : ℝ} (hL : 0 < L) (N : ℕ) {z : ℝ²} {δ : ℝ} (hδ : 0 < δ)
    {C : ℝ} (hC : 0 ≤ C) :
    ∃ B ≥ 0, ∀ {K : Set P} {γ e₁ e₂ : ℝ → P → ℝ³}, Convex ℝ K → UniqueDiffOn ℝ K →
      JetBound (N+1) (univ ×ˢ K) (uncurry γ) C →
      JetBound (N+1) (univ ×ˢ K) (uncurry e₁) C →
      JetBound (N+1) (univ ×ˢ K) (uncurry e₂) C →
      (∀ p : ℝ × P, p.2 ∈ K → ∀ t ∈ Icc 0 L, δ ≤ ‖tubeAnchor γ e₁ e₂ z p - γ t p.2‖) →
      JetBound N (univ ×ˢ K) (fun p ↦ loopBiotSavart L (γ · p.2) (tubeAnchor γ e₁ e₂ z p)) B ∧
      JetBound N (univ ×ˢ K) (anchorSlope L K γ e₁ e₂ z) B := by
  let Ax := C + ‖z 0 • ContinuousLinearMap.id ℝ ℝ³‖*C + ‖z 1 • ContinuousLinearMap.id ℝ ℝ³‖*C
  let D := Ax+C
  let W : Set ℝ³ := Metric.closedBall 0 D ∩ {x | δ ≤ ‖x‖}
  have hD : 0 ≤ D := by dsimp [D,Ax]; positivity
  have hW : IsCompact W :=
    (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const continuous_norm)
  have hWV : W ⊆ ({0}ᶜ : Set ℝ³) := fun _ h ↦ norm_ne_zero_iff.mp (hδ.trans_le h.2).ne'
  obtain ⟨I,hI,hIbound⟩ := compose_compact_model (H := ℝ × P)
    isClosed_singleton.isOpen_compl hW hWV inverseCube_smooth N hD
  let X := ‖Field.cross‖*(2:ℝ)^N*C*D
  let A := ‖ContinuousLinearMap.lsmul ℝ ℝ (E := ℝ³)‖*(2:ℝ)^N*I*X
  let T' : ℝ³ →ₗ[ℝ] ((ℝ × P) →L[ℝ] ℝ³) →ₗ[ℝ] ((ℝ × P) →L[ℝ] ℝ) :=
    { toFun := fun v ↦ (ContinuousLinearMap.compL ℝ (ℝ × P) ℝ³ ℝ (innerSL ℝ v)).toLinearMap
      map_add' := by
        intro u v
        apply LinearMap.ext
        intro f
        apply ContinuousLinearMap.ext
        intro w
        change ⟪u+v,f w⟫_ℝ = ⟪u,f w⟫_ℝ + ⟪v,f w⟫_ℝ
        exact inner_add_left _ _ _
      map_smul' := by
        intro c u
        apply LinearMap.ext
        intro f
        apply ContinuousLinearMap.ext
        intro w
        change ⟪c • u,f w⟫_ℝ = c * ⟪u,f w⟫_ℝ
        exact real_inner_smul_left _ _ _ }
  have hT' (v : ℝ³) (f : (ℝ × P) →L[ℝ] ℝ³) : ‖T' v f‖ ≤ 1*‖v‖*‖f‖ := by
    change ‖(innerSL ℝ v).comp f‖ ≤ _
    rw [one_mul,← innerSL_apply_norm ℝ v]
    exact (innerSL ℝ v).opNorm_comp_le f
  let compRead := LinearMap.mkContinuous₂ T' 1 hT'
  have hcompRead : ‖compRead‖ ≤ 1 := LinearMap.mkContinuous₂_norm_le _ zero_le_one _
  let A' := (2:ℝ)^N*A*D
  let half₀ := (1/2:ℝ) • ContinuousLinearMap.id ℝ ℝ³
  let half₁ := (1/2:ℝ) • ContinuousLinearMap.id ℝ ((ℝ × P) →L[ℝ] ℝ)
  let B₀ := ‖half₀‖ * (L*A)
  let B₁ := ‖half₁‖ * (L*A')
  refine ⟨max B₀ B₁,by dsimp [B₀,B₁,A,A',X]; positivity,?_⟩
  intro K γ e₁ e₂ hK hu hγ h₁ h₂ hsep
  let S : Set (ℝ × P) := univ ×ˢ K
  let J := Icc (0:ℝ) L
  let x := tubeAnchor γ e₁ e₂ z
  let d (p : ℝ × P) (t : ℝ) := x p - γ t p.2
  let T (s : ℝ) (v : P) := deriv (γ · v) s
  have hs : Convex ℝ S := convex_univ.prod hK
  have hsu : UniqueDiffOn ℝ S := uniqueDiffOn_univ.prod hu
  have hx : JetBound (N+1) S x Ax := tubeAnchor_jet hu hγ h₁ h₂
  have hT : JetBound N S (uncurry T) C := spatial_jetBound hu hγ
  have ht (t : ℝ) : MapsTo (frozenTime t) S S := fun _ hp ↦ ⟨mem_univ _,hp.2⟩
  have hd (t : ℝ) : JetBound N S (d · t) D :=
    (hx.of_le_order (by omega)).add (jet_neg hsu
      ((hγ.of_le_order (by omega)).affine (frozenTime t) hsu hsu (ht t) (frozenTime_norm t))) hsu
  have hKern (t : ℝ) (ht' : t ∈ J) : JetBound N S (fun p ↦ anchorKernel γ e₁ e₂ z p t) A := by
    have hm : MapsTo (d · t) S W := fun p hp ↦ ⟨(hd t).mapsTo_ball hp,hsep p hp.2 t ht'⟩
    exact (hIbound hsu hm (hd t)).bilinear (ContinuousLinearMap.lsmul ℝ ℝ)
      ((hT.affine (frozenTime t) hsu hsu (ht t) (frozenTime_norm t)).bilinear Field.cross (hd t) hsu) hsu
  have hfst : MapsTo (Prod.fst : (ℝ × P) × ℝ → ℝ × P) (S ×ˢ J) S := fun _ hp ↦ hp.1
  let σ (q : (ℝ × P) × ℝ) := (q.2,q.1.2)
  have hσ : ContDiff ℝ ∞ σ := contDiff_snd.prodMk contDiff_fst.snd
  have hmaps : MapsTo σ (S ×ˢ J) S := fun _ hp ↦ ⟨mem_univ _,hp.1.2⟩
  have hds : ContDiffOn ℝ ∞ (uncurry d) (S ×ˢ J) :=
    (hx.smooth.comp contDiff_fst.contDiffOn hfst).sub (hγ.smooth.comp hσ.contDiffOn hmaps)
  have hks : ContDiffOn ℝ ∞ (uncurry (anchorKernel γ e₁ e₂ z)) (S ×ˢ J) :=
    (inverseCube_smooth.comp hds fun q hq ↦ norm_ne_zero_iff.mp (hδ.trans_le
      (hsep q.1 hq.1.2 q.2 hq.2)).ne').smul
      ((Field.cross.contDiff.comp_contDiffOn (hT.smooth.comp hσ.contDiffOn hmaps)).clm_apply hds)
  have hB₀ := (jet_integral hs hsu hL (show 0 ≤ A from by dsimp [A,X]; positivity) hks hKern).clm
    half₀ hsu
  refine ⟨?_,?_⟩
  · have H := hB₀.mono (by simpa only [sub_zero] using le_max_left B₀ B₁)
    exact H
  let Dγ := fderivWithin ℝ (uncurry γ) S
  let Dx := fderivWithin ℝ x S
  let takeParam := (frozenTime (P := P) 0).contLinear
  let R (p : ℝ × P) (t : ℝ) := Dx p - (Dγ (t,p.2)).comp takeParam
  let compParam := (ContinuousLinearMap.compL ℝ (ℝ × P) (ℝ × P) ℝ³).flip takeParam
  have hcomp (t : ℝ) : (frozenTime (P := P) t).contLinear = takeParam := rfl
  have hcp : ‖compParam‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro w
    change ‖w.comp takeParam‖ ≤ 1*‖w‖
    rw [one_mul]
    exact (w.opNorm_comp_le takeParam).trans (mul_le_of_le_one_right (norm_nonneg _) (frozenTime_norm 0))
  have hR (t : ℝ) : JetBound N S (R · t) D := by
    have H := (((jet_fderiv hsu hγ).affine (frozenTime t) hsu hsu (ht t) (frozenTime_norm t)).clm compParam hsu).mono
      ((mul_le_mul_of_nonneg_right hcp hC).trans_eq (one_mul _))
    exact (jet_fderiv hsu hx).add (jet_neg hsu H) hsu
  have hRs : ContDiffOn ℝ ∞ (uncurry R) (S ×ˢ J) :=
    ((jet_fderiv hsu hx).smooth.comp contDiff_fst.contDiffOn hfst).sub
      (compParam.contDiff.comp_contDiffOn ((jet_fderiv hsu hγ).smooth.comp hσ.contDiffOn hmaps))
  let F (p : ℝ × P) (t : ℝ) := compRead (anchorKernel γ e₁ e₂ z p t) (R p t)
  have hFs : ContDiffOn ℝ ∞ (uncurry F) (S ×ˢ J) := by
    have ha := (innerSL ℝ : ℝ³ →L[ℝ] (ℝ³ →L[ℝ] ℝ)).contDiff.comp_contDiffOn hks
    have hb := ((ContinuousLinearMap.compL ℝ (ℝ × P) ℝ³ ℝ).contDiff.comp_contDiffOn ha).clm_apply hRs
    exact hb.congr (fun q _ ↦ rfl)
  have H := (jet_integral hs hsu hL (F := F)
    (show 0 ≤ A' from by dsimp [A',A,X]; positivity) hFs
    (fun t ht ↦ ((hKern t ht).bilinear compRead (hR t) hsu).mono (by
      dsimp [A']; calc
        _ ≤ 1*(2:ℝ)^N*A*D := by gcongr
        _ = _ := by rw [one_mul]))).clm half₁ hsu
  exact (H.mono (by simpa only [sub_zero] using le_max_right B₀ B₁)).congr (by
    intro p _
    simp only [anchorSlope,hcomp]
    rfl)

theorem triple_flip (u v w : ℝ³) : ⟪Field.cross u v,w⟫_ℝ = -⟪Field.cross w v,u⟫_ℝ := by
  simp only [Field.cross_apply,PiLp.inner_apply,Fin.sum_univ_three,Real.inner_apply,cross_apply]
  change
    (u 1*v 2-u 2*v 1)*w 0 + (u 2*v 0-u 0*v 2)*w 1 + (u 0*v 1-u 1*v 0)*w 2 =
    -((w 1*v 2-w 2*v 1)*u 0 + (w 2*v 0-w 0*v 2)*u 1 + (w 0*v 1-w 1*v 0)*u 2)
  ring

theorem anchorSlope_apply {L : ℝ} (_hL : 0 < L)
    {K : Set P} (hu : UniqueDiffOn ℝ K) {γ e₁ e₂ : ℝ → P → ℝ³} {z : ℝ²}
    {p : ℝ × P} (hp : p.2 ∈ K) (w : ℝ × P)
    (hγ : ContDiffOn ℝ ∞ (uncurry γ) (univ ×ˢ K))
    (hcurve : ContDiff ℝ ∞ (γ · p.2))
    (hsep : ∀ t, tubeAnchor γ e₁ e₂ z p ≠ γ t p.2) :
    anchorSlope L K γ e₁ e₂ z p w =
      ⟪loopBiotSavart L (γ · p.2) (tubeAnchor γ e₁ e₂ z p),
        fderivWithin ℝ (tubeAnchor γ e₁ e₂ z) (univ ×ˢ K) p w⟫_ℝ +
      loopPhaseRate L (γ · p.2) (fun t ↦ fderivWithin ℝ (γ t) K p.2 w.2)
        (tubeAnchor γ e₁ e₂ z p) := by
  let S : Set (ℝ × P) := univ ×ˢ K
  let x := tubeAnchor γ e₁ e₂ z p
  let d (t : ℝ) := x - γ t p.2
  let T (t : ℝ) := deriv (γ · p.2) t
  let K₀ := anchorKernel γ e₁ e₂ z p
  let Y := fderivWithin ℝ (tubeAnchor γ e₁ e₂ z) S p
  let X (t : ℝ) := fderivWithin ℝ (uncurry γ) S (t,p.2)
  let A := (frozenTime (P := P) 0).contLinear
  let F (t : ℝ) := (innerSL ℝ (K₀ t)).comp (Y-(X t).comp A)
  have hc : Continuous d := continuous_const.sub hcurve.continuous
  have hi : ContDiff ℝ (0+1) (γ · p.2) := hcurve.of_le (by simp)
  have ht : Continuous T := (hi.deriv').continuous
  have hK₀ : Continuous K₀ := (continuousOn_univ.mp
    (inverseCube_smooth.continuousOn.comp hc.continuousOn (fun t _ ↦ sub_ne_zero.mpr (hsep t)))).smul
    ((Field.cross.continuous.comp ht).clm_apply hc)
  have hX : Continuous X := continuousOn_univ.mp
    ((hγ.fderivWithin (uniqueDiffOn_univ.prod hu) (by simp : (∞:ℕ∞ω)+1 ≤ ∞)).continuousOn.comp
      (continuous_id.prodMk continuous_const).continuousOn (fun _ _ ↦ ⟨mem_univ _,hp⟩))
  let compParam := (ContinuousLinearMap.compL ℝ (ℝ × P) (ℝ × P) ℝ³).flip A
  let compRead := (ContinuousLinearMap.compL ℝ (ℝ × P) ℝ³ ℝ).comp
    (innerSL ℝ : ℝ³ →L[ℝ] (ℝ³ →L[ℝ] ℝ))
  have hF : Continuous F :=
    (compRead.continuous.comp hK₀).clm_apply (continuous_const.sub (compParam.continuous.comp hX))
  have hfx (t : ℝ) : fderivWithin ℝ (γ t) K p.2 w.2 = X t (A w) :=
    frozenTime_curve_deriv hu hγ t hp w
  have hf1 : IntervalIntegrable (fun t ↦ ⟪K₀ t,Y w⟫_ℝ) volume 0 L :=
    (hK₀.inner continuous_const).intervalIntegrable _ _
  have hf2 : IntervalIntegrable (fun t ↦ ⟪K₀ t,X t (A w)⟫_ℝ) volume 0 L :=
    (hK₀.inner (hX.clm_apply continuous_const)).intervalIntegrable _ _
  have he (t : ℝ) : F t w = ⟪K₀ t,Y w⟫_ℝ - ⟪K₀ t,X t (A w)⟫_ℝ := by
    change ⟪K₀ t,Y w - X t (A w)⟫_ℝ = _
    exact inner_sub_right _ _ _
  have hneg (t : ℝ) : inverseCube (d t) *
      ⟪Field.cross (fderivWithin ℝ (γ t) K p.2 w.2) (d t), T t⟫_ℝ = -⟪K₀ t,X t (A w)⟫_ℝ := by
    rw [hfx,triple_flip]
    change _ = -⟪inverseCube (d t) • Field.cross (T t) (d t),X t (A w)⟫_ℝ
    rw [real_inner_smul_left,mul_neg]
  change (1/2:ℝ) * (∫ t in (0:ℝ)..L, F t) w =
    ⟪(1/2:ℝ) • (∫ t in (0:ℝ)..L, K₀ t),Y w⟫_ℝ +
      (1/2:ℝ) * ∫ t in (0:ℝ)..L, inverseCube (d t) *
        ⟪Field.cross (fderivWithin ℝ (γ t) K p.2 w.2) (d t),T t⟫_ℝ
  rw [ContinuousLinearMap.intervalIntegral_apply (hF.intervalIntegrable _ _),real_inner_smul_left]
  simp_rw [he,hneg]
  rw [intervalIntegral.integral_sub hf1 hf2,intervalIntegral.integral_neg]
  have hc₁ := (innerSL ℝ (Y w)).intervalIntegral_comp_comm (hK₀.intervalIntegrable (μ := volume) 0 L)
  have hc₂ := hc₁.symm
  change ⟪Y w,∫ t in (0:ℝ)..L, K₀ t⟫_ℝ = ∫ t in (0:ℝ)..L, ⟪Y w,K₀ t⟫_ℝ at hc₂
  have hh : ⟪∫ t in (0:ℝ)..L, K₀ t,Y w⟫_ℝ = ∫ t in (0:ℝ)..L, ⟪K₀ t,Y w⟫_ℝ := by
    rw [real_inner_comm]
    exact hc₂.trans (intervalIntegral.integral_congr (fun t _ ↦ real_inner_comm _ _))
  rw [hh]
  ring

theorem anchorPhase_deriv {L m : ℝ} (hL : 0 < L) {K : Set P} (hK : Convex ℝ K)
    (hu : UniqueDiffOn ℝ K) {N : ℕ} {M : ℕ → ℝ} {lam : P → ℝ}
    {γ e₁ e₂ : ℝ → P → ℝ³} (hf : IsTubeFamily L N M m K lam γ e₁ e₂)
    {z : ℝ²} {p : ℝ × P} (hp : p.2 ∈ K) (hsep : ∀ t, tubeAnchor γ e₁ e₂ z p ≠ γ t p.2)
    (w : ℝ × P) :
    fderivWithin ℝ (fun q ↦ loopPhase L (γ · q.2) (tubeAnchor γ e₁ e₂ z q)) (univ ×ˢ K) p w =
      Complex.I * (anchorSlope L K γ e₁ e₂ z p w : ℂ) * loopPhase L (γ · p.2) (tubeAnchor γ e₁ e₂ z p) := by
  let S : Set (ℝ × P) := univ ×ˢ K
  let x := tubeAnchor γ e₁ e₂ z
  let F (p : ℝ × P) := (x p,p.2)
  let D := (fderivWithin ℝ x S p).prod (ContinuousLinearMap.snd ℝ ℝ P)
  have hpS : p ∈ S := ⟨mem_univ _,hp⟩
  have hxs : ContDiffOn ℝ ∞ x S := (tubePoint_family_smooth (V := univ) hf).comp
    (contDiff_id.prodMk contDiff_const).contDiffOn (fun q (hq : q ∈ S) ↦ ⟨hq,mem_univ _⟩)
  have hd : HasFDerivWithinAt F D S p :=
    ((hxs p hpS).differentiableWithinAt (by simp)).hasFDerivWithinAt.prodMk
      (ContinuousLinearMap.snd ℝ ℝ P).hasFDerivWithinAt
  have hper (v : P) (hv : v ∈ K) : Periodic (γ · v) L := (hf.periodic v hv).1
  have he : F p ∈ curveExterior K γ := ⟨hp,hsep⟩
  have H := SolidAngle.phase_affine_deriv hL hK hu hf.curve.smooth hper he hd (fun _ hq ↦ hq.2)
  have hEq := DFunLike.congr_fun (H.fderivWithin ((uniqueDiffOn_univ.prod hu) p hpS)) w
  have hpFormula := (solid_angle_phase hL hK hu hf.curve.smooth hper).2 (F p) he
  rw [hEq,ContinuousLinearMap.comp_apply,hpFormula.2]
  congr 2
  exact congrArg Complex.ofReal
    (anchorSlope_apply hL hu hp w hf.curve.smooth (hf.framed p.2 hp).smooth hsep).symm

end GPFilament.RelativePhase

end
