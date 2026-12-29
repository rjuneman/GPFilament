/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.CurveStepFamilyGeometry
import GPFilament.Approximation.StageResidualFamilyTubeRates
public import GPFilament.Inner.FirstApproximationFamilyCarrier
public import GPFilament.Inner.FirstApproximationFamilyDirection
public import GPFilament.Approximation.TransferSymbolTube

/-! # Tube inverse estimates with the spatial and temporal slots rescaled -/

@[expose] public noncomputable section

open Set Metric Function Filter ContinuousLinearMap
open scoped ContDiff Topology

namespace GPFilament.FirstApproximationFamily

open PhaseKernel ProfileUpdate TransferSymbol CurveStep

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "Fiber" => ℝ × ℝ²

variable {P E : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem scaleInput_norm {ε : ℝ} (hε : 0 ≤ ε) (hε₁ : ε ≤ 1) :
    ‖scaleInput (P := P) ε‖ ≤ 1 := by
  refine opNorm_le_bound _ zero_le_one fun z ↦ ?_
  change ‖(ε • z.1,ε*z.2.1,z.2.2)‖ ≤ 1*‖z‖
  simp only [one_mul,Prod.norm_def,norm_smul,Real.norm_of_nonneg hε,norm_mul]
  exact max_le_max (mul_le_of_le_one_left (show 0 ≤ max ‖z.1.1‖ ‖z.1.2‖ from norm_nonneg z.1) hε₁)
    (max_le_max (mul_le_of_le_one_left (norm_nonneg _) hε₁) le_rfl)

private theorem fiber_scale_derivative {V : Set P} {T ε d : ℝ}
    {X : Fiber × (ℝ × P) → ℝ³} {U : Set Fiber} {K' : Set (ℝ × P)}
    {A : Fiber × (ℝ × P) →ᴬ[ℝ] Fiber × (ℝ × P)} {x₀ : ℝ³} {q : Fiber × (ℝ × P)}
    (hε : 0 < ε) (hU : IsOpen U) (hu' : UniqueDiffOn ℝ K')
    (_hu : UniqueDiffOn ℝ (Icc 0 T ×ˢ V)) (hq : q ∈ U ×ˢ K')
    (hX : ContDiffOn ℝ ∞ X (tubeDomain d ×ˢ (Icc 0 T ×ˢ V)))
    (hm : MapsTo A (U ×ˢ K') (tubeDomain d ×ˢ (Icc 0 T ×ˢ V)))
    (he : A.contLinear = scaleInput ε) :
    fiberDeriv (fun z ↦ ε⁻¹ • (X (A z)-x₀)) U K' q =
      fiberDeriv X (tubeDomain d) (Icc 0 T ×ˢ V) (A q) := by
  have hS := hU.uniqueDiffOn.prod hu'
  have hX' := ((hX _ (hm hq)).differentiableWithinAt (by simp)).hasFDerivWithinAt
  have hG := ((hX'.comp q A.hasFDerivAt.hasFDerivWithinAt hm).sub_const x₀).const_smul ε⁻¹
  unfold fiberDeriv
  have H := hG.fderivWithin (hS _ hq)
  change fderivWithin ℝ (fun z ↦ ε⁻¹ • (X (A z)-x₀)) (U ×ˢ K') q = _ at H
  rw [H,he]
  apply ContinuousLinearMap.ext
  intro w
  have hscale : scaleInput ε ((w,0) : Fiber × (ℝ × P)) = (ε • w,0) := by
    change (ε • w, scaleTime ε (0 : ℝ × P)) = _
    rw [map_zero]
  change ε⁻¹ • fderivWithin ℝ X (tubeDomain d ×ˢ (Icc 0 T ×ˢ V)) (A q) (scaleInput ε (w,0)) = _
  rw [hscale]
  rw [← show ε • (w,(0 : ℝ × P)) = (ε • w,0) from by simp, map_smul,smul_smul,inv_mul_cancel₀ hε.ne',one_smul]
  rfl

set_option maxHeartbeats 2600000 in
theorem scaled_tube_transfer {L m₀ : ℝ} (hL : 0 < L) (hm₀ : 0 < m₀) (M : ℕ → ℝ) :
    ∃ d > 0, ∀ n : ℕ, ∃ C ≥ 0,
    ∀ {V : Set P} {ε T R B : ℝ} {lam : ℝ × P → ℝ}
      {γ e₁ e₂ : ℝ → ℝ × P → ℝ³} {f : ℝ³ → ℝ × P → E} {g : (ℝ × (ℝ × P)) × ℝ² → E},
      IsOpen V → Convex ℝ V → 0 < T → 0 < ε → ε ≤ 1 → ε*R ≤ d →
      let K := Icc 0 T ×ˢ V
      IsTubeFamily L (n+1+2) M m₀ K lam γ e₁ e₂ →
      (∀ a : P, ‖a‖ ≤ 1 → ∀ u ∈ ({γ,e₁,e₂} : Set (ℝ → ℝ × P → ℝ³)),
        IsBoundedFamily n M K (familyDirectionalRate K ε (0,a) u)) →
      ContDiffOn ℝ ∞ (uncurry f) (univ ×ˢ K) →
      JetBound n ((univ ×ˢ K) ×ˢ ball 0 R) g B →
      (∀ v ∈ uSet K, ∀ y ∈ ball 0 R, f (tubeLocation ε γ e₁ e₂ v y) v.2 = g (v,y)) →
      ∀ z ∈ scaledDomain V T ε, (∃ s, ‖ε • z.1 - γ s (scaleTime ε z.2)‖ < ε*R) →
        ∀ j ≤ n, ‖iteratedFDerivWithin ℝ j (uncurry f ∘ physicalScale ε) (scaledDomain V T ε) z‖ ≤ C*B := by
  obtain ⟨dI,hdI,hdI₁,D,hInv⟩ := tube_deriv_invertible (P := ℝ × P) hL hm₀ M
  obtain ⟨dR,hdR,hRad⟩ := TubeCutoff.uniform_radius (P := ℝ × P) hL hm₀ M
  refine ⟨min dI dR,lt_min hdI hdR,?_⟩
  intro n
  obtain ⟨J,hJ,hTubeJ⟩ := tubeMap_jet (P := ℝ × P) (n+1) M hdI₁
  obtain ⟨M₀,hM₀,hM⟩ := StageResidualFamily.tubeMap_jet_of_families (Q := ℝ × P) n M
  let B₀ := J+M₀
  have hB₀ : 0 ≤ B₀ := add_nonneg hJ hM₀
  obtain ⟨C,hC,hI⟩ := StageResidualFamily.transfer_of_derivative (H := Fiber) (E := ℝ³) (F := E) (Q := ℝ × P) n (D := D) hB₀
  refine ⟨C,hC,?_⟩
  intro V ε T R B lam γ e₁ e₂ f g ho hv hT hε hε₁ hd K hTube hPr hf hg he z hz hNear j hj
  let X := tubeMap γ e₁ e₂
  let K' := Icc 0 (T/ε) ×ˢ V
  let Tdom := tubeDomain (ε*R)
  let O := tubeDomain dI ×ˢ K
  let out := scaledDomain V T ε
  have hT' := div_pos hT hε
  have hKu := (uniqueDiffOn_Icc hT).prod ho.uniqueDiffOn
  have hKu' := (uniqueDiffOn_Icc hT').prod ho.uniqueDiffOn
  have hOu : UniqueDiffOn ℝ O := (isOpen_univ.prod isOpen_ball).uniqueDiffOn.prod hKu
  have hX := hTubeJ hKu (IsTubeFamily.of_le hTube (by omega))
  have hzPhys := scaleTime_mem hε hz.2
  have hr : 0 < ε*R := by
    obtain ⟨s,hs⟩ := hNear
    exact (norm_nonneg _).trans_lt hs
  obtain ⟨s,w,hw,hpoint⟩ := StageResidual.covered_by_tube hL (hTube.framed _ hzPhys) (hTube.periodic _ hzPhys).1
    (hRad (by omega : 2 ≤ n+1+2) hKu hTube _ hzPhys _ ⟨hr,hd.trans (min_le_right _ _)⟩) hNear
  let A₀ : (Fiber × (ℝ × P)) →ᴬ[ℝ] (Fiber × (ℝ × P)) := {
    toFun := fun v ↦ ((s,w)+ε • v.1,scaleTime ε v.2)
    linear := (scaleInput ε).toLinearMap
    map_vadd' := fun y x ↦ by
      change ((s,w)+ε • (x.1+y.1),scaleTime ε (x.2+y.2)) =
        (ε • x.1+((s,w)+ε • y.1),scaleTime ε x.2+scaleTime ε y.2)
      rw [smul_add,map_add]
      exact Prod.ext (by abel_nf) rfl
    cont := by
      exact ((continuous_const (y := (s,w))).add
        ((continuous_const (y := ε)).smul continuous_fst)).prodMk
        ((scaleTime ε).continuous.comp continuous_snd) }
  let U := (fun y : Fiber ↦ (s,w)+ε • y) ⁻¹' Tdom
  have hU : IsOpen U := (isOpen_univ.prod isOpen_ball).preimage
    ((continuous_const (y := (s,w))).add ((continuous_const (y := ε)).smul continuous_id))
  have hUC : Convex ℝ U := ((convex_univ : Convex ℝ (univ : Set ℝ)).prod (convex_ball _ _)).affine_preimage
    (ContinuousAffineMap.const ℝ Fiber (s,w) +
      (ε • ContinuousLinearMap.id ℝ Fiber).toContinuousAffineMap).toAffineMap
  have hU₀ : (0 : Fiber) ∈ U := by
    change (s,w)+ε • (0 : Fiber) ∈ Tdom
    rw [smul_zero,add_zero]
    exact ⟨mem_univ _,hw⟩
  have hm : MapsTo A₀ (U ×ˢ K') O := by
    intro x hx
    have hx' : (s,w)+ε • x.1 ∈ Tdom := hx.1
    refine ⟨⟨mem_univ _,ball_subset_ball (hd.trans (min_le_left _ _)) hx'.2⟩,scaleTime_mem hε hx.2⟩
  let G (x : Fiber × (ℝ × P)) := ε⁻¹ • X (A₀ x)
  have hGsm : ContDiffOn ℝ ∞ G (U ×ˢ K') :=
    (hX.smooth.comp A₀.contDiff.contDiffOn hm).const_smul ε⁻¹
  have hDeriv {U' : Set Fiber} {K'' : Set (ℝ × P)} (ho' : IsOpen U')
      (hu' : UniqueDiffOn ℝ K'') (hm' : MapsTo A₀ (U' ×ˢ K'') O) :
      ∀ a : Fiber × (ℝ × P), ‖a‖ ≤ 1 →
        JetBound n (U' ×ˢ K'') (fun x ↦ fderivWithin ℝ G (U' ×ˢ K'') x a) B₀ := by
    intro a ha
    let a₁ : Fiber × (ℝ × P) := (a.1,a.2.1,0)
    let a₂ : Fiber × (ℝ × P) := (0,0,a.2.2)
    have h₁ : ‖a₁‖ ≤ 1 := by
      simp only [a₁,Prod.norm_def,norm_zero,max_le_iff] at ha ⊢
      exact ⟨ha.1,ha.2.1,zero_le_one⟩
    have h₂ : ‖a.2.2‖ ≤ 1 := ((norm_snd_le a.2).trans (norm_snd_le a)).trans ha
    let S := U' ×ˢ K''
    have hs := ho'.uniqueDiffOn.prod hu'
    have h1 := MotionFamily.JetBound.directional hX hOu (e := a₁) h₁
    have h2 : JetBound n O (fun x ↦ ε⁻¹ • fderivWithin ℝ X O x a₂) M₀ :=
      (hM hdI₁ hKu (hPr a.2.2 h₂ γ (by simp))
        (hPr a.2.2 h₂ e₁ (by simp)) (hPr a.2.2 h₂ e₂ (by simp))).congr
        (fun x hx ↦ StageResidualFamily.tube_parameter_direction hKu
          hTube.curve.smooth hTube.fst.smooth hTube.snd.smooth hX.smooth hx)
    have hA₀ : ‖A₀.contLinear‖ ≤ 1 := scaleInput_norm hε.le hε₁
    refine ((h1.add h2 hOu).affine A₀ hOu hs hm' hA₀).congr ?_
    intro x hx
    have HG := ((((hX.smooth _ (hm' hx)).differentiableWithinAt (by simp)).hasFDerivWithinAt.comp x
      A₀.hasFDerivAt.hasFDerivWithinAt hm').const_smul ε⁻¹).fderivWithin (hs x hx)
    change fderivWithin ℝ G (U' ×ˢ K'') x = _ at HG
    change fderivWithin ℝ G (U' ×ˢ K'') x a = _
    rw [HG]
    change ε⁻¹ • fderivWithin ℝ X O (A₀ x) (scaleInput ε a) =
      fderivWithin ℝ X O (A₀ x) a₁ + ε⁻¹ • fderivWithin ℝ X O (A₀ x) a₂
    rw [show scaleInput ε a = ε • a₁+a₂ by
      change (ε • a.1,ε*a.2.1,a.2.2) = _
      simp [a₁,a₂,Prod.smul_mk,Prod.add_def],
      map_add,map_smul,smul_add,smul_smul,inv_mul_cancel₀ hε.ne',one_smul]
  have hS : UniqueDiffOn ℝ (U ×ˢ K') := hU.uniqueDiffOn.prod hKu'
  have hg₀ := StageResidualFamily.operator_jet_of_unit hS hB₀
    (hGsm.fderivWithin hS (by simp)) (hDeriv hU hKu' hm)
  let S := ((univ : Set ℝ) ×ˢ K) ×ˢ ball (0 : ℝ²) R
  let A₁ : (Fiber × (ℝ × P)) →ᴬ[ℝ] ((ℝ × (ℝ × P)) × ℝ²) := {
    toFun := fun x ↦ ((s+ε*x.1.1,scaleTime ε x.2),ε⁻¹ • w+x.1.2)
    linear := ((((ε • fst ℝ ℝ ℝ²).comp (fst ℝ Fiber _)).prod
      ((scaleTime ε).comp (snd ℝ Fiber _))).prod ((snd ℝ ℝ ℝ²).comp (fst ℝ Fiber _))).toLinearMap
    map_vadd' := fun x y ↦ by
      change ((s+ε*(y.1.1+x.1.1),scaleTime ε (y.2+x.2)),ε⁻¹ • w+(y.1.2+x.1.2)) =
        ((ε*y.1.1+(s+ε*x.1.1),scaleTime ε y.2+scaleTime ε x.2),y.1.2+(ε⁻¹ • w+x.1.2))
      rw [mul_add,map_add]
      exact Prod.ext (Prod.ext (by abel_nf) rfl) (by abel_nf)
    cont := by
      exact (((continuous_const (y := s)).add
        ((continuous_const (y := ε)).mul (continuous_fst.comp continuous_fst))).prodMk
        ((scaleTime ε).continuous.comp continuous_snd)).prodMk
        ((continuous_const (y := ε⁻¹ • w)).add (continuous_snd.comp continuous_fst))
  }
  -- The local inverse changes only the coordinates, so the estimate concerns the same field.
  have hm₁ : MapsTo A₁ (U ×ˢ K') S := by
    intro x hx
    refine ⟨⟨mem_univ _,scaleTime_mem hε hx.2⟩,?_⟩
    have hx' : (s,w)+ε • x.1 ∈ Tdom := hx.1
    have hw' : ‖w + ε • x.1.2‖ < ε*R := mem_ball_zero_iff.mp hx'.2
    rw [mem_ball_zero_iff]
    change ‖ε⁻¹ • w + x.1.2‖ < R
    rw [← show ε⁻¹ • (w+ε • x.1.2) = ε⁻¹ • w+x.1.2 from by rw [smul_add,smul_smul,inv_mul_cancel₀ hε.ne',one_smul],
      norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hε.le),← div_eq_inv_mul,div_lt_iff₀ hε]
    simpa only [mul_comm] using hw'
  have hA₁ : ‖A₁.contLinear‖ ≤ 1 := by
    refine opNorm_le_bound _ zero_le_one fun x ↦ ?_
    change ‖((ε*x.1.1,ε*x.2.1,x.2.2),x.1.2)‖ ≤ 1*‖x‖
    simp only [one_mul,Prod.norm_def,norm_mul,Real.norm_of_nonneg hε.le]
    exact max_le (max_le ((mul_le_of_le_one_left (norm_nonneg _) hε₁).trans
      ((le_max_left _ _).trans (le_max_left _ _))) (max_le
      ((mul_le_of_le_one_left (norm_nonneg _) hε₁).trans ((le_max_left _ _).trans (le_max_right _ _)))
      ((le_max_right _ _).trans (le_max_right _ _)))) ((le_max_right _ _).trans (le_max_left _ _))
  have H := hg.affine A₁ ((uniqueDiffOn_univ.prod hKu).prod isOpen_ball.uniqueDiffOn) hS hm₁ hA₁
  have heq : EqOn ((uncurry f ∘ physicalScale ε) ∘ forward G) (g ∘ A₁) (U ×ˢ K') := by
    intro x hx
    have H' := he (A₁ x).1 (hm₁ hx).1 (A₁ x).2 (hm₁ hx).2
    have hLoc : tubeLocation ε γ e₁ e₂ (A₁ x).1 (A₁ x).2 = X (A₀ x) := by
      unfold tubeLocation X tubeMap
      change tubePoint _ _ _ _ (ε • (ε⁻¹ • w + x.1.2)) =
        tubePoint _ _ _ _ (w + ε • x.1.2)
      rw [smul_add,smul_smul,mul_inv_cancel₀ hε.ne',one_smul]
      rfl
    change f (ε • (ε⁻¹ • X (A₀ x))) (scaleTime ε x.2) = g (A₁ x)
    rw [smul_smul,mul_inv_cancel₀ hε.ne',one_smul]
    rw [hLoc] at H'
    exact H'
  have hsmooth : ContDiffOn ℝ ∞ (uncurry f ∘ physicalScale ε) out :=
    hf.comp (physicalScale (P := P) ε).contDiff.contDiffOn (fun x hx ↦ ⟨mem_univ _,scaleTime_mem hε hx.2⟩)
  have bound := hI hU hUC ((convex_Icc 0 (T/ε)).prod hv) hKu' hU₀ hz.2 hGsm hg₀
    (fun x hx ↦ by
      obtain ⟨e,he,hB⟩ := hInv (by omega : 1 ≤ n+1+2) hKu hTube (A₀ x) (hm hx)
      have hd' : fiberDeriv (fun z ↦ ε⁻¹ • (X (A₀ z)-0)) U K' x =
          fiberDeriv X (tubeDomain dI) K (A₀ x) :=
        fiber_scale_derivative hε hU hKu' hKu hx hX.smooth hm rfl
      exact ⟨e,(by simpa only [sub_zero] using hd'.trans he),hB⟩)
    H hsmooth heq j hj
  have hG₀ : G (0,z.2) = z.1 := by
    change ε⁻¹ • X ((s,w)+ε • (0 : Fiber),scaleTime ε z.2) = _
    rw [smul_zero,add_zero,show X ((s,w),scaleTime ε z.2) = ε • z.1 from hpoint,
      smul_smul,inv_mul_cancel₀ hε.ne',one_smul]
  rwa [show forward G (0,z.2) = z from Prod.ext hG₀ rfl] at bound

end GPFilament.FirstApproximationFamily

end
