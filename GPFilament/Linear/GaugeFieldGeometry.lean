/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.TubeBackground
public import GPFilament.Linear.ExteriorGeometry
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import GPFilament.Approximation.TubeCutoffGeometry

/-! # The moving tube and its pullbacks in physical coordinates -/

@[expose] public noncomputable section

open Set Metric Function Filter ContinuousLinearMap
open scoped ContDiff InnerProductSpace Topology Matrix Pointwise

namespace GPFilament.GaugeField

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "Q" => ℝ × ℝ²

def point (B : FilamentData) (t s : ℝ) (z : ℝ²) : ℝ³ :=
  tubePoint (B.γ · t) (B.e₁ · t) (B.e₂ · t) s z

abbrev dist (B : FilamentData) (t : ℝ) (x : ℝ³) := Metric.infDist x (range (B.γ · t))

theorem point_scale (B : FilamentData) (he : 0 < B.ε) (t s : ℝ) (y : ℝ²) :
    point B t s (B.ε • y) = B.ε • B.point t s y := by
  simp only [point, FilamentData.point, FilamentData.curve, tubePoint, smul_add,
    PiLp.smul_apply, smul_eq_mul, smul_smul, mul_inv_cancel₀ he.ne', one_smul]

theorem dist_scale (B : FilamentData) (he : 0 < B.ε) (t : ℝ) (x : ℝ³) :
    dist B t (B.ε • x) = B.ε * B.dist t x := by
  have H : range (B.γ · t) = B.ε • range (B.curve t) := by
    rw [← image_smul, ← range_comp]
    congr 1
    funext s
    simp [FilamentData.curve,smul_smul,mul_inv_cancel₀ he.ne']
  change infDist (B.ε • x) (range (B.γ · t)) = _
  rw [H,infDist_smul₀,Real.norm_of_nonneg he.le]
  rfl

theorem deriv_curve (B : FilamentData) (he : 0 < B.ε) (t s : ℝ)
    (hs : ContDiff ℝ ∞ (B.curve t)) :
    deriv (B.γ · t) s = B.ε • deriv (B.curve t) s := by
  have h := (hs.differentiable (by simp) s).hasDerivAt.const_smul B.ε
  have H : (fun s ↦ B.ε • B.curve t s) = (B.γ · t) := by
    funext s
    simp [FilamentData.curve,smul_smul,mul_inv_cancel₀ he.ne']
  change HasDerivAt (fun s ↦ B.ε • B.curve t s) _ s at h
  rw [H] at h
  exact h.deriv

theorem physical_tube {B : FilamentData} {K : ℝ} (h : IsMovingTube K B)
    {t : ℝ} (ht : t ∈ Icc 0 B.T) :
    IsControlledTube K B.L (8*B.d) (speed B.γ t) (B.γ · t) (B.e₁ · t) (B.e₂ · t) := by
  obtain ⟨hL,_,he,hd⟩ := h.positive
  have H := h.tubes t ht
  let c := B.curve t
  let γ := (B.γ · t)
  let lam₀ := speed B.γ t / B.ε
  have hγ : γ = B.ε • c := by
    funext s
    simp [γ,c,FilamentData.curve,smul_smul,mul_inv_cancel₀ he.ne']
  have hLam : 0 < speed B.γ t := (div_pos_iff_of_pos_right he).mp H.framed.pos
  have hLamEq : speed B.γ t = B.ε * lam₀ := by
    dsimp [lam₀]
    exact (mul_div_cancel₀ _ he.ne').symm
  have hD (s : ℝ) : deriv γ s = B.ε • deriv c s := deriv_curve B he t s H.framed.smooth
  have hD₂ (s : ℝ) : deriv (deriv γ) s = B.ε • deriv (deriv c) s := by
    rw [funext hD]
    have hh := (contDiff_infty_iff_deriv.mp H.framed.smooth).2.differentiable (by simp) s
    exact (hh.hasDerivAt.const_smul B.ε).deriv
  have hRad : IsTubeRadius B.L γ (8*B.d) := by
    refine ⟨by positivity,fun x hx ↦ ?_⟩
    let x' := B.ε⁻¹ • x
    have hx' : B.ε • x' = x := by simp [x',smul_smul,mul_inv_cancel₀ he.ne']
    have hv : B.dist t x' < 8*B.d/B.ε := by
      apply (lt_div_iff₀ he).mpr
      rw [mul_comm,← dist_scale B he t x',hx']
      exact hx
    have hs (s : ℝ) : x - γ s = B.ε • (x' - c s) := by
      rw [← hx',smul_sub]
      exact congrArg (fun z ↦ B.ε • x' - z) (congrFun hγ s)
    have hEquiv (s : ℝ) :
        (s ∈ Ico 0 B.L ∧ ‖x - γ s‖ < 8*B.d ∧ ⟪x-γ s,deriv γ s⟫_ℝ = 0) ↔
        (s ∈ Ico 0 B.L ∧ ‖x' - c s‖ < 8*B.d/B.ε ∧ ⟪x'-c s,deriv c s⟫_ℝ = 0) := by
      rw [hs,hD,norm_smul,Real.norm_of_nonneg he.le,real_inner_smul_left,real_inner_smul_right]
      simp only [mul_eq_zero,he.ne',false_or]
      rw [lt_div_iff₀ he,mul_comm B.ε]
    obtain ⟨s,hs,hu⟩ := H.radius.2 x' hv
    exact ⟨s,(hEquiv s).mpr hs,fun y hy ↦ hu y ((hEquiv y).mp hy)⟩
  have hCurv (s : ℝ) :
      normalCurvature (speed B.γ t) γ (B.e₁ · t) (B.e₂ · t) s =
        B.ε⁻¹ • normalCurvature lam₀ c (B.e₁ · t) (B.e₂ · t) s := by
    unfold normalCurvature
    rw [hD₂,hLamEq]
    ext i
    fin_cases i <;> simp [PiLp.smul_apply,real_inner_smul_left] <;>
      field_simp [he.ne',show lam₀ ≠ 0 from H.framed.pos.ne']
  refine ⟨hL,?_,?_,hRad,?_,?_⟩
  · refine ⟨hLam,?_,H.framed.smooth_fst,H.framed.smooth_snd,?_,H.framed.orthonormal,?_⟩
    · change ContDiff ℝ ∞ γ
      rw [hγ]
      exact H.framed.smooth.const_smul B.ε
    · intro s
      change ‖deriv γ s‖ = _
      rw [hD,norm_smul,Real.norm_of_nonneg he.le,H.framed.speed]
      exact hLamEq.symm
    · intro s
      have hh := H.framed.cross_eq s
      change _ = (speed B.γ t)⁻¹ • deriv γ s
      rw [hh,hD,hLamEq,smul_smul]
      congr 1
      field_simp [he.ne',show lam₀ ≠ 0 from H.framed.pos.ne']
  · refine ⟨?_,H.periodic.2⟩
    change Periodic γ B.L
    rw [hγ]
    exact fun s ↦ congrArg (fun x ↦ B.ε • x) (H.periodic.1 s)
  · intro s
    change (8*B.d)*‖normalCurvature _ γ _ _ s‖ ≤ _
    rw [hCurv,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr he.le),← mul_assoc,← div_eq_mul_inv]
    exact H.curvature s
  · intro s
    have hh := mul_le_mul_of_nonneg_left (H.connection s) he.le
    have heq : B.ε * (8*B.d/B.ε) = 8*B.d := mul_div_cancel₀ _ he.ne'
    rw [← mul_assoc,heq] at hh
    calc
      _ ≤ B.ε*(K*lam₀) := hh
      _ = _ := by rw [hLamEq]; ring

theorem point_in_tube {K : ℝ} {B : FilamentData} (h : IsMovingTube K B)
    {t : ℝ} (ht : t ∈ Icc 0 B.T) (s : ℝ) {z : ℝ²} (hz : ‖z‖ < 8*B.d) :
    dist B t (point B t s z) = ‖z‖ :=
  Exterior.axisDist_tubePoint (physical_tube h ht) s hz

theorem point_exists {K : ℝ} {B : FilamentData} (h : IsMovingTube K B)
    {t : ℝ} (ht : t ∈ Icc 0 B.T) {x : ℝ³} (hx : dist B t x < 8*B.d) :
    ∃ p : Q, p.1 ∈ Ico 0 B.L ∧ ‖p.2‖ < 8*B.d ∧ point B t p.1 p.2 = x := by
  have H := physical_tube h ht
  obtain ⟨p,hp,he⟩ := (tubePoint_bijOn H.framed H.period H.periodic.1 H.radius).surjOn hx
  exact ⟨p,hp.1,mem_ball_zero_iff.mp hp.2,he⟩

/-- A periodic model on the tube, extended by zero off the tube. -/
def pull {E : Type*} [Zero E] (B : FilamentData) (f : ℝ → ℝ² → ℝ → E)
    (x : ℝ³) (t : ℝ) : E := by
  classical
  exact if h : ∃ p : Q, p.1 ∈ Ico 0 B.L ∧ ‖p.2‖ < 8*B.d ∧ point B t p.1 p.2 = x then
    f h.choose.1 h.choose.2 t else 0

theorem pull_point {E : Type*} [Zero E] {B : FilamentData} {K : ℝ}
    (h : IsMovingTube K B) {f : ℝ → ℝ² → ℝ → E} {t : ℝ} (ht : t ∈ Icc 0 B.T)
    (hper : ∀ z, ‖z‖ < 8*B.d → Periodic (fun s ↦ f s z t) B.L)
    (s : ℝ) {z : ℝ²} (hz : ‖z‖ < 8*B.d) :
    pull B f (point B t s z) t = f s z t := by
  have H := physical_tube h ht
  have hPair : Periodic (fun s ↦ (point B t s z,f s z t)) B.L :=
    fun s ↦ Prod.ext (Exterior.tubePoint_periodic H z s) (hper z hz s)
  obtain ⟨s',hs',he⟩ := hPair.exists_mem_Ico₀ H.period s
  have hRep : ∃ p : Q, p.1 ∈ Ico 0 B.L ∧ ‖p.2‖ < 8*B.d ∧
      point B t p.1 p.2 = point B t s z :=
    ⟨(s',z),hs',hz,(congrArg Prod.fst he).symm⟩
  have hEq : hRep.choose = (s',z) :=
    (tubePoint_bijOn H.framed H.period H.periodic.1 H.radius).injOn
      ⟨hRep.choose_spec.1,mem_ball_zero_iff.mpr hRep.choose_spec.2.1⟩
      ⟨hs',mem_ball_zero_iff.mpr hz⟩ (hRep.choose_spec.2.2.trans (congrArg Prod.fst he))
  classical
  rw [pull,dite_eq_left hRep,hEq]
  exact (congrArg Prod.snd he).symm

theorem dist_below {B : FilamentData} {K r : ℝ} (h : IsMovingTube K B)
    {x : ℝ³} {t : ℝ} (ht : t ∈ Icc 0 B.T) (hx : dist B t x < r) :
    ∀ᶠ p in 𝓝[(univ : Set ℝ³) ×ˢ Icc 0 B.T] (x,t), dist B p.2 p.1 < r := by
  obtain ⟨y,⟨s,hs⟩,hy⟩ := (infDist_lt_iff (range_nonempty (B.γ · t))).mp hx
  have hSm := h.frameSmooth _ (mem_insert _ _)
  have hc : ContinuousOn (fun p : ℝ³ × ℝ ↦ ‖p.1 - B.γ s p.2‖)
      (univ ×ˢ Icc 0 B.T) :=
    continuous_fst.continuousOn.sub (hSm.continuousOn.comp
      (continuous_const.prodMk continuous_snd).continuousOn
      (show MapsTo (fun p : ℝ³ × ℝ ↦ (s,p.2)) (univ ×ˢ Icc 0 B.T)
        (univ ×ˢ Icc 0 B.T) from fun p hp ↦ ⟨mem_univ _,hp.2⟩)) |>.norm
  have hP : (x,t) ∈ (univ : Set ℝ³) ×ˢ Icc 0 B.T := ⟨mem_univ _,ht⟩
  rw [← hs,dist_eq_norm] at hy
  filter_upwards [(hc (x,t) hP).eventually_lt tendsto_const_nhds hy] with p hp
  exact (infDist_le_dist_of_mem (mem_range_self s)).trans_lt (by rwa [dist_eq_norm])

theorem dist_above {B : FilamentData} {K r : ℝ} (h : IsMovingTube K B)
    {x : ℝ³} {t : ℝ} (ht : t ∈ Icc 0 B.T) (hx : r < dist B t x) :
    ∀ᶠ p in 𝓝[(univ : Set ℝ³) ×ˢ Icc 0 B.T] (x,t), r < dist B p.2 p.1 := by
  let a := (r+dist B t x)/2
  have ha : r < a := by dsimp [a]; linarith
  have hax : a < dist B t x := by dsimp [a]; linarith
  have hPer (τ : ℝ) (hτ : τ ∈ Icc 0 B.T) : Periodic (B.γ · τ) B.L :=
    (physical_tube h hτ).periodic.1
  obtain ⟨O,hO,hp,hSep⟩ := TubeCutoff.separated_neighborhood h.positive.1
    (h.frameSmooth _ (mem_insert _ _)) hPer (p := (x,t)) ht (fun s ↦ hax.trans_le
      ((infDist_le_dist_of_mem (mem_range_self s)).trans_eq (dist_eq_norm _ _)))
  filter_upwards [mem_nhdsWithin_of_mem_nhds (hO.mem_nhds hp),self_mem_nhdsWithin] with q hq hq'
  apply ha.trans_le ((le_infDist (range_nonempty (B.γ · q.2))).mpr ?_)
  rintro _ ⟨s,rfl⟩
  rw [dist_eq_norm]
  exact (hSep q ⟨hq',hq⟩ s).le

end GPFilament.GaugeField
