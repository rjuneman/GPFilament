/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Curve.CoordinateMaps
public import GPFilament.Curve.CoordinateGeometry
public import GPFilament.Curve.CoordinateCompactness

/-! # The coordinate matrix at zero graph -/

@[expose] public noncomputable section

open Function Set
open scoped ContDiff InnerProductSpace Matrix

namespace GPFilament.Coordinate

open FieldChart FieldRecovery FieldMaps

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "ℂ³" => EuclideanSpace ℂ (Fin 3)
local notation "EndC" => (ℂ³ →L[ℂ] ℂ³)

variable {L : ℝ} [Fact (0 < L)]
variable {r σ R K : ℝ} (S : Solver L r σ (R+1) K)

theorem zeroGraph_eq (b : Background) : b.graph 0 0 = b.c := by
  funext s
  simp [Background.graph]

theorem zeroGraph_chart {a ρ₁ : ℝ} {b : Background} (hb : b.IsSmooth L a) (hρ₁ : 0 ≤ ρ₁) :
    b.IsChart L ρ₁ 0 0 0 1 := by
  refine ⟨⟨contDiff_const,fun _ ↦ rfl⟩,⟨contDiff_const,fun _ ↦ rfl⟩,
    ChartPrimitive.mean_const _,⟨fun _ ↦ by simpa using hρ₁,by simpa using hρ₁⟩,?_⟩
  rw [zeroGraph_eq]
  exact hb.loop.framed.speed

theorem zeroGraph_frame {a : ℝ} {b : Background} (hb : b.IsSmooth L a) :
    b.loopFrame L 1 0 0 = (b.e₁,b.e₂) := by
  let T := framedTangent 1 b.c
  have hΓ : IsSmoothPeriodic L b.c := ⟨hb.loop.framed.smooth,hb.loop.periodic⟩
  have hT : IsSmoothPeriodic L T := by
    rw [show T = deriv b.c from funext fun _ ↦ by simp [T,framedTangent]]
    exact hΓ.deriv
  have hcross (s : ℝ) : Field.cross (T s) (b.e₁ s) = b.e₂ s := by
    have h := NormalKernel.cross_tangent_columns hb.loop.framed s !₂[1,0]
    simpa [T,NormalKernel.columns_apply,NormalKernel.rotR_apply] using h
  have hnonzero (s : ℝ) : Field.cross (T s) (b.e₁ s) ≠ 0 := by
    rw [hcross]
    have hnorm : ‖b.e₂ s‖ = 1 := (hb.loop.framed.orthonormal s).norm_eq_one 1
    exact norm_ne_zero_iff.mp (hnorm.trans_ne one_ne_zero)
  have hspec := periodicFrame_spec (Fact.out : 0 < L) hT
    ⟨hb.loop.framed.smooth_fst,hb.loop.periodic_fst⟩ hb.loop.framed.norm_tangent hnonzero
  have h₁ : periodicFrame₁ L T b.e₁ = b.e₁ := hspec.2.2.2.2.2
    (fun s ↦ ⟨(hb.loop.framed.orthonormal s).norm_eq_one 0,hb.loop.framed.inner_tangent_fst s⟩) (by
      intro s s'
      simp only [← Field.cross_apply,hcross]
      exact (hb.loop.connection s).trans (hb.loop.connection s').symm)
  have h₂ : periodicFrame₂ L T b.e₁ = b.e₂ := by
    funext s
    change Field.cross (T s) (periodicFrame₁ L T b.e₁ s) = b.e₂ s
    rw [h₁,hcross]
  unfold Background.loopFrame
  rw [zeroGraph_eq]
  exact Prod.ext h₁ h₂

omit [Fact (0 < L)] in
theorem zeroGraph_components {a : ℝ} {b : Background} (hb : b.IsSmooth L a) (s : ℝ) :
    backgroundComponents b s (b.e₁ s) = !₂[1,0,0] ∧
      backgroundComponents b s (b.e₂ s) = !₂[0,1,0] ∧
      backgroundComponents b s (framedTangent 1 b.c s) = !₂[0,0,1] := by
  have ht : framedTangent 1 b.c s = deriv b.c s := by simp [framedTangent]
  let e : Fin 3 → ℝ³ := ![framedTangent 1 b.c s,b.e₁ s,b.e₂ s]
  have h (i j : Fin 3) : ⟪e i,e j⟫_ℝ = if i = j then 1 else 0 :=
    orthonormal_iff_ite.mp (hb.loop.framed.frameOrthonormal s) i j
  have h' (i : Fin 3) : backgroundComponents b s (e i) =
      !₂[(if i = 1 then 1 else 0 : ℂ),(if i = 2 then 1 else 0 : ℂ),(if i = 0 then 1 else 0 : ℂ)] := by
    have h1 : ⟪e i,b.e₁ s⟫_ℝ = if i = 1 then 1 else 0 := h i 1
    have h2 : ⟪e i,b.e₂ s⟫_ℝ = if i = 2 then 1 else 0 := h i 2
    have h0 : ⟪e i,deriv b.c s⟫_ℝ = if i = 0 then 1 else 0 := ht ▸ h i 0
    unfold backgroundComponents
    simp only [h1,h2,h0,complexTriple,Matrix.cons_val_zero,Matrix.cons_val_one,apply_ite,
      Complex.ofReal_zero,Complex.ofReal_one]
  exact ⟨by simpa [e] using h' 1,by simpa [e] using h' 2,by simpa [e] using h' 0⟩

omit [Fact (0 < L)] in
theorem zeroGraph_corrections {a : ℝ} {b : Background} (hb : b.IsSmooth L a) :
    frameCorrection b b.e₁ b.e₂ (framedTangent 1 b.c) = 0 ∧
      tangentCorrection b (framedTangent 1 b.c) = 0 := by
  have hI : columns (!₂[1,0,0] : ℂ³) !₂[0,1,0] !₂[0,0,1] = ContinuousLinearMap.id ℂ ℂ³ := by
    apply ContinuousLinearMap.ext
    intro x
    rw [columns_apply,ContinuousLinearMap.id_apply]
    ext i
    fin_cases i <;> simp [smul_eq_mul]
  have h0 : columns (0 : ℂ³) 0 0 = 0 := by
    apply ContinuousLinearMap.ext
    intro x
    simp [columns_apply]
  constructor
  · funext s
    obtain ⟨h₁,h₂,hT⟩ := zeroGraph_components hb s
    rw [frameCorrection,h₁,h₂,hT,hI,sub_self]
    rfl
  · funext s
    obtain ⟨_,_,hT⟩ := zeroGraph_components hb s
    rw [tangentCorrection,hT]
    change columns 0 0 ((!₂[0,0,1] : ℂ³) - complexTriple 0 1) = 0
    have he : (!₂[0,0,1] : ℂ³) = complexTriple 0 1 := by
      ext i
      fin_cases i <;> simp [complexTriple]
    rw [he,sub_self,h0]

@[simp] theorem multiplyField_zero : multiplyField (L := L) 0 = 0 := by
  unfold multiplyField
  have hz : toCircle L (fun s ↦ ((0 : ℝ → EndC) s,deriv (0 : ℝ → EndC) s)) = 0 := by
    apply toCircle_of_pointwise
    intro s
    change (0 : EndC × EndC) = (0,deriv (0 : ℝ → EndC) s)
    rw [show (0 : ℝ → EndC) = fun _ ↦ 0 from rfl, deriv_const]
    rfl
  rw [hz]
  exact (multiplication L).map_zero

theorem coordinateZero_actual {a δ 𝔠 : ℝ} {b : Background} (hb : b.IsSmooth L a)
    (h : RecoveredGraph S b 0 0 0 1 δ 𝔠) :
    let p := coordinateInput (input L b 0 0 δ 𝔠)
    p ∈ coordinateDomain S ∧ correction S p = 0 := by
  intro p
  let u := input L b 0 0 δ 𝔠
  have hT : IsSmoothPeriodic L (framedTangent 1 b.c) := by
    rw [show framedTangent 1 b.c = deriv b.c from funext fun _ ↦ by simp [framedTangent]]
    exact (show IsSmoothPeriodic L b.c from ⟨hb.loop.framed.smooth,hb.loop.periodic⟩).deriv
  have hC (s : ℝ) : Field.cross (framedTangent 1 b.c s) (b.e₁ s) ≠ 0 := by
    have h' := NormalKernel.cross_tangent_columns hb.loop.framed s !₂[1,0]
    rw [show Field.cross (framedTangent 1 b.c s) (b.e₁ s) = b.e₂ s by
      simpa [NormalKernel.columns_apply,NormalKernel.rotR_apply] using h']
    have hnorm : ‖b.e₂ s‖ = 1 := (hb.loop.framed.orthonormal s).norm_eq_one 1
    exact norm_ne_zero_iff.mp (hnorm.trans_ne one_ne_zero)
  have hIn := h.frameInput
  rw [zeroGraph_eq] at hIn
  have hv := (loopFrame_eval S h.ready.1 hT ⟨hb.loop.framed.smooth_fst,hb.loop.periodic_fst⟩
    hb.loop.framed.norm_tangent hC hIn).2
  have hF (s : ℝ) : loopTangent S u (s : AddCircle L) = framedTangent 1 b.c s ∧
      loopFirst S u (s : AddCircle L) = b.e₁ s ∧ loopSecond S u (s : AddCircle L) = b.e₂ s := by
    have h1 := congrArg Prod.fst (zeroGraph_frame (L := L) hb)
    have h2 := congrArg Prod.snd (zeroGraph_frame (L := L) hb)
    change periodicFrame₁ L (fun s ↦ 1⁻¹ • deriv (b.graph 0 0) s) b.e₁ = b.e₁ at h1
    change periodicFrame₂ L (fun s ↦ 1⁻¹ • deriv (b.graph 0 0) s) b.e₁ = b.e₂ at h2
    rw [zeroGraph_eq] at h1 h2
    exact ⟨(hv s).1,(hv s).2.1.trans (congrFun h1 s),(hv s).2.2.trans (congrFun h2 s)⟩
  have hG (s : ℝ) : graphRows S 1 (by decide) u (s : AddCircle L) = deriv (deriv b.c) s := by
    have h0 : ContDiff ℝ ∞ (0 : ℝ → ℝ²) := contDiff_const
    rw [graphRows_actual S hb h0 (fun _ ↦ rfl) (u := u) rfl h.ready.1 h.graph h.speed h.graph_deriv h.point_domain,
      zeroGraph_eq,iteratedDeriv_succ (n := 1),iteratedDeriv_one]
  have hv'' := recoveryValues_eval S (u := u) h.loopDomain hb contDiff_const (fun _ ↦ rfl) rfl h.speed hG hF
  have hC' := buildCoordinateCorrection_actual S hb contDiff_const (fun _ ↦ rfl) (u := u) rfl h.loopDomain hv''
  simp only [(zeroGraph_corrections hb).1,(zeroGraph_corrections hb).2,multiplyField_zero,
    map_zero,zero_apply,zero_add] at hC'
  refine ⟨⟨loopFrameDomain_cutInput S (by decide : 3 ≤ 3) h.loopDomain,?_⟩,hC'⟩
  change ‖buildCoordinateCorrection S (coordinateInput u).1 (coordinateInput u).2‖ < 1
  rw [hC',norm_zero]
  exact zero_lt_one

/-- The coordinate operator sends any admissible variation to its normal coefficients and tangential mean. -/
theorem toLoop_chartVariation {a δ 𝔠 β βy lam : ℝ} {b : Background} (hb : b.IsSmooth L a)
    {f y : ℝ → ℝ²} {g η : ℝ → ℝ} (hf : IsSmoothPeriodic L f) (hy : IsSmoothPeriodic L y)
    (h : RecoveredGraph S b f g β lam δ 𝔠) (hη : b.IsChartVariation L f g y βy η)
    (hp : coordinateInput (input L b f β δ 𝔠) ∈ coordinateDomain S) :
    b.loopCoeff L lam f g y η =
      (toLoop S (coordinateInput (input L b f β δ 𝔠))).apply (directionCoeff L y βy) := by
  let u := input L b f β δ 𝔠
  let p := coordinateInput u
  let Γ := b.graph f g
  let T := framedTangent lam Γ
  let e := b.loopFrame L lam f g
  have hl : 0 < lam := by linarith [h.speed_pos]
  have hT : IsSmoothPeriodic L T := by
    have hΓ : IsSmoothPeriodic L Γ := ⟨h.framed.framed.smooth,h.framed.periodic⟩
    exact ⟨hΓ.deriv.smooth.const_smul _,fun s ↦ by
      change lam⁻¹ • deriv Γ (s+L) = lam⁻¹ • deriv Γ s
      rw [hΓ.deriv.periodic s]⟩
  have hunit (s : ℝ) : ‖T s‖ = 1 := by
    change ‖lam⁻¹ • deriv (b.graph f g) s‖ = 1
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hl),h.framed.framed.speed s,inv_mul_cancel₀ hl.ne']
  have hF (s : ℝ) : loopTangent S u (s : AddCircle L) = T s ∧
      loopFirst S u (s : AddCircle L) = e.1 s ∧ loopSecond S u (s : AddCircle L) = e.2 s :=
    (loopFrame_eval S h.ready.1 hT ⟨hb.loop.framed.smooth_fst,hb.loop.periodic_fst⟩ hunit
      h.transverse h.frameInput).2 s
  have hG (s : ℝ) : graphRows S 1 (by decide) u (s : AddCircle L) = deriv (deriv Γ) s := by
    rw [graphRows_actual S hb hf.smooth hf.periodic (u := u) rfl h.ready.1 h.graph h.speed h.graph_deriv h.point_domain,
      iteratedDeriv_succ (n := 1),iteratedDeriv_one]
  have hvalues := recoveryValues_eval S (u := u) h.loopDomain hb hf.smooth hf.periodic rfl h.speed hG hF
  have hcor := buildCoordinateCorrection_actual S hb hf.smooth hf.periodic (u := u) rfl h.loopDomain hvalues
  have hrec : (toBackground S p).apply (b.loopCoeff L lam f g y η) = directionCoeff L y βy := by
    unfold toBackground correction
    change (recoveryMatrix (buildCoordinateCorrection S (coordinateInput u).1 (coordinateInput u).2)).apply _ = _
    rw [hcor]
    exact recoveryMatrix_chartVariation hb hy h.framed hη
  let X := b.variation y η
  let w := variationNormal e.1 e.2 X
  have hw : IsSmoothPeriodic L w := variationNormal_smooth_periodic
    ⟨h.framed.framed.smooth_fst,h.framed.periodic_fst⟩
    ⟨h.framed.framed.smooth_snd,h.framed.periodic_snd⟩ (b.variation_smooth_periodic hb hy hη.1)
  have hrepr := loopCoeff_eq_directionCoeff hb hy hη.1 h.framed
  have hM : HasMeanMode (b.loopCoeff L lam f g y η) := by
    rw [hrepr]
    exact directionCoeff_meanMode _ _
  have hR : IsRapid (b.loopCoeff L lam f g y η) := by
    rw [hrepr]
    exact directionCoeff_rapid hw _
  rw [← hrec,(coordinates_inverse S hp hM hR).2.2.1]

end GPFilament.Coordinate
