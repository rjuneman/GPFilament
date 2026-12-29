/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.LiftStaticReducedOperator
public import GPFilament.Linear.LiftStaticDriftSource
import GPFilament.Linear.LiftStaticLiftBounds
import GPFilament.Linear.LiftEnergyTangentBounds
import GPFilament.Linear.Lift
import GPFilament.Linear.LiftTube

/-! # Exact separation of the two sources in the static block -/

@[expose] public noncomputable section

open Set Metric Function Filter
open scoped ContDiff InnerProductSpace Laplacian Topology

namespace GPFilament.LiftStatic

open Projections LiftSize

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "Q" => ℝ × ℝ²

theorem transverseSource_congr {B : FilamentData} {t : ℝ} {f g : Q → ℂ} {p : Q}
    (h : f =ᶠ[𝓝 p] g) : transverseSource B t f p = transverseSource B t g p := by
  let V := (B.V · t) ∘ uncurry (B.point t)
  have he : (fun y ↦ f (p.1,y)) =ᶠ[𝓝 p.2] fun y ↦ g (p.1,y) :=
    h.comp_tendsto (continuous_const.prodMk continuous_id).continuousAt
  have hq : (fun p ↦ f p / V p) =ᶠ[𝓝 p] fun p ↦ g p / V p :=
    h.div EventuallyEq.rfl
  have h₀ : f p = g p := h.eq_of_nhds
  unfold transverseSource cartTransverse longitudinalCorrection along
  dsimp only
  rw [(InnerProductSpace.laplacian_congr_nhds he).eq_of_nhds,h.fderiv_eq,h₀,hq.fderiv_eq]

theorem transverseSource_add {B : FilamentData} {t : ℝ} {f g : Q → ℂ} {p : Q}
    (hf : ContDiffAt ℝ ∞ f p) (hg : ContDiffAt ℝ ∞ g p)
    (hV : B.cut ‖p.2‖ ≠ 0 → B.V (B.point t p.1 p.2) t ≠ 0)
    (hVs : DifferentiableAt ℝ ((B.V · t) ∘ uncurry (B.point t)) p) :
    transverseSource B t (fun p ↦ f p + g p) p =
      transverseSource B t f p + transverseSource B t g p := by
  let V := (B.V · t) ∘ uncurry (B.point t)
  let T := tangentDirection B t
  have h₀ : cartTransverse B t (fun p ↦ f p + g p) p =
      cartTransverse B t f p + cartTransverse B t g p := by
    have hf' : ContDiffAt ℝ 2 (fun y ↦ f (p.1,y)) p.2 :=
      (hf.of_le (by simp : (2 : ℕ∞ω) ≤ ∞)).comp _ (contDiff_prodMk_right _).contDiffAt
    have hg' : ContDiffAt ℝ 2 (fun y ↦ g (p.1,y)) p.2 :=
      (hg.of_le (by simp : (2 : ℕ∞ω) ≤ ∞)).comp _ (contDiff_prodMk_right _).contDiffAt
    unfold cartTransverse along
    dsimp only
    have hl := hf'.laplacian_add hg'
    change (Δ (fun y ↦ f (p.1,y) + g (p.1,y))) p.2 = _ at hl
    rw [hl,fderiv_fun_add (hf.differentiableAt (by simp)) (hg.differentiableAt (by simp))]
    simp only [FunLike.coe_add,Pi.add_apply,inner_add_right,mul_add,Complex.ofReal_add]
    ring
  unfold transverseSource
  rw [h₀]
  by_cases hb : B.cut ‖p.2‖ = 0
  · simp [hb]
  · have hn := hV hb
    let f₁ (x : Q) := f x / V x
    let g₁ (x : Q) := g x / V x
    have hVinv : DifferentiableAt ℝ (fun x ↦ (V x)⁻¹) p :=
      (((hasFDerivAt_inv hn).restrictScalars ℝ).comp p hVs.hasFDerivAt).differentiableAt
    have hfd : DifferentiableAt ℝ f₁ p := by
      unfold f₁
      simp_rw [div_eq_mul_inv]
      exact (hf.differentiableAt (by simp)).mul hVinv
    have hgd : DifferentiableAt ℝ g₁ p := by
      unfold g₁
      simp_rw [div_eq_mul_inv]
      exact (hg.differentiableAt (by simp)).mul hVinv
    have he : (fun x ↦ (f x + g x) / V x) = fun x ↦ f₁ x + g₁ x :=
      funext fun x ↦ add_div _ _ _
    unfold longitudinalCorrection along
    change _ + (B.cut ‖p.2‖ : ℂ) * (_ * ((f p + g p) / V p) - _ *
      fderiv ℝ (fun p ↦ (f p + g p) / V p) p (T p)) = _
    rw [congrFun he p,he,fderiv_fun_add hfd hgd]
    simp only [FunLike.coe_add,Pi.add_apply]
    ring

/-- The basis lift in normal coordinates, with its Cartesian phase retained. -/
def basisLift (B : FilamentData) (t : ℝ) (i : Fin 2) (p : Q) : ℂ :=
  B.lift t (fun _ ↦ EuclideanSpace.single i 1) (B.point t p.1 p.2)

/-- The coefficient of the undifferentiated translation in the transverse source. -/
def staticSource (B : FilamentData) (t : ℝ) (a : ℝ → ℝ²) (s : ℝ) (y : ℝ²) : ℂ :=
  (B.area t s y : ℂ) * ∑ i : Fin 2,
    (a s i : ℂ) * transverseSource B t (basisLift B t i) (s,y)

theorem basisLift_eq {K B t} (H : IsMovingTube K B) (ht : t ∈ Icc 0 B.T)
    (i : Fin 2) (s : ℝ) {y : ℝ²} (hy : y ∈ ball 0 B.R) :
    basisLift B t i (s,y) = B.translation t i s y := by
  unfold basisLift
  rw [((lift_tube H ht (a := fun _ ↦ EuclideanSpace.single i 1) (fun _ ↦ rfl)).1 s y hy).2]
  fin_cases i <;> simp [Fin.sum_univ_two,EuclideanSpace.single]

set_option maxHeartbeats 600000 in
theorem transverseSource_split {w K P B μ t} (hw : IsVortexProfile w)
    (H : IsLiftBackground w K P B μ t) (hmod : B.ε ^ (3 / 4 : ℝ) ≤ 1 / 2)
    {a : ℝ → ℝ²} (ha : ContDiff ℝ ∞ a) (hp : Periodic a B.L)
    (s : ℝ) {y : ℝ²} (hy : y ∈ ball 0 B.R) :
    (B.area t s y : ℂ) * transverseSource B t ((B.lift t a) ∘ uncurry (B.point t)) (s,y) =
      staticSource B t a s y + (driftWeight B t s y : ℂ) *
        projectionSource B t (fun u ↦ B.ε • deriv a u) s y := by
  let p := (s,y)
  let a₁ (u : ℝ) := B.ε • deriv a u
  let f (i : Fin 2) := basisLift B t i
  have Hs := H.toIsRateBackground.toIsStaticBackground
  have ht := H.scales.2.2.2.2.2.2.2.2
  have hR := LiftGeometry.radius_pos H.toIsMovingTube
  have hyr : ‖y‖ ≤ Regional.radius B := by rw [Regional.radius,LiftGeometry.radius_eq]; linarith [mem_ball_zero_iff.mp hy]
  have hcutV : B.cut ‖y‖ ≠ 0 → B.V (B.point t s y) t ≠ 0 := by
    intro hn
    obtain ⟨m,hm,hV⟩ := Regional.lower_V_off_core hw
    have hR' : ‖y‖ < Regional.radius B := by rw [Regional.radius,LiftGeometry.radius_eq]; linarith [mem_ball_zero_iff.mp hy]
    have hdist : B.r₁ ≤ B.dist t (B.point t s y) := by
      rw [Regional.dist_point Hs _ hR']
      exact le_of_not_ge (fun hr ↦ hn (Regional.cut_zero Hs (norm_nonneg _) hr))
    exact norm_ne_zero_iff.mp (hm.trans_le (hV Hs hmod _ hdist)).ne'
  have hf (i : Fin 2) : ContDiff ℝ ∞ (f i) :=
    (lift_contDiff_slice H.toIsMovingTube ht contDiff_const (fun _ ↦ rfl)).comp (Regional.point_smooth Hs)
  have haD (i : Fin 2) : ContDiff ℝ ∞ (fun u ↦ a u i) :=
    (EuclideanSpace.proj i : ℝ² →L[ℝ] ℝ).contDiff.comp ha
  have hsum : B.lift t a ∘ uncurry (B.point t) =ᶠ[𝓝 p] fun q ↦
      a q.1 0 • f 0 q + a q.1 1 • f 1 q := by
    filter_upwards [continuous_snd.continuousAt.eventually (isOpen_ball.mem_nhds hy)] with q hq
    have he := ((lift_tube H.toIsMovingTube ht hp).1 q.1 q.2 hq).2
    rw [Fin.sum_univ_two,← basisLift_eq H.toIsMovingTube ht 0 q.1 hq,
      ← basisLift_eq H.toIsMovingTube ht 1 q.1 hq] at he
    change B.lift t a (B.point t q.1 q.2) = _
    rcases q with ⟨s',y'⟩
    simpa only [Complex.real_smul,f] using he
  rw [transverseSource_congr hsum]
  have hterm (i : Fin 2) : ContDiffAt ℝ ∞ (fun q : Q ↦ a q.1 i • f i q) p :=
    (((haD i).comp contDiff_fst).smul (hf i)).contDiffAt
  have hVs : DifferentiableAt ℝ ((B.V · t) ∘ uncurry (B.point t)) p :=
    (((Regional.slice_smooth Hs).comp (Regional.point_smooth Hs)).differentiable (by simp) p)
  have hc₀' : B.cut ‖p.2‖ ≠ 0 → B.V (B.point t p.1 p.2) t ≠ 0 := hcutV
  have hyr' : ‖p.2‖ ≤ Regional.radius B := hyr
  have hsum' := transverseSource_add (B := B) (t := t) (p := p) (hterm 0) (hterm 1) hc₀' hVs
  have hA₀ := transverseSource_coeff (p := p) (a := fun u ↦ a u 0) (f := f 0)
    Hs hyr' hc₀' ((haD 0).differentiable (by simp) s) (hf 0).contDiffAt
  have hA₁ := transverseSource_coeff (p := p) (a := fun u ↦ a u 1) (f := f 1)
    Hs hyr' hc₀' ((haD 1).differentiable (by simp) s) (hf 1).contDiffAt
  change (B.area t s y : ℂ) * transverseSource B t (fun q ↦
    a q.1 0 • f 0 q + a q.1 1 • f 1 q) p = _
  rw [hsum',hA₀,hA₁]
  have ha₁ (i : Fin 2) : deriv (fun u ↦ a u i) s = deriv a s i :=
    (((EuclideanSpace.proj i : ℝ² →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt s
      (ha.differentiable (by simp) s).hasDerivAt).deriv)
  rw [ha₁ 0,ha₁ 1]
  unfold staticSource driftWeight projectionSource
  simp only [Fin.sum_univ_two]
  rw [← basisLift_eq H.toIsMovingTube ht 0 s hy,← basisLift_eq H.toIsMovingTube ht 1 s hy]
  have hχ (i : Fin 2) : (matchingCutoff B.R y : ℂ) * f i p = f i p := by
    by_cases hr : ‖y‖ ≤ 7 / 8 * B.R
    · rw [Matching.cutoff_one hR hr,Complex.ofReal_one,one_mul]
    · have hdist : 15 / 64 * B.R ≤ B.dist t (B.point t s y) := by
        rw [Regional.dist_point Hs _ (by rw [Regional.radius,LiftGeometry.radius_eq]; linarith [mem_ball_zero_iff.mp hy])]
        linarith only [lt_of_not_ge hr,hR]
      have he : f i p = 0 := ((lift_tube H.toIsMovingTube ht (a := fun _ ↦ EuclideanSpace.single i 1)
        (fun _ ↦ rfl)).2 _ hdist).2
      rw [he,mul_zero]
  let g := Regional.lam B t * tubeMetric B t p
  have he : B.ε ≠ 0 := H.scales.2.2.2.1.ne'
  have hg : g ≠ 0 := mul_ne_zero H.tube.framed.pos.ne' (tubeMetric_pos Hs hyr').ne'
  have harea : B.area t s y = B.ε * g := by
    have hh : B.area t s y = speed B.γ t * tubeMetric B t p := rfl
    rw [hh]
    have hl : Regional.lam B t = speed B.γ t / B.ε := rfl
    change _ = B.ε * (Regional.lam B t * tubeMetric B t p)
    rw [hl]
    field_simp [he]
  have hg' : (g : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hg
  have he' : (B.ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr he
  let A (i : Fin 2) : ℂ := a s i
  let D (i : Fin 2) : ℂ := deriv a s i
  let J (i : Fin 2) : ℂ := transverseSource B t (f i) p
  let U (i : Fin 2) : ℂ := f i p
  let W : ℂ := blendedDrift B t s y
  let χ : ℂ := matchingCutoff B.R y
  change (B.area t s y : ℂ) * ((a s 0 • J 0 - Complex.I *
      ((blendedDrift B t s y * (g⁻¹ * deriv a s 0) : ℝ) : ℂ) * U 0) +
      (a s 1 • J 1 - Complex.I *
      ((blendedDrift B t s y * (g⁻¹ * deriv a s 1) : ℝ) : ℂ) * U 1)) =
    (B.area t s y : ℂ) * (A 0 * J 0 + A 1 * J 1) +
      ((matchingCutoff B.R y * (-blendedDrift B t s y / B.area t s y) : ℝ) : ℂ) *
        (((B.area t s y * a₁ s 0 : ℝ) : ℂ) * (Complex.I * U 0) +
          ((B.area t s y * a₁ s 1 : ℝ) : ℂ) * (Complex.I * U 1))
  have hap (i : Fin 2) : (a₁ s i : ℝ) = B.ε * deriv a s i := rfl
  rw [harea,hap 0,hap 1]
  simp only [Complex.real_smul,Complex.ofReal_mul,Complex.ofReal_div,Complex.ofReal_neg,Complex.ofReal_inv]
  change ((B.ε : ℂ) * g) * ((A 0 * J 0 - Complex.I * (W * ((g : ℂ)⁻¹ * D 0)) * U 0) +
      (A 1 * J 1 - Complex.I * (W * ((g : ℂ)⁻¹ * D 1)) * U 1)) =
    ((B.ε : ℂ) * g) * (A 0 * J 0 + A 1 * J 1) +
      (χ * (-W / ((B.ε : ℂ) * g))) *
        ((((B.ε : ℂ) * g) * ((B.ε : ℂ) * D 0)) * (Complex.I * U 0) +
          (((B.ε : ℂ) * g) * ((B.ε : ℂ) * D 1)) * (Complex.I * U 1))
  have hχ₀ : χ * U 0 = U 0 := hχ 0
  have hχ₁ : χ * U 1 = U 1 := hχ 1
  calc
    _ = ((B.ε : ℂ) * g) * (A 0 * J 0 + A 1 * J 1) -
        Complex.I * W * (B.ε : ℂ) * (D 0 * U 0 + D 1 * U 1) := by
      field_simp [hg']
      ring
    _ = ((B.ε : ℂ) * g) * (A 0 * J 0 + A 1 * J 1) -
        Complex.I * W * (B.ε : ℂ) * (D 0 * (χ * U 0) + D 1 * (χ * U 1)) := by rw [hχ₀,hχ₁]
    _ = _ := by
      field_simp [hg',he']
      ring

end GPFilament.LiftStatic

end
