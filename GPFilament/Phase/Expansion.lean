/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Phase.TemporalBounds
public import GPFilament.Phase.TemporalCorrection
public import GPFilament.Phase.IntegratedRest
public import GPFilament.Phase.Symbols
public import GPFilament.Basic.Limits
import GPFilament.Curve.FieldKernel

/-! # Near-filament expansions of the spatial and temporal phase integrals -/

@[expose] public noncomputable section

open Set Filter MeasureTheory Function
open scoped Topology ContDiff InnerProductSpace Matrix Interval

namespace GPFilament

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation:74 v:74 " ×ₑ " w:75 => WithLp.toLp 2 (WithLp.ofLp v ⨯₃ WithLp.ofLp w)

/-- The Biot–Savart field of one closed curve. -/
def loopBiotSavart (L : ℝ) (c : ℝ → ℝ³) (x : ℝ³) : ℝ³ :=
  (1 / 2 : ℝ) • ∫ s in (0 : ℝ)..L, (‖x - c s‖ ^ 3)⁻¹ • (deriv c s ×ₑ (x - c s))

theorem biotSavart_eq_loop (L : ℝ) (γ : ℝ → ℝ → ℝ³) (x : ℝ³) (t : ℝ) : biotSavart L γ x t = loopBiotSavart L (γ · t) x := rfl

/-- The time derivative of the solid angle of a curve that moves with the velocity `X`, as an integral over the curve. -/
def loopPhaseRate (L : ℝ) (c X : ℝ → ℝ³) (x : ℝ³) : ℝ :=
  (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..L, (‖x - c s‖ ^ 3)⁻¹ * ⟪X s ×ₑ (x - c s), deriv c s⟫_ℝ

/-- The gradient `Jz / |z|²` of the polar angle. -/
def polarField (z : ℝ²) : ℝ² := (‖z‖ ^ 2)⁻¹ • !₂[-z 1, z 0]

/-- The vector `J k` in the normal plane. For the curvature it gives the components of `𝐭 × K`. -/
def rotPlane (k : ℝ²) : ℝ² := !₂[-k 1, k 0]

/-- The explicit terms of Lemma 3.2 at the point `(s, z)` of the tube, for a curve of constant speed `lam`. -/
def biotSavartMain (L lam : ℝ) (c e₁ e₂ : ℝ → ℝ³) (s : ℝ) (z : ℝ²) : ℝ³ :=
  let k := normalCurvature lam c e₁ e₂ s
  let a := (1 + ⟪k, z⟫_ℝ / 2) • polarField z + ((Real.log (L * lam / ‖z‖) - 1) / 2) • rotPlane k
  a 0 • e₁ s + a 1 • e₂ s + (1 / 2 : ℝ) • loopField L c s

/-- The explicit terms of the time derivative: the moving pole and the logarithm (paper, `refined-phase-time-expansion`). -/
def phaseRateMain (lam : ℝ) (c e₁ e₂ X : ℝ → ℝ³) (s : ℝ) (z : ℝ²) : ℝ :=
  let v : ℝ² := !₂[⟪X s, e₁ s⟫_ℝ, ⟪X s, e₂ s⟫_ℝ]
  ⟪v, rotPlane (normalCurvature lam c e₁ e₂ s)⟫_ℝ / 2 * Real.log ‖z‖ - ⟪polarField z, v⟫_ℝ

namespace PhaseKernel

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- The nonintersection part of the spatial expansion, with radius independent of
the requested derivative order. -/
theorem tubeFamily_avoids_curve {L m : ℝ} (hL : 0 < L) (hm : 0 < m) (M : ℕ → ℝ) :
    ∃ ρ > 0, ∀ {N : ℕ} {K : Set P} {lam : P → ℝ} {γ e₁ e₂ : ℝ → P → ℝ³},
    2 ≤ N → UniqueDiffOn ℝ K → IsTubeFamily L N M m K lam γ e₁ e₂ →
    ∀ s, ∀ v ∈ K, ∀ z : ℝ², 0 < ‖z‖ → ‖z‖ < ρ →
      ∀ σ, tubePoint (γ · v) (e₁ · v) (e₂ · v) s z ≠ γ σ v := by
  obtain ⟨ρ,hρ,h⟩ := tube_distance (P := P) hL hm M
  refine ⟨ρ,hρ,?_⟩
  intro N K lam γ e₁ e₂ hN hK hf s v hv z hz hz'
  exact tube_avoids_curve hL hm (hf.periodic v hv).1 s z hz (h hN hK hf s v hv z hz')

theorem periodic_integral_centered {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {L : ℝ} {f : ℝ → Y} (hf : Periodic f L) (s : ℝ) :
    (∫ t in (0 : ℝ)..L, f t) = ∫ h in -(L/2)..(L/2), f (s+h) := by
  have hcomm : (fun h ↦ f (s+h)) = fun h ↦ f (h+s) := by
    funext h
    rw [add_comm]
  rw [hcomm]
  rw [intervalIntegral.integral_comp_add_right (f := f)]
  have he : L / 2 + s = -(L/2) + s + L := by ring
  rw [he]
  simpa only [zero_add] using (hf.intervalIntegral_add_eq (-(L/2)+s) 0).symm

open NormalKernel (columns columns_apply rotR_apply)

private theorem periodic_deriv {c : ℝ → ℝ³} {L : ℝ} (hc : Periodic c L) :
    Periodic (deriv c) L :=
  fun s ↦ (deriv_comp_add_const c L s).symm.trans (congrArg (fun g ↦ deriv g s) (funext hc))

theorem spatial_expansion_identity {L lam : ℝ} (hL : 0 < L)
    {c e₁ e₂ : ℝ → ℝ³} (hf : IsFramedCurve lam c e₁ e₂) (hp : Periodic c L)
    (s : ℝ) (z : ℝ²) (hz : 0 < ‖z‖) (hsep : ∀ t, tubePoint c e₁ e₂ s z ≠ c t)
    (haxis : IntervalIntegrable (spatialRest c e₁ e₂ s 0) volume (-(L/2)) (L/2)) :
    loopBiotSavart L c (tubePoint c e₁ e₂ s z) - biotSavartMain L lam c e₁ e₂ s z =
      columns (e₁ s) (e₂ s) (modelCorrection L lam (normalCurvature lam c e₁ e₂ s) z) +
        (1/2:ℝ) • integratedSpatialRest L c e₁ e₂ s z := by
  let x := tubePoint c e₁ e₂ s z
  let a := L/2
  let Z := columns (e₁ s) (e₂ s) z
  let T := deriv c s
  let Q := deriv (deriv c) s
  let k := normalCurvature lam c e₁ e₂ s
  have hpderiv : Periodic (deriv c) L := periodic_deriv hp
  have hper : Periodic (spatialIntegrand c x) L := by
    intro t
    unfold spatialIntegrand
    rw [hp t,hpderiv t]
  have hx := spatialIntegrand_continuous hf.smooth x hsep
  have hc := modelIntegrand_continuous Z T Q (show 0 < ‖Z‖ from by
    change 0 < ‖columns (e₁ s) (e₂ s) z‖
    rw [columns_apply,hf.normal_norm]
    exact hz)
  have hshift : Continuous (fun h : ℝ ↦ s+h) := continuous_const.add continuous_id
  have hi : IntervalIntegrable (fun h ↦ spatialIntegrand c x (s+h)) volume (-a) a :=
    (hx.comp hshift).intervalIntegrable _ _
  have hmi := hc.intervalIntegrable (μ := volume) (-a) a
  have hrest := hi.sub hmi
  have H : (∫ h in -a..a, spatialRest c e₁ e₂ s z h) =
      (∫ h in -a..a, spatialIntegrand c x (s+h)) - ∫ h in -a..a, modelIntegrand Z T Q h :=
    intervalIntegral.integral_sub hi hmi
  have Hrest : integratedSpatialRest L c e₁ e₂ s z =
      (∫ h in -a..a, spatialRest c e₁ e₂ s z h) - ∫ h in -a..a, spatialRest c e₁ e₂ s 0 h :=
    intervalIntegral.integral_sub hrest haxis
  have Haxis : (∫ h in -a..a, spatialRest c e₁ e₂ s 0 h) = loopField L c s := by
    unfold loopField
    apply intervalIntegral.integral_congr_ae
    have hn0 : ∀ᵐ h : ℝ ∂volume, h ≠ 0 := ae_iff.mpr (by simp)
    exact hn0.mono (fun h hh _ ↦ spatialRest_on_axis hf s h hh)
  have Hmodel := modelIntegral_eq hL hf s z hz
  have Hfield : loopBiotSavart L c x = (1/2:ℝ) • ∫ h in -a..a, spatialIntegrand c x (s+h) := by
    change (1/2:ℝ) • (∫ t in (0:ℝ)..L, spatialIntegrand c x t) = _
    rw [periodic_integral_centered hper s]
  rw [Hrest,H,Haxis]
  change loopBiotSavart L c x - _ = _
  rw [Hfield]
  have Hmain : biotSavartMain L lam c e₁ e₂ s z =
      (1/2:ℝ) • (∫ h in -a..a, modelIntegrand Z T Q h) -
        columns (e₁ s) (e₂ s) (modelCorrection L lam k z) + (1/2:ℝ) • loopField L c s := by
    rw [Hmodel,map_add,add_sub_cancel_right]
    simp only [biotSavartMain,columns_apply,rotR_apply,rotPlane,polarField]
  rw [Hmain]
  module

private theorem inner_columns (X e₁ e₂ : ℝ³) (u : ℝ²) :
    ⟪X,columns e₁ e₂ u⟫_ℝ = ⟪u,!₂[⟪X,e₁⟫_ℝ,⟪X,e₂⟫_ℝ]⟫_ℝ := by
  rw [columns_apply,inner_add_right,real_inner_smul_right,real_inner_smul_right]
  simp only [PiLp.inner_apply,
    Fin.sum_univ_two,Real.inner_apply,Matrix.cons_val_zero,Matrix.cons_val_one]

theorem temporal_expansion_identity {L lam : ℝ} (hL : 0 < L)
    {c e₁ e₂ X : ℝ → ℝ³} (hf : IsFramedCurve lam c e₁ e₂)
    (hp : Periodic c L) (hXp : Periodic X L) (hX : ContDiff ℝ ∞ X)
    (s : ℝ) (z : ℝ²) (hz : 0 < ‖z‖) (hsep : ∀ t, tubePoint c e₁ e₂ s z ≠ c t) :
    loopPhaseRate L c X (tubePoint c e₁ e₂ s z) - phaseRateMain lam c e₁ e₂ X s z =
      timeModel L lam (e₁ s) (e₂ s) (X s) (normalCurvature lam c e₁ e₂ s) z z +
        (1/2:ℝ) • (∫ h in -(L/2)..L/2, temporalFullRest c e₁ e₂ X s z h) := by
  let x := tubePoint c e₁ e₂ s z
  let a := L/2
  let Z := columns (e₁ s) (e₂ s) z
  let T := deriv c s
  let Q := deriv (deriv c) s
  let k := normalCurvature lam c e₁ e₂ s
  let V : ℝ² := !₂[⟪X s,e₁ s⟫_ℝ,⟪X s,e₂ s⟫_ℝ]
  let M := modelIntegrand Z T Q
  let F (t : ℝ) := -⟪X t,spatialIntegrand c x t⟫_ℝ
  let R := temporalFullRest c e₁ e₂ X s z
  let O := temporalOdd c e₁ e₂ X s z
  have hpderiv : Periodic (deriv c) L := periodic_deriv hp
  have hper : Periodic F L := by
    intro t
    unfold F spatialIntegrand
    rw [hXp t, hp t, hpderiv t]
  have hraw : loopPhaseRate L c X x = (1/2:ℝ) * ∫ h in -a..a, F (s+h) := by
    unfold loopPhaseRate
    rw [← periodic_integral_centered hper s]
    congr 1
    apply intervalIntegral.integral_congr
    intro t _
    change (‖x-c t‖^3)⁻¹ * ⟪Field.cross (X t) (x-c t),deriv c t⟫_ℝ = F t
    rw [scalar_triple_flip]
    simp [F,spatialIntegrand,real_inner_smul_right,mul_neg]
  have hZ : 0 < ‖Z‖ := by
    change 0 < ‖columns (e₁ s) (e₂ s) z‖
    rw [columns_apply,hf.normal_norm]
    exact hz
  have hm := (modelIntegrand_continuous Z T Q hZ).intervalIntegrable (μ := volume) (-a) a
  have hM : IntervalIntegrable (fun h ↦ ⟪X s,M h⟫_ℝ) volume (-a) a :=
    (continuous_const.inner (modelIntegrand_continuous Z T Q hZ)).intervalIntegrable (μ := volume) (-a) a
  have hO : IntervalIntegrable O volume (-a) a := by
    apply Continuous.intervalIntegrable
    have H : Continuous (fun h : ℝ ↦ normalizedModel h Z T) :=
      (continuous_const.add ((continuous_id.pow 2).mul continuous_const)).sqrt
    exact (continuous_id.mul ((H.pow 3).inv₀ (fun h ↦ pow_ne_zero _ (ne_of_gt (Real.sqrt_pos.2
      (by positivity)))))).mul continuous_const
  have hdecomp : (fun h ↦ F (s+h)) = fun h ↦ -⟪X s,M h⟫_ℝ - O h + R h := by
    funext h
    simp only [F,R,temporalFullRest,temporalRest,temporalDifference,M,spatialRest,O,inner_sub_left,inner_sub_right]
    ring
  have hrest : IntervalIntegrable R volume (-a) a := by
    have hc : Continuous F :=
      (hX.continuous.inner (spatialIntegrand_continuous hf.smooth x hsep)).neg
    have he : R = fun h ↦ F (s+h) + ⟪X s,M h⟫_ℝ + O h := by
      funext h
      rw [congrFun hdecomp h]
      ring
    rw [he]
    exact (((hc.comp (continuous_const.add continuous_id)).intervalIntegrable (μ := volume) (-a) a).add hM).add hO
  have hMn : IntervalIntegrable (fun h ↦ -⟪X s,M h⟫_ℝ) volume (-a) a := hM.neg
  have hO₀ : (∫ h in -a..a, O h) = 0 := temporalOdd_integral c e₁ e₂ X s z a
  rw [hraw,hdecomp,intervalIntegral.integral_add (hMn.sub hO) hrest,
    intervalIntegral.integral_sub hMn hO,intervalIntegral.integral_neg,hO₀,sub_zero]
  have hInt : (∫ h in -a..a, ⟪X s,M h⟫_ℝ) = ⟪X s,∫ h in -a..a, M h⟫_ℝ :=
    (innerSL ℝ (X s)).intervalIntegral_comp_comm hm
  rw [hInt]
  have H := modelIntegral_eq hL hf s z hz
  change (1/2:ℝ) • (∫ h in -a..a, M h) = _ at H
  have H' := congrArg (fun w : ℝ³ ↦ ⟪X s,w⟫_ℝ) H
  simp only [real_inner_smul_right,map_add,map_smul,inner_add_right] at H'
  unfold phaseRateMain timeModel
  change _ - (⟪V,rotPlane k⟫_ℝ / 2 * Real.log ‖z‖ - ⟪polarField z,V⟫_ℝ) =
    _ + (1/2:ℝ) • (∫ h in -a..a, R h)
  rw [Real.log_div (ne_of_gt (mul_pos hL hf.pos)) hz.ne'] at H'
  simp only [rotR_apply,rotPlane,polarField,real_inner_smul_left] at H' ⊢
  simp only [inner_columns] at H' ⊢
  rw [real_inner_comm (!₂[-k 1,k 0] : ℝ²) V]
  simp only [smul_eq_mul] at H' ⊢
  ring_nf at H' ⊢
  linear_combination -H'

end PhaseKernel

open PhaseKernel in
/-- P2: the Biot–Savart field near the curve, with all derivatives, uniformly for bounded families. -/
theorem biot_savart_expansion {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {L m : ℝ} (hL : 0 < L) (hm : 0 < m) (M : ℕ → ℝ) :
    ∃ ρ₀ > 0, ∀ N, ∃ C, ∀ {K : Set P} {lam : P → ℝ} {γ e₁ e₂ : ℝ → P → ℝ³},
    Convex ℝ K → UniqueDiffOn ℝ K → IsTubeFamily L (N + 5) M m K lam γ e₁ e₂ →
      (∀ s, ∀ v ∈ K, ∀ z : ℝ², 0 < ‖z‖ → ‖z‖ < ρ₀ → ∀ σ, tubePoint (γ · v) (e₁ · v) (e₂ · v) s z ≠ γ σ v) ∧
      IsTubeSymbol N C ρ₀ 1 1 K fun s v z ↦
        loopBiotSavart L (γ · v) (tubePoint (γ · v) (e₁ · v) (e₂ · v) s z) - biotSavartMain L (lam v) (γ · v) (e₁ · v) (e₂ · v) s z := by
  obtain ⟨ρ₁,hρ₁,hsep⟩ := tubeFamily_avoids_curve (P := P) hL hm M
  obtain ⟨ρ₂,hρ₂,hR⟩ := integrated_spatial_symbol (P := P) hL hm M
  let ρ := min ρ₁ (min ρ₂ 1)
  have hp : 0 < ρ := lt_min hρ₁ (lt_min hρ₂ zero_lt_one)
  have h1 : ρ ≤ ρ₁ := min_le_left _ _
  have h2 : ρ ≤ ρ₂ := (min_le_right _ _).trans (min_le_left _ _)
  have h3 : ρ ≤ 1 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨ρ,hp,?_⟩
  intro N
  obtain ⟨B,hB⟩ := hR N
  obtain ⟨D,hD⟩ := modelCorrection_symbol (P := P) hL hm hp h3 M N
  refine ⟨D + |(1/2:ℝ)| * B,?_⟩
  intro K lam γ e₁ e₂ hK hu hf
  have hn (s : ℝ) (v : P) (hv : v ∈ K) (z : ℝ²) (hz : 0 < ‖z‖) (hz' : ‖z‖ < ρ) (t : ℝ) :
      tubePoint (γ · v) (e₁ · v) (e₂ · v) s z ≠ γ t v :=
    hsep (by omega : 2 ≤ N+5) hu hf s v hv z hz (hz'.trans_le h1) t
  refine ⟨hn, ?_⟩
  have H := (hD hu hf).add hu (((hB hK hu hf).shrink h2).const_smul hu (1/2:ℝ))
  apply H.congr
  intro s v hv z hz hz'
  exact spatial_expansion_identity hL (hf.framed v hv) (hf.periodic v hv).1 s z hz (hn s v hv z hz hz')
    (spatialRest_axis_integral hL hm hK hu hf v hv s).1

open PhaseKernel in
/-- P3: the near-curve moving pole, the angle-independent logarithm, and the bounded remainder. -/
theorem phase_time_expansion {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {L m : ℝ} (hL : 0 < L) (hm : 0 < m) (M : ℕ → ℝ) :
    ∃ ρ₀ > 0, ∀ N, ∃ C, ∀ {K : Set P} {lam : P → ℝ}
      {γ e₁ e₂ X : ℝ → P → ℝ³},
    Convex ℝ K → UniqueDiffOn ℝ K → IsTubeFamily L (N + 5) M m K lam γ e₁ e₂ →
      IsBoundedFamily (N + 5) M K X → (∀ v ∈ K, Periodic (X · v) L) →
      IsTubeSymbol N C ρ₀ 0 0 K fun s v z ↦
        loopPhaseRate L (γ · v) (X · v) (tubePoint (γ · v) (e₁ · v) (e₂ · v) s z) -
          phaseRateMain (lam v) (γ · v) (e₁ · v) (e₂ · v) (X · v) s z := by
  obtain ⟨ρ₁,hρ₁,hsep⟩ := tubeFamily_avoids_curve (P := P) hL hm M
  obtain ⟨ρ₂,hρ₂,hR⟩ := integrated_temporal_symbol (P := P) hL hm M
  let ρ := min ρ₁ (min ρ₂ 1)
  have hp : 0 < ρ := lt_min hρ₁ (lt_min hρ₂ zero_lt_one)
  have h1 : ρ ≤ ρ₁ := min_le_left _ _
  have h2 : ρ ≤ ρ₂ := (min_le_right _ _).trans (min_le_left _ _)
  have h3 : ρ ≤ 1 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨ρ,hp,?_⟩
  intro N
  obtain ⟨B,hB⟩ := hR N
  obtain ⟨D,hD⟩ := timeModel_symbol (P := P) hL hm h3 M N
  refine ⟨D + |(1/2:ℝ)| * B,?_⟩
  intro K lam γ e₁ e₂ X hK hu hf hX hXp
  have hf' := PhaseKernel.IsTubeFamily.of_le hf (show N+3 ≤ N+5 by omega)
  have hX' : IsBoundedFamily (N+3) M K X := ⟨hX.smooth,fun n hn ↦ hX.bound n (by omega)⟩
  have H := (hD hu hf hX).add hu (((hB hK hu hf' hX').shrink h2).const_smul hu (1/2:ℝ))
  apply H.congr
  intro s v hv z hz hz'
  have hn := hsep (show 2 ≤ N+5 by omega) hu hf s v hv z hz (hz'.trans_le h1)
  have hXs : ContDiff ℝ ∞ (X · v) := by
    have hs : MapsTo (fun t : ℝ ↦ (t,v)) univ (univ ×ˢ K) := fun _ ht ↦ ⟨ht,hv⟩
    exact contDiffOn_univ.mp (hX.smooth.comp (contDiff_id.prodMk contDiff_const).contDiffOn hs)
  exact temporal_expansion_identity hL (hf.framed v hv) (hf.periodic v hv).1 (hXp v hv)
    hXs s z hz hn

end GPFilament

end
