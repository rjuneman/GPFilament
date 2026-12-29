/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.InnerResidualSource
public import GPFilament.Approximation.InnerResidualFamily
public import GPFilament.Approximation.UpdateResidual

/-! # Local agreement of the uncut inner field and the exterior approximation -/

@[expose] public noncomputable section

open Set Metric Filter Function
open scoped ContDiff Topology InnerProductSpace Laplacian

namespace GPFilament.InnerField

open LeadingProfile ProfileUpdate

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

theorem horizontal_eqOn {e₁ e₂ : ℝ → ℝ³} {V : Set ℝ²} (hV : IsOpen V)
    {f g : ℝ → ℝ² → ℂ} (h : ∀ s y, y ∈ V → f s y = g s y)
    (s : ℝ) (y : ℝ²) (hy : y ∈ V) :
    horizontalDeriv e₁ e₂ f s y = horizontalDeriv e₁ e₂ g s y := by
  have H : f s =ᶠ[𝓝 y] g s := (show ∀ᶠ z in 𝓝 y, z ∈ V from hV.mem_nhds hy).mono (fun z hz ↦ h s z hz)
  have he : (fun x ↦ f x y) = (fun x ↦ g x y) := funext (fun x ↦ h x y hy)
  simp only [horizontalDeriv,angularDeriv,he,H.fderiv_eq]

theorem tubeResidual_eqOn {ε T : ℝ} {γ e₁ e₂ : ℝ → ℝ → ℝ³}
    {V : Set ℝ²} (hV : IsOpen V) {f g : ℝ → ℝ² → ℝ → ℂ}
    (h : ∀ s y, y ∈ V → ∀ t ∈ Icc 0 T, f s y t = g s y t)
    (s : ℝ) (y : ℝ²) (hy : y ∈ V) (t : ℝ) (ht : t ∈ Icc 0 T) :
    tubeResidual ε T γ e₁ e₂ f s y t = tubeResidual ε T γ e₁ e₂ g s y t := by
  have H : (f s · t) =ᶠ[𝓝 y] (g s · t) :=
    (show ∀ᶠ z in 𝓝 y, z ∈ V from hV.mem_nhds hy).mono (fun z hz ↦ h s z hz t ht)
  have ht' : EqOn (f s y) (g s y) (Icc 0 T) := fun u hu ↦ h s y hy u hu
  have hLap : Δ (f s · t) y = Δ (g s · t) y := by
    rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis,
      InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
    dsimp only
    rw [(H.iteratedFDeriv ℝ 2).eq_of_nhds]
  have hD (x : ℝ) (z : ℝ²) (hz : z ∈ V) :
      horizontalDeriv (e₁ · t) (e₂ · t) (fun u w ↦ f u w t) x z =
      horizontalDeriv (e₁ · t) (e₂ · t) (fun u w ↦ g u w t) x z :=
    horizontal_eqOn hV (fun u w hw ↦ h u w hw t ht) x z hz
  have hD₂ (A : ℝ → ℝ² → ℝ) :
      horizontalDeriv (e₁ · t) (e₂ · t)
        (fun x z ↦ A x z • horizontalDeriv (e₁ · t) (e₂ · t) (fun u w ↦ f u w t) x z) s y =
      horizontalDeriv (e₁ · t) (e₂ · t)
        (fun x z ↦ A x z • horizontalDeriv (e₁ · t) (e₂ · t) (fun u w ↦ g u w t) x z) s y :=
    horizontal_eqOn hV (fun x z hz ↦ congrArg (A x z • ·) (hD x z hz)) s y hy
  unfold tubeResidual
  dsimp only
  rw [derivWithin_congr ht' (ht' ht),hLap,H.fderiv_eq,hD s y hy,hD₂,h s y hy t ht]
  unfold angularDeriv
  rw [H.fderiv_eq]

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
variable {w : ℝ → ℝ} {L ε R ρ₀ : ℝ} {K : Set P}
variable {γ e₁ e₂ : ℝ → P → ℝ³} {Φ : ℝ → P → ℝ² → ℝ} {β : ℝ → P → ℝ}

theorem exact_uncut_field (hΦ : IsRelativePhase L ρ₀ K γ e₁ e₂ Φ β) (hε : 0 < ε)
    (hρ : ε*R ≤ ρ₀) (s : ℝ) {v : P} (hv : v ∈ K) {y : ℝ²} (hy : 2 ≤ ‖y‖) (hR : ‖y‖ < R) :
    Complex.exp (Complex.I * ((β s v + phaseCutoff y*(Φ s v (ε • y)-β s v) : ℝ) : ℂ)) *
      vortex w y =
      (w ‖y‖ : ℂ) * loopPhase L (γ · v) (tubePoint (γ · v) (e₁ · v) (e₂ · v) s (ε • y)) := by
  have hr : 0 < ‖y‖ := by linarith
  have hsz : ‖ε • y‖ = ε*‖y‖ := by rw [norm_smul,Real.norm_of_nonneg hε.le]
  have H := hΦ.phase v hv s (ε • y) (by rw [hsz]; exact mul_pos hε hr)
    (by rw [hsz]; exact (mul_lt_mul_of_pos_left hR hε).trans_le hρ)
  rw [H,cutoff_one hy,one_mul,add_sub_cancel, residual_vortex_value _ (norm_pos_iff.mp hr)]
  unfold residualAmplitude residualUnit
  rw [hsz]
  simp only [PiLp.smul_apply,smul_eq_mul,Complex.ofReal_mul]
  have hε₀ : (ε:ℂ) ≠ 0 := by exact_mod_cast hε.ne'
  have hr₀ : (‖y‖:ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  field_simp [hε₀,hr₀]

/-- The phase before removing the logarithmic modulus on the matching annulus. -/
def uncutExponent (ε : ℝ) (Φ : ℝ → P → ℝ² → ℝ) (β : ℝ → P → ℝ) (v : ℝ × P) (y : ℝ²) : ℂ :=
  Complex.I * ((β v.1 v.2 + phaseCutoff y*(Φ v.1 v.2 (ε • y)-β v.1 v.2) : ℝ) : ℂ)

theorem exterior_residual_eq (hw : IsVortexProfile w) {a T m : ℝ} {M : ℕ → ℝ} {n : ℕ}
    {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q] {K : Set Q} {lam : ℝ × Q → ℝ}
    {γ e₁ e₂ : ℝ → ℝ × Q → ℝ³} {Φ : ℝ → ℝ × Q → ℝ² → ℝ} {β : ℝ → ℝ × Q → ℝ}
    {𝒯 : TubeCoefficients (ℝ × Q)} (hL : 0 < L) (hm : 0 < m) (ha : 0 < a) (hT : 0 < T)
    (hε : 0 < ε) (hρ : ε*R ≤ ρ₀)
    (hTube : IsTubeFamily L n M m (Icc 0 T ×ˢ K) lam γ e₁ e₂)
    (hΦ : IsRelativePhase L ρ₀ (Icc 0 T ×ˢ K) γ e₁ e₂ Φ β)
    (hκ : Smooth (Icc 0 T ×ˢ K) (ball 0 R) (uncutExponent ε Φ β))
    (h𝒯 : IsCurveOperator ε a R T K γ e₁ e₂ 𝒯)
    (s : ℝ) {v : ℝ × Q} (hv : v ∈ Icc 0 T ×ˢ K) {y : ℝ²} (hy : 2 < ‖y‖) (hRy : ‖y‖ < R)
    (hh : 0 < tubeFactor (lam v) (γ · v) (e₁ · v) (e₂ · v) s (ε • y))
    (hx : ∀ σ, tubePoint (γ · v) (e₁ · v) (e₂ · v) s (ε • y) ≠ γ σ v) :
    let c := (γ · v)
    let n₁ := (e₁ · v)
    let n₂ := (e₂ · v)
    let X := fun s ↦ a⁻¹ • fderivWithin ℝ (γ s) (Icc 0 T ×ˢ K) v (1,0)
    let Λ := |Real.log ε|
    let z := ε • y
    let x := tubePoint c n₁ n₂ s z
    let k := normalCurvature (lam v) c n₁ n₂ s
    let H := tubeFactor (lam v) c n₁ n₂ s z
    let F := loopBiotSavart L c x
    let g := normalComponents n₁ n₂ s F - polarField z
    let q := ⟪F,(lam v)⁻¹ • deriv c s⟫_ℝ
    stageResidual w 𝒯 (Icc 0 T ×ˢ K) (uncutExponent ε Φ β) 0 (s,v) y =
      (ε : ℂ) * firstSource w L (lam v) ε c n₁ n₂ X s y -
        ((ε^2*(Λ*relativeRate L c n₁ n₂ X s z + ‖g‖^2 + q^2) : ℝ) : ℂ) * vortex w y -
        ((ε*deriv w ‖y‖*(H⁻¹-1)*⟪k,y⟫_ℝ/‖y‖ : ℝ) : ℂ) * residualUnit y := by
  dsimp only
  let S := Icc 0 T ×ˢ K
  let κ := uncutExponent ε Φ β
  let G (v : ℝ × (ℝ × Q)) (y : ℝ²) := Complex.exp (κ v y) * vortex w y
  let c := (γ · v)
  let n₁ := (e₁ · v)
  let n₂ := (e₂ · v)
  let Γ (s t : ℝ) := γ s (t/a,v.2)
  let E₁ (s t : ℝ) := e₁ s (t/a,v.2)
  let E₂ (s t : ℝ) := e₂ s (t/a,v.2)
  let u := a*v.1
  let z := ε • y
  obtain ⟨hΓ,hE⟩ := physical_family hL hm ha hv.2 hTube
  have hat : u/a = v.1 := by unfold u; field_simp
  have hht : u ∈ Icc 0 (a*T) := ⟨mul_nonneg ha.le hv.1.1,mul_le_mul_of_nonneg_left hv.1.2 ha.le⟩
  have hG : Smooth S (ball 0 R) G :=
    hκ.cexp.mul (hw.toGL.contDiff_vortex.comp contDiff_snd).contDiffOn
  have hV : IsOpen {z : ℝ² | 2 < ‖z‖ ∧ ‖z‖ < R} :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have he (s : ℝ) (z : ℝ²) (hz : z ∈ {z : ℝ² | 2 < ‖z‖ ∧ ‖z‖ < R}) (t : ℝ) (ht : t ∈ Icc 0 (a*T)) :
      G (s,(t/a,v.2)) z = (w ‖z‖ : ℂ)*loopPhase L (Γ · t) (tubePoint (Γ · t) (E₁ · t) (E₂ · t) s (ε • z)) := by
    exact exact_uncut_field (w := w) hΦ hε hρ s (v := (t/a,v.2)) (y := z)
      ⟨⟨div_nonneg ht.1 ha.le,(div_le_iff₀ ha).mpr (by simpa [mul_comm] using ht.2)⟩,hv.2⟩ hz.1.le hz.2
  have hC := h𝒯 G hG s v.1 hv.1 v.2 hv.2 y (mem_ball_zero_iff.mpr hRy)
  have hEq := tubeResidual_eqOn (γ := Γ) (e₁ := E₁) (e₂ := E₂) (ε := ε) hV he s y ⟨hy,hRy⟩ u hht
  have hspeed : speed Γ u = lam v := by
    unfold speed Γ
    rw [hat]
    exact (hTube.framed v hv).speed 0
  have hSlice : (Γ · u) = c := by funext s; change γ s (u/a,v.2) = _; rw [hat]
  have hSlice₁ : (E₁ · u) = n₁ := by funext s; change e₁ s (u/a,v.2) = _; rw [hat]
  have hSlice₂ : (E₂ · u) = n₂ := by funext s; change e₂ s (u/a,v.2) = _; rw [hat]
  have hRate : (fun s ↦ derivWithin (Γ s) (Icc 0 (a*T)) u) =
      fun s ↦ a⁻¹ • fderivWithin ℝ (γ s) S v (1,0) := by
    funext x
    exact TubeOperator.scaledTime_deriv hT ha hv.1 hv.2 (TubeOperator.time_section hTube.curve.smooth x v hv)
  have H := first_residual hL (mul_pos ha hT) hε hw hΓ hE hht (norm_pos_iff.mp (by linarith))
    (show 0 < tubeFactor (speed Γ u) (Γ · u) (E₁ · u) (E₂ · u) s z from by
      rw [hspeed,hSlice,hSlice₁,hSlice₂]; exact hh)
    (show ∀ x, tubePoint (Γ · u) (E₁ · u) (E₂ · u) s z ≠ Γ x u from by
      change ∀ x, tubePoint (Γ · u) (E₁ · u) (E₂ · u) s z ≠ (Γ · u) x
      rw [hSlice,hSlice₁,hSlice₂]; exact hx)
  dsimp only at H
  rw [hSlice,hSlice₁,hSlice₂,hspeed,hRate] at H
  have hphase : loopPhase L c (tubePoint c n₁ n₂ s z) / residualUnit y = Complex.exp (κ (s,v) y) := by
    have hr : 0 < ‖y‖ := by linarith
    have hz : ‖z‖ = ε*‖y‖ := by unfold z; rw [norm_smul,Real.norm_of_nonneg hε.le]
    have Hp := hΦ.phase v hv s z (by rw [hz]; exact mul_pos hε hr)
      (by rw [hz]; exact (mul_lt_mul_of_pos_left hRy hε).trans_le hρ)
    rw [Hp,show κ (s,v) y = Complex.I * (Φ s v z : ℂ) by
      simp [κ,uncutExponent,z,cutoff_one hy.le]]
    unfold residualUnit
    rw [hz]
    simp only [z,PiLp.smul_apply,smul_eq_mul,Complex.ofReal_mul]
    have hε₀ : (ε:ℂ) ≠ 0 := by exact_mod_cast hε.ne'
    have hY₀ : (‖y‖:ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    have he₀ : (y 0 : ℂ) + (y 1 : ℂ)*Complex.I ≠ 0 := by
      have hh := residual_unit_ne (norm_pos_iff.mp hr)
      exact fun he ↦ hh (by simp [residualUnit,he])
    field_simp [hε₀,hY₀,he₀]
  change _ = _ at hEq
  have hnum := hC.symm.trans (hEq.trans H)
  unfold stageResidual
  dsimp only
  simp only [show ∀ (v : ℝ × (ℝ × Q)) y, innerFactor w ((0 : Family (ℝ × Q)) v) y = vortex w y by
    intro v y; simp [innerFactor,logPart,vortex_eq],
    show ∀ (v : ℝ × (ℝ × Q)) y, logPart w ((0 : Family (ℝ × Q)) v) y = 0 by intro v y; simp [logPart],add_zero]
  change (_ : ℂ) / Complex.exp (κ (s,v) y) = _
  rw [hnum]
  change (loopPhase L c (tubePoint c n₁ n₂ s z) / residualUnit y * _) / _ = _
  rw [hphase,mul_div_cancel_left₀ _ (Complex.exp_ne_zero _)]
  rfl

end GPFilament.InnerField
