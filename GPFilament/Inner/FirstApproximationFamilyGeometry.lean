/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Inner.FirstApproximationCurve
public import GPFilament.Inner.RelativePhase
public import GPFilament.Approximation.CycleGeometry
public import GPFilament.Approximation.CycleFamilyChart
public import GPFilament.Approximation.CurveStepFamilySource
public import GPFilament.Approximation.SlowVariation
public import GPFilament.Approximation.CurveStepFamilyRotation
import GPFilament.Approximation.DefectIncrementBounds

/-! # Uniform charts and a single relative phase for all derivative orders -/

@[expose] public noncomputable section

open Set Function
open scoped ContDiff

namespace GPFilament.FirstApproximationFamily

open PhaseKernel CurveStep ChartForcing ModulationTime RelativePhase

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "State" => ℝ² × ℝ

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- Freeze the family parameter while leaving the arc and time variables free. -/
def axialSlice (p : P) : (ℝ × ℝ) →ᴬ[ℝ] (ℝ × (ℝ × P)) where
  toFun z := (z.1,z.2,p)
  linear := ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).prod 0)).toLinearMap
  map_vadd' := fun x y ↦ by simp [Prod.add_def]
  cont := continuous_fst.prodMk (continuous_snd.prodMk continuous_const)

theorem axialSlice_norm (p : P) : ‖(axialSlice p).contLinear‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦ ?_
  change ‖(z.1,z.2,(0:P))‖ ≤ 1*‖z‖
  simp [Prod.norm_def]

theorem parameter_direction {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {V : Set P} {T : ℝ} {f : ℝ → ℝ × P → E}
    (hu : UniqueDiffOn ℝ V) (_hT : 0 < T)
    (hf : ContDiffOn ℝ ∞ (uncurry f) (univ ×ˢ (Icc 0 T ×ˢ V)))
    (s : ℝ) {v : ℝ × P} (hv : v ∈ Icc 0 T ×ˢ V) (a : P) :
    fderivWithin ℝ (f s) (Icc 0 T ×ˢ V) v (0,a) =
      fderivWithin ℝ (fun p ↦ f s (v.1,p)) V v.2 a := by
  let K := Icc 0 T ×ˢ V
  have H := hf.comp (freezeLeft (J := ℝ × P) s).contDiff.contDiffOn
    (show MapsTo (freezeLeft s) K (univ ×ˢ K) from fun _ hz ↦ ⟨mem_univ _,hz⟩)
  let A : P →ᴬ[ℝ] (ℝ × P) := freezeLeft v.1
  have hA : MapsTo A V K := fun _ h ↦ ⟨hv.1,h⟩
  have h := (((H v hv).differentiableWithinAt (by simp)).hasFDerivWithinAt.comp v.2
    A.hasFDerivAt.hasFDerivWithinAt hA).fderivWithin (hu _ hv.2)
  exact (congrArg (fun D : P →L[ℝ] E ↦ D a) h).symm

set_option maxHeartbeats 2300000 in
theorem phase_geometry {L T R ρ ρ₁ 𝔞 c₀ : ℝ} [Fact (0 < L)] (hT : 0 < T)
    {U : Set C(AddCircle L, StateJet × BackgroundJet)}
    {𝔾 : C(AddCircle L, StateJet × BackgroundJet) → C(AddCircle L, State)}
    (h𝔾 : IsFieldMap L R ρ ρ₁ U 𝔾) {b : ℝ → Background}
    (hb : ∀ a ∈ Icc (0:ℝ) 1, ∀ q, |q| ≤ c₀ → IsBackgroundPath L T R 𝔞 a q b)
    (hc₀ : 0 ≤ c₀) :
    ∃ r > 0, ∃ m₀ > 0, ∀ N : ℕ → ℝ,
      ∃ (M C : ℕ → ℝ) (ρₘ : ℝ), 0 < ρₘ ∧ ∀ ρ₀ ∈ Ioc 0 ρₘ,
      ∀ {V : Set P} {a q ε : ℝ} {u : ℝ → ℝ × P → State} {g : ℝ → ℝ × P → ℝ} {lam : ℝ × P → ℝ},
        IsOpen V → Convex ℝ V → V.Nonempty → 0 < ε → a ∈ Icc 0 1 → |q| ≤ c₀ → IsGraphFamily L r (Icc 0 T ×ˢ V) u →
        IsChartFamily L ρ₁ (Icc 0 T ×ˢ V) (fun v ↦ b v.1) u g lam → (∀ j, IsBoundedFamily j N (Icc 0 T ×ˢ V) u ∧ HasSlowVariation V T j (ε*N j) u) →
        ∃ (n : ℤ) (Φ : ℝ → ℝ × P → ℝ² → ℝ) (β : ℝ → ℝ × P → ℝ),
          let G := turnedGeometry L n (fun v ↦ b v.1) u g lam
          let γ := fun s t ↦ (G s t).1
          let e₁ := fun s t ↦ (G s t).2.1
          let e₂ := fun s t ↦ (G s t).2.2
          IsRelativePhase L ρ₀ (Icc 0 T ×ˢ V) γ e₁ e₂ Φ β ∧
          (∀ j, IsTubeFamily L j M m₀ (Icc 0 T ×ˢ V) lam γ e₁ e₂) ∧
          (∀ j, IsPhaseBounded L ρ₀ j (C j) (Icc 0 T ×ˢ V) lam γ e₁ e₂ Φ β) ∧
          ∀ j (h : P), ‖h‖ ≤ 1 → ∀ f ∈ ({γ,e₁,e₂} : Set (ℝ → ℝ × P → ℝ³)),
            IsBoundedFamily j M (Icc 0 T ×ˢ V) (familyDirectionalRate (Icc 0 T ×ˢ V) ε (0,h) f) := by
  obtain ⟨r,hr,m₀,hm₀,hChart⟩ :=
    CycleFamily.unturned_family_chart_controls (P := ℝ × P) (𝔞 := 𝔞) (c₀ := c₀) h𝔾
  choose D hD hBg using fun i ↦ GPFilament.Cycle.fast_background hT hb hc₀ (i+1)
  refine ⟨r,hr,m₀,hm₀,?_⟩
  intro N
  let N' (j : ℕ) := max (D j) (orderBound N (j+9))
  obtain ⟨M,hM,hGeometry⟩ := hChart N'
  have hL : 0 < L := Fact.out
  obtain ⟨ρₘ,hρₘ,M',C,hPhase⟩ := relative_phase (P := ℝ × P) hL hm₀ M
  let Dturn := max 1 (M 1+M' 1)
  let Mout (j : ℕ) := max (M' j) (max (M j) (rotationBound j Dturn ℝ³ * orderBound M j))
  refine ⟨Mout,C,ρₘ,hρₘ,?_⟩
  intro ρ₀ hρ₀ V a q ε u g lam ho hv hn hε ha hq hu hg hN
  let K := Icc 0 T ×ˢ V
  have hK := (uniqueDiffOn_Icc hT).prod ho.uniqueDiffOn
  have hConv := (convex_Icc (𝕜 := ℝ) (0:ℝ) T).prod hv
  let G := chartGeometry L (fun v ↦ b v.1) u g lam
  let γ := fun s t ↦ (G s t).1
  let e₁ := fun s t ↦ (G s t).2.1.1
  let e₂ := fun s t ↦ (G s t).2.1.2
  have hBack (j : ℕ) : IsBackgroundFamily L R 𝔞 a q (j+1) (N' j) K (fun v ↦ b v.1) := by
    have H := (hBg j zero_lt_one le_rfl (one_mul T) ha hq).1
    simp only [one_mul] at H
    obtain ⟨hS,hJ,hC⟩ := background_family_adjoin hT ho.uniqueDiffOn (hD j) H
    exact ⟨hS,finite_family_mono hJ le_rfl (fun _ _ ↦ le_max_left _ _),
      finite_family_mono hC le_rfl (fun _ _ ↦ le_max_left _ _)⟩
  have hUt (j : ℕ) : IsBoundedFamily (j+9) (fun _ ↦ N' j) K u :=
    finite_family_mono (hN (j+9)).1 le_rfl (fun i hi ↦
      (le_orderBound N hi).trans (le_max_right _ _))
  have hGeom (j : ℕ) : IsTubeFamily L j M m₀ K lam γ e₁ e₂ :=
    (hGeometry (c := 1) (e := (1,0)) hConv hK ha hq hu hg (fun i _ ↦ hBack i) (fun i _ ↦ hUt i)).1
  obtain ⟨p,hp⟩ := hn
  obtain ⟨n,Φ,β,hΦ,hΦb⟩ := hPhase (show K.Nonempty from ⟨(0,p),⟨le_rfl,hT.le⟩,hp⟩) hConv hK (hGeom 7)
  refine ⟨n,Φ,β,?_⟩
  let f₁ (s : ℝ) (t : ℝ × P) := (turnFrame L n (e₁ · t) (e₂ · t)).1 s
  let f₂ (s : ℝ) (t : ℝ × P) := (turnFrame L n (e₁ · t) (e₂ · t)).2 s
  change IsRelativePhase L ρ₀ K γ f₁ f₂ Φ β ∧
    (∀ j, IsTubeFamily L j Mout m₀ K lam γ f₁ f₂) ∧
    (∀ j, IsPhaseBounded L ρ₀ j (C j) K lam γ f₁ f₂ Φ β) ∧
    ∀ j (h : P), ‖h‖ ≤ 1 → ∀ f ∈ ({γ,f₁,f₂} : Set (ℝ → ℝ × P → ℝ³)),
      IsBoundedFamily j Mout K (familyDirectionalRate K ε (0,h) f)
  refine ⟨⟨fun t ht s z hz hr ↦ hΦ.phase t ht s z hz (hr.trans_le hρ₀.2),
    fun t ht s ↦ ⟨(hΦ.periodic t ht s).1,fun z hz hr ↦
      (hΦ.periodic t ht s).2 z hz (hr.trans_le hρ₀.2)⟩,hΦ.smooth_axis⟩,?_,?_,?_⟩
  · intro j
    have H := PhaseKernel.IsTubeFamily.of_le (hΦb j (hGeom (j+7))).1 (by omega : j ≤ j+7)
    exact ⟨H.framed,H.periodic,H.chord,finite_family_mono H.curve le_rfl (fun _ _ ↦ le_max_left _ _),
      finite_family_mono H.fst le_rfl (fun _ _ ↦ le_max_left _ _),
      finite_family_mono H.snd le_rfl (fun _ _ ↦ le_max_left _ _)⟩
  · intro j
    have H := (hΦb j (hGeom (j+7))).2
    exact ⟨H.axis,H.rest.shrink hρ₀.2⟩

  · intro j h hh f hf
    have rates (i : ℕ) :
        IsBoundedFamily (i+1) (fun _ ↦ N' i) K
          (familyDirectionalRate K ε (0,h) (fun s t ↦ (backgroundJet (b t.1) a q s,(b t.1).c s))) ∧
        IsBoundedFamily (i+9) (fun _ ↦ N' i) K (familyDirectionalRate K ε (0,h) u) := by
      have hN' : 0 ≤ N' i := (hD i).trans (le_max_left _ _)
      constructor
      · have hb' : ContDiffOn ℝ ∞ (uncurry fun s (t : ℝ × P) ↦
            (backgroundJet (b t.1) a q s,(b t.1).c s)) (univ ×ˢ K) :=
          (hBack i).jet.smooth.prodMk (hBack i).curve.smooth
        refine family_congr (f := fun _ (_ : ℝ × P) ↦ (0 : BackgroundJet × ℝ³)) ?_ ?_
        · exact family_of_jet ((JetBound.const (N := i+1) (S := univ ×ˢ K) (0 : BackgroundJet × ℝ³)).mono
            (by simpa only [norm_zero] using hN'))
        · intro z hz
          unfold familyDirectionalRate
          change ε⁻¹ • fderivWithin ℝ (fun t : ℝ × P ↦ (backgroundJet (b t.1) a q z.1, (b t.1).c z.1)) (Icc 0 T ×ˢ V) z.2 (0,h) = 0
          rw [parameter_direction (ho.uniqueDiffOn (𝕜 := ℝ)) hT hb' z.1 hz.2 h]
          simp only [fderivWithin_fun_const]
          exact smul_zero _
      · have hN₀ : 0 ≤ N (i+9) := le_trans
            (norm_nonneg _) ((hN (i+9)).1.bound (i+9) le_rfl (0,0,p) ⟨mem_univ _,⟨le_rfl,hT.le⟩,hp⟩)
        have h0 := DefectIncrement.scale_jet (uniqueDiffOn_univ.prod hK)
          (jet_of_family (mul_nonneg hε.le hN₀) ((hN (i+9)).2 h hh)) ε⁻¹
        rw [abs_of_pos (inv_pos.mpr hε),← mul_assoc,inv_mul_cancel₀ hε.ne',one_mul] at h0
        have h1 : IsBoundedFamily (i+9) (fun _ ↦ N (i+9)) K
            (fun s v ↦ ε⁻¹ • fderivWithin ℝ (fun p ↦ u s (v.1,p)) V v.2 h) :=
          family_of_jet (f := fun s (v : ℝ × P) ↦ ε⁻¹ • fderivWithin ℝ (fun p ↦ u s (v.1,p)) V v.2 h) h0
        refine family_congr (finite_family_mono h1 le_rfl
          (fun _ _ ↦ (le_orderBound N (le_rfl : i+9 ≤ i+9)).trans (le_max_right _ _))) ?_
        intro z hz
        exact congrArg (ε⁻¹ • ·) (parameter_direction ho.uniqueDiffOn hT (hN 0).1.smooth z.1 hz.2 h)
    have hRate := (hGeometry (c := ε) (e := (0,h)) (b := fun (t : ℝ × P) ↦ b t.1) (n := j) hConv hK ha hq hu hg
      (fun i _ ↦ hBack i) (fun i _ ↦ hUt i)).2.1 (fun i _ ↦ rates i)
    have hnB : |turnFrequency L n| ≤ Dturn :=
      (turn_bound_of_families hK (show K.Nonempty from ⟨(0,p),⟨le_rfl,hT.le⟩,hp⟩) (hGeom 1)
        (PhaseKernel.IsTubeFamily.of_le (hΦb 0 (hGeom 7)).1 (by omega))).trans (le_max_right _ _)
    have hRot := family_turned_rate_bounds hK (le_max_left 1 _) hnB (hGeom j).fst.smooth (hGeom j).snd.smooth
      hRate.2.1 hRate.2.2
    simp only [mem_insert_iff, mem_singleton_iff] at hf
    rcases hf with rfl | rfl | rfl
    · exact finite_family_mono hRate.1 le_rfl (fun _ _ ↦ (le_max_left _ _).trans (le_max_right _ _))
    · exact finite_family_mono hRot.1 le_rfl (fun _ _ ↦ (le_max_right _ _).trans (le_max_right _ _))
    · exact finite_family_mono hRot.2 le_rfl (fun _ _ ↦ (le_max_right _ _).trans (le_max_right _ _))

end GPFilament.FirstApproximationFamily

end
