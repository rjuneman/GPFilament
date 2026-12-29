/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.ModulationBounds
public import GPFilament.Approximation.ModulationForcing
import GPFilament.Approximation.ChartForcingOperator
import GPFilament.Approximation.ChartForcingGradient
import GPFilament.Approximation.ChartForcingInputs
import GPFilament.Approximation.ChartMotionGeometry
import GPFilament.Approximation.ChartMotionInput
import GPFilament.Approximation.MotionTaylorState

/-! # Smooth chart coordinates, field, and forcing along a rescaled path -/

@[expose] public noncomputable section

open Set Function
open scoped ContDiff

namespace GPFilament.ChartVelocityData

open ModulationTime MotionTaylor ChartForcing ChartMotion
open Coordinate FieldMaps FieldRecovery FieldChart

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

theorem smooth_fields {L T r₀ σ R H 𝔞 δ 𝔠 ρ ρ₁ r : ℝ} [Fact (0 < L)]
    {S : Solver L r₀ σ (R+1) H} {U : Set (Path L InputJet)}
    {𝔾 : Path L InputJet → Path L (ℝ² × ℝ)} (h𝔾 : IsFieldMap L R ρ ρ₁ U 𝔾)
    (hT : 0 < T) (hr : r ≤ ρ) {b : ℝ → Background} {z : ℝ → ℝ → ℝ² × ℝ}
    {g : ℝ → ℝ → ℝ} {lam : ℝ → ℝ} {A : ℝ³ → ℝ → ℝ}
    (hb : ∀ t ∈ Icc 0 T, (b t).IsSmooth L 𝔞 ∧ (b t).IsBounded L R δ 𝔠)
    (hbJ : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ backgroundJet (b p.2) δ 𝔠 p.1) (Slab T))
    (hbc : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ (b p.2).c p.1) (Slab T))
    (hz : ContDiffOn ℝ ∞ (uncurry z) (Slab T)) (hg : IsGraphFamily L r (Icc 0 T) z)
    (hc : IsChartFamily L ρ₁ (Icc 0 T) b z g lam)
    (hrec : ∀ t ∈ Icc 0 T, RecoveredGraph S (b t) (fun s ↦ (z s t).1) (g · t) (z 0 t).2 (lam t) δ 𝔠)
    (hA : ContDiffOn ℝ ∞ (uncurry A) (univ ×ˢ Icc 0 T)) :
    let Γ : ℝ → ℝ → ℝ³ := fun s t ↦ (b t).graph (fun s ↦ (z s t).1) (g · t) s
    let J (t : ℝ) := input L (b t) (fun s ↦ (z s t).1) (z 0 t).2 δ 𝔠
    ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ (g p.1 p.2,lam p.2)) (Slab T) ∧
      ContDiffOn ℝ ∞ (uncurry Γ) (Slab T) ∧
      ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ 𝔾 (J p.2) (p.1 : AddCircle L)) (Slab T) ∧
      ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ chartForcing L (lam p.2) (b p.2) (Γ · p.2)
        (normalGradient (lam p.2) (Γ · p.2) (A · p.2)) p.1) (Slab T) := by
  intro Γ J
  let d (p : ℝ × ℝ) := backgroundJet (b p.2) δ 𝔠 p.1
  let j := chartInputFamily d z
  let o : ℝ × ℝ → Path L InputJet := circleFamily L j
  have hK := uniqueDiffOn_Icc hT
  have hKc : Convex ℝ (Icc 0 T) := convex_Icc 0 T
  have hj : ContDiffOn ℝ ∞ j (Slab T) := inputFamily_smooth hK hz hbJ
  have hjp : PeriodicFamily L (Icc 0 T) j :=
    inputFamily_periodic (fun t ht ↦ (hg t ht).1) (backgroundFamily_periodic fun t ht ↦ (hb t ht).1)
  have ho : ContDiffOn ℝ ∞ o (Slab T) := circleFamily_smooth hKc hK hj hjp
  have he {p : ℝ × ℝ} (hp : p ∈ Slab T) : o p = translateCircle p.1 (J p.2) :=
    orbit_input hg hj hjp hp
  let E (Y : Type) [NormedAddCommGroup Y] [NormedSpace ℝ Y] :=
    ContinuousMap.evalCLM ℝ (0 : AddCircle L) (M := Y)
  have hChart : MapsTo o (Slab T) (chartSet L σ (R+1)) := by
    intro p hp
    rw [he hp]
    change read L (translateCircle p.1 (J p.2)) ∈ chartDomain L σ (R+1)
    rw [read_translate]
    exact (S.graph_translate p.1 _ (hrec p.2 hp.2).ready.1.1).1
  have hLoop : MapsTo o (Slab T) (loopFrameDomain S) := by
    intro p hp
    rw [he hp]
    exact loopFrameDomain_translate S p.1 (hrec p.2 hp.2).loopDomain
  have hgl : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ (g p.1 p.2,lam p.2)) (Slab T) := by
    refine ((E FieldMaps.J).contDiff.comp_contDiffOn
      ((addChart_built S).1.comp ho hChart)).snd.congr ?_
    intro p hp
    change (g p.1 p.2,lam p.2) = ((addChart S (o p)) 0).2
    rw [he hp,(addChart_built S).2 p.1 _ (hrec p.2 hp.2).ready.1.1,translateCircle_apply,zero_add]
    change _ = (S.graph (read L (J p.2)) (p.1 : AddCircle L),S.speed (read L (J p.2)))
    rw [(hrec p.2 hp.2).graph,(hrec p.2 hp.2).speed]
  have hΓ : ContDiffOn ℝ ∞ (uncurry Γ) (Slab T) := by
    refine (((E GeometryValue).contDiff.comp_contDiffOn
      ((geometryMap_built S).1.comp ho hLoop)).fst.add hbc).congr ?_
    intro p hp
    change Γ p.1 p.2 = ((geometryMap S (o p)) 0).1 + (b p.2).c p.1
    rw [he hp,(geometryMap_built S).2 p.1 _ (hrec p.2 hp.2).loopDomain,
      translateCircle_apply,zero_add,geometryMap_eval S (hb p.2 hp.2).1
      (hc p.2 hp.2).graph_smooth.1 (hc p.2 hp.2).graph_smooth.2 (hrec p.2 hp.2)]
    exact (sub_add_cancel _ _).symm
  have hU (t : ℝ) (ht : t ∈ Icc 0 T) : J t ∈ U := by
    have H := graph_path_small hz hg ht
    exact (h𝔾.chart (hb t ht).1 (hb t ht).2 (hc t ht).graph_smooth.1
      (hc t ht).graph_smooth.2 (fun s i hi ↦ (H.1 s i hi).trans_le hr) (H.2.trans_le hr)).1
  have hField : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ 𝔾 (J p.2) (p.1 : AddCircle L)) (Slab T) := by
    refine ((E (ℝ² × ℝ)).contDiff.comp_contDiffOn (h𝔾.smooth.comp ho ?_)).congr ?_
    · intro p hp
      rw [he hp]
      exact (h𝔾.equivariant p.1 _ (hU p.2 hp.2)).1
    · intro p hp
      change _ = (𝔾 (o p)) 0
      rw [he hp,(h𝔾.equivariant p.1 _ (hU p.2 hp.2)).2,translateCircle_apply,zero_add]
  let W (p : ℝ × ℝ) := phaseGradient A (Icc 0 T) (Γ p.1 p.2,p.2)
  have hG : ContDiffOn ℝ ∞ (phaseGradient A (Icc 0 T)) (univ ×ˢ Icc 0 T) :=
    (spatialGradient ℝ).contDiff.comp_contDiffOn
      (hA.fderivWithin (uniqueDiffOn_univ.prod hK) (by simp))
  have hW : ContDiffOn ℝ ∞ W (Slab T) :=
    hG.comp (hΓ.prodMk contDiff_snd.contDiffOn) (fun _ hx ↦ ⟨mem_univ _,hx.2⟩)
  have hWp : PeriodicFamily L (Icc 0 T) W :=
    fun t ht s ↦ congrArg (fun x ↦ phaseGradient A (Icc 0 T) (x,t)) ((hrec t ht).framed.periodic s)
  refine ⟨hgl,hΓ,hField,?_⟩
  have hReady : MapsTo o (Slab T) (chartReady S) := fun p hp ↦ (hLoop hp).1
  refine ((forcingOperatorAt_smooth S 0).comp ho hReady |>.clm_apply
    (circleFamily_smooth hKc hK hW hWp)).congr ?_
  intro p hp
  let W₀ := toCircle L fun s ↦ W (s,p.2)
  have hw (s : ℝ) : W₀ (s : AddCircle L) = gradient (A · p.2) (Γ s p.2) :=
    (toCircle_apply (slice_smooth hW hp.2).continuous (hWp _ hp.2) s).trans
      (phaseGradient_eval hA _ hp.2)
  change _ = forcingOperatorAt S 0 (o p) (circleFamily L W p)
  rw [he hp,circleFamily_translate hW hWp hp,forcingOperatorAt_translate S p.1
    (hrec p.2 hp.2).loopDomain.1,zero_add,
    forcingOperatorAt_actual S (hb p.2 hp.2).1 (hc p.2 hp.2).graph_smooth.1
      (hc p.2 hp.2).graph_smooth.2 (hrec p.2 hp.2)]
  have hw' (s : ℝ) : (toCircle L fun t ↦ W (t,p.2)) (s : AddCircle L) =
      gradient (A · p.2) (Γ s p.2) := hw s
  simp only [hw',Γ]
  rfl

end GPFilament.ChartVelocityData
