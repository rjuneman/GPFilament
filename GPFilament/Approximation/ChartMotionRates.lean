/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.ChartMotionData
public import GPFilament.Approximation.MotionTaylorGeometry
import GPFilament.Approximation.CalculusMixed

/-! # Parameter rates and their transport to circle fields -/

@[expose] public noncomputable section

open Set Function
open scoped ContDiff

namespace GPFilament.ChartMotion

open MotionTaylor PhaseKernel

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

variable {P E : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] {K : Set P}

def parameterRate (K : Set P) (e : P) (f : ℝ × P → E) (x : ℝ × P) : E :=
  fderivWithin ℝ f (Domain K) x (0,e)

theorem parameterRate_slice {f : ℝ × P → E} (hK : UniqueDiffOn ℝ K)
    (hf : ContDiffOn ℝ ∞ f (Domain K)) (e : P) {x : ℝ × P} (hx : x ∈ Domain K) :
    parameterRate K e f x = fderivWithin ℝ (fun v ↦ f (x.1,v)) K x.2 e := by
  let L : P →ᴬ[ℝ] ℝ × P := freezeLeft (H := ℝ) (J := P) x.1
  have H := ((hf x hx).differentiableWithinAt (by simp)).hasFDerivWithinAt
  have H' := H.comp x.2 L.hasFDerivAt.hasFDerivWithinAt
    (show MapsTo L K (Domain K) from fun _ hv ↦ ⟨mem_univ _,hv⟩)
  exact (congrArg (fun A : P →L[ℝ] E ↦ A e) (H'.fderivWithin (hK x.2 hx.2))).symm

theorem parameterRate_scaled {f : ℝ × P → E} (hK : UniqueDiffOn ℝ K)
    (hf : ContDiffOn ℝ ∞ f (Domain K)) (κ : ℝ) (e : P) {x : ℝ × P} (hx : x ∈ Domain K) :
    parameterRate K (κ • e) f x = κ • fderivWithin ℝ (fun v ↦ f (x.1,v)) K x.2 e := by
  rw [parameterRate_slice hK hf _ hx, map_smul]

theorem parameterRate_smooth {f : ℝ × P → E} (hK : UniqueDiffOn ℝ K)
    (hf : ContDiffOn ℝ ∞ f (Domain K)) (e : P) :
    ContDiffOn ℝ ∞ (parameterRate K e f) (Domain K) :=
  (hf.fderivWithin (uniqueDiffOn_univ.prod hK) (by simp)).clm_apply contDiffOn_const

theorem parameterRate_add {f g : ℝ × P → E} (hK : UniqueDiffOn ℝ K)
    (hf : ContDiffOn ℝ ∞ f (Domain K)) (hg : ContDiffOn ℝ ∞ g (Domain K))
    (e : P) {x : ℝ × P} (hx : x ∈ Domain K) :
    parameterRate K e (f+g) x = parameterRate K e f x + parameterRate K e g x := by
  have h := (((hf x hx).differentiableWithinAt (by simp)).hasFDerivWithinAt.add
    ((hg x hx).differentiableWithinAt (by simp)).hasFDerivWithinAt).fderivWithin
      ((uniqueDiffOn_univ.prod hK) x hx)
  exact congrArg (fun A : (ℝ × P) →L[ℝ] E ↦ A (0,e)) h

theorem parameterRate_congr {f g : ℝ × P → E} (hfg : EqOn f g (Domain K))
    (e : P) {x : ℝ × P} (hx : x ∈ Domain K) :
    parameterRate K e f x = parameterRate K e g x := by
  unfold parameterRate
  rw [fderivWithin_congr' hfg hx]

theorem parameterRate_periodic {L : ℝ} {f : ℝ × P → E} (hK : UniqueDiffOn ℝ K)
    (hf : ContDiffOn ℝ ∞ f (Domain K)) (hp : PeriodicFamily L K f) (e : P) :
    PeriodicFamily L K (parameterRate K e f) := by
  intro v hv s
  exact congrArg (fun A : (ℝ × P) →L[ℝ] E ↦ A (0,e)) (fderiv_periodic hK hf hp v hv s)

theorem circleFamily_rate {L : ℝ} [Fact (0 < L)] {f : ℝ × P → E} (hK : Convex ℝ K)
    (hKu : UniqueDiffOn ℝ K) (hf : ContDiffOn ℝ ∞ f (Domain K)) (hp : PeriodicFamily L K f)
    (e : P) {x : ℝ × P} (hx : x ∈ Domain K) :
    parameterRate K e (circleFamily L f) x = circleFamily L (parameterRate K e f) x := by
  apply ContinuousMap.ext
  intro s
  obtain ⟨a,rfl⟩ := Quotient.exists_rep s
  have hS : UniqueDiffOn ℝ (Domain K) := uniqueDiffOn_univ.prod hKu
  have hd := hf.fderivWithin hS (by simp : (∞:ℕ∞ω)+1 ≤ ∞)
  change (fderivWithin ℝ (circleFamily L f) (Domain K) x (0,e)) (a : AddCircle L) = _
  rw [(circleFamily_deriv hK hKu hf hp hx).fderivWithin (hS x hx),circleLinear_apply,
    circleFamily_apply hd.continuousOn (fderiv_periodic hKu hf hp) hx,
    circleFamily_apply (parameterRate_smooth hKu hf e).continuousOn (parameterRate_periodic hKu hf hp e) hx]
  rfl

private theorem lifted_spatial_eq {f : ℝ × P → E} (hf : ContDiffOn ℝ ∞ f (Domain K))
    {v : P} (hv : v ∈ K) (y : ℝ²) :
    SymbolCalculus.normalOp (EuclideanSpace.single 0 1) (fun v y ↦ f (y 0,v)) v y =
      deriv (fun s ↦ f (s,v)) (y 0) := by
  let L : ℝ² →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
  have hs := ((slice_smooth hf hv).differentiable (by simp) (y 0)).hasDerivAt
  have H := hs.hasFDerivAt.comp y L.hasFDerivAt
  have he := congrArg (fun A : ℝ² →L[ℝ] E ↦ A (EuclideanSpace.single 0 1)) H.fderiv
  change SymbolCalculus.normalOp (EuclideanSpace.single 0 1) (fun v y ↦ f (y 0,v)) v y = _ at he
  have hl : L (EuclideanSpace.single 0 1) = 1 := by
    change (PiLp.single (β := fun _ : Fin 2 ↦ ℝ) 2 0 (1 : ℝ)).ofLp 0 = 1
    rw [PiLp.ofLp_single, Pi.single_eq_same]
  simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply, hl, one_smul] using he

theorem spatial_parameterRate_comm {f : ℝ × P → E} (hK : UniqueDiffOn ℝ K)
    (hf : ContDiffOn ℝ ∞ f (Domain K)) (e : P) {v : P} (hv : v ∈ K) (s : ℝ) :
    deriv (fun r ↦ parameterRate K e f (r,v)) s =
      parameterRate K e (fun x ↦ deriv (fun r ↦ f (r,x.2)) x.1) (s,v) := by
  let g (v : P) (y : ℝ²) := f (y 0,v)
  let E₀ : ℝ² →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
  have hg : ContDiffOn ℝ ∞ (uncurry g) (K ×ˢ univ) := hf.comp
    (((E₀.contDiff.comp contDiff_snd).prodMk contDiff_fst).contDiffOn)
    (fun _ hx ↦ ⟨mem_univ _,hx.1⟩)
  have hz : (EuclideanSpace.single 0 s : ℝ²) 0 = s := by
    change (PiLp.single (β := fun _ : Fin 2 ↦ ℝ) 2 0 s).ofLp 0 = s
    rw [PiLp.ofLp_single, Pi.single_eq_same]
  have hs : ContDiffOn ℝ ∞ (fun x : ℝ × P ↦ deriv (fun r ↦ f (r,x.2)) x.1) (Domain K) :=
    spatial_deriv_smooth (f := curry f) hK hf
  have Hl := SymbolCalculus.normal_param_comm hK isOpen_univ hg hv (mem_univ (EuclideanSpace.single (0:Fin 2) s)) e
    (EuclideanSpace.single 0 1)
  have hL : EqOn (fun y : ℝ² ↦ SymbolCalculus.paramOp K e g v y)
      (fun y : ℝ² ↦ parameterRate K e f (y 0,v)) univ := fun y _ ↦
    (parameterRate_slice hK hf e (show (y 0,v) ∈ Domain K from ⟨mem_univ _,hv⟩)).symm
  have hR : EqOn (fun w : P ↦ SymbolCalculus.normalOp (EuclideanSpace.single 0 1) g w
      (EuclideanSpace.single 0 s)) (fun w ↦ deriv (fun r ↦ f (r,w)) s) K :=
    fun w hw ↦ by simpa only [g, hz] using lifted_spatial_eq hf hw (EuclideanSpace.single 0 s)
  unfold SymbolCalculus.normalOp at Hl
  rw [show (SymbolCalculus.paramOp K e g v) = _ from funext (fun y ↦ hL (mem_univ y))] at Hl
  change SymbolCalculus.normalOp (EuclideanSpace.single 0 1)
      (fun w y ↦ parameterRate K e f (y 0,w)) v (EuclideanSpace.single 0 s) =
      fderivWithin ℝ (fun w ↦ SymbolCalculus.normalOp (EuclideanSpace.single 0 1) g w
        (EuclideanSpace.single 0 s)) K v e at Hl
  rw [lifted_spatial_eq (parameterRate_smooth hK hf e) hv, hz,
    fderivWithin_congr' hR hv] at Hl
  exact Hl.trans (parameterRate_slice hK hs e (show (s,v) ∈ Domain K from ⟨mem_univ _,hv⟩)).symm

end GPFilament.ChartMotion
