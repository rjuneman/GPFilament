/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Curve.CoordinateGraph

/-! # The constant-connection frame as a function of graph jets -/

@[expose] public noncomputable section

open Function Set
open scoped ContDiff Matrix

namespace GPFilament.Coordinate

open FieldChart FieldRecovery FieldMaps

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

variable {L : ℝ} [Fact (0 < L)]
variable {r σ R K : ℝ} (S : Solver L r σ (R+1) K)

/-- Assemble the tangent, the reference, and their spatial derivatives. -/
def packFrameJet (z : Fin 4 → ℝ³) : FrameJet :=
  WithLp.toLp 2 fun i ↦ z i.1 i.2

theorem packFrameJet_smooth : ContDiff ℝ ∞ packFrameJet := by
  have h : ContDiff ℝ ∞ (WithLp.toLp 2 : ((Fin 4 × Fin 3) → ℝ) → FrameJet) :=
    ((WithLp.linearEquiv 2 ℝ ((Fin 4 × Fin 3) → ℝ)).symm.toContinuousLinearEquiv).contDiff
  exact h.comp (contDiff_pi.mpr fun i ↦ ((EuclideanSpace.proj i.2 : ℝ³ →L[ℝ] ℝ).contDiff).comp
    (contDiff_apply ℝ (fun _ : Fin 4 ↦ ℝ³) i.1))

/-- Read one vector row of a frame jet. -/
def frameRow (i : Fin 4) : FrameJet →L[ℝ] ℝ³ :=
  (show FrameJet →ₗ[ℝ] ℝ³ from
    { toFun := fun v ↦ WithLp.toLp 2 fun j ↦ v (i,j)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }).toContinuousLinearMap

@[simp] theorem frameRow_packFrameJet (z : Fin 4 → ℝ³) (i : Fin 4) :
    frameRow i (packFrameJet z) = z i := rfl

def frameInputDomain : Set J := pointDomain ∩ {u | 0 < u.2.2}

theorem frameInputDomain_open : IsOpen frameInputDomain :=
  pointDomain_open.inter (isOpen_lt continuous_const continuous_snd.snd)

/-- The first graph-tangent jet read in the background's first normal direction. -/
def frameInputPoint (u : J) : FrameJet :=
  packFrameJet ![u.2.2⁻¹ • graphVelocity 0 (by decide) u, u.2.2⁻¹ • graphVelocity 1 (by decide) u,
    u.1.2.1 0 1, u.1.2.1 1 1]

theorem frameInputPoint_smooth : ContDiffOn ℝ ∞ frameInputPoint frameInputDomain := by
  have hl : ContDiffOn ℝ ∞ (fun u : J ↦ u.2.2⁻¹) frameInputDomain :=
    contDiff_snd.snd.contDiffOn.inv fun u hu ↦ (show 0 < u.2.2 from hu.2).ne'
  have hb (i : Fin 11) : ContDiff ℝ ∞ (fun u : J ↦ u.1.2.1 i 1) :=
    (contDiff_apply ℝ (fun _ : Fin 6 ↦ ℝ³) 1).comp
      ((contDiff_apply ℝ (fun _ : Fin 11 ↦ Fin 6 → ℝ³) i).comp contDiff_fst.snd.fst)
  refine packFrameJet_smooth.comp_contDiffOn (contDiffOn_pi.mpr fun i ↦ ?_)
  fin_cases i
  · exact hl.smul ((graphVelocity_smooth 0 (by decide)).mono inter_subset_left)
  · exact hl.smul ((graphVelocity_smooth 1 (by decide)).mono inter_subset_left)
  · exact (hb 0).contDiffOn
  · exact (hb 1).contDiffOn

def frameInput (u : Path L InputJet) : Path L FrameJet :=
  superposition frameInputDomain frameInputPoint (addChart S u)

theorem frameInput_built : Built (chartReady S) (frameInput S) :=
  (Built.pointwise frameInputDomain_open frameInputPoint_smooth).comp
    ((addChart_built S).mono fun _ hu ↦ hu.1) fun _ hu _ ↦ ⟨hu.2.2 _,hu.2.1⟩

theorem frameDomain_open : IsOpen (frameDomain L) := by
  have hC : IsOpen {v : FrameJet | Field.cross (frameRow 0 v) (frameRow 2 v) ≠ 0} :=
    isOpen_ne_fun ((Field.cross.continuous.comp (frameRow 0).continuous).clm_apply (frameRow 2).continuous)
      continuous_const
  exact isOpen_forall_mem hC

omit [Fact (0 < L)] in
theorem frameDomain_translate (a : ℝ) {v : Path L FrameJet} (hv : v ∈ frameDomain L) :
    translateCircle a v ∈ frameDomain L := fun x ↦ hv (x + (a : AddCircle L))

def loopFrameDomain : Set (Path L InputJet) :=
  chartReady S ∩ frameInput S ⁻¹' frameDomain L

theorem loopFrameDomain_open : IsOpen (loopFrameDomain S) :=
  (frameInput_built S).1.continuousOn.isOpen_inter_preimage (chartReady_open S) frameDomain_open

theorem loopFrameDomain_translate (a : ℝ) {u : Path L InputJet} (hu : u ∈ loopFrameDomain S) :
    translateCircle a u ∈ loopFrameDomain S := by
  refine ⟨chartReady_translate S a hu.1, ?_⟩
  change frameInput S (translateCircle a u) ∈ frameDomain L
  rw [(frameInput_built S).2 a u hu.1]
  exact frameDomain_translate a hu.2

/-- The periodic first vector with constant connection. -/
def firstFrame (L : ℝ) [Fact (0 < L)] : Path L FrameJet → Path L ℝ³ :=
  (tame_frame (L := L)).choose

/-- The (constant) connection of the frame. -/
def frameRate (L : ℝ) [Fact (0 < L)] : Path L FrameJet → ℝ :=
  (tame_frame (L := L)).choose_spec.choose

theorem firstFrame_built : Built (frameDomain L) (firstFrame L) :=
  ⟨(tame_frame (L := L)).choose_spec.choose_spec.1,
    fun a u hu ↦ ((tame_frame (L := L)).choose_spec.choose_spec.2.2.1 a u hu).2⟩

theorem frameRate_smooth : ContDiffOn ℝ ∞ (frameRate L) (frameDomain L) :=
  (tame_frame (L := L)).choose_spec.choose_spec.2.1

theorem frameRate_translate (a : ℝ) {u : Path L FrameJet} (hu : u ∈ frameDomain L) :
    frameRate L (translateCircle a u) = frameRate L u :=
  (tame_frame (L := L)).choose_spec.choose_spec.2.2.2.1 a u hu

theorem firstFrame_actual {T e : ℝ → ℝ³} (hT : IsSmoothPeriodic L T) (he : IsSmoothPeriodic L e)
    (hunit : ∀ s, ‖T s‖ = 1) (hcross : ∀ s, Field.cross (T s) (e s) ≠ 0) :
    toCircle L (frameJet T e) ∈ frameDomain L ∧
      firstFrame L (toCircle L (frameJet T e)) = toCircle L (periodicFrame₁ L T e) ∧
      frameRate L (toCircle L (frameJet T e)) = circleMean L (projectedConnection T e) :=
  (tame_frame (L := L)).choose_spec.choose_spec.2.2.2.2 hT he hunit hcross

def loopTangent (u : Path L InputJet) : Path L ℝ³ :=
  ContinuousLinearMap.compLeftContinuous ℝ _ (frameRow 0) (frameInput S u)

def loopFirst (u : Path L InputJet) : Path L ℝ³ := firstFrame L (frameInput S u)

def loopSecond (u : Path L InputJet) : Path L ℝ³ :=
  superposition univ (fun p : ℝ³ × ℝ³ ↦ Field.cross p.1 p.2) ((loopTangent S u).prodMk (loopFirst S u))

theorem loopTangent_built : Built (loopFrameDomain S) (loopTangent S) := by
  let e := ContinuousLinearMap.compLeftContinuous ℝ (AddCircle L) (frameRow 0)
  refine ⟨e.contDiff.comp_contDiffOn ((frameInput_built S).1.mono inter_subset_left), fun a u hu ↦ ?_⟩
  unfold loopTangent
  rw [(frameInput_built S).2 a u hu.1]
  rfl

theorem loopFirst_built : Built (loopFrameDomain S) (loopFirst S) :=
  firstFrame_built.comp ((frameInput_built S).mono inter_subset_left) fun _ hu ↦ hu.2

theorem loopSecond_built : Built (loopFrameDomain S) (loopSecond S) :=
  (Built.global ((Field.cross.contDiff.comp contDiff_fst).clm_apply contDiff_snd)).comp
    ((loopTangent_built S).pair (loopFirst_built S)) (mapsTo_univ _ _)

theorem frameInput_actual {a δ 𝔠 β lam : ℝ} {b : Background} (hb : b.IsSmooth L a)
    {f : ℝ → ℝ²} {g : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hp : Periodic f L) (hgsm : ContDiff ℝ ∞ g)
    {u : Path L InputJet} (hu : u = input L b f β δ 𝔠) (hur : u ∈ chartReady S)
    (hg : ∀ s : ℝ, S.graph (read L u) (s : AddCircle L) = g s) (hl : S.speed (read L u) = lam)
    (hg' : ∀ s, HasDerivAt g (FieldPoint.rhs (FieldPoint.actual 0 b f g lam s)) s)
    (hd : ∀ s, FieldPoint.actual 0 b f g lam s ∈ FieldPoint.domain 0) :
    frameInput S u = toCircle L (frameJet (framedTangent lam (b.graph f g)) b.e₁) := by
  have hr : ∀ x, addChart S u x ∈ frameInputDomain := fun _ ↦ ⟨hur.2.2 _,hur.2.1⟩
  symm
  apply toCircle_of_pointwise
  intro s
  have he : addChart S u (s : AddCircle L) = ((stateJet f β s, backgroundJet b δ 𝔠 s),g s,lam) := by
    change (u (s : AddCircle L), S.graph (read L u) (s : AddCircle L), S.speed (read L u)) = _
    rw [hg,hl]
    rw [hu,input_apply L hb hf hp]
  have hv (n : ℕ) (hn : n+2 ≤ 9) :
      graphVelocity n hn ((stateJet f β s, backgroundJet b δ 𝔠 s),g s,lam) =
        iteratedDeriv (n+1) (b.graph f g) s := by
    rw [graphVelocity, readPoint_actual, FieldPoint.velocity_actual hb hf hg' hd]
  have hΓ := FieldChart.graph_smooth hb hf hgsm
  let T := framedTangent lam (b.graph f g)
  have ht (x : ℝ) : HasDerivAt T (lam⁻¹ • deriv (deriv (b.graph f g)) x) x := by
    rw [show T = lam⁻¹ • deriv (b.graph f g) from funext fun _ ↦ rfl]
    exact (((Field.smooth_deriv hΓ).differentiable (by simp) x).hasDerivAt).const_smul lam⁻¹
  rw [frameInput,superposition_apply frameInputPoint_smooth.continuousOn hr,he,frameInputPoint,
    hv 0,hv 1,iteratedDeriv_one,iteratedDeriv_succ (n := 1),iteratedDeriv_one]
  simp only [backgroundJet, Fin.val_zero, Fin.val_one, iteratedDeriv_zero, iteratedDeriv_one, Matrix.cons_val_one]
  change packFrameJet ![T s,lam⁻¹ • deriv (deriv (b.graph f g)) s,b.e₁ s,deriv b.e₁ s] = frameJet T b.e₁ s
  rw [← (ht s).deriv]
  rfl

theorem loopFrame_eval {u : Path L InputJet} (hu : u ∈ chartReady S)
    {T e : ℝ → ℝ³} (hT : IsSmoothPeriodic L T) (he : IsSmoothPeriodic L e)
    (hunit : ∀ s, ‖T s‖ = 1) (hcross : ∀ s, Field.cross (T s) (e s) ≠ 0)
    (hj : frameInput S u = toCircle L (frameJet T e)) :
    u ∈ loopFrameDomain S ∧ ∀ s : ℝ,
      loopTangent S u (s : AddCircle L) = T s ∧
      loopFirst S u (s : AddCircle L) = periodicFrame₁ L T e s ∧
      loopSecond S u (s : AddCircle L) = periodicFrame₂ L T e s := by
  have hspec := periodicFrame_spec (Fact.out : 0 < L) hT he hunit hcross
  have h := firstFrame_actual hT he hunit hcross
  have hD : u ∈ loopFrameDomain S := ⟨hu,show frameInput S u ∈ frameDomain L from hj.symm ▸ h.1⟩
  have hfJet : IsSmoothPeriodic L (frameJet T e) := by
    change IsSmoothPeriodic L (fun s ↦ packFrameJet ![T s,deriv T s,e s,deriv e s])
    refine ⟨packFrameJet_smooth.comp (contDiff_pi.mpr fun i ↦ ?_), fun s ↦ by
      rw [hT.periodic s,hT.deriv.periodic s,he.periodic s,he.deriv.periodic s]⟩
    fin_cases i
    · exact hT.smooth
    · exact hT.deriv.smooth
    · exact he.smooth
    · exact he.deriv.smooth
  have ht (s : ℝ) : loopTangent S u (s : AddCircle L) = T s := by
    change frameRow 0 (frameInput S u (s : AddCircle L)) = _
    rw [hj, toCircle_apply hfJet.smooth.continuous hfJet.periodic]
    rfl
  have h₁ (s : ℝ) : loopFirst S u (s : AddCircle L) = periodicFrame₁ L T e s := by
    rw [loopFirst, hj, h.2.1, toCircle_apply hspec.1.smooth.continuous hspec.1.periodic]
  refine ⟨hD, fun s ↦ ⟨ht s,h₁ s,?_⟩⟩
  have hC : Continuous (fun p : ℝ³ × ℝ³ ↦ Field.cross p.1 p.2) :=
    (Field.cross.continuous.comp continuous_fst).clm_apply continuous_snd
  rw [loopSecond, superposition_apply hC.continuousOn (fun _ ↦ mem_univ _), ContinuousMap.prod_eval, ht s, h₁ s]
  rfl

end GPFilament.Coordinate
