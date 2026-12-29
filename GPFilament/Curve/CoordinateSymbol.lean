/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Curve.CoordinateGeometry
public import GPFilament.Curve.CoordinateOperatorBlocks
public import GPFilament.Curve.Symbol

/-! # The normal symbol jets in graph coordinates -/

@[expose] public noncomputable section

open Function Set
open scoped ContDiff

namespace GPFilament.Coordinate

open FieldChart FieldRecovery FieldMaps

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "ℂ³" => EuclideanSpace ℂ (Fin 3)

variable {L : ℝ} [Fact (0 < L)]
variable {r σ R K : ℝ} (S : Solver L r σ (R+1) K)

/-- Assemble a finite family of real circle fields into one circle field. -/
def fieldsPi {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E] :
    (ι → Path L E) →L[ℝ] Path L (ι → E) :=
  LinearMap.mkContinuous
    { toFun := fun v ↦ ⟨fun x i ↦ v i x,continuous_pi fun i ↦ (v i).continuous⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1 fun v ↦ by
      rw [one_mul]
      refine (ContinuousMap.norm_le _ (norm_nonneg _)).2 fun x ↦
        (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i ↦ ?_
      exact ((v i).norm_coe_le_norm x).trans (norm_le_pi_norm v i)

theorem built_fieldsPi {ι E A : Type*} [Fintype ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup A] [NormedSpace ℝ A]
    {D : Set (Path L A)} {F : ι → Path L A → Path L E} (h : ∀ i, Built D (F i)) :
    Built D (fun u ↦ fieldsPi (fun i ↦ F i u)) := by
  let P : (ι → Path L E) →L[ℝ] Path L (ι → E) := fieldsPi
  refine ⟨P.contDiff.comp_contDiffOn (contDiffOn_pi.mpr fun i ↦ (h i).1),fun a u hu ↦ ?_⟩
  apply ContinuousMap.ext
  intro x
  funext i
  change F i (translateCircle a u) x = F i u (x + (a : AddCircle L))
  rw [(h i).2 a u hu,translateCircle_apply]

def graphSymbolRows (i : Fin 7) (u : Path L InputJet) : Path L ℝ³ :=
  if h : i.val < 6 then graphRows S i.val (by omega) u else loopFirst S u

theorem graphSymbolRows_built (i : Fin 7) : Built (loopFrameDomain S) (graphSymbolRows S i) := by
  by_cases hi : i.val < 6
  · have hh : graphSymbolRows S i = graphRows S i.val (by omega) := funext fun _ ↦ dite_eq_left hi
    rw [hh]
    exact (graphRows_built S i.val (by omega)).mono inter_subset_left
  · have hh : graphSymbolRows S i = loopFirst S := funext fun _ ↦ dite_eq_right hi
    rw [hh]
    exact loopFirst_built S

def graphConnection (u : Path L InputJet) : Path L ℝ :=
  ContinuousMap.const (AddCircle L) (frameRate L (frameInput S u))

theorem graphConnection_built : Built (loopFrameDomain S) (graphConnection S) := by
  have hmap : MapsTo (frameInput S) (loopFrameDomain S) (frameDomain L) := fun _ hu ↦ hu.2
  let e : ℝ →L[ℝ] Path L ℝ := ContinuousLinearMap.const (R := ℝ) (M := ℝ) (AddCircle L)
  refine ⟨e.contDiff.comp_contDiffOn (frameRate_smooth.comp
    ((frameInput_built S).1.mono inter_subset_left) hmap),fun a u hu ↦ ?_⟩
  unfold graphConnection
  rw [(frameInput_built S).2 a u hu.1,frameRate_translate a hu.2]
  rfl

def packSymbol : ((Fin 7 → ℝ³) × ℝ) →L[ℝ] SymbolJet :=
  (show ((Fin 7 → ℝ³) × ℝ) →ₗ[ℝ] SymbolJet from
    { toFun := fun v ↦ (WithLp.toLp 2 fun p ↦ v.1 p.1 p.2,v.2)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }).toContinuousLinearMap

def graphSymbolInput (u : Path L InputJet) : Path L SymbolJet :=
  ContinuousLinearMap.compLeftContinuous ℝ _ packSymbol
    ((fieldsPi fun i ↦ graphSymbolRows S i u).prodMk (graphConnection S u))

theorem graphSymbolInput_built : Built (loopFrameDomain S) (graphSymbolInput S) := by
  have h := (built_fieldsPi (graphSymbolRows_built S)).pair (graphConnection_built S)
  refine ⟨(ContinuousLinearMap.compLeftContinuous ℝ (AddCircle L) packSymbol).contDiff.comp_contDiffOn h.1,
    fun a u hu ↦ ?_⟩
  have he := h.2 a u hu
  dsimp only at he
  unfold graphSymbolInput
  rw [he]
  rfl

theorem graphSymbolInput_projection {u : Path L InputJet} (hu : u ∈ loopFrameDomain S) :
    ContinuousLinearMap.compLeftContinuous ℝ (AddCircle L) symbolFieldProjection (graphSymbolInput S u) =
      jets S u := by
  have hr (m : ℕ) (hm : m+2 ≤ 9) (x : AddCircle L) :
      graphRows S m hm u x = graphVelocity m hm (addChart S u x) :=
    superposition_apply (graphVelocity_smooth m hm).continuousOn hu.1.2.2 x
  apply ContinuousMap.ext
  intro x
  change symbolFieldProjection (graphSymbolInput S u x) = jets S u x
  rw [jets,superposition_apply pointJet_smooth.continuousOn hu.1.2.2]
  apply WithLp.ofLp_injective
  funext i
  let k : Fin 7 := ⟨i.1.val,by omega⟩
  have hk : k.val < 6 := i.1.isLt.trans (by decide)
  change graphSymbolRows S k u x i.2 = pointJet (addChart S u x) i
  rw [graphSymbolRows,dite_eq_left hk,hr]
  rcases i with ⟨i,j⟩
  fin_cases i <;> rfl

theorem graphSymbolInput_mem {u : Path L InputJet} (hu : u ∈ ready S) (hF : u ∈ loopFrameDomain S) :
    graphSymbolInput S u ∈ symbolDomain L := by
  rw [symbolDomain_preimage]
  change (ContinuousLinearMap.compLeftContinuous ℝ (AddCircle L) symbolFieldProjection)
    (graphSymbolInput S u) ∈ fieldDomain L
  rw [graphSymbolInput_projection S hF]
  exact hu.2

theorem graphSymbolInput_eval {a δ 𝔠 β lam : ℝ} {b : Background} (hb : b.IsSmooth L a)
    {f : ℝ → ℝ²} {g : ℝ → ℝ} (hf : IsSmoothPeriodic L f) (h : RecoveredGraph S b f g β lam δ 𝔠) :
    let e := b.loopFrame L lam f g
    graphSymbolInput S (input L b f β δ 𝔠) =
      toCircle L (symbolJet (frameConnection e.1 e.2 0) (b.graph f g) e.1) := by
  intro e
  let u := input L b f β δ 𝔠
  let Γ := b.graph f g
  let T := framedTangent lam Γ
  have hΓ : IsSmoothPeriodic L Γ := ⟨h.framed.framed.smooth,h.framed.periodic⟩
  have hT : IsSmoothPeriodic L T := ⟨hΓ.deriv.smooth.const_smul _,fun s ↦ by
    change lam⁻¹ • deriv Γ (s+L) = lam⁻¹ • deriv Γ s
    rw [hΓ.deriv.periodic s]⟩
  have hlam : 0 < lam := by linarith [h.speed_pos]
  have hunit (s : ℝ) : ‖T s‖ = 1 := by
    change ‖lam⁻¹ • deriv (b.graph f g) s‖ = 1
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hlam),h.framed.framed.speed s,
      inv_mul_cancel₀ hlam.ne']
  have he : IsSmoothPeriodic L b.e₁ := ⟨hb.loop.framed.smooth_fst,hb.loop.periodic_fst⟩
  have hcross : ∀ s, Field.cross (T s) (b.e₁ s) ≠ 0 := h.transverse
  have hframe := (loopFrame_eval S h.ready.1 hT he hunit hcross h.frameInput).2
  have hspec := periodicFrame_spec (Fact.out : 0 < L) hT he hunit hcross
  have ha : frameRate L (frameInput S u) = frameConnection e.1 e.2 0 := by
    rw [h.frameInput,(firstFrame_actual hT he hunit hcross).2.2]
    exact (hspec.2.2.2.2.1 0).symm
  symm
  apply toCircle_of_pointwise
  intro s
  change (WithLp.toLp 2 fun p : Fin 7 × Fin 3 ↦ graphSymbolRows S p.1 u (s : AddCircle L) p.2,
    frameRate L (frameInput S u)) = symbolJet (frameConnection e.1 e.2 0) Γ e.1 s
  refine Prod.ext ?_ ha
  apply WithLp.ofLp_injective
  funext p
  change graphSymbolRows S p.1 u (s : AddCircle L) p.2 =
    if p.1.val < 6 then iteratedDeriv (p.1.val+1) Γ s p.2 else e.1 s p.2
  by_cases hi : p.1.val < 6
  · rw [graphSymbolRows,dite_eq_left hi,ite_eq_left hi,
      graphRows_actual S hb hf.smooth hf.periodic (u := u) rfl h.ready.1 h.graph h.speed h.graph_deriv h.point_domain]
  · rw [graphSymbolRows,dite_eq_right hi,ite_eq_right hi,(hframe s).2.1]
    rfl

end GPFilament.Coordinate
