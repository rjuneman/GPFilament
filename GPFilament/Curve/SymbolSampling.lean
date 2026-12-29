/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Curve.SymbolData
public import GPFilament.Curve.KernelJets
public import GPFilament.Curve.FinitePartIntegrals

/-! # Reading the finite-dimensional kernel jets from continuous periodic data -/

@[expose] public section

open Set MeasureTheory Function
open scoped Topology ContDiff

noncomputable section

namespace GPFilament.NormalKernel

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

section ContinuousMaps

variable {X E F G : Type*} [TopologicalSpace X] [CompactSpace X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

def pairContinuous : (C(X, E) × C(X, F)) →L[ℝ] C(X, E × F) :=
  (show (C(X, E) × C(X, F)) →ₗ[ℝ] C(X, E × F) from
    { toFun := fun u => u.1.prodMk u.2
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }).mkContinuous 1 (fun u => by
    rw [one_mul]
    apply (ContinuousMap.norm_le _ (norm_nonneg u)).mpr
    intro x
    exact max_le_max (u.1.norm_coe_le_norm x) (u.2.norm_coe_le_norm x))

theorem pairContinuous_apply (u : C(X, E) × C(X, F)) (x : X) :
    pairContinuous u x = (u.1 x, u.2 x) := rfl

theorem smoothOn_pairContinuous {U : Set E} {f : E → C(X, F)} {g : E → C(X, G)}
    (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g U) :
    ContDiffOn ℝ ∞ (fun u => pairContinuous (f u, g u)) U :=
  (pairContinuous (X := X) (E := F) (F := G)).contDiff.comp_contDiffOn (hf.prodMk hg)

def weightContinuous (w : C(X, ℝ)) : C(X, F) →L[ℝ] C(X, F) :=
  (show C(X, F) →ₗ[ℝ] C(X, F) from
    { toFun := fun f => ⟨fun x => w x • f x, w.continuous.smul f.continuous⟩
      map_add' := fun f g => ContinuousMap.ext fun x => smul_add (w x) (f x) (g x)
      map_smul' := fun a f => ContinuousMap.ext fun x => smul_comm (w x) a (f x) }).mkContinuous ‖w‖
    (fun f => (ContinuousMap.norm_le _ (by positivity)).mpr fun x => by
      change ‖w x • f x‖ ≤ ‖w‖ * ‖f‖
      rw [norm_smul]
      exact mul_le_mul (w.norm_coe_le_norm x) (f.norm_coe_le_norm x) (norm_nonneg _) (norm_nonneg _))

theorem weightContinuous_apply (w : C(X, ℝ)) (f : C(X, F)) (x : X) :
    weightContinuous w f x = w x • f x := rfl

def gatherContinuous {ι : Type*} [Fintype ι] (A : ι → E →L[ℝ] C(X, F)) :
    E →L[ℝ] C(X, ι → F) :=
  (show E →ₗ[ℝ] C(X, ι → F) from
    { toFun := fun u => ContinuousMap.pi fun i => A i u
      map_add' := fun _ _ => ContinuousMap.ext fun x => funext fun i => by simp
      map_smul' := fun _ _ => ContinuousMap.ext fun x => funext fun i => by simp }).mkContinuous
    (∑ i, ‖A i‖) (fun u => by
      apply (ContinuousMap.norm_le _ (by positivity)).mpr
      intro x
      change ‖(fun i => A i u x)‖ ≤ (∑ i, ‖A i‖) * ‖u‖
      apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
      intro i
      exact ((A i u).norm_coe_le_norm x).trans (((A i).le_opNorm u).trans
        (mul_le_mul_of_nonneg_right (Finset.single_le_sum (f := fun i => ‖A i‖) (fun j _ => norm_nonneg (A j)) (Finset.mem_univ _))
          (norm_nonneg _))))

theorem gatherContinuous_apply {ι : Type*} [Fintype ι] (A : ι → E →L[ℝ] C(X, F)) (u : E) (x : X) (i : ι) :
    gatherContinuous A u x i = A i u x := rfl

end ContinuousMaps

variable {L : ℝ} [Fact (0 < L)]

def pointRead {n : ℕ} (hn : n ≤ 4) : SymbolJet →L[ℝ] CurvePointJet n :=
  (ContinuousLinearMap.pi fun j => symbolRow (Fin.castLE (by omega : n + 2 ≤ 7) j)).prod (symbolRow 6)

def shiftedPoint (L : ℝ) : C(Field.OffsetSpace L, AddCircle L) :=
  ⟨fun p => p.1 + ((p.2.val : ℝ) : AddCircle L), continuous_fst.add
    ((AddCircle.continuous_mk' L).comp (continuous_snd.subtypeVal))⟩

def chordPull (L : ℝ) : C(Field.OffsetSpace L × Field.UnitInterval, AddCircle L) :=
  ⟨Field.jetPull L, by unfold Field.jetPull; have := AddCircle.continuous_mk' L; fun_prop⟩

def sampleChordRow {n : ℕ} (hn : n ≤ 4) (j : Fin (n + 1) × Fin (n + 1)) :
    C(AddCircle L, SymbolJet) →L[ℝ] C(Field.OffsetSpace L, ℝ³) :=
  if hj : (j.1 : ℕ) + j.2 ≤ n then
    Field.integrate Field.intervalMeasure ∘L
      weightContinuous ⟨fun p => p.2.val ^ (j.2 : ℕ), continuous_snd.subtypeVal.pow _⟩ ∘L
      (chordPull L).compCLM ℝ ℝ³ ∘L
      ContinuousLinearMap.compLeftContinuous ℝ _ (symbolRow ⟨(j.1 : ℕ) + j.2, by omega⟩)
  else 0

theorem sampleChordRow_apply {n : ℕ} (hn : n ≤ 4) (u : C(AddCircle L, SymbolJet)) (p : Field.OffsetSpace L)
    (j : Fin (n + 1) × Fin (n + 1)) :
    sampleChordRow hn j u p =
      if hj : (j.1 : ℕ) + j.2 ≤ n then
        ∫ r in (0 : ℝ)..1, r ^ (j.2 : ℕ) • symbolRow ⟨(j.1 : ℕ) + j.2, by omega⟩
          (u (p.1 + ((r * p.2.val : ℝ) : AddCircle L)))
      else 0 := by
  by_cases hj : (j.1 : ℕ) + j.2 ≤ n
  · rw [sampleChordRow, dite_eq_left hj, dite_eq_left hj]
    change (∫ r : Field.UnitInterval, r.val ^ (j.2 : ℕ) • symbolRow ⟨(j.1 : ℕ) + j.2, by omega⟩
      (u (p.1 + ((r.val * p.2.val : ℝ) : AddCircle L))) ∂Field.intervalMeasure) = _
    exact Field.integral_intervalMeasure zero_le_one (fun r : ℝ => r ^ (j.2 : ℕ) • symbolRow
      ⟨(j.1 : ℕ) + j.2, by omega⟩ (u (p.1 + ((r * p.2.val : ℝ) : AddCircle L))))
  · simp only [sampleChordRow, dite_eq_right hj, zero_apply]

def sampleKernelJet {n : ℕ} (hn : n ≤ 4) (u : C(AddCircle L, SymbolJet)) :
    C(Field.OffsetSpace L, KernelJet n) :=
  let base := ContinuousLinearMap.compLeftContinuous ℝ _ (pointRead hn) u
  let point₀ := (ContinuousMap.fst.compCLM ℝ _ base : C(Field.OffsetSpace L, CurvePointJet n))
  let point₁ := (shiftedPoint L).compCLM ℝ _ base
  let chord := gatherContinuous (sampleChordRow hn) u
  let speed := ContinuousMap.const (Field.OffsetSpace L) (symbolSpeed u)
  let conn := ContinuousMap.const (Field.OffsetSpace L) (symbolConnection u)
  let offset : C(Field.OffsetSpace L, ℝ) := ⟨fun p => p.2.val, continuous_snd.subtypeVal⟩
  pairContinuous (pairContinuous (point₀, point₁),
    pairContinuous (chord, pairContinuous (speed, pairContinuous (conn, offset))))

theorem sampleKernelJet_apply {n : ℕ} (hn : n ≤ 4) (u : C(AddCircle L, SymbolJet)) (p : Field.OffsetSpace L) :
    sampleKernelJet hn u p = ((pointRead hn (u p.1), pointRead hn (u (p.1 + ((p.2.val : ℝ) : AddCircle L)))),
      (fun j => sampleChordRow hn j u p), symbolSpeed u, symbolConnection u, p.2.val) := rfl

theorem sampleKernelJet_smooth {n : ℕ} (hn : n ≤ 4) :
    ContDiffOn ℝ ∞ (sampleKernelJet (L := L) hn) (symbolDomain L) := by
  unfold sampleKernelJet
  let base := ContinuousLinearMap.compLeftContinuous ℝ (AddCircle L) (pointRead hn)
  let A := (ContinuousMap.fst : C(Field.OffsetSpace L, AddCircle L)).compCLM ℝ (CurvePointJet n)
  let B := (shiftedPoint L).compCLM ℝ (CurvePointJet n)
  let C := gatherContinuous (sampleChordRow (L := L) hn)
  let D : ℝ →L[ℝ] C(Field.OffsetSpace L, ℝ) := ContinuousLinearMap.const ℝ _
  apply smoothOn_pairContinuous
  · apply smoothOn_pairContinuous
    · exact (A.contDiff.comp base.contDiff).contDiffOn
    · exact (B.contDiff.comp base.contDiff).contDiffOn
  · apply smoothOn_pairContinuous C.contDiff.contDiffOn
    apply smoothOn_pairContinuous (D.contDiff.comp_contDiffOn symbolSpeed_smooth)
    exact smoothOn_pairContinuous (D.contDiff.comp (symbolConnection (L := L)).contDiff).contDiffOn contDiffOn_const

theorem symbolSpeed_pos {u : C(AddCircle L, SymbolJet)} (hu : u ∈ symbolDomain L) : 0 < symbolSpeed u := by
  let f := superposition {x : ℝ³ | x ≠ 0} (norm : ℝ³ → ℝ)
    (ContinuousLinearMap.compLeftContinuous ℝ (AddCircle L) (symbolRow 0) u)
  have hf (x : AddCircle L) : f x = ‖symbolRow 0 (u x)‖ :=
    superposition_apply continuous_norm.continuousOn (fun x => symbolRow_zero_ne_zero hu x) x
  have hL : 0 < L := Fact.out
  change 0 < ChartPrimitive.mean f
  rw [ChartPrimitive.mean_apply, circleMean]
  refine mul_pos (inv_pos.mpr hL) (intervalIntegral.integral_pos hL ?_ ?_ ?_)
  · exact (f.continuous.comp (AddCircle.continuous_mk' L)).continuousOn
  · intro s _
    rw [hf]
    exact norm_nonneg _
  · exact ⟨0, ⟨le_rfl, hL.le⟩, by rw [hf]; exact norm_pos_iff.mpr (symbolRow_zero_ne_zero hu _)⟩

theorem sampleKernelJet_mem_domain {n : ℕ} (hn : n ≤ 4) {u : C(AddCircle L, SymbolJet)}
    (hu : u ∈ symbolDomain L) (p : Field.OffsetSpace L) : sampleKernelJet hn u p ∈ kernelJetDomain n := by
  rw [sampleKernelJet_apply]
  refine ⟨symbolSpeed_pos hu, ?_⟩
  change sampleChordRow hn (0, 0) u p ≠ 0
  rw [sampleChordRow_apply]
  simp only [Fin.val_zero, add_zero, zero_le, dite_eq_left, pow_zero, one_smul]
  exact hu p.1 p.2.val p.2.property

theorem symbolSpeed_translate {u : C(AddCircle L, SymbolJet)} (hu : u ∈ symbolDomain L) (a : ℝ) :
    symbolSpeed (translateCircle a u) = symbolSpeed u := by
  unfold symbolSpeed
  have hr : superposition {x : ℝ³ | x ≠ 0} (norm : ℝ³ → ℝ)
      (ContinuousLinearMap.compLeftContinuous ℝ (AddCircle L) (symbolRow 0) (translateCircle a u)) =
      translateCircle a (superposition {x : ℝ³ | x ≠ 0} (norm : ℝ³ → ℝ)
        (ContinuousLinearMap.compLeftContinuous ℝ (AddCircle L) (symbolRow 0) u)) := by
    ext x : 1
    rw [translateCircle_apply, superposition_apply continuous_norm.continuousOn,
      superposition_apply continuous_norm.continuousOn]
    · rfl
    · exact symbolRow_zero_ne_zero hu
    · exact symbolRow_zero_ne_zero (translate_mem_symbolDomain a hu)
  rw [hr, ChartPrimitive.mean_translateCircle]

theorem symbolConnection_translate (u : C(AddCircle L, SymbolJet)) (a : ℝ) :
    symbolConnection (translateCircle a u) = symbolConnection u := by
  let A := ContinuousLinearMap.compLeftContinuous ℝ (AddCircle L) (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 7 × Fin 3)) ℝ)
  change ChartPrimitive.mean (A (translateCircle a u)) = ChartPrimitive.mean (A u)
  change ChartPrimitive.mean (translateCircle a (A u)) = ChartPrimitive.mean (A u)
  exact ChartPrimitive.mean_translateCircle _ a

theorem sampleKernelJet_translate {n : ℕ} (hn : n ≤ 4) {u : C(AddCircle L, SymbolJet)}
    (hu : u ∈ symbolDomain L) (a : ℝ) (p : Field.OffsetSpace L) :
    sampleKernelJet hn (translateCircle a u) p = sampleKernelJet hn u (p.1 + (a : AddCircle L), p.2) := by
  simp only [sampleKernelJet_apply, symbolSpeed_translate hu, symbolConnection_translate, translateCircle_apply,
    add_right_comm p.1 _ (a : AddCircle L)]
  congr 2
  funext j
  simp only [sampleChordRow_apply, translateCircle_apply, add_right_comm p.1 _ (a : AddCircle L)]

private theorem symbolRow_jet {j : Fin 7} (hj : (j : ℕ) < 6) (a : ℝ) (Γ e₁ : ℝ → ℝ³) (s : ℝ) :
    symbolRow j (symbolJet a Γ e₁ s) = iteratedDeriv ((j : ℕ) + 1) Γ s := by
  apply WithLp.ofLp_injective
  funext i
  change (if (j : ℕ) < 6 then iteratedDeriv ((j : ℕ) + 1) Γ s i else e₁ s i) = _
  rw [ite_eq_left hj]

private theorem pointRead_jet {n : ℕ} (hn : n ≤ 4) (a : ℝ) (Γ e₁ : ℝ → ℝ³) (s : ℝ) :
    pointRead hn (symbolJet a Γ e₁ s) = actualPointJet n Γ e₁ s := by
  apply Prod.ext
  · funext j
    change symbolRow (Fin.castLE _ j) (symbolJet a Γ e₁ s) = iteratedDeriv ((j : ℕ) + 1) Γ s
    exact symbolRow_jet (by have := j.isLt; simpa only [Fin.val_castLE] using (show (j : ℕ) < 6 by omega)) a Γ e₁ s
  · apply WithLp.ofLp_injective
    funext i
    change (if (6 : ℕ) < 6 then iteratedDeriv 7 Γ s i else e₁ s i) = _
    rw [ite_eq_right (by decide : ¬ (6 : ℕ) < 6)]
    rfl

theorem sampleKernelJet_actual {n : ℕ} (hn : n ≤ 4) {lam a : ℝ} {Γ e₁ e₂ : ℝ → ℝ³}
    (F : IsFramedLoop L lam a Γ e₁ e₂)
    (hne : ∀ s h, h ∈ Field.HalfPeriod L → dividedDiff Γ s h ≠ 0) (s : ℝ) (h : Field.HalfPeriod L) :
    sampleKernelJet hn (toCircle L (symbolJet a Γ e₁)) ((s : AddCircle L), h) =
      actualKernelJet n lam a Γ e₁ s h.val := by
  have hs := symbolJet_smooth_periodic F
  simp only [sampleKernelJet_apply, actualKernelJet, symbolSpeed_jet F hne, symbolConnection_jet F,
    ← AddCircle.coe_add, toCircle_apply hs.smooth.continuous hs.periodic, pointRead_jet]
  congr 2
  funext j
  rw [sampleChordRow_apply, actualChordJet]
  by_cases hj : (j.1 : ℕ) + j.2 ≤ n
  · simp only [dite_eq_left hj, ite_eq_left hj, ← AddCircle.coe_add, toCircle_apply hs.smooth.continuous hs.periodic,
      Field.average]
    apply intervalIntegral.integral_congr
    intro r _
    dsimp only
    rw [symbolRow_jet (j := ⟨(j.1 : ℕ) + j.2, by omega⟩) (by change (j.1 : ℕ) + j.2 < 6; omega)]
  · simp only [dite_eq_right hj, ite_eq_right hj]

end GPFilament.NormalKernel
