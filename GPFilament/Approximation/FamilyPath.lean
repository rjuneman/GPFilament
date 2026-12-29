/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.FamilyPathEval
public import GPFilament.Approximation.FamilyPathPack

/-! # Jointly smooth periodic forcings and initial graphs as graded data -/

@[expose] public noncomputable section

open Set Function ContinuousLinearMap
open scoped ContDiff

namespace GPFilament.SeedCurve

open CurveMap CurveStep PhaseKernel ModulationTime

local notation "State" => CurveStep.State

private def traceMap {L T : ℝ} (hT : 0 < T) : graphSpace L T →ₗ[ℝ] initialSpace L :=
  (LinearMap.snd ℝ _ _).comp (linearData hT)

/-- A11: the converse for data. Jointly smooth families `F` of forcings and `g` of initial graphs, with bounds of every order, give a family of data that is smooth in the parameter in every grade.
A bound of finitely many joint derivatives bounds the derivatives in the parameter. -/
theorem data_family_smooth {L T : ℝ} [Fact (0 < L)] (hT : 0 < T) : ∃ (l : ℕ → ℕ → ℕ) (C : ℕ → ℕ → ℝ), (∀ n k, 0 ≤ C n k) ∧
    ∀ {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {V : Set P} {F : ℝ → ℝ × P → State} {g : ℝ → P → State}, IsOpen V → Convex ℝ V →
      (∀ p ∈ V, PeriodicState L T fun s t ↦ F s (t, p)) → (∀ p ∈ V, Periodic (g · p) L ∧ ∀ s, (g s p).2 = (g 0 p).2) →
      (∀ n, ∃ B, IsBoundedFamily n (fun _ ↦ B) (Icc 0 T ×ˢ V) F ∧ IsBoundedFamily n (fun _ ↦ B) V g) →
        ∃ (d : P → graphSpace L T × initialSpace L) (J : NashMoser.JetSeq P (graphSpace L T × initialSpace L)),
          (∀ p ∈ V, ∀ s, (∀ t ∈ Icc 0 T, state (d p).1 s t = F s (t, p)) ∧ split (((d p).2 : ℝ → StateValue) s) = g s p) ∧
          ∀ {M : ℕ → Seminorm ℝ (graphSpace L T × initialSpace L)}, IsDataSeminorm Fact.out hT M → NashMoser.GradeJetOn M V d J ∧
            ∀ n k B, 0 ≤ B → IsBoundedFamily (l n k) (fun _ ↦ B) (Icc 0 T ×ˢ V) F → IsBoundedFamily (l n k) (fun _ ↦ B) V g → NashMoser.JetBudget M V J n k (C n k * B) := by
  obtain ⟨A,hA,hPack⟩ := pack_family (L := L) hT
  let R (n : ℕ) := √(order n + 1 : ℝ)
  let C (n k : ℕ) := (1+R n)*A n
  refine ⟨fun n k ↦ 40+20*n+k,C,fun n _ ↦ mul_nonneg (by positivity [R]) (hA n),?_⟩
  intro P _ _ V F g hV hv hFper hgper h
  let E := (ℝ × ℝ) × P
  let S : Set E := Slab T ×ˢ V
  let PF : E →L[ℝ] (ℝ × (ℝ × P)) :=
    ((fst ℝ ℝ ℝ).comp (fst ℝ (ℝ × ℝ) P)).prod
      (((snd ℝ ℝ ℝ).comp (fst ℝ (ℝ × ℝ) P)).prod (snd ℝ (ℝ × ℝ) P))
  let Pg : E →L[ℝ] (ℝ × P) :=
    ((fst ℝ ℝ ℝ).comp (fst ℝ (ℝ × ℝ) P)).prod (snd ℝ (ℝ × ℝ) P)
  have hpF : MapsTo PF S (univ ×ˢ (Icc 0 T ×ˢ V)) :=
    fun x hx ↦ ⟨mem_univ _,hx.1.2,hx.2⟩
  have hpg : MapsTo Pg S (univ ×ˢ V) := fun x hx ↦ ⟨mem_univ _, hx.2⟩
  have hnF : ‖PF‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
    change ‖(x.1.1,x.1.2,x.2)‖ ≤ 1*‖x‖
    change max ‖x.1.1‖ (max ‖x.1.2‖ ‖x.2‖) ≤ 1 * max (max ‖x.1.1‖ ‖x.1.2‖) ‖x.2‖
    rw [one_mul, max_assoc]
  have hng : ‖Pg‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
    change ‖(x.1.1,x.2)‖ ≤ 1*‖x‖
    change max ‖x.1.1‖ ‖x.2‖ ≤ 1 * max (max ‖x.1.1‖ ‖x.1.2‖) ‖x.2‖
    rw [one_mul]
    exact max_le_max (le_max_left _ _) le_rfl
  have hV' := hV.uniqueDiffOn (𝕜 := ℝ)
  have hS : UniqueDiffOn ℝ S := (unique hT).prod hV'
  have huF : UniqueDiffOn ℝ ((univ : Set ℝ) ×ˢ (Icc 0 T ×ˢ V)) :=
    uniqueDiffOn_univ.prod ((uniqueDiffOn_Icc hT).prod hV')
  have hug : UniqueDiffOn ℝ ((univ : Set ℝ) ×ˢ V) := uniqueDiffOn_univ.prod hV'
  let f := uncurry F ∘ PF
  let g₁ := uncurry g ∘ Pg
  have bounds {m : ℕ} {B : ℝ} (hB : 0 ≤ B)
      (hF : IsBoundedFamily m (fun _ ↦ B) (Icc 0 T ×ˢ V) F)
      (hg : IsBoundedFamily m (fun _ ↦ B) V g) : JetBound m S f B ∧ JetBound m S g₁ B :=
    ⟨(⟨hB,hF.smooth,hF.bound⟩ : JetBound m _ (uncurry F) B).affine
      PF.toContinuousAffineMap huF hS hpF hnF,
     (⟨hB,hg.smooth,hg.bound⟩ : JetBound m _ (uncurry g) B).affine
      Pg.toContinuousAffineMap hug hS hpg hng⟩
  have bounds_all (m : ℕ) : ∃ B ≥ 0, JetBound m S f B ∧ JetBound m S g₁ B := by
    obtain ⟨B,hF,hg⟩ := h m
    let B₀ := max 0 B
    refine ⟨B₀,le_max_left _ _,bounds (le_max_left _ _) ?_ ?_⟩
    · exact ⟨hF.smooth,fun j hj x hx ↦ (hF.bound j hj x hx).trans (le_max_right _ _)⟩
    · exact ⟨hg.smooth,fun j hj x hx ↦ (hg.bound j hj x hx).trans (le_max_right _ _)⟩
  obtain ⟨_,_,hFs,hgs⟩ := bounds_all 0
  obtain ⟨JF,hJF,JFbound,JFrem⟩ := hPack hV hv hFper hFs.smooth
  obtain ⟨JG,hJG,JGbound,JGrem⟩ := hPack hV hv (fun p hp _ _ ↦ hgper p hp) hgs.smooth
  let J : NashMoser.JetSeq P (graphSpace L T × initialSpace L) :=
    fun j p ↦ (JF j p).prod ((traceMap hT).compMultilinearMap (JG j p))
  let d (p : P) := J 0 p ![]
  have decl (j : ℕ) (p : P) (v : Fin j → P) :
      J j p v = (JF j p v, (traceMap hT) (JG j p v)) := rfl
  have hcoeff {M : ℕ → Seminorm ℝ (graphSpace L T × initialSpace L)} (hM : IsDataSeminorm Fact.out hT M)
      (n : ℕ) (u w : graphSpace L T) :
      M n (u, traceMap hT w) ≤ graphSeminorm Fact.out hT n u + R n * graphSeminorm Fact.out hT n w := by
    rw [hM]
    exact add_le_add_right (initialTrace_bound Fact.out hT n w) _
  have hbound {M : ℕ → Seminorm ℝ (graphSpace L T × initialSpace L)} (hM : IsDataSeminorm Fact.out hT M)
      (n j : ℕ) {B : ℝ} (hF : JetBound (40+20*n+j) S f B)
      (hg : JetBound (40+20*n+j) S g₁ B) {p : P} (hp : p ∈ V) (v : Fin j → P) :
      M n (J j p v) ≤ C n j*B*∏ i, ‖v i‖ := by
    rw [decl]
    refine (hcoeff hM n _ _).trans ((add_le_add (JFbound n j B hF p hp v)
      (mul_le_mul_of_nonneg_left (JGbound n j B hg p hp v) (Real.sqrt_nonneg _))).trans_eq ?_)
    dsimp [C,R]
    ring
  refine ⟨d,J,?_,?_⟩
  · intro p hp s
    refine ⟨fun t ht ↦ hJF p hp s t ht,?_⟩
    change state (JG 0 p ![]) s 0 = g s p
    exact hJG p hp s 0 ⟨le_rfl,hT.le⟩
  · intro M hM
    refine ⟨⟨fun _ _ ↦ rfl,?_⟩,?_⟩
    · intro n j p hp
      obtain ⟨B,hB,hF,hg⟩ := bounds_all (40+20*n+(j+2))
      have hR : 0 ≤ R n := Real.sqrt_nonneg _
      have hC : 0 ≤ C n j := mul_nonneg (by linarith) (hA n)
      let Q := C n j * (2:ℝ)^(40+20*n) * B
      have hQ : 0 ≤ Q := by positivity
      refine ⟨⟨C n j*B,mul_nonneg hC hB, fun v ↦
        hbound hM n j (hF.of_le_order (by omega)) (hg.of_le_order (by omega)) hp v⟩,?_⟩
      intro e he
      refine ⟨e/(1+Q),div_pos he (by positivity),?_⟩
      intro h' hsmall hh v
      let Δ (K : NashMoser.JetSeq P (graphSpace L T)) :=
        K j (p+h') v - K j p v - K (j+1) p (Fin.cons h' v)
      have hd : J j (p+h') v - J j p v - J (j+1) p (Fin.cons h' v) =
          (Δ JF, traceMap hT (Δ JG)) := by
        simp only [decl,Prod.mk_sub_mk,Δ]
        congr 1
      rw [hd]
      refine (hcoeff hM n _ _).trans ((add_le_add (JFrem n j B hF p hp h' hh v)
        (mul_le_mul_of_nonneg_left (JGrem n j B hg p hp h' hh v) hR)).trans ?_)
      have hsize : Q*‖h'‖ ≤ e := by
        have hs := (lt_div_iff₀ (by positivity : 0 < 1+Q)).mp hsmall
        nlinarith [norm_nonneg h']
      calc
        _ = (Q*‖h'‖)*‖h'‖*∏ i, ‖v i‖ := by dsimp [Q,C]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hsize (norm_nonneg _)) (by positivity)
    · intro n k B hB hF hg i hi j hj p hp v
      obtain ⟨hf,hg'⟩ := bounds hB hF hg
      have hmono (y : graphSpace L T × initialSpace L) : M i y ≤ M n y := by
        have hEq (r : ℕ) : M r y = dataSeminorm Fact.out hT r y :=
          (hM r y).trans (dataSeminorm_spec Fact.out hT r y).symm
        rw [hEq i, hEq n]
        exact (data_graded Fact.out hT).mono hi y
      have hj' : 40 + 20*n + j ≤ 40 + 20*n + k := Nat.add_le_add_left hj _
      exact (hmono _).trans (hbound hM n j (hf.of_le_order hj')
        (hg'.of_le_order hj') hp v)

end GPFilament.SeedCurve
