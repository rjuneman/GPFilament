/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.FamilySolveParameter
public import GPFilament.Curve.SmoothFamily

/-! # A canonical small solution for each forcing and initial graph in a family -/

@[expose] public noncomputable section

open Set Function
open scoped ContDiff Matrix

namespace GPFilament.SeedCurve

open CurveMap CurveStep PhaseKernel ModulationTime MotionFamily

local notation "State" => CurveStep.State
local notation:74 v:74 " ×ₑ " v':75 => WithLp.toLp 2 (WithLp.ofLp v ⨯₃ WithLp.ofLp v')

/-- A solution of the curve equation in a slow chart with the initial graph `g` and the forcing `F`. For `g = 0` this is `SolvedState`. -/
structure SolvedStateFrom {L : ℝ} [Fact (0 < L)] (T δ c : ℝ) (𝔾 : C(AddCircle L, StateJet × BackgroundJet) → C(AddCircle L, State)) (b : ℝ → Background) (g : ℝ → State) (u F : ℝ → ℝ → State) : Prop where
  shape : SmoothState L T u
  initial : ∀ s, u s 0 = g s
  defect : ∀ h lam s, ∀ t ∈ Icc 0 T, chartDefect L 1 δ c T 𝔾 b u h lam 0 s t = F s t

structure InitialFamily {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (L T a : ℝ) (V : Set P) (g : ℝ → P → State) : Prop where
  periodic : ∀ p ∈ V, Periodic (g · p) L ∧ ∀ s, (g s p).2 = (g 0 p).2
  bounded : ∀ n, ∃ B, IsBoundedFamily n (fun _ ↦ B) V g
  small : ∀ p ∈ V, JetBound 520 (Slab T) (fun x : ℝ × ℝ ↦ g x.1 p) a

structure ForcingFamily {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (L T a : ℝ) (V : Set P) (F : ℝ → ℝ × P → State) : Prop where
  periodic : ∀ p ∈ V, PeriodicState L T fun s t ↦ F s (t,p)
  bounded : ∀ n, ∃ B, IsBoundedFamily n (fun _ ↦ B) (Icc 0 T ×ˢ V) F
  small : ∀ p ∈ V, JetBound 520 (Slab T) (uncurry fun s t ↦ F s (t,p)) a

variable {L T δ c : ℝ} [Fact (0 < L)]
  {𝔾 : C(AddCircle L, StateJet × BackgroundJet) → C(AddCircle L, State)} {b : ℝ → Background}

/-- A solver on jointly smooth families with low slices, unique pointwise in its small ball. -/
theorem family_solution_operator {R ρ ρ₁ 𝔞 c₀ : ℝ} (hT : 0 < T)
    {U : Set C(AddCircle L, StateJet × BackgroundJet)} (h𝔾 : IsFieldMap L R ρ ρ₁ U 𝔾)
    (hb : ∀ δ ∈ Icc (0 : ℝ) 1, ∀ c, |c| ≤ c₀ → IsBackgroundPath L T R 𝔞 δ c b)
    (hflow : ∀ t ∈ Icc 0 T, ∀ s, (b t).c' s = deriv (b t).c s ×ₑ deriv (deriv (b t).c) s) :
    ∃ d > 0, ∃ a > 0, ∃ (l : ℕ → ℕ) (H : ℕ → ℝ → ℝ) (K : ℕ → ℝ),
      (∀ n B, 0 ≤ H n B) ∧ (∀ n, 0 ≤ K n) ∧
      ∀ {δ c : ℝ}, 0 < δ → δ ≤ d → |c| ≤ c₀ →
        ∃ (Z : (graphSpace L T × initialSpace L) → graphSpace L T),
          (∀ n, JetBound n (Slab T) (uncurry (state (Z 0))) (K n * δ)) ∧
          ∀ {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {V : Set P}
            {F : ℝ → ℝ × P → State} {g : ℝ → P → State},
            IsOpen V → Convex ℝ V → ForcingFamily L T a V F → InitialFamily L T a V g →
            ∃ (D : P → graphSpace L T × initialSpace L),
              (∀ p ∈ V, ∀ s, (∀ t ∈ Icc 0 T, state (D p).1 s t = F s (t,p)) ∧
                split (((D p).2 : ℝ → StateValue) s) = g s p) ∧
              (∀ p ∈ V, SolvedStateFrom T δ c 𝔾 b (g · p) (state (Z (D p))) (fun s t ↦ F s (t,p))) ∧
              (∀ n, ∃ B, IsBoundedFamily n (fun _ ↦ B) (Icc 0 T ×ˢ V)
                (fun s q ↦ state (Z (D q.2)) s q.1)) ∧
              ∀ n B, 0 ≤ B → IsBoundedFamily (l n) (fun _ ↦ B) (Icc 0 T ×ˢ V) F →
                IsBoundedFamily (l n) (fun _ ↦ B) V g →
                IsBoundedFamily n (fun _ ↦ H n B) (Icc 0 T ×ˢ V)
                  (fun s q ↦ state (Z (D q.2)) s q.1) := by
  obtain ⟨M,hM,r,_,η,_,hηr,κ,hκ,d,hd,C,ls,β,hsolve⟩ := forced_family_smooth hT h𝔾 hb hflow
  obtain ⟨lf,Cf,hCf,hstate⟩ := state_family_smooth (L := L) hT
  obtain ⟨ld,Cd,hCd,hdata⟩ := data_family_smooth (L := L) hT
  obtain ⟨J,hJ,hLow⟩ := family_data_low (L := L) hT
  obtain ⟨A,hA,hJet⟩ := state_jet_bound (L := L) hT
  let a := κ / J
  let l (n : ℕ) := ld (ls (lf n) n) n
  let H (n : ℕ) (B : ℝ) := Cf n * max 0 (β (lf n) n (Cd (ls (lf n) n) n * B))
  let K (n : ℕ) := A n * max 0 (C n)
  refine ⟨d,hd,a,div_pos hκ hJ,l,H,K,fun n B ↦ mul_nonneg (hCf n) (le_max_left _ _),
    fun n ↦ mul_nonneg (hA n) (le_max_left _ _),?_⟩
  intro δ c hδ hδd hc
  obtain ⟨Φ,_,hΦ,_,_,hOne,_,hMany⟩ := hsolve hδ hδd hc
  let Z (D : graphSpace L T × initialSpace L) : graphSpace L T :=
    if h : M 24 D ≤ κ then (hOne D h).choose else 0
  have hZ {D : graphSpace L T × initialSpace L} (hD : M 24 D ≤ κ) :
      Φ (Z D) = D ∧ graphSeminorm Fact.out hT 2 (Z D) ≤ η ∧
      (∀ z', graphSeminorm Fact.out hT 2 z' ≤ η → Φ z' = D → z' = Z D) ∧
      ∀ n, graphSeminorm Fact.out hT n (Z D) ≤ C n * (δ + M (n+12) D) := by
    unfold Z
    rw [dite_eq_left hD]
    exact (hOne D hD).choose_spec
  have hMzero (k : ℕ) : M k (0 : graphSpace L T × initialSpace L) = 0 := map_zero (M k)
  refine ⟨Z,?_,?_⟩
  · intro n
    have h := (hZ (D := 0) (by rw [hMzero]; exact hκ.le)).2.2.2 n
    rw [hMzero,add_zero] at h
    apply (hJet n (Z 0)).mono
    calc
      _ ≤ A n * (C n * δ) := mul_le_mul_of_nonneg_left h (hA n)
      _ ≤ A n * (max 0 (C n) * δ) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_max_right _ _) hδ.le) (hA n)
      _ = K n * δ := by rw [← mul_assoc]
  intro P _ _ V F g hV hv hF hg
  have both (n : ℕ) : ∃ B ≥ 0, IsBoundedFamily n (fun _ ↦ B) (Icc 0 T ×ˢ V) F ∧
      IsBoundedFamily n (fun _ ↦ B) V g := by
    obtain ⟨x,hx⟩ := hF.bounded n
    obtain ⟨y,hy⟩ := hg.bounded n
    let B := max 0 (max x y)
    exact ⟨B,le_max_left _ _,familyBound_mono hx le_rfl ((le_max_left _ _).trans (le_max_right _ _)),
      familyBound_mono hy le_rfl ((le_max_right _ _).trans (le_max_right _ _))⟩
  obtain ⟨D,Jd,hEq,hDJ⟩ := hdata hV hv hF.periodic hg.periodic (fun n ↦ by
    obtain ⟨B,_,hF,hg⟩ := both n
    exact ⟨B,hF,hg⟩)
  obtain ⟨hDJ,hBudget⟩ := hDJ hM
  have hSmall (p : P) (hp : p ∈ V) : M 24 (D p) ≤ κ :=
    (hLow hM (fun s t ht ↦ (hEq p hp s).1 t ht) (fun s ↦ (hEq p hp s).2)
      (fun _ _ ↦ hg.periodic p hp) (hF.small p hp) (hg.small p hp)).trans_eq
      (mul_div_cancel₀ κ hJ.ne')
  obtain ⟨z,Jz,hz,hzJ,_,hzBudget⟩ := hMany hV hSmall hDJ
  have hzZ (p : P) (hp : p ∈ V) : z p = Z (D p) :=
    (hZ (hSmall p hp)).2.2.1 _ (hz p hp).2 (hz p hp).1
  obtain ⟨_,hBnd⟩ := hstate hV hv hzJ
  have bnd (n : ℕ) (B : ℝ) (hB : 0 ≤ B)
      (hF : IsBoundedFamily (l n) (fun _ ↦ B) (Icc 0 T ×ˢ V) F)
      (hg : IsBoundedFamily (l n) (fun _ ↦ B) V g) :
      IsBoundedFamily n (fun _ ↦ H n B) (Icc 0 T ×ˢ V) (fun s q ↦ state (Z (D q.2)) s q.1) := by
    have h := hzBudget (lf n) n _ (hBudget _ n B hB hF hg)
    have h' : NashMoser.JetBudget (graphSeminorm Fact.out hT) V Jz (lf n) n
        (max 0 (β (lf n) n (Cd (ls (lf n) n) n * B))) := by
      intro i hi j hj p hp v
      exact (h i hi j hj p hp v).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
    exact familyBound_congr (hBnd n _ (le_max_left _ _) h')
      (fun s q hq ↦ by rw [hzZ q.2 hq.2])
  refine ⟨D,hEq,?_,fun n ↦ ?_,bnd⟩
  · intro p hp
    obtain ⟨hΦZ,hZη,_,_⟩ := hZ (hSmall p hp)
    have hZr : graphSeminorm Fact.out hT 0 (Z (D p)) ≤ r :=
      (((graph_graded Fact.out hT).mono (by decide : 0 ≤ (2:ℕ)) _).trans hZη).trans hηr
    refine ⟨state_smooth _,fun s ↦ ?_,fun h lam s t ht ↦ ?_⟩
    · have h := (hΦ _ hZr).1 s
      rw [hΦZ] at h
      exact (congrArg split h).symm.trans (hEq p hp s).2
    · rw [chartDefect_slow_eq hΦ hZr h lam s ht,hΦZ]
      exact (hEq p hp s).1 t ht
  · obtain ⟨B,hB,hF,hg⟩ := both (l n)
    exact ⟨H n B,bnd n B hB hF hg⟩

end GPFilament.SeedCurve
