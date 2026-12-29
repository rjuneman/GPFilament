/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Curve.FieldData
public import GPFilament.Curve.PathData
public import GPFilament.Phase.Kernel
import GPFilament.Approximation.MotionFamilyRegularity
import GPFilament.Approximation.MotionFamilyUniform

/-! # The linearised curve increment for families -/

@[expose] public noncomputable section

open Set Function Metric
open scoped ContDiff Topology

set_option maxSynthPendingDepth 8
set_option synthInstance.maxHeartbeats 160000

namespace GPFilament

open CurveMap MotionFamily PhaseKernel

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

set_option maxHeartbeats 2400000 in
/-- A4: for a family of slow curves `u` and a family of forcings `f` with bounded derivatives in the fast time `μ t`, the curve equation linearised at `u` has a family of
solutions `g` with `g = 0` at time zero. It is smooth in all variables; `g` and `∂_t g` have derivatives in the fast time and in the parameters of the size of `f`. The
constants depend neither on `δ` nor on `μ`. -/
theorem curve_increment {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {L T R ρ ρ₁ 𝔞 c₀ : ℝ} [Fact (0 < L)] (hT : 0 < T)
    {U : Set C(AddCircle L, StateJet × BackgroundJet)} {𝔾 : C(AddCircle L, StateJet × BackgroundJet) → C(AddCircle L, ℝ² × ℝ)} (h𝔾 : IsFieldMap L R ρ ρ₁ U 𝔾)
    {b : ℝ → Background} (hb : ∀ δ ∈ Icc (0 : ℝ) 1, ∀ 𝔠, |𝔠| ≤ c₀ → IsBackgroundPath L T R 𝔞 δ 𝔠 b) :
    ∃ r > 0, ∃ δ₀ > 0, ∀ m : ℕ, ∃ m' : ℕ, ∀ N : ℝ, ∃ C : ℝ, ∀ {δ 𝔠 μ A : ℝ} {K : Set P} {u f : ℝ → ℝ × P → ℝ² × ℝ},
      0 < δ → δ ≤ δ₀ → |𝔠| ≤ c₀ → 1 ≤ μ → 0 ≤ A → Convex ℝ K → UniqueDiffOn ℝ K →
      (∀ h ∈ ({u, f} : Set (ℝ → ℝ × P → ℝ² × ℝ)), ∀ v ∈ Icc 0 T ×ˢ K, Periodic (h · v) L ∧ ∀ s, (h s v).2 = (h 0 v).2) →
      (∀ q ∈ K, IsBoundedFamily 60 (fun _ ↦ r) (Icc 0 T) fun s t ↦ u s (t, q)) → IsBoundedFamily m' (fun _ ↦ N) (Icc 0 T ×ˢ K) u →
      IsBoundedFamily m' (fun _ ↦ A) (Icc 0 (μ * T) ×ˢ K) (fun s v ↦ f s (v.1 / μ, v.2)) →
      ∃ g : ℝ → ℝ × P → ℝ² × ℝ, ContDiffOn ℝ ∞ (uncurry g) (univ ×ˢ (Icc 0 T ×ˢ K)) ∧
        (∀ v ∈ Icc 0 T ×ˢ K, Periodic (g · v) L ∧ ∀ s, (g s v).2 = (g 0 v).2) ∧ (∀ s, ∀ q ∈ K, g s (0, q) = 0) ∧
        (∀ v ∈ Icc 0 T ×ˢ K, ∀ s, derivWithin (fun t ↦ g s (t, v.2)) (Icc 0 T) v.1 =
          fderiv ℝ 𝔾 (toCircle L fun s ↦ (stateJet (fun s ↦ (u s v).1) (u 0 v).2 s, backgroundJet (b v.1) δ 𝔠 s))
            (toCircle L fun s ↦ (stateJet (fun s ↦ (g s v).1) (g 0 v).2 s, 0)) (s : AddCircle L) + f s v) ∧
        IsBoundedFamily m (fun _ ↦ C * A) (Icc 0 (μ * T) ×ˢ K) (fun s v ↦ g s (v.1 / μ, v.2)) ∧
        IsBoundedFamily m (fun _ ↦ C * A) (Icc 0 (μ * T) ×ˢ K) (fun s v ↦ derivWithin (fun t ↦ g s (t, v.2)) (Icc 0 T) (v.1 / μ)) := by
  classical
  by_cases hc₀ : 0 ≤ c₀
  swap
  · exact ⟨1,by norm_num,1,by norm_num,fun m ↦ ⟨m,fun _ ↦ ⟨0,fun _ _ h𝔠 ↦
      (hc₀ ((abs_nonneg _).trans h𝔠)).elim⟩⟩⟩
  have hL : 0 < L := Fact.out
  obtain ⟨rC,hrC,hrC₁,hSmall⟩ := CurveMap.graph_small (L := L) hL hT h𝔾.pos.1
  let S : Setup (L := L) hT := ⟨R,ρ,ρ₁,𝔞,c₀,U,𝔾,h𝔾,b,hb,hc₀,rC,hrC,hrC₁,hSmall⟩
  obtain ⟨rI,hrI,dI,hdI,_,hInv⟩ := linear_curve_inverse hT h𝔾 hb
  obtain ⟨rS,hrS,dS,hdS,hSp⟩ := linear_curve_spatial hT h𝔾 hb
  obtain ⟨Cs,hCs,hSup⟩ := circle_bounds_solution (L := L) hT
  choose iF iU hSp' using hSp
  choose cSp hSp'' using hSp'
  choose cA hcA hA using fun n k N ↦ uniform_gain S n k N
  let rt := min rC (min rI rS)
  have hrt : 0 < rt := lt_min hrC (lt_min hrI hrS)
  let d := min 1 (min dI dS)
  have hd : 0 < d := lt_min zero_lt_one (lt_min hdI hdS)
  let C₀ := ((pathIndices 40).card*√L)*‖split.symm.toContinuousLinearMap‖
  let r := rt/(C₀+1)
  have hC₀ : 0 ≤ C₀ := by dsimp [C₀]; positivity
  have hr : 0 < r := div_pos hrt (by positivity)
  have hr' : C₀*r ≤ rt := by
    dsimp only [r]
    rw [← mul_div_assoc,div_le_iff₀ (by positivity : 0 < C₀+1)]
    nlinarith
  let sLoss (i : ℕ) := iF (i+1)
  let req (m : ℕ) := inverseReach gainLoss sLoss m (gainLoss m (m+2))
  let top (m : ℕ) := inverseLoss gainLoss sLoss m (gainLoss m (m+2))
  let dataOrders (m : ℕ) := Finset.range (req m+1)
  let baseOrder (i : ℕ) := 40+20*iU (i+1)
  let index (m : ℕ) := max (m+top m) (max (m+m+2)
    ((dataOrders m).sup (fun i ↦ max (baseOrder i) (gainLoss m i))))
  let baseN (i : ℕ) (N : ℝ) :=
    ((pathIndices (baseOrder i)).card*√L)*‖split.symm.toContinuousLinearMap‖*N
  let sConst (N : ℝ) (i : ℕ) :=
    (2:ℝ)^i*Cs*max (cSp (i+1) (baseN i N)) 0*(√(iF (i+1)+1 : ℝ)*√L)
  let aConst (N : ℝ) (n i : ℕ) := cA n i N
  let bound (m : ℕ) (N : ℝ) :=
    jointConstant m (aConst N m (m+2))
      (inverseBound gainLoss (aConst N) sLoss (sConst N) m (gainLoss m (m+2))) *
      ‖split.symm.toContinuousLinearMap‖
  have finite (m : ℕ) (N B : ℝ) {K : Set P} {δ 𝔠 μ : ℝ} (hδ : 0 < δ) (hdδ : δ ≤ d) (h𝔠 : |𝔠| ≤ c₀)
      (hμ : 1 ≤ μ) (hc : Convex ℝ K) (hu : UniqueDiffOn ℝ K)
      (u f : ℝ → ℝ × P → Value) (z w : P → graphSpace L T)
      (Sol : P → graphSpace L T →ₗ[ℝ] graphSpace L T)
      (hz : ∀ q ∈ K, graphSeminorm hL hT 0 (z q) ≤ rt)
      (hU : JetBound (index m) (familyDomain T 1 K) (uncurry u) N)
      (hF : JetBound (index m) (familyDomain T μ K) (fun x ↦ f x.1 (x.2.1/μ,x.2.2)) B)
      (hPu : ∀ v ∈ Icc 0 T ×ˢ K, Periodic (u · v) L ∧ ∀ s, (u s v).2 = (u 0 v).2)
      (heU : ∀ x ∈ familyDomain T 1 K, split (fastMixed 1 0 0 (z x.2.2) (x.1,x.2.1)) = u x.1 x.2)
      (heF : ∀ x ∈ familyDomain T μ K, fastMixed μ 0 0 (w x.2.2) (x.1,x.2.1) =
        split.symm (f x.1 (x.2.1/μ,x.2.2)))
      (hSol : ∀ q (hq : q ∈ K), IsSolver (differential hT (gain S
        ⟨hδ.le,hdδ.trans (min_le_left _ _)⟩ h𝔠 ((hz q hq).trans (min_le_left _ _)))) (Sol q)) :
      FiniteBound m (familyDomain T μ K)
        (fun x ↦ split (fastMixed μ 0 0 (Sol x.2.2 (w x.2.2)) (x.1,x.2.1))) (bound m N * B) ∧
      FiniteBound m (familyDomain T μ K)
        (fun x ↦ split (fastMixed μ 0 0 (graphRate hT (Sol x.2.2 (w x.2.2))) (x.1,x.2.1))) (bound m N * B) := by
    have hμ₀ : 0 < μ := zero_lt_one.trans_le hμ
    let J := curveScale (L := L) hT hμ₀
    have hδ₁ : δ ∈ Icc (0:ℝ) 1 := ⟨hδ.le,hdδ.trans (min_le_left _ _)⟩
    have hDS : IsCurveDerivative hT S.G δ 𝔠 rt S.b (S.firstDerivative hδ₁ h𝔠) :=
      fun z w hz ↦ S.derivative_spec hδ₁ h𝔠 z w (hz.trans (min_le_left _ _))
    have hδS : δ ≤ dS := hdδ.trans ((min_le_right _ _).trans (min_le_right _ _))
    let hz' (q : P) (hq : q ∈ K) : graphSeminorm hL hT 0 (z q) ≤ S.r := (hz q hq).trans (min_le_left _ _)
    let A := gainFamily S hδ₁ h𝔠 hz'
    have hOp (q : P) (hq : q ∈ K) : A q = gain S hδ₁ h𝔠 (hz' q hq) := by
      change gainFamily S hδ₁ h𝔠 hz' q = _
      rw [gainFamily,dite_eq_left hq]
    have hs (q : P) (hq : q ∈ K) : IsSolver (differential hT (A q)) (Sol q) := by rw [hOp q hq]; exact hSol q hq
    have ha (n : ℕ) (hn : n ≤ m) (i : ℕ) (hi : i ≤ req m) :
        ∃ D : P → J.E (gainLoss n i) →L[ℝ] J.E i,
          FiniteBound n K D (aConst N n i) ∧ ∀ q ∈ K, J.Extends (A q) (D q) := by
      have hN : gainLoss n i ≤ index m := by
        have h := Finset.le_sup (f := fun i ↦ max (baseOrder i) (gainLoss m i)) (Finset.mem_range.mpr (by omega : i < req m+1))
        exact (by dsimp [gainLoss]; omega : gainLoss n i ≤ gainLoss m i).trans
          ((le_max_right _ _).trans (h.trans ((le_max_right _ _).trans (le_max_right _ _))))
      exact hA n i N hδ₁ h𝔠 hμ hc hu hz' (hU.of_le_order hN) hPu heU
    have hS (i : ℕ) (hi : i ≤ req m) : 0 ≤ sConst N i ∧ ∀ q ∈ K, ∀ v,
        ‖J.jet i (Sol q v)‖ ≤ sConst N i * ‖J.jet (sLoss i) v‖ := by
      have hBase : baseOrder i ≤ index m := by
        have H := Finset.le_sup (f := fun i ↦ max (baseOrder i) (gainLoss m i)) (Finset.mem_range.mpr (by omega : i < req m+1))
        exact (le_max_left _ _).trans (H.trans ((le_max_right _ _).trans (le_max_right _ _)))
      have hZJ : JetBound (baseOrder i) (K ×ˢ slab T 1)
          (fun x ↦ fastMixed 1 0 0 (z x.1) x.2) (‖split.symm.toContinuousLinearMap‖*N) := by
        let O := familyOrder P
        have hmap : MapsTo O (K ×ˢ slab T 1) (familyDomain T 1 K) := fun _ hx ↦ ⟨mem_univ _,hx.2.2,hx.1⟩
        have H := (hU.of_le_order hBase).affine O.toContinuousAffineMap (family_unique hT zero_lt_one hu)
          (hu.prod (slab_unique hT zero_lt_one)) hmap norm_familyOrder_le
        refine (H.clm split.symm.toContinuousLinearMap (hu.prod (slab_unique hT zero_lt_one))).congr ?_
        intro x hx
        have H₀ : split (fastMixed 1 0 0 (z x.1) x.2) = u x.2.1 (x.2.2,x.1) :=
          heU (O x) (hmap hx)
        change fastMixed 1 0 0 (z x.1) x.2 = split.symm (u x.2.1 (x.2.2,x.1))
        exact (split.symm_apply_apply _).symm.trans (congrArg split.symm H₀)
      refine ⟨by dsimp [sConst]; positivity,?_⟩
      intro q hq v
      have hzJ := slice_graphJet hT zero_lt_one hu hZJ hq
      have hzU := ((jetMap_bounds hT zero_lt_one (baseOrder i) (z q)).mono zero_le_one hzJ).graph (n := iU (i+1)) hT
      have hzU' : graphSeminorm hL hT (iU (i+1)) (z q) ≤ baseN i N :=
        hzU.trans_eq (by dsimp [baseN]; ring)
      let A₀ := (√(iF (i+1)+1 : ℝ)*√L)*‖J.jet (sLoss i) v‖
      have hA₀ : 0 ≤ A₀ := by dsimp [A₀]; positivity
      have hsrc := (hs q hq v).1
      have hD : S.firstDerivative hδ₁ h𝔠 (z q) (Sol q v) = sourceData v := by
        rw [← pencil_eq S hδ₁ h𝔠 (hz' q hq),pencil,← hOp q hq,hsrc]
      have hIni : circleNorm L (iF (i+1)) (((S.firstDerivative hδ₁ h𝔠 (z q) (Sol q v)).2 : initialSpace L) : ℝ → StateValue) ≤ A₀ := by
        rw [hD]
        change circleNorm L (iF (i+1)) (0 : ℝ → StateValue) ≤ A₀
        rw [circleNorm_zero]
        exact hA₀
      have hforce (j a : ℕ) (hja : j+a ≤ sLoss i) (t : ℝ) (ht : t ∈ Icc 0 T) :=
        (jetMap_bounds hT hμ₀ (sLoss i) v).circle hT hμ₀.le (j := j) (a := a) (t := t) hja ht
      have hrtS : rt ≤ rS := (min_le_right rC _).trans (min_le_right _ _)
      have H := hSp'' (i+1) (baseN i N) hrtS hδ hδS h𝔠 hμ
        hDS (z q) (Sol q v) (hz q hq) hzU' hIni
        (fun j a hja t ht ↦ by rw [hD]; exact hforce j a hja t ht)
      have Hb := hSup (n := i) (z := Sol q v) (B := max (cSp (i+1) (baseN i N)) 0 * A₀) hμ (fun t ht ↦
        ⟨(H t ht).1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hA₀),
          fun j a hja ↦ ((H t ht).2 j a hja).trans
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hA₀) (pow_nonneg hμ₀.le _))⟩)
      exact (norm_jetMap_le_bounds hT hμ₀ Hb.1).trans_eq (by dsimp [sConst,A₀,J,curveScale]; ring)
    have hId : ∀ x ∈ K, ∀ y ∈ K, ∀ v, Sol y v - Sol x v = Sol x (A y (Sol y v)-A x (Sol y v)) :=
      fun x hx y hy v ↦ solver_difference (hs x hx) (hs y hy) v
    have hS' := J.smooth_inverse_at hu hId m (gainLoss m (m+2)) ha hS
    have hf' : JetBound (index m) (K ×ˢ slab T μ)
        (fun p ↦ fastMixed μ 0 0 (w p.1) p.2) (‖split.symm.toContinuousLinearMap‖*B) := by
      have hm : MapsTo (familyOrder P) (K ×ˢ slab T μ) (familyDomain T μ K) := fun p hp ↦ ⟨mem_univ _,hp.2.2,hp.1⟩
      exact ((hF.affine (familyOrder P).toContinuousAffineMap (family_unique hT hμ₀ hu)
        (hu.prod (slab_unique hT hμ₀)) hm norm_familyOrder_le).clm split.symm.toContinuousLinearMap
          (hu.prod (slab_unique hT hμ₀))).congr (fun p hp ↦ heF (familyOrder P p) (hm hp))
    have hg₀ := jet_family hT hμ₀ hc hu (n := m) (k := top m) (hf'.of_le_order (le_max_left (m+top m) _))
    have hg₁ := jet_family hT hμ₀ hc hu (n := m) (k := m+2) (hf'.of_le_order ((le_max_left (m+m+2) _).trans (le_max_right _ _)))
    have hreq : gainLoss m (m+2) ≤ req m := by
      cases m <;> exact le_max_left _ _
    have hi0 : m+2 ≤ req m := (by dsimp only [gainLoss]; omega : m+2 ≤ gainLoss m (m+2)).trans hreq
    have hh := joint_finite hT hμ₀ hu m (top m) hs (fun q _ ↦ rfl)
      (ha m le_rfl (m+2) hi0) hS'
      ⟨hg₀.nonneg,hg₀.smooth.of_le (by simp),hg₀.bound⟩
      ⟨hg₁.nonneg,hg₁.smooth.of_le (by simp),hg₁.bound⟩
    simpa only [bound,mul_assoc] using hh
  refine ⟨r,hr,d,hd,fun m ↦ ⟨index m,fun N ↦ ⟨bound m N,?_⟩⟩⟩
  intro δ 𝔠 μ B K u f hδ hdδ h𝔠 hμ hB hK hu hPer hLow huB hfB
  have hμ₀ : 0 < μ := zero_lt_one.trans_le hμ
  have hδ₁ : δ ∈ Icc (0:ℝ) 1 := ⟨hδ.le,hdδ.trans (min_le_left _ _)⟩
  let v (s : ℝ) (q : ℝ × P) := f s (q.1/μ,q.2)
  have hUF (x : ℝ × (ℝ × P)) (hx : x ∈ familyDomain T μ K) :
      (x.2.1/μ,x.2.2) ∈ Icc 0 T ×ˢ K := ⟨(by
        simpa only [slow_apply] using (slow_maps hμ₀ (x := (x.1,x.2.1)) ⟨mem_univ _,hx.2.1⟩).2),hx.2.2⟩
  have hup : ∀ q ∈ Icc 0 T ×ˢ K, Periodic (u · q) L ∧ ∀ s, (u s q).2 = (u 0 q).2 :=
    hPer u (by simp)
  have hfp : ∀ q ∈ Icc 0 T ×ˢ K, Periodic (f · q) L ∧ ∀ s, (f s q).2 = (f 0 q).2 :=
    hPer f (by simp)
  let Z := graphFamily u (by simpa only [familyDomain,one_mul] using huB.smooth) hup
  let W := graphFamily f (smooth_slow_forcing hμ₀ hfB.smooth) hfp
  have heU : ∀ x ∈ familyDomain T 1 K, split (fastMixed 1 0 0 (Z x.2.2) (x.1,x.2.1)) = u x.1 x.2 := by
    intro x hx
    dsimp [Z,fastMixed]
    rw [pow_zero,one_smul,div_one,mixedDeriv_zero_zero,
      graphFamily_apply hx.2.2 (by simpa only [one_mul] using hx.2.1),split.apply_symm_apply]
  have heF : ∀ x ∈ familyDomain T μ K, fastMixed μ 0 0 (W x.2.2) (x.1,x.2.1) = split.symm (v x.1 x.2) := by
    intro x hx
    rw [fastMixed,pow_zero,one_smul,mixedDeriv_zero_zero]
    exact graphFamily_apply hx.2.2 (hUF x hx).1 x.1
  have hZ (q : P) (hq : q ∈ K) : graphSeminorm hL hT 0 (Z q) ≤ rt := by
    have H := hLow q hq
    have hh : JetBound 60 (univ ×ˢ Icc 0 T) (fun x ↦ u x.1 (x.2,q)) r :=
      ⟨hr.le,H.smooth,H.bound⟩
    have Hp := graph_small_slice (hT := hT) (u := fun s t ↦ u s (t,q)) hh (fun t ht ↦ hup (t,q) ⟨ht,hq⟩)
    dsimp only [Z,graphFamily]
    rw [dite_eq_left hq]
    exact Hp.trans hr'
  let hz' (q : P) (hq : q ∈ K) := (hZ q hq).trans (min_le_left _ _)
  have hDI : IsCurveDerivative hT S.G δ 𝔠 rt S.b (S.firstDerivative hδ₁ h𝔠) :=
    fun z w hz ↦ S.derivative_spec hδ₁ h𝔠 z w (hz.trans (min_le_left _ _))
  have hex (q : P) (hq : q ∈ K) :
      ∃ F, IsSolver (differential hT (gain S hδ₁ h𝔠 (hz' q hq))) F := by
    apply exists_solver
    intro f
    obtain ⟨w,hw,hU,_⟩ := hInv ((min_le_right _ _ : rt ≤ min rI rS).trans (min_le_left _ _))
      hδ (hdδ.trans ((min_le_right _ _).trans (min_le_left _ _))) h𝔠 (dataSeminorm_spec hL hT)
      hDI (Z q) (hZ q hq) (sourceData f)
    have hEq : ∀ v, differential hT (gain S hδ₁ h𝔠 (hz' q hq)) v = S.firstDerivative hδ₁ h𝔠 (Z q) v :=
      pencil_eq S hδ₁ h𝔠 (hz' q hq)
    exact ⟨w,(hEq w).trans hw,fun v hv ↦ hU v ((hEq v).symm.trans hv)⟩
  let Sol (q : P) : graphSpace L T →ₗ[ℝ] graphSpace L T :=
    if hq : q ∈ K then Classical.choose (hex q hq) else 0
  have hSol (q : P) (hq : q ∈ K) : IsSolver (differential hT (gain S hδ₁ h𝔠 (hz' q hq))) (Sol q) := by
    dsimp only [Sol]
    rw [dite_eq_left hq]
    exact Classical.choose_spec (hex q hq)
  let Y (q : P) := Sol q (W q)
  let g (s : ℝ) (p : ℝ × P) := split ((Y p.2 : ℝ → ℝ → StateValue) s p.1)
  let dG (s : ℝ) (p : ℝ × P) := split ((graphRate hT (Y p.2) : ℝ → ℝ → StateValue) s p.1)
  have hGtime (s : ℝ) (q : P) (t : ℝ) (ht : t ∈ Icc 0 T) :
      derivWithin (fun t ↦ g s (t,q)) (Icc 0 T) t = dG s (t,q) := by
    have H := ((pathSpace.smooth_time (Y q).1 s).differentiableOn (by simp) t ht).hasDerivWithinAt
    exact (split.toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt t H).derivWithin (uniqueDiffOn_Icc hT _ ht)
  let gf (x : ℝ × (ℝ × P)) := g x.1 (x.2.1/μ,x.2.2)
  let dg (x : ℝ × (ℝ × P)) := dG x.1 (x.2.1/μ,x.2.2)
  have hgf : gf = fun x ↦ split (fastMixed μ 0 0 (Sol x.2.2 (W x.2.2)) (x.1,x.2.1)) := by
    funext x
    simp only [gf,g,Y,fastMixed,pow_zero,one_smul,mixedDeriv_zero_zero]
  have hdg : dg = fun x ↦ split (fastMixed μ 0 0 (graphRate hT (Sol x.2.2 (W x.2.2))) (x.1,x.2.1)) := by
    funext x
    simp only [dg,dG,Y,fastMixed,pow_zero,one_smul,mixedDeriv_zero_zero]
  have hSf : ContDiffOn ℝ ∞ gf (familyDomain T μ K) ∧ ContDiffOn ℝ ∞ dg (familyDomain T μ K) := by
    have hl (j : ℕ) : ContDiffOn ℝ (j:ℕ∞ω) gf (familyDomain T μ K) ∧
        ContDiffOn ℝ (j:ℕ∞ω) dg (familyDomain T μ K) := by
      have Hloc (q : P) (hq : q ∈ K) :
          ∃ l > 0, ContDiffOn ℝ (j:ℕ∞ω) gf (familyDomain T μ (K ∩ ball q l)) ∧
            ContDiffOn ℝ (j:ℕ∞ω) dg (familyDomain T μ (K ∩ ball q l)) := by
        have hsU : ContDiffOn ℝ ∞ (uncurry u) (familyDomain T 1 K) := by simpa only [familyDomain,one_mul] using huB.smooth
        obtain ⟨rU,hrU,NU,hNU,hU⟩ := local_family_bound hT zero_lt_one hu hsU
          (fun p hp ↦ hup p (by simpa only [one_mul] using hp) |>.1) (index j) hq
        obtain ⟨rF,hrF,BF,hBF,hF⟩ := local_family_bound hT hμ₀ hu hfB.smooth
          (fun p hp ↦ (hfp _ (hUF (0,p) ⟨mem_univ _,hp⟩)).1) (index j) hq
        let l := min rU rF
        have hl : 0 < l := lt_min hrU hrF
        have hj : UniqueDiffOn ℝ (K ∩ ball q l) := hu.inter Metric.isOpen_ball
        have hsubU : K ∩ ball q l ⊆ K ∩ ball q rU := inter_subset_inter_right _ (ball_subset_ball (min_le_left _ _))
        have hsubF : K ∩ ball q l ⊆ K ∩ ball q rF := inter_subset_inter_right _ (ball_subset_ball (min_le_right _ _))
        have h := finite j NU BF hδ hdδ h𝔠 hμ (hK.inter (convex_ball _ _)) hj u f Z W Sol
          (fun p hp ↦ hZ p hp.1)
          (jet_restrict hU (family_unique hT zero_lt_one hj) (family_unique hT zero_lt_one (hu.inter Metric.isOpen_ball))
            (prod_mono_right (prod_mono_right hsubU)))
          (jet_restrict hF (family_unique hT hμ₀ hj) (family_unique hT hμ₀ (hu.inter Metric.isOpen_ball))
            (prod_mono_right (prod_mono_right hsubF)))
          (fun p hp ↦ hup p ⟨hp.1,hp.2.1⟩)
          (fun p hp ↦ heU p ⟨mem_univ _,hp.2.1,hp.2.2.1⟩)
          (fun p hp ↦ heF p ⟨mem_univ _,hp.2.1,hp.2.2.1⟩) (fun p hp ↦ hSol p hp.1)
        exact ⟨l,hl,by rw [hgf]; exact h.1.smooth,by rw [hdg]; exact h.2.smooth⟩
      constructor
      · apply contDiffOn_of_locally_contDiffOn
        intro x hx
        obtain ⟨l,hl,h₁,h₂⟩ := Hloc x.2.2 hx.2.2
        refine ⟨univ ×ˢ (univ ×ˢ ball x.2.2 l),isOpen_univ.prod (isOpen_univ.prod isOpen_ball),
          ⟨mem_univ _,mem_univ _,mem_ball_self hl⟩,?_⟩
        exact h₁.mono (fun _ hp ↦ ⟨mem_univ _,hp.1.2.1,hp.1.2.2,hp.2.2.2⟩)
      · apply contDiffOn_of_locally_contDiffOn
        intro x hx
        obtain ⟨l,hl,h₁,h₂⟩ := Hloc x.2.2 hx.2.2
        refine ⟨univ ×ˢ (univ ×ˢ ball x.2.2 l),isOpen_univ.prod (isOpen_univ.prod isOpen_ball),
          ⟨mem_univ _,mem_univ _,mem_ball_self hl⟩,?_⟩
        exact h₂.mono (fun _ hp ↦ ⟨mem_univ _,hp.1.2.1,hp.1.2.2,hp.2.2.2⟩)
    exact ⟨contDiffOn_infty.mpr (fun j ↦ (hl j).1),contDiffOn_infty.mpr (fun j ↦ (hl j).2)⟩
  refine ⟨g,by simpa only [familyDomain,one_mul] using smooth_slow_forcing hμ₀ hSf.1,?_ ,?_ ,?_ ,?_⟩
  · intro p hp
    exact ⟨fun s ↦ congrArg split (pathSpace.periodic (Y p.2).1 p.1 s),fun s ↦
      (congrArg Prod.snd (split_graph (Y p.2) s p.1)).trans
        (congrArg Prod.snd (split_graph (Y p.2) 0 p.1)).symm⟩
  · intro s q hq
    have H := (solver_run (hSol q hq) rfl (W q)).2
    have H₀ : (Y q : ℝ → ℝ → StateValue) s 0 = 0 :=
      congrArg (fun y : initialSpace L ↦ (y : ℝ → StateValue) s) H
    change split ((Y q : ℝ → ℝ → StateValue) s 0) = 0
    rw [H₀,map_zero]
  · intro p hp s
    rw [hGtime s p.2 p.1 hp.1]
    have H := (solver_run (hSol p.2 hp.2) rfl (W p.2)).1
    have HE := congrArg (fun y : graphSpace L T ↦ split ((y : ℝ → ℝ → StateValue) s p.1)) H
    change split ((graphRate hT (Y p.2) : ℝ → ℝ → StateValue) s p.1) = _
    refine HE.trans ?_
    change split (((gain S hδ₁ h𝔠 (hz' p.2 hp.2) (Y p.2) : ℝ → ℝ → StateValue) s p.1) +
      (W p.2 : ℝ → ℝ → StateValue) s p.1) = _
    rw [map_add,graphFamily_apply hp.2 hp.1,split.apply_symm_apply]
    have HH := gain_circle S hδ₁ h𝔠 (hz' p.2 hp.2) (Y p.2) hp.1
    have HH' := congrArg (fun h : OutputCircle L ↦ h (s : AddCircle L)) HH
    change split (circleAt (gain S hδ₁ h𝔠 (hz' p.2 hp.2) (Y p.2)).1 p.1 (s : AddCircle L)) = _ at HH'
    rw [circleAt_apply] at HH'
    -- Identify the jets of the packed paths with the original normal graph and mean.
    have Hu (a : ℝ) : split ((Z p.2 : ℝ → ℝ → StateValue) a p.1) = u a p := by
      rw [graphFamily_apply hp.2 hp.1,split.apply_symm_apply]
    have HZu (a : ℝ) := (split_graph (Z p.2) a p.1).symm.trans (Hu a)
    have hZgraph : graphOf (Z p.2) p.1 = fun a ↦ (u a p).1 :=
      funext fun a ↦ congrArg Prod.fst (HZu a)
    have hZmean : meanOf (Z p.2) p.1 = (u 0 p).2 :=
      congrArg Prod.snd (HZu 0)
    have hGgraph : graphOf (Y p.2) p.1 = fun a ↦ (g a p).1 :=
      funext fun a ↦ (congrArg Prod.fst (split_graph (Y p.2) a p.1)).symm
    have hGmean : meanOf (Y p.2) p.1 = (g 0 p).2 :=
      (congrArg Prod.snd (split_graph (Y p.2) 0 p.1)).symm
    exact congrArg (· + f s p) (by
      simpa only [jetOf,hZgraph,hZmean,hGgraph,hGmean] using HH')
  · by_cases hne : K.Nonempty
    swap
    · exact ⟨⟨hSf.1,fun j hj x hx ↦ (hne ⟨x.2.2,hx.2.2⟩).elim⟩,
        ⟨hSf.2.congr (fun x hx ↦ (hne ⟨x.2.2,hx.2.2⟩).elim),
          fun j hj x hx ↦ (hne ⟨x.2.2,hx.2.2⟩).elim⟩⟩
    obtain ⟨q,hq⟩ := hne
    have hN : 0 ≤ N := (norm_nonneg _).trans (huB.bound 0 (Nat.zero_le _) (0,(0,q)) ⟨mem_univ _,⟨le_rfl,hT.le⟩,hq⟩)
    have H := finite m N B hδ hdδ h𝔠 hμ hK hu u f Z W Sol hZ
      ⟨hN,by simpa only [familyDomain,one_mul] using huB.smooth,by simpa only [familyDomain,one_mul] using huB.bound⟩
      ⟨hB,hfB.smooth,hfB.bound⟩ hup heU heF hSol
    have hrate : EqOn (fun x : ℝ × (ℝ × P) ↦ derivWithin (fun t ↦ g x.1 (t,x.2.2)) (Icc 0 T) (x.2.1/μ))
        dg (familyDomain T μ K) := fun x hx ↦ hGtime x.1 x.2.2 _ (hUF x hx).1
    have H₁ : FiniteBound m (familyDomain T μ K) gf (bound m N*B) := hgf.symm ▸ H.1
    have H₂ : FiniteBound m (familyDomain T μ K) dg (bound m N*B) := hdg.symm ▸ H.2
    exact ⟨⟨hSf.1,H₁.bound⟩,⟨hSf.2.congr hrate,(H₂.congr hrate).bound⟩⟩

end GPFilament

end
