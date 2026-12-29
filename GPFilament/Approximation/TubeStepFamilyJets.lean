/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.ParamJetCalculus
public import GPFilament.Approximation.CalculusJets
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! # Joint estimates from parameter jets bounded on the space-time slab -/

@[expose] public noncomputable section

open Set Function ContinuousLinearMap
open scoped ContDiff

namespace GPFilament.TubeStep

open PhaseKernel SymbolCalculus

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "Slab" T => Set.prod (Set.univ : Set ℝ³) (Set.Icc (0 : ℝ) T)
local notation "X" => ℝ³ × ℝ

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {V : Set P} {T : ℝ} {f : P → ℝ³ → ℝ → ℝ}

private def direction (V : Set P) (T : ℝ) (w : P × X) (f : P → ℝ³ → ℝ → ℝ)
    (p : P) (x : ℝ³) (t : ℝ) : ℝ :=
  fderivWithin ℝ (fun z : P × X ↦ f z.1 z.2.1 z.2.2) (V ×ˢ Slab T) (p,x,t) w

private theorem direction_smooth (hV : UniqueDiffOn ℝ V) (hT : 0 < T)
    (hf : IsSmoothSlabFamily V T f) (w : P × X) :
    IsSmoothSlabFamily V T (direction V T w f) := by
  have hX : UniqueDiffOn ℝ (Slab T) := uniqueDiffOn_univ.prod (uniqueDiffOn_Icc hT)
  exact (hf.fderivWithin (hV.prod hX) (by simp : (∞ : ℕ∞ω)+1 ≤ ∞)).clm_apply contDiffOn_const

private theorem direction_param (hV : UniqueDiffOn ℝ V) (hT : 0 < T)
    (hf : IsSmoothSlabFamily V T f) {p : P} (hp : p ∈ V) {q : X} (hq : q ∈ Slab T) (a : P) :
    direction V T (a,0) f p q.1 q.2 = fderivWithin ℝ (fun p ↦ f p q.1 q.2) V p a := by
  let L : P →ᴬ[ℝ] P × X := freezeRight q
  have hS : UniqueDiffOn ℝ (V ×ˢ Slab T) := hV.prod (uniqueDiffOn_univ.prod (uniqueDiffOn_Icc hT))
  have hd := ((hf (p,q) ⟨hp,hq⟩).differentiableWithinAt (by simp)).hasFDerivWithinAt
  have H := hd.comp p L.hasFDerivAt.hasFDerivWithinAt
    (show MapsTo L V (V ×ˢ Slab T) from fun _ hz ↦ ⟨hz,hq⟩)
  exact (congrArg (fun D : P →L[ℝ] ℝ ↦ D a) (H.fderivWithin (hV p hp))).symm

private theorem direction_slab (_hV : UniqueDiffOn ℝ V) (hT : 0 < T)
    (hf : IsSmoothSlabFamily V T f) {p : P} (hp : p ∈ V) {q : X} (hq : q ∈ Slab T) (b : X) :
    direction V T (0,b) f p q.1 q.2 = fderivWithin ℝ (uncurry (f p)) (Slab T) q b := by
  let L : X →ᴬ[ℝ] P × X := freezeLeft p
  have hX : UniqueDiffOn ℝ (Slab T) := uniqueDiffOn_univ.prod (uniqueDiffOn_Icc hT)
  have hd := ((hf (p,q) ⟨hp,hq⟩).differentiableWithinAt (by simp)).hasFDerivWithinAt
  have H := hd.comp q L.hasFDerivAt.hasFDerivWithinAt
    (show MapsTo L (Slab T) (V ×ˢ Slab T) from fun _ hz ↦ ⟨hp,hz⟩)
  exact (congrArg (fun D : X →L[ℝ] ℝ ↦ D b) (H.fderivWithin (hX q hq))).symm

private theorem direction_comm (hV : IsOpen V) (hT : 0 < T)
    (hf : IsSmoothSlabFamily V T f) {p : P} (hp : p ∈ V) {q : X} (hq : q ∈ Slab T)
    (u v : P × X) :
    direction V T u (direction V T v f) p q.1 q.2 =
      direction V T v (direction V T u f) p q.1 q.2 := by
  let S := V ×ˢ Slab T
  let F (z : P × X) := f z.1 z.2.1 z.2.2
  have hS : UniqueDiffOn ℝ S := hV.uniqueDiffOn.prod (uniqueDiffOn_univ.prod (uniqueDiffOn_Icc hT))
  have hz : (p,q) ∈ S := ⟨hp,hq⟩
  have hz' : (p,q) ∈ closure (interior S) := by
    change (p,q) ∈ closure (interior (V ×ˢ Slab T))
    rw [interior_prod_eq]
    change (p,q) ∈ closure (interior V ×ˢ interior ((univ : Set ℝ³) ×ˢ Icc 0 T))
    rw [interior_prod_eq,hV.interior_eq,interior_univ,closure_prod_eq,
      closure_prod_eq,closure_univ,closure_interior_Icc hT.ne'.symm]
    exact ⟨subset_closure hp,hq⟩
  have hF : ContDiffOn ℝ ∞ F S := hf
  have hsymm := (hF (p,q) hz).isSymmSndFDerivWithinAt (by simp) hS hz' hz
  have hd := ((hF.fderivWithin hS (by simp : (∞ : ℕ∞ω)+1 ≤ ∞) (p,q) hz).differentiableWithinAt
    (by simp)).hasFDerivWithinAt
  have he (w : P × X) := ((ContinuousLinearMap.apply ℝ ℝ w).hasFDerivAt.comp_hasFDerivWithinAt
    (p,q) hd).fderivWithin (hS (p,q) hz)
  change fderivWithin ℝ ((ContinuousLinearMap.apply ℝ ℝ v) ∘ fderivWithin ℝ F S) S (p,q) u =
    fderivWithin ℝ ((ContinuousLinearMap.apply ℝ ℝ u) ∘ fderivWithin ℝ F S) S (p,q) v
  rw [he v,he u]
  exact hsymm u v

private theorem paramJet_direction_slab (hV : IsOpen V) (hT : 0 < T)
    (hf : IsSmoothSlabFamily V T f) {p : P} (hp : p ∈ V) {q : X} (hq : q ∈ Slab T)
    (j : ℕ) (v : Fin j → P) (b : X) :
    paramJet V (direction V T (0,b) f) j v p q.1 q.2 =
      fderivWithin ℝ (uncurry (paramJet V f j v p)) (Slab T) q b := by
  have hu : UniqueDiffOn ℝ V := hV.uniqueDiffOn
  induction j generalizing p q with
  | zero =>
    simp only [paramJet,iteratedFDerivWithin_zero_apply]
    exact direction_slab hu hT hf hp hq b
  | succ j ih =>
    rw [← Fin.cons_self_tail v,paramJet_succ (direction_smooth hu hT hf _) hu j (Fin.tail v) (v 0) hp q.1 hq.2]
    have hDir := hf.paramJet hu hT j (Fin.tail v)
    have hEq : EqOn (fun p ↦ paramJet V (direction V T (0,b) f) j (Fin.tail v) p q.1 q.2)
        (fun p ↦ direction V T (0,b) (paramJet V f j (Fin.tail v)) p q.1 q.2) V :=
      fun x hx ↦ (ih hx hq (Fin.tail v)).trans (direction_slab hu hT hDir hx hq b).symm
    rw [fderivWithin_congr hEq (hEq hp),← direction_param hu hT (direction_smooth hu hT hDir _) hp hq,
      direction_comm hV hT hDir hp hq,direction_slab hu hT (direction_smooth hu hT hDir _) hp hq]
    have hE : EqOn (uncurry (paramJet V f (j+1) (Fin.cons (v 0) (Fin.tail v)) p))
        (uncurry (direction V T (v 0,0) (paramJet V f j (Fin.tail v)) p)) (Slab T) :=
      fun y hy ↦ (paramJet_succ hf hu j (Fin.tail v) (v 0) hp y.1 hy.2).trans
        (direction_param hu hT hDir hp hy (v 0)).symm
    exact (congrArg (fun A : X →L[ℝ] ℝ ↦ A b) (fderivWithin_congr hE (hE hq))).symm

private theorem parameterJet_snoc (hV : UniqueDiffOn ℝ V) (hT : 0 < T)
    (hf : IsSmoothSlabFamily V T f) {p : P} (hp : p ∈ V) {q : X} (hq : q ∈ Slab T)
    (j : ℕ) (v : Fin j → P) (a : P) :
    paramJet V (direction V T (a,0) f) j v p q.1 q.2 =
      paramJet V f (j+1) (Fin.snoc v a) p q.1 q.2 := by
  have hEq : EqOn (fun p ↦ direction V T (a,0) f p q.1 q.2)
      (fun p ↦ fderivWithin ℝ (fun p ↦ f p q.1 q.2) V p a) V :=
    fun p hp ↦ direction_param hV hT hf hp hq a
  unfold paramJet
  rw [hEq.iteratedFDerivWithin j hp]
  have h := iterated_eval hV hp (hf.parameter q.1 hq.2) j (Fin.snoc v a)
  rw [Fin.init_snoc,Fin.snoc_last] at h
  exact h.symm

private theorem norm_unit_apply {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {n : ℕ}
    (L : Y [×n]→L[ℝ] ℝ) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ v, (∀ i, ‖v i‖ ≤ 1) → ‖L v‖ ≤ B) : ‖L‖ ≤ B := by
  classical
  refine ContinuousMultilinearMap.opNorm_le_bound hB fun v ↦ ?_
  by_cases hv : ∃ i, v i = 0
  · obtain ⟨i,hi⟩ := hv
    rw [L.map_coord_zero i hi,norm_zero]
    positivity
  have hv' (i : Fin n) : 0 < ‖v i‖ := norm_pos_iff.mpr (fun hi ↦ hv ⟨i,hi⟩)
  let u (i : Fin n) := ‖v i‖⁻¹ • v i
  have hu (i : Fin n) : ‖u i‖ ≤ 1 := by
    simp [u,norm_smul,(hv' i).ne']
  have he : v = fun i ↦ ‖v i‖ • u i := by
    funext i
    simp [u,smul_smul,(hv' i).ne']
  conv_lhs => rw [he]
  rw [L.map_smul_univ,norm_smul,Real.norm_of_nonneg (by positivity)]
  exact (mul_le_mul_of_nonneg_left (h u hu) (by positivity)).trans_eq (mul_comm _ _)

/-- The parameter jets and the slab derivatives of their slices control the full joint jet. -/
theorem joint_jet_of_paramJets (hV : IsOpen V) (hT : 0 < T)
    (hf : IsSmoothSlabFamily V T f) (n : ℕ) {B : ℝ} (hB : 0 ≤ B)
    (hb : ∀ j k, j+k ≤ n → ∀ p ∈ V, ∀ v : Fin j → P, (∀ i, ‖v i‖ ≤ 1) →
      ∀ q ∈ Slab T, ‖iteratedFDerivWithin ℝ k (uncurry (paramJet V f j v p)) (Slab T) q‖ ≤ B) :
    JetBound n (V ×ˢ Slab T) (fun z : P × X ↦ f z.1 z.2.1 z.2.2) ((2:ℝ)^n*B) := by
  have hu : UniqueDiffOn ℝ V := hV.uniqueDiffOn
  have hX : UniqueDiffOn ℝ (Slab T) := uniqueDiffOn_univ.prod (uniqueDiffOn_Icc hT)
  have hS := hu.prod hX
  have estimate (r : ℕ) (f : P → ℝ³ → ℝ → ℝ) (hf : IsSmoothSlabFamily V T f)
      (hb : ∀ j k, j+k ≤ r → ∀ p ∈ V, ∀ v : Fin j → P, (∀ i, ‖v i‖ ≤ 1) →
        ∀ q ∈ Slab T, ‖iteratedFDerivWithin ℝ k (uncurry (paramJet V f j v p)) (Slab T) q‖ ≤ B)
      (x : P × X) (hx : x ∈ V ×ˢ Slab T) :
      ‖iteratedFDerivWithin ℝ r (fun z : P × X ↦ f z.1 z.2.1 z.2.2) (V ×ˢ Slab T) x‖ ≤ (2:ℝ)^r*B := by
    induction r generalizing f with
    | zero =>
      have h := hb 0 0 (by simp) x.1 hx.1 Fin.elim0 (fun i ↦ Fin.elim0 i) x.2 hx.2
      rw [norm_iteratedFDerivWithin_zero] at h ⊢
      change ‖paramJet V f 0 Fin.elim0 x.1 x.2.1 x.2.2‖ ≤ B at h
      simpa only [paramJet,iteratedFDerivWithin_zero_apply,pow_zero,one_mul] using h
    | succ r ih =>
      let S := V ×ˢ Slab T
      let F (z : P × X) := f z.1 z.2.1 z.2.2
      refine norm_unit_apply _ (by positivity) fun u hunit ↦ ?_
      let w := u (Fin.last r)
      let fP := direction V T (w.1,0) f
      let fX := direction V T (0,w.2) f
      have hP := direction_smooth hu hT hf (w.1,0)
      have hQ := direction_smooth hu hT hf (0,w.2)
      have hw₁ : ‖w.1‖ ≤ 1 := (norm_fst_le w).trans (hunit _)
      have hw₂ : ‖w.2‖ ≤ 1 := (norm_snd_le w).trans (hunit _)
      have hv₁ : ∀ j (v : Fin j → P), (∀ i, ‖v i‖ ≤ 1) →
          ∀ i, ‖Fin.snoc (α := fun _ ↦ P) v w.1 i‖ ≤ 1 := by
        intro j v hv i
        refine Fin.lastCases (motive := fun i ↦ ‖Fin.snoc (α := fun _ ↦ P) v w.1 i‖ ≤ 1) ?_ (fun i ↦ ?_) i
        · simpa only [Fin.snoc_last] using hw₁
        · simpa only [Fin.snoc_castSucc] using hv i
      have hBP : ‖iteratedFDerivWithin ℝ r (fun z : P × X ↦ fP z.1 z.2.1 z.2.2) S x‖ ≤ (2:ℝ)^r*B := by
        refine ih fP hP (fun j k hjk p hp v hv q hq ↦ ?_)
        have he : EqOn (uncurry (paramJet V fP j v p))
            (uncurry (paramJet V f (j+1) (Fin.snoc (α := fun _ ↦ P) v w.1) p)) (Slab T) :=
          fun y hy ↦ parameterJet_snoc hu hT hf hp hy j v w.1
        rw [he.iteratedFDerivWithin k hq]
        exact hb (j+1) k (by omega) p hp _ (hv₁ _ v hv) q hq
      have hBX : ‖iteratedFDerivWithin ℝ r (fun z : P × X ↦ fX z.1 z.2.1 z.2.2) S x‖ ≤ (2:ℝ)^r*B := by
        refine ih fX hQ (fun j k hjk p hp v hv q hq ↦ ?_)
        let g := uncurry (paramJet V f j v p)
        have hg := (hf.paramJet hu hT j v).slice hp
        have he : EqOn (uncurry (paramJet V fX j v p))
            (fun z ↦ fderivWithin ℝ g (Slab T) z w.2) (Slab T) :=
          fun y hy ↦ paramJet_direction_slab hV hT hf hp hy j v w.2
        rw [he.iteratedFDerivWithin k hq]
        refine norm_unit_apply _ hB fun a ha ↦ ?_
        have h := iterated_eval hX hq hg k (Fin.snoc (α := fun _ ↦ X) a w.2)
        rw [Fin.init_snoc,Fin.snoc_last] at h
        rw [← h]
        have hunit' (i : Fin (k+1)) : ‖Fin.snoc (α := fun _ ↦ X) a w.2 i‖ ≤ 1 := by
          refine Fin.lastCases (motive := fun i ↦ ‖Fin.snoc (α := fun _ ↦ X) a w.2 i‖ ≤ 1) ?_ (fun i ↦ ?_) i
          · simpa only [Fin.snoc_last] using hw₂
          · simpa only [Fin.snoc_castSucc] using ha i
        exact (ContinuousMultilinearMap.le_of_opNorm_le (hb j (k+1) (by omega) p hp v hv q hq)
          (Fin.snoc (α := fun _ ↦ X) a w.2)).trans (mul_le_of_le_one_right hB
            (Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _) (fun i _ ↦ hunit' i)))
      have he : EqOn (fun z ↦ fderivWithin ℝ F S z w)
          ((fun z : P × X ↦ fP z.1 z.2.1 z.2.2) + (fun z : P × X ↦ fX z.1 z.2.1 z.2.2)) S := by
        intro z _
        change fderivWithin ℝ F S z w = fderivWithin ℝ F S z (w.1,0) + fderivWithin ℝ F S z (0,w.2)
        rw [← map_add]
        congr 1
        simp [Prod.add_def]
      have hp : ContDiffWithinAt ℝ r (fun z : P × X ↦ fP z.1 z.2.1 z.2.2) S x :=
        (hP x hx).of_le (by simp)
      have hq : ContDiffWithinAt ℝ r (fun z : P × X ↦ fX z.1 z.2.1 z.2.2) S x :=
        (hQ x hx).of_le (by simp)
      change ‖iteratedFDerivWithin ℝ (r+1) F S x u‖ ≤ _
      rw [iterated_eval hS hx hf r u,he.iteratedFDerivWithin r hx,iteratedFDerivWithin_add_apply hp hq hS hx,
        add_apply]
      have htail : ∏ i, ‖Fin.init u i‖ ≤ 1 :=
        Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _) (fun i _ ↦ hunit i.castSucc)
      calc
        _ ≤ ((2:ℝ)^r*B)*(∏ i, ‖Fin.init u i‖) + ((2:ℝ)^r*B)*(∏ i, ‖Fin.init u i‖) :=
          (norm_add_le _ _).trans (add_le_add (ContinuousMultilinearMap.le_of_opNorm_le hBP _)
            (ContinuousMultilinearMap.le_of_opNorm_le hBX _))
        _ ≤ (2:ℝ)^r*B + (2:ℝ)^r*B := add_le_add
          (mul_le_of_le_one_right (by positivity) htail) (mul_le_of_le_one_right (by positivity) htail)
        _ = _ := by rw [pow_succ]; ring
  refine ⟨by positivity,hf,fun k hk x hx ↦ ?_⟩
  exact (estimate k f hf (fun j l hj p hp v hv q hq ↦ hb j l (hj.trans hk) p hp v hv q hq) x hx).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hk) hB)

theorem joint_jet_of_onJets (hV : IsOpen V) (hT : 0 < T)
    (hf : IsSmoothSlabFamily V T f) (n : ℕ) {B : ℝ} (hB : 0 ≤ B)
    (hb : OnJets V n f (HasSlabBound T n B)) :
    JetBound n (V ×ˢ Slab T) (fun z : P × X ↦ f z.1 z.2.1 z.2.2) ((2:ℝ)^n*B) :=
  joint_jet_of_paramJets hV hT hf n hB
    (fun j k hjk p hp v hv q hq ↦ (hb j (by omega) p hp v hv).2 k (by omega) q.1 q.2 hq.2)

end GPFilament.TubeStep
