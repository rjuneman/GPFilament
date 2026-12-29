/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Curve.CurveExistenceRecovery

/-! # Tame bounds on recovered graphs -/

@[expose] public noncomputable section

open Set Filter MeasureTheory Function BigOperators
open scoped Topology ContDiff InnerProductSpace Matrix Interval

namespace GPFilament.CurveExistence

open CurveMap FieldMaps FieldRecovery FieldChart FieldPoint

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

variable {L T : ℝ} [Fact (0 < L)]

set_option maxHeartbeats 600000 in
theorem recover_bounded {R 𝔞 ρ ρ₁ : ℝ} (hT : 0 < T) (hR : 0 < R)
    (hρ : 0 < ρ) (hρ₁ : 0 < ρ₁) {b : ℝ → Background} (hb : IsBackgroundPath L T R 𝔞 0 0 b)
    (B : ℕ → ℝ) :
    ∃ r > 0, ∃ C : ℕ → ℝ, (∀ m, 0 ≤ C m) ∧
      ∀ α > 0, α ≤ 1 → ∀ z : graphSpace L T, graphSeminorm Fact.out hT 0 z ≤ r →
        (∀ n, graphSeminorm Fact.out hT n z ≤ B n * α) →
        ∃ (g : ℝ → ℝ → ℝ) (lam : ℝ → ℝ) (y : pathSpace L T RecoveryValue),
          IsGraphPath L T ρ ρ₁ b (fun s t ↦ graphOf z t s) (meanOf z) g lam ∧
          (∀ t ∈ Icc 0 T, ∀ s,
            (g s t,lam t-1,(b t).graph (graphOf z t) (g · t) s - (b t).c s) =
              α • recoveryModel.symm ((y : ℝ → ℝ → RecoveryValue) s t)) ∧
          ∀ m, pathSeminorm Fact.out hT m y ≤ C m := by
  obtain ⟨r₀,hr₀,σ,hσ,K,⟨S⟩⟩ := FieldRecovery.exists_solver L (show 0 < R+1 by positivity)
  let ε := min ρ (min (σ/2) (ρ₁/(2*(1+|K|))))
  have hε : 0 < ε := lt_min hρ (lt_min (half_pos hσ) (div_pos hρ₁ (by positivity)))
  have hερ : ε ≤ ρ := min_le_left _ _
  have hεσ : ε ≤ σ/2 := (min_le_right _ _).trans (min_le_left _ _)
  have hKε : K * ε < ρ₁ := by
    have H := (le_div_iff₀ (by positivity : 0 < 2*(1+|K|))).mp
      (show ε ≤ ρ₁/(2*(1+|K|)) from (min_le_right _ _).trans (min_le_right _ _))
    nlinarith only [H,hε,mul_le_mul_of_nonneg_right (le_abs_self K) hε.le,mul_nonneg (abs_nonneg K) hε.le]
  obtain ⟨r, hr, hr₁, hsmall⟩ := graph_small (L := L) Fact.out hT hε
  let N := graphSeminorm (L := L) Fact.out hT
  let P (m : ℕ) := pathSeminorm (E := Input) (L := L) Fact.out hT m
  let Q (m : ℕ) := pathSeminorm (E := RecoveryValue) (L := L) Fact.out hT m
  let x (z : graphSpace L T) := inputPath hT hb 0 0 z
  have hc (z : graphSpace L T) (hz : N 0 z ≤ r) {t : ℝ} (ht : t ∈ Icc 0 T) :
      circleAt (x z) t ∈ recoveryClosed L σ R := by
    obtain ⟨hf,hβ⟩ := hsmall z (hz.trans (by linarith)) t
    have hf₀ (s : ℝ) : ‖graphOf z t s‖ < ε := by
      simpa only [iteratedDeriv_zero] using hf s 0 (by decide)
    have hf₁ (s : ℝ) : ‖deriv (graphOf z t) s‖ < ε := by
      simpa only [iteratedDeriv_one] using hf s 1 (by decide)
    exact recovery_input_closed hT hb z ht
      (fun s ↦ (hf₀ s).le.trans hεσ) (fun s ↦ (hf₁ s).le.trans hεσ) (hβ.le.trans hεσ)
  have hzero : N 0 (0 : graphSpace L T) = 0 := (N 0).map_zero'
  have hz0 : N 0 (0 : graphSpace L T) ≤ r := hzero ▸ hr.le
  choose D hD hd using fun m ↦ directionPath_bound (L := L) Fact.out hT m
  choose A hA ha using fun m ↦ inputPath_bound Fact.out hT hb 0 m
  let k (m : ℕ) := m+8
  have hbase (n : ℕ) (z : graphSpace L T) :
      P n (x z) ≤ A n * (1+pathSeminorm Fact.out hT (k n) z.1) :=
    ha n 0 ⟨le_rfl,zero_le_one⟩ 0 (by simp) z
  let bound (n : ℕ) := A n * (2+|B (k n)|) + D n * |B (k n)|
  have hbound (n : ℕ) : 0 ≤ bound n := by
    exact add_nonneg (mul_nonneg (hA n) (by positivity)) (mul_nonneg (hD n) (abs_nonneg _))
  choose E hE hSeg using fun m ↦ segment_tame hT (q := 1) (m := 2*m)
    (show Even (2*m) from ⟨m,by omega⟩) (recoveryDomain_open (L := L) σ R)
    (recoveryClosed_isClosed (L := L) σ R) (recoveryClosed_subset hσ)
    (recoveryClosed_translate σ R) (recoveryMap_smooth S) (recoveryMap_equivariant S)
    (w := fun _ ↦ 1) contDiff_const (bound 2) (hbound 2)
  let C (m : ℕ) := E m * (1 + bound (2*m+2))
  refine ⟨r,hr,C,fun m ↦ mul_nonneg (hE m) (add_nonneg zero_le_one (hbound _)),?_⟩
  intro α hα hα₁ z hz hzB
  have hScale : α • (α⁻¹ • z) = z := by rw [smul_smul,mul_inv_cancel₀ hα.ne',one_smul]
  let d := directionPath hT (α⁻¹ • z)
  let f : Fin 3 → pathSpace L T Input := ![x 0,x z,d]
  have hAffine (τ : ℝ) : x (τ • z) = x 0 + τ • (α • d) := by
    have H : α • d = directionPath hT z := by rw [show d = _ from rfl,← map_smul,hScale]
    rw [H,← map_smul]
    simpa only [zero_add,x] using (inputPath_add hT hb 0 0 0 (τ • z))
  have hpoint (t τ : ℝ) : segmentPoint (q := 1) (circleAt (packPath f) t) τ =
      circleAt (x 0) t + τ • (α • circleAt d t) := by
    rw [segmentPoint,circlePackCoord_pack,circlePackCoord_pack]
    change (1-τ) • circleAt (x 0) t + τ • circleAt (x z) t = _
    have H : x z = x 0 + α • d := by simpa only [one_smul] using hAffine 1
    rw [H,circleAt_add,circleAt_smul]
    module
  have hdom (t : ℝ) (ht : t ∈ Icc 0 T) : circleAt (packPath f) t ∈ segmentDomain 1 (recoveryClosed L σ R) := by
    intro τ hτ
    rw [hpoint,← circleAt_smul,← circleAt_smul,← circleAt_add,← hAffine]
    apply hc (τ • z) _ ht
    rw [map_smul_eq_mul,Real.norm_of_nonneg hτ.1]
    exact (mul_le_mul_of_nonneg_right hτ.2 (apply_nonneg (N 0) z)).trans (by simpa only [one_mul] using hz)
  have hSum (n : ℕ) : ∑ i, P n (f i) ≤ bound n := by
    have hZ : pathSeminorm Fact.out hT (k n) z.1 ≤ |B (k n)| := by
      exact ((isGraded_path Fact.out hT).mono
        (show k n ≤ order (k n) by unfold order; omega) z.1).trans
        ((hzB _).trans ((mul_le_mul (le_abs_self _) hα₁ hα.le (abs_nonneg _)).trans_eq (mul_one _)))
    have hD' : P n d ≤ D n * |B (k n)| := by
      have hh := (isGraded_path Fact.out hT).mono
        (show k n ≤ order (k n) by unfold order; omega) (α⁻¹ • z).1
      change pathSeminorm Fact.out hT (k n) (α⁻¹ • z.1) ≤ N (k n) (α⁻¹ • z) at hh
      have hN : N (k n) (α⁻¹ • z) ≤ |B (k n)| := by
        rw [map_smul_eq_mul,Real.norm_of_nonneg (inv_nonneg.mpr hα.le)]
        refine (mul_le_mul_of_nonneg_left (hzB _) (inv_nonneg.mpr hα.le)).trans ?_
        rw [mul_left_comm,inv_mul_cancel₀ hα.ne',mul_one]
        exact le_abs_self _
      exact (hd n (α⁻¹ • z)).trans (mul_le_mul_of_nonneg_left (hh.trans hN) (hD n))
    have hX₀ : P n (x 0) ≤ A n := by simpa using hbase n 0
    have hX : P n (x z) ≤ A n * (1+|B (k n)|) :=
      (hbase n z).trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hZ) (hA n))
    rw [Fin.sum_univ_three]
    change P n (x 0) + P n (x z) + P n d ≤ bound n
    exact (add_le_add (add_le_add hX₀ hX) hD').trans_eq (by dsimp only [bound]; ring)
  -- Each grade gives a realization of the same family of circle functions.
  have hex (m : ℕ) := hSeg m f (hSum 2) hdom
  obtain ⟨y,hy,_⟩ := hex 0
  have hyB (m : ℕ) : Q m y ≤ C m := by
    obtain ⟨v,hv,hvB⟩ := hex m
    have he : v = y := circleAt_ext fun t ht ↦ (hv t ht).trans (hy t ht).symm
    rw [he] at hvB
    exact ((isGraded_path Fact.out hT).mono (by omega : m ≤ 2*m) y).trans
      (hvB.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl (hSum _)) (hE m)))
  have hrec (t : ℝ) (ht : t ∈ Icc 0 T) :
      recoveryMap S (circleAt (x z) t) - recoveryMap S (circleAt (x 0) t) = α • circleAt y t := by
    let x₀ := circleAt (x 0) t
    let v := α • circleAt d t
    have hm : ∀ τ ∈ Icc (0:ℝ) 1, x₀+τ • v ∈ recoveryDomain L σ R := fun τ hτ ↦
      recoveryClosed_subset hσ (by rw [← hpoint t τ]; exact hdom t ht τ hτ)
    have H := along_first (w := Fin.elim0) (recoveryDomain_open σ R) (recoveryMap_smooth S) hm
    have hi : (∫ τ in (0:ℝ)..1,
        along (recoveryMap S) x₀ v (Fin.cons v (Fin.elim0 : Fin 0 → C(AddCircle L,Input))) τ) =
        α • segmentMap 1 (fun _ ↦ 1) (recoveryMap S) (circleAt (packPath f) t) := by
      rw [segmentMap,← intervalIntegral.integral_smul]
      apply intervalIntegral.integral_congr
      intro τ _
      dsimp only
      rw [hpoint t τ]
      change iteratedFDeriv ℝ 1 (recoveryMap S) (x₀+τ • v)
        (Fin.cons v (Fin.elim0 : Fin 0 → C(AddCircle L,Input))) = _
      simp only [one_smul,iteratedFDeriv_one_apply,Fin.cons_zero,v,map_smul,segmentDirections,circlePackCoord_pack]
      rfl
    rw [hi] at H
    have hxv : x₀+v = circleAt (x z) t := by
      have HH : x z = x 0 + α • d := by simpa only [one_smul] using hAffine 1
      rw [HH,circleAt_add,circleAt_smul]
    change recoveryMap S (x₀+(1:ℝ) • v) - recoveryMap S (x₀+(0:ℝ) • v) = _ at H
    rw [one_smul,zero_smul,add_zero,hxv] at H
    exact H.trans (congrArg (α • ·) (hy t ht).symm)
  have hchart (u : graphSpace L T) (hu : N 0 u ≤ r) {t : ℝ} (ht : t ∈ Icc 0 T) :
      let v := input L (b t) (graphOf u t) (meanOf u t) 0 0
      let g (s : ℝ) := S.graph (read L v) (s : AddCircle L)
      let lam := S.speed (read L v)
      (b t).IsChart L ρ₁ (graphOf u t) (meanOf u t) g lam := by
    intro v g lam
    obtain ⟨hf,hβ⟩ := hsmall u (hu.trans (by linarith)) t
    have hv : read L v ∈ chartDomain L σ (R+1) := by
      have H := recoveryClosed_subset hσ (hc u hu ht)
      change read L (decodeCircle (circleAt (x u) t)) ∈ chartDomain L σ (R+1) at H
      rw [inputCircle_decode hT hb 0 0 u ht] at H
      exact H
    exact (recovered_chart L S (hb.slice t ht).1
      (graphOf_smooth u t).smooth (graphOf_smooth u t).periodic
      (fun s ↦ by simpa only [iteratedDeriv_zero] using hf s 0 (by decide))
      (fun s ↦ by simpa only [iteratedDeriv_one] using hf s 1 (by decide)) hβ hKε hv).1
  have hgzero (t : ℝ) : graphOf (0 : graphSpace L T) t = 0 := by
    funext s
    ext i
    fin_cases i <;> rfl
  have hrzero (t : ℝ) (ht : t ∈ Icc 0 T) : recoveryMap S (circleAt (x 0) t) = 0 := by
    let u := input L (b t) (0 : ℝ → ℝ²) 0 0 0
    have hv : read L u ∈ chartDomain L σ (R+1) := by
      have H := recoveryClosed_subset hσ (hc 0 hz0 ht)
      change read L (decodeCircle (circleAt (x 0) t)) ∈ chartDomain L σ (R+1) at H
      rw [inputCircle_decode hT hb 0 0 0 ht] at H
      change read L (input L (b t) (graphOf (0 : graphSpace L T) t) (meanOf (0 : graphSpace L T) t) 0 0) ∈ _ at H
      rw [hgzero] at H
      exact H
    have H := S.small_graph _ hv 0 (fun x i hi ↦ by
      obtain ⟨s,rfl⟩ := Quotient.exists_rep x
      have hR₀ := read_input L (hb.slice t ht).1 (f := (0 : ℝ → ℝ²))
        contDiff_const (fun _ ↦ rfl) 0 0 0 s
      change |read L (input L (b t) (0 : ℝ → ℝ²) 0 0 0) (s : AddCircle L) i| ≤ 0
      rw [hR₀]
      exact chart_low_bound (by simp) (by simp) (by simp) i hi)
    have hG : S.graph (read L u) = 0 := norm_le_zero_iff.mp (by simpa using H.1)
    have hl : S.speed (read L u) - 1 = 0 := abs_eq_zero.mp (le_antisymm (by simpa using H.2) (abs_nonneg _))
    apply ContinuousMap.ext
    intro a
    obtain ⟨s,rfl⟩ := Quotient.exists_rep a
    rw [recovery_eval S hT hb 0 ht s]
    change recoveryModel (_,_,_) = 0
    rw [hgzero]
    change recoveryModel (S.graph (read L u) (s : AddCircle L), S.speed (read L u)-1,
      (b t).graph 0 (fun s ↦ S.graph (read L u) (s : AddCircle L)) s - (b t).c s) = 0
    simp [hG,hl,Background.graph]
  let g (s t : ℝ) := (α • recoveryModel.symm ((y : ℝ → ℝ → RecoveryValue) s t)).1
  let lam (t : ℝ) := 1 + (α • recoveryModel.symm ((y : ℝ → ℝ → RecoveryValue) 0 t)).2.1
  have hvalues (t : ℝ) (ht : t ∈ Icc 0 T) (s : ℝ) :
      let u := input L (b t) (graphOf z t) (meanOf z t) 0 0
      let g' (s : ℝ) := S.graph (read L u) (s : AddCircle L)
      (g' s,S.speed (read L u)-1,(b t).graph (graphOf z t) g' s - (b t).c s) =
        α • recoveryModel.symm ((y : ℝ → ℝ → RecoveryValue) s t) := by
    have H := hrec t ht
    rw [hrzero t ht,sub_zero] at H
    have He := congrArg (fun w : C(AddCircle L,RecoveryValue) ↦ recoveryModel.symm (w (s : AddCircle L))) H
    change recoveryModel.symm (recoveryMap S (circleAt (x z) t) (s : AddCircle L)) =
      recoveryModel.symm ((α • circleAt y t) (s : AddCircle L)) at He
    rw [recovery_eval S hT hb z ht s] at He
    simpa only [ContinuousLinearEquiv.symm_apply_apply,smul_apply,map_smul,circleAt_apply] using He
  have hg (t : ℝ) (ht : t ∈ Icc 0 T) : (g · t) =
      fun (s : ℝ) ↦ S.graph (read L (input L (b t) (graphOf z t) (meanOf z t) 0 0)) (s : AddCircle L) :=
    funext fun s ↦ (congrArg Prod.fst (hvalues t ht s)).symm
  have hl (t : ℝ) (ht : t ∈ Icc 0 T) : lam t =
      S.speed (read L (input L (b t) (graphOf z t) (meanOf z t) 0 0)) := by
    have H := congrArg (fun x : Recovery ↦ x.2.1) (hvalues t ht 0)
    change S.speed _ - 1 = _ at H
    dsimp only [lam]
    rw [← H]
    ring
  refine ⟨g,lam,y,⟨?_,fun t ht ↦ ?_,fun t _ ↦ ?_⟩,fun t ht s ↦ ?_,hyB⟩
  · have H := recoveryModel.symm.contDiff.comp_contDiffOn (pathSpace.smooth y)
    have HA := H.const_smul α
    have H0 : MapsTo (fun p : ℝ×ℝ ↦ ((0:ℝ),p.2)) (timeSlab T) (timeSlab T) :=
      fun _ hx ↦ ⟨mem_univ _,hx.2⟩
    have Hb := HA.comp (contDiff_const.prodMk contDiff_snd).contDiffOn H0
    have hZ := split.contDiff.comp_contDiffOn (pathSpace.smooth z.1)
    have hμ := hZ.snd.comp (contDiff_const.prodMk contDiff_snd).contDiffOn H0
    exact hZ.fst.prodMk (hμ.prodMk (HA.fst.prodMk (contDiffOn_const.add Hb.snd.fst)))
  · rw [hg t ht,hl t ht]
    exact hchart z hz ht
  · have H := hsmall z (hz.trans (by linarith)) t
    exact ⟨fun s i hi ↦ (H.1 s i hi).trans_le hερ,H.2.trans_le hερ⟩
  · rw [congrFun (hg t ht) s,hg t ht,hl t ht]
    exact hvalues t ht s

end GPFilament.CurveExistence

end
