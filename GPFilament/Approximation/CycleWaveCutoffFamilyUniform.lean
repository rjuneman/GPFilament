/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.TubeCutoff
import Mathlib.Analysis.Normed.Lp.lpSpace

/-! # Cutoff bounds uniform in the parameter space -/

@[expose] public noncomputable section

open Set Metric Function Filter ContinuousLinearMap
open scoped ContDiff Topology InnerProductSpace

namespace GPFilament.CycleWave

open PhaseKernel TubeCutoff TransferSymbol

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "Fiber" => ℝ × ℝ²

private abbrev Sequence := lp (fun _ : ℕ ↦ ℝ) 1

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

private def distanceCutoff (ρ : ℝ) {Q : Type} (Γ : ℝ → Q → ℝ³) (x : ℝ³) (p : Q) : ℝ :=
  Real.smoothTransition ((225 - 256 * (infDist x (range (Γ · p)) / ρ)^2) / 29)

private theorem distanceCutoff_zero {Q : Type} {Γ : ℝ → Q → ℝ³} {ρ : ℝ}
    (hρ : 0 < ρ) (x : ℝ³) (p : Q) (h : 15/16 * ρ ≤ infDist x (range (Γ · p))) :
    distanceCutoff ρ Γ x p = 0 := by
  apply Real.smoothTransition.zero_of_nonpos
  have H := (le_div_iff₀ hρ).mpr h
  have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 15/16) H 2
  linarith

private theorem distanceCutoff_chart {Q : Type} {Γ e₁ e₂ : ℝ → Q → ℝ³}
    {L d ρ lam : ℝ} (hL : 0 < L) (p : Q) (hf : IsFramedCurve lam (Γ · p) (e₁ · p) (e₂ · p))
    (hper : Periodic (Γ · p) L ∧ Periodic (e₁ · p) L ∧ Periodic (e₂ · p) L)
    (hd : IsTubeRadius L (Γ · p) d) (s : ℝ) {z : ℝ²} (hz : ‖z‖ < d) :
    distanceCutoff ρ Γ (tubePoint (Γ · p) (e₁ · p) (e₂ · p) s z) p = matchingCutoff ρ z := by
  unfold distanceCutoff
  rw [chart_distance hL hf hper hd s hz]
  rfl

private theorem boundedFamily_pull {Q E : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ} {M : ℕ → ℝ} {K : Set P}
    {W : Set Q} {g : ℝ → P → E} (hg : IsBoundedFamily n M K g)
    (hK : UniqueDiffOn ℝ K) (hW : UniqueDiffOn ℝ W) (A : Q →ᴬ[ℝ] P)
    (hA : MapsTo A W K) (hAn : ‖A.contLinear‖ ≤ 1) :
    IsBoundedFamily n M W (fun s q ↦ g s (A q)) := by
  let J := (ContinuousLinearMap.id ℝ ℝ).toContinuousAffineMap.prodMap A
  have hJ : MapsTo J (univ ×ˢ W) (univ ×ˢ K) := fun _ h ↦ ⟨mem_univ _,hA h.2⟩
  have hJn : ‖J.contLinear‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w ↦ ?_
    change ‖(w.1,A.contLinear w.2)‖ ≤ 1 * ‖w‖
    rw [one_mul,Prod.norm_def,Prod.norm_def]
    exact max_le_max le_rfl ((A.contLinear.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) hAn))
  refine ⟨hg.smooth.comp J.contDiff.contDiffOn hJ,fun k hk x hx ↦ ?_⟩
  exact (affine_iterated_bound J (uniqueDiffOn_univ.prod hK) (uniqueDiffOn_univ.prod hW)
    hJ hx (hg.smooth.of_le (by simp))).trans
      ((mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hJn)).trans
        (hg.bound k hk (J x) (hJ hx)))

private theorem isTubeFamily_pull {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    {L m : ℝ} {n : ℕ} {M : ℕ → ℝ} {K : Set P} {W : Set Q} {lam : P → ℝ} {Γ e₁ e₂ : ℝ → P → ℝ³}
    (hF : IsTubeFamily L n M m K lam Γ e₁ e₂) (hK : UniqueDiffOn ℝ K) (hW : UniqueDiffOn ℝ W)
    (A : Q →ᴬ[ℝ] P) (hA : MapsTo A W K) (hAn : ‖A.contLinear‖ ≤ 1) :
    IsTubeFamily L n M m W (lam ∘ A) (fun s q ↦ Γ s (A q)) (fun s q ↦ e₁ s (A q)) (fun s q ↦ e₂ s (A q)) :=
  ⟨fun _ h ↦ hF.framed _ (hA h),fun _ h ↦ hF.periodic _ (hA h),fun _ h ↦ hF.chord _ (hA h),
    boundedFamily_pull hF.curve hK hW A hA hAn, boundedFamily_pull hF.fst hK hW A hA hAn,
    boundedFamily_pull hF.snd hK hW A hA hAn⟩

private def directions {n : ℕ} (u : Fin n → P) : Sequence →L[ℝ] P :=
  ∑ i : Fin n, (lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 1 i.val).smulRight (u i)

private theorem directions_apply {n : ℕ} (u : Fin n → P) (a : Sequence) :
    directions u a = ∑ i : Fin n, a i.val • u i := by
  simp only [directions,_root_.sum_apply,smulRight_apply]
  rfl

private theorem directions_norm {n : ℕ} (u : Fin n → P) (hu : ∀ i, ‖u i‖ ≤ 1) :
    ‖directions u‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun a ↦ ?_
  rw [directions_apply,one_mul]
  calc
    _ ≤ ∑ i : Fin n, ‖a i.val • u i‖ := norm_sum_le _ _
    _ ≤ ∑ i : Fin n, ‖a i.val‖ := Finset.sum_le_sum fun i _ ↦ by
      rw [norm_smul]
      exact mul_le_of_le_one_right (norm_nonneg _) (hu i)
    _ = ∑ l ∈ Finset.range n, ‖a l‖ := Fin.sum_univ_eq_sum_range (fun l ↦ ‖a l‖) n
    _ ≤ ‖a‖ := by
      have ha := a.memℓp.summable (by norm_num : 0 < (1 : ENNReal).toReal)
      rw [lp.norm_eq_tsum_rpow (by norm_num : 0 < (1 : ENNReal).toReal)]
      simpa using ha.sum_le_tsum (Finset.range n) (fun i _ ↦ Real.rpow_nonneg (norm_nonneg (a i)) _)

private theorem directions_single {n : ℕ} (u : Fin n → P) (i : Fin n) (a : ℝ) :
    directions u (lp.single 1 i.val a) = a • u i := by
  rw [directions_apply,Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    rw [lp.single_apply_ne _ _ _ (by exact fun h ↦ hj (Fin.ext h)),zero_smul]
  · simp

private def translatedDirections {n : ℕ} (p : P) (u : Fin n → P) : Sequence →ᴬ[ℝ] P :=
  (directions u).toContinuousAffineMap + ContinuousAffineMap.const ℝ Sequence p

set_option maxHeartbeats 600000 in
private theorem fiberDeriv_eq_slice {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    {K : Set Q} {G : Fiber × Q → ℝ³} {d : ℝ} {a : Fiber} {p : Q}
    (hG : ContDiffOn ℝ ∞ G (tubeDomain d ×ˢ K)) (ha : a ∈ tubeDomain d) (hp : p ∈ K) :
    fiberDeriv G (tubeDomain d) K (a,p) = fderiv ℝ (fun z ↦ G (z,p)) a := by
  have hU : IsOpen (tubeDomain d) := isOpen_univ.prod isOpen_ball
  have hdiff : DifferentiableWithinAt ℝ G (tubeDomain d ×ˢ K) (a,p) :=
    hG.differentiableOn (by simp) (a,p) ⟨ha,hp⟩
  have hmap : MapsTo (fun z : Fiber ↦ (z,p)) (tubeDomain d) (tubeDomain d ×ˢ K) :=
    fun _ hb ↦ ⟨hb,hp⟩
  have hD : HasFDerivWithinAt (fun z : Fiber ↦ G (z,p))
      (fiberDeriv G (tubeDomain d) K (a,p)) (tubeDomain d) a :=
    hdiff.hasFDerivWithinAt.comp a (hasFDerivAt_prodMk_left a p).hasFDerivWithinAt hmap
  exact (hD.hasFDerivAt (hU.mem_nhds ha)).fderiv.symm

set_option maxHeartbeats 800000 in
private theorem distanceCutoff_smooth {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    {L d ρ C D : ℝ} {K : Set Q} {lam : Q → ℝ} {Γ e₁ e₂ : ℝ → Q → ℝ³}
    (hL : 0 < L) (hρ : 0 < ρ) (hrd : ρ ≤ d) (hK : Convex ℝ K) (hKu : UniqueDiffOn ℝ K)
    (hfr : ∀ p ∈ K, IsFramedCurve (lam p) (Γ · p) (e₁ · p) (e₂ · p))
    (hper : ∀ p ∈ K, Periodic (Γ · p) L ∧ Periodic (e₁ · p) L ∧ Periodic (e₂ · p) L)
    (hΓ : ContDiffOn ℝ ∞ (uncurry Γ) (univ ×ˢ K))
    (hd : ∀ p ∈ K, IsTubeRadius L (Γ · p) d)
    (hG : JetBound 2 (tubeDomain d ×ˢ K) (tubeMap Γ e₁ e₂) C)
    (hInv : ∀ q ∈ tubeDomain d ×ˢ K, ∃ e : Fiber ≃L[ℝ] ℝ³,
        fiberDeriv (tubeMap Γ e₁ e₂) (tubeDomain d) K q = (e : Fiber →L[ℝ] ℝ³) ∧
        ‖(e.symm : ℝ³ →L[ℝ] Fiber)‖ ≤ D) :
    ContDiffOn ℝ ∞ (uncurry (distanceCutoff ρ Γ)) (univ ×ˢ K) := by
  obtain ⟨_,_,hLocal⟩ := local_inverse_jet (H := Fiber) (X := ℝ³) (P := Q) 1 (D := D) hG.nonneg
  intro p hp
  have hset (O : Set (ℝ³ × Q)) (hO : IsOpen O) (hpO : p ∈ O) :
      O ∩ (univ ×ˢ K) =ᶠ[𝓝 p] univ ×ˢ K := by
    filter_upwards [hO.mem_nhds hpO] with q hq
    exact ⟨fun h ↦ h.2,fun h ↦ ⟨hq,h⟩⟩
  by_cases hn : infDist p.1 (range (Γ · p.2)) < d
  · obtain ⟨a,ha,hea⟩ := (tubePoint_bijOn (hfr p.2 hp.2) hL (hper p.2 hp.2).1
      (hd p.2 hp.2)).surjOn hn
    have haU : a ∈ tubeDomain d := ⟨mem_univ _,ha.2⟩
    have hv : forward (tubeMap Γ e₁ e₂) (a,p.2) = p := Prod.ext hea rfl
    obtain ⟨O,hO,hpO,I,_,hI,hIs,hEq,_⟩ := hLocal (isOpen_univ.prod isOpen_ball)
      (convex_univ.prod (convex_ball _ _)) hK hKu haU hp.2 hG hInv
    rw [hv] at hpO
    let Z (q : ℝ³ × Q) := (I q).1.2
    have hZ : ContDiffOn ℝ ∞ Z (O ∩ univ ×ˢ K) := hIs.fst.snd
    have he : EqOn (uncurry (distanceCutoff ρ Γ)) (matchingCutoff ρ ∘ Z) (O ∩ univ ×ˢ K) := by
      intro q hq
      have h := hEq q hq
      have heP : (I q).2 = q.2 := congrArg Prod.snd h
      have heX : tubePoint (Γ · (I q).2) (e₁ · (I q).2) (e₂ · (I q).2) (I q).1.1 (I q).1.2 = q.1 :=
        congrArg Prod.fst h
      change distanceCutoff ρ Γ q.1 q.2 = matchingCutoff ρ (I q).1.2
      rw [← heP,← heX]
      exact distanceCutoff_chart hL _ (hfr _ (hI hq).2) (hper _ (hI hq).2) (hd _ (hI hq).2)
        _ (mem_ball_zero_iff.mp (hI hq).1.2)
    exact ((((Matching.cutoff_smooth ρ).comp_contDiffOn hZ).congr he) p ⟨hpO,hp⟩).congr_set (hset O hO hpO)
  · let a := 15/16 * ρ
    have ha : a < d := (by dsimp only [a]; linarith : a < ρ).trans_le hrd
    obtain ⟨O,hO,hpO,hsep⟩ := separated_neighborhood hL hΓ (fun p hp ↦ (hper p hp).1)
      (p := p) hp.2 (a := a) (fun s ↦ ha.trans_le ((le_of_not_gt hn).trans
        (by simpa only [dist_eq_norm] using infDist_le_dist_of_mem (x := p.1) (mem_range_self (f := (Γ · p.2)) s))))
    have he : EqOn (uncurry (distanceCutoff ρ Γ)) (fun _ ↦ (0:ℝ)) (O ∩ univ ×ˢ K) := by
      intro q hq
      apply distanceCutoff_zero hρ
      apply (le_infDist (range_nonempty _)).mpr
      rintro _ ⟨s,rfl⟩
      exact (hsep q ⟨hq.2,hq.1⟩ s).le.trans_eq (dist_eq_norm _ _).symm
    exact ((contDiffOn_const.congr he) p ⟨hpO,hp⟩).congr_set (hset O hO hpO)

set_option maxHeartbeats 1200000 in
/-- The cutoff construction has bounds uniform over the normed parameter space
when the parameter domain is an interval times an open convex set. -/
theorem tube_cutoff_family_uniform {L m : ℝ} (hL : 0 < L) (hm : 0 < m) (M : ℕ → ℝ) :
    ∃ d > 0, ∀ k : ℕ, ∃ C ≥ 0,
    ∀ {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {T ρ : ℝ} {V : Set P}
      {lam : ℝ × P → ℝ} {Γ e₁ e₂ : ℝ → ℝ × P → ℝ³},
    0 < T → 0 < ρ → ρ ≤ d → IsOpen V → Convex ℝ V →
    IsTubeFamily L (k+3) M m (Icc 0 T ×ˢ V) lam Γ e₁ e₂ →
    ∃ u : ℝ³ → ℝ × P → ℝ, ContDiffOn ℝ ∞ (uncurry u) (univ ×ˢ (Icc 0 T ×ˢ V)) ∧
      (∀ p ∈ Icc 0 T ×ˢ V, ∀ x, ((∀ s, ρ ≤ ‖x - Γ s p‖) → u x p = 0) ∧
        ∀ s, ‖x - Γ s p‖ ≤ 7/8 * ρ → u x p = 1) ∧
      ∀ n ≤ k, ∀ x, ∀ p ∈ Icc 0 T ×ˢ V,
        ‖iteratedFDerivWithin ℝ n (uncurry u) (univ ×ˢ (Icc 0 T ×ˢ V)) (x,p)‖ ≤ C * (ρ^n)⁻¹ := by
  obtain ⟨r,hr,hRadius⟩ := uniform_radius (P := ℝ × Sequence) hL hm M
  obtain ⟨R,hR,hR₁,D,hInv⟩ := tube_deriv_invertible (P := ℝ × Sequence) hL hm M
  obtain ⟨b,hb,hcut⟩ := tube_cutoff (P := ℝ × Sequence) hL hm M
  let d := min (min r R) b
  refine ⟨d,lt_min (lt_min hr hR) hb,?_⟩
  intro k
  obtain ⟨C,hC⟩ := hcut k
  refine ⟨|C|,abs_nonneg _,?_⟩
  intro P _ _ T ρ V lam Γ e₁ e₂ hT hρ hρd hV hVC hF
  let K := Icc 0 T ×ˢ V
  have hKu : UniqueDiffOn ℝ K := (uniqueDiffOn_Icc hT).prod hV.uniqueDiffOn
  have hKC : Convex ℝ K := (convex_Icc 0 T).prod hVC
  have hρr : ρ ≤ r := hρd.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hρR : ρ ≤ R := hρd.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hρb : ρ ≤ b := hρd.trans (min_le_right _ _)
  let u := distanceCutoff ρ Γ
  have pull (A : Sequence →ᴬ[ℝ] P) (hAn : ‖A.contLinear‖ ≤ 1) :
      IsTubeFamily L (k+3) M m (Icc 0 T ×ˢ (A ⁻¹' V))
        (lam ∘ ((ContinuousLinearMap.id ℝ ℝ).toContinuousAffineMap.prodMap A))
        (fun s z ↦ Γ s (z.1,A z.2)) (fun s z ↦ e₁ s (z.1,A z.2)) (fun s z ↦ e₂ s (z.1,A z.2)) := by
    let J := (ContinuousLinearMap.id ℝ ℝ).toContinuousAffineMap.prodMap A
    have hJ : ‖J.contLinear‖ ≤ 1 := by
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w ↦ ?_
      change ‖(w.1,A.contLinear w.2)‖ ≤ 1 * ‖w‖
      rw [one_mul,Prod.norm_def,Prod.norm_def]
      exact max_le_max le_rfl ((A.contLinear.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) hAn))
    exact isTubeFamily_pull hF hKu ((uniqueDiffOn_Icc hT).prod (hV.preimage A.continuous).uniqueDiffOn)
      J (fun _ hz ↦ ⟨hz.1,hz.2⟩) hJ
  have hrad {p : ℝ × P} (hp : p ∈ K) {a : ℝ} (ha : a ∈ Ioc 0 r) :
      IsTubeRadius L (Γ · p) a := by
    let A := ContinuousAffineMap.const ℝ Sequence p.2
    have hu := (uniqueDiffOn_Icc hT).prod (hV.preimage A.continuous).uniqueDiffOn
    exact hRadius (N := k+3) (by omega) hu (pull A (by simp [A])) (p.1,0) ⟨hp.1,hp.2⟩ a ha
  obtain ⟨B,hB,hForward⟩ := tubeMap_jet (P := ℝ × P) (k+3) M (hρR.trans hR₁)
  have hG := hForward hKu hF
  have hI : ∀ q ∈ tubeDomain ρ ×ˢ K, ∃ e : Fiber ≃L[ℝ] ℝ³,
      fiberDeriv (tubeMap Γ e₁ e₂) (tubeDomain ρ) K q = (e : Fiber →L[ℝ] ℝ³) ∧
      ‖(e.symm : ℝ³ →L[ℝ] Fiber)‖ ≤ D := by
    rintro ⟨a,p⟩ hp
    let A := ContinuousAffineMap.const ℝ Sequence p.2
    let W := Icc 0 T ×ˢ (A ⁻¹' V)
    let Γ' (s : ℝ) (z : ℝ × Sequence) := Γ s (z.1,A z.2)
    let e₁' (s : ℝ) (z : ℝ × Sequence) := e₁ s (z.1,A z.2)
    let e₂' (s : ℝ) (z : ℝ × Sequence) := e₂ s (z.1,A z.2)
    have hW : UniqueDiffOn ℝ W := (uniqueDiffOn_Icc hT).prod (hV.preimage A.continuous).uniqueDiffOn
    have hFW := pull A (by simp [A])
    have hpos : (p.1,0) ∈ W := ⟨hp.2.1,hp.2.2⟩
    obtain ⟨e,he,hEn⟩ := shrink_inverse hρR (hInv (N := k+3) (by omega) hW hFW) (a,(p.1,0)) ⟨hp.1,hpos⟩
    obtain ⟨_,_,hForward'⟩ := tubeMap_jet (P := ℝ × Sequence) (k+3) M (hρR.trans hR₁)
    have hG' : ContDiffOn ℝ ∞ (tubeMap Γ' e₁' e₂') (tubeDomain ρ ×ˢ W) :=
      (hForward' hW hFW).smooth
    rw [fiberDeriv_eq_slice hG' hp.1 hpos] at he
    exact ⟨e,(fiberDeriv_eq_slice hG.smooth hp.1 hp.2).trans he,hEn⟩
  have hus := distanceCutoff_smooth hL hρ le_rfl hKC hKu hF.framed hF.periodic hF.curve.smooth
    (fun p hp ↦ hrad hp ⟨hρ,hρr⟩) (hG.of_le_order (by omega)) hI
  have comparison (A : Sequence →ᴬ[ℝ] P) (hAn : ‖A.contLinear‖ ≤ 1) :
      ∃ w : ℝ³ → ℝ × Sequence → ℝ, ContDiffOn ℝ ∞ (uncurry w) (univ ×ˢ (Icc 0 T ×ˢ (A ⁻¹' V))) ∧
        (∀ z ∈ Icc 0 T ×ˢ (A ⁻¹' V), ∀ x, ((∀ s, ρ ≤ ‖x - Γ s (z.1,A z.2)‖) → w x z = 0) ∧
          ∀ s, ‖x - Γ s (z.1,A z.2)‖ ≤ 7/8 * ρ → w x z = 1) ∧
        (∀ j ≤ k, ∀ x, ∀ z ∈ Icc 0 T ×ˢ (A ⁻¹' V),
          ‖iteratedFDerivWithin ℝ j (uncurry w) (univ ×ˢ (Icc 0 T ×ˢ (A ⁻¹' V))) (x,z)‖ ≤ C * (ρ^j)⁻¹) ∧
        EqOn (uncurry w) (fun y ↦ u y.1 (y.2.1,A y.2.2)) (univ ×ˢ (Icc 0 T ×ˢ (A ⁻¹' V))) := by
    have hFW := pull A hAn
    have ho := hV.preimage A.continuous
    have hW := (uniqueDiffOn_Icc hT).prod ho.uniqueDiffOn
    obtain ⟨w,hw,hchart,hval,hbnd⟩ := hC hρ hρb ((convex_Icc _ _).prod (hVC.affine_preimage A.toAffineMap)) hW hFW
    refine ⟨w,hw,fun z hz x ↦ (hval z hz x).2,hbnd,?_⟩
    rintro ⟨x,z⟩ hz
    let p : ℝ × P := (z.1,A z.2)
    have hp : p ∈ K := ⟨hz.2.1,hz.2.2⟩
    change w x z = distanceCutoff ρ Γ x p
    by_cases hn : infDist x (range (Γ · p)) < ρ
    · obtain ⟨a,ha,hea⟩ := (tubePoint_bijOn (hF.framed p hp) hL (hF.periodic p hp).1
        (hrad hp ⟨hρ,hρr⟩)).surjOn hn
      have haz := mem_ball_zero_iff.mp ha.2
      change tubePoint (Γ · p) (e₁ · p) (e₂ · p) a.1 a.2 = x at hea
      rw [← hea,distanceCutoff_chart hL p (hF.framed p hp) (hF.periodic p hp) (hrad hp ⟨hρ,hρr⟩) a.1 haz]
      exact hchart z hz.2 a.1 a.2 (haz.trans_le hρb)
    · have hdist : ρ ≤ infDist x (range (Γ · p)) := le_of_not_gt hn
      rw [distanceCutoff_zero hρ x p ((by linarith : 15/16 * ρ ≤ ρ).trans hdist)]
      exact (hval z hz.2 x).2.1 fun s ↦ hdist.trans
        (by simpa only [dist_eq_norm] using infDist_le_dist_of_mem (x := x) (mem_range_self (f := (Γ · p)) s))
  refine ⟨u,hus,?_,?_⟩
  · intro p hp x
    let A := ContinuousAffineMap.const ℝ Sequence p.2
    obtain ⟨w,_,hw,_,he⟩ := comparison A (by simp [A])
    have hz : (p.1,(0 : Sequence)) ∈ Icc 0 T ×ˢ (A ⁻¹' V) := ⟨hp.1,hp.2⟩
    have he' : w x (p.1,0) = u x p :=
      he (show (x,(p.1,(0:Sequence))) ∈ univ ×ˢ (Icc 0 T ×ˢ (A ⁻¹' V)) from ⟨mem_univ _,hz⟩)
    rw [← he']
    exact hw _ hz x
  · intro n hn x p hp
    apply ContinuousMultilinearMap.opNorm_le_bound (mul_nonneg (abs_nonneg _) (by positivity))
    intro v
    let a (i : Fin n) : P := ‖v i‖⁻¹ • (v i).2.2
    have ha (i : Fin n) : ‖a i‖ ≤ 1 := by
      simp only [a,norm_smul,Real.norm_eq_abs,abs_inv,abs_norm]
      by_cases h : ‖v i‖ = 0
      · simp [h]
      · exact (mul_le_mul_of_nonneg_left ((_root_.norm_snd_le (v i).2).trans (_root_.norm_snd_le (v i))) (inv_nonneg.mpr (norm_nonneg _))).trans_eq
          (inv_mul_cancel₀ h)
    let A := translatedDirections p.2 a
    have hAl : A.contLinear = directions a := by simp [A,translatedDirections]
    have hAn : ‖A.contLinear‖ ≤ 1 := hAl.symm ▸ directions_norm a ha
    obtain ⟨w,_,_,hw,he⟩ := comparison A hAn
    let W := Icc 0 T ×ˢ (A ⁻¹' V)
    let J := (ContinuousLinearMap.id ℝ ℝ³).toContinuousAffineMap.prodMap
      ((ContinuousLinearMap.id ℝ ℝ).toContinuousAffineMap.prodMap A)
    have hJ : MapsTo J (univ ×ˢ W) (univ ×ˢ K) := fun _ hz ↦ ⟨mem_univ _,hz.2.1,hz.2.2⟩
    let z : ℝ³ × ℝ × Sequence := (x,p.1,0)
    have hz : z ∈ univ ×ˢ W := ⟨mem_univ _,hp.1,by simpa [z,W,A,translatedDirections] using hp.2⟩
    have hJz : J z = (x,p) := by ext <;> simp [J,z,A,translatedDirections]
    let m (i : Fin n) : ℝ³ × ℝ × Sequence := ((v i).1,(v i).2.1,lp.single 1 i.val ‖v i‖)
    have hm' (i : Fin n) : ‖m i‖ ≤ ‖v i‖ := by
      have hsingle : ‖lp.single (E := fun _ : ℕ ↦ ℝ) 1 i.val ‖v i‖‖ = ‖v i‖ := by
        rw [lp.norm_single (by norm_num : (0 : ENNReal) < 1),Real.norm_eq_abs,abs_norm]
      rw [show ‖m i‖ = max ‖(v i).1‖ (max ‖(v i).2.1‖
        ‖lp.single (E := fun _ : ℕ ↦ ℝ) 1 i.val ‖v i‖‖) from rfl,hsingle]
      exact max_le (_root_.norm_fst_le _) (max_le ((_root_.norm_fst_le _).trans (_root_.norm_snd_le _)) le_rfl)
    have hJm (i : Fin n) : J.contLinear (m i) = v i := by
      change ((v i).1,(v i).2.1,A.contLinear (lp.single 1 i.val ‖v i‖)) = v i
      rw [hAl]
      rw [directions_single]
      have h : ‖v i‖ • a i = (v i).2.2 := by
        by_cases h0 : ‖v i‖ = 0
        · simp [norm_eq_zero.mp h0,a]
        · simp [a,smul_smul,mul_inv_cancel₀ h0]
      rw [h]
    have hW : UniqueDiffOn ℝ ((univ : Set ℝ³) ×ˢ W) :=
      uniqueDiffOn_univ.prod ((uniqueDiffOn_Icc hT).prod (hV.preimage A.continuous).uniqueDiffOn)
    have hcomp := affine_iterated (f := uncurry u) (n := n) J (uniqueDiffOn_univ.prod hKu) hW hJ hz (hus.of_le (by simp))
    have hjets := (he.iteratedFDerivWithin n hz).trans hcomp
    rw [hJz] at hjets
    have hev := congrArg (fun D : (ℝ³ × ℝ × Sequence) [×n]→L[ℝ] ℝ ↦ D m) hjets
    rw [ContinuousMultilinearMap.compContinuousLinearMap_apply,show (fun i ↦ J.contLinear (m i)) = v from funext hJm] at hev
    rw [← hev]
    exact (ContinuousMultilinearMap.le_of_opNorm_le ((hw n hn x (p.1,0) hz.2).trans
      (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))) m).trans
        (mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) (fun i _ ↦ hm' i)) (by positivity))

end GPFilament.CycleWave

end
