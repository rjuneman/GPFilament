/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.SeedFamilyTime
public import GPFilament.Approximation.SeedSource
import GPFilament.Approximation.CutSourceTubeAux

/-! # The joint source bounds near the seed tube -/

@[expose] public noncomputable section

open Set Metric Function Filter
open scoped ContDiff Topology

namespace GPFilament.SeedFamily

open PhaseKernel ProfileUpdate SymbolCalculus TubeComparison CycleFamily CurveStep ModulationTime

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
local notation "Q" => ℝ × (ℝ × P)

private theorem seed_eps_powers {ε : ℝ} (hε : 0 < ε) (J : ℕ) :
    ε^(J+1)*ε^(-((J:ℝ)-1)) = ε^2 ∧ ε^(J+1)*ε^(-((J:ℝ)-3)-2) = ε^2 := by
  constructor
  · rw [← Real.rpow_natCast ε,← Real.rpow_add hε]
    rw [show ((J+1 : ℕ) : ℝ) + -((J:ℝ)-1) = ((2:ℕ):ℝ) by push_cast; ring,Real.rpow_natCast]
  · rw [← Real.rpow_natCast ε,← Real.rpow_add hε]
    rw [show ((J+1 : ℕ) : ℝ) + (-((J:ℝ)-3)-2) = ((2:ℕ):ℝ) by push_cast; ring,Real.rpow_natCast]

set_option maxHeartbeats 1500000 in
theorem slow_family_source_bounds {w : ℝ → ℝ} (hw : IsVortexProfile w) {L m₀ : ℝ}
    (hL : 0 < L) (hm₀ : 0 < m₀) (M : ℕ → ℝ) :
    ∃ d > 0, ∀ n J : ℕ, n+4 ≤ J → ∃ k p : ℕ, ∃ C ≥ 1,
      ∀ {V : Set P} {ε R T ϱ G : ℝ} {lam : ℝ × P → ℝ} {γ e₁ e₂ : ℝ → ℝ × P → ℝ³}
        {κ Ξ : Family (ℝ × P)} {U : P → ℝ³ → ℝ → ℂ} {χ : P → ℝ³ → ℝ → ℝ},
      IsOpen V → 0 < T → ε ≤ 1/2 → 0 < ϱ → ε*R = 5*ϱ/4 →
      ε*R ≤ d → |Real.log ε| ≤ G →
      let K := Icc 0 T ×ˢ V
      IsStageScale G ε R K → IsTubeFamily L (k+3) M m₀ K lam γ e₁ e₂ →
      IsSmallBackground w k G ε K R κ Ξ →
      let X (v : Q) (y : ℝ²) := tubePoint (γ · v.2) (e₁ · v.2) (e₂ · v.2) v.1 (ε • y)
      (∀ v ∈ uSet K, ∀ y ∈ ball 0 R,
        U v.2.2 (X v y) v.2.1 = Complex.exp (κ v y)*innerFactor w (Ξ v) y ∧
        χ v.2.2 (X v y) v.2.1 = matchingCutoff 8 y) →
      IsFieldSymbol w k (G*ε^(J+1)) (J-3) (J-1) (uSet K) R
        (fun v y ↦ gpResidual ε T (U v.2.2) (X v y) v.2.1 / Complex.exp (κ v y+logPart w (Ξ v) y)) →
      let H (x : ℝ³) (v : ℝ × P) := (cutResidual ε T (χ v.2) (U v.2) x v.1).im
      let F (x : ℝ³) (v : ℝ × P) := cutSource ε T (χ v.2) (U v.2) x v.1
      ∀ j ≤ n, ∀ x, ∀ v ∈ K, (∃ s, ‖x-γ s v‖ ≤ ϱ) →
        ‖iteratedFDerivWithin ℝ j (uncurry F) (univ ×ˢ K) (x,v)‖ ≤ ε^2*(C*G^p) ∧
        ‖iteratedFDerivWithin ℝ j (uncurry H) (univ ×ˢ K) (x,v)‖ ≤ ε^2*(C*G^p) ∧
        ‖iteratedFDerivWithin ℝ j
          (uncurry fun x v ↦ fderivWithin ℝ (H x) K v (1,0)) (univ ×ˢ K) (x,v)‖ ≤ ε^2*(C*G^p) := by
  let M' (j : ℕ) := max (M j) (orderBound M (j+1))
  obtain ⟨ds,hds,hSrc⟩ := cut_source_tube (P := P) hL hm₀ M' hw
  obtain ⟨dr,hdr,hRad⟩ := TubeCutoff.uniform_radius (P := ℝ × P) hL hm₀ M
  refine ⟨min ds dr,lt_min hds hdr,?_⟩
  intro n J hJ
  have hJ' : (n:ℝ)+4 ≤ J := by exact_mod_cast hJ
  obtain ⟨k,p,C,hSrc⟩ := hSrc n ((J:ℝ)-3) ((J:ℝ)-1) (by linarith) (by linarith)
  refine ⟨k,p+2,3*max 1 C,by linarith [le_max_left 1 C],?_⟩
  intro V ε R T ϱ G lam γ e₁ e₂ κ Ξ U χ ho hT hε' hϱ heR hd hLog K hScale hTube hBg X hField hErr H F j hj x v hv hx
  have hε := hScale.scales.2.1
  have hG := hScale.scales.1
  have hR := hScale.scales.2.2.2.1
  have hu : UniqueDiffOn ℝ V := ho.uniqueDiffOn
  have hVel : ∀ f ∈ ({γ,e₁,e₂} : Set (ℝ → ℝ × P → ℝ³)),
      IsBoundedFamily k M' K (fun s v ↦ (1:ℝ)⁻¹ • fderivWithin ℝ (f s) K v (1,0)) := by
    have H {f : ℝ → ℝ × P → ℝ³} (hf : IsBoundedFamily (k+3) M K f) (j : ℕ) (hj : j ≤ k) :
        IsBoundedFamily j (fun _ ↦ M' j) K (fun s v ↦ (1:ℝ)⁻¹ • fderivWithin ℝ (f s) K v (1,0)) := by
      have hb : 0 ≤ orderBound M (j+1) := orderBound_nonneg _ _
      have h := CurveStep.finite_family_mono hf (show j+1 ≤ k+3 by omega)
        (fun _ hi ↦ le_orderBound M hi)
      simpa only [inv_one,one_smul] using (family_of_jet
        ((time_family_rate hT hu (jet_of_family hb h)).mono (le_max_right _ _)))
    intro f hf
    rcases (by simpa only [mem_insert_iff,mem_singleton_iff] using hf : f = γ ∨ f = e₁ ∨ f = e₂) with rfl|rfl|rfl
    · exact CurveStep.orderwise_family (H hTube.curve)
    · exact CurveStep.orderwise_family (H hTube.fst)
    · exact CurveStep.orderwise_family (H hTube.snd)
  let D : Set ℝ² := {y | 5 < ‖y‖ ∧ ‖y‖ < R}
  have hD : IsOpen D := (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  let E (v : Q) (y : ℝ²) := gpResidual ε T (U v.2.2) (X v y) v.2.1 / (Complex.I * U v.2.2 (X v y) v.2.1)
  have he (v : Q) (hv : v ∈ uSet K) (y : ℝ²) (hy : y ∈ D) :
      E v y = GLSolvability.psi w
        (fun y ↦ gpResidual ε T (U v.2.2) (X v y) v.2.1 / Complex.exp (κ v y+logPart w (Ξ v) y)) y := by
    unfold E
    rw [(hField v hv y (mem_ball_zero_iff.mpr hy.2)).1]
    exact Seed.normalized_residual (by linarith [hy.1])
  have h₁ := restrict_normal hErr.phase hD (fun y hy ↦ ⟨by linarith [hy.1],hy.2⟩)
  have h₂ := restrict_normal hErr.amplitude hD (fun y hy ↦ ⟨by linarith [hy.1],hy.2⟩)
  have h₁' := CutSourceTube.symbol_congr h₁ (fun v hv y hy ↦ congrArg Complex.re (he v hv y hy))
  have h₂' := CutSourceTube.symbol_congr h₂ (fun v hv y hy ↦ congrArg Complex.im (he v hv y hy))
  have hTub : IsTubeFamily L (k+3) M' m₀ K lam γ e₁ e₂ :=
    ⟨hTube.framed,hTube.periodic,hTube.chord,
      CurveStep.finite_family_mono hTube.curve le_rfl (fun _ _ ↦ le_max_left _ _),
      CurveStep.finite_family_mono hTube.fst le_rfl (fun _ _ ↦ le_max_left _ _),
      CurveStep.finite_family_mono hTube.snd le_rfl (fun _ _ ↦ le_max_left _ _)⟩
  have htr := hSrc (c := 1) (U := U) (χ := χ) (B₁ := G*ε^(J+1)) (B₂ := G*ε^(J+1))
    (Or.inl rfl) hT hε'
    (hd.trans (min_le_left _ _)) hLog hScale hTub hVel hBg
  simp only [one_mul,div_one] at htr
  specialize htr hField h₁' h₂'
  have hdist : infDist x (range (γ · v)) < ε*R := by
    obtain ⟨s,hs⟩ := hx
    refine (infDist_le_dist_of_mem (mem_range_self s)).trans_lt ?_
    rw [dist_eq_norm,heR]
    linarith
  have hrad := hRad (by omega : 2 ≤ k+3) hScale.unique hTube v hv (ε*R)
    ⟨mul_pos hε (by linarith),hd.trans (min_le_right _ _)⟩
  obtain ⟨q,hq,hqx⟩ := (tubePoint_bijOn (hTube.framed v hv) hL (hTube.periodic v hv).1 hrad).surjOn hdist
  let y : ℝ² := ε⁻¹ • q.2
  have hy : ε • y = q.2 := by dsimp [y]; rw [smul_smul,mul_inv_cancel₀ hε.ne',one_smul]
  have hn : ε*‖y‖ = ‖q.2‖ := by simpa only [norm_smul,Real.norm_of_nonneg hε.le] using congrArg norm hy
  have hny : y ∈ ball 0 R := mem_ball_zero_iff.mpr
    (lt_of_mul_lt_mul_left (by rw [hn]; exact mem_ball_zero_iff.mp hq.2) hε.le)
  have hxy : X (q.1,v) y = x := by dsimp only [X]; rw [hy]; exact hqx
  have hraw := (htr (q.1,v) ⟨mem_univ _,hv⟩ y hny).2 j hj
  change ‖iteratedFDerivWithin ℝ j (uncurry H) (univ ×ˢ K) (X (q.1,v) y,v)‖ ≤ _ ∧
    ‖iteratedFDerivWithin ℝ j (uncurry fun x v ↦ fderivWithin ℝ (H x) K v (1,0)) (univ ×ˢ K)
      (X (q.1,v) y,v)‖ ≤ _ ∧ ‖iteratedFDerivWithin ℝ j (uncurry F) (univ ×ˢ K) (X (q.1,v) y,v)‖ ≤ _ at hraw
  rw [hxy] at hraw
  obtain ⟨hPowH,hPowF⟩ := seed_eps_powers hε J
  have hC : C*G^p ≤ max 1 C*G^p := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  have hb (a : ℝ) (ha : a ≤ 3*G) (ha₀ : 0 ≤ a) :
      C*G^p*(G*ε^2*a) ≤ ε^2*(3*max 1 C*G^(p+2)) := by
    calc
      _ ≤ (max 1 C*G^p)*(G*ε^2*(3*G)) :=
        mul_le_mul hC (mul_le_mul_of_nonneg_left ha (by positivity)) (by positivity) (by positivity)
      _ = _ := by rw [pow_add]; ring
  have hH : C*G^p*(G*ε^(J+1)*ε^(-((J:ℝ)-1))) ≤ ε^2*(3*max 1 C*G^(p+2)) := by
    rw [mul_assoc G,hPowH]
    simpa only [mul_one] using hb 1 (by linarith) zero_le_one
  refine ⟨hraw.2.2.trans ?_,hraw.1.trans hH,hraw.2.1.trans hH⟩
  rw [mul_assoc G,hPowF,mul_assoc G,hPowH]
  ring_nf
  have H' := hb (2+|Real.log ε|) (by linarith) (by positivity)
  ring_nf at H'
  exact H'

set_option maxHeartbeats 1000000 in
theorem fast_family_source_bounds {T T' c ϱ B : ℝ} {V : Set P} {n : ℕ}
    {F H : P → ℝ³ → ℝ → ℝ} {γ : ℝ → ℝ × P → ℝ³}
    (ho : IsOpen V) (hT : 0 < T) (hc : 0 < c) (hc₁ : c ≤ 1) (ht : c*T' = T)
    (hF : IsSmoothSlabFamily V T F) (hH : IsSmoothSlabFamily V T H)
    (h : let K := Icc 0 T ×ˢ V
      let F₀ := fun x (v : ℝ × P) ↦ F v.2 x v.1
      let H₀ := fun x (v : ℝ × P) ↦ H v.2 x v.1
      ∀ j ≤ n, ∀ x, ∀ v ∈ K, (∃ s, ‖x-γ s v‖ ≤ ϱ) →
        ‖iteratedFDerivWithin ℝ j (uncurry F₀) (univ ×ˢ K) (x,v)‖ ≤ B ∧
        ‖iteratedFDerivWithin ℝ j (uncurry H₀) (univ ×ˢ K) (x,v)‖ ≤ B ∧
        ‖iteratedFDerivWithin ℝ j
          (uncurry fun x v ↦ fderivWithin ℝ (H₀ x) K v (1,0)) (univ ×ˢ K) (x,v)‖ ≤ B) :
    let F' := fun p x τ ↦ F p x (c*τ)
    let H' := fun p x τ ↦ H p x (c*τ)
    ∀ q n₀, q+n₀ ≤ n → ∀ j ≤ q, ∀ p ∈ V, ∀ a : Fin j → P, (∀ i, ‖a i‖ ≤ 1) →
      ∀ l ≤ n₀, ∀ x, ∀ τ ∈ Icc 0 T', (∃ s, ‖x-γ s (c*τ,p)‖ ≤ ϱ) →
      ‖iteratedFDerivWithin ℝ l (uncurry (paramJet V F' j a p)) (univ ×ˢ Icc 0 T') (x,τ)‖ ≤ B ∧
      ‖iteratedFDerivWithin ℝ l (uncurry (paramJet V H' j a p)) (univ ×ˢ Icc 0 T') (x,τ)‖ ≤ B ∧
      ‖iteratedFDerivWithin ℝ l (uncurry (slabRate T' (paramJet V H' j a p))) (univ ×ˢ Icc 0 T') (x,τ)‖ ≤ c*B := by
  intro F' H' q n₀ hn j hj p hp a ha l hl x τ hτ hx
  have hT' : 0 < T' := pos_of_mul_pos_right (ht ▸ hT) hc.le
  let K := Icc 0 T ×ˢ V
  let K' := Icc 0 T' ×ˢ V
  let D := (univ : Set ℝ³) ×ˢ K
  let D' := (univ : Set ℝ³) ×ˢ K'
  have hu : UniqueDiffOn ℝ V := ho.uniqueDiffOn
  have hD : UniqueDiffOn ℝ D := uniqueDiffOn_univ.prod ((uniqueDiffOn_Icc hT).prod hu)
  have hD' : UniqueDiffOn ℝ D' := uniqueDiffOn_univ.prod ((uniqueDiffOn_Icc hT').prod hu)
  let A := (spatialTimeMap (P := P) c).toContinuousAffineMap
  have hA : ‖A.contLinear‖ ≤ 1 := spatialTimeMap_norm hc.le hc₁
  have hm : MapsTo A D' D := fun _ hz ↦ ⟨hz.1,timeMap_maps hc ht hz.2⟩
  let z : ℝ³ × (ℝ × P) := (x,τ,p)
  have hz : z ∈ D' := ⟨mem_univ _,hτ,hp⟩
  let F₀ (x : ℝ³) (v : ℝ × P) := F v.2 x v.1
  let H₀ (x : ℝ³) (v : ℝ × P) := H v.2 x v.1
  let H₁ (x : ℝ³) (v : ℝ × P) := fderivWithin ℝ (H₀ x) K v (1,0)
  have reindex {f : P → ℝ³ → ℝ → ℝ} (hf : IsSmoothSlabFamily V T f) :
      ContDiffOn ℝ ∞ (uncurry fun x (u : ℝ × P) ↦ f u.2 x u.1) D :=
    hf.comp (show ContDiffOn ℝ ∞ (fun z : ℝ³ × (ℝ × P) ↦ (z.2.2,z.1,z.2.1)) D by fun_prop)
      (fun _ hz ↦ ⟨hz.2.2,hz.1,hz.2.1⟩)
  have hHs := reindex hH
  have h₁s : ContDiffOn ℝ ∞ (uncurry H₁) D := by
    refine (reindex (hH.slabRate hu hT)).congr (fun z hz ↦ ?_)
    exact (slab_time_deriv_eq hT hu hHs z.1 hz.2.1 hz.2.2).symm
  have fast {f : P → ℝ³ → ℝ → ℝ} (hf : IsSmoothSlabFamily V T f) :
      IsSmoothSlabFamily V T' (fun p x τ ↦ f p x (c*τ)) :=
    hf.comp (show ContDiffOn ℝ ∞ (fun z : P × ℝ³ × ℝ ↦ (z.1,z.2.1,c*z.2.2)) _ by fun_prop)
      (fun _ hz ↦ ⟨hz.1,hz.2.1,ModulationTime.mul_mem hc ht hz.2.2⟩)
  have hH' : IsSmoothSlabFamily V T' H' := fast hH
  have hF' : IsSmoothSlabFamily V T' F' := fast hF
  have hb (f : ℝ³ → ℝ × P → ℝ) (hf : ContDiffOn ℝ ∞ (uncurry f) D)
      (hb : ‖iteratedFDerivWithin ℝ (j+l) (uncurry f) D (A z)‖ ≤ B) :
      ‖iteratedFDerivWithin ℝ (j+l) (uncurry f ∘ A) D' z‖ ≤ B :=
    (affine_iterated_bound A hD hD' hm hz (hf.of_le (by simp))).trans
      ((mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hA)).trans hb)
  obtain ⟨hFb,hHb,hRb⟩ := h (j+l) (by omega) x (c*τ,p) (hm hz).2 hx
  refine ⟨(family_slab_jet_le hF' hu hT' hp x hτ j l a ha).trans (hb F₀ (reindex hF) hFb),
    (family_slab_jet_le hH' hu hT' hp x hτ j l a ha).trans (hb H₀ hHs hHb),?_⟩
  have rateEq : EqOn (uncurry (slabRate T' (paramJet V H' j a p)))
      (uncurry (paramJet V (fun p ↦ slabRate T' (H' p)) j a p)) (univ ×ˢ Icc 0 T') :=
    fun z hz ↦ (paramJet_slabRate hH' ho hT' j a hp z.1 hz.2).symm
  rw [rateEq.iteratedFDerivWithin l (show (x,τ) ∈ (univ : Set ℝ³) ×ˢ Icc 0 T' from ⟨mem_univ _,hτ⟩)]
  refine (family_slab_jet_le (hH'.slabRate hu hT') hu hT' hp x hτ j l a ha).trans ?_
  have he : EqOn (uncurry (CurveStep.ambientPhase fun p ↦ slabRate T' (H' p)))
      (fun z ↦ c*(uncurry H₁ ∘ A) z) D' := fun z hz ↦
    fast_slab_rate_eq (f := H₀) hT hc ht hu hHs hz.2.2 z.1 hz.2.1
  rw [he.iteratedFDerivWithin (j+l) hz]
  let L : ℝ →L[ℝ] ℝ := c • ContinuousLinearMap.id ℝ ℝ
  change ‖iteratedFDerivWithin ℝ (j+l) (L ∘ (uncurry H₁ ∘ A)) D' z‖ ≤ _
  have hL : ‖L‖ ≤ c := by
    change ‖c • ContinuousLinearMap.id ℝ ℝ‖ ≤ _
    rw [norm_smul,Real.norm_of_nonneg hc.le]
    exact mul_le_of_le_one_right hc.le ContinuousLinearMap.norm_id_le
  refine (L.norm_iteratedFDerivWithin_comp_left
    ((h₁s.comp A.contDiff.contDiffOn hm) z hz) hD' hz (by simp)).trans ?_
  exact mul_le_mul hL (hb H₁ h₁s hRb) (norm_nonneg _) hc.le

end GPFilament.SeedFamily

end
