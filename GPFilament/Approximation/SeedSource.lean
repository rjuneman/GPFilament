/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.SeedField
public import GPFilament.Approximation.CutSourceTube
import GPFilament.Approximation.SlabRescale
import GPFilament.Approximation.TubeStepPhase
import GPFilament.Approximation.TubeStepSlab
public import GPFilament.Approximation.TubeStepCoordinates
public import GPFilament.Approximation.CurveStepBounds
import GPFilament.Approximation.CutSourceTubeAux

/-! # The initial source and its fast-time estimates -/

@[expose] public noncomputable section

open Set Metric Function ContinuousLinearMap Filter
open scoped ContDiff Topology

namespace GPFilament.Seed

open ProfileUpdate PhaseKernel SymbolCalculus TubeComparison TubeStep TubeCutoff
open ModulationTime CurveStep

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

theorem normalized_psi {w : ℝ → ℝ} {y : ℝ²} (hy : 2 ≤ ‖y‖) {κ Ξ F : ℂ} :
    F / (Complex.I * (Complex.exp κ * (GLSolvability.vortex w y + coreCut y*Ξ) * Complex.exp
      ((1-coreCut y : ℝ)*(Ξ/GLSolvability.vortex w y)))) =
      (F / Complex.exp (κ+(1-coreCut y : ℝ)*(Ξ/GLSolvability.vortex w y))) /
        (Complex.I*GLSolvability.vortex w y) := by
  rw [coreCut_zero hy]
  simp only [Complex.ofReal_zero,zero_mul,add_zero,sub_zero,Complex.ofReal_one,one_mul,div_div,Complex.exp_add]
  congr 1
  ring

theorem normalized_residual {w : ℝ → ℝ} {y : ℝ²} (hy : 2 ≤ ‖y‖) {κ F : ℂ}
    {Ξ : ℝ² → ℂ} :
    F / (Complex.I * (Complex.exp κ * innerFactor w Ξ y)) =
      (F / Complex.exp (κ+logPart w Ξ y)) / (Complex.I * GLSolvability.vortex w y) := by
  unfold innerFactor logPart
  simpa only [mul_assoc] using (normalized_psi (κ := κ) (Ξ := Ξ y) (F := F) (w := w) hy)

theorem norm_addUnit : ‖addUnit‖ ≤ 1 := by
  refine addUnit.opNorm_le_bound zero_le_one fun t ↦ ?_
  change ‖((t,()) : ℝ × Unit)‖ ≤ 1 * ‖t‖
  simp [Prod.norm_def]

private theorem slice_slab_bound {T : ℝ} (hT : 0 < T) {F : ℝ³ → ℝ × Unit → ℝ}
    {x : ℝ³} {t : ℝ} (ht : t ∈ Icc 0 T) (k : ℕ)
    (hF : ContDiffOn ℝ ∞ (uncurry F) (univ ×ˢ tubeTimes T)) :
    ‖iteratedFDerivWithin ℝ k (uncurry fun x t ↦ F x (t,())) (univ ×ˢ Icc 0 T) (x,t)‖ ≤
      ‖iteratedFDerivWithin ℝ k (uncurry F) (univ ×ˢ tubeTimes T) (x,t,())‖ := by
  let A := (fst ℝ ℝ³ ℝ).prod (addUnit.comp (snd ℝ ℝ³ ℝ))
  have hA : ‖A‖ ≤ 1 := by
    refine A.opNorm_le_bound zero_le_one fun z ↦ ?_
    change max ‖z.1‖ ‖addUnit z.2‖ ≤ 1*‖z‖
    rw [one_mul]
    exact max_le (norm_fst_le z) ((addUnit.le_opNorm _).trans
      ((mul_le_of_le_one_left (norm_nonneg _) norm_addUnit).trans (norm_snd_le z)))
  have hMap : MapsTo A (univ ×ˢ Icc 0 T) (univ ×ˢ tubeTimes T) :=
    fun z hz ↦ ⟨hz.1,hz.2,mem_univ _⟩
  have H := affine_iterated_bound (n := k) A.toContinuousAffineMap
    (uniqueDiffOn_univ.prod (time_unique hT)) (uniqueDiffOn_univ.prod (uniqueDiffOn_Icc hT))
    hMap (show (x,t) ∈ univ ×ˢ Icc 0 T from ⟨mem_univ _,ht⟩) (hF.of_le (by simp))
  exact H.trans (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hA))

theorem lift_velocity {T : ℝ} (hT : 0 < T) {N : ℕ} {M : ℕ → ℝ} {f : ℝ → ℝ → ℝ³}
    (h : IsBoundedFamily (N+1) M (Icc 0 T) f) :
    IsBoundedFamily N (fun j ↦ max (M j) (orderBound M (j+1))) (tubeTimes T)
      (fun s v ↦ fderivWithin ℝ (fun p : ℝ × Unit ↦ f s p.1) (tubeTimes T) v (1,0)) := by
  let pr := fst ℝ ℝ Unit
  have hm : MapsTo pr (tubeTimes T) (Icc 0 T) := fun _ hq ↦ hq.1
  have he (s : ℝ) (v : ℝ × Unit) (hv : v ∈ tubeTimes T) :
      fderivWithin ℝ (fun p : ℝ × Unit ↦ f s p.1) (tubeTimes T) v (1,0) =
        derivWithin (f s) (Icc 0 T) v.1 := by
    have H := ((time_slice h.smooth s) _ hv.1).differentiableWithinAt (by simp)
    change fderivWithin ℝ ((f s) ∘ Prod.fst) (tubeTimes T) v (1,0) = _
    rw [(H.hasFDerivWithinAt.comp v pr.hasFDerivAt.hasFDerivWithinAt hm).fderivWithin
      (time_unique hT v hv)]
    exact fderivWithin_derivWithin
  have bounds (j : ℕ) (hj : j ≤ N) : IsBoundedFamily j (fun _ ↦ orderBound M (j+1))
      (tubeTimes T) (fun s v ↦ fderivWithin ℝ (fun p : ℝ × Unit ↦ f s p.1) (tubeTimes T) v (1,0)) := by
    have hj' : j+1 ≤ N+1 := by omega
    have H := family_rate hT (family_orderBound (finite_family_mono h hj' (fun _ _ ↦ le_rfl)))
    refine family_congr (pull_family pr.toContinuousAffineMap (norm_fst_le ..) hm (time_unique hT)
      (uniqueDiffOn_Icc hT) (family_of_jet H)) (fun z hz ↦ he z.1 z.2 hz.2)
  exact ⟨(bounds N le_rfl).smooth,fun j hj z hz ↦ ((bounds j hj).bound j le_rfl z hz).trans (le_max_right _ _)⟩

theorem lift_tube {L T m₀ : ℝ} (hT : 0 < T) {n : ℕ} {M : ℕ → ℝ}
    {lam : ℝ → ℝ} {γ e₁ e₂ : ℝ → ℝ → ℝ³} (h : IsTubeFamily L n M m₀ (Icc 0 T) lam γ e₁ e₂) :
    IsTubeFamily L n (fun j ↦ max (M j) (orderBound M (j+1))) m₀ (tubeTimes T) (lam ∘ Prod.fst)
      (fun s v ↦ γ s v.1) (fun s v ↦ e₁ s v.1) (fun s v ↦ e₂ s v.1) := by
  let pr := fst ℝ ℝ Unit
  have hm : MapsTo pr (tubeTimes T) (Icc 0 T) := fun _ hq ↦ hq.1
  have pull {f : ℝ → ℝ → ℝ³} (hf : IsBoundedFamily n M (Icc 0 T) f) :=
    finite_family_mono (pull_family pr.toContinuousAffineMap (norm_fst_le ..) hm (time_unique hT)
      (uniqueDiffOn_Icc hT) hf) le_rfl (fun j _ ↦ le_max_left (M j) (orderBound M (j+1)))
  exact ⟨fun _ ht ↦ h.framed _ ht.1,fun _ ht ↦ h.periodic _ ht.1,fun _ ht ↦ h.chord _ ht.1,
    pull h.curve,pull h.fst,pull h.snd⟩

private theorem slow_eps_powers {ε : ℝ} (hε : 0 < ε) (J : ℕ) :
    ε^(J+1)*ε^(-((J:ℝ)-1)) = ε^2 ∧ ε^(J+1)*ε^(-((J:ℝ)-3)-2) = ε^2 := by
  constructor
  · rw [← Real.rpow_natCast ε,← Real.rpow_add hε]
    rw [show ((J+1 : ℕ) : ℝ) + -((J:ℝ)-1) = ((2:ℕ):ℝ) by push_cast; ring,Real.rpow_natCast]
  · rw [← Real.rpow_natCast ε,← Real.rpow_add hε]
    rw [show ((J+1 : ℕ) : ℝ) + (-((J:ℝ)-3)-2) = ((2:ℕ):ℝ) by push_cast; ring,Real.rpow_natCast]

set_option maxHeartbeats 1000000 in
theorem slow_source_bounds {w : ℝ → ℝ} (hw : IsVortexProfile w) {L m₀ : ℝ}
    (hL : 0 < L) (hm₀ : 0 < m₀) (M : ℕ → ℝ) :
    ∃ d > 0, ∀ n J : ℕ, n+4 ≤ J → ∃ k p : ℕ, ∃ C ≥ 1,
      ∀ {ε R T ϱ G : ℝ} {lam : ℝ → ℝ} {γ e₁ e₂ : ℝ → ℝ → ℝ³}
        {κ Ξ : Family ℝ} {U : ℝ³ → ℝ → ℂ} {χ : ℝ³ → ℝ → ℝ},
      0 < T → ε ≤ 1/2 → 0 < ϱ → ε*R = 5*ϱ/4 →
      ε*R ≤ d → |Real.log ε| ≤ G → IsStageScale G ε R (Icc 0 T) →
      IsTubeFamily L (k+3) M m₀ (Icc 0 T) lam γ e₁ e₂ →
      IsSmallBackground w k G ε (Icc 0 T) R κ Ξ →
      ContDiffOn ℝ ∞ (uncurry U) (univ ×ˢ Icc 0 T) →
      ContDiffOn ℝ ∞ (uncurry χ) (univ ×ˢ Icc 0 T) →
      (∀ x, ∀ t ∈ Icc 0 T, U x t = 0 →
        ∀ᶠ q in 𝓝[univ ×ˢ Icc 0 T] (x,t), uncurry χ q = 1) →
      let X (v : ℝ × ℝ) (y : ℝ²) := tubePoint (γ · v.2) (e₁ · v.2) (e₂ · v.2) v.1 (ε • y)
      (∀ v ∈ uSet (Icc 0 T), ∀ y ∈ ball 0 R,
        U (X v y) v.2 = Complex.exp (κ v y)*innerFactor w (Ξ v) y ∧
        χ (X v y) v.2 = matchingCutoff 8 y) →
      IsFieldSymbol w k (G*ε^(J+1)) (J-3) (J-1) (uSet (Icc 0 T)) R
        (fun v y ↦ gpResidual ε T U (X v y) v.2 / Complex.exp (κ v y+logPart w (Ξ v) y)) →
      let H (x : ℝ³) (t : ℝ) := (cutResidual ε T χ U x t).im
      let F := cutSource ε T χ U
      ContDiffOn ℝ ∞ (uncurry H) (univ ×ˢ Icc 0 T) ∧ ContDiffOn ℝ ∞ (uncurry F) (univ ×ˢ Icc 0 T) ∧
      ∀ j ≤ n, ∀ x, ∀ t ∈ Icc 0 T, (∃ s, ‖x-γ s t‖ ≤ ϱ) →
        ‖iteratedFDerivWithin ℝ j (uncurry F) (univ ×ˢ Icc 0 T) (x,t)‖ ≤ ε^2*(C*G^p) ∧
        ‖iteratedFDerivWithin ℝ j (uncurry H) (univ ×ˢ Icc 0 T) (x,t)‖ ≤ ε^2*(C*G^p) := by
  let M' (j : ℕ) := max (M j) (orderBound M (j+1))
  obtain ⟨ds,hds,hSrc⟩ := cut_source_tube (P := Unit) hL hm₀ M' hw
  obtain ⟨dr,hdr,hRad⟩ := uniform_radius (P := ℝ) hL hm₀ M
  refine ⟨min ds dr,lt_min hds hdr,?_⟩
  intro n J hJ
  have hJ' : (n:ℝ)+4 ≤ J := by exact_mod_cast hJ
  obtain ⟨k,p,C,hSrc⟩ := hSrc (n+1) ((J:ℝ)-3) ((J:ℝ)-1)
    (by push_cast; linarith) (by push_cast; linarith)
  refine ⟨k,p+2,3*max 1 C,by linarith [le_max_left 1 C],?_⟩
  intro ε R T ϱ G lam γ e₁ e₂ hκ hΞ U χ hT hε' hϱ heR hd hLog hScale hTube hBg hU hχ hz X hField hErr H F
  let K := tubeTimes T
  have hε := hScale.scales.2.1
  have hG := hScale.scales.1
  have hR := hScale.scales.2.2.2.1
  have hKu := time_unique hT
  let pr := fst ℝ ℝ Unit
  have hpr : MapsTo pr K (Icc 0 T) := fun _ ht ↦ ht.1
  have hs : IsStageScale G ε R K := ⟨hScale.convex.prod convex_univ,hKu,hScale.scales⟩
  let κ (v : ℝ × (ℝ × Unit)) := hκ (leave v)
  let Ξ (v : ℝ × (ℝ × Unit)) := hΞ (leave v)
  have hBg' : IsSmallBackground w k G ε K R κ Ξ :=
    background_affine pr.toContinuousAffineMap (norm_fst_le ..) hpr hScale.unique hKu hBg
  let γ' (s : ℝ) (v : ℝ × Unit) := γ s v.1
  let e₁' (s : ℝ) (v : ℝ × Unit) := e₁ s v.1
  let e₂' (s : ℝ) (v : ℝ × Unit) := e₂ s v.1
  have hVel : ∀ f ∈ ({γ',e₁',e₂'} : Set (ℝ → ℝ × Unit → ℝ³)),
      IsBoundedFamily k M' K (fun s v ↦ (1:ℝ)⁻¹ • fderivWithin ℝ (f s) K v (1,0)) := by
    intro f hf
    rcases (by simpa only [mem_insert_iff,mem_singleton_iff] using hf : f = γ' ∨ f = e₁' ∨ f = e₂') with rfl|rfl|rfl
    · simpa only [inv_one,one_smul] using lift_velocity hT (finite_family_mono hTube.curve (by omega : k+1 ≤ k+3) (fun _ _ ↦ le_rfl))
    · simpa only [inv_one,one_smul] using lift_velocity hT (finite_family_mono hTube.fst (by omega : k+1 ≤ k+3) (fun _ _ ↦ le_rfl))
    · simpa only [inv_one,one_smul] using lift_velocity hT (finite_family_mono hTube.snd (by omega : k+1 ≤ k+3) (fun _ _ ↦ le_rfl))
  let D : Set ℝ² := {y | 5 < ‖y‖ ∧ ‖y‖ < R}
  have hD : IsOpen D := (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  let E (v : ℝ × (ℝ × Unit)) (y : ℝ²) :=
    gpResidual ε T U (X (leave v) y) v.2.1 / (Complex.I * U (X (leave v) y) v.2.1)
  have he (v : ℝ × (ℝ × Unit)) (hv : v ∈ uSet K) (y : ℝ²) (hy : y ∈ D) :
      E v y = GLSolvability.psi w
        (fun y ↦ gpResidual ε T U (X (leave v) y) v.2.1 / Complex.exp (κ v y+logPart w (Ξ v) y)) y := by
    have hval : U (X (leave v) y) v.2.1 = Complex.exp (κ v y)*innerFactor w (Ξ v) y :=
      (hField (leave v) (leave_maps T hv) y (mem_ball_zero_iff.mpr hy.2)).1
    unfold E
    rw [hval]
    exact normalized_residual (by linarith [hy.1])
  have h₁ := pull_symbol leave.toContinuousAffineMap
    (show ‖leave.toContinuousAffineMap.contLinear‖ ≤ 1 from norm_leave) (leave_maps T)
    (uniqueDiffOn_univ.prod hKu) (uniqueDiffOn_univ.prod hScale.unique) hD
    (restrict_normal hErr.phase hD (fun y hy ↦ ⟨by linarith [hy.1],hy.2⟩))
  have h₂ := pull_symbol leave.toContinuousAffineMap
    (show ‖leave.toContinuousAffineMap.contLinear‖ ≤ 1 from norm_leave) (leave_maps T)
    (uniqueDiffOn_univ.prod hKu) (uniqueDiffOn_univ.prod hScale.unique) hD
    (restrict_normal hErr.amplitude hD (fun y hy ↦ ⟨by linarith [hy.1],hy.2⟩))
  have h₁' := CutSourceTube.symbol_congr h₁ (fun v hv y hy ↦ congrArg Complex.re (he v hv y hy))
  have h₂' := CutSourceTube.symbol_congr h₂ (fun v hv y hy ↦ congrArg Complex.im (he v hv y hy))
  have hUF (v : ℝ × (ℝ × Unit)) (hv : v ∈ uSet K) (y : ℝ²) (hy : y ∈ ball 0 R) :
      U (X (leave v) y) v.2.1 = Complex.exp (κ v y)*innerFactor w (Ξ v) y ∧
        χ (X (leave v) y) v.2.1 = matchingCutoff 8 y := hField (leave v) (leave_maps T hv) y hy
  have htr := hSrc (c := 1) (R := R) (T := T) (K := univ) (B₁ := G*ε^(J+1)) (B₂ := G*ε^(J+1))
    (κ := κ) (Ξ := Ξ) (U := fun _ ↦ U) (χ := fun _ ↦ χ) (Or.inl rfl) hT hε'
    (hd.trans (min_le_left _ _)) hLog hs (lift_tube hT hTube) hVel hBg'
  simp only [one_mul,div_one] at htr
  specialize htr hUF h₁' h₂'
  have hSmooth := cut_source_smooth hε hT hU hχ hz
  have hHs : ContDiffOn ℝ ∞ (uncurry H) (univ ×ˢ Icc 0 T) :=
    Complex.imCLM.contDiff.comp_contDiffOn hSmooth.1
  have hFs : ContDiffOn ℝ ∞ (uncurry F) (univ ×ˢ Icc 0 T) := hSmooth.2.1
  refine ⟨hHs,hFs,?_⟩
  intro j hj x t ht hx
  have hdist : infDist x (range (γ · t)) < ε*R := by
    obtain ⟨s,hs⟩ := hx
    refine (infDist_le_dist_of_mem (mem_range_self s)).trans_lt ?_
    rw [dist_eq_norm,heR]
    linarith
  have hrad := hRad (by omega : 2 ≤ k+3) hScale.unique hTube t ht (ε*R)
    ⟨mul_pos hε (by linarith),hd.trans (min_le_right _ _)⟩
  obtain ⟨q,hq,hqx⟩ := (tubePoint_bijOn (hTube.framed t ht) hL (hTube.periodic t ht).1 hrad).surjOn hdist
  let y : ℝ² := ε⁻¹ • q.2
  have hy : ε • y = q.2 := by dsimp [y]; rw [smul_smul,mul_inv_cancel₀ hε.ne',one_smul]
  have hn : ε*‖y‖ = ‖q.2‖ := by simpa only [norm_smul,Real.norm_of_nonneg hε.le] using congrArg norm hy
  have hny : y ∈ ball 0 R := mem_ball_zero_iff.mpr
    (lt_of_mul_lt_mul_left (by rw [hn]; exact mem_ball_zero_iff.mp hq.2) hε.le)
  let v : ℝ × (ℝ × Unit) := (q.1,t,())
  have hv : v ∈ uSet K := ⟨mem_univ _,ht,mem_univ _⟩
  have hxy : X (leave v) y = x := by dsimp only [X,v,leave_apply]; rw [hy]; exact hqx
  have hRaw := (htr v hv y hny).2 j (by omega)
  change ‖iteratedFDerivWithin ℝ j (uncurry fun x (u : ℝ × Unit) ↦ H x u.1)
      (univ ×ˢ K) (X (leave v) y,v.2)‖ ≤ _ ∧ _ ∧
    ‖iteratedFDerivWithin ℝ j (uncurry fun x (u : ℝ × Unit) ↦ F x u.1)
      (univ ×ˢ K) (X (leave v) y,v.2)‖ ≤ _ at hRaw
  rw [hxy] at hRaw
  have slice {f : ℝ³ → ℝ → ℝ} (hf : ContDiffOn ℝ ∞ (uncurry f) (univ ×ˢ Icc 0 T)) :
      ‖iteratedFDerivWithin ℝ j (uncurry f) (univ ×ˢ Icc 0 T) (x,t)‖ ≤
        ‖iteratedFDerivWithin ℝ j (uncurry fun x (u : ℝ × Unit) ↦ f x u.1) (univ ×ˢ K) (x,(t,()))‖ :=
    slice_slab_bound hT ht j (slab_smooth hpr hf)
  obtain ⟨hPowH,hPowF⟩ := slow_eps_powers hε J
  have hC : C*G^p ≤ max 1 C*G^p := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  have hCf : 0 ≤ max 1 C*G^p := by positivity
  have hb (a : ℝ) (ha : a ≤ 3*G) (ha₀ : 0 ≤ a) :
      C*G^p*(G*ε^2*a) ≤ ε^2*(3*max 1 C*G^(p+2)) := by
    calc
      _ ≤ (max 1 C*G^p)*(G*ε^2*(3*G)) :=
        mul_le_mul hC (mul_le_mul_of_nonneg_left ha (by positivity)) (by positivity) hCf
      _ = _ := by rw [pow_add]; ring
  refine ⟨(slice hFs).trans (hRaw.2.2.trans ?_), (slice hHs).trans (hRaw.1.trans ?_)⟩
  · rw [mul_assoc G, hPowF, mul_assoc G, hPowH]
    ring_nf
    have H' := hb (2+|Real.log ε|) (by linarith) (by positivity)
    ring_nf at H'
    exact H'
  · rw [mul_assoc G, hPowH]
    simpa only [mul_one] using hb 1 (by linarith) zero_le_one

end GPFilament.Seed
