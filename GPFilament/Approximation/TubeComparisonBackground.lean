/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.TubeComparisonSlices
public import GPFilament.Approximation.UpdateBounds

/-! # Background bounds under dressing and restriction to a tube slice -/

@[expose] public noncomputable section

open Set Metric Function
open scoped ContDiff

namespace GPFilament.TubeComparison

open SymbolCalculus PhaseKernel ProfileUpdate

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

variable {P Q : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q]

theorem field_add {w : ℝ → ℝ} {S : Set Q} {R B C p q : ℝ} {n : ℕ}
    {f g : Q → ℝ² → ℂ} (hS : UniqueDiffOn ℝ S)
    (hf : IsFieldSymbol w n B p q S R f) (hg : IsFieldSymbol w n C p q S R g) :
    IsFieldSymbol w n (B+C) p q S R (f+g) := by
  refine ⟨hf.core.add hS isOpen_ball hg.core, ?_, ?_⟩
  · exact symbol_congr (hf.phase.add hS (annulus_open R) hg.phase) (fun _ _ ↦ by
      simp only [uncurry,GLSolvability.psi,Pi.add_apply,add_div,Complex.add_re])
  · exact symbol_congr (hf.amplitude.add hS (annulus_open R) hg.amplitude) (fun _ _ ↦ by
      simp only [uncurry,GLSolvability.psi,Pi.add_apply,add_div,Complex.add_im])

theorem field_mono {w : ℝ → ℝ} {S : Set Q} {R B C p q : ℝ} {m n : ℕ}
    {f : Q → ℝ² → ℂ} (h : IsFieldSymbol w m B p q S R f) (hn : n ≤ m) (hB : B ≤ C) :
    IsFieldSymbol w n C p q S R f :=
  ⟨h.core.mono hn hB,h.phase.mono hn hB,h.amplitude.mono hn hB⟩

theorem field_congr {w : ℝ → ℝ} {S : Set Q} {R B p q : ℝ} {n : ℕ}
    {f g : Q → ℝ² → ℂ} (h : IsFieldSymbol w n B p q S R f) (hR : 5 ≤ R)
    (he : ∀ v ∈ S, ∀ y ∈ ball 0 R, f v y = g v y) :
    IsFieldSymbol w n B p q S R g := by
  refine ⟨symbol_congr h.core (fun z hz ↦ he z.1 hz.1 z.2
    (ball_subset_ball hR hz.2)), ?_, ?_⟩
  · exact symbol_congr h.phase (fun z hz ↦ by
      change ((f z.1 z.2 / _ : ℂ).re) = ((g z.1 z.2 / _ : ℂ).re)
      rw [he z.1 hz.1 z.2 (mem_ball_zero_iff.mpr hz.2.2)])
  · exact symbol_congr h.amplitude (fun z hz ↦ by
      change ((f z.1 z.2 / _ : ℂ).im) = ((g z.1 z.2 / _ : ℂ).im)
      rw [he z.1 hz.1 z.2 (mem_ball_zero_iff.mpr hz.2.2)])

theorem dressed_background {w : ℝ → ℝ} {K : Set P} {ε R G H : ℝ} {n : ℕ}
    {κ Ξ μ Θ : Family P} (hs : IsStageScale G ε R K)
    (hbg : IsSmallBackground w n H ε K R κ Ξ)
    (hμ : Smooth K (ball 0 R) μ)
    (hre : IsSymbol n (ε^2*G) 0 (uSet K) (ball 0 R) (fun v y ↦ (μ v y).re))
    (hn : ∀ j, IsSymbol n (ε^2*G) 0 (uSet K) (ball 0 R) (normalDeriv j μ))
    (ha : IsSymbol n (ε*G) 0 (uSet K) (ball 0 R) (alongDeriv μ))
    (hp : ∀ u, ‖u‖ ≤ 1 → IsSymbol n (ε*G) 0 (uSet K) (ball 0 R) (paramDeriv K u μ))
    (hΘ : IsFieldSymbol w n (ε^2*G) 0 0 (uSet K) R Θ) :
    IsSmallBackground w n (H+G^2) ε K R (κ+μ) (Ξ+Θ) := by
  obtain ⟨hG,hε,hεG,hR,hRε,_,_⟩ := hs.scales
  have hG₀ : 0 ≤ G := by linarith
  have hε₁ : ε ≤ 1 := (le_mul_of_one_le_right hε.le hG).trans hεG
  have hS : UniqueDiffOn ℝ (uSet K) := uniqueDiffOn_univ.prod hs.unique
  have hB : 0 ≤ ε^2*G := by positivity
  have hrate : ε^2*G*(1+R) ≤ ε*G^2 := by
    calc
      _ = (ε*G)*(ε*(1+R)) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left hRε (by positivity)).trans_eq (by ring)
  have lower {V : Set ℝ²} {f : (ℝ × P) → ℝ² → ℝ}
      (hV : V ⊆ ball 0 R) (hf : IsSymbol n (ε^2*G) 0 (uSet K) V f) :
      IsSymbol n (ε*G^2) (-1) (uSet K) V f := by
    have H := hf.weaken (p' := -1) hB (by linarith : 0 ≤ R) hV
    refine H.mono le_rfl ?_
    simpa only [sub_neg_eq_add,zero_add,max_eq_left (show (0:ℝ) ≤ 1 by norm_num),Real.rpow_one] using hrate
  have hnrate : ε^2*G ≤ ε*G^2 := by
    have H : 1 ≤ 1+R := by linarith
    exact (le_mul_of_one_le_right hB H).trans hrate
  have hprate : ε*G ≤ G^2 :=
    (mul_le_of_le_one_left hG₀ hε₁).trans (le_self_pow₀ hG (by norm_num))
  have hRe := (hbg.modulus.add hS isOpen_ball (lower Subset.rfl hre)).mono le_rfl
    (le_of_eq (by ring : ε*H+ε*G^2=ε*(H+G^2)))
  have ht : IsFieldSymbol w n (ε*G^2) 0 (-1) (uSet K) R Θ := ⟨
    hΘ.core.mono le_rfl hnrate,hΘ.phase.mono le_rfl hnrate,
    lower (fun y hy ↦ mem_ball_zero_iff.mpr hy.2) hΘ.amplitude⟩
  have hF := field_add hS hbg.correction ht
  have hD (u : P) (i : Direction) (A B : ℝ)
      (h₁ : IsSymbol n A 0 (uSet K) (ball 0 R) (D K u i κ))
      (h₂ : IsSymbol n B 0 (uSet K) (ball 0 R) (D K u i μ)) :
      IsSymbol n (A+B) 0 (uSet K) (ball 0 R) (D K u i (κ+μ)) :=
    symbol_congr (h₁.add hS isOpen_ball h₂) (fun z hz ↦ (D_add hs.unique isOpen_ball hbg.smooth hμ hz.1 hz.2 u i).symm)
  refine ⟨hbg.smooth.add hμ, symbol_congr hRe (fun _ _ ↦ (Complex.add_re _ _).symm),
    fun j ↦ ?_, ?_, fun u hu ↦ ?_, ?_⟩
  · exact (hD 0 (.normal j) _ _ (hbg.normal j) ((hn j).mono le_rfl hnrate)).mono le_rfl
      (le_of_eq (by ring))
  · exact hD 0 .along _ _ hbg.along (ha.mono le_rfl hprate)
  · exact hD u .time _ _ (hbg.param u hu) ((hp u hu).mono le_rfl hprate)
  · have hb : ε*H+ε*G^2 ≤ ε*(H+G^2) := le_of_eq (by ring)
    exact ⟨hF.core.mono le_rfl hb,hF.phase.mono le_rfl hb,hF.amplitude.mono le_rfl hb⟩

theorem endpoint_paramDeriv {K : Set P} {T A σ : ℝ} {V : Set ℝ²}
    {f : Family (ℝ × (P × ℝ))} (hK : UniqueDiffOn ℝ (Icc 0 T ×ˢ K))
    (hσ : σ ∈ Icc 0 A) (hf : Smooth (Icc 0 T ×ˢ (K ×ˢ Icc 0 A)) V f)
    {v : ℝ × (ℝ × P)} (hv : v ∈ uSet (Icc 0 T ×ˢ K)) {y : ℝ²} (hy : y ∈ V) (u : ℝ × P) :
    paramDeriv (Icc 0 T ×ˢ K) u (fun v y ↦ f (endpoint σ v) y) v y =
      paramDeriv (Icc 0 T ×ˢ (K ×ˢ Icc 0 A)) (u.1,u.2,0) f (endpoint σ v) y := by
  let S := Icc 0 T ×ˢ K
  let S' := Icc 0 T ×ˢ (K ×ˢ Icc 0 A)
  let a := endpointParam (P := P) σ
  let g (x : ℝ × (P × ℝ)) := f (v.1,x) y
  have hsection : ContDiff ℝ ∞ (fun x : ℝ × (P × ℝ) ↦ (v.1,x)) :=
    contDiff_const.prodMk contDiff_id
  have hsectionMap : MapsTo (fun x ↦ (v.1,x)) S' (uSet S') :=
    fun _ hx ↦ ⟨mem_univ _,hx⟩
  have hg : ContDiffOn ℝ ∞ g S' :=
    (smooth_section_right (f := f) hf hy).comp hsection.contDiffOn hsectionMap
  have hm : MapsTo a S S' := fun _ hx ↦ ⟨hx.1,hx.2,hσ⟩
  have h := (hg (a v.2) (hm hv.2)).differentiableWithinAt (by simp)
  have H := (h.hasFDerivWithinAt.comp v.2 a.hasFDerivAt.hasFDerivWithinAt hm).fderivWithin (hK v.2 hv.2)
  exact congrArg (fun L : (ℝ × P) →L[ℝ] ℂ ↦ L u) H

section

attribute [local irreducible] endpoint

set_option maxHeartbeats 2000000 in
theorem endpoint_background {w : ℝ → ℝ} {K : Set P} {T A σ R B ε : ℝ} {n : ℕ}
    {κ Ξ : Family (ℝ × (P × ℝ))} (hT : 0 < T) (hA : 0 < A) (hK : UniqueDiffOn ℝ K)
    (hσ : σ ∈ Icc 0 A) (hf : IsSmallBackground w n B ε (Icc 0 T ×ˢ (K ×ˢ Icc 0 A)) R κ Ξ) :
    IsSmallBackground w n B ε (Icc 0 T ×ˢ K) R
      (fun v y ↦ κ (endpoint (P := P) σ v) y) (fun v y ↦ Ξ (endpoint (P := P) σ v) y) := by
  have hS : UniqueDiffOn ℝ (Icc 0 T ×ˢ K) := (uniqueDiffOn_Icc hT).prod hK
  have hS' : UniqueDiffOn ℝ (Icc 0 T ×ˢ (K ×ˢ Icc 0 A)) :=
    (uniqueDiffOn_Icc hT).prod (hK.prod (uniqueDiffOn_Icc hA))
  let S := uSet (Icc 0 T ×ˢ K)
  let S' := uSet (Icc 0 T ×ˢ (K ×ˢ Icc 0 A))
  have hm : MapsTo (endpoint (P := P) σ) S S' := endpoint_map hσ
  have hn : ‖(endpoint (P := P) σ).contLinear‖ ≤ 1 := endpoint_norm (P := P) σ
  have hSu : UniqueDiffOn ℝ S := uniqueDiffOn_univ.prod hS
  have hSu' : UniqueDiffOn ℝ S' := uniqueDiffOn_univ.prod hS'
  have hb : IsOpen (ball (0 : ℝ²) R) := isOpen_ball
  have pull {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
      {C p : ℝ} {f : (ℝ × (ℝ × (P × ℝ))) → ℝ² → F}
      (h : IsSymbol n C p (uSet (Icc 0 T ×ˢ (K ×ˢ Icc 0 A))) (ball 0 R) f) :
      IsSymbol n C p (uSet (Icc 0 T ×ˢ K)) (ball 0 R) (fun v y ↦ f (endpoint (P := P) σ v) y) :=
    pull_symbol (S := S) (S' := S') (f := f) (endpoint (P := P) σ) hn hm hSu hSu' hb h
  constructor
  · exact endpoint_smooth (K := K) (T := T) (f := κ) hσ hf.smooth
  · exact pull (f := fun v y ↦ (κ v y).re) hf.modulus
  · intro j
    exact pull (f := normalDeriv j κ) (hf.normal j)
  · refine symbol_congr (pull (f := alongDeriv κ) hf.along) ?_
    intro z _
    simp only [uncurry,alongDeriv,endpoint_apply]
  · intro u hu
    have hu' : ‖(u.1,u.2,(0:ℝ))‖ ≤ 1 := by simpa [Prod.norm_def] using hu
    let g := paramDeriv (Icc 0 T ×ˢ (K ×ˢ Icc 0 A)) (u.1,u.2,0) κ
    have hg := pull (f := g) (hf.param (u.1,u.2,0) hu')
    have he : EqOn (uncurry (fun v y ↦ g (endpoint (P := P) σ v) y))
        (uncurry (paramDeriv (Icc 0 T ×ˢ K) u (fun v y ↦ κ (endpoint σ v) y)))
        (uSet (Icc 0 T ×ˢ K) ×ˢ ball 0 R) := by
      intro z hz
      exact (endpoint_paramDeriv (K := K) (f := κ) hS hσ hf.smooth hz.1 hz.2 u).symm
    exact symbol_congr hg he
  · exact pull_field (S := S) (S' := S') (f := Ξ) (endpoint (P := P) σ) hn hm hSu hSu' hf.correction

end

end GPFilament.TubeComparison
