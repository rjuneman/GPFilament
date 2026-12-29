/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.CalculusJets
import GPFilament.Phase.Quantitative

/-! # Symbol calculus for fields in the core and on the annulus -/

@[expose] public noncomputable section

open Set Metric Function Filter
open scoped ContDiff Topology

namespace GPFilament

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

variable {Q E : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

namespace SymbolCalculus

open PhaseKernel

theorem prod_eventuallyEq {X : Type} [TopologicalSpace X] {K : Set X}
    {D D' : Set ℝ²} (hD : IsOpen D) (hs : D ⊆ D') (v : X) {y : ℝ²} (hy : y ∈ D) :
    (K ×ˢ D) =ᶠ[𝓝 (v,y)] (K ×ˢ D') := by
  have hO : IsOpen (Prod.snd ⁻¹' D : Set (X × ℝ²)) := hD.preimage continuous_snd
  filter_upwards [hO.mem_nhds (show (v,y) ∈ Prod.snd ⁻¹' D from hy)] with z hz
  exact ⟨fun h ↦ ⟨h.1,hs h.2⟩,fun h ↦ ⟨h.1,hz⟩⟩

omit [NormedSpace ℝ Q] in
theorem rescale_domain_eventuallyEq {K : Set Q} {D D' : Set ℝ²}
    (hD : IsOpen D) (hs : D ⊆ D') (v : Q) {y : ℝ²} (hy : y ∈ D) :
    domain K D y =ᶠ[𝓝 (v,0)] domain K D' y := by
  exact prod_eventuallyEq (hD.preimage (dilateAt (scale y) y).continuous)
    (preimage_mono hs) v (center_mem (K := univ) (mem_univ v) hy).2

theorem restrict_normal {m : ℕ} {B p : ℝ} {K : Set Q} {D D' : Set ℝ²} {f : Q → ℝ² → E}
    (h : IsSymbol m B p K D' f) (hD : IsOpen D) (hs : D ⊆ D') : IsSymbol m B p K D f := by
  refine ⟨h.smooth.mono (prod_mono_right hs),fun v hv y hy n hn ↦ ?_⟩
  change ‖iteratedFDerivWithin ℝ n (uncurry f ∘ rescale y) (domain K D y) (v,0)‖ ≤ _
  rw [iteratedFDerivWithin_congr_set (rescale_domain_eventuallyEq hD hs v hy)]
  exact symbol_bound h hv (hs hy) hn

theorem union_normal {m : ℕ} {B p : ℝ} {K : Set Q} {D D' : Set ℝ²} {f : Q → ℝ² → E}
    (h : IsSymbol m B p K D f) (h' : IsSymbol m B p K D' f)
    (hD : IsOpen D) (hD' : IsOpen D') : IsSymbol m B p K (D ∪ D') f := by
  refine ⟨?_,fun v hv y hy n hn ↦ ?_⟩
  · intro z hz
    rcases hz.2 with hd | hd
    · exact (h.smooth z ⟨hz.1,hd⟩).congr_set (prod_eventuallyEq hD subset_union_left z.1 hd)
    · exact (h'.smooth z ⟨hz.1,hd⟩).congr_set (prod_eventuallyEq hD' subset_union_right z.1 hd)
  · change ‖iteratedFDerivWithin ℝ n (uncurry f ∘ rescale y) (domain K (D ∪ D') y) (v,0)‖ ≤ _
    rcases hy with hd | hd
    · rw [iteratedFDerivWithin_congr_set (rescale_domain_eventuallyEq hD subset_union_left v hd).symm]
      exact symbol_bound h hv hd hn
    · rw [iteratedFDerivWithin_congr_set (rescale_domain_eventuallyEq hD' subset_union_right v hd).symm]
      exact symbol_bound h' hv hd hn

theorem linear {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {m : ℕ} {B p : ℝ} {K : Set Q} {D : Set ℝ²} {f : Q → ℝ² → E}
    (A : E →L[ℝ] F) (hK : UniqueDiffOn ℝ K) (hD : IsOpen D)
    (h : IsSymbol m B p K D f) :
    IsSymbol m (‖A‖*B) p K D (fun v y ↦ A (f v y)) := by
  refine ⟨A.contDiff.comp_contDiffOn h.smooth,fun v hv y hy n hn ↦ ?_⟩
  have hx := center_mem hv hy
  have hf := (smooth_rescale h.smooth y) (v,0) hx
  have H := A.norm_iteratedFDerivWithin_comp_left hf (domain_uniqueDiff hK hD y) hx
    (by simp : (n:ℕ∞ω) ≤ ∞)
  exact H.trans ((mul_le_mul_of_nonneg_left (symbol_bound h hv hy hn) (norm_nonneg _)).trans_eq (by unfold scale; ring))

def psiFactor (w : ℝ → ℝ) (y : ℝ²) : ℂ :=
  (Complex.I * GLSolvability.vortex w y)⁻¹

theorem psiFactor_smooth {w : ℝ → ℝ} (hw : IsVortexProfile w) :
    ContDiffOn ℝ ∞ (psiFactor w) ({0}ᶜ : Set ℝ²) :=
  (contDiff_const.mul hw.toGL.contDiff_vortex).contDiffOn.inv
    (fun _ hy ↦ mul_ne_zero Complex.I_ne_zero (hw.toGL.vortex_ne_zero hy))

theorem psi_family_smooth {w : ℝ → ℝ} (hw : IsVortexProfile w)
    {K : Set Q} {D : Set ℝ²} {f : Q → ℝ² → ℂ}
    (hD : D ⊆ ({0}ᶜ : Set ℝ²)) (hf : ContDiffOn ℝ ∞ (uncurry f) (K ×ˢ D)) :
    ContDiffOn ℝ ∞ (uncurry fun v y ↦ GLSolvability.psi w (f v) y) (K ×ˢ D) := by
  have hs := (psiFactor_smooth hw).comp contDiff_snd.contDiffOn
    (show MapsTo Prod.snd (K ×ˢ D) ({0}ᶜ : Set ℝ²) from fun _ hz ↦ hD hz.2)
  exact (hf.mul hs).congr fun z hz ↦ by
    change GLSolvability.psi w (f z.1) z.2 = f z.1 z.2 * psiFactor w z.2
    exact div_eq_mul_inv _ _

end SymbolCalculus

open SymbolCalculus PhaseKernel

/-- On the overlap of the core and the annulus, dividing by the vortex preserves
a finite collection of derivative bounds. -/
theorem IsFieldSymbol.of_core {w : ℝ → ℝ} (hw : IsVortexProfile w) (m : ℕ) (a b : ℝ) :
    ∃ C : ℝ, ∀ {B R : ℝ} {K : Set Q} {h : Q → ℝ² → ℂ}, UniqueDiffOn ℝ K → 0 ≤ B → 5 ≤ R →
      IsSymbol m B 0 K (Metric.ball 0 5) h →
      IsSymbol m B a K {y | 3 < ‖y‖ ∧ ‖y‖ < R} (fun v y ↦ (GLSolvability.psi w (h v) y).re) →
      IsSymbol m B b K {y | 3 < ‖y‖ ∧ ‖y‖ < R} (fun v y ↦ (GLSolvability.psi w (h v) y).im) →
      IsFieldSymbol w m (C * B) a b K R h := by
  let V := {y : ℝ² | 1 < ‖y‖ ∧ ‖y‖ < 5}
  let T := closedBall (0:ℝ²) 5 \ ball 0 1
  let U := ({0}ᶜ : Set ℝ²)
  have hU : IsOpen U := isClosed_singleton.isOpen_compl
  have hV : IsOpen V := (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hT : IsCompact T := (isCompact_closedBall _ _).diff isOpen_ball
  have hTU : T ⊆ U := by
    intro y hy
    exact fun h0 ↦ hy.2 (by simpa only [mem_singleton_iff.mp h0] using mem_ball_self (by norm_num : (0:ℝ)<1))
  have hVT : V ⊆ T := fun y hy ↦
    ⟨mem_closedBall_zero_iff.mpr hy.2.le,fun hn ↦ hy.1.not_ge (mem_ball_zero_iff.mp hn).le⟩
  have hs := psiFactor_smooth hw
  obtain ⟨M,hM,hm⟩ := compact_model_bound hU hT hTU hs m
  obtain ⟨A,hA⟩ := IsSymbol.of_jets (Q := Q) (E := ℂ) (m := m) (m:ℝ)
  let A₀ := max (A*M) 0
  let mulC : ℂ →L[ℝ] ℂ →L[ℝ] ℂ := ContinuousLinearMap.mul ℝ ℂ
  obtain ⟨C₀,hC₀⟩ := IsSymbol.bilinear (Q := Q) mulC m
  let C₁ := max C₀ 0 * A₀
  let CA (q : ℝ) (L : ℂ →L[ℝ] ℝ) := ‖L‖ * C₁ * 6 ^ max ((m:ℝ)-q) 0
  let C := max 1 (max (CA a Complex.reCLM) (CA b Complex.imCLM))
  refine ⟨C,fun {B R K h} hK hB hR hh hα hβ ↦ ?_⟩
  have hCoef : IsSymbol m A₀ (m:ℝ) K V (fun _ y ↦ psiFactor w y) := by
    apply IsSymbol.mono (hA hK hV (hs.mono (hVT.trans hTU)) ?_) le_rfl (le_max_left _ _)
    intro k hk y hy
    have H := hm k hk y (hVT hy)
    rw [iteratedFDerivWithin_of_isOpen _ hU (hTU (hVT hy))] at H
    exact H.trans (le_mul_of_one_le_right hM
      (Real.one_le_rpow (one_le_scale y) (sub_nonneg.mpr (by exact_mod_cast hk))))
  have hcore := restrict_normal hh hV (fun y hy ↦ mem_ball_zero_iff.mpr hy.2)
  have hψ := hC₀ hK hV hcore hCoef
  have hψ' : IsSymbol m (C₁*B) (m:ℝ) K V (fun v y ↦ GLSolvability.psi w (h v) y) := by
    have hBound := hψ.mono le_rfl (show C₀*B*A₀ ≤ C₁*B from
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hB)
        (le_max_right _ _)).trans_eq (by dsimp [C₁]; ring))
    have hEq : (fun v y ↦ mulC (h v y) (psiFactor w y)) =
        (fun v y ↦ GLSolvability.psi w (h v) y) := by
      funext v y
      exact (div_eq_mul_inv _ _).symm
    rw [← hEq]
    simpa only [zero_add] using hBound
  let W := {y : ℝ² | 3 < ‖y‖ ∧ ‖y‖ < R}
  have hW : IsOpen W := (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hcover : V ∪ W = {y : ℝ² | 1 < ‖y‖ ∧ ‖y‖ < R} := by
    ext y
    constructor
    · rintro (hy | hy)
      · exact ⟨hy.1,hy.2.trans_le hR⟩
      · exact ⟨(by norm_num : (1:ℝ)<3).trans hy.1,hy.2⟩
    · intro hy
      by_cases h5 : ‖y‖ < 5
      · exact Or.inl ⟨hy.1,h5⟩
      · exact Or.inr ⟨(by norm_num : (3:ℝ)<5).trans_le (le_of_not_gt h5),hy.2⟩
  have hCB : B ≤ C*B := le_mul_of_one_le_left hB (le_max_left _ _)
  have hcomp (q : ℝ) (L : ℂ →L[ℝ] ℝ) (hL : CA q L ≤ C)
      (hWq : IsSymbol m B q K W (fun v y ↦ L (GLSolvability.psi w (h v) y))) :
      IsSymbol m (C*B) q K {y | 1 < ‖y‖ ∧ ‖y‖ < R} (fun v y ↦ L (GLSolvability.psi w (h v) y)) := by
    have hnon : 0 ≤ ‖L‖ * (C₁*B) := by dsimp [C₁,A₀]; positivity
    have hVq := (linear L hK hV hψ').weaken (p' := q) hnon (by norm_num : (0:ℝ) ≤ 5)
      (fun y hy ↦ mem_ball_zero_iff.mpr hy.2)
    have hCV : (‖L‖*(C₁*B))*(1+5:ℝ)^max ((m:ℝ)-q) 0 ≤ C*B := by
      calc
        _ = CA q L * B := by norm_num [CA]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hL hB
    rw [← hcover]
    exact union_normal (hVq.mono le_rfl hCV) (hWq.mono le_rfl hCB) hV hW
  exact ⟨hh.mono le_rfl hCB,
    hcomp a Complex.reCLM ((le_max_left _ _).trans (le_max_right _ _)) hα,
    hcomp b Complex.imCLM ((le_max_right _ _).trans (le_max_right _ _)) hβ⟩

end GPFilament
