/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Inner.FirstApproximationFamilyDirection
public import GPFilament.Approximation.SeedFamilyFarGeometry
import GPFilament.Approximation.StageResidualExterior
import GPFilament.Approximation.MotionFamilyJets
import GPFilament.Approximation.MotionFamilyModel

/-! # Exterior phase jets in the ambient point and curve parameter -/

@[expose] public noncomputable section

open Set Function Filter ContinuousLinearMap
open scoped ContDiff InnerProductSpace Topology

namespace GPFilament.FirstApproximationFamily

open PhaseKernel FarPhase

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

variable {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q]

set_option maxHeartbeats 1000000 in
private theorem unit_phase_jet {B : ℝ} (_hB : 0 ≤ B) (n : ℕ) :
    ∃ C ≥ 1, ∀ {S : Set Q} {f : Q → ℂ}, UniqueDiffOn ℝ S →
      ContDiffOn ℝ ∞ f S → (∀ z ∈ S, ‖f z‖ ≤ 1) →
      (∀ a : Q, ‖a‖ ≤ 1 → ∃ g : Q → ℂ, JetBound n S g B ∧
        EqOn (fun z ↦ fderivWithin ℝ f S z a) (fun z ↦ g z * f z) S) →
      JetBound (n+1) S f C := by
  induction n with
  | zero =>
    let C := max 1 (‖ContinuousLinearMap.mul ℝ ℂ‖*B)
    refine ⟨C,le_max_left _ _,?_⟩
    intro S f hS hf h1 h
    have Hf : JetBound 0 S f 1 := ⟨zero_le_one,hf,by
      intro k hk z hz
      have hk' : k = 0 := by omega
      subst k
      simpa only [norm_iteratedFDerivWithin_zero] using h1 z hz⟩
    refine ⟨zero_le_one.trans (le_max_left _ _),hf,?_⟩
    intro k hk z hz
    by_cases hk' : k = 0
    · subst k
      exact (Hf.bound 0 le_rfl z hz).trans (le_max_left _ _)
    · apply derivative_jet_bound (n := 0) hS hf (zero_le_one.trans (le_max_left _ _)) _ (by omega) hk hz
      intro a ha
      obtain ⟨g,hg,he⟩ := h a ha
      have H := hg.bilinear (ContinuousLinearMap.mul ℝ ℂ) Hf hS
      exact (H.mono (by simpa only [pow_zero,mul_one] using
        (le_max_right 1 (‖ContinuousLinearMap.mul ℝ ℂ‖*B)))).congr (fun z hz ↦ he hz)
  | succ n ih =>
    obtain ⟨D,hD,hD'⟩ := ih
    let C := max 1 (‖ContinuousLinearMap.mul ℝ ℂ‖*(2:ℝ)^(n+1)*B*D)
    refine ⟨C,le_max_left _ _,?_⟩
    intro S f hS hf h1 h
    have Hf := hD' hS hf h1 (fun a ha ↦ by
      obtain ⟨g,hg,he⟩ := h a ha
      exact ⟨g,hg.of_le_order (by omega),he⟩)
    refine ⟨zero_le_one.trans (le_max_left _ _),hf,?_⟩
    intro k hk z hz
    by_cases hk' : k = 0
    · subst k
      rw [norm_iteratedFDerivWithin_zero]
      exact (h1 z hz).trans (le_max_left _ _)
    · apply derivative_jet_bound (n := n+1) hS hf (zero_le_one.trans (le_max_left _ _)) _ (by omega) hk hz
      intro a ha
      obtain ⟨g,hg,he⟩ := h a ha
      exact ((hg.bilinear (ContinuousLinearMap.mul ℝ ℂ) Hf hS).mono (le_max_right _ _)).congr
        (fun z hz ↦ he hz)

set_option maxHeartbeats 1400000 in
theorem family_exterior_phase {L ρ D : ℝ} (hL : 0 < L) (hρ : 0 < ρ) (hD : 2 ≤ D) (n : ℕ) :
    ∃ C ≥ 1, ∀ {K : Set Q} {γ : ℝ → Q → ℝ³}, Convex ℝ K → UniqueDiffOn ℝ K →
      JetBound (n+1) (univ ×ˢ K) (uncurry γ) D →
      (∀ q ∈ K, Periodic (γ · q) L) →
      ∀ {O : Set (ℝ³ × Q)}, IsOpen O →
      (∀ z ∈ (univ ×ˢ K) ∩ O, ∀ s, ρ ≤ ‖z.1-γ s z.2‖) →
      JetBound n ((univ ×ˢ K) ∩ O) (fun z ↦ loopPhase L (γ · z.2) z.1) C := by
  obtain ⟨a,ha,ha'⟩ := potential_gradient_exterior
  obtain ⟨B,hB,hReg⟩ := SeedFamily.regular_weighted (Q := Q) hρ hL hD ha n ha'
  let I := ‖innerSL ℝ (E := ℝ³)‖
  let C₀ := (I*B+B)
  obtain ⟨C,hC,hPhase⟩ := unit_phase_jet (Q := ℝ³ × Q) (B := C₀) (by positivity) n
  refine ⟨C,hC,?_⟩
  intro K γ hc hu hγ hper O ho hsep
  let X := (univ : Set ℝ³) ×ˢ K
  let S := X ∩ O
  let f (z : ℝ³ × Q) := loopPhase L (γ · z.2) z.1
  have hX : UniqueDiffOn ℝ X := uniqueDiffOn_univ.prod hu
  have hS : UniqueDiffOn ℝ S := hX.inter ho
  have hE : S ⊆ curveExterior K γ := fun z hz ↦
    ⟨hz.1.2,fun s he ↦ hρ.not_ge (by simpa [he] using hsep z hz s)⟩
  have hf := solid_angle_phase hL hc hu hγ.smooth hper
  refine (hPhase hS (hf.1.mono hE) (fun z hz ↦ (hf.2 z (hE hz)).1.le) ?_).of_le_order (by omega)
  intro w hw
  let v (s : ℝ) (q : Q) := fderivWithin ℝ (γ s) K q w.2
  have hv : JetBound n (univ ×ˢ K) (uncurry v) D := by
    refine (MotionFamily.JetBound.directional hγ (uniqueDiffOn_univ.prod hu)
      (e := (0,w.2)) (by simpa [Prod.norm_def] using (le_max_right ‖w.1‖ ‖w.2‖).trans hw)).congr ?_
    intro z hz
    let A : Q →ᴬ[ℝ] (ℝ × Q) := freezeLeft z.1
    have hA : MapsTo A K (univ ×ˢ K) := fun _ h ↦ ⟨mem_univ _,h⟩
    have H := (((hγ.smooth z hz).differentiableWithinAt (by simp)).hasFDerivWithinAt.comp z.2
      A.hasFDerivAt.hasFDerivWithinAt hA).fderivWithin (hu _ hz.2)
    exact congrArg (fun D : Q →L[ℝ] ℝ³ ↦ D w.2) H
  obtain ⟨hV,hP,_⟩ := hReg hc hu hγ hv hper
  have hV' : JetBound n X (uncurry (SeedFamily.regularV ρ L γ)) B :=
    ⟨hB,hV.smooth,fun k hk z hz ↦ (hV.bound k hk z hz).trans
      (mul_le_of_le_one_right hB (FarSource.weight_le_one z.1))⟩
  have hP' : JetBound n X (uncurry (SeedFamily.regularP ρ L γ v)) B :=
    ⟨hB,hP.smooth,fun k hk z hz ↦ (hP.bound k hk z hz).trans
      (mul_le_of_le_one_right hB (by unfold FarSource.quadraticWeight; exact (inv_le_one₀ (by positivity)).2 (le_add_of_nonneg_right (sq_nonneg _))))⟩
  let A := (ContinuousLinearMap.apply ℝ ℝ w.1).comp (innerSL ℝ : ℝ³ →L[ℝ] ℝ³ →L[ℝ] ℝ)
  have hA : ‖A‖ ≤ I := (opNorm_comp_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _)
    (opNorm_le_bound _ zero_le_one fun ℓ ↦ (ℓ.le_opNorm _).trans
      ((mul_le_of_le_one_right (norm_nonneg _) ((le_max_left ‖w.1‖ ‖w.2‖).trans hw)).trans_eq (one_mul _).symm)))
  let J := Complex.I • Complex.ofRealCLM
  have hJ : ‖J‖ ≤ 1 := by
    dsimp only [J]
    rw [norm_smul,Complex.norm_I,Complex.ofRealCLM_norm,one_mul]
  let g (z : ℝ³ × Q) := J (A (SeedFamily.regularV ρ L γ z.1 z.2) + SeedFamily.regularP ρ L γ v z.1 z.2)
  have hg : JetBound n X g C₀ :=
    ((((hV'.clm A hX).mono (mul_le_mul_of_nonneg_right hA hB)).add hP' hX).clm J hX).mono
      (mul_le_of_le_one_left (by positivity) hJ)
  refine ⟨g,MotionFamily.jet_restrict hg hS hX inter_subset_left,?_⟩
  intro z hz
  have hset : S =ᶠ[𝓝 z] curveExterior K γ := by
    filter_upwards [ho.mem_nhds hz.2] with z' hz'
    exact ⟨fun h ↦ hE h,fun h ↦ ⟨⟨mem_univ _,h.1⟩,hz'⟩⟩
  change fderivWithin ℝ f S z w = g z * f z
  rw [fderivWithin_congr_set hset,(hf.2 z (hE hz)).2 w]
  change _ = Complex.I * ((⟪bsRegular ρ L (γ · z.2) z.1,w.1⟫_ℝ +
    rateRegular ρ L (γ · z.2) (v · z.2) z.1 : ℝ) : ℂ) * f z
  rw [bsRegular_eq hρ L _ _ (hsep z hz),rateRegular_eq hρ L _ _ _ (hsep z hz)]

end GPFilament.FirstApproximationFamily

end
