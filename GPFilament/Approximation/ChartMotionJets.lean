/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.ChartMotionRates

/-! # Uniform composition and increment bounds on a compact domain -/

@[expose] public noncomputable section

open Set Function MeasureTheory
open scoped ContDiff Interval

namespace GPFilament.ChartMotion

open MotionTaylor PhaseKernel

variable {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]

theorem compact_difference {O T : Set X} {F : X → Y} (hO : IsOpen O)
    (hF : ContDiffOn ℝ ∞ F O) (hT : IsCompact T) (hTO : T ⊆ O) (k : ℕ) {B : ℝ} (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {S : Set Z} {p a : Z → X} {η : ℝ}, Convex ℝ S → UniqueDiffOn ℝ S →
      η ≤ 1 → JetBound k S p B → JetBound k S a η →
      (∀ z ∈ S, ∀ t ∈ MotionTaylor.unitInterval, p z + t • a z ∈ T) →
      JetBound k S (fun z ↦ F (p z + a z) - F (p z)) (C*η) := by
  let D := fderiv ℝ F
  have hD := fderiv_smoothOn hO hF
  obtain ⟨C,hC,hcomp⟩ := compose_compact_model (H := Z) hO hT hTO hD k (show 0 ≤ B+1 by positivity)
  refine ⟨(2:ℝ)^k*C,by positivity,?_⟩
  intro S p a η hS hu hη hp ha hseg
  let q (z : Z) (t : ℝ) := p z + t • a z
  let g (z : Z) (t : ℝ) := D (q z t) (a z)
  have hG (t : ℝ) (ht : t ∈ MotionTaylor.unitInterval) : JetBound k S (g · t) ((2:ℝ)^k*C*η) := by
    have ht' : |t| ≤ 1 := abs_le.mpr ⟨by linarith [ht.1],ht.2⟩
    have hq : JetBound k S (q · t) (B+1) :=
      (hp.add (jet_const_smul ha hu ht') hu).mono (by linarith)
    exact (jet_eval (hcomp hu (fun z hz ↦ hseg z hz t ht) hq) ha hu).mono (by ring_nf; exact le_rfl)
  have hs : ContDiffOn ℝ ∞ (uncurry g) (S ×ˢ MotionTaylor.unitInterval) := by
    have H : MapsTo (Prod.fst : Z × ℝ → Z) (S ×ˢ MotionTaylor.unitInterval) S :=
      fun z hz ↦ hz.1
    have hp' := hp.smooth.comp contDiff_fst.contDiffOn H
    have ha' := ha.smooth.comp contDiff_fst.contDiffOn H
    have hq : ContDiffOn ℝ ∞ (uncurry q) (S ×ˢ MotionTaylor.unitInterval) :=
      hp'.add (contDiff_snd.contDiffOn.smul ha')
    exact (hD.comp hq (fun z hz ↦ hTO (hseg z.1 hz.1 z.2 hz.2))).clm_apply ha'
  have H := interval_jetBound hS hu hs hG
  have he : EqOn (fun z ↦ F (p z + a z) - F (p z)) (fun z ↦ ∫ t in (0:ℝ)..1, g z t) S := by
    intro z hz
    have hh := CurveMap.along_first (w := (0 : Fin 0 → X)) hO hF
      (fun t ht ↦ hTO (hseg z hz t ht))
    change F (p z+a z)-F (p z) = ∫ t in (0:ℝ)..1, g z t
    calc
      _ = ∫ t in (0:ℝ)..1, iteratedFDeriv ℝ 1 F (p z+t • a z) (Fin.cons (a z) (0 : Fin 0 → X)) := by
        simpa only [CurveMap.along, zero_smul, one_smul, add_zero, iteratedFDeriv_zero_apply] using hh
      _ = _ := intervalIntegral.integral_congr fun t _ ↦ by
        rw [iteratedFDeriv_one_apply,Fin.cons_zero]
  refine ⟨H.nonneg,H.smooth.congr he,?_⟩
  intro j hj z hz
  rw [he.iteratedFDerivWithin j hz]
  exact H.bound j hj z hz

theorem compact_composition {O T : Set X} {F : X → Y} (hO : IsOpen O)
    (hF : ContDiffOn ℝ ∞ F O) (hT : IsCompact T) (hTO : T ⊆ O) (k : ℕ) {B : ℝ} (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {S : Set Z} {p a v w : Z → X} {η : ℝ},
      Convex ℝ S → UniqueDiffOn ℝ S → η ≤ 1 →
      JetBound k S p B → JetBound k S a η →
      (∀ z ∈ S, ∀ t ∈ MotionTaylor.unitInterval, p z + t • a z ∈ T) →
      JetBound k S (F ∘ p) C ∧ JetBound k S (fun z ↦ F (p z+a z)-F (p z)) (C*η) ∧
      (JetBound k S v B → JetBound k S (fun z ↦ fderiv ℝ F (p z) (v z)) C) ∧
      (JetBound k S v B → JetBound k S w η →
        JetBound k S (fun z ↦ fderiv ℝ F (p z+a z) (v z+w z) - fderiv ℝ F (p z) (v z)) (C*η)) := by
  let D := fderiv ℝ F
  have hD := fderiv_smoothOn hO hF
  obtain ⟨C,hC,hcomp⟩ := compose_compact_model (H := Z) hO hT hTO hF k (show 0 ≤ B+1 by positivity)
  obtain ⟨E,hE,hDcomp⟩ := compose_compact_model (H := Z) hO hT hTO hD k (show 0 ≤ B+1 by positivity)
  obtain ⟨I,hI,hinc⟩ := compact_difference (Z := Z) hO hF hT hTO k hB
  obtain ⟨J,hJ,hDinc⟩ := compact_difference (Z := Z) hO hD hT hTO k hB
  let M := C + I + (2:ℝ)^k*(E*(B+1)+J*B)
  refine ⟨M,by positivity,?_⟩
  intro S p a v w η hS hu hη hp ha hseg
  have hbase : MapsTo p S T := fun z hz ↦ by
    simpa only [zero_smul,add_zero] using hseg z hz 0 ⟨le_rfl,zero_le_one⟩
  have hnext : MapsTo (p+a) S T := fun z hz ↦ by
    simpa only [one_smul,Pi.add_apply] using hseg z hz 1 ⟨zero_le_one,le_rfl⟩
  have hp' := hp.mono (show B ≤ B+1 by linarith)
  have hpa : JetBound k S (p+a) (B+1) := (hp.add ha hu).mono (by linarith)
  have hη0 := ha.nonneg
  have hevalD := hDcomp hu hbase hp'
  refine ⟨(hcomp hu hbase hp').mono (by
    unfold M
    have H : 0 ≤ (2:ℝ)^k*(E*(B+1)+J*B) := by positivity
    linarith),
    (hinc hS hu hη hp ha hseg).mono (mul_le_mul_of_nonneg_right (by unfold M; linarith [show 0 ≤ (2:ℝ)^k*(E*(B+1)+J*B) by positivity]) hη0), ?_,?_⟩
  · intro hv
    exact (jet_eval hevalD hv hu).mono (by
      unfold M
      have h := mul_nonneg (by positivity : 0 ≤ (2:ℝ)^k) hE
      have h' := mul_nonneg (by positivity : 0 ≤ (2:ℝ)^k) (mul_nonneg hJ hB)
      nlinarith only [h,h',hC,hI])
  · intro hv hw
    have hd := hDinc hS hu hη hp ha hseg
    have hnextD := hDcomp hu hnext hpa
    have h₁ := jet_eval hd hv hu
    have h₂ := jet_eval hnextD hw hu
    have h := (h₁.add h₂ hu).mono (show _ ≤ M*η from by
      have hle : (2:ℝ)^k*(J*B+E) ≤ M := by
        unfold M
        have h := mul_nonneg (by positivity : 0 ≤ (2:ℝ)^k) (mul_nonneg hE hB)
        nlinarith
      exact (le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_right hle hη0))
    have he : EqOn (fun z ↦ D (p z+a z) (v z+w z) - D (p z) (v z))
        ((fun z ↦ (D (p z+a z)-D (p z)) (v z)) + fun z ↦ D (p z+a z) (w z)) S := by
      intro z _
      simp only [map_add, FunLike.coe_sub, Pi.sub_apply, Pi.add_apply]
      abel
    exact ⟨h.nonneg,h.smooth.congr he,fun j hj z hz ↦ by
      rw [he.iteratedFDerivWithin j hz]
      exact h.bound j hj z hz⟩

end GPFilament.ChartMotion
