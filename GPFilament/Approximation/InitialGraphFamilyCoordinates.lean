/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.InitialGraphFamilyDisplacement

/-! # The initial graph coordinates in the reference frame -/

@[expose] public noncomputable section

open Set Function ContinuousLinearMap
open scoped ContDiff InnerProductSpace

namespace GPFilament.InitialGraphFamily

open PhaseKernel

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

def coordinates (b : Background) (d : ℝ → P → ℝ³) (s : ℝ) (p : P) : ℝ² × ℝ :=
  (WithLp.toLp 2 ![⟪d s p,b.e₁ s⟫_ℝ,⟪d s p,b.e₂ s⟫_ℝ],⟪d s p,deriv b.c s⟫_ℝ)

def meanCoordinates (L : ℝ) (b : Background) (d : ℝ → P → ℝ³) (s : ℝ) (p : P) : ℝ² × ℝ :=
  ((coordinates b d s p).1,circleMean L (fun t ↦ (coordinates b d t p).2))

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
theorem graph_eq_coordinates {L 𝔞 : ℝ} {b : Background} (hb : b.IsSmooth L 𝔞)
    (d : ℝ → P → ℝ³) (ε s : ℝ) (p : P) :
    b.graph (fun t ↦ ε • (coordinates b d t p).1)
      (fun t ↦ ε * (coordinates b d t p).2) s = b.c s + ε • d s p := by
  have hx := hb.loop.framed.expand s (d s p)
  simp only [framedTangent,inv_one,one_smul] at hx
  simp only [Background.graph,coordinates,PiLp.smul_apply,Matrix.cons_val_zero,
    Matrix.cons_val_one,smul_eq_mul,← smul_smul]
  conv_rhs => rw [← hx]
  simp only [smul_add]
  module

theorem coordinates_bound {L 𝔞 : ℝ} (hL : 0 < L) {b : Background} (hb : b.IsSmooth L 𝔞)
    (N : ℕ) {B : ℝ} (hB : 0 ≤ B) :
    ∃ C ≥ 0, ∀ {V : Set P} {d : ℝ → P → ℝ³}, IsOpen V → Convex ℝ V →
      JetBound N (univ ×ˢ V) (uncurry d) B →
      JetBound N (univ ×ˢ V) (uncurry (coordinates b d)) C ∧
        JetBound N (univ ×ˢ V) (uncurry (meanCoordinates L b d)) C := by
  obtain ⟨K₁,hK₁,h₁⟩ := fixed_bound (P := P) hL hb.loop.framed.smooth_fst hb.loop.periodic_fst N
  obtain ⟨K₂,hK₂,h₂⟩ := fixed_bound (P := P) hL hb.loop.framed.smooth_snd hb.loop.periodic_snd N
  obtain ⟨K₃,hK₃,h₃⟩ := fixed_bound (P := P) hL (f := deriv b.c)
    (hb.loop.framed.smooth.deriv' (n := ∞)) (FieldChart.periodic_deriv hb.loop.periodic) N
  let K := max B (max K₁ (max K₂ K₃))
  let X := ℝ³ × ℝ³ × ℝ³ × ℝ³
  let F (z : X) : ℝ² × ℝ :=
    (WithLp.toLp 2 ![⟪z.1,z.2.1⟫_ℝ,⟪z.1,z.2.2.1⟫_ℝ],⟪z.1,z.2.2.2⟫_ℝ)
  have h₀s : ContDiff ℝ ∞ (fun z : X ↦ z.1) := contDiff_fst
  have h₁s : ContDiff ℝ ∞ (fun z : X ↦ z.2.1) := by fun_prop
  have h₂s : ContDiff ℝ ∞ (fun z : X ↦ z.2.2.1) := by fun_prop
  have h₃s : ContDiff ℝ ∞ (fun z : X ↦ z.2.2.2) := by fun_prop
  have hv : ContDiff ℝ ∞ (fun z : X ↦ ![⟪z.1,z.2.1⟫_ℝ,⟪z.1,z.2.2.1⟫_ℝ]) := by
    refine contDiff_pi.mpr fun i ↦ ?_
    fin_cases i
    · exact h₀s.inner ℝ h₁s
    · exact h₀s.inner ℝ h₂s
  have hF : ContDiff ℝ ∞ F :=
    (PiLp.contDiff_toLp.comp hv).prodMk (h₀s.inner ℝ h₃s)
  obtain ⟨C,hC,h⟩ := compose_compact_model (H := ℝ × P) isOpen_univ
    (isCompact_closedBall (0:X) K) (subset_univ _) hF.contDiffOn N (hB.trans (le_max_left _ _))
  refine ⟨C,hC,?_⟩
  intro V d hV hVc hd
  have hu : UniqueDiffOn ℝ ((univ : Set ℝ) ×ˢ V) := (isOpen_univ.prod hV).uniqueDiffOn
  have hp := hd.pair ((h₁ hV).pair ((h₂ hV).pair (h₃ hV) hu) hu) hu
  have hraw := (h hu hp.mapsTo_ball hp).congr (g := uncurry (coordinates b d)) (fun _ _ ↦ rfl)
  let A := fst ℝ ℝ² ℝ
  let Z := snd ℝ ℝ² ℝ
  have hf := (hraw.clm A hu).mono (mul_le_of_le_one_left hC (ContinuousLinearMap.norm_fst_le ..))
  have hg := (hraw.clm Z hu).mono (mul_le_of_le_one_left hC (ContinuousLinearMap.norm_snd_le ..))
  have hpmean := hf.pair (mean_bound hL hV hVc (r := fun s p ↦ (coordinates b d s p).2) hg) hu
  exact ⟨hraw,(hpmean.mono (D := C) (max_le le_rfl le_rfl)).congr (fun _ _ ↦ rfl)⟩

end GPFilament.InitialGraphFamily

end
