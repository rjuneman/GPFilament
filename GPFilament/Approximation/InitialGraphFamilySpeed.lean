/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.InitialGraphFamilyPrimitive
import GPFilament.Curve.FieldChart

/-! # The speed of a perturbed reference curve -/

@[expose] public noncomputable section

open Set Function MeasureTheory
open scoped ContDiff InnerProductSpace

namespace GPFilament.InitialGraphFamily

open PhaseKernel

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

def velocity (b : Background) (ε : ℝ) (h : ℝ → P → ℝ³) (s : ℝ) (p : P) : ℝ³ :=
  deriv b.c s + ε • deriv (h · p) s

def speedIncrement (b : Background) (ε : ℝ) (h : ℝ → P → ℝ³) (s : ℝ) (p : P) : ℝ :=
  (2 * ⟪deriv b.c s, deriv (h · p) s⟫_ℝ + ε * ‖deriv (h · p) s‖^2) /
    (‖velocity b ε h s p‖ + 1)

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
theorem speed_eq_increment {L 𝔞 : ℝ} {b : Background} (hb : b.IsSmooth L 𝔞)
    (ε : ℝ) (h : ℝ → P → ℝ³) (s : ℝ) (p : P) :
    ‖velocity b ε h s p‖ = 1 + ε * speedIncrement b ε h s p := by
  have he : ‖velocity b ε h s p‖^2 =
      1 + ε * (2 * ⟪deriv b.c s, deriv (h · p) s⟫_ℝ + ε * ‖deriv (h · p) s‖^2) := by
    rw [velocity,norm_add_sq_real,hb.loop.framed.speed,inner_smul_right,norm_smul,Real.norm_eq_abs]
    rw [mul_pow,sq_abs]
    ring
  unfold speedIncrement
  have hp : 0 < ‖velocity b ε h s p‖ + 1 := by positivity
  field_simp [hp.ne']
  nlinarith only [he]


theorem speed_bound_of_order {L 𝔞 : ℝ} (hL : 0 < L) {b : Background} (hb : b.IsSmooth L 𝔞)
    (Mh : ℕ → ℝ) (N : ℕ) :
    ∃ C ≥ 0, ∀ {V : Set P} {ε : ℝ} {h : ℝ → P → ℝ³}, IsOpen V → 0 ≤ ε → ε ≤ 1 →
      IsBoundedFamily (N+1) Mh V h →
      (∀ s, ∀ p ∈ V, (1/2 : ℝ) ≤ ‖velocity b ε h s p‖) →
      JetBound N (univ ×ˢ V) (uncurry (speedIncrement b ε h)) C := by
  obtain ⟨B,hB,hBg⟩ := fixed_bound (P := P) hL (f := deriv b.c)
    (hb.loop.framed.smooth.deriv' (n := ∞)) (FieldChart.periodic_deriv hb.loop.periodic) N
  obtain ⟨H,hH,hHjet⟩ := boundedFamily_jetBound (H := P) (E := ℝ³) (N+1) Mh
  let K := B + H + 1
  let X := ℝ³ × ℝ³ × ℝ³ × ℝ
  let U : Set X := {z | z.1 ≠ 0}
  let T : Set X := Metric.closedBall 0 K ∩ {z | (1/2 : ℝ) ≤ ‖z.1‖}
  let M (z : X) := (2 * ⟪z.2.1,z.2.2.1⟫_ℝ + z.2.2.2 * ‖z.2.2.1‖^2) / (‖z.1‖ + 1)
  have hU : IsOpen U := isOpen_ne_fun continuous_fst continuous_const
  have hT : IsCompact T := (isCompact_closedBall _ _).inter_right
    (isClosed_le continuous_const continuous_fst.norm)
  have hTU : T ⊆ U := fun z hz h ↦ by
    have hh : (1/2 : ℝ) ≤ ‖z.1‖ := hz.2
    rw [h,norm_zero] at hh
    norm_num at hh
  have hM : ContDiffOn ℝ ∞ M U := by
    have hn : ContDiffOn ℝ ∞ (fun z : X ↦ ‖z.1‖) U := fun z hz ↦
      ((contDiffAt_norm ℝ (show z.1 ≠ 0 from hz)).comp z contDiff_fst.contDiffAt).contDiffWithinAt
    refine ContDiffOn.div ?_ (hn.add contDiffOn_const) (fun z _ ↦ by positivity)
    have h₁ : ContDiff ℝ ∞ (fun z : X ↦ z.2.1) := by fun_prop
    have h₂ : ContDiff ℝ ∞ (fun z : X ↦ z.2.2.1) := by fun_prop
    have h₃ : ContDiff ℝ ∞ (fun z : X ↦ z.2.2.2) := by fun_prop
    exact ((contDiff_const.mul (h₁.inner ℝ h₂)).add (h₃.mul (h₂.norm_sq ℝ))).contDiffOn
  obtain ⟨C,hC,hCompose⟩ := compose_compact_model (H := ℝ × P) hU hT hTU hM N
    (show 0 ≤ K by positivity)
  refine ⟨C,hC,?_⟩
  intro V ε h hV he he₁ hh hl
  let S : Set (ℝ × P) := univ ×ˢ V
  have hu : UniqueDiffOn ℝ S := (isOpen_univ.prod hV).uniqueDiffOn
  have ht := hBg hV
  have hd := spatial_jetBound hV.uniqueDiffOn (hHjet hh)
  have hd' := (scale_bound hd hu ε).mono (D := H) (by rw [abs_of_nonneg he]; exact mul_le_of_le_one_left hH he₁)
  have hv := ht.add hd' hu
  have hc : JetBound N S (fun _ ↦ ε) 1 :=
    (JetBound.const ε).mono (by simpa only [Real.norm_eq_abs,abs_of_nonneg he] using he₁)
  have hf := hv.pair (ht.pair (hd.pair hc hu) hu) hu
  have hb' := hf.mono (show max (B+H) (max B (max H 1)) ≤ K by
    dsimp [K]
    exact max_le (by linarith) (max_le (by linarith) (max_le (by linarith) (by linarith))))
  have hm : MapsTo _ S T := fun x hx ↦ ⟨hb'.mapsTo_ball hx,hl x.1 x.2 hx.2⟩
  exact (hCompose hu hm hb').congr (fun _ _ ↦ rfl)

theorem speed_bound {L 𝔞 : ℝ} (hL : 0 < L) {b : Background} (hb : b.IsSmooth L 𝔞)
    (Mh : ℕ → ℝ) (N : ℕ) :
    ∃ C ≥ 0, ∀ {V : Set P} {ε : ℝ} {h : ℝ → P → ℝ³}, IsOpen V → 0 ≤ ε → ε ≤ 1 →
      (∀ n, IsBoundedFamily n Mh V h) →
      (∀ s, ∀ p ∈ V, (1/2 : ℝ) ≤ ‖velocity b ε h s p‖) →
      JetBound N (univ ×ˢ V) (uncurry (speedIncrement b ε h)) C := by
  obtain ⟨C,hC,h⟩ := speed_bound_of_order (P := P) hL hb Mh N
  exact ⟨C,hC,fun hV hε hε₁ hh hl ↦ h hV hε hε₁ (hh (N+1)) hl⟩

theorem velocity_hasDeriv {L 𝔞 : ℝ} {b : Background} (hb : b.IsSmooth L 𝔞)
    {V : Set P} {h : ℝ → P → ℝ³} {p : P} (hp : p ∈ V)
    (hh : ContDiffOn ℝ ∞ (uncurry h) (univ ×ˢ V)) (ε s : ℝ) :
    HasDerivAt (fun s ↦ b.c s + ε • h s p) (velocity b ε h s p) s :=
  ((hb.loop.framed.smooth.differentiable (by simp) s).hasDerivAt).add
    (((slice_smooth hh hp).differentiable (by simp) s).hasDerivAt.const_smul ε)

end GPFilament.InitialGraphFamily

end
