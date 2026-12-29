/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.ChartMotion

/-! # Chart input orbits for the forcing estimate -/

@[expose] public noncomputable section

open Set Function
open scoped ContDiff NNReal

namespace GPFilament.ChartForcing

open FieldChart FieldRecovery FieldMaps Coordinate MotionTaylor PhaseKernel ChartMotion

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

variable {L : ℝ} [Fact (0 < L)]
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {K : Set P}
variable {r σ R K₀ 𝔞 δ 𝔠 : ℝ} {S : Solver L r σ (R+1) K₀}
variable {b : P → Background}

omit [Fact (0 < L)] [NormedAddCommGroup P] [NormedSpace ℝ P] in
theorem graph_small_mono {u : ℝ → P → ℝ² × ℝ} {a d : ℝ}
    (hu : IsGraphFamily L a K u) (had : a ≤ d) : IsGraphFamily L d K u :=
  fun v hv ↦ ⟨(hu v hv).1,(hu v hv).2.1,fun s i hi ↦ ((hu v hv).2.2 s i hi).trans_le had⟩

theorem chart_slice_unique {ρ ρ₁ r₁ : ℝ} {U : Set (Path L InputJet)}
    {𝔾 : Path L InputJet → Path L (ℝ² × ℝ)} (h𝔾 : IsFieldMap L R ρ ρ₁ U 𝔾)
    {k : ℕ} {N : ℝ} (hb : IsBackgroundFamily L R 𝔞 δ 𝔠 k N K b) (hr : r₁ ≤ ρ)
    {u : ℝ → P → ℝ² × ℝ} (hu : IsGraphFamily L r₁ K u)
    (hus : ContDiffOn ℝ ∞ (uncurry u) (Domain K)) {v : P} (hv : v ∈ K) :
    ∃! q : (ℝ → ℝ) × ℝ, (b v).IsChart L ρ₁ (fun s ↦ (u s v).1) (u 0 v).2 q.1 q.2 := by
  have hs := state_small hus (fun w hw ↦ (hu w hw).2.2) 1 (by norm_num) hv
  exact (h𝔾.chart (hb.slice v hv).1 (hb.slice v hv).2
    (f := fun s ↦ (u s v).1) (β := (u 0 v).2)
    (contDiff_fst.comp (slice_smooth hus hv)) (fun s ↦ congrArg Prod.fst ((hu v hv).1 s))
    (fun s i hi ↦ by simpa only [one_smul] using (hs.1 s i hi).trans_le hr)
    (by simpa only [one_mul] using hs.2.trans_le hr)).2

theorem recovered_slice {ρ₁ e : ℝ} {k : ℕ} {N : ℝ}
    (hb : IsBackgroundFamily L R 𝔞 δ 𝔠 k N K b)
    (hrec : ∀ {a δ 𝔠 β lam : ℝ} {b : Background}, b.IsSmooth L a → b.IsBounded L R δ 𝔠 →
      ∀ {f : ℝ → ℝ²} {g : ℝ → ℝ}, b.IsChart L ρ₁ f β g lam →
        (∀ s i, i ≤ 3 → ‖iteratedDeriv i f s‖ < e) → |β| < e →
        RecoveredGraph S b f g β lam δ 𝔠)
    {u : ℝ → P → ℝ² × ℝ} (hu : IsGraphFamily L e K u)
    (hus : ContDiffOn ℝ ∞ (uncurry u) (Domain K)) {g : ℝ → P → ℝ} {lam : P → ℝ}
    (hc : IsChartFamily L ρ₁ K b u g lam) {v : P} (hv : v ∈ K) :
    RecoveredGraph S (b v) (fun s ↦ (u s v).1) (g · v) (u 0 v).2 (lam v) δ 𝔠 := by
  have hs := state_small hus (fun w hw ↦ (hu w hw).2.2) 1 (by norm_num) hv
  exact hrec (hb.slice v hv).1 (hb.slice v hv).2 (hc v hv) (by simpa only [one_smul] using hs.1)
    (by simpa only [one_mul] using hs.2)

variable (L) in
def orbitCompact (e R : ℝ) (B : NNReal) : Set (Path L InputJet) :=
  {u | (∀ x, ‖u x‖ ≤ B) ∧ LipschitzWith B u} ∩ FieldClosed.bounded L e R

theorem orbitCompact_compact (e R : ℝ) (B : NNReal) : IsCompact (orbitCompact L e R B) :=
  (compact_lipschitz_circle B).inter_right (FieldClosed.bounded_closed e R)

omit [Fact (0 < L)] in
theorem orbit_input {u : ℝ → P → ℝ² × ℝ} {e : ℝ}
    (hu : IsGraphFamily L e K u)
    (hsm : ContDiffOn ℝ ∞ (chartInputFamily (fun x ↦ backgroundJet (b x.2) δ 𝔠 x.1) u) (Domain K))
    (hp : PeriodicFamily L K (chartInputFamily (fun x ↦ backgroundJet (b x.2) δ 𝔠 x.1) u))
    {x : ℝ × P} (hx : x ∈ Domain K) :
    circleFamily L (chartInputFamily (fun x ↦ backgroundJet (b x.2) δ 𝔠 x.1) u) x =
      translateCircle x.1 (input L (b x.2) (fun s ↦ (u s x.2).1) (u 0 x.2).2 δ 𝔠) :=
  circleFamily_state hsm hp (fun v hv ↦ (hu v hv).2.1) hx

omit [Fact (0 < L)] in
private theorem input_bounded {e β : ℝ} {b₀ : Background} {f : ℝ → ℝ²}
    (hb : b₀.IsSmooth L 𝔞) (hB : b₀.IsBounded L R δ 𝔠)
    (hf : ContDiff ℝ ∞ f) (hp : Periodic f L) (h₀ : ∀ s, ‖f s‖ < e)
    (h₁ : ∀ s, ‖deriv f s‖ < e) (hβ : |β| < e) :
    input L b₀ f β δ 𝔠 ∈ FieldClosed.bounded L e R := by
  intro x
  obtain ⟨s,rfl⟩ := Quotient.exists_rep x
  rw [read_input L hb hf hp]
  exact ⟨fun i hi ↦ (chart_low_strict (h₀ s) (h₁ s) hβ i hi).le, chart_high_bound hb hB f β s⟩

theorem orbit_mem {u : ℝ → P → ℝ² × ℝ} {e : ℝ} {B : NNReal} {k : ℕ} {N : ℝ}
    (hKu : UniqueDiffOn ℝ K) (hb : IsBackgroundFamily L R 𝔞 δ 𝔠 k N K b)
    (hu : IsGraphFamily L e K u) (hus : ContDiffOn ℝ ∞ (uncurry u) (Domain K))
    (hjet : JetBound 1 (Domain K) (chartInputFamily (fun x ↦ backgroundJet (b x.2) δ 𝔠 x.1) u) B)
    {x : ℝ × P} (hx : x ∈ Domain K) :
    circleFamily L (chartInputFamily (fun x ↦ backgroundJet (b x.2) δ 𝔠 x.1) u) x ∈ orbitCompact L e R B := by
  have hp := inputFamily_periodic (L := L) (fun v hv ↦ (hu v hv).1)
    (backgroundFamily_periodic (δ := δ) (c := 𝔠) (fun v hv ↦ (hb.slice v hv).1))
  refine ⟨circleFamily_compact hKu hjet hp hx,?_⟩
  rw [orbit_input hu hjet.smooth hp hx]
  have hs := state_small hus (fun v hv ↦ (hu v hv).2.2) 1 (by norm_num) hx.2
  have h₀ (s : ℝ) : ‖(u s x.2).1‖ < e := by
    simpa only [one_smul,iteratedDeriv_zero] using hs.1 s 0 (by decide)
  have h₁ (s : ℝ) : ‖deriv (fun s ↦ (u s x.2).1) s‖ < e := by
    simpa only [one_smul,iteratedDeriv_one] using hs.1 s 1 (by decide)
  have hβ : |(u 0 x.2).2| < e := by simpa only [one_mul] using hs.2
  exact FieldClosed.bounded_translate x.1 (input_bounded (hb.slice x.2 hx.2).1 (hb.slice x.2 hx.2).2
    (contDiff_fst.comp (slice_smooth hus hx.2)) (fun s ↦ congrArg Prod.fst ((hu x.2 hx.2).1 s)) h₀ h₁ hβ)

omit [Fact (0 < L)] in
theorem circleFamily_sub {f g : ℝ × P → ℝ³}
    (hf : ContDiffOn ℝ ∞ f (Domain K)) (hg : ContDiffOn ℝ ∞ g (Domain K))
    (hfp : PeriodicFamily L K f) (hgp : PeriodicFamily L K g) {x : ℝ × P} (hx : x ∈ Domain K) :
    circleFamily L (f-g) x = circleFamily L f x - circleFamily L g x := by
  have hp : PeriodicFamily L K (f-g) := fun v hv ↦ (hfp v hv).sub (hgp v hv)
  apply ContinuousMap.ext
  intro y
  obtain ⟨s,rfl⟩ := Quotient.exists_rep y
  change circleFamily L (fun x ↦ f x-g x) x (s : AddCircle L) =
    circleFamily L f x (s : AddCircle L) - circleFamily L g x (s : AddCircle L)
  rw [circleFamily_apply (hf.sub hg).continuousOn hp hx,
    circleFamily_apply hf.continuousOn hfp hx,circleFamily_apply hg.continuousOn hgp hx]

end GPFilament.ChartForcing
