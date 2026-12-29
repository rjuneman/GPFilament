/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Inner.FirstApproximationWaveData
public import GPFilament.Inner.FirstApproximationFamilyWaveCalculus
import GPFilament.Approximation.ModulationForcing
public import GPFilament.Approximation.CycleFamilyFinish

/-! # The first wave and its differentiated sources on a family of curves -/

@[expose] public noncomputable section

open Set Metric Function
open scoped ContDiff

namespace GPFilament.FirstApproximationFamily

open PhaseKernel CurveStep FarSource FarPhase FirstApproximation SeedFamily
open scoped InnerProductSpace
open SlowExterior (regularH regularTransport weight_le_quadratic)

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

theorem family_wave_cutoff {L m₀ : ℝ} (hL : 0 < L) (hm₀ : 0 < m₀) (M : ℕ → ℝ) :
    ∃ d > 0, ∀ {ϱ : ℝ}, 0 < ϱ → ϱ ≤ d → ∀ n : ℕ, ∃ Z ≥ 0,
    ∀ {V : Set P} {T : ℝ} {γ e₁ e₂ : ℝ → ℝ × P → ℝ³} {lam : ℝ × P → ℝ},
      IsOpen V → Convex ℝ V → 0 < T →
      IsTubeFamily L (n+3) M m₀ (Icc 0 T ×ˢ V) lam γ e₁ e₂ →
      ∃ ζ : P → Field,
        (∀ p ∈ V, IsWaveCutoff L T ϱ (fun s t ↦ γ s (t,p)) (fun s t ↦ e₁ s (t,p)) (fun s t ↦ e₂ s (t,p)) (ζ p)) ∧
        Bounds n (univ ×ˢ (Icc 0 T ×ˢ V)) (uncurry (ambientPhase ζ)) (fun _ ↦ Z) ∧
        ∀ v ∈ Icc 0 T ×ˢ V, IsTubeRadius L (γ · v) ϱ := by
  obtain ⟨d,hd,h⟩ := tube_cutoff (P := ℝ × P) hL hm₀ M
  obtain ⟨r,hr,hTube⟩ := TubeCutoff.uniform_radius (P := ℝ × P) hL hm₀ M
  refine ⟨min d r,lt_min hd hr,?_⟩
  intro ϱ hϱ hϱd n
  obtain ⟨C,h⟩ := h n
  let Z := 1 + ∑ k ∈ Finset.range (n+1), |C| * (ϱ^k)⁻¹
  have hZ : 0 ≤ Z := by dsimp [Z]; positivity
  refine ⟨Z,hZ,?_⟩
  intro V T γ e₁ e₂ lam ho hv hT hG
  let K := Icc 0 T ×ˢ V
  have hK := (uniqueDiffOn_Icc hT).prod ho.uniqueDiffOn
  have hKv := (convex_Icc 0 T).prod hv
  obtain ⟨χ,hχ,hpull,hval,hb⟩ := h hϱ (hϱd.trans (min_le_left _ _)) hKv hK hG
  let ζ : P → Field := fun p x t ↦ 1 - χ x (t,p)
  have hZs : Bounds n (univ ×ˢ K) (uncurry (ambientPhase ζ)) (fun _ ↦ Z) := by
    refine ⟨contDiffOn_const.sub hχ,?_⟩
    intro k hk z hz
    have H := hb k hk z.1 z.2 hz.2
    have hb' : C*(ϱ^k)⁻¹ ≤ Z-1 := by
      have hh := Finset.single_le_sum (f := fun k ↦ |C| * (ϱ^k)⁻¹)
        (fun k _ ↦ by positivity) (Finset.mem_range.mpr (by omega : k < n+1))
      have hc := mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity : 0 ≤ (ϱ^k)⁻¹)
      dsimp [Z]
      linarith
    have hD : UniqueDiffOn ℝ ((univ : Set ℝ³) ×ˢ K) := uniqueDiffOn_univ.prod hK
    change ‖iteratedFDerivWithin ℝ k ((fun _ : ℝ³ × (ℝ × P) ↦ (1:ℝ)) - uncurry χ)
      (univ ×ˢ K) z‖ ≤ Z
    rw [iteratedFDerivWithin_sub_apply contDiffWithinAt_const ((hχ z hz).of_le (by simp)) hD hz]
    have hOne := (JetBound.const (N := n) (S := (univ : Set ℝ³) ×ˢ K) (1:ℝ)).bound k hk z hz
    rw [norm_one] at hOne
    exact (norm_sub_le _ _).trans (by linarith)
  refine ⟨ζ,?_,hZs,fun v hv ↦ hTube (by omega : 2 ≤ n+3) hK hG v hv ϱ
    ⟨hϱ,hϱd.trans (min_le_right _ _)⟩⟩
  intro p hp
  refine ⟨(slabFamily_smooth hZs.smooth).slice hp,?_,?_,?_⟩
  · intro s t ht z hz
    exact congrArg (fun a : ℝ ↦ 1-a)
      (hpull (t,p) ⟨ht,hp⟩ s z (hz.trans_le (hϱd.trans (min_le_left _ _))))
  · rintro x t ht ⟨s,hs⟩
    change 1 - χ x (t,p) = 0
    rw [(hval (t,p) ⟨ht,hp⟩ x).2.2 s hs,sub_self]
  · intro x t ht hs
    change 1 - χ x (t,p) = 1
    rw [(hval (t,p) ⟨ht,hp⟩ x).2.1 hs,sub_zero]

def familyAmplitude (ρ L T ε : ℝ) (γ : ℝ → ℝ × P → ℝ³) (ζ : P → Field) : P → Field :=
  fun p ↦ cutAmplitude ρ L T ε (fun s t ↦ γ s (t,p)) (ζ p)

def familySource (ρ L T ε : ℝ) (γ : ℝ → ℝ × P → ℝ³) (ζ : P → Field) : P → Field :=
  fun p ↦ cutWaveSource ρ L T ε (fun s t ↦ γ s (t,p)) (ζ p)

set_option maxHeartbeats 1700000 in
private theorem normalized_cut_bounds {V : Set P} {T A G ℓ : ℝ} {n : ℕ}
    (hu : UniqueDiffOn ℝ V) (hT : 0 < T) (hA : 0 ≤ A) (hG : 1 ≤ G) (hℓ : 0 ≤ ℓ) (hℓG : ℓ ≤ G)
    {W : ℝ³ → ℝ × P → ℝ³} {Q χ : ℝ³ → ℝ × P → ℝ}
    (hW : Bounds (n+1) (univ ×ˢ (Icc 0 T ×ˢ V)) (uncurry W) (fun z ↦ A*Wave.weight z.1))
    (hQ : Bounds (n+1) (univ ×ˢ (Icc 0 T ×ˢ V)) (uncurry Q) (fun z ↦ A*Wave.weight z.1))
    (hχ : Bounds (n+1) (univ ×ˢ (Icc 0 T ×ˢ V)) (uncurry χ) (fun _ ↦ A)) :
    let N := A+‖innerSL ℝ (E := ℝ³)‖*(2:ℝ)^(n+1)*A*A
    let D := ‖ContinuousLinearMap.mul ℝ ℝ‖*(2:ℝ)^(n+1)*A*N
    let f := fun x v ↦ χ x v * (ℓ*Q x v + ‖W x v‖^2)
    Bounds (n+1) (univ ×ˢ (Icc 0 T ×ˢ V)) (uncurry f) (fun z ↦ D*G*Wave.weight z.1) ∧
    Bounds n (univ ×ˢ (Icc 0 T ×ˢ V))
      (fun z : ℝ³ × ℝ × P ↦ (ℓ/2)*slabRate T (slabFamily f z.2.2) z.1 z.2.1 +
        SlowExterior.regularTransport (fun x t ↦ W x (t,z.2.2)) (slabFamily f z.2.2) z.1 z.2.1)
      (fun z ↦ (D+3*(‖ContinuousLinearMap.mul ℝ ℝ‖*(2:ℝ)^n*A*D))*G^2*Wave.weight z.1) := by
  intro N D f
  let S := (univ : Set ℝ³) ×ˢ (Icc 0 T ×ˢ V)
  have hS : UniqueDiffOn ℝ S := uniqueDiffOn_univ.prod ((uniqueDiffOn_Icc hT).prod hu)
  let M := ‖innerSL ℝ (E := ℝ³)‖*(2:ℝ)^(n+1)*A*A
  have hM : 0 ≤ M := by positivity
  have hG₀ : 0 ≤ G := one_pos.le.trans hG
  have hN : 0 ≤ N := by dsimp [N]; positivity
  have hD : 0 ≤ D := by dsimp [D,N]; positivity
  have hG₂ : G ≤ G^2 := by rw [pow_two]; exact le_mul_of_one_le_right hG₀ hG
  have hsquare : Bounds (n+1) S (fun z ↦ ‖W z.1 z.2‖^2) (fun z ↦ M*Wave.weight z.1) := by
    refine ((hW.bilinear (innerSL ℝ) hW hS).congr (fun _ _ ↦ (real_inner_self_eq_norm_sq _).symm)).mono ?_
    intro z _
    rw [show (‖innerSL ℝ (E := ℝ³)‖*(2:ℝ)^(n+1))*(A*Wave.weight z.1)*(A*Wave.weight z.1) =
      (M*Wave.weight z.1)*Wave.weight z.1 by dsimp [M]; ring]
    exact mul_le_of_le_one_right (mul_nonneg hM (Wave.weight_nonneg _)) (weight_le_one z.1)
  have hbase : Bounds (n+1) S (fun z ↦ ℓ*Q z.1 z.2 + ‖W z.1 z.2‖^2)
      (fun z ↦ N*G*Wave.weight z.1) := by
    refine ((hQ.seedScale hS ℓ).add hsquare hS).mono ?_
    intro z _
    rw [abs_of_nonneg hℓ]
    have w₀ := Wave.weight_nonneg z.1
    calc
      _ ≤ G*(A*Wave.weight z.1) + (M*G)*Wave.weight z.1 :=
        add_le_add (mul_le_mul_of_nonneg_right hℓG (mul_nonneg hA w₀))
          (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hM hG) w₀)
      _ = _ := by dsimp [N,M]; ring
  have hf : Bounds (n+1) S (uncurry f) (fun z ↦ D*G*Wave.weight z.1) :=
    ((hχ.bilinear (ContinuousLinearMap.mul ℝ ℝ) hbase hS).congr
      (g := uncurry f) (fun _ _ ↦ rfl)).mono (fun _ _ ↦ by dsimp only [D]; ring_nf; rfl)
  have hrate := (joint_slab_rate (f := f) hT hu hf).seedScale hS (ℓ/2)
  have hfb : Bounds (n+1) S (uncurry f) (fun _ ↦ D*G) :=
    hf.mono (fun z _ ↦ mul_le_of_le_one_right (mul_nonneg hD hG₀) (weight_le_one z.1))
  have htr := joint_transport hT hu (hW.of_le_order (Nat.le_succ n)) hfb
  refine ⟨hf,((hrate.add htr hS).congr (fun _ _ ↦ rfl)).mono ?_⟩
  intro z _
  rw [abs_of_nonneg (by positivity : 0 ≤ ℓ/2)]
  have hw := Wave.weight_nonneg z.1
  have hrate' : ℓ/2*(D*G*Wave.weight z.1) ≤ D*G^2*Wave.weight z.1 := by
    rw [show D*G^2*Wave.weight z.1 = G*(D*G*Wave.weight z.1) by ring]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have htr' : (3*(‖ContinuousLinearMap.mul ℝ ℝ‖*(2:ℝ)^n*A*(D*G)))*Wave.weight z.1 ≤
      (3*(‖ContinuousLinearMap.mul ℝ ℝ‖*(2:ℝ)^n*A*D))*G^2*Wave.weight z.1 := by
    rw [show 3*(‖ContinuousLinearMap.mul ℝ ℝ‖*(2:ℝ)^n*A*(D*G)) =
      (3*(‖ContinuousLinearMap.mul ℝ ℝ‖*(2:ℝ)^n*A*D))*G by ring]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hG₂ (by positivity)) hw
  exact (add_le_add hrate' htr').trans_eq (by ring)

private def familyVelocity (T : ℝ) (γ : ℝ → ℝ × P → ℝ³) (s : ℝ) (v : ℝ × P) : ℝ³ :=
  derivWithin (fun t ↦ γ s (t,v.2)) (Icc 0 T) v.1

set_option maxHeartbeats 700000 in
private theorem cubic_family_phase_data {L ρ D : ℝ} (hL : 0 < L) (hρ : 0 < ρ) (hD : 2 ≤ D) (n : ℕ) :
    ∃ B ≥ 0, ∀ {V : Set P} {T : ℝ} {γ : ℝ → ℝ × P → ℝ³},
      IsOpen V → Convex ℝ V → 0 < T →
      let K := Icc 0 T ×ˢ V
      JetBound (n+1) (univ ×ˢ K) (uncurry γ) D →
      (∀ v ∈ K, Periodic (γ · v) L) →
      (∀ p ∈ V, ∃ A, ∀ t ∈ Icc 0 T, vectorArea L (γ · (t,p)) = A) →
      Bounds n (univ ×ˢ K) (uncurry (SeedFamily.regularV ρ L γ)) (fun z ↦ B*Wave.weight z.1) ∧
        Bounds n (univ ×ˢ K) (uncurry (SeedFamily.regularP ρ L γ (familyVelocity T γ)))
          (fun z ↦ B*Wave.weight z.1) := by
  obtain ⟨a,ha,ha'⟩ := potential_gradient_exterior
  obtain ⟨B,hB,hDR⟩ := SeedFamily.regular_weighted (Q := ℝ × P) hρ hL hD ha n ha'
  refine ⟨B,hB,?_⟩
  intro V T γ ho hv hT K hγ hper harea
  have hu : UniqueDiffOn ℝ V := ho.uniqueDiffOn
  have hvel : JetBound n (univ ×ˢ K) (uncurry (familyVelocity T γ)) D := family_time_jet hT hu hγ
  obtain ⟨hW,_,hR⟩ := hDR ((convex_Icc 0 T).prod hv) ((uniqueDiffOn_Icc hT).prod hu) hγ hvel hper
  refine ⟨hW,hR.congr ?_⟩
  intro z hz
  obtain ⟨A,hA⟩ := harea z.2.2 hz.2.2
  have hsm := family_slab_slice hγ.smooth hz.2.2
  have he := momentRate_zero hT hsm (fun t ht ↦ hper (t,z.2.2) ⟨ht,hz.2.2⟩) hA hz.2.1
  change SeedFamily.regularP ρ L γ (familyVelocity T γ) z.1 z.2 =
    SeedFamily.regularR ρ L a γ (familyVelocity T γ) z.1 z.2
  have hm : momentRate L (γ · z.2) (familyVelocity T γ · z.2) = 0 := he
  simp [SeedFamily.regularR,SeedFamily.coefficient,hm]

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
private theorem familyAmplitude_scaled {ρ L T ε : ℝ} {γ : ℝ → ℝ × P → ℝ³} {ζ : P → Field}
    {f : ℝ³ → ℝ × P → ℝ}
    (he : ∀ x v, f x v = ζ v.2 x v.1 *
      (|Real.log ε| * SeedFamily.regularP ρ L γ (familyVelocity T γ) x v +
        ‖SeedFamily.regularV ρ L γ x v‖^2)) (p : P) :
    familyAmplitude ρ L T ε γ ζ p = ε^2 • slabFamily f p := by
  funext x t
  change ζ p x t*(ε^2*(|Real.log ε| * SeedFamily.regularP ρ L γ (familyVelocity T γ) x (t,p) +
    ‖SeedFamily.regularV ρ L γ x (t,p)‖^2)) = ε^2*f x (t,p)
  rw [he]
  ring

set_option maxHeartbeats 500000 in
private theorem familySource_scaled {V : Set P} {ρ L T ε : ℝ} {γ : ℝ → ℝ × P → ℝ³}
    {ζ : P → Field} {f : ℝ³ → ℝ × P → ℝ}
    (hf : IsSmoothSlabFamily V T (slabFamily f))
    (he : ∀ p, familyAmplitude ρ L T ε γ ζ p = ε^2 • slabFamily f p)
    {z : ℝ³ × ℝ × P} (hz : z ∈ (univ : Set ℝ³) ×ˢ (Icc 0 T ×ˢ V)) :
    familySource ρ L T ε γ ζ z.2.2 z.1 z.2.1 = ε^2*((|Real.log ε|/2)*slabRate T (slabFamily f z.2.2) z.1 z.2.1 +
      regularTransport (fun x t ↦ SeedFamily.regularV ρ L γ x (t,z.2.2)) (slabFamily f z.2.2) z.1 z.2.1) := by
  let W := SeedFamily.regularV ρ L γ
  have hs := hf.slice hz.2.2
  have hTscale : slabRate T (ε^2 • slabFamily f z.2.2) z.1 z.2.1 =
      ε^2*slabRate T (slabFamily f z.2.2) z.1 z.2.1 := by
    have hd := (FarResidual.time_slice hs z.1).differentiableOn (by simp) _ hz.2.1
    exact derivWithin_const_mul (ε^2) hd
  have hXscale : regularTransport (fun x t ↦ W x (t,z.2.2)) (ε^2 • slabFamily f z.2.2) z.1 z.2.1 =
      ε^2*regularTransport (fun x t ↦ W x (t,z.2.2)) (slabFamily f z.2.2) z.1 z.2.1 := by
    have hd := FarResidual.space_slice hs hz.2.1
    change ⟪W z.1 z.2,gradient (fun x ↦ ε^2*slabFamily f z.2.2 x z.2.1) z.1⟫_ℝ = _
    rw [ModulationTime.gradient_mul_of_smooth hd,real_inner_smul_right]; rfl
  change (|Real.log ε|/2)*slabRate T (familyAmplitude ρ L T ε γ ζ z.2.2) z.1 z.2.1 +
    regularTransport (fun x t ↦ W x (t,z.2.2)) (familyAmplitude ρ L T ε γ ζ z.2.2) z.1 z.2.1 = _
  rw [he,hTscale,hXscale]
  ring

set_option maxHeartbeats 1200000 in
theorem cubic_family_source {L ρ D Z : ℝ} (hL : 0 < L) (hρ : 0 < ρ) (hD : 2 ≤ D)
    (hZ : 0 ≤ Z) (n : ℕ) :
    ∃ C ≥ 0, ∀ {V : Set P} {T ε G : ℝ} {γ : ℝ → ℝ × P → ℝ³} {ζ : P → Field},
      IsOpen V → Convex ℝ V → 0 < T → 1 ≤ G → |Real.log ε| ≤ G →
      let K := Icc 0 T ×ˢ V
      JetBound (n+2) (univ ×ˢ K) (uncurry γ) D →
      (∀ v ∈ K, Periodic (γ · v) L) →
      (∀ p ∈ V, ∃ A, ∀ t ∈ Icc 0 T, vectorArea L (γ · (t,p)) = A) →
      Bounds (n+1) (univ ×ˢ K) (uncurry (ambientPhase ζ)) (fun _ ↦ Z) →
      Bounds (n+1) (univ ×ˢ K) (uncurry (ambientPhase (familyAmplitude ρ L T ε γ ζ)))
        (fun z ↦ (C*G*ε^2)*Wave.weight z.1) ∧
      Bounds n (univ ×ˢ K) (uncurry (ambientPhase (familySource ρ L T ε γ ζ)))
        (fun z ↦ (C*G^2*ε^2)*Wave.weight z.1) := by
  obtain ⟨B,hB,hDR⟩ := cubic_family_phase_data (P := P) hL hρ hD (n+1)
  let Lm := ContinuousLinearMap.mul ℝ ℝ
  let A := Z+B
  let N := A+‖innerSL ℝ (E := ℝ³)‖*(2:ℝ)^(n+1)*A*A
  let D₀ := ‖Lm‖*(2:ℝ)^(n+1)*A*N
  let C := D₀ + 3*(‖Lm‖*(2:ℝ)^n*A*D₀) + 1
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hC : 0 ≤ C := by dsimp [C,D₀,N]; positivity
  refine ⟨C,hC,?_⟩
  intro V T ε G γ ζ ho hv hT hG hl K hγ hper harea hζ
  have hGu : 0 ≤ G := zero_le_one.trans hG
  have hu : UniqueDiffOn ℝ V := ho.uniqueDiffOn
  have hKu := (uniqueDiffOn_Icc hT).prod hu
  have hS : UniqueDiffOn ℝ ((univ : Set ℝ³) ×ˢ K) := uniqueDiffOn_univ.prod hKu
  let W := SeedFamily.regularV ρ L γ
  let Q := SeedFamily.regularP ρ L γ (familyVelocity T γ)
  obtain ⟨hW,hR⟩ := hDR (V := V) (T := T) (γ := γ) ho hv hT hγ hper harea
  have hBA : B ≤ A := le_add_of_nonneg_left hZ
  have hZA : Z ≤ A := le_add_of_nonneg_right hB
  have hWA : Bounds (n+1) (univ ×ˢ K) (uncurry W) (fun z ↦ A*Wave.weight z.1) :=
    ⟨hW.smooth,fun k hk z hz ↦ (hW.bound k hk z hz).trans (mul_le_mul_of_nonneg_right hBA (Wave.weight_nonneg _))⟩
  have hQA : Bounds (n+1) (univ ×ˢ K) (uncurry Q) (fun z ↦ A*Wave.weight z.1) :=
    ⟨hR.smooth,fun k hk z hz ↦ (hR.bound k hk z hz).trans (mul_le_mul_of_nonneg_right hBA (Wave.weight_nonneg _))⟩
  have hζA : Bounds (n+1) (univ ×ˢ K) (uncurry (ambientPhase ζ)) (fun _ ↦ A) :=
    ⟨hζ.smooth,fun k hk z hz ↦ (hζ.bound k hk z hz).trans hZA⟩
  let f := fun x v ↦ ambientPhase ζ x v * (|Real.log ε| * Q x v + ‖W x v‖^2)
  obtain ⟨hf,hSsrc⟩ := normalized_cut_bounds (n := n) (W := W) (Q := Q) (χ := ambientPhase ζ)
    hu hT hA hG (abs_nonneg _) hl hWA hQA hζA
  have hD₀ : 0 ≤ D₀ := by dsimp [D₀,N]; positivity
  have hDH : D₀ ≤ C := by dsimp [C]; linarith [show 0 ≤ 3*(‖Lm‖*(2:ℝ)^n*A*D₀) by positivity]
  have hHC : D₀+3*(‖Lm‖*(2:ℝ)^n*A*D₀) ≤ C := le_add_of_nonneg_right zero_le_one
  have hH₀ : Bounds (n+1) (univ ×ˢ K) (uncurry f) (fun z ↦ D₀*G*Wave.weight z.1) := hf
  have heAmp (p : P) : familyAmplitude ρ L T ε γ ζ p = ε^2 • slabFamily f p :=
    familyAmplitude_scaled (ρ := ρ) (L := L) (T := T) (ε := ε) (γ := γ) (ζ := ζ) (f := f) (fun _ _ ↦ rfl) p
  have hH : Bounds (n+1) (univ ×ˢ K) (uncurry (ambientPhase (familyAmplitude ρ L T ε γ ζ)))
      (fun z ↦ (C*G*ε^2)*Wave.weight z.1) :=
    ((hH₀.seedScale hS (ε^2)).congr (g := uncurry (ambientPhase (familyAmplitude ρ L T ε γ ζ)))
      (fun z _ ↦ congrFun (congrFun (heAmp z.2.2) z.1) z.2.1)).mono (fun z _ ↦ by
        rw [abs_of_nonneg (sq_nonneg ε),show ε^2*(D₀*G*Wave.weight z.1) =
          (D₀*G*ε^2)*Wave.weight z.1 by ring]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hDH hGu) (sq_nonneg ε)) (Wave.weight_nonneg z.1))
  refine ⟨hH,?_⟩
  refine ((hSsrc.seedScale hS (ε^2)).congr
    (g := uncurry (ambientPhase (familySource ρ L T ε γ ζ))) ?_).mono ?_
  · intro z hz
    exact familySource_scaled (ρ := ρ) (L := L) (T := T) (ε := ε) (γ := γ) (ζ := ζ) (f := f)
      (slabFamily_smooth hH₀.smooth) heAmp hz
  · intro z _
    rw [abs_of_nonneg (sq_nonneg ε)]
    change ε^2*((D₀+3*(‖Lm‖*(2:ℝ)^n*A*D₀))*G^2*Wave.weight z.1) ≤ _
    rw [show ε^2*((D₀+3*(‖Lm‖*(2:ℝ)^n*A*D₀))*G^2*Wave.weight z.1) =
      ((D₀+3*(‖Lm‖*(2:ℝ)^n*A*D₀))*G^2*ε^2)*Wave.weight z.1 by ring]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hHC (sq_nonneg G)) (sq_nonneg ε)) (Wave.weight_nonneg z.1)

def fastFamilyAmplitude (ρ L T ε : ℝ) (γ : ℝ → ℝ × P → ℝ³) (ζ : P → Field) : P → Field :=
  fun p x τ ↦ familyAmplitude ρ L T ε γ ζ p x (FarResidual.scale ε*τ)

def fastFamilySource (ρ L T ε : ℝ) (γ : ℝ → ℝ × P → ℝ³) (ζ : P → Field) : P → Field :=
  fun p x τ ↦ familySource ρ L T ε γ ζ p x (FarResidual.scale ε*τ)

set_option maxHeartbeats 1300000 in
theorem family_wave_factors {L ρ D Z : ℝ} (hL : 0 < L) (hρ : 0 < ρ) (hD : 2 ≤ D)
    (hZ : 0 ≤ Z) (m q : ℕ) :
    ∃ C ≥ 0, ∀ {V : Set P} {T ε G : ℝ} {γ : ℝ → ℝ × P → ℝ³} {ζ : P → Field},
      IsOpen V → Convex ℝ V → 0 < T → 0 < ε → ε ≤ 1/2 → 1 ≤ G → |Real.log ε| ≤ G →
      let c := FarResidual.scale ε
      let S := T/c
      let K := Icc 0 T ×ˢ V
      Real.log (2+S) ≤ G →
      JetBound (m+q+3) (univ ×ˢ K) (uncurry γ) D →
      (∀ v ∈ K, Periodic (γ · v) L) →
      (∀ p ∈ V, ∃ A, ∀ t ∈ Icc 0 T, vectorArea L (γ · (t,p)) = A) →
      Bounds (m+q+2) (univ ×ˢ K) (uncurry (ambientPhase ζ)) (fun _ ↦ Z) →
      let H := fastFamilyAmplitude ρ L T ε γ ζ
      let F := fastFamilySource ρ L T ε γ ζ
      let A : P → Field := fun p ↦ kirchhoff (F p)
      let B : P → Field := fun p ↦ waveAmplitude ε S (H p) (F p)
      let Q := ε^2*(C*G^3)
      IsSmoothSlabFamily V S H ∧ IsSmoothSlabFamily V S F ∧
      IsSmoothSlabFamily V S A ∧ IsSmoothSlabFamily V S B ∧
      OnJets V q H (Cubic S (m+1) Q) ∧ OnJets V q F (Cubic S (m+1) Q) ∧
      OnJets V q A (fun f ↦ Weighted S (m+1) Q (fun x ↦ (Wave.bracket x)⁻¹) f) ∧
      OnJets V q B (fun f ↦ Weighted S m Q (fun x ↦ (Wave.bracket x)⁻¹) f) := by
  obtain ⟨C,hC,hSrc⟩ := cubic_family_source (P := P) hL hρ hD hZ (m+q+1)
  obtain ⟨D,hD,hWave⟩ := wave_factors m
  let E := C+D*C
  refine ⟨E,by dsimp [E]; positivity,?_⟩
  intro V T ε G γ ζ ho hv hT hε hε₂ hG hl c S K hLog hγ hper harea hζ H F A B Q
  have hε₁ : ε < 1 := by linarith
  have hc : 0 < c := FarResidual.scale_pos hε hε₁
  have hc₁ : c ≤ 1 := CycleWave.scale_le_one hε hε₁
  have hS : 0 < S := div_pos hT hc
  have hTS : c*S = T := by dsimp [S]; rw [mul_div_cancel₀ _ hc.ne']
  have hu : UniqueDiffOn ℝ V := ho.uniqueDiffOn
  obtain ⟨hHb,hFb⟩ := hSrc ho hv hT hG hl hγ hper harea hζ
  have hHfast : Bounds (m+1+q) (univ ×ˢ (Icc 0 S ×ˢ V))
      (uncurry (ambientPhase H)) (fun z ↦ (C*G*ε^2)*Wave.weight z.1) := by
    have H' := joint_fast_bounds hu hS hc hc₁ (by norm_num : (0:ℝ) ≤ 1) (hTS.symm ▸ hHb)
    have H'' := H'.of_le_order (by omega : m+1+q ≤ m+q+1+1)
    have H₀ := H''.congr (g := uncurry (ambientPhase H)) (fun z _ ↦ by
      change familyAmplitude ρ L T ε γ ζ z.2.2 z.1 (c*z.2.1) =
        1*familyAmplitude ρ L (c*S) ε γ ζ z.2.2 z.1 (c*z.2.1)
      rw [hTS,one_mul])
    simpa only [one_mul] using H₀
  have hFfast : Bounds (m+1+q) (univ ×ˢ (Icc 0 S ×ˢ V))
      (uncurry (ambientPhase F)) (fun z ↦ (C*G^2*ε^2)*Wave.weight z.1) := by
    have H' := joint_fast_bounds hu hS hc hc₁ (by norm_num : (0:ℝ) ≤ 1) (hTS.symm ▸ hFb)
    have H₀ := H'.congr (g := uncurry (ambientPhase F)) (fun z _ ↦ by
      change familySource ρ L T ε γ ζ z.2.2 z.1 (c*z.2.1) =
        1*familySource ρ L (c*S) ε γ ζ z.2.2 z.1 (c*z.2.1)
      rw [hTS,one_mul])
    simpa only [one_mul,Nat.add_right_comm] using H₀
  have hHs : IsSmoothSlabFamily V S H := slabFamily_smooth hHfast.smooth
  have hFs : IsSmoothSlabFamily V S F := slabFamily_smooth hFfast.smooth
  have ha : IsSmoothSlabFamily V S A := (kirchhoff_family hv hu hS hFs).1
  have hb : IsSmoothSlabFamily V S B :=
    (hHs.add (contDiffOn_const.mul (ha.slabRate hu hS))).div_const 2
  have Hjets := weighted_param_jets hu hS (by positivity) hHfast
  have Fjets := weighted_param_jets hu hS (by positivity) hFfast
  have hG₀ : 0 ≤ G := zero_le_one.trans hG
  have hG₁ : G ≤ G^3 := by simpa only [pow_one] using pow_le_pow_right₀ hG (by decide : 1 ≤ 3)
  have hG₂ : G^2 ≤ G^3 := pow_le_pow_right₀ hG (by decide)
  have hW (x : ℝ³) : 0 ≤ (Wave.bracket x)⁻¹ := inv_nonneg.mpr (Wave.bracket_pos x).le
  have hE : C ≤ E := le_add_of_nonneg_right (by positivity)
  have hLog₀ : 0 ≤ Real.log (2+S) := Real.log_nonneg (by linarith)
  have hBH : C*G*ε^2 ≤ Q := by unfold Q; rw [mul_comm (ε^2)]; gcongr
  have hBF : C*G^2*ε^2 ≤ Q := by unfold Q; rw [mul_comm (ε^2)]; gcongr
  have hK : C*G*ε^2 + D*(C*G^2*ε^2)*Real.log (2+S) ≤ Q := calc
    _ ≤ C*G^3*ε^2 + D*(C*G^2*ε^2)*G := by gcongr
    _ = _ := by unfold Q E; ring
  refine ⟨hHs,hFs,ha,hb,
    fun j hj p hp v hv' ↦ (Hjets j hj p hp v hv').mono le_rfl hBH Wave.weight_nonneg,
    fun j hj p hp v hv' ↦ (Fjets j hj p hp v hv').mono le_rfl hBF Wave.weight_nonneg,?_⟩
  have hθ (j : ℕ) (hj : j ≤ q) (p : P) (hp : p ∈ V) (v : Fin j → P) (hv' : ∀ i, ‖v i‖ ≤ 1) :
      Weighted S (m+1) Q (fun x ↦ (Wave.bracket x)⁻¹) (paramJet V A j v p) ∧
      Weighted S m Q (fun x ↦ (Wave.bracket x)⁻¹) (paramJet V B j v p) := by
    obtain ⟨ha',hb'⟩ := hWave hS hε hε₁.le (Fjets j hj p hp v hv')
      ((Hjets j hj p hp v hv').mono (Nat.le_succ _) le_rfl Wave.weight_nonneg)
    have he (x : ℝ³) (t : ℝ) (ht : t ∈ Icc 0 S) :=
      kirchhoff_paramJet hv hu hS hFs j v hp x ht
    refine ⟨(ha'.mono le_rfl ((le_add_of_nonneg_left (by positivity)).trans hK) hW).congr
      (fun x t ht ↦ he x t ht), (hb'.mono le_rfl hK hW).congr ?_⟩
    intro x t ht
    have _hpa := (ha.paramJet hu hS j v).slice hp
    have hr := paramJet_slabRate ha ho hS j v hp x ht
    have hR : slabRate S (paramJet V A j v p) x t = slabRate S (kirchhoff (paramJet V F j v p)) x t :=
      derivWithin_congr (fun t ht ↦ he x t ht) (he x t ht)
    have hRsm := (ha.slabRate hu hS).parameter x ht
    have hHsm := hHs.parameter x ht
    let HF : P → ℝ := fun u ↦ H u x t
    let RF : P → ℝ := fun u ↦ slabRate S (A u) x t
    let Kf := (√2*ε) • RF
    have hKsm : ContDiffOn ℝ ∞ Kf V := hRsm.const_smul (√2*ε)
    have hAdd := iteratedFDerivWithin_add_apply
      (f := HF) (g := Kf) ((hHsm p hp).of_le (by simp : (j:ℕ∞ω) ≤ ∞))
      ((hKsm p hp).of_le (by simp : (j:ℕ∞ω) ≤ ∞)) hu hp
    have hScalar := iteratedFDerivWithin_const_smul_apply (a := √2*ε) (f := RF)
      ((hRsm p hp).of_le (by simp : (j:ℕ∞ω) ≤ ∞)) hu hp
    have hHalf := iteratedFDerivWithin_const_smul_apply (a := (1/2:ℝ)) (f := HF + Kf)
      (((show ContDiffOn ℝ ∞ HF V from hHsm).add hKsm p hp).of_le (by simp : (j:ℕ∞ω) ≤ ∞)) hu hp
    change iteratedFDerivWithin ℝ j (fun u ↦ (H u x t + √2*ε*slabRate S (A u) x t)/2) V p v =
      (paramJet V H j v p x t + √2*ε*slabRate S (kirchhoff (paramJet V F j v p)) x t)/2
    rw [show (fun u ↦ (H u x t + √2*ε*slabRate S (A u) x t)/2) =
      (1/2:ℝ) • (HF + Kf) by funext u; simp only [HF,Kf,RF,Pi.smul_apply,Pi.add_apply,smul_eq_mul]; ring,
      hHalf,hAdd,show Kf = (√2*ε) • RF from rfl,hScalar]
    simp only [smul_apply,add_apply,smul_eq_mul]
    change (1/2)*(paramJet V H j v p x t + √2*ε*paramJet V (fun u ↦ slabRate S (A u)) j v p x t) = _
    rw [hr,hR]
    ring
  exact ⟨fun j hj p hp v hv' ↦ (hθ j hj p hp v hv').1,
    fun j hj p hp v hv' ↦ (hθ j hj p hp v hv').2⟩

end GPFilament.FirstApproximationFamily

end
