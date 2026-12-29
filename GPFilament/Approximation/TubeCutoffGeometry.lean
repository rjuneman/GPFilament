/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.TransferSymbolTube
public import GPFilament.Phase.SolidAngleFamily

/-! # The uniform tube and its distance to the axis -/

@[expose] public noncomputable section

open Set Metric Function Filter InnerProductSpace
open scoped ContDiff InnerProductSpace Topology

namespace GPFilament.TubeCutoff

open PhaseKernel TransferSymbol

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "Fiber" => ℝ × ℝ²

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

theorem uniform_radius {L m : ℝ} (hL : 0 < L) (hm : 0 < m) (M : ℕ → ℝ) :
    ∃ r > 0, ∀ {N : ℕ} {K : Set P} {lam : P → ℝ} {γ e₁ e₂ : ℝ → P → ℝ³},
      2 ≤ N → UniqueDiffOn ℝ K → IsTubeFamily L N M m K lam γ e₁ e₂ →
      ∀ v ∈ K, ∀ d ∈ Ioc 0 r, IsTubeRadius L (γ · v) d := by
  let B := 1 + |M 1|
  let A := 1 + |M 2|
  let W := (1 + B * (2/m)) * A
  have hW : 0 < W := by dsimp [W,B,A]; positivity
  let r := m^2 / (2*W)
  have hr : 0 < r := by dsimp [r]; positivity
  refine ⟨r,hr,?_⟩
  intro N K lam γ e₁ e₂ hN hK hf v hv d hd
  let c : ℝ → ℝ³ := (γ · v)
  have hp : Periodic c L := (hf.periodic v hv).1
  have hfr := hf.framed v hv
  refine isTubeRadius_of_bounds (m := m) (B := B) (M := A) (c₀ := m) hL
    (hfr.smooth.of_le (by simp)) hp hm (fun s ↦ ?_) (fun s ↦ ?_) (fun s ↦ ?_) hm ?_ hd.1 ?_
  · rw [hfr.speed]
    exact chord_speed_lower hL hf hv s
  · have H := slice_bound hK hf.curve hv (n := 1) (by omega) s
    rw [iteratedDeriv_one] at H
    exact H.trans ((le_abs_self _).trans (le_add_of_nonneg_left zero_le_one))
  · have H := slice_bound hK hf.curve hv hN s
    rw [iteratedDeriv_succ' (n := 1),iteratedDeriv_one] at H
    exact H.trans ((le_abs_self _).trans (le_add_of_nonneg_left zero_le_one))
  · intro s s'
    let h := s - s' - (round (L⁻¹ * (s-s')) : ℝ) * L
    have hh : ‖((s-s' : ℝ) : AddCircle L)‖ = |h| := AddCircle.norm_eq L
    have hshort : |h| ≤ L/2 := by
      rw [← hh]
      simpa only [abs_of_pos hL] using
        AddCircle.norm_le_half_period (x := ((s-s' : ℝ) : AddCircle L)) L hL.ne'
    have hper : c (s'+h) = c s := by
      have he : s'+h = s + (-(round (L⁻¹ * (s-s'))) : ℤ) • L := by
        dsimp only [h]
        rw [zsmul_eq_mul,Int.cast_neg]
        ring
      rw [he,hp.zsmul]
    change m * ‖((s-s' : ℝ) : AddCircle L)‖ ≤ ‖c s - c s'‖
    rw [hh,← hper]
    exact hf.chord v hv s' h hshort
  · have he : (d + B*(2*d/m)) * A = d*W := by
      dsimp only [W]
      ring
    rw [he]
    calc
      d*W ≤ r*W := mul_le_mul_of_nonneg_right hd.2 hW.le
      _ = m^2/2 := by dsimp only [r]; field_simp [hW.ne']
      _ < m^2 := half_lt_self (pow_pos hm _)

/-- The tube distance is the length of the normal coordinate. -/
theorem chart_distance {L d lam : ℝ} (hL : 0 < L) {c e₁ e₂ : ℝ → ℝ³}
    (hf : IsFramedCurve lam c e₁ e₂) (hp : Periodic c L ∧ Periodic e₁ L ∧ Periodic e₂ L)
    (hd : IsTubeRadius L c d) (s : ℝ) {z : ℝ²} (hz : ‖z‖ < d) :
    infDist (tubePoint c e₁ e₂ s z) (range c) = ‖z‖ := by
  let X := tubePoint c e₁ e₂
  have hper : Periodic (X · z) L := fun s ↦ by
    change tubePoint c e₁ e₂ (s+L) z = tubePoint c e₁ e₂ s z
    simp only [tubePoint,hp.1 s,hp.2.1 s,hp.2.2 s]
  obtain ⟨a,ha,he⟩ := hper.exists_mem_Ico₀ hL s
  change X s z = X a z at he
  rw [show tubePoint c e₁ e₂ s z = X a z from he]
  let x := X a z
  have hnormal : x-c a = z 0 • e₁ a + z 1 • e₂ a := by
    dsimp [x,X,tubePoint]
    abel
  have hnorm : ‖x-c a‖ = ‖z‖ := hnormal ▸ hf.normal_norm a z
  have horth : ⟪x-c a,deriv c a⟫_ℝ = 0 := by
    rw [hnormal,← hf.tangentB a,real_inner_smul_right,(hf.normal_coeffs a z).1,mul_zero]
  have hle : infDist x (range c) ≤ ‖z‖ := by
    rw [← hnorm,← dist_eq_norm]
    exact infDist_le_dist_of_mem (mem_range_self a)
  change infDist x (range c) = ‖z‖
  refine le_antisymm hle (le_of_not_gt fun hlt ↦ ?_)
  let r := (infDist x (range c) + ‖z‖)/2
  have hr : 0 < r := by dsimp only [r]; linarith [infDist_nonneg (x := x) (s := range c)]
  have hrz : r < ‖z‖ := by dsimp only [r]; linarith
  have hxr : infDist x (range c) < r := by dsimp only [r]; linarith
  have hsmall := hd.mono hr (hrz.trans hz).le hL (hf.smooth.of_le (by simp)) hp.1
  obtain ⟨a',ha',_⟩ := hsmall.2 x hxr
  have H := (hd.2 x (hle.trans_lt hz)).unique ⟨ha,hnorm ▸ hz,horth⟩
    ⟨ha'.1,ha'.2.1.trans (hrz.trans hz),ha'.2.2⟩
  exact (not_lt_of_ge hrz.le) (by simpa only [← H,hnorm] using ha'.2.1)

theorem shrink_inverse {d D B : ℝ} (hle : d ≤ D) {K : Set P} {G : Fiber × P → ℝ³}
    (hInv : ∀ q ∈ tubeDomain D ×ˢ K, ∃ e : Fiber ≃L[ℝ] ℝ³,
      fiberDeriv G (tubeDomain D) K q = (e : Fiber →L[ℝ] ℝ³) ∧ ‖(e.symm : ℝ³ →L[ℝ] Fiber)‖ ≤ B) :
    ∀ q ∈ tubeDomain d ×ˢ K, ∃ e : Fiber ≃L[ℝ] ℝ³,
      fiberDeriv G (tubeDomain d) K q = (e : Fiber →L[ℝ] ℝ³) ∧ ‖(e.symm : ℝ³ →L[ℝ] Fiber)‖ ≤ B := by
  intro q hq
  have H : tubeDomain d ⊆ tubeDomain D := prod_mono_right (ball_subset_ball hle)
  have ho : IsOpen (tubeDomain d ×ˢ (univ : Set P)) := (isOpen_univ.prod isOpen_ball).prod isOpen_univ
  have hset : tubeDomain d ×ˢ K =ᶠ[𝓝 q] tubeDomain D ×ˢ K := by
    filter_upwards [ho.mem_nhds (show q ∈ tubeDomain d ×ˢ (univ : Set P) from ⟨hq.1,mem_univ _⟩)] with p hp
    exact ⟨fun h ↦ ⟨H h.1,h.2⟩,fun h ↦ ⟨hp.1,h.2⟩⟩
  obtain ⟨e,he,hB⟩ := hInv q ⟨H hq.1,hq.2⟩
  exact ⟨e,by simpa only [fiberDeriv,fderivWithin_congr_set hset] using he,hB⟩

set_option maxHeartbeats 600000 in
/-- A strict lower bound on distance to every point of the curve persists on a relative neighborhood. -/
theorem separated_neighborhood {L a : ℝ} (hL : 0 < L) {K : Set P} {γ : ℝ → P → ℝ³}
    (hγ : ContDiffOn ℝ ∞ (uncurry γ) (univ ×ˢ K)) (hp : ∀ v ∈ K, Periodic (γ · v) L)
    {p : ℝ³ × P} (hv : p.2 ∈ K) (h : ∀ s, a < ‖p.1-γ s p.2‖) :
    ∃ O : Set (ℝ³ × P), IsOpen O ∧ p ∈ O ∧ ∀ q ∈ (univ ×ˢ K) ∩ O, ∀ s, a < ‖q.1-γ s q.2‖ := by
  let S : Set (ℝ³ × P) := univ ×ˢ K
  let I := Icc 0 L
  let F : (ℝ³ × P) × ℝ → ℝ³ := uncurry (SolidAngle.separation γ)
  let D : Set ℝ³ := {y | a < ‖y‖}
  have hD : IsOpen D := isOpen_lt continuous_const continuous_norm
  have H : ContinuousOn F (S ×ˢ I) :=
    (SolidAngle.separation_smooth hγ).continuousOn.mono (Set.prod_mono_right (subset_univ _))
  have hbase (s : ℝ) (_ : s ∈ I) : F (p,s) ∈ D := h s
  obtain ⟨O,hO,hpO,hO'⟩ := SolidAngle.tube_open (S := S) (I := I) (F := F)
    isCompact_Icc (show p ∈ S from ⟨mem_univ _,hv⟩) H hD hbase
  refine ⟨O,hO,hpO,?_⟩
  intro q hq s
  have hqK : q.2 ∈ K := hq.1.2
  obtain ⟨b,hb,he⟩ := (hp q.2 hqK).exists_mem_Ico₀ hL s
  have hmm : (q,b) ∈ (S ∩ O) ×ˢ I := ⟨hq,Ico_subset_Icc_self hb⟩
  have hb' : a < ‖q.1-γ b q.2‖ := @hO' (q,b) hmm
  change γ s q.2 = γ b q.2 at he
  rw [he]
  exact hb'

end GPFilament.TubeCutoff
