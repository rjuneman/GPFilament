/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.NashMoser.SmoothFamilyCoefficients

/-! # The uniform first derivative of a solved linear family -/

@[expose] public section

open Function Filter Asymptotics
open scoped Topology

namespace GPFilament.NashMoser.SmoothFamily

variable {P X Y I : Type*} [NormedAddCommGroup P] [AddCommGroup X] [Module ℝ X]
  [AddCommGroup Y] [Module ℝ Y]
variable {N : ℕ → Seminorm ℝ X} {M : ℕ → Seminorm ℝ Y}
  {C : ℕ → ℝ} {K : ℕ → ℕ → ℝ → ℝ} {r : ℝ} {Φ : X → Y} {D : X → X → Y} {Q : X → X → X → Y}
  {A : JetSeq X Y} {Ψ : X → Y → X} {S : ℝ → X → X} {a : P}
  {z : P → X} {dz : P → X}

private theorem inverse_value_bound (H : IsTameProblem C r N M Φ D Ψ S) (hM : IsGraded M)
    {u : X} (hu : N 0 u ≤ r) (n : ℕ) (g : Y) :
    N n (Ψ u g) ≤ (C n*(2+N (n+1) u))*M (n+1) g := by
  have h := H.inv n u g hu
  have hM' := hM.mono (show 1 ≤ n+1 by omega) g
  have hp := apply_nonneg (N (n+1)) u
  have hc := zero_le_one.trans (H.one_le n)
  exact h.trans ((mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left hM' (by positivity))) hc).trans_eq (by ring))

set_option maxHeartbeats 600000 in
theorem uniform_solve (H : IsSmoothTameProblem C r N M Φ D Q Ψ S)
    (HA : HasHigherTameJets K r N M Φ D Q A) (hM : IsGraded M)
    (hzr : ∀ᶠ h in 𝓝 0, N 0 (z (a+h)) ≤ r) (hz : ∀ n, HasGradeDeriv (N n) z dz a)
    {g dg : P → I → Y} (hg : ∀ n, UniformDeriv (M n) a g dg) (n : ℕ) :
    UniformDeriv (N n) a (fun b v ↦ Ψ (z b) (g b v))
      (fun h v ↦ Ψ (z a) (dg h v-Q (z a) (dz h) (Ψ (z a) (g a v)))) := by
  let t (b : P × I) := ‖b.1‖
  let l := 𝓝 (0 : P) ×ˢ (⊤ : Filter I)
  let w (b : P) (v : I) := Ψ (z b) (g b v)
  let F (b : P × I) := g (a+b.1) b.2-g a b.2
  let G (b : P × I) := dg b.1 b.2-Q (z a) (dz b.1) (w a b.2)
  let U (b : P × I) := w (a+b.1) b.2-w a b.2
  have hz0 : N 0 (z a) ≤ r := by simpa only [add_zero] using hzr.self_of_nhds
  have hs : ∀ᶠ b : P × I in l, N 0 (z (a+b.1)) ≤ r := tendsto_fst.eventually hzr
  have ht₀ : t =o[l] fun _ ↦ (1 : ℝ) := norm_fst_isLittleO_one
  have hmono (k : ℕ) {l' : Filter (P × I)} {u : P × I → Y} {v : P × I → ℝ}
      (hu : (fun b ↦ M (k+1) (u b)) =O[l'] v) : (fun b ↦ M 1 (u b)) =O[l'] v :=
    seminorm_isBigO_mono hM (by omega) hu
  have hmono' (k : ℕ) {u : P × I → Y}
      (hu : (fun b ↦ M (k+1) (u b)) =o[l] t) : (fun b ↦ M 1 (u b)) =o[l] t := by
    refine (IsBigO.of_bound 1 (Eventually.of_forall fun b ↦ ?_)).trans_isLittleO hu
    rw [Real.norm_of_nonneg (apply_nonneg _ _),one_mul,Real.norm_of_nonneg (apply_nonneg _ _)]
    exact hM.mono (by omega) _
  have hbase (k : ℕ) (l' : Filter (P × I)) :
      ∀ᶠ _ in l', N 0 (z a) ≤ r ∧ N (k+1) (z a) ≤ N (k+1) (z a) :=
    Eventually.of_forall fun _ ↦ ⟨hz0,le_rfl⟩
  have hwValue (k : ℕ) : ∃ B ≥ 0, ∀ v, N k (w a v) ≤ B := by
    obtain ⟨B,hB,hBg⟩ := (hg (k+1)).value
    have hc := zero_le_one.trans (H.one_le k)
    have hz' := apply_nonneg (N (k+1)) (z a)
    refine ⟨(C k*(2+N (k+1) (z a)))*B,by positivity,fun v ↦ ?_⟩
    exact (inverse_value_bound H.toIsTameProblem hM hz0 k _).trans
      (mul_le_mul_of_nonneg_left (hBg v) (by positivity))
  have hwBase (k : ℕ) (l' : Filter (P × I)) :
      (fun b ↦ N k (w a b.2)) =O[l'] fun _ ↦ (1 : ℝ) := by
    obtain ⟨B,_,hB⟩ := hwValue k
    refine IsBigO.of_bound B (Eventually.of_forall fun b ↦ ?_)
    simpa only [Real.norm_of_nonneg (apply_nonneg _ _),norm_one,mul_one] using hB b.2
  have hwNear (k : ℕ) : (fun b ↦ N k (w (a+b.1) b.2)) =O[l] fun _ ↦ (1 : ℝ) := by
    let c := N (k+1) (z a)+1
    have hΔ := ((hz (k+1)).sub_isBigO.trans_isLittleO norm_isLittleO_one)
    have hb : ∀ᶠ h in 𝓝 0, N (k+1) (z (a+h)) ≤ c := by
      filter_upwards [((isLittleO_one_iff ℝ).mp hΔ).eventually_le_const one_pos] with h hh
      have h' := map_add_le_add (N (k+1)) (z (a+h)-z a) (z a)
      rw [sub_add_cancel] at h'
      exact h'.trans (by unfold c; linarith)
    have hbc : ∀ᶠ b : P × I in l, N 0 (z (a+b.1)) ≤ r ∧ N (k+1) (z (a+b.1)) ≤ c :=
      hs.and (tendsto_fst.eventually hb)
    have hu := (hg (k+1)).near_isBigO
    exact H.toIsTameProblem.inv_isBigO' hbc hu (hmono k hu)
  have hQ (k : ℕ) {l' : Filter (P × I)} {f : P × I → X} {s : P × I → ℝ}
      (hf : (fun b ↦ N (k+1) (f b)) =O[l'] s) :
      (fun b ↦ M k (Q (z a) (dz b.1) (f b))) =O[l'] (fun b ↦ t b*s b) := by
    rcases linearisation_taylor HA k hzr (hz (k+1)) with ⟨B,_,E,hE,hQ₀,hE₀⟩
    refine (IsBigO.of_bound B (Eventually.of_forall fun b ↦ ?_)).trans ((isBigO_refl t l').mul hf)
    rw [Real.norm_of_nonneg (apply_nonneg _ _),Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (apply_nonneg _ _))]
    exact (hQ₀ b.1 (f b)).trans_eq (mul_assoc ..)
  have hR (k : ℕ) {f : P × I → X}
      (hf : (fun b ↦ N (k+1) (f b)) =O[l] fun _ ↦ (1 : ℝ)) :
      (fun b ↦ M k (D (z (a+b.1)) (f b)-D (z a) (f b)-Q (z a) (dz b.1) (f b))) =o[l] t := by
    rcases linearisation_taylor HA k hzr (hz (k+1)) with ⟨B,_,E,hE,hQ₀,hE₀⟩
    have h := (hE.comp_tendsto (tendsto_fst (f := 𝓝 (0 : P)) (g := (⊤ : Filter I)))).mul_isBigO hf
    simp only [mul_one] at h
    refine (IsBigO.of_bound 1 ?_).trans_isLittleO h
    filter_upwards [tendsto_fst.eventually hE₀] with b hb
    rw [Real.norm_of_nonneg (apply_nonneg _ _),one_mul]
    exact (hb (f b)).trans (le_abs_self _)
  let E (b : P × I) := D (z (a+b.1)) (w (a+b.1) b.2)-D (z a) (w (a+b.1) b.2)-
      Q (z a) (dz b.1) (w (a+b.1) b.2)
  let L (b : P × I) := D (z (a+b.1)) (w (a+b.1) b.2)-D (z a) (w (a+b.1) b.2)
  have hE (k : ℕ) : (fun b ↦ M k (E b)) =o[l] t := hR k (hwNear (k+1))
  have hL (k : ℕ) : (fun b ↦ M k (L b)) =O[l] t := by
    have h := hQ k (hwNear (k+1))
    simp only [mul_one] at h
    simpa only [E,L,sub_add_cancel] using seminorm_isBigO_add (hE k).isBigO h
  have hU (k : ℕ) : (fun b ↦ N k (U b)) =O[l] t := by
    have h := seminorm_isBigO_sub (hg (k+1)).sub_isBigO (hL (k+1))
    have h' := H.toIsTameProblem.inv_isBigO' (hbase k l) h (hmono k h)
    refine h'.congr' ?_ EventuallyEq.rfl
    filter_upwards [hs] with b hb
    have hh : F b-L b = D (z a) (U b) := by
      unfold F L U w
      rw [H.right_inv _ _ hb, (H.deriv_linear _ hz0).map_sub,H.right_inv _ _ hz0]
      abel
    change N k (Ψ (z a) (F b-L b)) = N k (U b)
    rw [hh,H.left_inv _ _ hz0]
  have hDeriv (k : ℕ) : (fun b ↦ M k (G b)) =O[⊤] t := by
    have h := hQ k (hwBase (k+1) ⊤)
    simp only [mul_one] at h
    exact seminorm_isBigO_sub (hg k).deriv h
  refine ⟨hwValue n,H.toIsTameProblem.inv_isBigO' (hbase n ⊤) (hDeriv (n+1)) (hmono n (hDeriv (n+1))),?_⟩
  let Δ (b : P × I) := (F b-dg b.1 b.2)-E b-Q (z a) (dz b.1) (U b)
  have hΔ (k : ℕ) : (fun b ↦ M k (Δ b)) =o[l] t := by
    have hs' : (fun b ↦ t b*t b) =o[l] t := by
      simpa only [one_mul] using ht₀.mul_isBigO (isBigO_refl t l)
    exact seminorm_isLittleO_sub (seminorm_isLittleO_sub (hg k).error (hE k))
      ((hQ k (hU (k+1))).trans_isLittleO hs')
  have h := H.toIsTameProblem.inv_isLittleO (hbase n l) (hΔ (n+1)) (hmono' n (hΔ (n+1)))
  refine h.congr' ?_ EventuallyEq.rfl
  filter_upwards [hs] with b hb
  have hh : Δ b = D (z a) (U b)-G b := by
    unfold Δ F E U G w
    rw [H.right_inv _ _ hb, (H.deriv_linear _ hz0).map_sub,H.right_inv _ _ hz0,
      (H.quad_linear_right _ _ hz0).map_sub]
    abel
  change N n (Ψ (z a) (Δ b)) = N n (U b-Ψ (z a) (G b))
  rw [hh,H.inv_sub hz0,H.left_inv _ _ hz0]

end GPFilament.NashMoser.SmoothFamily

end
