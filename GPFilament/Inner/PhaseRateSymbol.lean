/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Phase.Symbols
import GPFilament.Approximation.CalculusJets
public import GPFilament.Phase.Quantitative

/-! # Scaled derivative estimates for symbols in the punctured tube -/

@[expose] public noncomputable section

open Set Function Filter ContinuousLinearMap
open scoped ContDiff Topology InnerProductSpace

namespace GPFilament.PhaseRate

open PhaseKernel SymbolCalculus

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

variable {Q E F G : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

abbrev disc (ρ : ℝ) : Set ℝ² := {z | 0 < ‖z‖ ∧ ‖z‖ < ρ}

theorem disc_open (ρ : ℝ) : IsOpen (disc ρ) :=
  (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)

def weight (a : ℤ) (b : ℕ) (r : ℝ) : ℝ := r ^ a * (1 + |Real.log r|)^b

theorem weight_nonneg (a : ℤ) (b : ℕ) {r : ℝ} (hr : 0 ≤ r) : 0 ≤ weight a b r := by
  unfold weight
  positivity

theorem scale_weight (a : ℤ) (b k : ℕ) {r : ℝ} (hr : 0 < r) :
    r^k * weight (a-k) b r = weight a b r := by
  unfold weight
  rw [← mul_assoc,← zpow_natCast r k,← zpow_add₀ hr.ne']
  congr 2
  omega

set_option maxHeartbeats 600000 in
theorem scaled_joint {N : ℕ} {C ρ : ℝ} {a : ℤ} {b : ℕ}
    {K : Set Q} {f : ℝ → Q → ℝ² → E} (hu : UniqueDiffOn ℝ K)
    (hf : IsTubeSymbol N C ρ a b K f)
    {s : ℝ} {v : Q} (hv : v ∈ K) {z : ℝ²} (hz : z ∈ disc ρ) {n : ℕ} (hn : n ≤ N) :
    let A := dilateAt ‖z‖ z
    ‖iteratedFDerivWithin ℝ n (fun p : (ℝ × Q) × ℝ² ↦ f p.1.1 p.1.2 (A p.2))
      ((univ ×ˢ K) ×ˢ (A ⁻¹' disc ρ)) ((s,v),0)‖ ≤ (2:ℝ)^N * max C 0 * weight a b ‖z‖ := by
  intro A
  let S := (univ : Set ℝ) ×ˢ K
  let U := A ⁻¹' disc ρ
  let g (p : ℝ × Q) (w : ℝ²) := f p.1 p.2 (A w)
  have hU := (disc_open ρ).preimage A.continuous
  have hS : UniqueDiffOn ℝ S := uniqueDiffOn_univ.prod hu
  have hp : (s,v) ∈ S := ⟨mem_univ _,hv⟩
  have h0 : (0 : ℝ²) ∈ U := by change z + ‖z‖ • (0:ℝ²) ∈ disc ρ; simpa only [smul_zero,add_zero] using hz
  have hg : ContDiffOn ℝ ∞ (uncurry g) (S ×ˢ U) :=
    hf.smooth.comp (contDiff_fst.prodMk (A.contDiff.comp contDiff_snd)).contDiffOn
      (fun p hp ↦ ⟨hp.1,hp.2⟩)
  have hw := weight_nonneg a b hz.1.le
  let B := max C 0 * weight a b ‖z‖
  have hB : 0 ≤ B := mul_nonneg (le_max_right _ _) hw
  change ‖iteratedFDerivWithin ℝ n (uncurry g) (S ×ˢ U) ((s,v),0)‖ ≤ _
  have hm (j k : ℕ) (hjk : j+k ≤ n) :
      ‖iteratedFDerivWithin ℝ j (fun p ↦ iteratedFDeriv ℝ k (g p) 0) S (s,v)‖ ≤ B := by
    have he : EqOn (fun p ↦ iteratedFDeriv ℝ k (g p) 0)
        (‖z‖^k • fun p : ℝ × Q ↦ iteratedFDeriv ℝ k (f p.1 p.2) z) S := by
      intro p hp
      have H : ContDiffOn ℝ ∞ (f p.1 p.2) (disc ρ) :=
        hf.smooth.comp (freezeLeft (J := ℝ²) p).contDiff.contDiffOn
          (show MapsTo (freezeLeft p) (disc ρ) (S ×ˢ disc ρ) from fun _ hw ↦ ⟨hp,hw⟩)
      exact iterated_dilateAt (disc_open ρ) hz k (H.of_le (by simp)) ‖z‖
    have hR := partial_iterated_smooth hS (disc_open ρ) hz hf.smooth k
    rw [he.iteratedFDerivWithin j hp,
      iteratedFDerivWithin_const_smul_apply ((hR.of_le (show (j : ℕ∞ω) ≤ ∞ by simp)) _ hp) hS hp,
      norm_smul,Real.norm_of_nonneg (pow_nonneg hz.1.le _)]
    have hC := hf.bound j k (hjk.trans hn) s v hv z hz.1 hz.2
    calc
      _ ≤ ‖z‖^k * (max C 0 * weight (a-k) b ‖z‖) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact hC.trans (by
          rw [weight,← mul_assoc]
          gcongr
          exact le_max_left _ _)
      _ = B := by rw [mul_left_comm,scale_weight a b k hz.1]
  have H := joint_jet_bound hS hU (f := g) hg hp h0 n hB (fun j k hj a b ↦ by
    rw [mixed_eval hS hU (f := g) hg hp h0 a b]
    exact ContinuousMultilinearMap.le_of_opNorm_le
      (ContinuousMultilinearMap.le_of_opNorm_le (hm j k hj) a) b)
  rw [mul_assoc]
  exact H.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hn) hB)

theorem from_scaled_joint {N : ℕ} {C ρ : ℝ} {a : ℤ} {b : ℕ}
    {K : Set Q} {f : ℝ → Q → ℝ² → E} (hu : UniqueDiffOn ℝ K)
    (hf : ContDiffOn ℝ ∞ (fun p : (ℝ × Q) × ℝ² ↦ f p.1.1 p.1.2 p.2) ((univ ×ˢ K) ×ˢ disc ρ))
    (h : ∀ (s : ℝ) (v : Q), v ∈ K → ∀ z ∈ disc ρ, ∀ n ≤ N,
      let A := dilateAt ‖z‖ z
      ‖iteratedFDerivWithin ℝ n (fun p : (ℝ × Q) × ℝ² ↦ f p.1.1 p.1.2 (A p.2))
        ((univ ×ˢ K) ×ˢ (A ⁻¹' disc ρ)) ((s,v),0)‖ ≤ C * weight a b ‖z‖) :
    IsTubeSymbol N C ρ a b K f := by
  refine ⟨hf,fun n k hnk s v hv z hz hzρ ↦ ?_⟩
  have H := scaled_mixed_bound (uniqueDiffOn_univ.prod hu) (disc_open ρ)
    (show (s,v) ∈ univ ×ˢ K from ⟨mem_univ _,hv⟩) (show z ∈ disc ρ from ⟨hz,hzρ⟩)
    hf n k hz
  have B := H.trans (h s v hv z ⟨hz,hzρ⟩ (n+k) hnk)
  apply (mul_le_mul_iff_right₀ (pow_pos hz k)).mp
  calc
    ‖z‖ ^ k * _ ≤ C * weight a b ‖z‖ := B
    _ = ‖z‖ ^ k * (C * ‖z‖ ^ (a-k) * (1+|Real.log ‖z‖|)^b) := by
      rw [mul_left_comm,← scale_weight a b k hz]
      unfold weight
      ring

theorem symbol_bilinear {N : ℕ} {C D ρ : ℝ} {a a' : ℤ} {b b' : ℕ}
    {K : Set Q} {f : ℝ → Q → ℝ² → E} {g : ℝ → Q → ℝ² → F}
    (hu : UniqueDiffOn ℝ K) (A : E →L[ℝ] F →L[ℝ] G)
    (hf : IsTubeSymbol N C ρ a b K f) (hg : IsTubeSymbol N D ρ a' b' K g) :
    IsTubeSymbol N (‖A‖ * (2:ℝ)^N * ((2:ℝ)^N * max C 0) * ((2:ℝ)^N * max D 0))
      ρ (a+a') (b+b') K (fun s v z ↦ A (f s v z) (g s v z)) := by
  apply from_scaled_joint hu (A.isBoundedBilinearMap.contDiff.comp_contDiffOn (hf.smooth.prodMk hg.smooth))
  intro s v hv z hz n hn B
  let U := B ⁻¹' disc ρ
  let S := (univ : Set ℝ) ×ˢ K
  let f' (p : (ℝ × Q) × ℝ²) := f p.1.1 p.1.2 (B p.2)
  let g' (p : (ℝ × Q) × ℝ²) := g p.1.1 p.1.2 (B p.2)
  have hU := (disc_open ρ).preimage B.continuous
  have hS : UniqueDiffOn ℝ (S ×ˢ U) := (uniqueDiffOn_univ.prod hu).prod hU.uniqueDiffOn
  have h0 : (0 : ℝ²) ∈ U := by change z + ‖z‖ • (0:ℝ²) ∈ disc ρ; simpa only [smul_zero,add_zero] using hz
  have hp : ((s,v),0) ∈ S ×ˢ U := ⟨⟨mem_univ _,hv⟩,h0⟩
  have hd : ContDiff ℝ ∞ (fun p : (ℝ × Q) × ℝ² ↦ (p.1,B p.2)) :=
    contDiff_fst.prodMk (B.contDiff.comp contDiff_snd)
  have hm : MapsTo (fun p : (ℝ × Q) × ℝ² ↦ (p.1,B p.2)) (S ×ˢ U) (S ×ˢ disc ρ) :=
    fun p hp ↦ ⟨hp.1,hp.2⟩
  have hs₁ := hf.smooth.comp hd.contDiffOn hm
  have hs₂ := hg.smooth.comp hd.contDiffOn hm
  have H := bilinear_iterated_bound A hS hp (hs₁.of_le (by simp : (n : ℕ∞ω) ≤ ∞))
    (hs₂.of_le (by simp : (n : ℕ∞ω) ≤ ∞))
    (mul_nonneg (by positivity) (weight_nonneg a b hz.1.le))
    (mul_nonneg (by positivity) (weight_nonneg a' b' hz.1.le))
    (fun j hj ↦ scaled_joint hu hf hv hz (hj.trans hn))
    (fun j hj ↦ scaled_joint hu hg hv hz (hj.trans hn))
  apply H.trans
  calc
    _ ≤ ‖A‖ * (2:ℝ)^N * ((2:ℝ)^N * max C 0 * weight a b ‖z‖) *
        ((2:ℝ)^N * max D 0 * weight a' b' ‖z‖) := by
      have h₁ := weight_nonneg a b hz.1.le
      have h₂ := weight_nonneg a' b' hz.1.le
      have hn' := pow_le_pow_right₀ (show (1:ℝ) ≤ 2 by norm_num) hn
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hn' (norm_nonneg A)) (mul_nonneg (by positivity) h₁))
        (mul_nonneg (by positivity) h₂)
    _ = _ := by simp only [weight,zpow_add₀ hz.1.ne',pow_add]; ring

theorem symbol_weaken {N : ℕ} {C ρ : ℝ} {a a' : ℤ} {b b' : ℕ}
    {K : Set Q} {f : ℝ → Q → ℝ² → E} (hρ : ρ ≤ 1) (ha : a' ≤ a) (hb : b ≤ b')
    (hf : IsTubeSymbol N C ρ a b K f) :
    IsTubeSymbol N (max C 0) ρ a' b' K f := by
  refine ⟨hf.smooth,fun n k hnk s v hv z hz hzρ ↦ (hf.bound n k hnk s v hv z hz hzρ).trans ?_⟩
  have hw := zpow_le_zpow_right_of_le_one₀ hz (hzρ.le.trans hρ) (sub_le_sub_right ha (k:ℤ))
  have hl := pow_le_pow_right₀ (show 1 ≤ 1+|Real.log ‖z‖| by linarith [abs_nonneg (Real.log ‖z‖)]) hb
  calc
    _ ≤ max C 0 * ‖z‖ ^ (a-k) * (1+|Real.log ‖z‖|)^b := by gcongr; exact le_max_left _ _
    _ ≤ _ := by gcongr

theorem base_symbol {N : ℕ} {C ρ : ℝ} {K : Set Q} {f : ℝ × Q → E}
    (hu : UniqueDiffOn ℝ K) (hf : JetBound N (univ ×ˢ K) f C) :
    IsTubeSymbol N C ρ 0 0 K (fun s v _ ↦ f (s,v)) := by
  refine ⟨hf.smooth.comp contDiff_fst.contDiffOn (fun _ h ↦ h.1),?_⟩
  intro n k hnk s v hv z hz hz'
  cases k with
  | zero =>
    rw [mixed_zero_norm (uniqueDiffOn_univ.prod hu) (show (s,v) ∈ univ ×ˢ K from ⟨mem_univ _,hv⟩)]
    simpa using hf.bound n (by omega) (s,v) ⟨mem_univ _,hv⟩
  | succ k =>
    simp only [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero _),Pi.zero_apply]
    have he : (fun _ : ℝ × Q ↦ (0 : ℝ² [×(k+1)]→L[ℝ] E)) = 0 := rfl
    rw [he,iteratedFDerivWithin_zero,Pi.zero_apply,norm_zero]
    have hC := hf.nonneg
    positivity

theorem symbol_clm {N : ℕ} {C ρ : ℝ} {a : ℤ} {b : ℕ}
    {K : Set Q} {f : ℝ → Q → ℝ² → E} (hu : UniqueDiffOn ℝ K) (A : E →L[ℝ] F)
    (hf : IsTubeSymbol N C ρ a b K f) :
    IsTubeSymbol N (‖A‖ * ((2:ℝ)^N * max C 0)) ρ a b K (fun s v z ↦ A (f s v z)) := by
  apply from_scaled_joint hu (A.contDiff.comp_contDiffOn hf.smooth)
  intro s v hv z hz n hn B
  let U := B ⁻¹' disc ρ
  let S := (univ : Set ℝ) ×ˢ K
  let f' (p : (ℝ × Q) × ℝ²) := f p.1.1 p.1.2 (B p.2)
  have hU := (disc_open ρ).preimage B.continuous
  have hS : UniqueDiffOn ℝ (S ×ˢ U) := (uniqueDiffOn_univ.prod hu).prod hU.uniqueDiffOn
  have h0 : (0 : ℝ²) ∈ U := by
    change z + ‖z‖ • (0:ℝ²) ∈ disc ρ
    simpa only [smul_zero,add_zero] using hz
  have hp : ((s,v),0) ∈ S ×ˢ U := ⟨⟨mem_univ _,hv⟩,h0⟩
  have hs : ContDiffOn ℝ ∞ f' (S ×ˢ U) := hf.smooth.comp
    (contDiff_fst.prodMk (B.contDiff.comp contDiff_snd)).contDiffOn (fun p hp ↦ ⟨hp.1,hp.2⟩)
  refine (A.norm_iteratedFDerivWithin_comp_left (hs _ hp) hS hp
    (by simp : (n : ℕ∞ω) ≤ ∞)).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (scaled_joint hu hf hv hz hn) (norm_nonneg _)

end GPFilament.PhaseRate

end
