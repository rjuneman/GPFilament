/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.SeedCurveScales

/-! # Numerical budgets for the first family improvement -/

@[expose] public noncomputable section

open Set Metric Function Filter
open scoped ContDiff Topology

namespace GPFilament.FirstApproximationFamily

open SeedCurve

/-- The order needed for a residual with up to `m` derivatives. -/
def familyOrder (m : ℕ) : ℕ := 2*m+2

def familyPower (m p : ℕ) : ℕ := (p+1)*(familyOrder m+1)+familyOrder m+8

def familyBudgetPower (m p : ℕ) : ℕ := (m+10)*familyPower m p+10

theorem eventually_family_gate {Λ D ϱ r : ℝ} (hϱ : 0 < ϱ) (hr : 0 ≤ r) (k : ℕ) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0,
      ε * (Λ*(D*|Real.log ε|))^k ≤ min 1 (ϱ/(1+r)) := by
  have H := (epsilon_powlog_tendsto ((Λ*D)^k) k).eventually_lt_const
    (show 0 < min 1 (ϱ/(1+r)) from lt_min zero_lt_one (div_pos hϱ (by positivity)))
  filter_upwards [H] with ε h
  calc
    _ = (Λ*D)^k * |Real.log ε|^k * ε := by rw [← mul_assoc Λ D _, mul_pow]; ring
    _ ≤ _ := h.le

/-- Per-order smallness thresholds compatible with the logarithmic output budget. -/
theorem family_scale_choice (Λ : ℕ → ℝ → ℝ) (p : ℕ → ℕ) {D ϱ : ℝ} (hϱ : 0 < ϱ) :
    ∃ (e : ℕ → ℝ → ℝ), (∀ m R₀, 0 < e m R₀) ∧
      ∀ m R₀, Ioo 0 (e m R₀) ⊆
        {ε | ε*(Λ m R₀*(D*|Real.log ε|))^familyBudgetPower m (p m) ≤
          min 1 (ϱ/(1+max R₀ 0))} := by
  choose e he h using fun m R₀ ↦ mem_nhdsGT_iff_exists_Ioo_subset.mp
    (eventually_family_gate (Λ := Λ m R₀) (D := D) hϱ (le_max_right R₀ 0)
      (familyBudgetPower m (p m)))
  exact ⟨e,he,h⟩

structure FamilyBudget (m p : ℕ) (ε ϱ R r G A J F Hf He Hc Hm S : ℝ) : Prop where
  one_le : 1 ≤ S^familyPower m p
  log_le : G ≤ S^familyPower m p
  background_le : A*G^p ≤ S^familyPower m p
  carrier_gate : ε*(J*(A*G^p)) ≤ 1
  wave_le : 2*(F*G^3) ≤ S^familyPower m p
  wave_jet_le : (2:ℝ)^familyOrder m*(F*G^3) ≤ S^familyPower m p
  carrier_le : J*(A*G^p)^familyOrder m ≤ S^familyPower m p
  residual_le : J*(G+(A*G^p)^(familyOrder m+1)) ≤ S^familyPower m p
  dress_gate : ε^2*(Hm*(S^familyPower m p)^2) ≤ 1
  far_gate : 2*ε^2*(Hf*S^familyPower m p) ≤ 1
  expansion_gate : ε*(He*S^familyPower m p) ≤ 1
  output_le : S^familyPower m p ≤ S^familyBudgetPower m p
  mixed_le : Hm*(S^familyPower m p)^(5+m) ≤ S^familyBudgetPower m p
  far_le : Hf*(S^familyPower m p)^2 ≤ S^familyBudgetPower m p
  expansion_le : He*(S^familyPower m p)^2 ≤ S^familyBudgetPower m p
  coefficient_le : Hc*(A*G^p+(1+r)*(A*G^p)) ≤ S^familyBudgetPower m p
  radius_le : r ≤ 7/16*R

set_option maxHeartbeats 700000 in
theorem family_budget (m p : ℕ) {ε ϱ R r G A J F Hf He Hc Hm : ℝ}
    (hε : 0 < ε) (hε₂ : ε ≤ 1/2) (hϱ : 0 < ϱ) (heR : ε*R = 5*ϱ/4)
    (hr : 0 ≤ r) (hG : 1 ≤ G) (hA : 1 ≤ A) (hJ : 1 ≤ J) (hF : 0 ≤ F)
    (hHf : 1 ≤ Hf) (hHe : 1 ≤ He) (hHc : 0 ≤ Hc) (hHm : 1 ≤ Hm) :
    let S := (2+A+J+F+Hf+He+Hc+Hm+r)*G
    ε*S^familyBudgetPower m p ≤ min 1 (ϱ/(1+r)) →
    FamilyBudget m p ε ϱ R r G A J F Hf He Hc Hm S := by
  intro S hGate
  let j := familyOrder m
  let a := p+1
  let l := familyPower m p
  let k := familyBudgetPower m p
  let b := A*G^p
  let Q := S^l
  change ε*S^k ≤ min 1 (ϱ/(1+r)) at hGate
  have hΛ : 2 ≤ 2+A+J+F+Hf+He+Hc+Hm+r := by linarith
  have hΛS : 2+A+J+F+Hf+He+Hc+Hm+r ≤ S :=
    le_mul_of_one_le_right (by linarith) hG
  have hS := hΛ.trans hΛS
  have hS₁ : 1 ≤ S := by linarith
  have hS₀ : 0 ≤ S := by linarith
  have hGS : G ≤ S := le_mul_of_one_le_left (by positivity) (by linarith)
  have hAS : A ≤ S := (show A ≤ _ by linarith only [hJ,hF,hHf,hHe,hHc,hHm,hr]).trans hΛS
  have hJS : J ≤ S := (show J ≤ _ by linarith only [hA,hF,hHf,hHe,hHc,hHm,hr]).trans hΛS
  have hFS : F ≤ S := (show F ≤ _ by linarith only [hA,hJ,hHf,hHe,hHc,hHm,hr]).trans hΛS
  have hHfS : Hf ≤ S := (show Hf ≤ _ by linarith only [hA,hJ,hF,hHe,hHc,hHm,hr]).trans hΛS
  have hHeS : He ≤ S := (show He ≤ _ by linarith only [hA,hJ,hF,hHf,hHc,hHm,hr]).trans hΛS
  have hHcS : Hc ≤ S := (show Hc ≤ _ by linarith only [hA,hJ,hF,hHf,hHe,hHm,hr]).trans hΛS
  have hHmS : Hm ≤ S := (show Hm ≤ _ by linarith only [hA,hJ,hF,hHf,hHe,hHc,hr]).trans hΛS
  have hrS : 1+r ≤ S := (show 1+r ≤ _ by linarith only [hA,hJ,hF,hHf,hHe,hHc,hHm]).trans hΛS
  have hpw {i i' : ℕ} (h : i ≤ i') : S^i ≤ S^i' := pow_le_pow_right₀ hS₁ h
  have hl : l = a*(j+1)+j+8 := rfl
  have hk : k = (m+10)*l+10 := rfl
  have hl₀ : j+5 ≤ l := by omega
  have hlb : a*(j+1)+3 ≤ l := by omega
  have ha : 1 ≤ a := by dsimp [a]; omega
  have hal : a+3 ≤ l := by nlinarith only [hlb]
  have hQ : 1 ≤ Q := one_le_pow₀ hS₁
  have hSQ : S ≤ Q := by simpa only [pow_one] using hpw (show 1 ≤ l by omega)
  have hb : 1 ≤ b := one_le_mul_of_one_le_of_one_le hA (one_le_pow₀ hG)
  have hbS : b ≤ S^a := by
    change A*G^p ≤ S^(p+1)
    rw [pow_succ' S]
    gcongr
  have hεS {n : ℕ} (hn : n ≤ k) : ε*S^n ≤ 1 :=
    (mul_le_mul_of_nonneg_left (hpw hn) hε.le).trans (hGate.trans (min_le_left _ _))
  have hlk : l*(5+m)+1 ≤ k := by nlinarith only [hk, show 0 ≤ l from Nat.zero_le _]
  have h₂lk : 2*l+1 ≤ k := by nlinarith only [hk, show 0 ≤ l from Nat.zero_le _]
  have hεQ {D : ℝ} (hD : D ≤ S) : ε*(D*Q) ≤ 1 := by
    refine le_trans ?_ (hεS (n := l+1) (by omega))
    rw [pow_succ' S]
    gcongr
  have hfour : F*G^3 ≤ S^4 := by
    rw [pow_succ' S 3]
    gcongr
  have htwice {D : ℝ} (hD : D ≤ S) : D*Q^2 ≤ S^k := by
    calc
      _ ≤ S*Q^2 := by gcongr
      _ = S^(l*2+1) := by dsimp only [Q]; rw [pow_succ' S, pow_mul S]
      _ ≤ S^k := hpw (by omega)
  change FamilyBudget m p ε ϱ R r G A J F Hf He Hc Hm S
  refine ⟨hQ,hGS.trans hSQ,hbS.trans (hpw (by omega)),?_,?_,?_,?_,?_,?_,?_,
    hεQ hHeS,hpw (by omega),?_,htwice hHfS,htwice hHeS,?_,?_⟩
  · refine le_trans ?_ (hεS (n := a+1) (by omega))
    rw [pow_succ' S]
    gcongr
  · refine le_trans ?_ (hpw (show 5 ≤ l by omega))
    rw [pow_succ' S 4]
    exact mul_le_mul hS hfour (by positivity) hS₀
  · calc
      _ ≤ S^j * S^4 := by gcongr
      _ = S^(j+4) := (pow_add _ _ _).symm
      _ ≤ Q := hpw (by omega)
  · calc
      _ ≤ S*(S^a)^j := by gcongr
      _ = S^(a*j+1) := by rw [← pow_mul,pow_succ']
      _ ≤ Q := hpw (by nlinarith only [hlb])
  · have hBpow : b^(j+1) ≤ S^(a*(j+1)) := by rw [pow_mul]; gcongr
    have hGpow : G ≤ S^(a*(j+1)) := hGS.trans
      (by simpa only [pow_one] using hpw (show 1 ≤ a*(j+1) from Nat.mul_le_mul ha (by omega : 1 ≤ j+1)))
    calc
      _ ≤ S*(2*S^(a*(j+1))) := by
        gcongr
        linarith only [hBpow,hGpow]
      _ ≤ S*(S*S^(a*(j+1))) := by gcongr
      _ = S^(a*(j+1)+2) := by rw [pow_succ',pow_succ']
      _ ≤ Q := hpw (by omega)
  · calc
      _ ≤ ε^2*(S*Q^2) := by gcongr
      _ = ε*(ε*S^(2*l+1)) := by dsimp only [Q]; rw [pow_succ' S, pow_mul' S]; ring
      _ ≤ ε*S^(2*l+1) := mul_le_of_le_one_left (by positivity) (by linarith only [hε₂])
      _ ≤ 1 := hεS h₂lk
  · calc
      _ = (2*ε)*(ε*(Hf*Q)) := by ring
      _ ≤ ε*(Hf*Q) := mul_le_of_le_one_left (by positivity) (by linarith only [hε₂])
      _ ≤ 1 := hεQ hHfS
  · calc
      _ ≤ S*Q^(5+m) := by gcongr
      _ = S^(l*(5+m)+1) := by dsimp only [Q]; rw [pow_succ' S, pow_mul S]
      _ ≤ _ := hpw hlk
  · have hprod := mul_nonneg hS₀ (mul_nonneg (sub_nonneg.mpr hS₁) (pow_nonneg hS₀ a))
    calc
      _ ≤ S*(S^a + S*S^a) := by gcongr
      _ ≤ S*(2*S*S^a) := by nlinarith only [hprod]
      _ ≤ S*(S*S*S^a) := by gcongr
      _ = S^(a+3) := by rw [pow_succ',pow_succ',pow_succ']; ring
      _ ≤ _ := hpw (by omega)
  · have hpow : 2 ≤ S^k := hS.trans (by simpa only [pow_one] using hpw (show 1 ≤ k by omega))
    have hg := (mul_le_mul_of_nonneg_left hpow hε.le).trans (hGate.trans (min_le_right _ _))
    have h := (le_div_iff₀ (show 0 < 1+r by positivity)).mp hg
    apply le_of_mul_le_mul_left ?_ hε
    rw [show ε*(7/16*R) = (7/16)*(ε*R) by ring,heR]
    nlinarith only [h,hε,hϱ]

end GPFilament.FirstApproximationFamily
