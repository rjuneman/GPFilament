/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.StageData
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # The logarithmic budgets for the slow seed -/

@[expose] public noncomputable section

open Set Filter
open scoped Topology

namespace GPFilament.SeedCurve

theorem log_abs_tendsto : Tendsto (fun ε : ℝ ↦ |Real.log ε|) (𝓝[>] 0) atTop := by
  refine ((tendsto_neg_atBot_atTop (G := ℝ)).comp Real.tendsto_log_nhdsGT_zero).congr' ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
  exact (abs_of_neg (Real.log_neg hε.1 hε.2)).symm

theorem log_inv_tendsto : Tendsto (fun ε : ℝ ↦ |Real.log ε|⁻¹) (𝓝[>] 0) (𝓝 0) :=
  tendsto_inv_atTop_zero.comp log_abs_tendsto

theorem epsilon_powlog_tendsto (C : ℝ) (p : ℕ) :
    Tendsto (fun ε : ℝ ↦ C * |Real.log ε| ^ p * ε) (𝓝[>] 0) (𝓝 0) := by
  have H := (isLittleO_abs_log_rpow_rpow_nhdsGT_zero (p:ℝ) (s := -1) (by norm_num)).tendsto_div_nhds_zero
  have H' := H.const_mul C
  rw [mul_zero] at H'
  refine H'.congr' ?_
  filter_upwards [eventually_mem_nhdsWithin (s := Ioi (0 : ℝ))] with ε _
  simp only [Real.rpow_natCast, Real.rpow_neg_one, div_inv_eq_mul, mul_assoc]

theorem log_budget_mono {l C D : ℝ} {p q : ℕ} (hl : 1 ≤ l) (hC : 0 ≤ C)
    (hCD : C ≤ D) (hp : p ≤ q) :
    C*l^p ≤ D*l^q :=
  mul_le_mul hCD (pow_le_pow_right₀ hl hp) (by positivity) (hC.trans hCD)

theorem final_log_budgets {l ε L E B D F C H : ℝ} {a b d q p : ℕ}
    (hl : 1 ≤ l) (hε : 0 ≤ ε) (hL : 0 ≤ L) (hE : 0 ≤ E) (hB : 0 ≤ B)
    (hD : 0 ≤ D) (hF : 0 ≤ F) (hH : 0 ≤ H)
    (hLH : L ≤ H) (hEH : E ≤ H) (hLC : L ≤ C) (hBC : B ≤ C) (hFC : F ≤ C)
    (hDC : D*H^d ≤ C) (hq : 1 ≤ q) (ha : a ≤ q) (hp : 1 ≤ p) (hb : b ≤ p) (hd : q*d ≤ p) :
    L*l ≤ H*l^q ∧ E*l^a ≤ H*l^q ∧ D*(H*l^q)^d ≤ C*l^p ∧
      L*l ≤ C*l^p ∧ B*l^b*ε ≤ ε*(C*l^p) ∧ F*l^b*ε ≤ ε*(C*l^p) := by
  refine ⟨?_,log_budget_mono hl hE hEH ha,?_,?_,?_,?_⟩
  · simpa only [pow_one] using log_budget_mono hl hL hLH hq
  · rw [mul_pow,← pow_mul,← mul_assoc]
    exact log_budget_mono hl (mul_nonneg hD (pow_nonneg hH _)) hDC hd
  · simpa only [pow_one] using log_budget_mono hl hL hLC hp
  · rw [mul_comm ε]
    exact mul_le_mul_of_nonneg_right (log_budget_mono hl hB hBC hb) hε
  · rw [mul_comm ε]
    exact mul_le_mul_of_nonneg_right (log_budget_mono hl hF hFC hb) hε

theorem base_scales {T δ ϱ : ℝ} (hT : 0 < T) (hδ : 0 < δ) (hδ₁ : δ ≤ 1)
    (hϱ : 0 < ϱ) (hϱδ : ϱ ≤ 4/5 * δ) :
    ∃ C ≥ 1, ∀ᶠ ε : ℝ in 𝓝[>] 0,
      let a := ε * |Real.log ε| / √2
      let S : StageSetting := ⟨ε,T/a,ϱ,δ,0,0,0,0,0⟩
      let G := C * |Real.log ε|
      0 < ε ∧ ε ≤ 1/3 ∧ 0 < a ∧ 0 < S.T ∧ S.c * S.T = T ∧
        0 < ϱ ∧ 5*ϱ/4 ≤ δ ∧ S.R ≤ δ/ε ∧ 20 ≤ S.R ∧
        δ / ε ≥ 1 ∧ |Real.log ε|⁻¹ ∈ Ioc 0 1 ∧
        1 ≤ G ∧ |Real.log ε| ≤ G ∧ ε * (1+S.T) ≤ G ∧
        Real.log (2+S.T) ≤ G ∧ Real.log S.R ≤ G ∧ 1 ≤ G*ϱ ∧
        ε*G ≤ 1 ∧ ε*(1+S.R) ≤ G ∧ 1 ≤ G*ε*S.R := by
  let A := √2 * T
  let C := 2 + A + |Real.log (2+A)| + ϱ⁻¹
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hϱi := inv_pos.mpr hϱ
  have hC : 1 ≤ C := by dsimp [C]; linarith [abs_nonneg (Real.log (2+A))]
  refine ⟨C,hC,?_⟩
  have hsmall : ∀ᶠ ε in 𝓝[>] (0:ℝ), C * |Real.log ε| ^ 1 * ε < 1 :=
    (epsilon_powlog_tendsto C 1).eventually_lt_const zero_lt_one
  have hε₀ : 0 < min (1/3 : ℝ) (min δ (ϱ/16)) := by positivity
  filter_upwards [Ioo_mem_nhdsGT hε₀,log_abs_tendsto.eventually_ge_atTop (1:ℝ),hsmall] with ε hε hl hCG
  dsimp only
  let l := |Real.log ε|
  let a := ε*l/√2
  let R := 5*ϱ/(4*ε)
  let G := C*l
  have hεp : 0 < ε := hε.1
  have hε₁ : ε ≤ 1/3 := hε.2.le.trans (min_le_left _ _)
  have hεδ : ε ≤ δ := hε.2.le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hεϱ : ε ≤ ϱ/16 := hε.2.le.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hlp : 0 < l := zero_lt_one.trans_le hl
  have ha : 0 < a := by dsimp [a]; positivity
  have ht : 0 < T/a := div_pos hT ha
  have hc : a*(T/a) = T := by field_simp [ha.ne']
  have hrad : 5*ϱ/4 ≤ δ := by linarith
  have hR : ε * R = 5*ϱ/4 := by dsimp [R]; field_simp
  have hR' : 20 ≤ R := by
    dsimp [R]
    apply (le_div_iff₀ (by positivity)).mpr
    linarith
  have hRδ : R ≤ δ/ε := (le_div_iff₀ hεp).mpr (by rw [mul_comm,hR]; exact hrad)
  have hδr : 1 ≤ δ/ε := (le_div_iff₀ hεp).mpr (by simpa only [one_mul] using hεδ)
  have hG₁ : 1 ≤ G := one_le_mul_of_one_le_of_one_le hC hl
  have hGl : l ≤ G := le_mul_of_one_le_left hlp.le hC
  have hh : ε*(T/a) = A/l := by dsimp [a,A]; field_simp
  have htime : ε*(1+T/a) ≤ 1+A := by
    rw [mul_add,mul_one,hh]
    have h := div_le_self hA hl
    linarith
  have hA' : 1+A ≤ C := by dsimp [C]; linarith [abs_nonneg (Real.log (2+A))]
  have hCG' : C ≤ G := le_mul_of_one_le_right (by linarith) hl
  have hϱG : 1 ≤ G*ϱ := by
    apply (div_le_iff₀ hϱ).mp
    rw [one_div]
    exact (by dsimp [C]; linarith [abs_nonneg (Real.log (2+A))] : ϱ⁻¹ ≤ C).trans hCG'
  have hlogε : Real.log ε ≤ 0 := Real.log_nonpos hεp.le (by linarith)
  have hlog : Real.log (2+T/a) ≤ G := by
    have hh' : 2+T/a ≤ (2+A)/ε := by
      apply (le_div_iff₀ hεp).mpr
      rw [add_mul,mul_comm (T/a),hh]
      linarith [div_le_self hA hl]
    refine (Real.log_le_log (by linarith) hh').trans ?_
    rw [Real.log_div (by positivity) hεp.ne',sub_eq_add_neg,← abs_of_nonpos hlogε]
    change Real.log (2+A)+l ≤ G
    calc
      _ ≤ |Real.log (2+A)| * l + l := by
        have hprod := le_mul_of_one_le_right (abs_nonneg (Real.log (2+A))) hl
        linarith [le_abs_self (Real.log (2+A))]
      _ ≤ G := by
        dsimp [G,C]
        nlinarith [mul_nonneg hA hlp.le,mul_nonneg hϱi.le hlp.le]
  have hlogR : Real.log R ≤ G := by
    have hRi : R ≤ ε⁻¹ := by
      rw [← one_div]
      exact hRδ.trans (div_le_div_of_nonneg_right hδ₁ hεp.le)
    exact (Real.log_le_log (by linarith) hRi).trans
      (by rw [Real.log_inv,← abs_of_nonpos hlogε]; exact hGl)
  have hGC : ε*G ≤ 1 := by simpa only [G,l,pow_one,mul_comm ε] using hCG.le
  have hεR : ε*(1+R) ≤ G := by
    rw [mul_add,mul_one,hR]
    have hC' : 2 ≤ C := by dsimp [C]; linarith [abs_nonneg (Real.log (2+A))]
    linarith [hrad,hC'.trans hCG']
  have hGR : 1 ≤ G*ε*R := by
    rw [mul_assoc,hR]
    exact hϱG.trans (mul_le_mul_of_nonneg_left (by linarith) (zero_le_one.trans hG₁))
  exact ⟨hεp,hε₁,ha,ht,hc,hϱ,hrad,hRδ,hR',hδr,⟨inv_pos.mpr hlp,inv_le_one_of_one_le₀ hl⟩,
    hG₁,hGl,htime.trans (hA'.trans hCG'),hlog,hlogR,hϱG,hGC,hεR,hGR⟩

/-- The common threshold for the chart, forcing, and residual estimates. -/
theorem seed_budgets {d r₀ a C_old C_graph C_new Bη BF₀ CB Bₛ C : ℝ} {p₀ pB q p : ℕ}
    (hd : 0 < d) (hr₀ : 0 < r₀) (ha : 0 < a) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0,
      let l := |Real.log ε|
      let η := Bη*l^p₀*ε
      let F := BF₀*l^p₀*ε
      let H := Bₛ*l^q
      let G := C*l^p
      1 ≤ l ∧ l⁻¹ ≤ d ∧ (C_old*l⁻¹ ≤ 1 ∧ C_graph*l⁻¹ < r₀) ∧
        (C_new*(l⁻¹+F) ≤ min 1 (r₀/2) ∧ C_new*l⁻¹ ≤ 1) ∧
        (F ≤ min a 1 ∧ η ≤ 1) ∧ CB*H^pB*ε ≤ 1 ∧ ε*G ≤ 1 ∧ ε*H ≤ 1 := by
  let η (ε : ℝ) := Bη*|Real.log ε|^p₀*ε
  let bF (ε : ℝ) := BF₀*|Real.log ε|^p₀*ε
  let lε (ε : ℝ) := |Real.log ε|⁻¹
  let H (ε : ℝ) := Bₛ*|Real.log ε|^q
  let G (ε : ℝ) := C*|Real.log ε|^p
  have hη : Tendsto η (𝓝[>] 0) (𝓝 0) := epsilon_powlog_tendsto Bη p₀
  have hbF : Tendsto bF (𝓝[>] 0) (𝓝 0) := epsilon_powlog_tendsto BF₀ p₀
  have hlogInv : Tendsto lε (𝓝[>] 0) (𝓝 0) := log_inv_tendsto
  have hρ' : ∀ᶠ ε in 𝓝[>] (0:ℝ), lε ε ≤ d := (hlogInv.eventually_lt_const hd).mono (fun _ h ↦ h.le)
  have hSmallOld : ∀ᶠ ε in 𝓝[>] (0:ℝ), C_old * lε ε ≤ 1 ∧ C_graph*lε ε < r₀ := by
    have h₁ := ((hlogInv.const_mul (C_old)).eventually_lt_const (by simpa using zero_lt_one))
    have h₂ := ((hlogInv.const_mul (C_graph)).eventually_lt_const (by simpa using hr₀))
    exact (h₁.and h₂).mono (fun _ h ↦ ⟨h.1.le,h.2⟩)
  have hSmallNew : ∀ᶠ ε in 𝓝[>] (0:ℝ),
      C_new*(lε ε+bF ε) ≤ min 1 (r₀/2) ∧ C_new*lε ε ≤ 1 := by
    have h := (hlogInv.add hbF).const_mul (C_new)
    have h' := hlogInv.const_mul (C_new)
    exact ((h.eventually_lt_const (by simpa using lt_min zero_lt_one (half_pos hr₀))).and
      (h'.eventually_lt_const (by simp))).mono (fun _ H ↦ ⟨H.1.le,H.2.le⟩)
  have hSmallF : ∀ᶠ ε in 𝓝[>] (0:ℝ), bF ε ≤ min a 1 ∧ η ε ≤ 1 :=
    ((hbF.eventually_lt_const (lt_min ha zero_lt_one)).and
      (hη.eventually_lt_const zero_lt_one)).mono (fun _ h ↦ ⟨h.1.le,h.2.le⟩)
  have hGate : ∀ᶠ ε in 𝓝[>] (0:ℝ), CB*(H ε)^pB*ε ≤ 1 := by
    have H' := (epsilon_powlog_tendsto (CB*Bₛ^pB) (q*pB)).eventually_lt_const zero_lt_one
    exact H'.mono (fun ε h ↦ by simpa only [H,mul_pow,pow_mul,mul_assoc] using h.le)
  have hGsmall : ∀ᶠ ε in 𝓝[>] (0:ℝ), ε*G ε ≤ 1 :=
    ((epsilon_powlog_tendsto C p).eventually_lt_const zero_lt_one).mono
      (fun ε h ↦ by simpa only [G,mul_comm ε] using h.le)
  have hHsmall : ∀ᶠ ε in 𝓝[>] (0:ℝ), ε*H ε ≤ 1 :=
    ((epsilon_powlog_tendsto Bₛ q).eventually_lt_const zero_lt_one).mono
      (fun ε h ↦ by simpa only [H,mul_comm ε] using h.le)
  exact (log_abs_tendsto.eventually_ge_atTop (1:ℝ)).and
    (hρ'.and (hSmallOld.and (hSmallNew.and (hSmallF.and (hGate.and (hGsmall.and hHsmall))))))

end GPFilament.SeedCurve
