/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.Symbols
public import GPFilament.Approximation.TransferSymbolInverse
public import GPFilament.Approximation.TransferSymbolTube
import GPFilament.Approximation.CalculusRules

/-! # Transfer of tube symbols to space -/

@[expose] public noncomputable section

open Set Metric Function Filter ContinuousLinearMap
open scoped ContDiff Topology

namespace GPFilament

open SymbolCalculus TransferSymbol PhaseKernel

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "TubeFiber" => ℝ × ℝ²

private theorem scale_weight (k : ℕ) {p ε ρ : ℝ} (hkp : k ≤ p) (hε : 0 < ε) (hρ : 0 < ρ)
    (hερ : ε*ρ ≤ 2) :
    ρ^p * (2*(ε*ρ)⁻¹)^k ≤ ((2:ℝ)^k * (2:ℝ)^(p-k)) * ε^(-p) := by
  let r := ε*ρ
  have hr : 0 < r := mul_pos hε hρ
  have hρ' : ρ = r/ε := by dsimp only [r]; field_simp
  calc
    _ = (r/ε)^p * (2*r⁻¹)^k := by rw [← hρ']
    _ = ((2:ℝ)^k * r^(p-k)) * ε^(-p) := by
      rw [Real.div_rpow hr.le hε.le,Real.rpow_sub hr,Real.rpow_natCast,
        Real.rpow_neg hε.le,mul_pow,inv_pow]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hr.le hερ (sub_nonneg.mpr hkp)) (by positivity))
      (Real.rpow_nonneg hε.le _)

set_option maxHeartbeats 1500000 in
/-- A5, first part: a symbol of an order `p ≥ k` in the tube is, as a function on space, bounded with `k` derivatives at the price `ε^(-p)`. The derivatives are
those in the point and in all parameters, at a fixed point of space. -/
theorem symbol_transfer {P E : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup E] [NormedSpace ℝ E] {L m : ℝ} (hL : 0 < L) (hm : 0 < m)
    (M : ℕ → ℝ) : ∃ d > 0, ∀ (k : ℕ) (p : ℝ), k ≤ p → ∃ C : ℝ, ∀ {ε R B : ℝ} {K : Set P} {lam : P → ℝ} {γ e₁ e₂ : ℝ → P → ℝ³} {f : ℝ × P → ℝ² → E} {F : ℝ³ → P → E},
      Convex ℝ K → UniqueDiffOn ℝ K → 0 < ε → ε ≤ 1 → ε * R ≤ d → IsTubeFamily L (k + 3) M m K lam γ e₁ e₂ →
      IsSymbol k B p (univ ×ˢ K) {y | 5 < ‖y‖ ∧ ‖y‖ < R} f →
      (∀ s, ∀ v ∈ K, ∀ y : ℝ², 5 < ‖y‖ → ‖y‖ < R → F (tubePoint (γ · v) (e₁ · v) (e₂ · v) s (ε • y)) v = f (s, v) y) →
      ∀ s, ∀ v ∈ K, ∀ y : ℝ², 5 < ‖y‖ → ‖y‖ < R → ContDiffWithinAt ℝ ∞ (uncurry F) (univ ×ˢ K) (tubePoint (γ · v) (e₁ · v) (e₂ · v) s (ε • y), v) ∧
        ∀ n ≤ k, ‖iteratedFDerivWithin ℝ n (uncurry F) (univ ×ˢ K) (tubePoint (γ · v) (e₁ · v) (e₂ · v) s (ε • y), v)‖ ≤ C * B * ε ^ (-p) := by
  obtain ⟨d,hd,hd₁,D,hD⟩ := tube_deriv_invertible (P := P) hL hm M
  refine ⟨d,hd,?_⟩
  intro k p hkp
  obtain ⟨A,hA,hJet⟩ := tubeMap_jet (P := P) (k+3) M hd₁
  obtain ⟨C,hC,hInv⟩ := local_inverse_jet (H := TubeFiber) (X := ℝ³) (P := P) k (D := D) hA
  refine ⟨(k.factorial:ℝ) * C^k * ((2:ℝ)^k * (2:ℝ)^(p-k)),?_⟩
  intro ε R B K lam γ e₁ e₂ f F hK hKu hε hε₁ hεR hf hsym hagree s v hv y hy₁ hy₂
  let U := tubeDomain d
  let G := tubeMap γ e₁ e₂
  let a : TubeFiber := (s,ε • y)
  let x₀ := forward G (a,v)
  have hu : IsOpen U := isOpen_univ.prod isOpen_ball
  have hcU : Convex ℝ U := convex_univ.prod (convex_ball _ _)
  have ha : a ∈ U := by
    refine ⟨mem_univ _,?_⟩
    rw [mem_ball,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos hε]
    exact (mul_lt_mul_of_pos_left hy₂ hε).trans_le hεR
  obtain ⟨V,hV,hV₀,I,hIx,hmap,hIs,hId,hBounds⟩ :=
    hInv hu hcU hK hKu ha hv ((hJet hKu hf).of_le_order (by omega))
      (hD (by omega) hKu hf)
  let S := V ∩ (univ : Set ℝ³) ×ˢ K
  have hxS : x₀ ∈ S := ⟨hV₀,mem_univ _,hv⟩
  have hS : UniqueDiffOn ℝ S := by
    rw [show S = ((univ : Set ℝ³) ×ˢ K) ∩ V from inter_comm ..]
    exact (uniqueDiffOn_univ.prod hKu).inter hV
  let ρ := scale y
  have hρ : 0 < ρ := scale_pos y
  let r := ε*ρ
  have hr : 0 < r := mul_pos hε hρ
  have hr₂ : r ≤ 2 := by
    change ε*(1+‖y‖) ≤ 2
    rw [mul_add,mul_one]
    have hεy := (mul_le_mul_of_nonneg_left hy₂.le hε.le).trans (hεR.trans hd₁)
    linarith
  let ν := 2*r⁻¹
  have hν : 1 ≤ ν := by
    dsimp only [ν]
    rwa [← div_eq_mul_inv,le_div_iff₀ hr,one_mul]
  let par : TubeFiber × P →L[ℝ] ℝ × P :=
    ((fst ℝ ℝ ℝ²).comp (fst ℝ TubeFiber P)).prod (snd ℝ TubeFiber P)
  let nor : TubeFiber × P →L[ℝ] ℝ² := (snd ℝ ℝ ℝ²).comp (fst ℝ TubeFiber P)
  let W := par.prod (r⁻¹ • nor)
  have hW : ‖W‖ ≤ ν := by
    apply opNorm_le_bound _ (zero_le_one.trans hν)
    intro q
    change max (max ‖q.1.1‖ ‖q.2‖) ‖r⁻¹ • q.1.2‖ ≤ ν * max ‖q.1‖ ‖q.2‖
    apply max_le
    · exact (max_le_max (norm_fst_le q.1) le_rfl).trans
        (le_mul_of_one_le_left (by positivity) hν)
    · rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hr.le)]
      apply mul_le_mul
      · dsimp only [ν]
        exact le_mul_of_one_le_left (inv_nonneg.mpr hr.le) (by norm_num)
      · exact (norm_snd_le q.1).trans (le_max_left _ _)
      · exact norm_nonneg _
      · exact zero_le_one.trans hν
  let g (x : ℝ³ × P) := W (I x) - ((0 : ℝ × P),r⁻¹ • (ε • y))
  have hg (x : ℝ³ × P) : g x = (((I x).1.1,(I x).2),r⁻¹ • ((I x).1.2 - ε • y)) := by
    change (((I x).1.1,(I x).2) - 0,r⁻¹ • (I x).1.2 - r⁻¹ • (ε • y)) = _
    rw [sub_zero,smul_sub]
  have hg₀ : g x₀ = ((s,v),0) := by rw [hg,hIx]; simp [a]
  have hgS : ContDiffOn ℝ ∞ g S := (W.contDiff.comp_contDiffOn hIs).sub contDiffOn_const
  have hgj (j : ℕ) (hj : 1 ≤ j) (hjk : j ≤ k) :
      ‖iteratedFDerivWithin ℝ j g S x₀‖ ≤ (C*ν)^j := by
    unfold g
    rw [iteratedFDerivWithin_sub_const_apply hj hS hxS]
    refine (W.norm_iteratedFDerivWithin_comp_left (hIs x₀ hxS) hS hxS
      (by simp : (j : ℕ∞ω) ≤ ∞)).trans ?_
    have h := mul_le_mul hW (hBounds j hj hjk x₀ hxS) (norm_nonneg _) (zero_le_one.trans hν)
    refine h.trans ((mul_comm ν C).le.trans ?_)
    simpa only [pow_one] using pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le hC hν) hj
  let Ann : Set ℝ² := {z | 5 < ‖z‖ ∧ ‖z‖ < R}
  have hAnn : IsOpen Ann := (isOpen_lt continuous_const continuous_norm).inter
    (isOpen_lt continuous_norm continuous_const)
  have hy : y ∈ Ann := ⟨hy₁,hy₂⟩
  let D' := domain ((univ : Set ℝ) ×ˢ K) Ann y
  have hD' : UniqueDiffOn ℝ D' := domain_uniqueDiff (uniqueDiffOn_univ.prod hKu) hAnn y
  let φ := uncurry f ∘ rescale y
  have hφ : ContDiffOn ℝ ∞ φ D' := smooth_rescale hsym.smooth y
  let Y (x : ℝ³ × P) := y + ρ • (g x).2
  have hY₀ : Y x₀ = y := by simp [Y,hg₀]
  have hY : ContinuousWithinAt Y S x₀ :=
    continuousWithinAt_const.add ((hgS.continuousOn x₀ hxS).snd.const_smul ρ)
  obtain ⟨O,hO,hO₀,hOmap⟩ := mem_nhdsWithin.mp
    (hY.tendsto (hAnn.mem_nhds (hY₀.symm ▸ hy)))
  let T := O ∩ S
  have hxT : x₀ ∈ T := ⟨hO₀,hxS⟩
  have hT : UniqueDiffOn ℝ T := by
    rw [show T = S ∩ O from inter_comm ..]
    exact hS.inter hO
  have hTS : T =ᶠ[𝓝 x₀] S := by
    filter_upwards [hO.mem_nhds hO₀] with x hx
    exact ⟨fun h ↦ h.2,fun h ↦ ⟨hx,h⟩⟩
  have hTS' : T =ᶠ[𝓝 x₀] ((univ : Set ℝ³) ×ˢ K) := by
    filter_upwards [hO.mem_nhds hO₀,hV.mem_nhds hV₀] with x hx hx'
    exact ⟨fun h ↦ h.2.2,fun h ↦ ⟨hx,hx',h⟩⟩
  have hgt : MapsTo g T D' := by
    intro x hx
    have H := hmap hx.2
    refine ⟨?_,hOmap hx⟩
    rw [hg]
    exact ⟨mem_univ _,H.2⟩
  have hEq : EqOn (uncurry F) (φ ∘ g) T := by
    intro x hx
    have hp : (I x).2 = x.2 := congrArg Prod.snd (hId x hx.2)
    have hpt : tubePoint (γ · (I x).2) (e₁ · (I x).2) (e₂ · (I x).2) (I x).1.1 (I x).1.2 = x.1 :=
      congrArg Prod.fst (hId x hx.2)
    have hYAnn : Y x ∈ Ann := hOmap hx
    have hYZ : ε • Y x = (I x).1.2 := by
      change ε • (y + ρ • (g x).2) = _
      rw [hg]
      have he : ε*(ρ*r⁻¹) = 1 := by rw [← mul_assoc,show ε*ρ = r from rfl,mul_inv_cancel₀ hr.ne']
      simp only [smul_add,smul_smul,he,one_smul]
      abel
    have H := hagree (I x).1.1 (I x).2 (hmap hx.2).2 (Y x) hYAnn.1 hYAnn.2
    change F x.1 x.2 = f (g x).1 (Y x)
    rw [hYZ,hpt,hp] at H
    rw [hg,hp]
    exact H
  have hφg := hφ.comp (hgS.mono inter_subset_right) hgt
  refine ⟨((hφg.congr hEq) x₀ hxT).congr_set hTS',?_⟩
  intro n hn
  change ‖iteratedFDerivWithin ℝ n (uncurry F) (univ ×ˢ K) x₀‖ ≤ _
  rw [← iteratedFDerivWithin_congr_set hTS',hEq.iteratedFDerivWithin n hxT]
  have h₀ : 0 ≤ B * ρ^p := bound_nonneg hsym (v := (s,v)) ⟨mem_univ _,hv⟩ hy
  have hB : 0 ≤ B := (mul_nonneg_iff_of_pos_right (Real.rpow_pos_of_pos hρ p)).mp h₀
  refine (norm_iteratedFDerivWithin_comp_le hφ (hgS.mono inter_subset_right)
    (by simp : (n : ℕ∞ω) ≤ ∞) hD' hT hgt hxT (C := B*ρ^p) (D := C*ν)
    (fun j hj ↦ by
      rw [hg₀]
      exact symbol_bound hsym (v := (s,v)) ⟨mem_univ _,hv⟩ hy (hj.trans hn))
    (fun j hj hjn ↦ by rw [iteratedFDerivWithin_congr_set hTS]; exact hgj j hj (hjn.trans hn))).trans ?_
  calc
    _ ≤ (k.factorial : ℝ) * (B*ρ^p) * (C*ν)^k := mul_le_mul
      (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.factorial_le hn) h₀)
      (pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le hC hν) hn) (by positivity) (by positivity)
    _ = (k.factorial : ℝ) * C^k * B * (ρ^p*ν^k) := by rw [mul_pow]; ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left (scale_weight k hkp hε hρ hr₂) (by positivity)).trans_eq (by ring)

end GPFilament

end
