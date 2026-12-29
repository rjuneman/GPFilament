/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Conclusion.ZeroFamilyLocal
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Complex.Basic

@[expose] public noncomputable section

open Set Metric Function
open scoped ContDiff Topology NNReal

namespace GPFilament

open ZeroFamily

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-- F6 and F12, first part: a family of maps near a centred one has exactly one zero in the disc. The maps are smooth in all parameters; the bounds concern the
derivatives in `s` and `y` only, and each derivative of the perturbation `e` may cost a factor `ν`. -/
theorem zero_family {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] (A : ℝ² ≃L[ℝ] ℂ) {r₀ : ℝ} (hr₀ : 0 < r₀) (M : ℝ) (p : ℕ) : ∃ c > 0, ∃ C : ℝ,
    ∀ {K : Set P} {ρ ν : ℝ} {H e : ℝ → P → ℝ² → ℂ}, Convex ℝ K → UniqueDiffOn ℝ K → 0 ≤ ρ → 1 ≤ ν → ρ * ν ≤ c →
      ContDiffOn ℝ ∞ (fun z : (ℝ × P) × ℝ² ↦ H z.1.1 z.1.2 z.2) ((univ ×ˢ K) ×ˢ Metric.ball 0 r₀) →
      ContDiffOn ℝ ∞ (fun z : (ℝ × P) × ℝ² ↦ e z.1.1 z.1.2 z.2) ((univ ×ˢ K) ×ˢ Metric.ball 0 r₀) →
      (∀ s, ∀ v ∈ K, H s v 0 = 0 ∧ ∀ y ∈ Metric.ball 0 r₀, ‖fderiv ℝ (H s v) y - A‖ ≤ (4 * ‖(A.symm : ℂ →L[ℝ] ℝ²)‖)⁻¹) →
      (∀ n ≤ p + 1, ∀ s, ∀ v ∈ K, ∀ y ∈ Metric.ball (0 : ℝ²) r₀, ‖iteratedFDeriv ℝ n (fun z : ℝ × ℝ² ↦ H z.1 v z.2) (s, y)‖ ≤ M ∧
        ‖iteratedFDeriv ℝ n (fun z : ℝ × ℝ² ↦ e z.1 v z.2) (s, y)‖ ≤ ρ * ν ^ n) →
      ∃ ζ : ℝ → P → ℝ², ContDiffOn ℝ ∞ (uncurry ζ) (univ ×ˢ K) ∧ ∀ s, ∀ v ∈ K, ζ s v ∈ Metric.ball 0 r₀ ∧
        (∀ y ∈ Metric.ball 0 r₀, H s v y + e s v y = 0 ↔ y = ζ s v) ∧ ∀ n ≤ p, ‖iteratedDeriv n (ζ · v) s‖ ≤ C * ρ * ν ^ n := by
  let L : ℂ →L[ℝ] ℝ² := A.symm
  let b := ‖L‖
  let R := 2*b+1
  have hb : 0 < b := by
    apply norm_pos_iff.mpr
    intro h
    have H := congrArg (fun l : ℂ →L[ℝ] ℝ² ↦ l 1) h
    change A.symm 1 = 0 at H
    exact one_ne_zero (A.symm.injective (H.trans A.symm.map_zero.symm))
  have hR : 0 < R := by dsimp [R]; positivity
  let c := min 1 (min (r₀/(2*R)) (4*b)⁻¹)
  have hc : 0 < c := by dsimp [c]; positivity
  obtain ⟨C,hC,hquant⟩ := normalized_fixed_bound r₀ R M hr₀ hR A.symm p
  refine ⟨c,hc,C,?_⟩
  intro K ρ ν H e _ hK hρ hν hsmall hH he hcent hbound
  let S : Set (ℝ × P) := univ ×ˢ K
  let D := ball (0:ℝ²) r₀
  let F (z : (ℝ × P) × ℝ²) : ℝ² := z.2 - L (H z.1.1 z.1.2 z.2 + e z.1.1 z.1.2 z.2)
  have hS : UniqueDiffOn ℝ S := uniqueDiffOn_univ.prod hK
  have hρc : ρ ≤ c := (le_mul_of_one_le_right hρ hν).trans hsmall
  have hρR : ρ*R ≤ r₀/2 := by
    have hh := (le_div_iff₀ (show 0 < 2*R by positivity)).mp
      (hρc.trans ((min_le_right _ _).trans (min_le_left _ _)))
    linarith
  have hr : 2*(b*ρ) < r₀ := by
    dsimp [R] at hρR
    nlinarith
  have hcoef : b*(ρ*ν) ≤ 1/4 := by
    have h := hsmall.trans ((min_le_right _ _).trans (min_le_right _ _))
    have hb' : (4*b) ≠ 0 := by positivity
    calc
      _ ≤ b*(4*b)⁻¹ := mul_le_mul_of_nonneg_left h hb.le
      _ = _ := by field_simp
  have hF : ContDiffOn ℝ ∞ F (S ×ˢ D) :=
    contDiff_snd.contDiffOn.sub (L.contDiff.comp_contDiffOn (hH.add he))
  have heN (s : ℝ) (v : P) (hv : v ∈ K) (y : ℝ²) (hy : y ∈ D) :
      ‖fderiv ℝ (e s v) y‖ ≤ ρ*ν := by
    let G (z : ℝ × ℝ²) := e z.1 v z.2
    have hG := slice_smooth he hv
    have hd := (hG.differentiableOn (by simp)) (s,y) ⟨mem_univ _,hy⟩
    rw [show e s v = fun z ↦ G (s,z) from rfl,vertical_derivative isOpen_ball (mem_univ s) hy hd,
      fderivWithin_of_isOpen (isOpen_univ.prod isOpen_ball) (show (s,y) ∈ (univ : Set ℝ) ×ˢ D from ⟨mem_univ _,hy⟩)]
    have H := (hbound 1 (by omega) s v hv y hy).2
    rw [norm_iteratedFDeriv_one,pow_one] at H
    exact ((ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_of_le_one_right (norm_nonneg _) (ContinuousLinearMap.norm_inr_le_one _ _ _))).trans H
  have hder (x : ℝ × P) (hx : x ∈ S) (y : ℝ²) (hy : y ∈ D) :
      ‖fderiv ℝ (fun z ↦ F (x,z)) y‖ ≤ 1/2 := by
    have hdH := ((hH.comp (by fun_prop : ContDiffOn ℝ ∞ (fun z : ℝ² ↦ (x,z)) D)
      (fun z hz ↦ ⟨hx,hz⟩)).contDiffAt (isOpen_ball.mem_nhds hy)).differentiableAt (by simp)
    have hde := ((he.comp (by fun_prop : ContDiffOn ℝ ∞ (fun z : ℝ² ↦ (x,z)) D)
      (fun z hz ↦ ⟨hx,hz⟩)).contDiffAt (isOpen_ball.mem_nhds hy)).differentiableAt (by simp)
    change DifferentiableAt ℝ (H x.1 x.2) y at hdH
    change DifferentiableAt ℝ (e x.1 x.2) y at hde
    have hd := L.hasFDerivAt.comp y ((hdH.hasFDerivAt).add hde.hasFDerivAt)
    have H' := ((hasFDerivAt_id y).sub hd).fderiv
    change fderiv ℝ (fun z ↦ F (x,z)) y = _ at H'
    have hId : L.comp (A : ℝ² →L[ℝ] ℂ) = ContinuousLinearMap.id ℝ ℝ² := by ext z; simp [L]
    rw [H',← hId,← ContinuousLinearMap.comp_sub]
    have hn := (hcent x.1 x.2 hx.2).2 y hy
    calc
      _ ≤ b*‖(A : ℝ² →L[ℝ] ℂ) - (fderiv ℝ (H x.1 x.2) y + fderiv ℝ (e x.1 x.2) y)‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ b*((4*b)⁻¹ + ρ*ν) := by
        apply mul_le_mul_of_nonneg_left _ hb.le
        rw [← sub_sub]
        have hn' : ‖(A : ℝ² →L[ℝ] ℂ) - fderiv ℝ (H x.1 x.2) y‖ ≤ (4*b)⁻¹ := by
          rwa [norm_sub_rev]
        exact (norm_sub_le _ _).trans (add_le_add hn' (heN x.1 x.2 hx.2 y hy))
      _ ≤ _ := by
        rw [mul_add]
        have hh : b*(4*b)⁻¹ = 1/4 := by field_simp
        linarith
  have hl (x : ℝ × P) (hx : x ∈ S) : LipschitzOnWith (1/2:ℝ≥0) (fun z ↦ F (x,z)) D := by
    apply (convex_ball (0:ℝ²) r₀).lipschitzOnWith_of_nnNorm_fderivWithin_le (𝕜 := ℝ)
    · exact (hF.comp (by fun_prop : ContDiffOn ℝ ∞ (fun z : ℝ² ↦ (x,z)) D)
        (fun z hz ↦ ⟨hx,hz⟩)).differentiableOn (by simp)
    · intro y hy
      rw [fderivWithin_of_isOpen isOpen_ball hy]
      exact_mod_cast hder x hx y hy
  have hcF (x : ℝ × P) (hx : x ∈ S) (y : ℝ²) (hy : y ∈ D) (z : ℝ²) (hz : z ∈ D) :
      ‖F (x,y)-F (x,z)‖ ≤ (1/2:ℝ)*‖y-z‖ := by
    simpa only [dist_eq_norm,NNReal.coe_div,NNReal.coe_one,NNReal.coe_ofNat] using
      (hl x hx).dist_le_mul y hy z hz
  have hex (x : ℝ × P) : ∃ z, x ∈ S →
      z ∈ D ∧ ‖z‖ ≤ 2*(b*ρ) ∧ F (x,z) = z ∧ ∀ y ∈ D, F (x,y) = y → y = z := by
    by_cases hx : x ∈ S
    · have hfd := (hF.comp (by fun_prop : ContDiffOn ℝ ∞ (fun z : ℝ² ↦ (x,z)) D)
          (fun z hz ↦ ⟨hx,hz⟩)).differentiableOn (by simp)
      have hF0 : ‖F (x,0)‖ ≤ b*ρ := by
        unfold F
        simp only [(hcent x.1 x.2 hx.2).1,zero_add,zero_sub,norm_neg]
        apply (L.le_opNorm _).trans
        apply mul_le_mul_of_nonneg_left _ hb.le
        have h := (hbound 0 (by omega) x.1 x.2 hx.2 0 (mem_ball_self hr₀)).2
        simpa [norm_iteratedFDeriv_zero] using h
      obtain ⟨z,hz,hz',hf,hu⟩ := contraction_fixed (by positivity : 0 ≤ b*ρ)
        hr hfd hF0 (fun y hy ↦ by
          rw [fderivWithin_of_isOpen isOpen_ball hy]; exact hder x hx y hy)
      exact ⟨z,fun _ ↦ ⟨hz,hz',hf,hu⟩⟩
    · exact ⟨0,fun h ↦ False.elim (hx h)⟩
  choose Z hZ using hex
  have hN (z : (ℝ × P) × ℝ²) (hz : z ∈ S ×ˢ D) :
      ‖(fderivWithin ℝ F (S ×ˢ D) z).comp (ContinuousLinearMap.inr ℝ (ℝ × P) ℝ²)‖ < 1 := by
    rw [← vertical_derivative isOpen_ball hz.1 hz.2 (hF.differentiableOn (by simp) _ hz)]
    exact (hder z.1 hz.1 z.2 hz.2).trans_lt (by norm_num)
  have hZsmooth : ContDiffOn ℝ ∞ Z S := fixed_smooth hS isOpen_ball hF
    (fun x hx ↦ (hZ x hx).1) (fun x hx ↦ (hZ x hx).2.2.1) hcF hN
  let ζ (s : ℝ) (v : P) := Z (s,v)
  have hiff (x : ℝ × P) (y : ℝ²) : F (x,y) = y ↔ H x.1 x.2 y + e x.1 x.2 y = 0 := by
    change y - A.symm (H x.1 x.2 y + e x.1 x.2 y) = y ↔ _
    rw [sub_eq_self]
    exact ⟨fun h ↦ A.symm.injective (h.trans A.symm.map_zero.symm),
      fun h ↦ by rw [h,A.symm.map_zero]⟩
  refine ⟨ζ,hZsmooth,fun s v hv ↦ ?_⟩
  have hx : (s,v) ∈ S := ⟨mem_univ _,hv⟩
  obtain ⟨hz,hzb,hfixed,huniq⟩ := hZ (s,v) hx
  refine ⟨hz,fun y hy ↦ ⟨fun h ↦ huniq y hy ((hiff (s,v) y).mpr h),
    fun h ↦ (hiff (s,v) y).mp (by rw [h]; exact hfixed)⟩,?_⟩
  have hsl : ContDiff ℝ ∞ (ζ · v) := contDiffOn_univ.mp
    (hZsmooth.comp (by fun_prop : ContDiffOn ℝ ∞ (fun t : ℝ ↦ (t,v)) univ)
      (fun _ _ ↦ ⟨mem_univ _,hv⟩))
  by_cases hρ₀ : ρ = 0
  · have HZ : (ζ · v) = 0 := by
      funext t
      have hh := (hZ (t,v) ⟨mem_univ _,hv⟩).2.1
      rw [hρ₀,mul_zero,mul_zero,norm_le_zero_iff] at hh
      exact hh
    intro n hn
    rw [HZ]
    simp [hρ₀]
  · have hρ' : 0 < ρ := lt_of_le_of_ne hρ (Ne.symm hρ₀)
    intro n hn
    exact hquant hρ' hν (hsmall.trans (min_le_left _ _)) (hρR.trans (by linarith))
      (slice_smooth hH hv) (slice_smooth he hv) (fun t ↦ (hcent t v hv).1)
      (fun n hn x hx ↦ hbound n hn x.1 v hv x.2 hx.2) hsl
      (fun t ↦ ((hZ (t,v) ⟨mem_univ _,hv⟩).2.1).trans_lt (by dsimp [R]; nlinarith))
      (fun t ↦ (hiff (t,v) (ζ t v)).mp ((hZ (t,v) ⟨mem_univ _,hv⟩).2.2.1))
      (fun t y hy z hz ↦ hcF (t,v) ⟨mem_univ _,hv⟩ y hy z hz) n hn s

end GPFilament
