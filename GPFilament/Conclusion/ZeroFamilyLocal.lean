/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Conclusion.ZeroFamilyRescale
import Mathlib.Analysis.Normed.Operator.Prod

@[expose] public noncomputable section

open Set Metric Function
open scoped ContDiff Topology NNReal

namespace GPFilament.ZeroFamily

variable {X Y E : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem vertical_derivative {S : Set X} {D : Set Y} (hD : IsOpen D)
    {F : X × Y → E} {x : X} {y : Y} (hx : x ∈ S) (hy : y ∈ D)
    (hF : DifferentiableWithinAt ℝ F (S ×ˢ D) (x,y)) :
    fderiv ℝ (fun z ↦ F (x,z)) y =
      (fderivWithin ℝ F (S ×ˢ D) (x,y)).comp (ContinuousLinearMap.inr ℝ X Y) := by
  let A (z : Y) : X × Y := (x,z)
  have hA : HasFDerivAt A (ContinuousLinearMap.inr ℝ X Y) y := by
    exact (hasFDerivAt_const x y).prodMk (hasFDerivAt_id y)
  have H := hF.hasFDerivWithinAt.comp y hA.hasFDerivWithinAt (show MapsTo A D (S ×ˢ D) from
    fun _ hz ↦ ⟨hx,hz⟩)
  rw [← fderivWithin_of_isOpen hD hy]
  exact H.fderivWithin (hD.uniqueDiffOn _ hy)

theorem slice_smooth {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {K : Set P} {D : Set Y} {f : ℝ → P → Y → E}
    (hf : ContDiffOn ℝ ∞ (fun z : (ℝ × P) × Y ↦ f z.1.1 z.1.2 z.2)
      ((univ ×ˢ K) ×ˢ D)) {v : P} (hv : v ∈ K) :
    ContDiffOn ℝ ∞ (fun z : ℝ × Y ↦ f z.1 v z.2) (univ ×ˢ D) :=
  hf.comp (by fun_prop : ContDiffOn ℝ ∞ (fun z : ℝ × Y ↦ ((z.1,v),z.2)) (univ ×ˢ D))
    (fun z hz ↦ ⟨⟨mem_univ _,hv⟩,hz.2⟩)

theorem snd_jet_le (R : ℝ) {x : ℝ × Y} (hx : x.2 ∈ ball 0 R) (n : ℕ) :
    ‖iteratedFDeriv ℝ n (Prod.snd : ℝ × Y → Y) x‖ ≤ max 1 R := by
  let L := ContinuousLinearMap.snd ℝ ℝ Y
  change ‖iteratedFDeriv ℝ n L x‖ ≤ _
  cases n with
  | zero =>
    rw [norm_iteratedFDeriv_zero]
    exact (mem_ball_zero_iff.mp hx).le.trans (le_max_right _ _)
  | succ n =>
    rw [← norm_iteratedFDeriv_fderiv]
    change ‖iteratedFDeriv ℝ n (fderiv ℝ L) x‖ ≤ _
    rw [show fderiv ℝ L = fun _ ↦ L from funext fun _ ↦ L.fderiv]
    cases n with
    | zero =>
      rw [norm_iteratedFDeriv_zero]
      exact (ContinuousLinearMap.norm_snd_le _ _ _).trans (le_max_left _ _)
    | succ n =>
      simp only [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero n),Pi.zero_apply,norm_zero]
      exact zero_le_one.trans (le_max_left _ _)

variable [FiniteDimensional ℝ Y]

theorem normalized_fixed_bound (r R M : ℝ) (hr : 0 < r) (hR : 0 < R)
    (A : E ≃L[ℝ] Y) (p : ℕ) :
    ∃ C ≥ 1, ∀ {ρ ν : ℝ} {H e : ℝ × Y → E} {ζ : ℝ → Y},
      0 < ρ → 1 ≤ ν → ρ*ν ≤ 1 → ρ*R ≤ r →
      ContDiffOn ℝ ∞ H (univ ×ˢ ball 0 r) → ContDiffOn ℝ ∞ e (univ ×ˢ ball 0 r) →
      (∀ s, H (s,0) = 0) →
      (∀ n ≤ p+1, ∀ x ∈ univ ×ˢ ball (0:Y) r,
        ‖iteratedFDeriv ℝ n H x‖ ≤ M ∧ ‖iteratedFDeriv ℝ n e x‖ ≤ ρ*ν^n) →
      ContDiff ℝ ∞ ζ → (∀ s, ‖ζ s‖ < ρ*R) →
      (∀ s, H (s,ζ s) + e (s,ζ s) = 0) →
      (∀ s, ∀ y ∈ ball (0:Y) r, ∀ z ∈ ball (0:Y) r,
        ‖(y-A (H (s,y)+e (s,y))) - (z-A (H (s,z)+e (s,z)))‖ ≤ (1/2:ℝ)*‖y-z‖) →
      ∀ n ≤ p, ∀ s, ‖iteratedDeriv n ζ s‖ ≤ C*ρ*ν^n := by
  let Q := max M 0
  let B := max 1 R + ‖(A : E →L[ℝ] Y)‖*(Q*(R+p)+1)
  have hQ : 0 ≤ Q := le_max_right _ _
  have hB : 0 ≤ B := by dsimp [B]; positivity
  obtain ⟨C,hC,h⟩ := fixed_jet_bound (Y := Y) R B hR.le hB p
  refine ⟨C,hC,?_⟩
  intro ρ ν H e ζ hρ hν hsmall hr' hH he h0 hb hζ hζb hfix hc n hn s
  let J := diagonal (Y := Y) ν⁻¹ ρ
  let D := ball (0:Y) R
  let U : Set (ℝ × Y) := univ ×ˢ D
  let V : Set (ℝ × Y) := univ ×ˢ ball 0 r
  let H₀ := ρ⁻¹ • (H ∘ J)
  let e₀ := ρ⁻¹ • (e ∘ J)
  let F (z : ℝ × Y) : Y := z.2 - A (H₀ z + e₀ z)
  let ξ (t : ℝ) := ρ⁻¹ • ζ (ν⁻¹*t)
  have hU : IsOpen U := isOpen_univ.prod isOpen_ball
  have hρ₁ : ρ ≤ 1 := (le_mul_of_one_le_right hρ.le hν).trans hsmall
  have hν₀ : 0 < ν := zero_lt_one.trans_le hν
  have hmaps : MapsTo J U V := by
    intro x hx
    refine ⟨mem_univ _,mem_ball_zero_iff.mpr ?_⟩
    change ‖ρ • x.2‖ < r
    rw [norm_smul,Real.norm_of_nonneg hρ.le]
    exact (mul_lt_mul_of_pos_left (mem_ball_zero_iff.mp hx.2) hρ).trans_le hr'
  have hH₀ : ContDiffOn ℝ ∞ H₀ U := (hH.comp J.contDiff.contDiffOn hmaps).const_smul _
  have he₀ : ContDiffOn ℝ ∞ e₀ U := (he.comp J.contDiff.contDiffOn hmaps).const_smul _
  have hF : ContDiffOn ℝ ∞ F U := contDiff_snd.contDiffOn.sub
    (A.contDiff.comp_contDiffOn (hH₀.add he₀))
  have hξ : ContDiff ℝ ∞ ξ := (hζ.comp (contDiff_const.mul contDiff_id)).const_smul _
  have hξb (t : ℝ) : ξ t ∈ D := by
    apply mem_ball_zero_iff.mpr
    change ‖ρ⁻¹ • ζ (ν⁻¹*t)‖ < R
    rw [norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ ρ⁻¹),inv_mul_eq_div]
    exact (div_lt_iff₀ hρ).mpr (by simpa [mul_comm] using hζb (ν⁻¹*t))
  have hJ (t : ℝ) (z : Y) : J (t,z) = (ν⁻¹*t,ρ • z) := rfl
  have hξρ (t : ℝ) : ρ • ξ t = ζ (ν⁻¹*t) := by simp [ξ,smul_smul,hρ.ne']
  have hFid (t : ℝ) (z : Y) : F (t,z) = ρ⁻¹ • (ρ • z - A (H (J (t,z)) + e (J (t,z)))) := by
    change z - A (ρ⁻¹ • H (J (t,z))+ρ⁻¹ • e (J (t,z))) = _
    rw [← smul_add,A.map_smul,smul_sub,smul_smul,inv_mul_cancel₀ hρ.ne',one_smul]
  have hfix' (t : ℝ) : F (t,ξ t) = ξ t := by
    rw [hFid,hJ,hξρ,hfix,A.map_zero,sub_zero]
  have hc' (t : ℝ) (y : Y) (hy : y ∈ D) (z : Y) (hz : z ∈ D) :
      ‖F (t,y) - F (t,z)‖ ≤ (1/2:ℝ)*‖y-z‖ := by
    have hy' : ρ • y ∈ ball (0:Y) r := (hmaps (show (t,y) ∈ U from ⟨mem_univ _,hy⟩)).2
    have hz' : ρ • z ∈ ball (0:Y) r := (hmaps (show (t,z) ∈ U from ⟨mem_univ _,hz⟩)).2
    have H := hc (ν⁻¹*t) (ρ • y) hy' (ρ • z) hz' 
    rw [hFid,hFid,hJ,hJ,← smul_sub,norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ ρ⁻¹)]
    refine (mul_le_mul_of_nonneg_left H (by positivity)).trans_eq ?_
    rw [← smul_sub,norm_smul,Real.norm_of_nonneg hρ.le]
    field_simp
  have hN (t : ℝ) : ‖(fderiv ℝ F (t,ξ t)).comp (ContinuousLinearMap.inr ℝ ℝ Y)‖ ≤ 1/2 := by
    have ht : (t,ξ t) ∈ U := ⟨mem_univ _,hξb t⟩
    rw [← fderivWithin_of_isOpen hU ht,
      ← vertical_derivative isOpen_ball (mem_univ t) (hξb t) (hF.differentiableOn (by simp) _ ht)]
    apply norm_fderiv_le_of_lipschitzOn ℝ (C := (1/2:ℝ≥0)) (isOpen_ball.mem_nhds (hξb t))
    refine lipschitzOnWith_iff_dist_le_mul.mpr fun y hy z hz ↦ ?_
    simpa only [dist_eq_norm,NNReal.coe_div,NNReal.coe_one,NNReal.coe_ofNat] using hc' t y hy z hz
  have hjet (i : ℕ) (hi : i ≤ p) (t : ℝ) : ‖iteratedFDeriv ℝ i F (t,ξ t)‖ ≤ B := by
    have ht : (t,ξ t) ∈ U := ⟨mem_univ _,hξb t⟩
    have hHa := normalized_centered hr hρ hν hρ₁ hr' hH h0 (n := i) hQ
      (fun j hj x hx ↦ (hb j (by omega) x hx).1.trans (le_max_left _ _)) ht
    have hEa := normalized_error hρ hν hsmall hr' he (fun x hx ↦ (hb i (by omega) x hx).2) ht
    have hsum : ‖iteratedFDeriv ℝ i (H₀+e₀) (t,ξ t)‖ ≤ Q*(R+p)+1 := by
      rw [iteratedFDeriv_add_apply ((hH₀.contDiffAt (hU.mem_nhds ht)).of_le (by simp))
        ((he₀.contDiffAt (hU.mem_nhds ht)).of_le (by simp))]
      exact (norm_add_le _ _).trans (add_le_add
        (hHa.trans (by gcongr)) hEa)
    have hlin := (A : E →L[ℝ] Y).norm_iteratedFDeriv_comp_left (n := i)
      (((hH₀.add he₀).contDiffAt (hU.mem_nhds ht)).of_le (by simp : (i:ℕ∞ω) ≤ ∞)) le_rfl
    change ‖iteratedFDeriv ℝ i ((Prod.snd : ℝ × Y → Y) - (A : E →L[ℝ] Y) ∘ (H₀+e₀)) (t,ξ t)‖ ≤ B
    have hsub : ContDiffAt ℝ i ((A : E →L[ℝ] Y) ∘ (H₀+e₀)) (t,ξ t) :=
      ((A.contDiff.comp_contDiffOn (hH₀.add he₀)).contDiffAt (hU.mem_nhds ht)).of_le (by simp)
    rw [iteratedFDeriv_sub_apply (i := i) contDiff_snd.contDiffAt hsub]
    exact (norm_sub_le _ _).trans (add_le_add (snd_jet_le R (hξb t) i)
      (hlin.trans (mul_le_mul_of_nonneg_left hsum (norm_nonneg _))))
  have hξj := h hF hξ hξb hfix' hc' hjet hN n hn (ν*s)
  let L : ℝ →L[ℝ] ℝ := ν • ContinuousLinearMap.id ℝ ℝ
  have hback : ζ = ρ • (ξ ∘ L) := by
    funext t
    change ζ t = ρ • (ρ⁻¹ • ζ (ν⁻¹*(ν*t)))
    rw [← mul_assoc,inv_mul_cancel₀ hν₀.ne',one_mul,smul_smul,mul_inv_cancel₀ hρ.ne',one_smul]
  have hback' : iteratedFDeriv ℝ n ζ s = ρ • iteratedFDeriv ℝ n (ξ ∘ L) s := by
    rw [hback]
    simpa only [iteratedFDerivWithin_univ] using
      (iteratedFDerivWithin_const_smul_apply (a := ρ)
        (((hξ.comp L.contDiff).contDiffAt (x := s)).contDiffWithinAt.of_le (by simp : (n:ℕ∞ω) ≤ ∞))
        uniqueDiffOn_univ (mem_univ s))
  rw [iteratedDeriv_eq_iteratedFDeriv,hback',L.iteratedFDeriv_comp_right hξ s (by simp)]
  refine (ContinuousMultilinearMap.le_opNorm _ _).trans ?_
  simp only [norm_one,Finset.prod_const_one,mul_one,norm_smul,Real.norm_of_nonneg hρ.le]
  refine (mul_le_mul_of_nonneg_left (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _)
    hρ.le).trans ?_
  have hLs : L s = ν*s := rfl
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin,hLs]
  have hLnorm : ‖L‖ = ν := by
    simp [L,norm_smul,ContinuousLinearMap.norm_id,Real.norm_of_nonneg hν₀.le]
  rw [hLnorm]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hξj (by positivity))
    hρ.le).trans_eq (by ring)

end GPFilament.ZeroFamily
