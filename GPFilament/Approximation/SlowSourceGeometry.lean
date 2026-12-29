/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.SlowSourceKernel

@[expose] public noncomputable section

open Set Metric Function MeasureTheory
open scoped ContDiff InnerProductSpace

namespace GPFilament.SlowExterior

open FarPhase PhaseKernel

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

def regularV (ρ L : ℝ) (γ : ℝ → ℝ → ℝ³) (x : ℝ³) (t : ℝ) :=
  bsRegular ρ L (γ · t) x

def regularP (ρ L : ℝ) (γ v : ℝ → ℝ → ℝ³) (x : ℝ³) (t : ℝ) :=
  rateRegular ρ L (γ · t) (v · t) x

def dipole (j : Fin 3) (x : ℝ³) : ℝ :=
  fderiv ℝ (newtonPotential density) x (EuclideanSpace.single j 1)

def coefficient (L a : ℝ) (γ v : ℝ → ℝ → ℝ³) (j : Fin 3) (t : ℝ) :=
  -a⁻¹ * momentRate L (γ · t) (v · t) j

def regularR (ρ L a : ℝ) (γ v : ℝ → ℝ → ℝ³) (x : ℝ³) (t : ℝ) :=
  regularP ρ L γ v x t - ∑ j, coefficient L a γ v j t * dipole j x

theorem curve_slice {T : ℝ} {γ : ℝ → ℝ → ℝ³}
    (hγ : ContDiffOn ℝ ∞ (uncurry γ) (univ ×ˢ Icc 0 T)) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ContDiff ℝ ∞ (γ · t) :=
  contDiffOn_univ.mp (hγ.comp (contDiff_id.prodMk contDiff_const).contDiffOn
    (fun _ hx ↦ ⟨hx,ht⟩))

theorem coefficient_bounds {L a B : ℝ} (hL : 0 < L) (ha : 0 < a) (hB : 0 ≤ B) (n : ℕ) :
    ∃ C ≥ 0, ∀ {T : ℝ} {γ v : ℝ → ℝ → ℝ³}, 0 < T →
      JetBound (n+1) (univ ×ˢ Icc 0 T) (uncurry γ) B →
      JetBound n (univ ×ˢ Icc 0 T) (uncurry v) B →
      ∀ j, Bounds n (slab T) (fun z ↦ coefficient L a γ v j z.2) (fun _ ↦ C) := by
  let I := innerSL ℝ (E := ℝ³)
  let C := (1/2:ℝ)*L*(‖I‖*(2:ℝ)^n*(‖Field.cross‖*(2:ℝ)^n*B*1)*B)
  refine ⟨a⁻¹*C,by dsimp [C]; positivity,?_⟩
  intro T γ v hT hγ hv j
  let e : ℝ³ := EuclideanSpace.single j 1
  have he : ‖e‖ = 1 := EuclideanSpace.orthonormal_single.1 _
  have J : JetBound n (slab T) (fun _ ↦ e) 1 := by rw [← he]; exact JetBound.const e
  have H := rateModel_bounds hL n hT isOpen_univ (K := fun _ _ ↦ e) hγ hv
    (fun _ _ ↦ Bounds.ofJetBound J) contDiffOn_const
  have H' := H.congr (g := fun z ↦ momentRate L (γ · z.2) (v · z.2) j) (fun z hz ↦ by
    rw [rateModel_moment z e (curve_slice hγ.smooth hz.2) (curve_slice hv.smooth hz.2)]
    simp [e,EuclideanSpace.inner_single_right])
  exact ((H'.const_smul (uniqueDiffOn_univ.prod (uniqueDiffOn_Icc hT)) (-a⁻¹)).congr
    (fun _ _ ↦ rfl)).mono (fun _ _ ↦ by rw [abs_neg,abs_of_pos (inv_pos.mpr ha)])

theorem dipole_local_bounds {R : ℝ} (hR : 1 ≤ R) (n : ℕ) :
    ∃ C ≥ 0, ∀ {T : ℝ}, 0 < T →
      ∀ j, Bounds n (ball 0 R ×ˢ Icc 0 T) (fun z ↦ dipole j z.1) (fun _ ↦ C) := by
  have h (j : Fin 3) := compose_compact_model (H := ℝ³ × ℝ)
    isOpen_univ (isCompact_closedBall (0:ℝ³) R) (subset_univ _)
    (potential_gradient_smooth (EuclideanSpace.single j 1)).contDiffOn n (hR.trans' zero_le_one)
  choose C hC h using h
  refine ⟨∑ j, C j,Finset.sum_nonneg (fun j _ ↦ hC j),?_⟩
  intro T hT j
  have hS := (isOpen_ball (x := (0:ℝ³)) (ε := R)).uniqueDiffOn.prod (uniqueDiffOn_Icc hT)
  have hX : JetBound n (ball (0:ℝ³) R ×ˢ Icc 0 T) (fun z ↦ z.1) R :=
    JetBound.linear (ContinuousLinearMap.fst ℝ ℝ³ ℝ) hS
      ((ContinuousLinearMap.norm_fst_le ℝ ℝ³ ℝ).trans hR) (fun _ hz ↦ (mem_ball_zero_iff.mp hz.1).le)
  exact Bounds.ofJetBound ((h j hS hX.mapsTo_ball hX).mono
    (Finset.single_le_sum (fun i _ ↦ hC i) (Finset.mem_univ _)))

theorem regular_smooth {ρ L T : ℝ} (hρ : 0 < ρ) (hL : 0 < L) (hT : 0 < T)
    {γ v : ℝ → ℝ → ℝ³} (hγ : ContDiffOn ℝ ∞ (uncurry γ) (univ ×ˢ Icc 0 T))
    (hv : ContDiffOn ℝ ∞ (uncurry v) (univ ×ˢ Icc 0 T)) :
    ContDiffOn ℝ ∞ (uncurry (regularV ρ L γ)) (slab T) ∧
    ContDiffOn ℝ ∞ (uncurry (regularP ρ L γ v)) (slab T) :=
  ⟨bsRegular_smooth hρ hL (convex_Icc 0 T) (uniqueDiffOn_Icc hT) hγ,
    rateRegular_smooth hρ hL (convex_Icc 0 T) (uniqueDiffOn_Icc hT) hγ hv⟩

theorem regular_local {ρ L R B a : ℝ} (hρ : 0 < ρ) (hL : 0 < L)
    (hR : 1 ≤ R) (hB : 0 ≤ B) (ha : 0 < a) (n : ℕ) :
    ∃ C ≥ 0, ∀ {T : ℝ} {γ v : ℝ → ℝ → ℝ³}, 0 < T →
      JetBound (n+1) (univ ×ˢ Icc 0 T) (uncurry γ) B →
      JetBound n (univ ×ˢ Icc 0 T) (uncurry v) B →
      Bounds n (ball 0 R ×ˢ Icc 0 T) (uncurry (regularV ρ L γ)) (fun _ ↦ C) ∧
      Bounds n (ball 0 R ×ˢ Icc 0 T) (uncurry (regularP ρ L γ v)) (fun _ ↦ C) ∧
      Bounds n (ball 0 R ×ˢ Icc 0 T) (uncurry (regularR ρ L a γ v)) (fun _ ↦ C) := by
  obtain ⟨C₀,hC₀,hV⟩ := biotModel_regular_bounds hL hρ hR hB n
  obtain ⟨C₁,hC₁,hP⟩ := rateModel_regular_bounds hL hρ hR hB n
  obtain ⟨C₂,hC₂,hD⟩ := dipole_local_bounds hR n
  obtain ⟨C₃,hC₃,hQ⟩ := coefficient_bounds hL ha hB n
  let I := ContinuousLinearMap.mul ℝ ℝ
  let D := ‖I‖*(2:ℝ)^n*C₃*C₂
  have hD₀ : 0 ≤ D := by dsimp [D]; positivity
  refine ⟨C₀+C₁+3*D,by positivity,?_⟩
  intro T γ v hT hγ hv
  let W := ball (0:ℝ³) R
  let S := W ×ˢ Icc 0 T
  have hS : UniqueDiffOn ℝ S := isOpen_ball.uniqueDiffOn.prod (uniqueDiffOn_Icc hT)
  have HV : Bounds n S (uncurry (regularV ρ L γ)) (fun _ ↦ C₀) :=
    (hV hT hγ).congr (fun _ _ ↦ rfl)
  have HP : Bounds n S (uncurry (regularP ρ L γ v)) (fun _ ↦ C₁) :=
    (hP hT hγ hv).congr (fun _ _ ↦ rfl)
  have one (j : Fin 3) : Bounds n S (fun z ↦ -(coefficient L a γ v j z.2 * dipole j z.1))
      (fun _ ↦ D) := by
    have H := (((hQ hT hγ hv j).restrict_open isOpen_ball).bilinear I (hD hT j) hS).const_smul hS (-1)
    exact (H.congr (fun z _hz ↦ (neg_one_smul ℝ (coefficient L a γ v j z.2 * dipole j z.1)).symm)).mono
      (fun _ _ ↦ by rw [abs_neg,abs_one,one_mul])
  have sum (J : Finset (Fin 3)) :
      Bounds n S (fun z ↦ ∑ j ∈ J, -(coefficient L a γ v j z.2 * dipole j z.1))
        (fun _ ↦ (J.card:ℝ)*D) := by
    classical
    induction J using Finset.induction_on with
    | empty => simpa using Bounds.ofJetBound (JetBound.const (N := n) (S := S) (0:ℝ))
    | insert j J hj ih =>
      simpa only [Finset.sum_insert hj,Finset.card_insert_of_notMem hj,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm]
        using (one j).add ih hS
  have HR : Bounds n S (uncurry (regularR ρ L a γ v)) (fun _ ↦ C₁+3*D) := by
    have H := (HP.add (sum Finset.univ) hS).congr (g := uncurry (regularR ρ L a γ v))
      (fun z hz ↦ by simp [regularR,Finset.sum_neg_distrib,sub_eq_add_neg,uncurry])
    simpa using H
  exact ⟨HV.mono (fun _ _ ↦ by linarith),HP.mono (fun _ _ ↦ by linarith),HR.mono (fun _ _ ↦ by linarith)⟩

theorem regular_far {ρ L B a : ℝ} (hρ : 0 < ρ) (hL : 0 < L)
    (hB : 2 ≤ B) (ha : 0 < a) (n : ℕ)
    (hη : ∀ (x : ℝ³), 4 < ‖x‖ → ∀ j : Fin 3, dipole j x = -a*(inverseSquare x) j) :
    ∃ C ≥ 0, ∀ {T r : ℝ} {γ v : ℝ → ℝ → ℝ³}, 0 < T → 4*(B+ρ) < r →
      JetBound (n+1) (univ ×ˢ Icc 0 T) (uncurry γ) B →
      JetBound n (univ ×ˢ Icc 0 T) (uncurry v) B →
      (∀ t ∈ Icc 0 T, Periodic (γ · t) L) →
      let S : Set (ℝ³ × ℝ) := ((fun x : ℝ³ ↦ r⁻¹ • x) ⁻¹' scaledAnnulus) ×ˢ Icc 0 T
      Bounds n S (uncurry (regularV ρ L γ)) (fun _ ↦ C*(r^3)⁻¹) ∧
      Bounds n S (uncurry (regularP ρ L γ v)) (fun _ ↦ C*(r^2)⁻¹) ∧
      Bounds n S (uncurry (regularR ρ L a γ v)) (fun _ ↦ C*(r^3)⁻¹) := by
  obtain ⟨C₀,hC₀,hV⟩ := biotModel_tail_bounds hL (by linarith : 1 ≤ B) n
  obtain ⟨C₁,hC₁,hP⟩ := rateModel_tail_bounds hL (by linarith : 1 ≤ B) n shiftedKernel_smooth
    (uniform_shifted_jets B (by linarith) n (A := max (5/4) B) (by positivity))
  obtain ⟨C₂,hC₂,hR⟩ := rateModel_tail_bounds hL (by linarith : 1 ≤ B) n scaledTail_smooth
    (uniform_tail_jets B (by linarith) n (A := max (5/4) B) (by positivity))
  refine ⟨C₀+C₁+C₂,by positivity,?_⟩
  intro T r γ v hT hr hγ hv hp S
  have hr₀ : 0 < r := by linarith
  have hμ : |r⁻¹| ≤ 1 := by rw [abs_of_pos (inv_pos.mpr hr₀)]; exact inv_le_one_of_one_le₀ (by linarith)
  have hμ' : r⁻¹ ∈ Icc 0 ((4*B)⁻¹) := ⟨inv_nonneg.mpr hr₀.le,inv_anti₀ (by linarith) (by linarith)⟩
  let W := (fun x : ℝ³ ↦ r⁻¹ • x) ⁻¹' scaledAnnulus
  have hW : IsOpen W := scaledAnnulus_open.preimage
    ((continuous_const (y := r⁻¹)).smul continuous_id)
  have hS : UniqueDiffOn ℝ S := hW.uniqueDiffOn.prod (uniqueDiffOn_Icc hT)
  have hsep (z : ℝ³ × ℝ) (hz : z ∈ S) (s : ℝ) : ρ ≤ ‖z.1-γ s z.2‖ := by
    have H := norm_lower_of_scaledAnnulus hr₀ hz.1
    have J := curve_value_bound hγ s hz.2
    have E := norm_sub_norm_le z.1 (γ s z.2)
    linarith
  have htail (z : ℝ³ × ℝ) (hz : z ∈ S) (s : ℝ) (_hs : s ∈ Icc 0 L) :
      ‖r⁻¹ • γ s z.2‖ < ‖r⁻¹ • z.1‖ := by
    have hz' : r⁻¹ • z.1 ∈ scaledAnnulus := hz.1
    have hγ₀ := curve_value_bound hγ s hz.2
    have hμB : r⁻¹*B ≤ (1/4:ℝ) := by
      calc
        _ ≤ (4*B)⁻¹*B := mul_le_mul_of_nonneg_right hμ'.2 (by linarith)
        _ = _ := by field_simp [show B ≠ 0 by linarith]
    rw [norm_smul,Real.norm_of_nonneg hμ'.1]
    exact ((mul_le_mul_of_nonneg_left hγ₀ hμ'.1).trans hμB).trans_lt
      ((by norm_num : (1/4:ℝ) ≤ 3/4).trans_lt hz'.1)
  have HV := (((hV hT hμ' hγ).rescale hT hμ scaledAnnulus_open).const_smul hS (r^3)⁻¹).congr
    (g := uncurry (regularV ρ L γ)) (fun z hz ↦ by
      change bsRegular ρ L (γ · z.2) z.1 = _
      rw [bsRegular_eq hρ L _ _ (hsep z hz),
        bs_exterior hL hr₀ (curve_slice hγ.smooth hz.2) (hp z.2 hz.2) (htail z hz)]
      rfl)
  have HP := (((hP hT hμ' hγ hv).rescale hT hμ scaledAnnulus_open).const_smul hS (r^2)⁻¹).congr
    (g := uncurry (regularP ρ L γ v)) (fun z hz ↦ by
      change rateRegular ρ L (γ · z.2) (v · z.2) z.1 = _
      rw [rateRegular_eq hρ L _ _ _ (hsep z hz)]
      exact rateModel_shifted hr₀ z)
  have HR := (((hR hT hμ' hγ hv).rescale hT hμ scaledAnnulus_open).const_smul hS (r^3)⁻¹).congr
    (g := uncurry (regularR ρ L a γ v)) (fun z hz ↦ by
      have hz₀ : 4 < ‖z.1‖ := by linarith [norm_lower_of_scaledAnnulus hr₀ hz.1]
      change rateRegular ρ L (γ · z.2) (v · z.2) z.1 - (∑ j, coefficient L a γ v j z.2 * dipole j z.1) = _
      rw [rateRegular_eq hρ L _ _ _ (hsep z hz),
        rate_exterior hL hr₀ (curve_slice hγ.smooth hz.2) (curve_slice hv.smooth hz.2) (htail z hz)]
      have H (j : Fin 3) : coefficient L a γ v j z.2 * dipole j z.1 =
          momentRate L (γ · z.2) (v · z.2) j * (inverseSquare z.1) j := by
        rw [hη z.1 hz₀ j]
        unfold coefficient
        field_simp [ha.ne']
      simp only [H,PiLp.inner_apply,Real.inner_apply]
      change _ = (r^3)⁻¹ * rateTail L (γ · z.2) (v · z.2) (r⁻¹ • z.1,r⁻¹)
      simp only [mul_comm]; ring
      )
  refine ⟨HV.mono (fun _ _ ↦ ?_),HP.mono (fun _ _ ↦ ?_),HR.mono (fun _ _ ↦ ?_)⟩
  all_goals rw [abs_of_pos (inv_pos.mpr (pow_pos hr₀ _)),mul_comm]
  all_goals apply mul_le_mul_of_nonneg_right _ (by positivity); linarith

theorem regular_weighted {ρ L B a : ℝ} (hρ : 0 < ρ) (hL : 0 < L)
    (hB : 2 ≤ B) (ha : 0 < a) (n : ℕ)
    (hη : ∀ (x : ℝ³), 4 < ‖x‖ → ∀ j : Fin 3, dipole j x = -a*(inverseSquare x) j) :
    ∃ C ≥ 0, ∀ {T : ℝ} {γ v : ℝ → ℝ → ℝ³}, 0 < T →
      JetBound (n+1) (univ ×ˢ Icc 0 T) (uncurry γ) B →
      JetBound n (univ ×ˢ Icc 0 T) (uncurry v) B →
      (∀ t ∈ Icc 0 T, Periodic (γ · t) L) →
      Bounds n (slab T) (uncurry (regularV ρ L γ)) (fun z ↦ C*Wave.weight z.1) ∧
      FarSource.Weighted T n C FarSource.quadraticWeight (regularP ρ L γ v) ∧
      FarSource.Cubic T n C (regularR ρ L a γ v) := by
  let R := 4*(B+ρ)
  have hR : 1 ≤ R := by dsimp [R]; linarith
  obtain ⟨C₀,hC₀,h₀⟩ := regular_local (B := B) hρ hL (by linarith : 1 ≤ R+1) (by linarith) ha n
  obtain ⟨C₁,hC₁,h₁⟩ := regular_far hρ hL hB ha n hη
  let D := max C₀ C₁
  have hD : 0 ≤ D := hC₀.trans (le_max_left _ _)
  let C := (2*R)^3*D
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hC₂ : (2*R)^2*D ≤ C := by
    dsimp [C]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith) (by norm_num)) hD
  refine ⟨C,hC,?_⟩
  intro T γ v hT hγ hv hp
  have ⟨hVs,hPs⟩ := regular_smooth hρ hL hT hγ.smooth hv.smooth
  obtain ⟨Q,_hQ,hq⟩ := coefficient_bounds hL ha (by linarith : 0 ≤ B) n
  have hRs : ContDiffOn ℝ ∞ (uncurry (regularR ρ L a γ v)) (slab T) := by
    change ContDiffOn ℝ ∞ (fun z : ℝ³ × ℝ ↦ regularP ρ L γ v z.1 z.2 -
      ∑ j, coefficient L a γ v j z.2 * dipole j z.1) (slab T)
    apply hPs.sub
    exact ContDiffOn.sum (fun j _ ↦ (hq hT hγ hv j).smooth.mul
      ((potential_gradient_smooth (EuclideanSpace.single j 1)).comp contDiff_fst).contDiffOn)
  let W := ball (0:ℝ³) (R+1)
  have hW : IsOpen W := isOpen_ball
  have hm (x : ℝ³) (hx : ‖x‖ ≤ R) : x ∈ W := mem_ball_zero_iff.mpr (by linarith)
  have hW' (r : ℝ) : IsOpen ((fun x : ℝ³ ↦ r⁻¹ • x) ⁻¹' scaledAnnulus) :=
    scaledAnnulus_open.preimage ((continuous_const (y := r⁻¹)).smul continuous_id)
  obtain ⟨NV,NP,NR⟩ := h₀ hT hγ hv
  have far (x : ℝ³) (hx : R < ‖x‖) := h₁ hT hx hγ hv hp
  have hm' (x : ℝ³) (hx : R < ‖x‖) : ‖x‖⁻¹ • x ∈ scaledAnnulus :=
    point_in_scaledAnnulus (by linarith)
  have hloc {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      {f : ℝ³ × ℝ → E} {d : ℕ}
      (hN : Bounds n (W ×ˢ Icc 0 T) f (fun _ ↦ C₀))
      (hF : ∀ x : ℝ³, R < ‖x‖ →
        Bounds n (((fun y : ℝ³ ↦ ‖x‖⁻¹ • y) ⁻¹' scaledAnnulus) ×ˢ Icc 0 T)
          f (fun _ ↦ C₁*(‖x‖^d)⁻¹)) :
      ∀ k ≤ n, ∀ x, ∀ t ∈ Icc 0 T,
        ‖iteratedFDerivWithin ℝ k f (slab T) (x,t)‖ ≤ (2*R)^d*D*(√(1+‖x‖^2)^d)⁻¹ := by
    apply vector_weighted_bound hD hR
    · exact fun k hk x hx t ht ↦ vector_localBound hW
        (hN.mono (fun _ _ ↦ le_max_left _ _)) (hm x hx) ht hk
    · exact fun k hk x hx t ht ↦ vector_localBound (hW' ‖x‖)
        ((hF x hx).mono (fun _ _ ↦ mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)))
        (hm' x hx) ht hk
  refine ⟨⟨hVs,fun k hk z hz ↦ hloc (E := ℝ³) (f := uncurry (regularV ρ L γ)) (d := 3) NV (fun x hx ↦ (far x hx).1) k hk z.1 z.2 hz.2⟩,
    ⟨hPs,hC,?_⟩,⟨hRs,hC,?_⟩⟩
  · intro k hk x t ht
    have H := hloc (d := 2) NP (fun x hx ↦ (far x hx).2.1) k hk x t ht
    rw [Real.sq_sqrt (by positivity : 0 ≤ 1+‖x‖^2)] at H
    exact H.trans (mul_le_mul_of_nonneg_right hC₂ (by positivity))
  · exact hloc (d := 3) NR (fun x hx ↦ (far x hx).2.2)

end GPFilament.SlowExterior
