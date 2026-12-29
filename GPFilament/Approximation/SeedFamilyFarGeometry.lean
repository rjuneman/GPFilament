/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.SeedFamilyFarKernel
public import GPFilament.Approximation.SlowSourceGeometry
import GPFilament.Approximation.FarPhaseFamilyExterior

/-! # Joint spatial decay and dipole subtraction for the seed phase rate -/

@[expose] public noncomputable section

open Set Metric Function MeasureTheory
open scoped ContDiff InnerProductSpace Topology

namespace GPFilament.SeedFamily

open FarPhase PhaseKernel
open SlowExterior (dipole)
open FarPhaseFamily (curve_value_bound)

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

variable {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q]

def regularV (ρ L : ℝ) (γ : ℝ → Q → ℝ³) (x : ℝ³) (t : Q) :=
  bsRegular ρ L (γ · t) x

def regularP (ρ L : ℝ) (γ v : ℝ → Q → ℝ³) (x : ℝ³) (t : Q) :=
  rateRegular ρ L (γ · t) (v · t) x

def coefficient (L a : ℝ) (γ v : ℝ → Q → ℝ³) (j : Fin 3) (t : Q) :=
  -a⁻¹ * momentRate L (γ · t) (v · t) j

def regularR (ρ L a : ℝ) (γ v : ℝ → Q → ℝ³) (x : ℝ³) (t : Q) :=
  regularP ρ L γ v x t - ∑ j, coefficient L a γ v j t * dipole j x

theorem curve_slice {S₀ : Set Q} {γ : ℝ → Q → ℝ³}
    (hγ : ContDiffOn ℝ ∞ (uncurry γ) (univ ×ˢ S₀)) {t : Q} (ht : t ∈ S₀) :
    ContDiff ℝ ∞ (γ · t) :=
  contDiffOn_univ.mp (hγ.comp (contDiff_id.prodMk contDiff_const).contDiffOn
    (fun _ hx ↦ ⟨hx,ht⟩))

theorem coefficient_bounds {L a B : ℝ} (hL : 0 < L) (ha : 0 < a) (hB : 0 ≤ B) (n : ℕ) :
    ∃ C ≥ 0, ∀ {S₀ : Set Q} {γ v : ℝ → Q → ℝ³}, Convex ℝ S₀ → UniqueDiffOn ℝ S₀ →
      JetBound (n+1) (univ ×ˢ S₀) (uncurry γ) B →
      JetBound n (univ ×ˢ S₀) (uncurry v) B →
      ∀ j, Bounds n ((univ : Set ℝ³) ×ˢ S₀) (fun z ↦ coefficient L a γ v j z.2) (fun _ ↦ C) := by
  let I := innerSL ℝ (E := ℝ³)
  let C := (1/2:ℝ)*L*(‖I‖*(2:ℝ)^n*(‖Field.cross‖*(2:ℝ)^n*B*1)*B)
  refine ⟨a⁻¹*C,by dsimp [C]; positivity,?_⟩
  intro S₀ γ v hKC hKu hγ hv j
  let e : ℝ³ := EuclideanSpace.single j 1
  have he : ‖e‖ = 1 := EuclideanSpace.orthonormal_single.1 _
  have J : JetBound n ((univ : Set ℝ³) ×ˢ S₀) (fun _ ↦ e) 1 := by rw [← he]; exact JetBound.const e
  have H := rateModel_bounds hL n hKC hKu isOpen_univ (K := fun _ _ ↦ e) hγ hv
    (fun _ _ ↦ Bounds.ofJetBound J) contDiffOn_const
  have H' := H.congr (g := fun z ↦ momentRate L (γ · z.2) (v · z.2) j) (fun z hz ↦ by
    rw [rateModel_moment z e (curve_slice hγ.smooth hz.2) (curve_slice hv.smooth hz.2)]
    simp [e,EuclideanSpace.inner_single_right])
  exact ((H'.seedScale (uniqueDiffOn_univ.prod hKu) (-a⁻¹)).congr
    (fun _ _ ↦ rfl)).mono (fun _ _ ↦ by rw [abs_neg,abs_of_pos (inv_pos.mpr ha)])

theorem dipole_local_bounds {R : ℝ} (hR : 1 ≤ R) (n : ℕ) :
    ∃ C ≥ 0, ∀ {S₀ : Set Q}, Convex ℝ S₀ → UniqueDiffOn ℝ S₀ →
      ∀ j, Bounds n (ball 0 R ×ˢ S₀) (fun z ↦ dipole j z.1) (fun _ ↦ C) := by
  have h (j : Fin 3) := compose_compact_model (H := ℝ³ × Q)
    isOpen_univ (isCompact_closedBall (0:ℝ³) R) (subset_univ _)
    (potential_gradient_smooth (EuclideanSpace.single j 1)).contDiffOn n (hR.trans' zero_le_one)
  choose C hC h using h
  refine ⟨∑ j, C j,Finset.sum_nonneg (fun j _ ↦ hC j),?_⟩
  intro S₀ _hKC hKu j
  have hS := (isOpen_ball (x := (0:ℝ³)) (ε := R)).uniqueDiffOn.prod hKu
  have hX : JetBound n (ball (0:ℝ³) R ×ˢ S₀) (fun z ↦ z.1) R :=
    JetBound.linear (ContinuousLinearMap.fst ℝ ℝ³ Q) hS
      ((ContinuousLinearMap.norm_fst_le ℝ ℝ³ Q).trans hR) (fun _ hz ↦ (mem_ball_zero_iff.mp hz.1).le)
  exact Bounds.ofJetBound ((h j hS hX.mapsTo_ball hX).mono
    (Finset.single_le_sum (fun i _ ↦ hC i) (Finset.mem_univ _)))

theorem regular_smooth {ρ L : ℝ} {S₀ : Set Q} (hρ : 0 < ρ) (hL : 0 < L) (hKC : Convex ℝ S₀) (hKu : UniqueDiffOn ℝ S₀)
    {γ v : ℝ → Q → ℝ³} (hγ : ContDiffOn ℝ ∞ (uncurry γ) (univ ×ˢ S₀))
    (hv : ContDiffOn ℝ ∞ (uncurry v) (univ ×ˢ S₀)) :
    ContDiffOn ℝ ∞ (uncurry (regularV ρ L γ)) (univ ×ˢ S₀) ∧
    ContDiffOn ℝ ∞ (uncurry (regularP ρ L γ v)) (univ ×ˢ S₀) :=
  ⟨bsRegular_smooth hρ hL hKC hKu hγ,
    rateRegular_smooth hρ hL hKC hKu hγ hv⟩

theorem regular_local {ρ L R B a : ℝ} (hρ : 0 < ρ) (hL : 0 < L)
    (hR : 1 ≤ R) (hB : 0 ≤ B) (ha : 0 < a) (n : ℕ) :
    ∃ C ≥ 0, ∀ {S₀ : Set Q} {γ v : ℝ → Q → ℝ³}, Convex ℝ S₀ → UniqueDiffOn ℝ S₀ →
      JetBound (n+1) (univ ×ˢ S₀) (uncurry γ) B →
      JetBound n (univ ×ˢ S₀) (uncurry v) B →
      Bounds n (ball 0 R ×ˢ S₀) (uncurry (regularV ρ L γ)) (fun _ ↦ C) ∧
      Bounds n (ball 0 R ×ˢ S₀) (uncurry (regularP ρ L γ v)) (fun _ ↦ C) ∧
      Bounds n (ball 0 R ×ˢ S₀) (uncurry (regularR ρ L a γ v)) (fun _ ↦ C) := by
  obtain ⟨C₀,hC₀,hV⟩ := FarPhaseFamily.biotModel_regular_bounds (Q := Q) hL hρ hR hB n
  obtain ⟨C₁,hC₁,hP⟩ := rateModel_regular_bounds (Q := Q) hL hρ hR hB n
  obtain ⟨C₂,hC₂,hD⟩ := dipole_local_bounds (Q := Q) hR n
  obtain ⟨C₃,hC₃,hQ⟩ := coefficient_bounds (Q := Q) hL ha hB n
  let I := ContinuousLinearMap.mul ℝ ℝ
  let D := ‖I‖*(2:ℝ)^n*C₃*C₂
  have hD₀ : 0 ≤ D := by dsimp [D]; positivity
  refine ⟨C₀+C₁+3*D,by positivity,?_⟩
  intro S₀ γ v hKC hKu hγ hv
  let W := ball (0:ℝ³) R
  let S := W ×ˢ S₀
  have hS : UniqueDiffOn ℝ S := isOpen_ball.uniqueDiffOn.prod hKu
  have HV : Bounds n S (uncurry (regularV ρ L γ)) (fun _ ↦ C₀) :=
    (hV hKC hKu hγ).congr (fun _ _ ↦ rfl)
  have HP : Bounds n S (uncurry (regularP ρ L γ v)) (fun _ ↦ C₁) :=
    (hP hKC hKu hγ hv).congr (fun _ _ ↦ rfl)
  have one (j : Fin 3) : Bounds n S (fun z ↦ -(coefficient L a γ v j z.2 * dipole j z.1))
      (fun _ ↦ D) := by
    have H := (((hQ hKC hKu hγ hv j).seedRestrict isOpen_ball).bilinear I (hD hKC hKu j) hS).seedScale hS (-1)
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
    ∃ C ≥ 0, ∀ {S₀ : Set Q} {r : ℝ} {γ v : ℝ → Q → ℝ³}, Convex ℝ S₀ → UniqueDiffOn ℝ S₀ → 4*(B+ρ) < r →
      JetBound (n+1) (univ ×ˢ S₀) (uncurry γ) B →
      JetBound n (univ ×ˢ S₀) (uncurry v) B →
      (∀ t ∈ S₀, Periodic (γ · t) L) →
      let S : Set (ℝ³ × Q) := ((fun x : ℝ³ ↦ r⁻¹ • x) ⁻¹' scaledAnnulus) ×ˢ S₀
      Bounds n S (uncurry (regularV ρ L γ)) (fun _ ↦ C*(r^3)⁻¹) ∧
      Bounds n S (uncurry (regularP ρ L γ v)) (fun _ ↦ C*(r^2)⁻¹) ∧
      Bounds n S (uncurry (regularR ρ L a γ v)) (fun _ ↦ C*(r^3)⁻¹) := by
  obtain ⟨C₀,hC₀,hV⟩ := FarPhaseFamily.biotModel_tail_bounds (Q := Q) hL (by linarith : 1 ≤ B) n
  obtain ⟨C₁,hC₁,hP⟩ := rateModel_tail_bounds (Q := Q) hL (by linarith : 1 ≤ B) n shiftedKernel_smooth
    (uniform_shifted_jets B (by linarith) n (A := max (5/4) B) (by positivity))
  obtain ⟨C₂,hC₂,hR⟩ := rateModel_tail_bounds (Q := Q) hL (by linarith : 1 ≤ B) n scaledTail_smooth
    (uniform_tail_jets B (by linarith) n (A := max (5/4) B) (by positivity))
  refine ⟨C₀+C₁+C₂,by positivity,?_⟩
  intro S₀ r γ v hKC hKu hr hγ hv hp S
  have hr₀ : 0 < r := by linarith
  have hμ : |r⁻¹| ≤ 1 := by rw [abs_of_pos (inv_pos.mpr hr₀)]; exact inv_le_one_of_one_le₀ (by linarith)
  have hμ' : r⁻¹ ∈ Icc 0 ((4*B)⁻¹) := ⟨inv_nonneg.mpr hr₀.le,inv_anti₀ (by linarith) (by linarith)⟩
  let W := (fun x : ℝ³ ↦ r⁻¹ • x) ⁻¹' scaledAnnulus
  have hW : IsOpen W := scaledAnnulus_open.preimage
    ((continuous_const (y := r⁻¹)).smul continuous_id)
  have hS : UniqueDiffOn ℝ S := hW.uniqueDiffOn.prod hKu
  have hsep (z : ℝ³ × Q) (hz : z ∈ S) (s : ℝ) : ρ ≤ ‖z.1-γ s z.2‖ := by
    have H := norm_lower_of_scaledAnnulus hr₀ hz.1
    have J := curve_value_bound hγ s hz.2
    have E := norm_sub_norm_le z.1 (γ s z.2)
    linarith
  have htail (z : ℝ³ × Q) (hz : z ∈ S) (s : ℝ) (_hs : s ∈ Icc 0 L) :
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
  have HV := ((FarPhaseFamily.Bounds.rescaleFamily hKu hμ scaledAnnulus_open (hV hKC hKu hμ' hγ)).seedScale hS (r^3)⁻¹).congr
    (g := uncurry (regularV ρ L γ)) (fun z hz ↦ by
      change bsRegular ρ L (γ · z.2) z.1 = _
      rw [bsRegular_eq hρ L _ _ (hsep z hz),
        bs_exterior hL hr₀ (curve_slice hγ.smooth hz.2) (hp z.2 hz.2) (htail z hz)]
      rfl)
  have HP := ((FarPhaseFamily.Bounds.rescaleFamily hKu hμ scaledAnnulus_open (hP hKC hKu hμ' hγ hv)).seedScale hS (r^2)⁻¹).congr
    (g := uncurry (regularP ρ L γ v)) (fun z hz ↦ by
      change rateRegular ρ L (γ · z.2) (v · z.2) z.1 = _
      rw [rateRegular_eq hρ L _ _ _ (hsep z hz)]
      exact rateModel_shifted hr₀ z)
  have HR := ((FarPhaseFamily.Bounds.rescaleFamily hKu hμ scaledAnnulus_open (hR hKC hKu hμ' hγ hv)).seedScale hS (r^3)⁻¹).congr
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

theorem family_local_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S₀ : Set Q} {n : ℕ} {W : Set ℝ³} (hW : IsOpen W)
    {f : ℝ³ × Q → E} {B : ℝ} (h : Bounds n (W ×ˢ S₀) f (fun _ ↦ B))
    {x : ℝ³} (hx : x ∈ W) {t : Q} (ht : t ∈ S₀) {k : ℕ} (hk : k ≤ n) :
    ‖iteratedFDerivWithin ℝ k f (((univ : Set ℝ³) ×ˢ S₀)) (x,t)‖ ≤ B := by
  have E : W ×ˢ S₀ =ᶠ[𝓝 (x,t)] ((univ : Set ℝ³) ×ˢ S₀) := by
    filter_upwards [continuous_fst.continuousAt (hW.mem_nhds hx)] with p hp
    exact ⟨fun h ↦ ⟨mem_univ _,h.2⟩,fun h ↦ ⟨hp,h.2⟩⟩
  rw [← iteratedFDerivWithin_congr_set E k]
  exact h.bound k hk _ ⟨hx,ht⟩

theorem family_weighted_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S₀ : Set Q} {n d : ℕ} {f : ℝ³ × Q → E} {B R : ℝ}
    (hB : 0 ≤ B) (hR : 1 ≤ R)
    (hnear : ∀ k ≤ n, ∀ x : ℝ³, ‖x‖ ≤ R → ∀ t ∈ S₀,
      ‖iteratedFDerivWithin ℝ k f (((univ : Set ℝ³) ×ˢ S₀)) (x,t)‖ ≤ B)
    (hfar : ∀ k ≤ n, ∀ x : ℝ³, R < ‖x‖ → ∀ t ∈ S₀,
      ‖iteratedFDerivWithin ℝ k f (((univ : Set ℝ³) ×ˢ S₀)) (x,t)‖ ≤ B*(‖x‖^d)⁻¹) :
    ∀ k ≤ n, ∀ x : ℝ³, ∀ t ∈ S₀,
      ‖iteratedFDerivWithin ℝ k f (((univ : Set ℝ³) ×ˢ S₀)) (x,t)‖ ≤ (2*R)^d*B*(√(1+‖x‖^2)^d)⁻¹ := by
  intro k hk x t ht
  have hs : 0 < √(1+‖x‖^2) := Real.sqrt_pos.2 (by positivity)
  have he : (√(1+‖x‖^2))^2 = 1+‖x‖^2 := Real.sq_sqrt (by positivity)
  rw [← div_eq_mul_inv,le_div_iff₀ (pow_pos hs _)]
  by_cases hx : ‖x‖ ≤ R
  · have H : √(1+‖x‖^2) ≤ 2*R := by
      nlinarith [sq_nonneg ‖x‖,sq_nonneg (R-1),mul_nonneg (sub_nonneg.mpr hx) (show 0 ≤ R+‖x‖ by positivity)]
    exact (mul_le_mul (hnear k hk x hx t ht) (pow_le_pow_left₀ hs.le H d)
      (by positivity) hB).trans_eq (mul_comm _ _)
  · have hx' : R < ‖x‖ := lt_of_not_ge hx
    have hr : 1 ≤ ‖x‖ := hR.trans hx'.le
    have H : √(1+‖x‖^2) ≤ 2*‖x‖ := by nlinarith [sq_nonneg (‖x‖-1)]
    calc
      _ ≤ (B*(‖x‖^d)⁻¹)*(2*‖x‖)^d :=
        mul_le_mul (hfar k hk x hx' t ht) (pow_le_pow_left₀ hs.le H d) (by positivity) (by positivity)
      _ = 2^d*B := by
        rw [mul_pow]
        have hn : ‖x‖ ≠ 0 := by linarith
        field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) (by linarith) _) hB

theorem regular_weighted {ρ L B a : ℝ} (hρ : 0 < ρ) (hL : 0 < L)
    (hB : 2 ≤ B) (ha : 0 < a) (n : ℕ)
    (hη : ∀ (x : ℝ³), 4 < ‖x‖ → ∀ j : Fin 3, dipole j x = -a*(inverseSquare x) j) :
    ∃ C ≥ 0, ∀ {S₀ : Set Q} {γ v : ℝ → Q → ℝ³}, Convex ℝ S₀ → UniqueDiffOn ℝ S₀ →
      JetBound (n+1) (univ ×ˢ S₀) (uncurry γ) B →
      JetBound n (univ ×ˢ S₀) (uncurry v) B →
      (∀ t ∈ S₀, Periodic (γ · t) L) →
      Bounds n (univ ×ˢ S₀) (uncurry (regularV ρ L γ)) (fun z ↦ C*Wave.weight z.1) ∧
      Bounds n (univ ×ˢ S₀) (uncurry (regularP ρ L γ v)) (fun z ↦ C*FarSource.quadraticWeight z.1) ∧
      Bounds n (univ ×ˢ S₀) (uncurry (regularR ρ L a γ v)) (fun z ↦ C*Wave.weight z.1) := by
  let R := 4*(B+ρ)
  have hR : 1 ≤ R := by dsimp [R]; linarith
  obtain ⟨C₀,hC₀,h₀⟩ := regular_local (Q := Q) (B := B) hρ hL (by linarith : 1 ≤ R+1) (by linarith) ha n
  obtain ⟨C₁,hC₁,h₁⟩ := regular_far (Q := Q) hρ hL hB ha n hη
  let D := max C₀ C₁
  have hD : 0 ≤ D := hC₀.trans (le_max_left _ _)
  let C := (2*R)^3*D
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hC₂ : (2*R)^2*D ≤ C := by
    dsimp [C]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith) (by norm_num)) hD
  refine ⟨C,hC,?_⟩
  intro S₀ γ v hKC hKu hγ hv hp
  have ⟨hVs,hPs⟩ := regular_smooth hρ hL hKC hKu hγ.smooth hv.smooth
  obtain ⟨_,_,hq⟩ := coefficient_bounds (Q := Q) hL ha (by linarith : 0 ≤ B) n
  have hRs : ContDiffOn ℝ ∞ (uncurry (regularR ρ L a γ v)) (univ ×ˢ S₀) := by
    change ContDiffOn ℝ ∞ (fun z : ℝ³ × Q ↦ regularP ρ L γ v z.1 z.2 -
      ∑ j, coefficient L a γ v j z.2 * dipole j z.1) (univ ×ˢ S₀)
    apply hPs.sub
    exact ContDiffOn.sum (fun j _ ↦ (hq hKC hKu hγ hv j).smooth.mul
      ((potential_gradient_smooth (EuclideanSpace.single j 1)).comp contDiff_fst).contDiffOn)
  let W := ball (0:ℝ³) (R+1)
  have hW : IsOpen W := isOpen_ball
  have hm (x : ℝ³) (hx : ‖x‖ ≤ R) : x ∈ W := mem_ball_zero_iff.mpr (by linarith)
  have hW' (r : ℝ) : IsOpen ((fun x : ℝ³ ↦ r⁻¹ • x) ⁻¹' scaledAnnulus) :=
    scaledAnnulus_open.preimage ((continuous_const (y := r⁻¹)).smul continuous_id)
  obtain ⟨NV,NP,NR⟩ := h₀ hKC hKu hγ hv
  have far (x : ℝ³) (hx : R < ‖x‖) := h₁ hKC hKu hx hγ hv hp
  have hm' (x : ℝ³) (hx : R < ‖x‖) : ‖x‖⁻¹ • x ∈ scaledAnnulus :=
    point_in_scaledAnnulus (by linarith)
  have hloc {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      {f : ℝ³ × Q → E} {d : ℕ}
      (hN : Bounds n (W ×ˢ S₀) f (fun _ ↦ C₀))
      (hF : ∀ x : ℝ³, R < ‖x‖ →
        Bounds n (((fun y : ℝ³ ↦ ‖x‖⁻¹ • y) ⁻¹' scaledAnnulus) ×ˢ S₀)
          f (fun _ ↦ C₁*(‖x‖^d)⁻¹)) :
      ∀ k ≤ n, ∀ x, ∀ t ∈ S₀,
        ‖iteratedFDerivWithin ℝ k f (univ ×ˢ S₀) (x,t)‖ ≤ (2*R)^d*D*(√(1+‖x‖^2)^d)⁻¹ := by
    apply family_weighted_bound hD hR
    · exact fun k hk x hx t ht ↦ family_local_bound hW
        (hN.mono (fun _ _ ↦ le_max_left _ _)) (hm x hx) ht hk
    · exact fun k hk x hx t ht ↦ family_local_bound (hW' ‖x‖)
        ((hF x hx).mono (fun _ _ ↦ mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)))
        (hm' x hx) ht hk
  refine ⟨⟨hVs,fun k hk z hz ↦ hloc (E := ℝ³) (f := uncurry (regularV ρ L γ)) (d := 3) NV (fun x hx ↦ (far x hx).1) k hk z.1 z.2 hz.2⟩,
    ⟨hPs,?_⟩,⟨hRs,?_⟩⟩
  · intro k hk x hx
    have H := hloc (d := 2) NP (fun x hx ↦ (far x hx).2.1) k hk x.1 x.2 hx.2
    rw [Real.sq_sqrt (by positivity : 0 ≤ 1+‖x.1‖^2)] at H
    exact H.trans (mul_le_mul_of_nonneg_right hC₂ (by positivity))
  · exact fun k hk x hx ↦ hloc (d := 3) NR (fun x hx ↦ (far x hx).2.2) k hk x.1 x.2 hx.2

end GPFilament.SeedFamily

end
