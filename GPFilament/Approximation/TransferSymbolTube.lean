/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.TransferSymbolLocal
public import GPFilament.Phase.Geometry

/-! # Forward jets and the inverse of the normal chart derivative -/

@[expose] public noncomputable section

open Set Metric Function ContinuousLinearMap
open scoped ContDiff InnerProductSpace

namespace GPFilament.TransferSymbol

open PhaseKernel

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "TubeFiber" => ℝ × ℝ²

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

def tubeDomain (d : ℝ) : Set TubeFiber := (univ : Set ℝ) ×ˢ ball 0 d

def tubeMap (γ e₁ e₂ : ℝ → P → ℝ³) (q : TubeFiber × P) : ℝ³ :=
  tubePoint (γ · q.2) (e₁ · q.2) (e₂ · q.2) q.1.1 q.1.2

theorem tubeMap_jet (N : ℕ) (M : ℕ → ℝ) {d : ℝ} (hd : d ≤ 1) :
    ∃ B ≥ 0, ∀ {L m : ℝ} {K : Set P} {lam : P → ℝ} {γ e₁ e₂ : ℝ → P → ℝ³},
      UniqueDiffOn ℝ K → IsTubeFamily L N M m K lam γ e₁ e₂ →
      JetBound N (tubeDomain d ×ˢ K) (tubeMap γ e₁ e₂) B := by
  obtain ⟨C,hC,h⟩ := boundedFamily_jetBound (H := P) (E := ℝ³) N M
  let smul : ℝ →L[ℝ] ℝ³ →L[ℝ] ℝ³ := lsmul ℝ ℝ
  let B := C + ‖smul‖ * (2:ℝ)^N * 1 * C + ‖smul‖ * (2:ℝ)^N * 1 * C
  refine ⟨B,by dsimp only [B]; positivity,?_⟩
  intro L m K lam γ e₁ e₂ hK hf
  let S := tubeDomain d ×ˢ K
  have hU : IsOpen (tubeDomain d) := isOpen_univ.prod isOpen_ball
  have hS : UniqueDiffOn ℝ S := hU.uniqueDiffOn.prod hK
  let A : TubeFiber × P →L[ℝ] ℝ × P :=
    ((fst ℝ ℝ ℝ²).comp (fst ℝ TubeFiber P)).prod (snd ℝ TubeFiber P)
  have hA : ‖A‖ ≤ 1 := by
    apply opNorm_le_bound _ zero_le_one
    intro w
    change ‖(w.1.1,w.2)‖ ≤ 1 * ‖w‖
    simp only [Prod.norm_def,one_mul]
    exact max_le_max (le_max_left _ _) le_rfl
  have hLift {g : ℝ → P → ℝ³} (hg : IsBoundedFamily N M K g) :
      JetBound N S (fun q : TubeFiber × P ↦ g q.1.1 q.2) C :=
    (h hg).affine A.toContinuousAffineMap (uniqueDiffOn_univ.prod hK) hS
      (fun q hq ↦ ⟨mem_univ _,hq.2⟩) hA
  have hCoord (i : Fin 2) : JetBound N S (fun q : TubeFiber × P ↦ q.1.2 i) 1 := by
    let l := (EuclideanSpace.proj i : ℝ² →L[ℝ] ℝ).comp
      ((snd ℝ ℝ ℝ²).comp (fst ℝ TubeFiber P))
    have hl : ‖l‖ ≤ 1 := by
      apply opNorm_le_bound _ zero_le_one
      intro q
      change ‖q.1.2 i‖ ≤ 1 * ‖q‖
      rw [one_mul]
      exact (PiLp.norm_apply_le q.1.2 i).trans ((norm_snd_le q.1).trans (norm_fst_le q))
    exact JetBound.linear l hS hl (fun q hq ↦ (PiLp.norm_apply_le q.1.2 i).trans
      ((by simpa only [mem_ball,dist_zero_right] using hq.1.2 : ‖q.1.2‖ < d).le.trans hd))
  have h₁ := (hCoord 0).bilinear smul (hLift hf.fst) hS
  have h₂ := (hCoord 1).bilinear smul (hLift hf.snd) hS
  exact (((hLift hf.curve).add h₁ hS).add h₂ hS).congr (fun _ _ ↦ rfl)

private theorem fiberDeriv_tubeMap {N : ℕ} {M : ℕ → ℝ} {L m d : ℝ} {K : Set P} {lam : P → ℝ}
    {γ e₁ e₂ : ℝ → P → ℝ³} (hf : IsTubeFamily L N M m K lam γ e₁ e₂) (hd : d ≤ 1)
    (hK : UniqueDiffOn ℝ K) {q : TubeFiber × P} (hq : q ∈ tubeDomain d ×ˢ K) :
    fiberDeriv (tubeMap γ e₁ e₂) (tubeDomain d) K q =
      tubeLinear (deriv (γ · q.2) q.1.1 + q.1.2 0 • deriv (e₁ · q.2) q.1.1 +
        q.1.2 1 • deriv (e₂ · q.2) q.1.1) (e₁ q.1.1 q.2) (e₂ q.1.1 q.2) := by
  obtain ⟨_,_,h⟩ := tubeMap_jet (P := P) N M hd
  have hG := ((h hK hf).smooth.differentiableOn (by simp) q hq).hasFDerivWithinAt
  have hmap : MapsTo (fun w : TubeFiber ↦ (w,q.2)) (tubeDomain d) (tubeDomain d ×ˢ K) :=
    fun w hw ↦ ⟨hw,hq.2⟩
  have hdG := hG.comp q.1 (hasFDerivAt_prodMk_left q.1 q.2).hasFDerivWithinAt hmap
  have hfiber := (hf.framed q.2 hq.2).hasFDerivAt_tubePoint q.1.1 q.1.2
  have hu : UniqueDiffWithinAt ℝ (tubeDomain d) q.1 :=
    (isOpen_univ.prod isOpen_ball).uniqueDiffWithinAt hq.1
  exact (hdG.fderivWithin hu).symm.trans (hfiber.hasFDerivWithinAt.fderivWithin hu)

private theorem axis_deriv_lower {lam m : ℝ} {c e₁ e₂ : ℝ → ℝ³} (h : IsFramedCurve lam c e₁ e₂)
    (hm : 0 < m) (hm' : m ≤ lam) (s : ℝ) (w : TubeFiber) :
    ‖w‖ ≤ max 1 m⁻¹ * ‖tubeLinear (deriv c s) (e₁ s) (e₂ s) w‖ := by
  let V := tubeLinear (deriv c s) (e₁ s) (e₂ s) w
  let τ := framedTangent lam c s
  let Z := w.2 0 • e₁ s + w.2 1 • e₂ s
  have hV : V = (w.1*lam) • τ + Z := by
    simp only [V,Z,tubeLinear_apply,← add_assoc,← h.tangentB s,τ,smul_smul]
  have hZ : ‖Z‖ = ‖w.2‖ := h.normal_norm s w.2
  have horth : ⟪Z, τ⟫_ℝ = 0 := (h.normal_coeffs s w.2).1
  have horth' : ⟪(w.1*lam) • τ, Z⟫_ℝ = 0 := by
    rw [real_inner_smul_left,real_inner_comm,horth,mul_zero]
  have hsq : ‖V‖^2 = (w.1*lam)^2 + ‖w.2‖^2 := by
    rw [hV,norm_add_sq_real,horth',norm_smul,hZ,show ‖τ‖ = 1 from h.norm_tangent s,
      Real.norm_eq_abs,mul_one,sq_abs]
    ring
  have h₁ : |w.1*lam| ≤ ‖V‖ :=
    nonneg_le_nonneg_of_sq_le_sq (norm_nonneg _) (by
      rw [← pow_two,← pow_two,sq_abs,hsq]
      exact le_add_of_nonneg_right (sq_nonneg _))
  have h₂ : ‖w.2‖ ≤ ‖V‖ :=
    nonneg_le_nonneg_of_sq_le_sq (norm_nonneg _) (by
      rw [← pow_two,← pow_two,hsq]
      exact le_add_of_nonneg_left (sq_nonneg _))
  rw [Prod.norm_def]
  apply max_le
  · rw [abs_mul,abs_of_pos h.pos] at h₁
    have H : ‖w.1‖ ≤ m⁻¹ * ‖V‖ := by
      rw [Real.norm_eq_abs,mul_comm m⁻¹,← div_eq_mul_inv,le_div_iff₀ hm]
      exact (mul_le_mul_of_nonneg_left hm' (abs_nonneg _)).trans h₁
    exact H.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
  · exact h₂.trans (le_mul_of_one_le_left (norm_nonneg _) (le_max_left _ _))

/-- A radius and inverse derivative bound depending only on the speed lower bound
and the first derivatives of the normal frame. -/
theorem tube_deriv_invertible {L m : ℝ} (hL : 0 < L) (hm : 0 < m) (M : ℕ → ℝ) :
    ∃ d > 0, d ≤ 1 ∧ ∃ D : ℝ, ∀ {N : ℕ} {K : Set P} {lam : P → ℝ} {γ e₁ e₂ : ℝ → P → ℝ³},
      1 ≤ N → UniqueDiffOn ℝ K → IsTubeFamily L N M m K lam γ e₁ e₂ →
      ∀ q ∈ tubeDomain d ×ˢ K, ∃ e : TubeFiber ≃L[ℝ] ℝ³,
        fiberDeriv (tubeMap γ e₁ e₂) (tubeDomain d) K q = (e : TubeFiber →L[ℝ] ℝ³) ∧
          ‖(e.symm : ℝ³ →L[ℝ] TubeFiber)‖ ≤ D := by
  let C := max 1 m⁻¹
  have hC : 0 < C := zero_lt_one.trans_le (le_max_left _ _)
  let A := |M 1|
  have hA : 0 ≤ A := abs_nonneg _
  let d := min 1 (4*C*(1+A))⁻¹
  have hd : 0 < d := lt_min zero_lt_one (inv_pos.mpr (by positivity))
  have hd₁ : d ≤ 1 := min_le_left _ _
  have hsmall : C*(2*d*A) ≤ 1/2 := calc
    _ ≤ C*(2*(4*C*(1+A))⁻¹*(1+A)) := by
      apply mul_le_mul_of_nonneg_left _ hC.le
      exact mul_le_mul (mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num))
        (le_add_of_nonneg_left zero_le_one) hA (by positivity)
    _ = _ := by field_simp; norm_num
  refine ⟨d,hd,hd₁,2*C,?_⟩
  intro N K lam γ e₁ e₂ hN hK hf q hq
  let c := (γ · q.2)
  let a := (e₁ · q.2)
  let b := (e₂ · q.2)
  let s := q.1.1
  let z := q.1.2
  let Z₀ := tubeLinear (deriv c s) (a s) (b s)
  let Z := tubeLinear (deriv c s + z 0 • deriv a s + z 1 • deriv b s) (a s) (b s)
  have ha : ‖deriv a s‖ ≤ A :=
    (by simpa only [iteratedDeriv_one] using (slice_bound hK hf.fst hq.2 hN s) :
      ‖deriv a s‖ ≤ M 1).trans (le_abs_self _)
  have hb : ‖deriv b s‖ ≤ A :=
    (by simpa only [iteratedDeriv_one] using (slice_bound hK hf.snd hq.2 hN s) :
      ‖deriv b s‖ ≤ M 1).trans (le_abs_self _)
  have hz : ‖z‖ ≤ d := (by simpa only [mem_ball,dist_zero_right] using hq.1.2 : ‖z‖ < d).le
  have hpert (w : TubeFiber) : ‖Z₀ w - Z w‖ ≤ (2*d*A)*‖w‖ := by
    have he : Z₀ w - Z w = -(w.1 • (z 0 • deriv a s + z 1 • deriv b s)) := by
      simp only [Z,Z₀,tubeLinear_apply,smul_add]
      abel
    rw [he,norm_neg,norm_smul]
    have hn (i : Fin 2) : ‖z i‖ ≤ d := (PiLp.norm_apply_le z i).trans hz
    calc
      _ ≤ ‖w.1‖ * (‖z 0‖ * ‖deriv a s‖ + ‖z 1‖ * ‖deriv b s‖) :=
        mul_le_mul_of_nonneg_left (by simpa only [norm_smul] using
          (norm_add_le (z 0 • deriv a s) (z 1 • deriv b s))) (norm_nonneg _)
      _ ≤ ‖w‖ * (d*A + d*A) := mul_le_mul (norm_fst_le w)
        (add_le_add (mul_le_mul (hn 0) ha (norm_nonneg _) hd.le)
          (mul_le_mul (hn 1) hb (norm_nonneg _) hd.le)) (by positivity) (norm_nonneg _)
      _ = _ := by ring
  have hlow (w : TubeFiber) : ‖w‖ ≤ (2*C)*‖Z w‖ := by
    have h₁ := axis_deriv_lower (hf.framed q.2 hq.2) hm (chord_speed_lower hL hf hq.2 s) s w
    have h₂ : ‖Z₀ w‖ ≤ ‖Z w‖ + ‖Z₀ w - Z w‖ := calc
      _ = ‖(Z₀ w - Z w) + Z w‖ := by rw [sub_add_cancel]
      _ ≤ _ := (norm_add_le _ _).trans_eq (add_comm _ _)
    have h₃ : C * ‖Z₀ w - Z w‖ ≤ (1/2)*‖w‖ := calc
      _ ≤ C*((2*d*A)*‖w‖) := mul_le_mul_of_nonneg_left (hpert w) hC.le
      _ = (C*(2*d*A))*‖w‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hsmall (norm_nonneg _)
    change ‖w‖ ≤ C*‖Z₀ w‖ at h₁
    have h₄ := mul_le_mul_of_nonneg_left h₂ hC.le
    rw [mul_add] at h₄
    linarith
  have hinj : Injective Z := (injective_iff_map_eq_zero Z).mpr fun w hw ↦ norm_eq_zero.mp
    (le_antisymm (by simpa only [hw,norm_zero,mul_zero] using hlow w) (norm_nonneg _))
  have hsurj : Surjective Z :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := Z.toLinearMap)
      (by simp [Module.finrank_prod])).mp hinj
  let e := (LinearEquiv.ofBijective Z.toLinearMap ⟨hinj,hsurj⟩).toContinuousLinearEquiv
  refine ⟨e,fiberDeriv_tubeMap hf hd₁ hK hq,?_⟩
  apply opNorm_le_bound _ (by positivity)
  intro w
  change ‖e.symm w‖ ≤ (2*C)*‖w‖
  simpa only [show ∀ x, Z x = e x from fun _ ↦ rfl,e.apply_symm_apply] using hlow (e.symm w)

end GPFilament.TransferSymbol

end
