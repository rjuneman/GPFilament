/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.TerminalTubePullback
import GPFilament.Approximation.FarSourceDerivatives
import GPFilament.Approximation.ChartForcingGradient
import GPFilament.Approximation.ModulationTime

/-! # Fast-time jets of the outer factors evaluated on the tube -/

@[expose] public noncomputable section

open Set Metric Function
open scoped ContDiff

namespace GPFilament.TerminalTube

open PhaseKernel ProfileUpdate TransferSymbol ContinuousLinearMap

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "Q" => (ℝ × ℝ) × ℝ²
local notation "W" => ℝ³ × ℝ
local notation "Slab" T => Set.prod (univ : Set ℝ³) (Icc (0 : ℝ) T)

set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 512

theorem outer_phase_jets {T T' c ε d B A : ℝ} (hT : 0 < T) (hT' : 0 < T') (hc : 0 < c)
    (hcT : c * T' = T) (hε : 0 ≤ ε) (hB : 1 ≤ B) (hA : 0 ≤ A)
    {F : Q → W} {α : W → ℝ}
    (hF : ContDiffOn ℝ ∞ F (uSet (Icc 0 T') ×ˢ ball (0 : ℝ²) d))
    (hm : MapsTo F (uSet (Icc 0 T') ×ˢ ball (0 : ℝ²) d) (Slab T'))
    (hFb : ∀ i, 1 ≤ i → i ≤ 5 → ∀ p ∈ uSet (Icc 0 T') ×ˢ ball (0 : ℝ²) d,
      ‖iteratedFDerivWithin ℝ i F (uSet (Icc 0 T') ×ˢ ball (0 : ℝ²) d) p‖ ≤ B ^ i)
    (hα : ContDiffOn ℝ ∞ α (Slab T'))
    (hαb : ∀ i, 1 ≤ i → i ≤ 5 → ∀ p ∈ Slab T',
      ‖iteratedFDerivWithin ℝ i α (Slab T') p‖ ≤ A)
    {t s : ℝ} (ht : t ∈ Icc 0 T) {y : ℝ²} (hy : ε • y ∈ ball (0 : ℝ²) d)
    {i k q : ℕ} (hj : 1 ≤ i + k + q) (hjn : i + k + q ≤ 5) :
    ‖tubeJet T (fun s y t ↦ α (F ((s,t/c),ε • y))) i k q s y t‖ ≤
      c⁻¹ ^ q * ε ^ i * (120 * B ^ 5 * A) := by
  let f (p : ℝ × ℝ) (z : ℝ²) := α (F (p,z))
  have hf : ContDiffOn ℝ ∞ (uncurry f) (uSet (Icc 0 T') ×ˢ ball 0 d) := hα.comp hF hm
  let j := q+k+i
  have hj₁ : 1 ≤ j := by dsimp [j]; omega
  have hj₅ : j ≤ 5 := by dsimp [j]; omega
  have hp : ((s,t/c), ε • y) ∈ uSet (Icc 0 T') ×ˢ ball (0 : ℝ²) d :=
    ⟨⟨mem_univ _,ModulationTime.div_mem hc hcT ht⟩,hy⟩
  have H := centered_comp_bound hT' (zero_le_one.trans hB) hF hm hα hA hαb hFb hj₁ hj₅ hp
  have hfac : (j.factorial : ℝ) ≤ 120 := by
    exact_mod_cast (show j.factorial ≤ 120 from (Nat.factorial_le hj₅).trans (by decide))
  have hpow : B ^ j ≤ B ^ 5 := pow_le_pow_right₀ hB hj₅
  have hα₀ : ‖iteratedFDerivWithin ℝ j (uncurry f) (uSet (Icc 0 T') ×ˢ ball 0 d)
      ((s,t/c),ε • y)‖ ≤ 120 * B ^ 5 * A := by
    exact H.trans ((mul_le_mul (mul_le_mul_of_nonneg_right hfac hA) hpow
      (pow_nonneg (zero_le_one.trans hB) _) (by positivity)).trans_eq (by ring))
  exact (dilated_tubeJet_bound hT hT' hc hcT hε ht isOpen_ball hf hy i k q).trans
    ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hα₀ (pow_nonneg hε _))
      (pow_nonneg (inv_nonneg.mpr hc.le) _)).trans_eq (by ring))

private theorem composite_jet {T d B A : ℝ} {n : ℕ} {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Q → W} {f : W → E} (hT : 0 < T) (hB : 1 ≤ B)
    (hF : ContDiffOn ℝ ∞ F (uSet (Icc 0 T) ×ˢ ball (0 : ℝ²) d))
    (hm : MapsTo F (uSet (Icc 0 T) ×ˢ ball (0 : ℝ²) d) (Slab T))
    (hFb : ∀ i, 1 ≤ i → i ≤ n → ∀ p ∈ uSet (Icc 0 T) ×ˢ ball (0 : ℝ²) d,
      ‖iteratedFDerivWithin ℝ i F (uSet (Icc 0 T) ×ˢ ball (0 : ℝ²) d) p‖ ≤ B ^ i)
    (hf : JetBound n (Slab T) f A) :
    JetBound n (uSet (Icc 0 T) ×ˢ ball (0 : ℝ²) d) (f ∘ F) (n.factorial * B ^ n * A) := by
  have hA := hf.nonneg
  have hB₀ := zero_le_one.trans hB
  have hS : UniqueDiffOn ℝ (uSet (Icc 0 T) ×ˢ ball (0 : ℝ²) d) :=
    (uniqueDiffOn_univ.prod (uniqueDiffOn_Icc hT)).prod
    (show IsOpen (ball (0 : ℝ²) d) from isOpen_ball).uniqueDiffOn
  have hW : UniqueDiffOn ℝ (Slab T) := uniqueDiffOn_univ.prod (uniqueDiffOn_Icc hT)
  refine ⟨by positivity, hf.smooth.comp hF hm, ?_⟩
  intro i hi p hp
  refine (norm_iteratedFDerivWithin_comp_le hf.smooth hF (by simp : (i : ℕ∞ω) ≤ ∞)
    hW hS hm hp (fun j hj ↦ hf.bound j (hj.trans hi) _ (hm hp))
    (fun j hj hj' ↦ hFb j hj (hj'.trans hi) p hp)).trans ?_
  have hn : (i.factorial : ℝ) ≤ n.factorial := by exact_mod_cast Nat.factorial_le hi
  have hp := pow_le_pow_right₀ hB hi
  calc
    _ ≤ n.factorial * A * B ^ n := by gcongr
    _ = _ := by ring

/-- The tube rate, before the time change, uses one fast rate of the amplitude
and one physical velocity of the point. -/
theorem fast_amplitude_jets {T d c B V A D : ℝ} {n : ℕ}
    {γ e₁ e₂ : ℝ → ℝ → ℝ³} {β : ℝ³ → ℝ → ℝ} (hT : 0 < T) (hc : 0 < c) (hB : 1 ≤ B)
    (hF : ContDiffOn ℝ ∞ (spacetimeTube γ e₁ e₂) (uSet (Icc 0 T) ×ˢ ball (0 : ℝ²) d))
    (hFb : ∀ i, 1 ≤ i → i ≤ n + 1 → ∀ p ∈ uSet (Icc 0 T) ×ˢ ball (0 : ℝ²) d,
      ‖iteratedFDerivWithin ℝ i (spacetimeTube γ e₁ e₂)
        (uSet (Icc 0 T) ×ˢ ball (0 : ℝ²) d) p‖ ≤ B ^ i)
    (hv : JetBound n (tubeDomain d ×ˢ Icc 0 T)
      (fun p ↦ c⁻¹ • fderivWithin ℝ (tubeMap γ e₁ e₂) (tubeDomain d ×ˢ Icc 0 T) p (0,1)) V)
    (hβ : JetBound (n + 1) (Slab T) (uncurry β) A)
    (hβt : JetBound n (Slab T) (uncurry (slabRate T β)) D) :
    let S := uSet (Icc 0 T) ×ˢ ball (0 : ℝ²) d
    let f (p : ℝ × ℝ) (z : ℝ²) := uncurry β (spacetimeTube γ e₁ e₂ (p,z))
    JetBound (n+1) S (uncurry f) ((n+1).factorial * B^(n+1) * A) ∧
      JetBound n S (uncurry (timeOp T f))
        (n.factorial * B^n * D + ((2:ℝ)^n * (n.factorial * B^n * A) * (c * V))) := by
  intro S f
  let F := spacetimeTube γ e₁ e₂
  let X := tubeMap γ e₁ e₂
  let W₀ := tubeDomain d ×ˢ Icc 0 T
  have hKu := uniqueDiffOn_Icc hT
  have hS : UniqueDiffOn ℝ S := (uniqueDiffOn_univ.prod hKu).prod isOpen_ball.uniqueDiffOn
  have hW₀ : UniqueDiffOn ℝ W₀ := (isOpen_univ.prod isOpen_ball).uniqueDiffOn.prod hKu
  have hW : UniqueDiffOn ℝ (Slab T) := uniqueDiffOn_univ.prod hKu
  have hm : MapsTo F S (Slab T) := fun _ h ↦ ⟨mem_univ _,h.1.2⟩
  have hin : MapsTo rearrange S W₀ := fun _ h ↦ ⟨⟨h.1.1,h.2⟩,h.1.2⟩
  have hP := composite_jet hT hB hF hm hFb hβ
  have hC (i : ℕ) (hi : 1 ≤ i) (hi' : i ≤ n) := hFb i hi (by omega : i ≤ n+1)
  have hD := composite_jet hT hB hF hm hC hβt
  have hX : ContDiffOn ℝ ∞ X W₀ := by
    let L (p : (ℝ × ℝ²) × ℝ) : Q := ((p.1.1,p.2),p.1.2)
    have hL : ContDiff ℝ ∞ L := by unfold L; fun_prop
    exact (hF.fst.comp hL.contDiffOn (fun p hp ↦ ⟨⟨hp.1.1,hp.2⟩,hp.1.2⟩))
  let C := (compL ℝ ℝ³ W ℝ).flip (inl ℝ ℝ³ ℝ)
  have hC₀ : ‖C‖ ≤ 1 := by
    refine C.opNorm_le_bound zero_le_one (fun A ↦ ?_)
    change ‖A.comp (inl ℝ ℝ³ ℝ)‖ ≤ 1 * ‖A‖
    rw [one_mul]
    exact (A.opNorm_comp_le _).trans (mul_le_of_le_one_right (norm_nonneg _) (norm_inl_le_one ..))
  have hGrad := ((ChartForcing.derivative_jet hW hβ).clm C hW).mono
    (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hC₀ hβ.nonneg)
  have hGradP := composite_jet hT hB hF hm hC hGrad
  let vel (p : Q) := c⁻¹ • fderivWithin ℝ X W₀ (rearrange p) (0,1)
  have hVel : JetBound n S vel V :=
    hv.affine rearrange.toContinuousAffineMap hW₀ hS hin norm_rearrange
  have hcv : JetBound n S (fun p ↦ c • vel p) (c * V) := by
    let C₁ := c • ContinuousLinearMap.id ℝ ℝ³
    have hc₁ : ‖C₁‖ ≤ c := by
      change ‖c • ContinuousLinearMap.id ℝ ℝ³‖ ≤ c
      rw [norm_smul, Real.norm_of_nonneg hc.le]
      exact mul_le_of_le_one_right hc.le norm_id_le
    exact (hVel.clm C₁ hS).mono (mul_le_mul_of_nonneg_right hc₁ hVel.nonneg)
  let Aop := ContinuousLinearMap.apply ℝ ℝ (E' := ℝ³)
  have hAop := Aop.opNorm_le_bound₂ zero_le_one fun x B ↦ by
    simpa only [Aop, ContinuousLinearMap.apply_apply, one_mul, mul_comm] using B.le_opNorm x
  have hterm := (hcv.bilinear Aop hGradP hS).mono
    (D := (2:ℝ)^n * (n.factorial * B^n * A) * (c * V)) (by
      have hP₀ := hGradP.nonneg
      have hcv₀ := hcv.nonneg
      calc
        _ ≤ 1 * (2:ℝ)^n * (c * V) * (n.factorial * B^n * A) := by gcongr
        _ = _ := by ring)
  refine ⟨hP, (hD.add hterm hS).congr ?_⟩
  rintro ⟨⟨s,t⟩,z⟩ hp
  let q : Q := ((s,t),z)
  let p := rearrange q
  have hp₀ : p ∈ W₀ := hin hp
  have ht : t ∈ Icc 0 T := hp.1.2
  have hβD := ((hβ.smooth (F q) (hm hp)).differentiableWithinAt (by simp)).hasFDerivWithinAt
  have hXD := ((hX p hp₀).differentiableWithinAt (by simp)).hasFDerivWithinAt
  have hLine : HasDerivWithinAt (fun u : ℝ ↦ ((s,z),u)) (0,1) (Icc 0 T) t :=
    (hasDerivWithinAt_const _ _ _).prodMk (hasDerivWithinAt_id _ _)
  have hXtime := hXD.comp_hasDerivWithinAt_of_eq t hLine (fun _ hu ↦ ⟨hp₀.1,hu⟩) rfl
  have hQtime := hXtime.prodMk (hasDerivWithinAt_id t (Icc 0 T))
  have hEq : timeOp T f (s,t) z =
      fderivWithin ℝ (uncurry β) (Slab T) (F q) (fderivWithin ℝ X W₀ p (0,1),1) :=
    (hβD.comp_hasDerivWithinAt_of_eq t hQtime (fun _ hu ↦ ⟨mem_univ _,hu⟩) rfl).derivWithin (hKu _ ht)
  change timeOp T f (s,t) z = slabRate T β (F q).1 t +
    fderivWithin ℝ (uncurry β) (Slab T) (F q) (c • vel q,0)
  have hβRate : slabRate T β (F q).1 t =
      fderivWithin ℝ (uncurry β) (Slab T) (F q) (0,1) :=
    FarSource.rate_direction hT hβ.smooth (F q).1 ht
  rw [hEq,hβRate]
  have hvEq : c • vel q = fderivWithin ℝ X W₀ p (0,1) := by
    change c • (c⁻¹ • fderivWithin ℝ X W₀ p (0,1)) = _
    rw [smul_smul,mul_inv_cancel₀ hc.ne',one_smul]
  rw [hvEq]
  change fderivWithin ℝ (uncurry β) (Slab T) (F q) (fderivWithin ℝ X W₀ p (0,1),1) =
    fderivWithin ℝ (uncurry β) (Slab T) (F q) (0,1) +
    fderivWithin ℝ (uncurry β) (Slab T) (F q) (fderivWithin ℝ X W₀ p (0,1),0)
  rw [← map_add]
  congr 1
  exact Prod.ext (zero_add _) (add_zero _) |>.symm

end GPFilament.TerminalTube
