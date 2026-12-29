/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.SymplecticEnergyForms
import all GPFilament.Linear.LiftIdentities
import GPFilament.Linear.ProjectionsAuxiliary

/-! # The use of the two static lift estimates in the symplectic coefficient form -/

@[expose] public noncomputable section

open Set Function MeasureTheory
open scoped ContDiff InnerProductSpace Interval

namespace GPFilament.SymplecticEnergy

open Moving
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

theorem movingForm_linear {T c : ℝ} (hT : 0 < T)
    {V : ℝ³ → ℝ → ℂ} {Y : ℝ³ → ℝ → ℝ³} {θ : ℝ³ → ℝ → ℝ} (H : IsMovingData T V Y θ)
    {t : ℝ} (ht : t ∈ Icc 0 T) {h u v : ℝ³ → ℂ}
    (hh : IsSobolevSmooth h) (hu : FirstOrder u) (hv : FirstOrder v) (z : ℝ) :
    movingForm c (V · t) (Y · t) (θ · t) h (u+z • v) =
      movingForm c (V · t) (Y · t) (θ · t) h u + z*movingForm c (V · t) (Y · t) (θ · t) h v := by
  let A := movingOperator c (V · t) (Y · t) (θ · t) h
  have hv' : FirstOrder (z • v) := by
    have H := hv.const_mul (z:ℂ)
    exact H
  have hsum : FirstOrder (u+z • v) := hu.add hv'
  have eq {g : ℝ³ → ℂ} (hg : FirstOrder g) :=
    (operator_identity (c := c) hT H ht hh hg).2
  rw [(eq hsum).2,(eq hu).2,(eq hv).2]
  change (∫ x, ⟪A x,u x + z • v x⟫_ℝ) = (∫ x, ⟪A x,u x⟫_ℝ) + z * ∫ x, ⟪A x,v x⟫_ℝ
  simp_rw [inner_add_right,real_inner_smul_right]
  have hiu : Integrable (fun x ↦ ⟪A x,u x⟫_ℝ) := (eq hu).1
  have hiv : Integrable (fun x ↦ ⟪A x,v x⟫_ℝ) := (eq hv).1
  rw [integral_add hiu (hiv.const_mul z),integral_const_mul]

/-- The diagonal and mixed estimates used from the static lift theorem at one time. -/
def StaticBounds (B : FilamentData) (t : ℝ) (w : ℝ → ℝ) (C : ℝ) : Prop :=
  ∀ {a : ℝ → ℝ²}, ContDiff ℝ ∞ a → Periodic a B.L →
    let A : ℝ := √(B.coeffSq a)
    let A' : ℝ := √(B.coeffSq fun s ↦ B.ε • deriv a s)
    let 𝔟 := movingForm B.c (B.V · t) (B.Y · t) (B.θ · t)
    |𝔟 (B.lift t a) (B.lift t a) - B.longForm t (B.lift t a)| ≤ C * (B.c * A^2 + B.ε*A*A') ∧
      ∀ {u : ℝ³ → ℂ}, IsSobolevSmooth u →
        |𝔟 (B.lift t a) u - B.longPairing t (B.lift t a) u| ≤
          C*B.ε*(A+|Real.log B.ε| *A')*√(B.transverseEnergy t w u + B.farForm t u)

theorem coeffSq_signed {B : FilamentData} (hε : 0 < B.ε) (hL : 0 ≤ B.L) {a b : ℝ → ℝ²}
    (ha : Continuous a) (hb : Continuous b) {z : ℝ} (hz : |z| = 1) :
    B.coeffSq (a+z • b) ≤ 2*(B.coeffSq a+B.coeffSq b) := by
  have hp (s : ℝ) : ‖(a+z • b) s‖^2 ≤ 2*(‖a s‖^2+‖b s‖^2) := by
    change ‖a s+z • b s‖^2 ≤ _
    have H := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (a s) (z • b s)) 2
    rw [norm_smul,Real.norm_eq_abs,hz,one_mul] at H
    exact H.trans (by nlinarith only [sq_nonneg (‖a s‖-‖b s‖)])
  have hcont : Continuous (a+z • b) := ha.add (hb.const_smul z)
  have hc : Continuous (fun s ↦ 2*(‖a s‖^2+‖b s‖^2)) :=
    ((ha.norm.pow 2).add (hb.norm.pow 2)).const_mul _
  have H := coeffSq_mono hε.le hL hcont hc hp
  have hai : IntervalIntegrable (fun s ↦ ‖a s‖^2) volume 0 B.L := (ha.norm.pow 2).intervalIntegrable _ _
  have hbi : IntervalIntegrable (fun s ↦ ‖b s‖^2) volume 0 B.L := (hb.norm.pow 2).intervalIntegrable _ _
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add hai hbi] at H
  exact H.trans_eq (by unfold FilamentData.coeffSq; ring)

theorem static_form_control {w : ℝ → ℝ} {K : ℝ} {P : ℕ} {B : FilamentData}
    {μ : ℝ → ℝ² → ℝ → ℂ} {t : ℝ} (H : IsLiftBackground w K P B μ t)
    {m : ℝ} (hm : 0 < m) (hV : ∀ x, B.r₁ ≤ B.dist t x → m ≤ ‖B.V x t‖)
    {C N X : ℝ} (hC : 0 ≤ C) (hN : 1 ≤ N) (hX : 0 ≤ X)
    (hℓ : 1 ≤ |Real.log B.ε|) (hsmall : B.ε^2*|Real.log B.ε|^3 ≤ 1)
    (hStatic : StaticBounds B t w C)
    {a β : ℝ → ℝ²} (ha : ContDiff ℝ ∞ a) (hap : Periodic a B.L)
    (hβ : ContDiff ℝ ∞ β) (hβp : Periodic β B.L)
    {h u : ℝ³ → ℂ} (hh : IsSobolevSmooth h) (hu : IsSobolevSmooth u)
    (hdecomp : h = u+B.lift t β)
    (hca : B.c*(B.coeffSq a+B.coeffSq β) ≤ N*X)
    (had : B.coeffSq (fun s ↦ B.ε • deriv a s) +
      B.coeffSq (fun s ↦ B.ε • deriv β s) ≤ N*|Real.log B.ε| *X)
    (hU : B.transverseEnergy t w u+B.farForm t u ≤ X)
    (hS : B.longForm t h ≤ X)
    (hA : B.longForm t (B.lift t a) ≤ N*|Real.log B.ε|^2*X) :
    |movingForm B.c (B.V · t) (B.Y · t) (B.θ · t) (B.lift t a) h| ≤
      (N+5*C*N)*|Real.log B.ε| *X := by
  let ℓ := |Real.log B.ε|
  let Q := movingForm B.c (B.V · t) (B.Y · t) (B.θ · t)
  let E (f g : ℝ³ → ℂ) := Q f g - B.longPairing t f g
  let k := B.lift t a
  let l := B.lift t β
  let A := B.coeffSq a
  let A' := B.coeffSq (fun s ↦ B.ε • deriv a s)
  let D := B.coeffSq β
  let D' := B.coeffSq (fun s ↦ B.ε • deriv β s)
  let U := B.transverseEnergy t w u+B.farForm t u
  have Hs := H.toIsRateBackground.toIsStaticBackground
  obtain ⟨hL,hT,hε,_⟩ := H.toIsMovingTube.positive
  have ht := Hs.scales.2.2.2.2.2.2.2.2
  have hcoef (a : ℝ → ℝ²) : 0 ≤ B.coeffSq a :=
    Projections.coeffSq_nonneg hε.le hL.le a
  have hεc : B.ε^2 ≤ B.c := by
    unfold FilamentData.c
    exact le_mul_of_one_le_right (sq_nonneg _) hℓ
  have hc : 0 ≤ B.c := (sq_nonneg _).trans hεc
  have hk : IsSobolevSmooth k := slab_smooth_slice hT (lift_slab H.toIsMovingTube ha hap) ht
  have hl : IsSobolevSmooth l := slab_smooth_slice hT (lift_slab H.toIsMovingTube hβ hβp) ht
  have hElinear {f g q : ℝ³ → ℂ} (hf : IsSobolevSmooth f) (hg : IsSobolevSmooth g)
      (hq : IsSobolevSmooth q) (z : ℝ) : E f (g+z • q) = E f g+z*E f q := by
    unfold E Q
    rw [movingForm_linear hT Hs.data ht hf (firstOrder hg) (firstOrder hq) z,
      longPairing_linear Hs hm hV hf.1 hg.1 hq.1 z]
    ring
  have hEsymm (f g : ℝ³ → ℂ) : E f g = E g f := by
    dsimp [E,Q]
    rw [form_symm B.c _ _ _ f g,longPairing_symm B t f g]
  have hDiag (z : ℝ) (hz : |z| = 1) :
      |E (k+z • l) (k+z • l)| ≤ C*(4*B.c*(A+D)+2*(A'+D')) := by
    have hα : ContDiff ℝ ∞ (a+z • β) := ha.add (hβ.const_smul z)
    have hαp : Periodic (a+z • β) B.L := fun s ↦ by
      change a (s+B.L)+z • β (s+B.L) = a s+z • β s
      rw [hap s,hβp s]
    have hLift := slab_smooth_slice hT (lift_slab H.toIsMovingTube hα hαp) ht
    have H₀ := (hStatic hα hαp).1
    have h₀ := hcoef (a+z • β)
    have h₁ := hcoef (fun s ↦ B.ε • deriv (a+z • β) s)
    rw [Real.sq_sqrt h₀,← longPairing_self Hs hm hV hLift.1] at H₀
    change |E (B.lift t (a+z • β)) (B.lift t (a+z • β))| ≤ _ at H₀
    rw [lift_linear] at H₀
    have hAa := coeffSq_signed hε hL.le ha.continuous hβ.continuous hz
    have he : (fun s ↦ B.ε • deriv (a+z • β) s) =
        (fun s ↦ B.ε • deriv a s)+(z • (fun s ↦ B.ε • deriv β s)) := by
      funext s
      have hd := (((ha.differentiable (by simp) s).hasDerivAt).add
        ((hβ.differentiable (by simp) s).hasDerivAt.const_smul z)).deriv
      change deriv (a+z • β) s = _ at hd
      rw [hd]
      simp only [Pi.add_apply,Pi.smul_apply,smul_add,smul_smul]
      rw [mul_comm B.ε z]
    have ha' : Continuous (B.ε • deriv a) := (ha.deriv' (n := ∞)).continuous.const_smul _
    have hβ' : Continuous (B.ε • deriv β) := (hβ.deriv' (n := ∞)).continuous.const_smul _
    have hAd' : B.coeffSq ((fun s ↦ B.ε • deriv a s) + z • (fun s ↦ B.ε • deriv β s)) ≤ 2*(A'+D') :=
      coeffSq_signed hε hL.le ha' hβ' hz
    rw [he] at h₁ H₀
    refine H₀.trans (mul_le_mul_of_nonneg_left ((static_diag_scalar hεc h₀ h₁).trans ?_) hC)
    exact (add_le_add (mul_le_mul_of_nonneg_left hAa (by positivity)) hAd').trans_eq (by dsimp [A,D]; ring)
  have hLiftLin (z : ℝ) : IsSobolevSmooth (k+z • l) := by
    rw [← lift_linear B t a β z]
    exact slab_smooth_slice hT (lift_slab H.toIsMovingTube (ha.add (hβ.const_smul z))
      (fun s ↦ by change a (s+B.L)+z • β (s+B.L) = _; rw [hap s,hβp s])) ht
  have hPolar (z : ℝ) : E (k+z • l) (k+z • l) = E k k + 2*z*E k l + z^2*E l l := by
    rw [hElinear (hLiftLin z) hk hl, hEsymm _ k, hEsymm _ l, hElinear hk hk hl,
      hElinear hl hk hl, hEsymm l k]
    ring
  have hKl : |E k l| ≤ 3*C*N*ℓ*X := by
    have hp := hDiag 1 (by norm_num)
    have hn := hDiag (-1) (by norm_num)
    have ht := (abs_sub _ _).trans (add_le_add hp hn)
    have he : E (k+(1:ℝ) • l) (k+(1:ℝ) • l) - E (k+(-1:ℝ) • l) (k+(-1:ℝ) • l) = 4*E k l := by
      rw [hPolar (1:ℝ),hPolar (-1:ℝ)]
      ring
    rw [he,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 4)] at ht
    have HCa := mul_le_mul_of_nonneg_left hca hC
    have HAd := mul_le_mul_of_nonneg_left had hC
    have Hscale := mul_le_mul_of_nonneg_right hℓ (show 0 ≤ C*N*X by positivity)
    dsimp [ℓ,A,A',D,D'] at ht ⊢
    nlinarith only [ht,HCa,HAd,Hscale]
  have hKu : |E k u| ≤ 2*C*N*X := by
    have H := (hStatic ha hap).2 hu
    have hUc : 0 ≤ U :=
      add_nonneg (Regional.transverseEnergy_nonneg Hs _) (Regional.farForm_nonneg Hs _)
    have hcA : B.c*A ≤ N*X :=
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (hcoef β)) hc).trans hca
    have hdA : A' ≤ N*ℓ*X := (le_add_of_nonneg_right (hcoef _)).trans had
    refine H.trans ?_
    have h := static_mixed_scalar hε.le (abs_nonneg _) hεc hsmall hN
      (hcoef a) (hcoef _) hUc hU hcA hdA
    change C*B.ε*(√A+ℓ*√A')*√U ≤ 2*C*N*X
    calc
      _ = C*(B.ε*(√A+ℓ*√A')*√U) := by ring
      _ ≤ C*(2*N*X) := mul_le_mul_of_nonneg_left h hC
      _ = _ := by ring
  have hLong : |B.longPairing t k h| ≤ N*ℓ*X :=
    (longPairing_bound Hs hm hV hk.1 hh.1).trans
      (long_scalar hℓ hN (Regional.longForm_nonneg Hs _) (Regional.longForm_nonneg Hs _) hS hA)
  have he : Q k h = B.longPairing t k h + E k u+E k l := by
    have he := hElinear hk hu hl 1
    rw [one_smul,one_mul,← hdecomp] at he
    dsimp [E] at he ⊢
    linarith only [he]
  change |Q k h| ≤ _
  rw [he]
  refine ((abs_add_le ..).trans (add_le_add (abs_add_le ..) le_rfl)).trans ?_
  have hscale := mul_le_mul_of_nonneg_right hℓ (show 0 ≤ C*N*X by positivity)
  have hh' := add_le_add (add_le_add hLong hKu) hKl
  dsimp [ℓ] at hscale hh'
  nlinarith only [hh',hscale]

end GPFilament.SymplecticEnergy

end
