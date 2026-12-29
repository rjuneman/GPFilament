/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Inner.RelativePhaseAnchor
public import GPFilament.Inner.RelativePhaseRemainder
public import GPFilament.Inner.RelativePhasePeriodic

/-! # Uniform derivative bounds for the real axis lift -/

@[expose] public noncomputable section

open Set Function MeasureTheory Filter
open scoped ContDiff InnerProductSpace Matrix Real

namespace GPFilament.RelativePhase

open PhaseKernel NormalKernel

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

theorem anchor_clearance {L m ρ : ℝ} (hL : 0 < L) (hm : 0 < m)
    {M : ℕ → ℝ} {K : Set P} {N : ℕ} {lam : P → ℝ} {γ e₁ e₂ : ℝ → P → ℝ³}
    (_hu : UniqueDiffOn ℝ K) (hf : IsTubeFamily L N M m K lam γ e₁ e₂)
    (hsep : ∀ s, ∀ v ∈ K, ∀ z : ℝ², ‖z‖ < ρ → ∀ h : ℝ, |h| ≤ L/2 →
      (‖z‖+m*|h|)/4 ≤ ‖tubePoint (γ · v) (e₁ · v) (e₂ · v) s z-γ (s+h) v‖)
    {z : ℝ²} (hz : z ∈ puncturedDisc ρ) (p : ℝ × P) (hp : p.2 ∈ K) (t : ℝ) :
    ‖z‖/4 ≤ ‖tubeAnchor γ e₁ e₂ z p - γ t p.2‖ := by
  obtain ⟨r,hr,he⟩ := (hf.periodic p.2 hp).1.exists_mem_Ico hL t (p.1-L/2)
  have hh : |r-p.1| ≤ L/2 := abs_le.mpr ⟨by linarith [hr.1],by linarith [hr.2]⟩
  have H := hsep p.1 p.2 hp z hz.2 (r-p.1) hh
  rw [show p.1 + (r-p.1) = r by ring,← he] at H
  exact (by linarith [mul_nonneg hm.le (abs_nonneg (r-p.1))] : ‖z‖/4 ≤ _).trans H

theorem phaseJet_main_inner {L lam : ℝ} {c e₁ e₂ : ℝ → ℝ³} (hf : IsFramedCurve lam c e₁ e₂)
    (s : ℝ) (z : ℝ²) :
    phaseJet L lam c e₁ e₂ s z =
      ⟪biotSavartMain L lam c e₁ e₂ s z,columns (e₁ s) (e₂ s) z⟫_ℝ +
        (1/2:ℝ) * (⟪deriv (deriv c) s, columns (e₁ s) (e₂ s) (-rotPlane z)⟫_ℝ / lam^2) := by
  let k := normalCurvature lam c e₁ e₂ s
  let A := columns (e₁ s) (e₂ s)
  let a := (1 + ⟪k,z⟫_ℝ / 2) • polarField z + ((Real.log (L*lam/‖z‖)-1)/2) • rotPlane k
  have hN : ⟪A a,A z⟫_ℝ = ⟪a,z⟫_ℝ := by
    rw [columns_apply (e₁ s) (e₂ s) z,inner_add_right,real_inner_smul_right,real_inner_smul_right]
    change z 0 * ⟪a 0 • e₁ s + a 1 • e₂ s,e₁ s⟫_ℝ +
      z 1 * ⟪a 0 • e₁ s + a 1 • e₂ s,e₂ s⟫_ℝ = _
    rw [(hf.normal_coeffs s a).2.1,(hf.normal_coeffs s a).2.2,innerPlane]
    ring
  have hpol : ⟪polarField z,z⟫_ℝ = 0 := by
    simp only [polarField,real_inner_smul_left,innerPlane,Matrix.cons_val_zero,Matrix.cons_val_one]
    ring
  have hcurv : ⟪rotPlane k,z⟫_ℝ =
      ⟪deriv (deriv c) s,A (-rotPlane z)⟫_ℝ / lam^2 := by
    simp only [k,normalCurvature,rotPlane,innerPlane,Matrix.cons_val_zero,Matrix.cons_val_one,
      A,columns_apply,inner_add_right,real_inner_smul_right,PiLp.neg_apply]
    ring
  change (1/2:ℝ)*(⟪rotPlane k,z⟫_ℝ * Real.log (L*lam/‖z‖) + ⟪loopField L c s,A z⟫_ℝ) =
    ⟪A a + (1/2:ℝ) • loopField L c s,A z⟫_ℝ +
      (1/2:ℝ) * (⟪deriv (deriv c) s,A (-rotPlane z)⟫_ℝ / lam^2)
  rw [inner_add_left,hN,real_inner_smul_left,← hcurv]
  simp only [a,inner_add_left,real_inner_smul_left,hpol,mul_zero,zero_add]
  ring

theorem normalColumns_jet {K : Set P} (hu : UniqueDiffOn ℝ K) {N : ℕ} {C : ℝ}
    {e₁ e₂ : ℝ → P → ℝ³} {z : ℝ²}
    (h₁ : JetBound N (univ ×ˢ K) (uncurry e₁) C)
    (h₂ : JetBound N (univ ×ˢ K) (uncurry e₂) C) :
    JetBound N (univ ×ˢ K) (fun p ↦ columns (e₁ p.1 p.2) (e₂ p.1 p.2) z)
      (‖z 0 • ContinuousLinearMap.id ℝ ℝ³‖*C + ‖z 1 • ContinuousLinearMap.id ℝ ℝ³‖*C) := by
  have hS : UniqueDiffOn ℝ ((univ : Set ℝ) ×ˢ K) := uniqueDiffOn_univ.prod hu
  exact (h₁.clm (z 0 • ContinuousLinearMap.id ℝ ℝ³) hS).add
    (h₂.clm (z 1 • ContinuousLinearMap.id ℝ ℝ³) hS) hS

set_option maxHeartbeats 600000 in
set_option backward.isDefEq.respectTransparency false in
theorem phaseJet_anchor_bound {L m C B E ρ : ℝ} (hL : 0 < L) (hm : 0 < m)
    (hC : 0 ≤ C) (hB : 0 ≤ B) (hE : 0 ≤ E) (N : ℕ) {z : ℝ²} (hz : z ∈ puncturedDisc ρ) :
    ∃ D ≥ 0, ∀ {K : Set P} {N₀ : ℕ} {M : ℕ → ℝ} {lam : P → ℝ} {γ e₁ e₂ : ℝ → P → ℝ³},
      UniqueDiffOn ℝ K → IsTubeFamily L N₀ M m K lam γ e₁ e₂ →
      JetBound (N+2) (univ ×ˢ K) (uncurry γ) C →
      JetBound N (univ ×ˢ K) (uncurry e₁) C →
      JetBound N (univ ×ˢ K) (uncurry e₂) C →
      JetBound N (univ ×ˢ K) (fun p ↦ loopBiotSavart L (γ · p.2) (tubeAnchor γ e₁ e₂ z p)) B →
      IsTubeSymbol N E ρ 1 1 K
        (fun s v z ↦ loopBiotSavart L (γ · v) (tubeAnchor γ e₁ e₂ z (s,v)) -
          biotSavartMain L (lam v) (γ · v) (e₁ · v) (e₂ · v) s z) →
      JetBound N (univ ×ˢ K)
        (fun p ↦ phaseJet L (lam p.2) (γ · p.2) (e₁ · p.2) (e₂ · p.2) p.1 z) D := by
  let W : Set ℝ³ := Metric.closedBall 0 C ∩ {y | m ≤ ‖y‖}
  let f (y : ℝ³) := (‖y‖^2)⁻¹
  have hW : IsCompact W :=
    (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const continuous_norm)
  have hWV : W ⊆ ({0}ᶜ : Set ℝ³) := fun _ h ↦ norm_ne_zero_iff.mp (hm.trans_le h.2).ne'
  have hf : ContDiffOn ℝ ∞ f ({0}ᶜ : Set ℝ³) :=
    ((contDiff_id.contDiffOn (s := ({0}ᶜ : Set ℝ³))).norm ℝ fun _ hx ↦ hx).pow 2 |>.inv
      (fun _ hx ↦ pow_ne_zero _ (norm_ne_zero_iff.mpr hx))
  obtain ⟨I,hI,hIbound⟩ := compose_compact_model (H := ℝ × P)
    isClosed_singleton.isOpen_compl hW hWV hf N hC
  let Wz (y : ℝ²) := ‖y 0 • ContinuousLinearMap.id ℝ ℝ³‖*C + ‖y 1 • ContinuousLinearMap.id ℝ ℝ³‖*C
  let A := E*‖z‖*logWeight ‖z‖
  let T := ‖(innerSL ℝ : ℝ³ →L[ℝ] (ℝ³ →L[ℝ] ℝ))‖*(2:ℝ)^N
  let U := ‖ContinuousLinearMap.mul ℝ ℝ‖*(2:ℝ)^N
  let half := (1/2:ℝ) • ContinuousLinearMap.id ℝ ℝ
  have hA : 0 ≤ A := by dsimp [A]; positivity [logWeight_nonneg ‖z‖]
  refine ⟨T*(B+A)*Wz z + ‖half‖*(U*(T*C*Wz (-rotPlane z))*I),by dsimp [T,U,Wz]; positivity,?_⟩
  intro K N₀ M lam γ e₁ e₂ hu ht hγ h₁ h₂ hB' hE'
  let S : Set (ℝ × P) := univ ×ˢ K
  let V := puncturedDisc ρ
  have hS : UniqueDiffOn ℝ S := uniqueDiffOn_univ.prod hu
  let c₁ (s : ℝ) (v : P) := deriv (γ · v) s
  have hc₁ : JetBound (N+1) S (uncurry c₁) C := spatial_jetBound hu hγ
  have hc₂ : JetBound N S (fun p : ℝ × P ↦ deriv (deriv (γ · p.2)) p.1) C := spatial_jetBound hu hc₁
  have hmap : MapsTo (uncurry c₁) S W := by
    intro p hp
    refine ⟨hc₁.mapsTo_ball hp,?_⟩
    change m ≤ ‖deriv (γ · p.2) p.1‖
    rw [(ht.framed p.2 hp.2).speed]
    exact chord_speed_lower hL ht hp.2 p.1
  let F (q : (ℝ × P) × ℝ²) : ℝ³ :=
    loopBiotSavart L (γ · q.1.2) (tubeAnchor γ e₁ e₂ q.2 q.1) -
      biotSavartMain L (lam q.1.2) (γ · q.1.2) (e₁ · q.1.2) (e₂ · q.1.2) q.1.1 q.2
  let G (p : ℝ × P) := F (p,z)
  have hFs : ContDiffOn ℝ ∞ F (S ×ˢ V) := hE'.smooth
  have hGo : MapsTo (fun p ↦ (p,z)) S (S ×ˢ V) := fun p hp ↦ ⟨hp,hz⟩
  have hG : JetBound N S G A := by
    refine ⟨hA,hFs.comp (contDiff_id.prodMk contDiff_const).contDiffOn hGo,fun j hj p hp ↦ ?_⟩
    change ‖iteratedFDerivWithin ℝ j (fun q ↦ F (q,z)) S p‖ ≤ _
    rw [← mixed_zero_norm (f := fun q : ℝ × P ↦ fun w ↦ F (q,w)) hS hp z j]
    simpa only [Nat.cast_zero,sub_zero,zpow_one,pow_one,A,logWeight,F] using
      hE'.bound j 0 (by omega) p.1 p.2 hp.2 z hz.1 hz.2
  let imap : ℝ³ →L[ℝ] (ℝ³ →L[ℝ] ℝ) := innerSL ℝ
  have hmain := (hB'.add (jet_neg hS hG) hS).bilinear imap
    (normalColumns_jet (z := z) hu h₁ h₂) hS
  have hcurv := (hc₂.bilinear imap (normalColumns_jet (z := -rotPlane z) hu h₁ h₂) hS).bilinear
    (ContinuousLinearMap.mul ℝ ℝ) (hIbound hS hmap (hc₁.of_le_order (by omega))) hS
  refine (hmain.add (hcurv.clm half hS) hS).congr fun p hp ↦ ?_
  have he := phaseJet_main_inner (L := L) (ht.framed p.2 hp.2) p.1 z
  rw [he]
  have hE (u : ℝ³) : u + -G p = u - G p := by abel
  change _ = ⟪loopBiotSavart L (γ · p.2) (tubeAnchor γ e₁ e₂ z p) + -G p,
      columns (e₁ p.1 p.2) (e₂ p.1 p.2) z⟫_ℝ +
    (1/2:ℝ) * (⟪deriv (deriv (γ · p.2)) p.1,columns (e₁ p.1 p.2) (e₂ p.1 p.2) (-rotPlane z)⟫_ℝ *
      (‖deriv (γ · p.2) p.1‖^2)⁻¹)
  rw [hE,show loopBiotSavart L (γ · p.2) (tubeAnchor γ e₁ e₂ z p) - G p =
    biotSavartMain L (lam p.2) (γ · p.2) (e₁ · p.2) (e₂ · p.2) p.1 z by dsimp [G,F]; abel,
    (ht.framed p.2 hp.2).speed]
  simp only [div_eq_mul_inv]

theorem axisLift_fderiv {L m ρ : ℝ} (hL : 0 < L) (hρ : 0 < ρ)
    {K : Set P} (hK : Convex ℝ K) (hu : UniqueDiffOn ℝ K) {N : ℕ} {M : ℕ → ℝ}
    {lam : P → ℝ} {γ e₁ e₂ : ℝ → P → ℝ³} (hf : IsTubeFamily L N M m K lam γ e₁ e₂)
    {β : ℝ × P → ℝ} (hβ : ContDiffOn ℝ ∞ β (univ ×ˢ K))
    (hsep : ∀ p : ℝ × P, p.2 ∈ K → ∀ t,
      tubeAnchor γ e₁ e₂ (radialAnchor ρ) p ≠ γ t p.2)
    (hrep : ∀ p : ℝ × P, p ∈ univ ×ˢ K →
      familyCorrected L lam γ e₁ e₂ (p,radialAnchor ρ) = unitExp (β p) *
        unitExp (radialRemainder (familyError L lam γ e₁ e₂) p (radialAnchor ρ)))
    (hJ : ContDiffOn ℝ ∞ (fun p ↦ phaseJet L (lam p.2) (γ · p.2) (e₁ · p.2) (e₂ · p.2) p.1
      (radialAnchor ρ)) (univ ×ˢ K))
    (hR : ContDiffOn ℝ ∞ (fun p ↦ radialRemainder (familyError L lam γ e₁ e₂) p (radialAnchor ρ)) (univ ×ˢ K)) :
    EqOn (fderivWithin ℝ β (univ ×ˢ K))
      (fun p ↦ anchorSlope L K γ e₁ e₂ (radialAnchor ρ) p -
        fderivWithin ℝ (fun q ↦ phaseJet L (lam q.2) (γ · q.2) (e₁ · q.2) (e₂ · q.2) q.1
          (radialAnchor ρ)) (univ ×ˢ K) p -
        fderivWithin ℝ (fun q ↦ radialRemainder (familyError L lam γ e₁ e₂) q (radialAnchor ρ))
          (univ ×ˢ K) p) (univ ×ˢ K) := by
  let S : Set (ℝ × P) := univ ×ˢ K
  let z := radialAnchor ρ
  let x := tubeAnchor γ e₁ e₂ z
  let J (p : ℝ × P) := phaseJet L (lam p.2) (γ · p.2) (e₁ · p.2) (e₂ · p.2) p.1 z
  let R (p : ℝ × P) := radialRemainder (familyError L lam γ e₁ e₂) p z
  let A (p : ℝ × P) := β p + R p + J p
  let G (p : ℝ × P) := loopPhase L (γ · p.2) (x p)
  let a := polarUnit z
  have haz : 0 < ‖z‖ := (radialAnchor_mem hρ).1
  have hG : EqOn G (fun p ↦ a * unitExp (A p)) S := by
    intro p hp
    have H := loopPhase_corrected (L := L) (lam := lam p.2)
      (γ · p.2) (e₁ · p.2) (e₂ · p.2) p.1 haz
    have H' : G p = a * (familyCorrected L lam γ e₁ e₂ (p,z) * unitExp (J p)) := H
    have Hrep : familyCorrected L lam γ e₁ e₂ (p,z) = unitExp (β p) * unitExp (R p) := hrep p hp
    rw [H',Hrep]
    change _ = _ * unitExp (β p + R p + J p)
    simp only [unitExp_add]
  intro p hp
  have hs : UniqueDiffWithinAt ℝ S p := (uniqueDiffOn_univ.prod hu) p hp
  have hbD := ((hβ p hp).differentiableWithinAt (by simp)).hasFDerivWithinAt
  have hRD := ((hR p hp).differentiableWithinAt (by simp)).hasFDerivWithinAt
  have hJD := ((hJ p hp).differentiableWithinAt (by simp)).hasFDerivWithinAt
  obtain ⟨B,hB,hBw⟩ := unitExp_hasFDerivWithinAt ((hbD.add hRD).add hJD)
  have he := ((hB.const_mul a).congr hG (hG hp)).fderivWithin hs
  apply ContinuousLinearMap.ext
  intro w
  have hh := DFunLike.congr_fun he w
  have hP := anchorPhase_deriv hL hK hu hf hp.2 (hsep p hp.2) w
  change fderivWithin ℝ G S p w = _ * _ * G p at hP
  change fderivWithin ℝ G S p w = a * B w at hh
  rw [hP,hBw,hG hp] at hh
  have han := polarUnit_nonzero haz
  have hne : unitExp (A p) ≠ 0 :=
    norm_ne_zero_iff.mp (by rw [unitExp_norm]; norm_num)
  have hEq : Complex.I * (anchorSlope L K γ e₁ e₂ z p w : ℂ) * (a * unitExp (A p)) =
      Complex.I * (((fderivWithin ℝ β S p w + fderivWithin ℝ R S p w + fderivWithin ℝ J S p w) : ℝ) : ℂ) *
        (a * unitExp (A p)) := by
    change _ = a * (Complex.I *
      (((fderivWithin ℝ β S p w + fderivWithin ℝ R S p w + fderivWithin ℝ J S p w) : ℝ) : ℂ) *
        unitExp (A p)) at hh
    linear_combination hh
  have H := Complex.ofReal_injective
    (mul_left_cancel₀ Complex.I_ne_zero (mul_right_cancel₀ (mul_ne_zero han hne) hEq))
  change fderivWithin ℝ β S p w =
    anchorSlope L K γ e₁ e₂ z p w - fderivWithin ℝ J S p w - fderivWithin ℝ R S p w
  linarith

theorem winding_frequency_bound {L C : ℝ} (hL : 0 < L) {K : Set P} (_hu : UniqueDiffOn ℝ K)
    {β : ℝ × P → ℝ} (hβ : ContDiffOn ℝ ∞ β (univ ×ˢ K))
    {v : P} (hv : v ∈ K) {n : ℤ} (hj : β (L,v) - β (0,v) = 2*Real.pi*n)
    (hB : ∀ p ∈ univ ×ˢ K, ‖fderivWithin ℝ β (univ ×ˢ K) p‖ ≤ C) :
    |-(2*Real.pi*n/L)| ≤ C := by
  let f (s : ℝ) := β (s,v)
  let A : ℝ →L[ℝ] (ℝ × P) := ContinuousLinearMap.inl ℝ ℝ P
  have hf (s : ℝ) : HasDerivAt f (fderivWithin ℝ β (univ ×ˢ K) (s,v) (1,0)) s := by
    have hmap : MapsTo (fun s : ℝ ↦ (s,v)) univ (univ ×ˢ K) := fun _ _ ↦ ⟨mem_univ _,hv⟩
    have hA : HasFDerivWithinAt (fun s : ℝ ↦ (s,v)) A univ s :=
      (hasFDerivWithinAt_id s univ).prodMk (hasFDerivWithinAt_const v s univ)
    have h := ((hβ (s,v) ⟨mem_univ _,hv⟩).differentiableWithinAt (by simp)).hasFDerivWithinAt.comp s hA hmap
    exact (h.hasFDerivAt univ_mem).hasDerivAt
  have hD (s : ℝ) : ‖deriv f s‖ ≤ C := by
    rw [(hf s).deriv]
    have h := (fderivWithin ℝ β (univ ×ˢ K) (s,v)).le_opNorm ((1,0) : ℝ × P)
    rw [show ‖((1,0) : ℝ × P)‖ = 1 by simp [Prod.norm_def],mul_one] at h
    exact h.trans (hB _ ⟨mem_univ _,hv⟩)
  have H := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun s (_ : s ∈ univ) ↦ (hf s).differentiableAt) (fun s _ ↦ hD s) convex_univ
    (mem_univ (0:ℝ)) (mem_univ L)
  change ‖β (L,v) - β (0,v)‖ ≤ C*‖L-0‖ at H
  rw [hj,sub_zero,Real.norm_of_nonneg hL.le,Real.norm_eq_abs] at H
  rw [abs_neg,abs_div,abs_of_pos hL,div_le_iff₀ hL]
  exact H

end GPFilament.RelativePhase

end
