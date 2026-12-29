/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.StageSlowTime
public import GPFilament.Linear.StageSlowNormal
public import GPFilament.Inner.RelativePhaseBase
import GPFilament.Inner.RelativePhaseUnique
import GPFilament.Approximation.CurveStepEndpoint
import GPFilament.Approximation.TubeStepCoordinates
import GPFilament.Approximation.InnerFieldFrameBounds
import Mathlib.Algebra.Field.Periodic

/-! # Phase comparison and phase jets on a slow-time box -/

@[expose] public noncomputable section

open Set Metric Function Filter ContinuousLinearMap
open scoped ContDiff Topology

namespace GPFilament.StageSlow

open PhaseKernel CurveStep TubeStep

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

theorem tube_pull {P Q : Type} [NormedAddCommGroup P] [NormedAddCommGroup Q]
    [NormedSpace ℝ P] [NormedSpace ℝ Q]
    {L m : ℝ} {M : ℕ → ℝ} {k : ℕ} {K : Set P} {I : Set Q}
    {lam : P → ℝ} {γ e₁ e₂ : ℝ → P → ℝ³}
    (A : Q →ᴬ[ℝ] P) (hA : ‖A.contLinear‖ ≤ 1) (hm : MapsTo A I K)
    (hu : UniqueDiffOn ℝ K) (hI : UniqueDiffOn ℝ I)
    (h : IsTubeFamily L k M m K lam γ e₁ e₂) :
    IsTubeFamily L k M m I (lam ∘ A) (fun s τ ↦ γ s (A τ))
      (fun s τ ↦ e₁ s (A τ)) (fun s τ ↦ e₂ s (A τ)) :=
  ⟨fun _ ht ↦ h.framed _ (hm ht),fun _ ht ↦ h.periodic _ (hm ht),
    fun _ ht ↦ h.chord _ (hm ht),pull_family A hA hm hI hu h.curve,
    pull_family A hA hm hI hu h.fst,pull_family A hA hm hI hu h.snd⟩

set_option maxHeartbeats 850000 in
theorem phase_identify {L m ρ : ℝ} (hL : 0 < L) (hm : 0 < m) (hρ : 0 < ρ)
    {M : ℕ → ℝ} {C C' : ℝ} {K : Set Parameter} {I : Set ℝ}
    {lam : Parameter → ℝ} {γ e₁ e₂ : ℝ → Parameter → ℝ³}
    {lam' : ℝ → ℝ} {γ' e₁' e₂' : ℝ → ℝ → ℝ³}
    {Φ : ℝ → Parameter → ℝ² → ℝ} {β : ℝ → Parameter → ℝ}
    {Φ' : ℝ → ℝ → ℝ² → ℝ} {β' : ℝ → ℝ → ℝ} {n n' : ℤ}
    (hu : UniqueDiffOn ℝ K) (hI : Convex ℝ I) (hIn : I.Nonempty) (hIu : UniqueDiffOn ℝ I)
    (A : ℝ →ᴬ[ℝ] Parameter) (hA : ‖A.contLinear‖ ≤ 1) (hMap : MapsTo A I K)
    (hTube : IsTubeFamily L 7 M m K lam γ e₁ e₂)
    (hGeo : ∀ τ ∈ I, lam' τ = lam (A τ) ∧ (γ' · τ) = (γ · (A τ)) ∧
      (e₁' · τ) = (e₁ · (A τ)) ∧ (e₂' · τ) = (e₂ · (A τ)))
    (hΦ : IsRelativePhase L ρ K γ (fun s v ↦ (turnFrame L n (e₁ · v) (e₂ · v)).1 s)
      (fun s v ↦ (turnFrame L n (e₁ · v) (e₂ · v)).2 s) Φ β)
    (hB : IsPhaseBounded L ρ 0 C K lam γ (fun s v ↦ (turnFrame L n (e₁ · v) (e₂ · v)).1 s)
      (fun s v ↦ (turnFrame L n (e₁ · v) (e₂ · v)).2 s) Φ β)
    (hΦ' : IsRelativePhase L ρ I γ' (fun s v ↦ (turnFrame L n' (e₁' · v) (e₂' · v)).1 s)
      (fun s v ↦ (turnFrame L n' (e₁' · v) (e₂' · v)).2 s) Φ' β')
    (hB' : IsPhaseBounded L ρ 0 C' I lam' γ' (fun s v ↦ (turnFrame L n' (e₁' · v) (e₂' · v)).1 s)
      (fun s v ↦ (turnFrame L n' (e₁' · v) (e₂' · v)).2 s) Φ' β') :
    n = n' ∧ ∃ j : ℤ, ∀ s, ∀ τ ∈ I, β' s τ = β s (A τ)+2*Real.pi*j ∧
      ∀ z : ℝ², 0 < ‖z‖ → ‖z‖ < ρ → Φ' s τ z = Φ s (A τ) z+2*Real.pi*j := by
  let γA := fun s τ ↦ γ s (A τ)
  let e₁A := fun s τ ↦ e₁ s (A τ)
  let e₂A := fun s τ ↦ e₂ s (A τ)
  let f₁ := fun s τ ↦ (turnFrame L n' (e₁A · τ) (e₂A · τ)).1 s
  let f₂ := fun s τ ↦ (turnFrame L n' (e₁A · τ) (e₂A · τ)).2 s
  have hE (τ : ℝ) (hτ : τ ∈ I) : (lam ∘ A) τ = lam' τ ∧ (γA · τ) = (γ' · τ) ∧
      (f₁ · τ) = (fun s ↦ (turnFrame L n' (e₁' · τ) (e₂' · τ)).1 s) ∧
      (f₂ · τ) = (fun s ↦ (turnFrame L n' (e₁' · τ) (e₂' · τ)).2 s) := by
    obtain ⟨hl,hγ,h₁,h₂⟩ := hGeo τ hτ
    refine ⟨hl.symm,hγ.symm,?_⟩
    change (turnFrame L n' (e₁ · (A τ)) (e₂ · (A τ))).1 = _ ∧
      (turnFrame L n' (e₁ · (A τ)) (e₂ · (A τ))).2 = _
    rw [← h₁,← h₂]
    exact ⟨rfl,rfl⟩
  have hLeft := phase_pull A.contDiff hMap hΦ hB
  have hRight := phase_congr_zero hE hΦ' hB'
  exact relative_phase_unique hL hm hρ (n := n) (n' := n') hI hIn hIu
    (tube_pull A hA hMap hu hIu hTube) hLeft.1 hRight.1 hLeft.2 hRight.2

set_option maxHeartbeats 850000 in
theorem phase_flat {L m ρ : ℝ} (hL : 0 < L) (hm : 0 < m) (hρ : 0 < ρ)
    {M : ℕ → ℝ} {C : ℝ} {J I : Set ℝ} {a τ₀ : ℝ}
    {lam : Parameter → ℝ} {γ e₁ e₂ : ℝ → Parameter → ℝ³}
    {Φ : ℝ → Parameter → ℝ² → ℝ} {β : ℝ → Parameter → ℝ} {n : ℤ}
    (hu : UniqueDiffOn ℝ (box J I a)) (hI : Convex ℝ I) (hIu : UniqueDiffOn ℝ I)
    (hτ₀ : τ₀ ∈ I) (ha : 0 ≤ a)
    (hTube : IsTubeFamily L 7 M m (box J I a) lam γ e₁ e₂)
    (hΦ : IsRelativePhase L ρ (box J I a) γ
      (fun s v ↦ (turnFrame L n (e₁ · v) (e₂ · v)).1 s)
      (fun s v ↦ (turnFrame L n (e₁ · v) (e₂ · v)).2 s) Φ β)
    (hB : IsPhaseBounded L ρ 0 C (box J I a) lam γ
      (fun s v ↦ (turnFrame L n (e₁ · v) (e₂ · v)).1 s)
      (fun s v ↦ (turnFrame L n (e₁ · v) (e₂ · v)).2 s) Φ β)
    (hf : ∀ t ∈ J, ∀ τ ∈ I, lam (t,τ₀,0) = lam (t,τ,0) ∧
      (γ · (t,τ₀,0)) = (γ · (t,τ,0)) ∧ (e₁ · (t,τ₀,0)) = (e₁ · (t,τ,0)) ∧
      (e₂ · (t,τ₀,0)) = (e₂ · (t,τ,0))) :
    ∀ t ∈ J, ∀ s, ∀ τ ∈ I, β s (t,τ,0) = β s (t,τ₀,0) ∧
      ∀ z : ℝ², 0 < ‖z‖ → ‖z‖ < ρ → Φ s (t,τ,0) z = Φ s (t,τ₀,0) z := by
  intro t ht
  let A := line (0,1,0) (t,0,0)
  let A₀ := line 0 (t,τ₀,0)
  have he (τ : ℝ) : A τ = (t,τ,0) := by
    change (τ*0+t,τ*1+0,τ*0+0) = _
    simp
  have he₀ (τ : ℝ) : A₀ τ = (t,τ₀,0) := by
    change τ • (0:Parameter) + (t,τ₀,0) = _
    simp
  have hA : ‖A.contLinear‖ ≤ 1 := (line_norm _ _).trans (by norm_num [Prod.norm_def])
  have hMap : MapsTo A I (box J I a) := fun τ hτ ↦ by rw [he]; exact ⟨ht,hτ,le_rfl,ha⟩
  have hm₀ : MapsTo A₀ I (box J I a) := fun τ _ ↦ by rw [he₀]; exact ⟨ht,hτ₀,le_rfl,ha⟩
  have h₀ := phase_pull A₀.contDiff hm₀ hΦ hB
  have hEq (τ : ℝ) (hτ : τ ∈ I) : (lam ∘ A₀) τ = lam (A τ) ∧
      (fun s ↦ γ s (A₀ τ)) = (γ · (A τ)) ∧ (fun s ↦ e₁ s (A₀ τ)) = (e₁ · (A τ)) ∧
      (fun s ↦ e₂ s (A₀ τ)) = (e₂ · (A τ)) := by
    simpa only [Function.comp_apply,he,he₀] using hf t ht τ hτ
  obtain ⟨_,j,hj⟩ := phase_identify hL hm hρ hu hI ⟨τ₀,hτ₀⟩ hIu A hA hMap
    hTube hEq hΦ hB h₀.1 h₀.2
  have hj₀ : (2:ℝ)*Real.pi*j = 0 := by
    have H := (hj 0 τ₀ hτ₀).1
    rw [he,he₀] at H
    linarith
  intro s τ hτ
  obtain ⟨hβ,hφ⟩ := hj s τ hτ
  simp only [he,he₀,hj₀,add_zero] at hβ hφ
  exact ⟨hβ.symm,fun z hz hρ ↦ (hφ z hz hρ).symm⟩

theorem axis_anchored_jet {L T T' τ₀ a C : ℝ} {n : ℕ} (hL : 0 < L)
    (hT : 0 < T) (hT' : 0 < T') (hτ₀ : τ₀ ∈ Icc 0 T') (ha : 0 < a) (ha₁ : a ≤ 1)
    {β : ℝ → Parameter → ℝ}
    (hs : ContDiffOn ℝ ∞ (uncurry β) (univ ×ˢ box (Icc 0 T) (localInterval T' τ₀ 1) a))
    (hPer : ∀ v ∈ box (Icc 0 T) (localInterval T' τ₀ 1) a, Periodic (β · v) L)
    (hC : ∀ j, 1 ≤ j → j ≤ max n 1 → ∀ p ∈ (univ : Set ℝ) ×ˢ box (Icc 0 T) (localInterval T' τ₀ 1) a,
      ‖iteratedFDerivWithin ℝ j (uncurry β) (univ ×ˢ box (Icc 0 T) (localInterval T' τ₀ 1) a) p‖ ≤ C) :
    JetBound n (univ ×ˢ box (Icc 0 T) (localInterval T' τ₀ 1) a)
      (uncurry fun s v ↦ β s v-β 0 (0,τ₀,0)) (max C 0*(L+T+2)) := by
  let I := localInterval T' τ₀ 1
  let K := box (Icc 0 T) I a
  let S := (univ : Set ℝ) ×ˢ K
  let p₀ : ℝ × Parameter := (0,0,τ₀,0)
  have hp₀ : p₀ ∈ S := ⟨mem_univ _,⟨le_rfl,hT.le⟩,local_mem hτ₀ zero_le_one,le_rfl,ha.le⟩
  have hSu : UniqueDiffOn ℝ S := uniqueDiffOn_univ.prod
    (box_unique (uniqueDiffOn_Icc hT) (uniqueDiffOn_Icc (local_nontrivial hT' hτ₀ zero_lt_one)) ha)
  have hSc : Convex ℝ S := convex_univ.prod (box_convex (convex_Icc 0 T) (convex_Icc _ _) a)
  have hDeriv (p : ℝ × Parameter) (hp : p ∈ S) : ‖fderivWithin ℝ (uncurry β) S p‖ ≤ max C 0 := by
    rw [← norm_iteratedFDerivWithin_one (uncurry β) (hSu p hp)]
    exact (hC 1 le_rfl (le_max_right _ _) p hp).trans (le_max_left _ _)
  have hd (x : ℝ × Parameter) (hx : x ∈ S) :=
    hSc.norm_image_sub_le_of_norm_fderivWithin_le (hs.differentiableOn (by simp)) hDeriv hp₀ hx
  have hR : 1 ≤ L+T+2 := by linarith
  refine ⟨mul_nonneg (le_max_right _ _) (by linarith),hs.sub contDiffOn_const,?_⟩
  intro j hj p hp
  rcases Nat.eq_zero_or_pos j with rfl|hj₁
  · rw [norm_iteratedFDerivWithin_zero]
    obtain ⟨s,hsI,he⟩ := (hPer p.2 hp.2).exists_mem_Ico hL p.1 0
    have hsL : s ∈ Icc 0 L := by simpa only [zero_add] using Ico_subset_Icc_self hsI
    let x := (s,p.2)
    have hx : x ∈ S := ⟨mem_univ _,hp.2⟩
    have hτL : |p.2.2.1-τ₀| ≤ 1 := abs_le.mpr
      ⟨by linarith [(le_max_right _ _).trans hp.2.2.1.1],
       by linarith [hp.2.2.1.2.trans (min_le_right _ _)]⟩
    have hdist : ‖x-p₀‖ ≤ L+T+2 := by
      change max |s-0| (max |p.2.1-0| (max |p.2.2.1-τ₀| |p.2.2.2-0|)) ≤ _
      simp only [sub_zero,abs_of_nonneg hsL.1,abs_of_nonneg hp.2.1.1,abs_of_nonneg hp.2.2.2.1]
      exact max_le (by linarith [hsL.2]) (max_le (by linarith [hp.2.1.2])
        (max_le (hτL.trans hR) ((hp.2.2.2.2.trans ha₁).trans hR)))
    change ‖β p.1 p.2-β 0 (0,τ₀,0)‖ ≤ _
    rw [he]
    exact (hd x hx).trans (mul_le_mul_of_nonneg_left hdist (le_max_right _ _))
  · change ‖iteratedFDerivWithin ℝ j (fun p ↦ uncurry β p + -β 0 (0,τ₀,0)) S p‖ ≤ _
    rw [iteratedFDerivWithin_add_const_apply hj₁ hSu hp]
    exact ((hC j hj₁ (hj.trans (le_max_left _ _)) p hp).trans (le_max_left _ _)).trans
      (le_mul_of_one_le_right (le_max_right _ _) hR)

theorem normal_radius_weight (i : ℕ) {r : ℝ} (hr : 0 < r) (hr₁ : r ≤ 1) :
    r^(2-(i:ℤ))*(1+|Real.log r|) ≤ normalWeight i r := by
  have hpow : r^(2-(i:ℤ)) = r ^ (1-i : ℝ) * r := by
    rw [← Real.rpow_intCast,Int.cast_sub,Int.cast_natCast,Int.cast_ofNat]
    calc
      _ = r ^ (1-i : ℝ) * r ^ (1:ℝ) := by rw [← Real.rpow_add hr]; congr 1; ring
      _ = _ := by rw [Real.rpow_one]
  unfold normalWeight
  rw [hpow,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hr.le _)
  split
  · exact mul_le_of_le_one_left (by positivity) hr₁
  · rw [abs_of_nonpos (Real.log_nonpos hr.le hr₁)]
    -- The logarithm estimate is applied to the inverse radius.
    have hLog := Real.log_le_sub_one_of_pos (inv_pos.mpr hr)
    rw [Real.log_inv] at hLog
    have HH := mul_le_mul_of_nonneg_left hLog hr.le
    rw [mul_sub,mul_inv_cancel₀ hr.ne',mul_one] at HH
    linarith

theorem phase_normal_bound {L ρ C B : ℝ} {K : Set Parameter} {n i : ℕ}
    {lam : Parameter → ℝ} {γ e₁ e₂ : ℝ → Parameter → ℝ³}
    {Φ : ℝ → Parameter → ℝ² → ℝ} {β : ℝ → Parameter → ℝ}
    (hu : UniqueDiffOn ℝ K) (hρ : ρ ≤ 1)
    (hΦ : IsPhaseBounded L ρ n C K lam γ e₁ e₂ Φ β) (hi : i ≤ n)
    {z : ℝ²} (hz : 0 < ‖z‖) (hzρ : ‖z‖ < ρ)
    (hJet : JetBound n (univ ×ˢ K)
      (fun p ↦ iteratedFDeriv ℝ i (phaseJet L (lam p.2) (γ · p.2) (e₁ · p.2) (e₂ · p.2) p.1) z)
      (B*normalWeight i ‖z‖))
    (hJs : ContDiffOn ℝ ∞ (fun p : (ℝ × Parameter) × ℝ² ↦
      phaseJet L (lam p.1.2) (γ · p.1.2) (e₁ · p.1.2) (e₂ · p.1.2) p.1.1 p.2)
      ((univ ×ˢ K) ×ˢ {y | 0 < ‖y‖ ∧ ‖y‖ < ρ})) :
    JetBound (n-i) (univ ×ˢ K) (fun p ↦ iteratedFDeriv ℝ i (fun y ↦ Φ p.1 p.2 y-β p.1 p.2) z)
      ((max C 0+B)*normalWeight i ‖z‖) := by
  let S := (univ : Set ℝ) ×ˢ K
  let V : Set ℝ² := {y | 0 < ‖y‖ ∧ ‖y‖ < ρ}
  let J (p : ℝ × Parameter) := phaseJet L (lam p.2) (γ · p.2) (e₁ · p.2) (e₂ · p.2) p.1
  let r (p : ℝ × Parameter) (y : ℝ²) := Φ p.1 p.2 y-β p.1 p.2-J p y
  have hV : IsOpen V := (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hzV : z ∈ V := ⟨hz,hzρ⟩
  have hS : UniqueDiffOn ℝ S := uniqueDiffOn_univ.prod hu
  have hRest : JetBound (n-i) S (fun p ↦ iteratedFDeriv ℝ i (r p) z)
      (max C 0*normalWeight i ‖z‖) := by
    refine ⟨mul_nonneg (le_max_right _ _) (normalWeight_nonneg _ hz.le),
      partial_iterated_smooth hS hV hzV hΦ.rest.smooth i,?_⟩
    intro k hk p hp
    have H := hΦ.rest.bound k i (by omega) p.1 p.2 hp.2 z hz hzρ
    simp only [pow_one] at H
    exact H.trans (by
      rw [mul_assoc]
      exact mul_le_mul (le_max_left _ _) (normal_radius_weight i hz (hzρ.le.trans hρ))
        (by positivity) (le_max_right _ _))
  have H := hRest.add (hJet.of_le_order (Nat.sub_le _ _)) hS
  rw [← add_mul] at H
  refine H.congr (fun p hp ↦ ?_)
  have hmap : MapsTo (freezeLeft (J := ℝ²) p) V (S ×ˢ V) := fun _ hy ↦ ⟨hp,hy⟩
  have hr := (hΦ.rest.smooth.comp (freezeLeft p).contDiff.contDiffOn hmap z hzV).contDiffAt (hV.mem_nhds hzV)
  have hj := (hJs.comp (freezeLeft p).contDiff.contDiffOn hmap z hzV).contDiffAt (hV.mem_nhds hzV)
  have he : (fun y ↦ Φ p.1 p.2 y-β p.1 p.2) = fun y ↦ r p y+J p y := by
    funext y
    dsimp [r]
    abel
  have hr' : ContDiffAt ℝ i (r p) z := hr.of_le (by simp)
  have hj' : ContDiffAt ℝ i (J p) z := hj.of_le (by simp)
  rw [he]
  exact fun_iteratedFDeriv_add_apply hr' hj' 

end GPFilament.StageSlow
