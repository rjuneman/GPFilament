/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.CycleFamilyExterior
public import GPFilament.Approximation.FarPhaseFamily
public import GPFilament.Approximation.NextWaveFamily
public import GPFilament.Approximation.TubeStepFamilyBounds
import GPFilament.Phase.IntegratedRest

/-! # Evolution of the exterior wave of a family of stages -/

@[expose] public noncomputable section

open Set Function Filter
open scoped ContDiff Topology

namespace GPFilament.CycleFamily

open CycleWave FarResidual
open FarSource (Field Smooth)
open FarSourceFamily (onJets_value)

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

theorem wave_bound_mono {T ε A A₁ B B₁ D D₁ : ℝ} {m n : ℕ} {F H a b : Field}
    (h : IsOuterWave ε T n A B D F H a b) (hm : m ≤ n) (ha : A ≤ A₁)
    (hb : B ≤ B₁) (hd : D ≤ D₁) : IsOuterWave ε T m A₁ B₁ D₁ F H a b :=
  ⟨h.smooth,h.initial,h.wave,h.amplitude,slab_mono h.value hm ha,
    fun j ↦ ⟨slab_mono (h.gradient j).1 hm ha,sobolev_mono (h.gradient j).2 hm ha⟩,
    ⟨slab_mono h.rate.1 hm ha,sobolev_mono h.rate.2 hm ha⟩,
    ⟨slab_mono h.size.1 hm hb,sobolev_mono h.size.2 hm hb⟩,
    ⟨slab_mono h.size_rate.1 hm hd,sobolev_mono h.size_rate.2 hm hd⟩⟩

set_option maxHeartbeats 1700000 in
theorem cycle_family_wave {L m₀ : ℝ} (hL : 0 < L) (hm : 0 < m₀) (M : ℕ → ℝ) :
    ∃ d > 0, ∀ ϱ ∈ Ioc 0 d, ∀ m q : ℕ, ∃ (n N p : ℕ) (C : ℝ),
      m ≤ n ∧ q ≤ n ∧ N+q ≤ n ∧ 0 ≤ C ∧
      ∀ {V : Set P} {ε T G A B β₀ : ℝ} {lam : ℝ × P → ℝ} {Γ f₁ f₂ γ g : ℝ → ℝ × P → ℝ³}
        {α β a b H₁ H₂ F₀ χ : P → Field} {U : P → ℝ³ → ℝ → ℂ},
      IsOpen V → Convex ℝ V → 0 < ε → ε ≤ 1/2 → 0 < T → 1 ≤ G → |Real.log ε| ≤ G →
      C*G^p*ε ≤ 1 → ε*(1+T) ≤ G → Real.log (2+T) ≤ G →
      0 ≤ A → A ≤ ε → B ≤ ε^2*G → B ≤ A*G → β₀ ≤ ε^2*G → β₀*B ≤ ε^3*A*G →
      let c := scale ε
      IsTubeFamily L (n+4) M m₀ (Icc 0 (c*T) ×ˢ V) lam Γ f₁ f₂ →
      (∀ v ∈ Icc 0 T ×ˢ V, Periodic (γ · v) L ∧ Periodic (g · v) L) →
      (∀ p ∈ V, CloseCurves ϱ c T (fun s t ↦ Γ s (t,p)) (fun s t ↦ γ s (t,p)) (fun s t ↦ g s (t,p))) →
      IsBoundedFamily n M (Icc 0 T ×ˢ V) γ → IsBoundedFamily n (fun _ ↦ A*G) (Icc 0 T ×ˢ V) g →
      IsBoundedFamily n (fun _ ↦ ε*G) (Icc 0 T ×ˢ V) (fun s v ↦ derivWithin (fun t ↦ γ s (t,v.2)) (Icc 0 T) v.1) →
      IsBoundedFamily n (fun _ ↦ ε*A*G) (Icc 0 T ×ˢ V) (fun s v ↦ derivWithin (fun t ↦ g s (t,v.2)) (Icc 0 T) v.1) →
      (∀ f ∈ ({α,β,a,b,H₂} : Set (P → Field)), IsSmoothSlabFamily V T f) →
      OnJets V q α (fun f ↦ ∀ i, HasSlabBound T n (ε*G) (slabDeriv f i)) →
      OnJets V q β (HasSlabBound T n β₀) →
      IsOuterWaveFamily V q ε T n A B (ε*A*G) F₀ H₂ a b →
      (∀ p ∈ V, IsExteriorWave L T ε (3/4*ϱ) (fun s t ↦ Γ s (t,p)) (fun s t ↦ γ s (t,p)) (α p) (β p) (H₁ p) (H₂ p) (a p)) →
      SmoothFamily V (c*T) U → IsSmoothSlabFamily V (c*T) χ →
      (∀ p ∈ V, ∀ x, ∀ t ∈ Icc 0 (c*T), U p x t = 0 →
        ∀ᶠ z in 𝓝[V ×ˢ univ ×ˢ Icc 0 (c*T)] (p,x,t), χ z.1 z.2.1 z.2.2 = 1) →
      (∀ p ∈ V, IsExteriorField L T c (2/3*ϱ) (fun s t ↦ Γ s (t,p)) (fun s t ↦ (γ+g) s (t,p)) ((α+a) p) ((β+b) p) (χ p) (U p)) →
      let H₁' : P → Field := fun p ↦ realResidual ε T c (χ p) (U p)
      let H₂' : P → Field := fun p ↦ imagResidual ε T c (χ p) (U p)
      let F : P → Field := fun p ↦ source ε T c (χ p) (U p)
      (∀ j ≤ q, ∀ p ∈ V, ∀ v : Fin j → P, (∀ i, ‖v i‖ ≤ 1) →
        ∀ k ≤ N, ∀ x, ∀ t ∈ Icc 0 T, (∃ s, ‖x - Γ s (c*t,p)‖ ≤ ϱ) →
        FarSource.jet T (paramJet V F j v p) k x t ≤ ε*A*G ∧
        FarSource.jet T (paramJet V H₂' j v p) k x t ≤ ε^2*A*G ∧
        FarSource.jet T (slabRate T (paramJet V H₂' j v p)) k x t ≤ ε^2*A*G) →
      let a' : P → Field := fun p ↦ kirchhoff (F p)
      let b' : P → Field := fun p x t ↦ (H₂' p x t + √2*ε*slabRate T (a' p) x t)/2
      IsSmoothSlabFamily V T F ∧ IsSmoothSlabFamily V T H₂' ∧
      IsSmoothSlabFamily V T a' ∧ IsSmoothSlabFamily V T b' ∧
      IsOuterWaveFamily V q ε T m (C*G^p*(√ε*A)) (C*G^p*(ε*√ε*A)) (C*G^p*(ε*√ε*A)) F H₂' a' b' ∧
      ∀ p ∈ V, IsExteriorWave L T ε (3/4*ϱ) (fun s t ↦ Γ s (t,p))
        (fun s t ↦ (γ+g) s (t,p)) ((α+a) p) ((β+b) p) (H₁' p) (H₂' p) (a' p) := by
  obtain ⟨d,hd,hCut⟩ := moving_cutoffs_family hL hm M
  obtain ⟨η,hη,hηc,hPhase⟩ := far_phase_family (P := P)
  refine ⟨d,hd,?_⟩
  intro ϱ hϱ m q
  let R := cycleBall M ϱ
  obtain ⟨N,pW,CW,hNext⟩ := next_wave_family hη hηc R m
  obtain ⟨pP,CP,hPhase⟩ := hPhase hL (half_pos hϱ.1) (cycleBall_pos M hϱ.1) M N q
  obtain ⟨pF,CF,hFar⟩ := far_source_family (P := P) N q
  obtain ⟨K,hK,hCut⟩ := hCut ϱ hϱ.1 hϱ.2 (N+6) q
  let n := m+N+q+6
  let K' := K+max 0 CP*K^pP
  let e := pP+1
  let s := pF+1+pW
  let C := 2*max 1 CW*(((N:ℝ)+2)*max 1 CF)*K'^s
  have hK₀ : 0 ≤ K := zero_le_one.trans hK
  have hK' : 1 ≤ K' := hK.trans (le_add_of_nonneg_right (by positivity))
  have hK'₀ : 0 ≤ K' := zero_le_one.trans hK'
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨n,N,e*s,C,by dsimp [n]; omega,by dsimp [n]; omega,by dsimp [n]; omega,hC,?_⟩
  intro V ε T G A B β₀ lam Γ f₁ f₂ γ g α β a b H₁ H₂ F₀ χ U hv hconv hε hε₂ hT hG hlog hsmall hl hlt
    hA hAe hBe hBA hβe hβB c hΓ hper hClose hγ hg hγt hgt hSm hαj hβj hOld hOldExt hU hχ hz hExt H₁' H₂' F hNear a' b'
  have hε₁ : ε < 1 := by linarith
  have hc : 0 < c := scale_pos hε hε₁
  have hc₁ : c ≤ 1 := scale_le_one hε hε₁
  have hcG : c ≤ ε*G := scale_le hε hlog
  have hG₀ : 0 ≤ G := zero_le_one.trans hG
  let Gcut := K*G
  let J := K'*G^e
  let E := ((N:ℝ)+2)*max 1 CF*J^(pF+1)
  let A₁ := E*A
  have hIH : G ≤ Gcut := le_mul_of_one_le_left (by positivity) hK
  have hJH : Gcut ≤ J := by
    refine mul_le_mul ?_ ?_ (by positivity) (zero_le_one.trans hK')
    · exact le_add_of_nonneg_right (by positivity)
    · simpa only [pow_one] using (pow_le_pow_right₀ hG (show 1 ≤ e by dsimp [e]; omega))
  have hGJ := hIH.trans hJH
  have hJ : 1 ≤ J := hG.trans hGJ
  have hJ₀ : 0 ≤ J := zero_le_one.trans hJ
  have hEC : 1 ≤ ((N:ℝ)+2)*max 1 CF :=
    one_le_mul_of_one_le_of_one_le (by linarith [Nat.cast_nonneg (α := ℝ) N]) (le_max_left _ _)
  have hE : J ≤ E := by
    have H := le_mul_of_one_le_left (show 0 ≤ J^(pF+1) by positivity) hEC
    have H' : J ≤ J^(pF+1) := by
      simpa only [pow_one] using (pow_le_pow_right₀ hJ (show 1 ≤ pF+1 by omega))
    exact H'.trans H
  have hA₁ : 0 ≤ A₁ := by positivity
  have hGA : A*G ≤ A₁ := (mul_le_mul_of_nonneg_left (hGJ.trans hE) hA).trans_eq (mul_comm _ _)
  have hEq : C*G^(e*s) = 2*max 1 CW*J^pW*E := by
    calc
      _ = 2*max 1 CW*(((N:ℝ)+2)*max 1 CF)*J^s := by
        dsimp only [C,J]
        rw [mul_pow,← pow_mul]
        ring
      _ = _ := by
        dsimp only [s,E]
        rw [pow_add J (pF+1) pW]
        ring
  have hEB : E ≤ C*G^(e*s) := by
    rw [hEq]
    apply le_mul_of_one_le_left (by positivity)
    have h := le_mul_of_one_le_left (show 0 ≤ J^pW by positivity)
      (show 1 ≤ 2*max 1 CW by linarith [le_max_left 1 CW])
    exact (one_le_pow₀ hJ).trans h
  have hεJ : ε*J ≤ 1 := calc
    _ = J*ε := mul_comm _ _
    _ ≤ _ := (mul_le_mul_of_nonneg_right (hE.trans hEB) hε.le).trans hsmall
  have hεI : ε*Gcut ≤ 1 := (mul_le_mul_of_nonneg_left hJH hε.le).trans hεJ
  have hAI : A*Gcut ≤ 1 := (mul_le_mul_of_nonneg_right hAe (by positivity)).trans hεI
  obtain ⟨χ₁,ζ,hχ₁,hζ,hcuts,_,hζj⟩ := hCut hv hconv hc hc₁ hT
    (PhaseKernel.IsTubeFamily.of_le hΓ (by dsimp [n]; omega))
  have hζj' : OnJets V q ζ (fun f ↦ HasSlabBound T (N+6) Gcut f ∧ HasSlabBound T (N+6) (ε*Gcut) (slabRate T f)) := by
    intro j hj p hp v hv'
    obtain ⟨H₁,H₂⟩ := hζj j hj p hp v hv'
    exact ⟨slab_mono H₁ le_rfl (le_mul_of_one_le_right hK₀ hG),
      slab_mono H₂ le_rfl ((mul_le_mul_of_nonneg_right hcG hK₀).trans_eq (by unfold Gcut; ring))⟩
  have hSep (p : P) (hp : p ∈ V) (x : ℝ³) (t : ℝ) (ht : t ∈ Icc 0 T) (hx : ζ p x t ≠ 0) :=
    curve_separation (hClose p hp) (by linarith [hϱ.1] : ϱ/2 ≤ 91/120*ϱ-ϱ/16) ht
      (fun z ↦ ((hcuts p hp).far_zero x t ht hx z).le)
  have hI : 1 ≤ Gcut := hG.trans hIH
  have hφ := hPhase hv hconv hε hT hI hA hεI hAI hper
    (CurveStep.finite_family_mono hγ (by dsimp [n]; omega) (fun _ _ ↦ le_rfl))
    (CurveStep.finite_family_mono hg (by dsimp [n]; omega) (fun _ _ ↦ mul_le_mul_of_nonneg_left hIH hA))
    (CurveStep.finite_family_mono hγt (by dsimp [n]; omega) (fun _ _ ↦ mul_le_mul_of_nonneg_left hIH hε.le))
    (CurveStep.finite_family_mono hgt (by dsimp [n]; omega) (fun _ _ ↦ mul_le_mul_of_nonneg_left hIH (by positivity)))
    hζ hζj' hSep (fun p hp ↦ (hcuts p hp).far_ball)
  obtain ⟨hWs,hΦ,hΦb,dip,R₁,hdip,hR,hdipb,hRId,hRb⟩ := hφ
  let W : P → ℝ³ → ℝ → ℝ³ := fun p x t ↦ ζ p x t • velocity L (fun s t ↦ γ s (t,p)) x t
  let Φ : P → Field := fun p x t ↦ ζ p x t * increment L (fun s t ↦ γ s (t,p)) (fun s t ↦ g s (t,p)) x t
  let MD : P → Field := fun p x t ↦ ∑ i, dip i p t * fderiv ℝ (newtonPotential η) x (EuclideanSpace.single i 1)
  have hPJ : CP*Gcut^pP ≤ J := by
    have H : CP*Gcut^pP ≤ (max 0 CP*K^pP)*G^pP := by
      simp only [Gcut,mul_pow,← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right 0 CP) (by positivity)) (by positivity)
    exact H.trans (mul_le_mul (le_add_of_nonneg_left (le_trans zero_le_one hK))
      (pow_le_pow_right₀ hG (Nat.le_succ _)) (by positivity) (zero_le_one.trans hK'))
  have hSlab : N+4 ≤ n := by dsimp [n]; omega
  have hWave (j : ℕ) (hj : j ≤ q) (p : P) (hp : p ∈ V) (v : Fin j → P) (hv' : ∀ i, ‖v i‖ ≤ 1) :=
    wave_bound_mono (hOld j hj p hp v hv') hSlab le_rfl le_rfl
      (mul_le_mul_of_nonneg_left hGJ (mul_nonneg hε.le hA))
  have hSrcSm : ∀ f ∈ ({α,β,a,b,Φ,R₁} : Set (P → Field)), IsSmoothSlabFamily V T f := by
    intro f hf
    simp only [mem_insert_iff,mem_singleton_iff] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [hSm _ (by simp),hSm _ (by simp),hSm _ (by simp),hSm _ (by simp),hΦ,hR]
  have hΦb' : OnJets V q Φ (fun f ↦ (∀ i, HasCubicDecay T (N+4) (A*J) (slabDeriv f i)) ∧
      ∀ k ≤ N+4, ∀ x, ∀ t ∈ Icc 0 T, ‖iteratedFDerivWithin ℝ k (uncurry (slabRate T f)) (slab T) (x,t)‖ ≤
        ε*A*J*(1+‖x‖^2)⁻¹) := by
    intro j hj p hp v hv'
    obtain ⟨h₁,h₂⟩ := hΦb j hj p hp v hv'
    have hh : CP*Gcut^pP*(ε*A) ≤ ε*A*J :=
      (mul_le_mul_of_nonneg_right hPJ (mul_nonneg hε.le hA)).trans_eq (mul_comm _ _)
    exact ⟨fun i ↦ cubic_mono (h₁ i) le_rfl ((mul_le_mul_of_nonneg_right hPJ hA).trans_eq (mul_comm _ _)),
      fun k hk x t ht ↦ (h₂ k hk x t ht).trans (mul_le_mul_of_nonneg_right hh (by positivity))⟩
  have hRb' : OnJets V q R₁ (HasCubicDecay T N (ε*A*J)) := by
    intro j hj p hp v hv'
    exact cubic_mono (hRb j hj p hp v hv') le_rfl
      ((mul_le_mul_of_nonneg_right hPJ (mul_nonneg hε.le hA)).trans_eq (mul_comm _ _))
  obtain ⟨_,hHfar,hHfarj,F₁,F₂,hF₁,hF₂,hSplit,hF₁bd,hF₂bd⟩ :=
    hFar (W := W) (D := MD) hv hconv hε hε₁.le hT hJ hεJ hA hAe
      (hBe.trans (mul_le_mul_of_nonneg_left hGJ (sq_nonneg _)))
      (hBA.trans (mul_le_mul_of_nonneg_left hGJ hA))
      (hβe.trans (mul_le_mul_of_nonneg_left hGJ (sq_nonneg _)))
      (hβB.trans (mul_le_mul_of_nonneg_left hGJ (by positivity)))
      (fun i ↦ (hWs i).1) hSrcSm
      (fun i j hj p hp v hv' ↦ cubic_mono ((hWs i).2 j hj p hp v hv') le_rfl hPJ)
      (fun j hj p hp v hv' i ↦ slab_mono (hαj j hj p hp v hv' i) hSlab (mul_le_mul_of_nonneg_left hGJ hε.le))
      (fun j hj p hp v hv' ↦ slab_mono (hβj j hj p hp v hv') hSlab le_rfl)
      (fun j hj p hp v hv' ↦ ⟨(hWave j hj p hp v hv').gradient,(hWave j hj p hp v hv').rate⟩)
      (fun j hj p hp v hv' ↦ ⟨(hWave j hj p hp v hv').size.1,(hWave j hj p hp v hv').size.2,
        (hWave j hj p hp v hv').size_rate.1,(hWave j hj p hp v hv').size_rate.2⟩)
      hΦb' hRId hRb'
  let Hfar : P → Field := fun p ↦ farImag ε T (W p) (α p) (β p) (a p) (b p) (Φ p)
  have hEF : CF*J^pF ≤ E := calc
    _ ≤ max 1 CF*J^pF := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
    _ ≤ max 1 CF*J^(pF+1) := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hJ (Nat.le_succ _)) (by positivity)
    _ ≤ E := by
      unfold E
      rw [mul_assoc]
      exact le_mul_of_one_le_left (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) N])
  have hFnum : CF*J^pF*(ε*A) ≤ ε*A₁ :=
    (mul_le_mul_of_nonneg_right hEF (by positivity)).trans_eq (by unfold A₁; ring)
  have hHnum : CF*J^pF*(ε^2*A) ≤ ε^2*A₁ :=
    (mul_le_mul_of_nonneg_right hEF (by positivity)).trans_eq (by unfold A₁; ring)
  obtain ⟨hRes,_,hH₂',hF⟩ := family_cut_fields_smooth hε hT hc hv.uniqueDiffOn hU hχ hz
  have hΓs (p : P) (hp : p ∈ V) := family_slab_slice hΓ.curve.smooth hp
  have hpΓ (p : P) (hp : p ∈ V) (t : ℝ) (ht : t ∈ Icc 0 (c*T)) := (hΓ.periodic (t,p) ⟨ht,hp⟩).1
  have hTail := family_tail_identity hL hε hε₁ hT hϱ.1 hΓs hpΓ hγ.smooth hg.smooth hper hClose hSm
    (fun p hp ↦ (TubeStep.family_wave_zero hOld p hp).amplitude) hOldExt hExt
    (fun p hp ↦ slice_smooth_family hRes hp) (fun p hp ↦ (hcuts p hp).far_one)
    (fun p hp x t ht hx i ↦ (by linarith [hϱ.1] : 13/15*ϱ < 7/8*ϱ).trans ((hcuts p hp).near_one x t ht hx i))
    (show IsSmoothSlabFamily V T Φ from hΦ)
  have hext (p : P) (hp : p ∈ V) (x : ℝ³) (t : ℝ) (ht : t ∈ Icc 0 T) (hx : χ₁ p x t ≠ 1) :
      F p x t = F₁ p x t + MD p x t + F₂ p x t ∧ H₂' p x t = Hfar p x t :=
    let H := hTail p hp x t ht hx
    ⟨H.1.trans (hSplit p hp x t ht),H.2⟩
  have hsm (f : P → Field) (hf : f ∈ ({χ₁,F,F₁,F₂,H₂',Hfar} : Set (P → Field))) :
      IsSmoothSlabFamily V T f := by
    simp only [mem_insert_iff,mem_singleton_iff] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [hχ₁,hF,hF₁,hF₂,hH₂',hHfar]
  have hnear (j : ℕ) (hj : j ≤ q) (p : P) (hp : p ∈ V) (v : Fin j → P) (hv' : ∀ i, ‖v i‖ ≤ 1)
      (k : ℕ) (hk : k ≤ N) (x : ℝ³) (t : ℝ) (ht : t ∈ Icc 0 T) (hx : (x,t) ∈ tsupport (uncurry (χ₁ p))) :
      FarSource.jet T (paramJet V F j v p) k x t ≤ ε*A₁ ∧
      FarSource.jet T (paramJet V H₂' j v p) k x t ≤ ε^2*A₁ ∧
      FarSource.jet T (slabRate T (paramJet V H₂' j v p)) k x t ≤ ε^2*A₁ := by
    obtain ⟨H₁,H₂,H₃⟩ := hNear j hj p hp v hv' k hk x t ht ((hcuts p hp).support x t ht hx).2
    have h₁ := (mul_le_mul_of_nonneg_left hGA hε.le)
    have h₂ := (mul_le_mul_of_nonneg_left hGA (sq_nonneg ε))
    exact ⟨H₁.trans (by simpa only [mul_assoc] using h₁),H₂.trans (by simpa only [mul_assoc] using h₂),
      H₃.trans (by simpa only [mul_assoc] using h₂)⟩
  have hHfarb : OnJets V q Hfar (fun f ↦ HasSlabBound T N (ε^2*A₁) f ∧ HasSobolevBound T N (ε^2*A₁) f ∧
      HasSlabBound T N (ε^2*A₁) (slabRate T f) ∧ HasSobolevBound T N (ε^2*A₁) (slabRate T f)) := by
    intro j hj p hp v hv'
    obtain ⟨H₁,H₂⟩ := hHfarj j hj p hp v hv'
    have Hs := (hHfar.paramJet hv.uniqueDiffOn hT j v).slice hp
    have Hrate := ((FarSource.weighted_of_slab Hs H₁).rate hT).slabBound
    have HrateS := ((FarSource.square_of_sobolev hT Hs H₂).rate hT).sobolevBound hT
    have hRate : ((N:ℝ)+2)*(CF*J^pF*(ε^2*A)) ≤ ε^2*A₁ := by
      calc
        _ ≤ ((N:ℝ)+2)*(max 1 CF*J^(pF+1)*(ε^2*A)) := by
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
            (mul_le_mul (le_max_right _ _) (pow_le_pow_right₀ hJ (Nat.le_succ _))
              (by positivity) (by positivity)) (by positivity)) (by positivity)
        _ = _ := by unfold A₁ E; ring
    exact ⟨slab_mono H₁ (Nat.le_succ _) hHnum,sobolev_mono H₂ (Nat.le_succ _) hHnum,
      slab_mono Hrate le_rfl hHnum,
      sobolev_mono HrateS le_rfl (by push_cast; simpa only [add_assoc,one_add_one_eq_two] using hRate)⟩
  obtain ⟨ha',hb',hw⟩ :=
    hNext (G := J) (A := A₁) (h := ε^2*A₁) (h' := ε^2*A₁) hv hconv hε hε₁.le hT hJ
      (hl.trans hGJ) (hlt.trans hGJ) hA₁ (by positivity) (by positivity) hsm hdip
      (fun p hp ↦ ⟨slab_mono (hcuts p hp).near_bound (by omega)
        ((le_mul_of_one_le_right (zero_le_one.trans hK) hG).trans hJH),
        fun x t ht hx ↦ ((hcuts p hp).support x t ht hx).1⟩) hnear hext
      (fun j hj p hp v hv' ↦ cubic_mono (hF₁bd j hj p hp v hv') le_rfl hFnum)
      (fun j hj p hp v hv' ↦ sobolev_mono (hF₂bd j hj p hp v hv') le_rfl hHnum)
      (fun i j hj p hp v hv' k hk t ht ↦ (hdipb i j hj p hp v hv' k (by omega) t ht).trans
        ((mul_le_mul_of_nonneg_right (hPJ.trans hE) (by positivity)).trans_eq (by unfold A₁; ring))) hHfarb
  have hsqrt : ε ≤ √ε := (Real.le_sqrt hε.le hε.le).mpr (by nlinarith)
  have hBudget : CW*J^pW*(ε^2*A₁+ε*(√ε*A₁)) ≤ C*G^(e*s)*(ε*√ε*A) := by
    rw [hEq]
    calc
      _ ≤ max 1 CW*J^pW*(ε^2*A₁+ε*(√ε*A₁)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) (by positivity)
      _ ≤ max 1 CW*J^pW*(2*(ε*√ε)*A₁) := by
        have h := mul_le_mul_of_nonneg_left hsqrt (show 0 ≤ ε*A₁ by positivity)
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        nlinarith only [h]
      _ = _ := by unfold A₁; ring
  have hPhaseBudget : CW*J^pW*(√ε*A₁) ≤ C*G^(e*s)*(√ε*A) := by
    rw [hEq]
    have h : CW ≤ 2*max 1 CW := by linarith [le_max_left 1 CW,le_max_right 1 CW]
    calc
      _ ≤ (2*max 1 CW)*J^pW*(√ε*A₁) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h (by positivity)) (by positivity)
      _ = _ := by unfold A₁; ring
  refine ⟨hF,hH₂',ha',hb',fun j hj p hp v hv' ↦
    wave_bound_mono (hw j hj p hp v hv') le_rfl hPhaseBudget hBudget hBudget,?_⟩
  intro p hp
  have hγ' := family_slab_slice hγ.smooth hp
  have hg' := family_slab_slice hg.smooth hp
  have hper' (t : ℝ) (ht : t ∈ Icc 0 T) := hper (t,p) ⟨ht,hp⟩
  have hav (x : ℝ³) (t : ℝ) (ht : t ∈ Icc 0 T)
      (hx : Exterior (fun s t ↦ Γ s (t,p)) c (3/4*ϱ) x t) (s : ℝ) :
      x ≠ (γ+g) s (t,p) := by
    have H := curve_separation (hClose p hp) (by linarith [hϱ.1] : ϱ/2 ≤ 3/4*ϱ-ϱ/16) ht hx s 1 (right_mem_Icc.mpr zero_le_one)
    simpa only [Pi.add_apply,one_smul] using (sub_ne_zero.mp (norm_pos_iff.mp ((half_pos hϱ.1).trans_le H)))
  exact exterior_wave_of_cut hL hε hε₁ hT (r := 2/3*ϱ) (r' := 3/4*ϱ) (by linarith [hϱ.1])
    (hΓs p hp) (hpΓ p hp) (hγ'.add hg') (fun t ht ↦ (hper' t ht).1.add (hper' t ht).2) hav
    (((hSm α (by simp)).slice hp).add ((hSm a (by simp)).slice hp))
    (((hSm β (by simp)).slice hp).add ((hSm b (by simp)).slice hp))
    (slice_smooth_family hU hp) (hχ.slice hp) (fun x t ht ↦ slice_field_zero hz hp x t ht) (hExt p hp)
    (TubeStep.family_wave_zero hw p hp).wave

end GPFilament.CycleFamily

end
