/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.SeedFamilyFar
public import GPFilament.Approximation.CycleFamilyWave
public import GPFilament.Approximation.SeedWaveExterior

/-! # The initial outer wave, with derivatives in the initial graphs -/

@[expose] public noncomputable section

open Set Metric Function Filter MeasureTheory
open scoped ContDiff Topology Matrix

namespace GPFilament.SeedFamily

open PhaseKernel TubeStep GPFilament.CycleFamily CycleWave FarSource FarResidual
open FarPhase (Bounds density density_smooth density_compact)
open SlowExterior (dipole)

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

theorem cutoff_joint_bound {V : Set P} {T B : ℝ} {n : ℕ} {f : P → Field}
    (ho : IsOpen V) (hT : 0 < T) (hB : 0 ≤ B)
    (hf : IsSmoothSlabFamily V T f) (h : OnJets V n f (HasSlabBound T n B)) :
    Bounds n (univ ×ˢ (Icc 0 T ×ˢ V)) (uncurry fun x (v : ℝ × P) ↦ f v.2 x v.1)
      (fun _ ↦ (2:ℝ)^n*B) := by
  let A := ((LinearIsometryEquiv.prodAssoc ℝ ℝ³ ℝ P).symm.trans
    (LinearIsometryEquiv.prodComm ℝ (ℝ³ × ℝ) P)).toContinuousLinearEquiv.toContinuousLinearMap
  have hA : ‖A‖ ≤ 1 := A.opNorm_le_bound zero_le_one fun z ↦ by
    change ‖(z.2.2,z.1,z.2.1)‖ ≤ 1*‖z‖
    simp only [one_mul,Prod.norm_def]
    exact max_le ((le_max_right _ _).trans (le_max_right _ _))
      (max_le (le_max_left _ _) ((le_max_left _ _).trans (le_max_right _ _)))
  have hb := TubeStep.joint_jet_of_onJets ho hT hf n hB h
  have hu : UniqueDiffOn ℝ V := ho.uniqueDiffOn
  exact Bounds.ofJetBound (hb.affine A.toContinuousAffineMap
    (hu.prod (uniqueDiffOn_univ.prod (uniqueDiffOn_Icc hT)))
    (uniqueDiffOn_univ.prod ((uniqueDiffOn_Icc hT).prod hu))
    (fun z hz ↦ ⟨hz.2.2,hz.1,hz.2.1⟩) hA)

private theorem sobolev_zero {T B : ℝ} {N : ℕ} (hB : 0 ≤ B) : HasSobolevBound T N B 0 := by
  refine ⟨hB,fun k _ t _ ↦ ?_⟩
  have H (x : ℝ³) : jet T 0 k x t = 0 := by
    change ‖iteratedFDerivWithin ℝ k (fun _ : ℝ³ × ℝ ↦ (0:ℝ)) (FarSource.slab T) (x,t)‖ = 0
    by_cases hk : k = 0
    · subst k
      simp
    · rw [iteratedFDerivWithin_const_of_ne hk,Pi.zero_apply,norm_zero]
  change Integrable (fun x ↦ jet T 0 k x t ^ 2) ∧ (∫ x, jet T 0 k x t ^ 2) ≤ B^2
  simpa [H] using (sq_nonneg B)

private theorem paramJet_zero (V : Set P) (j : ℕ) (v : Fin j → P) (p : P) :
    paramJet V (0 : P → Field) j v p = 0 := by
  funext x t
  change iteratedFDerivWithin ℝ j (fun _ : P ↦ (0:ℝ)) V p v = 0
  cases j with
  | zero => simp
  | succ j => simp [iteratedFDerivWithin_const_of_ne (Nat.succ_ne_zero j)]

set_option maxHeartbeats 1700000 in
theorem seed_wave_family {L m₀ : ℝ} (hL : 0 < L) (hm : 0 < m₀) (M : ℕ → ℝ) :
    ∃ d > 0, ∀ ϱ ∈ Ioc 0 d, ∀ m q : ℕ, ∃ (n N p : ℕ) (C : ℝ), 0 ≤ C ∧
      ∀ {V : Set P} {ε T G : ℝ} {lam : ℝ × P → ℝ} {Γ f₁ f₂ : ℝ → ℝ × P → ℝ³}
        {χ : P → Field} {U : P → ℝ³ → ℝ → ℂ},
      IsOpen V → Convex ℝ V → 0 < ε → ε ≤ 1/2 → 0 < T → 1 ≤ G → |Real.log ε| ≤ G →
      ε*(1+T) ≤ G → Real.log (2+T) ≤ G →
      let c := scale ε
      let γ (s : ℝ) (v : ℝ × P) := Γ s (c*v.1,v.2)
      IsTubeFamily L n M m₀ (Icc 0 (c*T) ×ˢ V) lam Γ f₁ f₂ →
      SmoothFamily V (c*T) U → IsSmoothSlabFamily V (c*T) χ →
      (∀ p ∈ V, ∀ x, ∀ t ∈ Icc 0 (c*T), U p x t = 0 →
        ∀ᶠ z in 𝓝[V ×ˢ univ ×ˢ Icc 0 (c*T)] (p,x,t), χ z.1 z.2.1 z.2.2 = 1) →
      (∀ p ∈ V, IsExteriorField L T c (2/3*ϱ) (fun s t ↦ Γ s (t,p)) (fun s t ↦ γ s (t,p)) 0 0 (χ p) (U p)) →
      let H₁ : P → Field := fun p ↦ realResidual ε T c (χ p) (U p)
      let H₂ : P → Field := fun p ↦ imagResidual ε T c (χ p) (U p)
      let F : P → Field := fun p ↦ source ε T c (χ p) (U p)
      (∀ j ≤ q, ∀ p ∈ V, ∀ v : Fin j → P, (∀ i, ‖v i‖ ≤ 1) →
        ∀ k ≤ N, ∀ x, ∀ t ∈ Icc 0 T, (∃ s, ‖x - γ s (t,p)‖ ≤ ϱ) →
        jet T (paramJet V F j v p) k x t ≤ ε^2*G ∧
        jet T (paramJet V H₂ j v p) k x t ≤ ε^2*G ∧
        jet T (slabRate T (paramJet V H₂ j v p)) k x t ≤ ε^3*G) →
      let a : P → Field := fun p ↦ kirchhoff (F p)
      let b : P → Field := fun p x τ ↦ (H₂ p x τ + √2*ε*slabRate T (a p) x τ)/2
      IsSmoothSlabFamily V T F ∧ IsSmoothSlabFamily V T H₂ ∧ IsSmoothSlabFamily V T a ∧
      IsSmoothSlabFamily V T b ∧
      IsOuterWaveFamily V q ε T m (C*G^p*(ε*√ε)) (C*G^p*ε^2) (C*G^p*(ε^2*√ε)) F H₂ a b ∧
      (∀ p ∈ V, IsExteriorWave L T ε (3/4*ϱ) (fun s t ↦ Γ s (t,p)) (fun s t ↦ γ s (t,p)) 0 0 (H₁ p) (H₂ p) (a p)) := by
  obtain ⟨d,hd,hCut⟩ := moving_cutoffs_family hL hm M
  refine ⟨d,hd,?_⟩
  intro ϱ hϱ m q
  let R := cycleBall M ϱ
  obtain ⟨N,pW,CW,hNext⟩ := next_wave_family density_smooth density_compact R m
  let l := N+q+1
  obtain ⟨K,hK,hCut⟩ := hCut ϱ hϱ.1 hϱ.2 l l
  let Z := (2:ℝ)^l*K
  have hK₀ : 0 ≤ K := zero_le_one.trans hK
  obtain ⟨C₀,hC₀,hFar⟩ := slow_family_exterior_source (P := P)
    hL (half_pos hϱ.1) (cycleBall_pos M hϱ.1) M N q Z (by positivity)
  let n := l+l+4
  let D := max 1 C₀
  let W := |CW| * K^pW*D
  let C := 1+2*W
  have hW : 0 ≤ W := by dsimp [W,D]; positivity
  have hWC : W ≤ C := by dsimp [C]; linarith
  have hWC₂ : 2*W ≤ C := by dsimp [C]; linarith
  refine ⟨n,N,pW+2,C,by dsimp [C]; positivity,?_⟩
  intro V ε T G lam Γ f₁ f₂ χ U ho hv hε hε₂ hT hG hlog hlen hlogT c γ hTube hU hχ hz hE H₁ H₂ F hNear a b
  have hε₁ : ε < 1 := by linarith
  have hc : 0 < c := scale_pos hε hε₁
  have hc₁ : c ≤ 1 := scale_le_one hε hε₁
  have hT₀ := mul_pos hc hT
  have hG₀ : 0 ≤ G := zero_le_one.trans hG
  let S := D*G^2
  let Gwave := K*G
  let A := ε*S
  let B₀ := ε^2*S
  let B₁ := ε^3*S
  have hD₁ : 1 ≤ D := le_max_left _ _
  have hD₀ : 0 ≤ D := zero_le_one.trans hD₁
  have hGI : G ≤ Gwave := le_mul_of_one_le_left hG₀ hK
  have hI : 1 ≤ Gwave := hG.trans hGI
  have hGS : G ≤ S := (by rw [pow_two]; exact le_mul_of_one_le_right hG₀ hG : G ≤ G^2).trans
    (le_mul_of_one_le_left (sq_nonneg G) hD₁)
  have hCS : C₀*G^2 ≤ S := mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg G)
  have hS₀ : 0 ≤ S := hG₀.trans hGS
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hB₀ : 0 ≤ B₀ := by dsimp [B₀]; positivity
  have hB₁ : 0 ≤ B₁ := by dsimp [B₁]; positivity
  obtain ⟨χ₁,_,hχ₁,_,hCutF,_,_⟩ := hCut ho hv hc hc₁ hT hTube
  have hTube₁ : IsTubeFamily L n M m₀ (Icc 0 (1*(c*T)) ×ˢ V) lam Γ f₁ f₂ := by simpa only [one_mul] using hTube
  obtain ⟨_,ζ,_,hζ,hCutS,_,hζJ⟩ := hCut ho hv zero_lt_one le_rfl hT₀ hTube₁
  have hζb := cutoff_joint_bound ho hT₀ hK₀ hζ (fun j hj p hp v hv ↦ (hζJ j hj p hp v hv).1)
  have hsep (p : P) (hp : p ∈ V) (x : ℝ³) (t : ℝ) (ht : t ∈ Icc 0 (c*T)) (hx : ζ p x t ≠ 0) (s : ℝ) :
      ϱ/2 ≤ ‖x - Γ s (t,p)‖ := by
    have H := (hCutS p hp).far_zero x t ht hx s
    rw [one_mul] at H
    linarith [hϱ.1]
  have hper (v : ℝ × P) (hv : v ∈ Icc 0 (c*T) ×ˢ V) := (hTube.periodic v hv).1
  obtain ⟨hH',hH'b,dip,F₁,hdip,hF₁,hdipB,hF₁b,hSplit⟩ := hFar ho hv hε hε₂ hT hG hlog hper
    (CurveStep.finite_family_mono hTube.curve (by dsimp [n,l]; omega) (fun _ _ ↦ le_rfl)) hζb hsep
    (fun p hp ↦ (hCutS p hp).far_ball)
  obtain ⟨_,_,hHs,hFs⟩ := family_cut_fields_smooth hε hT hc ho.uniqueDiffOn hU hχ hz
  let H' (p : P) (x : ℝ³) (t : ℝ) :=
    ζ p x (c*t)*slowImag L (c*T) ε (fun s t ↦ Γ s (t,p)) x (c*t)
  have hBε : ε*A = B₀ := by dsimp [A,B₀]; ring
  have hS₂ : C₀*G^2*ε^2 ≤ B₀ := by dsimp only [B₀]; rw [mul_comm (ε^2) S]; gcongr
  have hS₃ : C₀*G^2*ε^3 ≤ B₁ := by dsimp only [B₁]; rw [mul_comm (ε^3) S]; gcongr
  have hNear' (j : ℕ) (hj : j ≤ q) (p : P) (hp : p ∈ V) (v : Fin j → P) (hv : ∀ i, ‖v i‖ ≤ 1)
      (k : ℕ) (hk : k ≤ N) (x : ℝ³) (τ : ℝ) (ht : τ ∈ Icc 0 T)
      (hx : (x,τ) ∈ tsupport (uncurry (χ₁ p))) :
      jet T (paramJet V F j v p) k x τ ≤ ε*A ∧ jet T (paramJet V H₂ j v p) k x τ ≤ B₀ ∧
      jet T (slabRate T (paramJet V H₂ j v p)) k x τ ≤ B₁ := by
    have H := hNear j hj p hp v hv k hk x τ ht ((hCutF p hp).support x τ ht hx).2
    have h₀ := mul_le_mul_of_nonneg_left hGS (sq_nonneg ε)
    exact ⟨H.1.trans (h₀.trans_eq hBε.symm),H.2.1.trans h₀,
      H.2.2.trans (mul_le_mul_of_nonneg_left hGS (pow_nonneg hε.le 3))⟩
  have hΓs (p : P) (hp : p ∈ V) :
      ContDiffOn ℝ ∞ (fun z : ℝ × ℝ ↦ Γ z.1 (z.2,p)) (univ ×ˢ Icc 0 (c*T)) :=
    hTube.curve.smooth.comp (show ContDiffOn ℝ ∞ (fun z : ℝ × ℝ ↦ (z.1,z.2,p)) _ by fun_prop)
      (fun _ hz ↦ ⟨hz.1,hz.2,hp⟩)
  have hExt (p : P) (hp : p ∈ V) (x : ℝ³) (τ : ℝ) (ht : τ ∈ Icc 0 T) (hx : χ₁ p x τ ≠ 1) :
      F p x τ = F₁ p x τ + (∑ j, dip j p τ * dipole j x) + (0: P → Field) p x τ ∧
        H₂ p x τ = H' p x τ := by
    have he := (hCutF p hp).near_one x τ ht hx
    have ht' := FarResidual.mul_mem hc ht
    have hz' : ζ p x (c*τ) = 1 := by
      apply (hCutS p hp).far_one x (c*τ) ht'
      intro s
      rw [one_mul]
      linarith [he s,hϱ.1]
    obtain ⟨hImag,hSource⟩ := SeedWave.slow_cut_agrees (ε := ε)
      hL hc hT (by linarith [hϱ.1] : 0 < 2/3*ϱ)
      (Γ := fun s t ↦ Γ s (t,p)) (χ := χ p) (U := U p) (hΓs p hp) (fun t ht ↦ hper (t,p) ⟨ht,hp⟩) (hE p hp) x (c*τ) ht'
      (fun s ↦ (by linarith [hϱ.1] : 2/3*ϱ < 7/8*ϱ).trans (he s))
    constructor
    · have h := hSplit p hp x τ ht
      rw [hz',one_mul] at h
      change cutSource ε (c*T) (χ p) (U p) x (c*τ) = _
      rw [hSource,h]
      simp only [Pi.zero_apply,add_zero]
      exact add_comm _ _
    · change _ = ζ p x (c*τ)*slowImag L (c*T) ε (fun s t ↦ Γ s (t,p)) x (c*τ)
      rw [hz',one_mul]
      exact hImag
  have hSm : ∀ f ∈ ({χ₁,F,F₁,0,H₂,H'} : Set (P → Field)), IsSmoothSlabFamily V T f := by
    intro f hf
    simp only [mem_insert_iff,mem_singleton_iff] at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl|rfl
    exacts [hχ₁,hFs,hF₁,contDiffOn_const,hHs,hH']
  obtain ⟨ha,hb,hWave⟩ := hNext (G := Gwave) (A := A) (h := B₀) (h' := B₁) ho hv hε hε₁.le hT hI
    (hlen.trans hGI) (hlogT.trans hGI) hA hB₀ hB₁ hSm hdip
    (fun p hp ↦ ⟨slab_mono (hCutF p hp).near_bound (by dsimp [l]; omega) (le_mul_of_one_le_right hK₀ hG),
      fun x t ht hx ↦ ((hCutF p hp).support x t ht hx).1⟩) hNear' hExt
    (fun j hj p hp v hv ↦ cubic_mono (hF₁b j hj p hp v hv) le_rfl (hS₂.trans_eq hBε.symm))
    (fun j hj p hp v hv ↦ by
      rw [paramJet_zero]
      exact sobolev_zero (by positivity))
    (fun i j hj p hp v hv k hk t ht ↦ (hdipB i j hj p hp v hv k hk t ht).trans (hS₂.trans_eq hBε.symm))
    (fun j hj p hp v hv ↦ let H := hH'b j hj p hp v hv
      ⟨slab_mono H.1 le_rfl hS₂,sobolev_mono H.2.1 le_rfl hS₂,
        slab_mono H.2.2.1 le_rfl hS₃,sobolev_mono H.2.2.2 le_rfl hS₃⟩)
  have hConst (u : ℝ) (hu : 0 ≤ u) : CW*Gwave^pW*(S*u) ≤ W*G^(pW+2)*u := by
    calc
      _ ≤ |CW| * Gwave^pW*(S*u) := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_abs_self _) (pow_nonneg (hG₀.trans hGI) _)) (mul_nonneg hS₀ hu)
      _ = _ := by simp only [Gwave,S,W,mul_pow,pow_add]; ring
  have hPhase : CW*Gwave^pW*(√ε*A) ≤ C*G^(pW+2)*(ε*√ε) := by
    calc
      _ = CW*Gwave^pW*(S*(ε*√ε)) := by dsimp [A]; ring
      _ ≤ W*G^(pW+2)*(ε*√ε) := hConst _ (by positivity)
      _ ≤ _ := by gcongr
  have hroot₁ : √ε ≤ 1 := Real.sqrt_le_one.mpr hε₁.le
  have hrootε : ε ≤ √ε := (Real.le_sqrt hε.le hε.le).mpr (by nlinarith)
  have hε₃ : ε^3 ≤ ε^2*√ε := by
    rw [pow_succ]
    exact mul_le_mul_of_nonneg_left hrootε (sq_nonneg ε)
  have hAmp : CW*Gwave^pW*(B₀+ε*(√ε*A)) ≤ C*G^(pW+2)*ε^2 := by
    have H := mul_le_of_le_one_right (sq_nonneg ε) hroot₁
    calc
      _ = CW*Gwave^pW*(S*(ε^2+ε^2*√ε)) := by dsimp [A,B₀]; ring
      _ ≤ W*G^(pW+2)*(ε^2+ε^2*√ε) := hConst _ (by positivity)
      _ ≤ W*G^(pW+2)*(2*ε^2) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = (2*W)*G^(pW+2)*ε^2 := by ring
      _ ≤ _ := by gcongr
  have hAmpRate : CW*Gwave^pW*(B₁+ε*(√ε*A)) ≤ C*G^(pW+2)*(ε^2*√ε) := by
    calc
      _ = CW*Gwave^pW*(S*(ε^3+ε^2*√ε)) := by dsimp [A,B₁]; ring
      _ ≤ W*G^(pW+2)*(ε^3+ε^2*√ε) := hConst _ (by positivity)
      _ ≤ W*G^(pW+2)*(2*(ε^2*√ε)) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = (2*W)*G^(pW+2)*(ε^2*√ε) := by ring
      _ ≤ _ := by gcongr
  refine ⟨hFs,hHs,ha,hb,fun j hj p hp v hv ↦ wave_bound_mono (hWave j hj p hp v hv) le_rfl hPhase hAmp hAmpRate,?_⟩
  intro p hp
  have hγ : ContDiffOn ℝ ∞ (fun z : ℝ × ℝ ↦ γ z.1 (z.2,p)) (univ ×ˢ Icc 0 T) :=
    (hΓs p hp).comp (show ContDiffOn ℝ ∞ (fun z : ℝ × ℝ ↦ (z.1,c*z.2)) _ by fun_prop)
      (fun z hz ↦ ⟨hz.1,FarResidual.mul_mem hc hz.2⟩)
  have hav (x : ℝ³) (τ : ℝ) (_ : τ ∈ Icc 0 T)
      (h : Exterior (fun s t ↦ Γ s (t,p)) c (3/4*ϱ) x τ) (s : ℝ) : x ≠ γ s (τ,p) :=
    sub_ne_zero.mp (norm_pos_iff.mp ((by linarith [hϱ.1] : 0 < 3/4*ϱ).trans_le (h s)))
  exact exterior_wave_of_cut hL hε hε₁ hT (r := 2/3*ϱ) (r' := 3/4*ϱ) (by linarith [hϱ.1])
    (hΓs p hp) (fun t ht ↦ hper (t,p) ⟨ht,hp⟩) hγ
    (fun τ ht ↦ hper (c*τ,p) ⟨FarResidual.mul_mem hc ht,hp⟩) hav
    contDiffOn_const contDiffOn_const (slice_smooth_family hU hp) (hχ.slice hp)
    (slice_field_zero hz hp) (hE p hp) (family_wave_zero hWave p hp).wave

end GPFilament.SeedFamily

end
