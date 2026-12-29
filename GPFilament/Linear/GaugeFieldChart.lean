/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.GaugeFieldGeometry
public import GPFilament.Phase.Quantitative
import GPFilament.Approximation.StageResidualCoordinates
public import GPFilament.Approximation.TransferSymbolInverse
import GPFilament.Approximation.FarPhaseDirections

/-! # Inverse derivatives and quantitative transfer in the physical tube -/

@[expose] public noncomputable section

open Set Metric Function Filter ContinuousLinearMap
open scoped ContDiff InnerProductSpace Topology Matrix

namespace GPFilament.GaugeField

open PhaseKernel TransferSymbol

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "Q" => ℝ × ℝ²

abbrev tube (r : ℝ) : Set Q := univ ×ˢ ball 0 r
abbrev slab (T : ℝ) : Set (ℝ³ × ℝ) := univ ×ˢ Icc 0 T

def inverseBound (K : ℝ) : ℝ := 2*K*(1+2*K^2)+2

private theorem norm_two_le (z : ℝ²) : ‖z‖ ≤ |z 0| + |z 1| := by
  rw [EuclideanSpace.norm_eq,Fin.sum_univ_two]
  simp only [Real.norm_eq_abs]
  exact (Real.sqrt_le_iff).mpr ⟨by positivity,by nlinarith [mul_nonneg (abs_nonneg (z 0)) (abs_nonneg (z 1))]⟩

set_option maxHeartbeats 850000 in
theorem fiber_inverse {K L r lam : ℝ} {c e₁ e₂ : ℝ → ℝ³}
    (h : IsControlledTube K L r lam c e₁ e₂) (_hr : 0 < r)
    (hK : 1 ≤ K) (hLam : lam ∈ Icc K⁻¹ K)
    (s : ℝ) {z : ℝ²} (hz : ‖z‖ < r) :
    ∃ e : Q ≃L[ℝ] ℝ³, fderiv ℝ (uncurry (tubePoint c e₁ e₂)) (s,z) = (e : Q →L[ℝ] ℝ³) ∧
      ‖(e.symm : ℝ³ →L[ℝ] Q)‖ ≤ inverseBound K := by
  let A := tubeLinear (deriv c s + z 0 • deriv e₁ s + z 1 • deriv e₂ s) (e₁ s) (e₂ s)
  let H := lam * tubeFactor lam c e₁ e₂ s z
  let J : ℝ² := !₂[-z 1,z 0]
  have hK₀ : 0 < K := zero_lt_one.trans_le hK
  have hh := (Exterior.tubeFactor_bounds h s hz.le).1
  have hH : 0 < H := mul_pos h.framed.pos ((by norm_num : (0:ℝ) < 1/2).trans_le hh)
  have hHinv : H⁻¹ ≤ 2*K := by
    rw [← one_div,div_le_iff₀ hH]
    have h₁ : 1 ≤ K*lam := by simpa only [mul_comm] using (inv_le_iff_one_le_mul₀ hK₀).mp hLam.1
    have h₂ := mul_le_mul_of_nonneg_left hh (show 0 ≤ K*lam by positivity [h.framed.pos])
    dsimp [H]
    nlinarith only [h₁,h₂]
  have hA : HasFDerivAt (uncurry (tubePoint c e₁ e₂)) A (s,z) :=
    h.framed.hasFDerivAt_tubePoint s z
  have hHor : A (1,-frameConnection e₁ e₂ s • J) = H • framedTangent lam c s := by
    change tubeLinear _ _ _ _ = _
    rw [tubeLinear_apply,one_smul,h.framed.tubeVelocity]
    change _ + (-frameConnection e₁ e₂ s * -z 1) • e₁ s +
      (-frameConnection e₁ e₂ s * z 0) • e₂ s = _
    module
  have hTan : ‖framedTangent lam c s‖ = 1 := by
    rw [framedTangent,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr h.framed.pos.le),
      h.framed.speed,inv_mul_cancel₀ h.framed.pos.ne']
  have hJ : ‖J‖ ≤ 2*‖z‖ := by
    refine (norm_two_le J).trans ?_
    change |-z 1| + |z 0| ≤ _
    rw [abs_neg,two_mul]
    exact add_le_add (PiLp.norm_apply_le z 1) (PiLp.norm_apply_le z 0)
  have hConn : ‖-frameConnection e₁ e₂ s • J‖ ≤ 2*K^2 := by
    rw [norm_smul,Real.norm_eq_abs,abs_neg]
    calc
      _ ≤ |frameConnection e₁ e₂ s| *(2*‖z‖) := mul_le_mul_of_nonneg_left hJ (abs_nonneg _)
      _ ≤ |frameConnection e₁ e₂ s| *(2*r) := by gcongr
      _ = 2*(r*|frameConnection e₁ e₂ s|) := by ring
      _ ≤ 2*(K*lam) := mul_le_mul_of_nonneg_left (h.connection s) (by norm_num)
      _ ≤ _ := by
        rw [pow_two]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hLam.2 hK₀.le) (by norm_num)
  have hSur (w : ℝ³) : ∃ v, A v = w ∧ ‖v‖ ≤ inverseBound K * ‖w‖ := by
    let y : ℝ² := !₂[⟪w,e₁ s⟫_ℝ,⟪w,e₂ s⟫_ℝ]
    let a := H⁻¹ * ⟪w,framedTangent lam c s⟫_ℝ
    let v : Q := a • (1,-frameConnection e₁ e₂ s • J) + (0,y)
    have hEq : A v = w := by
      change A (_ • _ + _) = _
      rw [map_add,map_smul,hHor,smul_smul]
      have he : A (0,y) = y 0 • e₁ s + y 1 • e₂ s := by simp [A,tubeLinear_apply]
      rw [he,show a*H = ⟪w,framedTangent lam c s⟫_ℝ from by
          dsimp [a]
          rw [mul_comm H⁻¹,mul_assoc,inv_mul_cancel₀ hH.ne',mul_one],← add_assoc]
      exact h.framed.expand s w
    have hY : ‖y‖ ≤ 2*‖w‖ := by
      refine (norm_two_le y).trans ?_
      change |⟪w,e₁ s⟫_ℝ|+|⟪w,e₂ s⟫_ℝ| ≤ _
      have h₁ : ‖e₁ s‖ = 1 := (h.framed.orthonormal s).norm_eq_one 0
      have h₂ : ‖e₂ s‖ = 1 := (h.framed.orthonormal s).norm_eq_one 1
      rw [two_mul]
      exact add_le_add ((abs_real_inner_le_norm w _).trans_eq (by rw [h₁,mul_one]))
        ((abs_real_inner_le_norm w _).trans_eq (by rw [h₂,mul_one]))
    have hAbs : |a| ≤ 2*K*‖w‖ := by
      dsimp only [a]
      rw [abs_mul,abs_of_nonneg (inv_nonneg.mpr hH.le)]
      exact mul_le_mul hHinv ((abs_real_inner_le_norm w _).trans_eq (by rw [hTan,mul_one]))
        (abs_nonneg _) (by positivity)
    have hV : ‖((1,-frameConnection e₁ e₂ s • J) : Q)‖ ≤ 1+2*K^2 := by
      change max ‖(1:ℝ)‖ ‖-frameConnection e₁ e₂ s • J‖ ≤ _
      rw [norm_one]
      exact max_le (le_add_of_nonneg_right (by positivity))
        (hConn.trans (le_add_of_nonneg_left zero_le_one))
    refine ⟨v,hEq,(norm_add_le ..).trans ?_⟩
    change ‖a • ((1,-frameConnection e₁ e₂ s • J) : Q)‖ + ‖((0,y) : Q)‖ ≤ _
    have hy : ‖((0,y) : Q)‖ = ‖y‖ := by simp [Prod.norm_def]
    rw [norm_smul,Real.norm_eq_abs,hy]
    exact (add_le_add (mul_le_mul hAbs hV (norm_nonneg _) (by positivity)) hY).trans_eq (by
      unfold inverseBound
      ring)
  have hs : Surjective A := fun w ↦ let ⟨v,hv,_⟩ := hSur w; ⟨v,hv⟩
  have hi : Injective A :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := A.toLinearMap)
      (by simp [Module.finrank_prod])).mpr hs
  let e := (LinearEquiv.ofBijective A.toLinearMap ⟨hi,hs⟩).toContinuousLinearEquiv
  refine ⟨e,hA.fderiv,ContinuousLinearMap.opNorm_le_bound _ (by unfold inverseBound; positivity) ?_⟩
  intro w
  obtain ⟨v,hv,hn⟩ := hSur w
  have eq : e v = w := hv
  rw [← eq]
  change ‖e.symm (e v)‖ ≤ _
  rw [e.symm_apply_apply,eq]
  exact hn

theorem model_jet {T r C : ℝ} {n : ℕ} (hT : 0 < T) (_hr : 0 < r) {g e₁ e₂ : ℝ → ℝ → ℝ³}
    (hg : JetBound n (univ ×ˢ Icc 0 T) (uncurry g) C)
    (h₁ : JetBound n (univ ×ˢ Icc 0 T) (uncurry e₁) C)
    (h₂ : JetBound n (univ ×ˢ Icc 0 T) (uncurry e₂) C) :
    JetBound n (tube r ×ˢ Icc 0 T)
      (fun p ↦ tubePoint (g · p.2) (e₁ · p.2) (e₂ · p.2) p.1.1 p.1.2)
      (C+‖lsmul ℝ ℝ (E := ℝ³)‖*(2:ℝ)^n*(max 1 r)*C+
        ‖lsmul ℝ ℝ (E := ℝ³)‖*(2:ℝ)^n*(max 1 r)*C) := by
  let S := tube r ×ˢ Icc 0 T
  have hK := uniqueDiffOn_Icc hT
  have hS : UniqueDiffOn ℝ S := (isOpen_univ.prod isOpen_ball).uniqueDiffOn.prod hK
  let A : Q × ℝ →L[ℝ] ℝ × ℝ := ((fst ℝ ℝ ℝ²).comp (fst ℝ Q ℝ)).prod (snd ℝ Q ℝ)
  have hn : ‖A‖ ≤ 1 := A.opNorm_le_bound zero_le_one fun p ↦ by
    change max ‖p.1.1‖ ‖p.2‖ ≤ 1 * max ‖p.1‖ ‖p.2‖
    rw [one_mul]
    exact max_le_max (norm_fst_le p.1) le_rfl
  have hLift {f : ℝ → ℝ → ℝ³} (hf : JetBound n (univ ×ˢ Icc 0 T) (uncurry f) C) :
      JetBound n S (fun p : Q × ℝ ↦ f p.1.1 p.2) C :=
    hf.affine A.toContinuousAffineMap (uniqueDiffOn_univ.prod hK) hS
      (fun p hp ↦ ⟨mem_univ _,hp.2⟩) hn
  have hCoord (i : Fin 2) : JetBound n S (fun p : Q × ℝ ↦ p.1.2 i) (max 1 r) := by
    let l := (EuclideanSpace.proj i : ℝ² →L[ℝ] ℝ).comp
      ((snd ℝ ℝ ℝ²).comp (fst ℝ Q ℝ))
    have hl : ‖l‖ ≤ 1 := l.opNorm_le_bound zero_le_one fun p ↦ by
      change ‖p.1.2 i‖ ≤ 1*‖p‖
      rw [one_mul]
      exact (PiLp.norm_apply_le p.1.2 i).trans ((norm_snd_le p.1).trans (norm_fst_le p))
    exact JetBound.linear l hS (hl.trans (le_max_left _ _)) (fun p hp ↦
      (PiLp.norm_apply_le p.1.2 i).trans ((mem_ball_zero_iff.mp hp.1.2).le.trans (le_max_right _ _)))
  exact ((hLift hg).add ((hCoord 0).bilinear (lsmul ℝ ℝ) (hLift h₁) hS) hS).add
    ((hCoord 1).bilinear (lsmul ℝ ℝ) (hLift h₂) hS) hS

theorem fiber_eq {T r : ℝ} (_hT : 0 < T) {G : Q × ℝ → ℝ³}
    (hG : ContDiffOn ℝ ∞ G (tube r ×ˢ Icc 0 T)) {p : Q × ℝ} (hp : p ∈ tube r ×ˢ Icc 0 T) :
    fiberDeriv G (tube r) (Icc 0 T) p = fderiv ℝ (fun q ↦ G (q,p.2)) p.1 := by
  let U := tube r
  have hU : IsOpen U := isOpen_univ.prod isOpen_ball
  let F : Q →ᴬ[ℝ] Q × ℝ := freezeRight p.2
  have hm : MapsTo F U (U ×ˢ Icc 0 T) := fun _ hq ↦ ⟨hq,hp.2⟩
  have H := ((hG p hp).differentiableWithinAt (by simp)).hasFDerivWithinAt.comp p.1
    F.hasFDerivAt.hasFDerivWithinAt hm
  have H' := H.fderivWithin (hU.uniqueDiffOn _ hp.1)
  change fderivWithin ℝ (fun q ↦ G (q,p.2)) U p.1 = fiberDeriv G U (Icc 0 T) p at H'
  rw [fderivWithin_of_isOpen hU hp.1] at H'
  exact H'.symm

theorem pull_smooth_at {B : FilamentData} {K J : ℝ} {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (h : IsMovingTube K B) {f : ℝ → ℝ² → ℝ → E}
    (hK : 1 ≤ K) (hLam : ∀ t ∈ Icc 0 B.T, speed B.γ t ∈ Icc K⁻¹ K)
    (hChart : JetBound 1 (tube (8*B.d) ×ˢ Icc 0 B.T) (fun p ↦ point B p.2 p.1.1 p.1.2) J)
    (hf : ContDiffOn ℝ ∞ (fun p : Q × ℝ ↦ f p.1.1 p.1.2 p.2) (tube (8*B.d) ×ˢ Icc 0 B.T))
    (hper : ∀ t ∈ Icc 0 B.T, ∀ z, ‖z‖ < 8*B.d → Periodic (fun s ↦ f s z t) B.L)
    {x : ℝ³} {t : ℝ} (ht : t ∈ Icc 0 B.T) (hx : dist B t x < 8*B.d) :
    ContDiffWithinAt ℝ ∞ (uncurry (pull B f)) (slab B.T) (x,t) := by
  obtain ⟨p,hp,hz,rfl⟩ := point_exists h ht hx
  let U := tube (8*B.d)
  let G (q : Q × ℝ) := point B q.2 q.1.1 q.1.2
  have hT := h.positive.2.1
  have hU : IsOpen U := isOpen_univ.prod isOpen_ball
  obtain ⟨_,_,hInv⟩ := local_inverse_jet (H := Q) (X := ℝ³) (P := ℝ) 0
    (D := inverseBound K) hChart.nonneg
  have hd : 0 < 8*B.d := by positivity [h.positive.2.2.2]
  obtain ⟨V,hV,hpV,I,_,hIM,hI,hRight,_⟩ := hInv hU (convex_univ.prod (convex_ball ..))
    (convex_Icc 0 B.T) (uniqueDiffOn_Icc hT) (a := p) (v := t)
    ⟨mem_univ _,mem_ball_zero_iff.mpr hz⟩ ht hChart (fun q hq ↦ by
      rw [fiber_eq hT hChart.smooth hq]
      exact fiber_inverse (physical_tube h hq.2) hd hK (hLam _ hq.2) q.1.1
        (mem_ball_zero_iff.mp hq.1.2))
  have pSm : ContDiffOn ℝ ∞ (uncurry (pull B f)) (V ∩ slab B.T) := by
    refine (hf.comp hI hIM).congr ?_
    intro z hz
    have H := hRight z hz
    have hIz := hIM hz
    have hs : (I z).2 = z.2 := congrArg Prod.snd H
    have hp' : point B (I z).2 (I z).1.1 (I z).1.2 = z.1 := congrArg Prod.fst H
    change pull B f z.1 z.2 = f (I z).1.1 (I z).1.2 (I z).2
    rw [← hp',← hs]
    exact pull_point h hIz.2 (hper _ hIz.2) _ (mem_ball_zero_iff.mp hIz.1.2)
  exact (pSm _ ⟨hpV,mem_univ _,ht⟩).mono_of_mem_nhdsWithin
    (inter_mem (mem_nhdsWithin_of_mem_nhds (hV.mem_nhds hpV)) self_mem_nhdsWithin)

theorem point_jet {r C : ℝ} {n : ℕ} (hr : 0 < r) {g e₁ e₂ : ℝ → ℝ³}
    (hg : JetBound n univ g C) (h₁ : JetBound n univ e₁ C) (h₂ : JetBound n univ e₂ C) :
    JetBound n (tube r) (uncurry (tubePoint g e₁ e₂))
      (C+‖lsmul ℝ ℝ (E := ℝ³)‖*(2:ℝ)^n*(max 1 r)*C+
        ‖lsmul ℝ ℝ (E := ℝ³)‖*(2:ℝ)^n*(max 1 r)*C) := by
  let I := Icc (0:ℝ) 1
  have hI : UniqueDiffOn ℝ I := uniqueDiffOn_Icc zero_lt_one
  have hLift {f : ℝ → ℝ³} (hf : JetBound n univ f C) :
      JetBound n (univ ×ˢ I) (uncurry (fun s (_ : ℝ) ↦ f s)) C :=
    hf.affine (fst ℝ ℝ ℝ).toContinuousAffineMap uniqueDiffOn_univ
      (uniqueDiffOn_univ.prod hI) (mapsTo_univ _ _) (ContinuousLinearMap.norm_fst_le ℝ ℝ ℝ)
  have H := model_jet zero_lt_one hr (hLift hg) (hLift h₁) (hLift h₂)
  have hU : UniqueDiffOn ℝ (tube r) := (isOpen_univ.prod isOpen_ball).uniqueDiffOn
  exact H.affine (freezeRight (0:ℝ)) (hU.prod hI) hU
    (fun p hp ↦ ⟨hp,le_rfl,zero_le_one⟩) (ContinuousLinearMap.norm_inl_le_one ℝ Q ℝ)

theorem spatial_transfer {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K r C : ℝ} (n : ℕ) (hC : 0 ≤ C) (hr : 0 < r) (hK : 1 ≤ K) :
    ∃ D ≥ 0, ∀ {L lam : ℝ} {c e₁ e₂ : ℝ → ℝ³}
      (_h : IsControlledTube K L r lam c e₁ e₂) (_hLam : lam ∈ Icc K⁻¹ K)
      (_hX : JetBound (n+1) (tube r) (uncurry (tubePoint c e₁ e₂)) C)
      {f : Q → E} {F : ℝ³ → E} {A : ℝ}, JetBound n (tube r) f A →
      EqOn (F ∘ uncurry (tubePoint c e₁ e₂)) f (tube r) →
      ∀ p ∈ tube r, ContDiff ℝ ∞ F →
      ∀ i ≤ n, ‖iteratedFDeriv ℝ i F (tubePoint c e₁ e₂ p.1 p.2)‖ ≤ D*A := by
  obtain ⟨D,hD,hTransfer⟩ := StageResidual.normalized_transfer (H := Q) (E := ℝ³) (F := E)
    n (D := inverseBound K) hC
  refine ⟨D,hD,?_⟩
  intro L lam c e₁ e₂ h hLam hX f F A hf he p hp hF i hi
  let U := tube r
  let I := Icc (0:ℝ) 1
  let X := uncurry (tubePoint c e₁ e₂)
  let G (q : Q × ℝ) := X q.1
  let g (q : ℝ³ × ℝ) := F q.1
  have hU : IsOpen U := isOpen_univ.prod isOpen_ball
  have hI := uniqueDiffOn_Icc zero_lt_one
  have hlift {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {j : ℕ}
      {a : ℝ} {u : Q → E'} (hu : JetBound j U u a) :
      JetBound j (U ×ˢ I) (fun q : Q × ℝ ↦ u q.1) a :=
    hu.affine (fst ℝ Q ℝ).toContinuousAffineMap hU.uniqueDiffOn (hU.uniqueDiffOn.prod hI)
      (fun q hq ↦ hq.1) (ContinuousLinearMap.norm_fst_le ℝ Q ℝ)
  have hG := hlift hX
  have hf' := hlift hf
  have hm (q : Q × ℝ) (hq : q ∈ U ×ˢ I) : ∃ e : Q ≃L[ℝ] ℝ³,
      fiberDeriv G U I q = (e : Q →L[ℝ] ℝ³) ∧ ‖(e.symm : ℝ³ →L[ℝ] Q)‖ ≤ inverseBound K := by
    rw [fiber_eq zero_lt_one hG.smooth hq]
    exact fiber_inverse h hr hK hLam q.1.1 (mem_ball_zero_iff.mp hq.1.2)
  have hv : (1/2:ℝ) ∈ I := by constructor <;> norm_num
  have H := hTransfer hU (convex_univ.prod (convex_ball ..)) (convex_Icc 0 1) hI hp hv hG hm hf'
    (g := g) (fun q hq ↦ he hq.1) i hi
  let J := freezeRight (H := ℝ³) (1/2:ℝ)
  have hJ : MapsTo J univ ((univ : Set ℝ³) ×ˢ I) := fun _ _ ↦ ⟨mem_univ _,hv⟩
  have hgs : ContDiffOn ℝ ∞ g ((univ : Set ℝ³) ×ˢ I) :=
    (hF.comp (fst ℝ ℝ³ ℝ).contDiff).contDiffOn
  have HH := affine_iterated_bound J (uniqueDiffOn_univ.prod hI) uniqueDiffOn_univ hJ
    (mem_univ (X p)) (hgs.of_le (by simp : (i : ℕ∞ω) ≤ ∞))
  rw [iteratedFDerivWithin_univ] at HH
  exact HH.trans ((mul_le_of_le_one_right (norm_nonneg _)
    (pow_le_one₀ (norm_nonneg _) (ContinuousLinearMap.norm_inl_le_one ℝ ℝ³ ℝ))).trans H)

end GPFilament.GaugeField
