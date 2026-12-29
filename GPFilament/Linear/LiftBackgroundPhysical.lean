/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.LiftBackgroundTransfer
public import GPFilament.Linear.TubeBackground
public import GPFilament.Linear.GaugeFieldChart
import GPFilament.Linear.TerminalOuterGeometry

/-! # Quantitative transfer through the tube in physical coordinates -/

@[expose] public noncomputable section

open Set Metric Function Filter ContinuousLinearMap
open scoped ContDiff Topology

namespace GPFilament.LiftBackground

open PhaseKernel

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "Q" => ℝ × ℝ²
local notation "Slab" T => Set.prod (univ : Set ℝ³) (Icc (0 : ℝ) T)

def physicalChart (B : FilamentData) (p : Q × ℝ) : ℝ³ × ℝ :=
  (GaugeField.point B p.2 p.1.1 p.1.2,p.2)

private theorem full_equiv {A : Q × ℝ →L[ℝ] ℝ³} {b : Q ≃L[ℝ] ℝ³}
    (hb : A.comp (inl ℝ Q ℝ) = (b : Q →L[ℝ] ℝ³))
    {C D : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D) (hA : ‖A‖ ≤ C) (hB : ‖(b.symm : ℝ³ →L[ℝ] Q)‖ ≤ D) :
    ∃ e : (Q × ℝ) ≃L[ℝ] (ℝ³ × ℝ), (e : Q × ℝ →L[ℝ] ℝ³ × ℝ) = A.prod (snd ℝ Q ℝ) ∧
      ‖(e.symm : ℝ³ × ℝ →L[ℝ] Q × ℝ)‖ ≤ max 1 (D*(1+C)) := by
  let L := A.prod (snd ℝ Q ℝ)
  let J := ((b.symm : ℝ³ →L[ℝ] Q).comp
    (fst ℝ ℝ³ ℝ - A.comp ((inr ℝ Q ℝ).comp (snd ℝ ℝ³ ℝ)))).prod (snd ℝ ℝ³ ℝ)
  have he (v : Q) : A (v,0) = b v := congrArg (fun M : Q →L[ℝ] ℝ³ ↦ M v) hb
  have hJL (v : Q × ℝ) : J (L v) = v := by
    change (b.symm (A v - A (0,v.2)),v.2) = v
    rw [← map_sub,show v - (0,v.2) = (v.1,0) by ext <;> simp,he,b.symm_apply_apply]
  have hLJ (v : ℝ³ × ℝ) : L (J v) = v := by
    change (A (b.symm (v.1 - A (0,v.2)),v.2),v.2) = v
    rw [show (b.symm (v.1 - A (0,v.2)),v.2) =
      (b.symm (v.1 - A (0,v.2)), (0:ℝ)) + (0,v.2) by ext <;> simp,
      map_add,he,b.apply_symm_apply,sub_add_cancel]
  let e : (Q × ℝ) ≃L[ℝ] (ℝ³ × ℝ) :=
    { toLinearEquiv :=
      { L.toLinearMap with
        invFun := J
        left_inv := hJL
        right_inv := hLJ }
      continuous_toFun := L.continuous
      continuous_invFun := J.continuous }
  refine ⟨e,rfl,J.opNorm_le_bound (by positivity) ?_⟩
  intro v
  change max ‖b.symm (v.1 - A (0,v.2))‖ ‖v.2‖ ≤ max 1 (D*(1+C))*‖v‖
  have hv : ‖((0:Q),v.2)‖ ≤ ‖v‖ := by rw [Prod.norm_def,norm_zero,max_eq_right (norm_nonneg _)]; exact _root_.norm_snd_le v
  have h₁ := (A.le_opNorm _).trans (mul_le_mul hA hv (norm_nonneg _) hC)
  have h₂ : ‖v.1 - A (0,v.2)‖ ≤ (1+C)*‖v‖ :=
    (norm_sub_le _ _).trans ((add_le_add (norm_fst_le v) h₁).trans_eq (by ring))
  exact max_le
    (((b.symm : ℝ³ →L[ℝ] Q).le_opNorm _).trans ((mul_le_mul hB h₂ (norm_nonneg _) hD).trans
      ((by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _) :
        D * ((1+C)*‖v‖) ≤ max 1 (D*(1+C))*‖v‖))))
    ((norm_snd_le v).trans (le_mul_of_one_le_left (norm_nonneg _) (le_max_left _ _)))

private theorem gauge_model {K d : ℝ} (hK : 1 ≤ K) (hd : 0 < d) :
    ∃ C ≥ 0, ∀ {w : ℝ → ℝ} {P : ℕ} {B : FilamentData} {μ : ℝ → ℝ² → ℝ → ℂ},
      B.d = d → (∀ t ∈ Icc 0 B.T, IsTubeBackground w K P B μ t) → 0 < B.T →
        JetBound 2 (GaugeField.tube (8*d) ×ˢ Icc 0 B.T)
          (fun p ↦ GaugeField.point B p.2 p.1.1 p.1.2) C := by
  let C := 4*K+‖lsmul ℝ ℝ (E := ℝ³)‖*(2:ℝ)^2*max 1 (8*d)*(4*K)+
    ‖lsmul ℝ ℝ (E := ℝ³)‖*(2:ℝ)^2*max 1 (8*d)*(4*K)
  have hKn := zero_le_one.trans hK
  refine ⟨C,by dsimp only [C]; positivity,?_⟩
  intro w P B μ hBd h hT
  have hF (f : ℝ → ℝ → ℝ³) (hf : f ∈ ({B.γ,B.e₁,B.e₂} : Set (ℝ → ℝ → ℝ³))) :
      JetBound 2 (univ ×ˢ Icc 0 B.T) (uncurry f) (4*K) :=
    TerminalOuter.curve_jet hT hKn ((h 0 ⟨le_rfl,hT.le⟩).frameSmooth f hf)
      (fun k hk q hq s t ht ↦ (h t ht).curveJets f hf k (hk.trans (by decide)) q hq s)
  exact GaugeField.model_jet hT (by positivity : 0 < 8*d) (hF B.γ (by simp))
    (hF B.e₁ (by simp)) (hF B.e₂ (by simp))

set_option maxSynthPendingDepth 12 in
theorem physical_transfer {K d : ℝ} (hK : 1 ≤ K) (hd : 0 < d)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ∃ C ≥ 0, ∀ {w : ℝ → ℝ} {P : ℕ} {B : FilamentData} {μ : ℝ → ℝ² → ℝ → ℂ},
      B.d = d → (∀ t ∈ Icc 0 B.T, IsTubeBackground w K P B μ t) → 0 < B.T →
      ∀ {D : Set ℝ²} (_hD : IsOpen D) (_hD' : D ⊆ ball 0 (8*d))
        {f : Q × ℝ → E} {g : ℝ³ × ℝ → E} {A : ℝ},
      JetBound 2 ((univ ×ˢ D) ×ˢ Icc 0 B.T) f A →
      EqOn (g ∘ physicalChart B) f ((univ ×ˢ D) ×ˢ Icc 0 B.T) →
      (∀ p ∈ (univ ×ˢ D) ×ˢ Icc 0 B.T, ContDiffWithinAt ℝ ∞ g (Slab B.T) (physicalChart B p)) →
      ∀ p ∈ (univ ×ˢ D) ×ˢ Icc 0 B.T, ∀ n ≤ 2,
        ‖iteratedFDerivWithin ℝ n g (Slab B.T) (physicalChart B p)‖ ≤ C*A := by
  obtain ⟨J,hJ,hModel⟩ := gauge_model hK hd
  let L : (((Q × ℝ) →L[ℝ] ℝ³) × ((Q × ℝ) →L[ℝ] ℝ)) →L[ℝ] ((Q × ℝ) →L[ℝ] (ℝ³ × ℝ)) :=
    (prodL (𝕜 := ℝ) (S := ℝ)).toContinuousLinearMap
  let B₀ := ‖L‖ * max J ‖snd ℝ Q ℝ‖
  let D₀ := max 1 (GaugeField.inverseBound K * (1+J))
  have hB₀ : 0 ≤ B₀ := by dsimp only [B₀]; positivity
  have hD₀ : 0 ≤ D₀ := zero_le_one.trans (le_max_left _ _)
  obtain ⟨C,hC,hTransfer⟩ := transfer_two (E := ℝ³ × ℝ) (H := Q × ℝ) (F := E) hB₀ hD₀
  refine ⟨C,hC,?_⟩
  intro w P B μ hBd h hT D hD hD' f g A hf heq hg
  let U : Set (Q × ℝ) := (univ ×ˢ D) ×ˢ Icc 0 B.T
  let X (p : Q × ℝ) := GaugeField.point B p.2 p.1.1 p.1.2
  have hU : UniqueDiffOn ℝ U := (uniqueDiffOn_univ.prod hD.uniqueDiffOn).prod (uniqueDiffOn_Icc hT)
  have hFull := hModel hBd h hT
  have hX : JetBound 2 U X J := by
    let V := GaugeField.tube (8*d) ×ˢ Icc 0 B.T
    have hUV : U ⊆ V := fun p hp ↦ ⟨⟨hp.1.1,hD' hp.1.2⟩,hp.2⟩
    refine ⟨hJ,hFull.smooth.mono hUV,?_⟩
    intro n hn p hp
    have he : U =ᶠ[𝓝 p] V := by
      have hN : (univ : Set ℝ) ×ˢ D ∈ 𝓝 p.1 := (isOpen_univ.prod hD).mem_nhds hp.1
      filter_upwards [continuous_fst.continuousAt.eventually hN] with q hq
      exact ⟨fun hq' ↦ hUV hq',fun hq' ↦ ⟨hq,hq'.2⟩⟩
    rw [iteratedFDerivWithin_congr_set he]
    exact hFull.bound n hn p (hUV hp)
  have hXD : JetBound 1 U (fderivWithin ℝ X U) J :=
    ⟨hJ,hX.smooth.fderivWithin hU (by simp),fun n hn p hp ↦ by
      rw [norm_iteratedFDerivWithin_fderivWithin hU hp]
      exact hX.bound _ (by omega) p hp⟩
  have hForward (p : Q × ℝ) (hp : p ∈ U) :
      fderivWithin ℝ (physicalChart B) U p =
        (fderivWithin ℝ X U p).prod (snd ℝ Q ℝ) :=
    (((hX.smooth p hp).differentiableWithinAt (by simp)).hasFDerivWithinAt.prodMk
      (snd ℝ Q ℝ).hasFDerivWithinAt).fderivWithin (hU p hp)
  have hFD : JetBound 1 U (fderivWithin ℝ (physicalChart B) U) B₀ :=
    (((hXD.pair (JetBound.const (snd ℝ Q ℝ)) hU).clm L hU).congr
      (fun p hp ↦ hForward p hp))
  have hPhys (p : Q × ℝ) (hp : p ∈ U) : ∃ e : (Q × ℝ) ≃L[ℝ] (ℝ³ × ℝ),
      fderivWithin ℝ (physicalChart B) U p = (e : Q × ℝ →L[ℝ] ℝ³ × ℝ) ∧
        ‖(e.symm : ℝ³ × ℝ →L[ℝ] Q × ℝ)‖ ≤ D₀ := by
    have h₈ : ‖p.1.2‖ < 8*d := mem_ball_zero_iff.mp (hD' hp.1.2)
    obtain ⟨b,hb,hb₀⟩ := GaugeField.fiber_inverse
      (by simpa only [hBd] using GaugeField.physical_tube (h p.2 hp.2).toIsMovingTube hp.2)
      (by positivity : 0 < 8*d) hK (h p.2 hp.2).speed_mem p.1.1 h₈
    have hSlice : (fderivWithin ℝ X U p).comp (inl ℝ Q ℝ) =
        fderiv ℝ (fun q : Q ↦ X (q,p.2)) p.1 := by
      have hF := ((hX.smooth p hp).differentiableWithinAt (by simp)).hasFDerivWithinAt
      have hC := hF.comp p.1 (hasFDerivAt_prodMk_left (𝕜 := ℝ) p.1 p.2).hasFDerivWithinAt
        (show MapsTo (fun q : Q ↦ (q,p.2)) (univ ×ˢ D) U from fun _ hq ↦ ⟨hq,hp.2⟩)
      change HasFDerivWithinAt (fun q : Q ↦ X (q,p.2)) _ (univ ×ˢ D) p.1 at hC
      exact (hC.hasFDerivAt ((isOpen_univ.prod hD).mem_nhds hp.1)).fderiv.symm
    change fderiv ℝ (fun q : Q ↦ X (q,p.2)) p.1 = (b : Q →L[ℝ] ℝ³) at hb
    rw [hb] at hSlice
    have hJ' : ‖fderivWithin ℝ X U p‖ ≤ J := by
      simpa only [norm_iteratedFDerivWithin_zero] using hXD.bound 0 (by decide) p hp
    have H := full_equiv hSlice hJ (by unfold GaugeField.inverseBound; positivity) hJ' hb₀
    rw [hForward p hp]
    exact ⟨H.choose,H.choose_spec.1.symm,H.choose_spec.2⟩
  exact hTransfer hU (uniqueDiffOn_univ.prod (uniqueDiffOn_Icc hT))
    (fun p hp ↦ ⟨mem_univ _,hp.2⟩) (hX.smooth.prodMk contDiff_snd.contDiffOn) hFD hPhys hf heq hg


theorem spatial_transfer {K d : ℝ} (hK : 1 ≤ K) (hd : 0 < d)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ∃ C ≥ 0, ∀ {w : ℝ → ℝ} {P : ℕ} {B : FilamentData} {μ : ℝ → ℝ² → ℝ → ℂ},
      B.d = d → (∀ t ∈ Icc 0 B.T, IsTubeBackground w K P B μ t) → 0 < B.T →
      ∀ {t : ℝ}, t ∈ Icc 0 B.T →
      ∀ {U : Set Q}, IsOpen U → U ⊆ GaugeField.tube (8*d) →
      ∀ {f : Q → E} {g : ℝ³ → E} {A : ℝ},
      JetBound 2 U f A →
      EqOn (g ∘ uncurry (GaugeField.point B t)) f U →
      (∀ p ∈ U, ContDiffAt ℝ ∞ g (GaugeField.point B t p.1 p.2)) →
      ∀ p ∈ U, ∀ n ≤ 2,
        ‖iteratedFDeriv ℝ n g (GaugeField.point B t p.1 p.2)‖ ≤ C*A := by
  obtain ⟨J,hJ,hModel⟩ := gauge_model hK hd
  have hInv : 0 ≤ GaugeField.inverseBound K := by unfold GaugeField.inverseBound; positivity
  obtain ⟨C,hC,hTransfer⟩ := transfer_two (E := ℝ³) (H := Q) (F := E) hJ hInv
  refine ⟨C,hC,?_⟩
  intro w P B μ hBd h hT t ht U hU₀ hU' f g A hf heq hg
  let V := GaugeField.tube (8*d) ×ˢ Icc 0 B.T
  let X := uncurry (GaugeField.point B t)
  have hU : UniqueDiffOn ℝ U := hU₀.uniqueDiffOn
  have hV : UniqueDiffOn ℝ V := (isOpen_univ.prod isOpen_ball).uniqueDiffOn.prod (uniqueDiffOn_Icc hT)
  have hX' := hModel hBd h hT
  let J₀ : Q →ᴬ[ℝ] Q × ℝ := freezeRight t
  have hX : JetBound 2 U X J := hX'.affine J₀ hV hU
    (fun p hp ↦ ⟨hU' hp,ht⟩) (norm_inl_le_one ℝ Q ℝ)
  have hXD : JetBound 1 U (fderivWithin ℝ X U) J :=
    ⟨hJ,hX.smooth.fderivWithin hU (by simp),fun n hn p hp ↦ by
      rw [norm_iteratedFDerivWithin_fderivWithin hU hp]
      exact hX.bound _ (by omega) p hp⟩
  have hF (p : Q) (hp : p ∈ U) : ∃ e : Q ≃L[ℝ] ℝ³,
      fderivWithin ℝ X U p = (e : Q →L[ℝ] ℝ³) ∧
        ‖(e.symm : ℝ³ →L[ℝ] Q)‖ ≤ GaugeField.inverseBound K := by
    rw [fderivWithin_of_isOpen hU₀ hp]
    exact GaugeField.fiber_inverse
      (by simpa only [hBd] using GaugeField.physical_tube (h t ht).toIsMovingTube ht)
      (by positivity : 0 < 8*d) hK (h t ht).speed_mem p.1 (mem_ball_zero_iff.mp (hU' hp).2)
  intro p hp n hn
  have H := hTransfer hU uniqueDiffOn_univ (mapsTo_univ _ _) hX.smooth hXD hF hf heq
    (fun x hx ↦ (hg x hx).contDiffWithinAt) p hp n hn
  rwa [iteratedFDerivWithin_univ] at H

end GPFilament.LiftBackground
