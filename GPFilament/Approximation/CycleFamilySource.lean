/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.CycleFamilyField
public import GPFilament.Approximation.CycleWaveCutoffFamilyJets
public import GPFilament.Approximation.ParamJetCalculus
public import GPFilament.Approximation.CycleWaveIdentity
public import GPFilament.Approximation.CurveStepFamilySource
import GPFilament.Approximation.CycleSource

/-! # Joint estimates for the wave source near the tube -/

@[expose] public noncomputable section

open Set Metric Function
open scoped ContDiff

namespace GPFilament.CycleFamily

open PhaseKernel ProfileUpdate SymbolCalculus TubeStep GPFilament.Cycle

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
local notation "Q" => ℝ × (ℝ × P)

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
theorem family_residual_quotient {w : ℝ → ℝ} (hw : IsVortexProfile w) {S : SettingFamily P} {L : ℝ}
    {V : Set P} {b : ℝ → Background} {Y : StageFamily P}
    {Φ : ℝ → ℝ × P → ℝ² → ℝ} {βₐ : ℝ → ℝ × P → ℝ} {U : P → ℝ³ → ℝ → ℂ}
    (hU : ∀ p ∈ V, IsStageField hw L b (S.member p) (Y.member p)
      (fun s t ↦ Φ s (t,p)) (fun s t ↦ βₐ s (t,p)) (U p))
    {v : Q} (hv : v ∈ uSet (Icc 0 S.T ×ˢ V)) {y : ℝ²} (hy : y ∈ ball 0 S.R) (hy' : 2 ≤ ‖y‖) :
    gpResidual S.ε (S.c*S.T) (U v.2.2) (point L b S Y v y) (S.c*v.2.1) /
      (Complex.I*U v.2.2 (point L b S Y v y) (S.c*v.2.1)) =
        GLSolvability.psi w (residual hw L b S Y Φ βₐ U v) y :=
  residual_quotient hw (hU v.2.2 hv.2.2) (v := (v.1,v.2.1)) ⟨mem_univ _,hv.2.1⟩ hy hy'

theorem family_slab_jet_le {V : Set P} {T : ℝ} {f : P → ℝ³ → ℝ → ℝ}
    (hf : IsSmoothSlabFamily V T f) (hu : UniqueDiffOn ℝ V) (hT : 0 < T)
    {p : P} (hp : p ∈ V) (x : ℝ³) {t : ℝ} (ht : t ∈ Icc 0 T)
    (j l : ℕ) (a : Fin j → P) (ha : ∀ i, ‖a i‖ ≤ 1) :
    ‖iteratedFDerivWithin ℝ l (uncurry (paramJet V f j a p)) (univ ×ˢ Icc 0 T) (x,t)‖ ≤
      ‖iteratedFDerivWithin ℝ (j+l) (uncurry (CurveStep.ambientPhase f))
        (univ ×ˢ (Icc 0 T ×ˢ V)) (x,t,p)‖ := by
  let A := ((LinearIsometryEquiv.prodComm ℝ P (ℝ³ × ℝ)).trans
    (LinearIsometryEquiv.prodAssoc ℝ ℝ³ ℝ P)).toContinuousLinearEquiv.toContinuousLinearMap
  have hA : ‖A‖ ≤ 1 := A.opNorm_le_bound zero_le_one fun z ↦ by
    change ‖(z.2.1,z.2.2,z.1)‖ ≤ 1*‖z‖
    simp only [one_mul,Prod.norm_def]
    exact max_le ((le_max_left _ _).trans (le_max_right _ _))
      (max_le ((le_max_right _ _).trans (le_max_right _ _)) (le_max_left _ _))
  have hm : MapsTo A (V ×ˢ (univ : Set ℝ³) ×ˢ Icc 0 T) (univ ×ˢ (Icc 0 T ×ˢ V)) :=
    fun z hz ↦ ⟨hz.2.1,hz.2.2,hz.1⟩
  have hS := hu.prod (uniqueDiffOn_univ.prod (uniqueDiffOn_Icc hT) : UniqueDiffOn ℝ ((univ : Set ℝ³) ×ˢ Icc 0 T))
  have hD := (uniqueDiffOn_univ : UniqueDiffOn ℝ (univ : Set ℝ³)).prod ((uniqueDiffOn_Icc hT).prod hu)
  have he : ContDiffOn ℝ ∞ (uncurry (CurveStep.ambientPhase f)) (univ ×ˢ (Icc 0 T ×ˢ V)) :=
    hf.comp (show ContDiffOn ℝ ∞ (fun z : ℝ³ × (ℝ × P) ↦ (z.2.2,z.1,z.2.1)) _ by fun_prop)
      (fun _ hz ↦ ⟨hz.2.2,hz.1,hz.2.1⟩)
  have H := affine_iterated_bound (n := j+l) A.toContinuousAffineMap hD hS hm
    (show (p,x,t) ∈ V ×ˢ (univ : Set ℝ³) ×ˢ Icc 0 T from ⟨hp,mem_univ _,ht⟩) (he.of_le (by simp))
  refine (norm_iteratedFDerivWithin_paramJet_le hf hu hT hp x ht j l a ha).trans ?_
  exact H.trans (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hA))

set_option maxHeartbeats 1300000 in
theorem family_next_source_bounds {w : ℝ → ℝ} (hw : IsVortexProfile w) {L m₀ : ℝ}
    (hL : 0 < L) (hm₀ : 0 < m₀) (M : ℕ → ℝ) :
    ∃ d > 0, ∀ n J : ℕ, n+4 ≤ J → ∃ (k p : ℕ) (C : ℝ),
      ∀ {V : Set P} {S : SettingFamily P} {b : ℝ → Background} {Y : StageFamily P} {Γ : ℝ → ℝ × P → ℝ³}
        {Φ : ℝ → ℝ × P → ℝ² → ℝ} {βₐ : ℝ → ℝ × P → ℝ} {G A B : ℝ}
        {U : P → ℝ³ → ℝ → ℂ} {χ : P → ℝ³ → ℝ → ℝ},
      IsOpen V → 0 < S.T → 0 < S.c → S.ε ≤ 1/2 → 0 < S.ϱ → 0 ≤ A → 0 ≤ B →
      S.ε*S.R ≤ d → |Real.log S.ε| ≤ G →
      let K := Icc 0 S.T ×ˢ V
      let γ (s : ℝ) (t : ℝ × P) := (familyGeometry L b S Y s t).1
      let e₁ (s : ℝ) (t : ℝ × P) := (familyGeometry L b S Y s t).2.1
      let e₂ (s : ℝ) (t : ℝ × P) := (familyGeometry L b S Y s t).2.2
      IsStageScale G S.ε S.R K → IsTubeFamily L (k+3) M m₀ K Y.lam γ e₁ e₂ →
      (∀ f ∈ ({γ,e₁,e₂} : Set (ℝ → ℝ × P → ℝ³)), IsBoundedFamily k M K
        (fun s t ↦ S.c⁻¹ • fderivWithin ℝ (f s) K t (1,0))) →
      (∀ s, ∀ t ∈ K, ‖γ s t-Γ s (S.c*t.1,t.2)‖ ≤ S.ϱ/32) →
      IsSmallBackground w k G S.ε K S.R (exponent w L b S Y Φ βₐ) (correction hw L b S Y) →
      (∀ p ∈ V, IsStageField hw L b (S.member p) (Y.member p)
        (fun s t ↦ Φ s (t,p)) (fun s t ↦ βₐ s (t,p)) (U p)) →
      (∀ v ∈ uSet K, ∀ y ∈ ball 0 S.R, χ v.2.2 (point L b S Y v y) (S.c*v.2.1) = matchingCutoff 8 y) →
      IsFieldSymbol w k (B*S.ε^(J+1)*A) (J-2) (J-1) (uSet K) S.R (residual hw L b S Y Φ βₐ U) →
      let H := fun p ↦ CycleWave.imagResidual S.ε S.T S.c (χ p) (U p)
      let F := fun p ↦ CycleWave.source S.ε S.T S.c (χ p) (U p)
      IsSmoothSlabFamily V S.T H → IsSmoothSlabFamily V S.T F →
      ∀ q n₀, q+n₀ ≤ n → ∀ j ≤ q, ∀ p₀ ∈ V, ∀ a : Fin j → P, (∀ i, ‖a i‖ ≤ 1) →
        ∀ l ≤ n₀, ∀ x, ∀ t ∈ Icc 0 S.T, (∃ s, ‖x-Γ s (S.c*t,p₀)‖ ≤ S.ϱ) →
        ‖iteratedFDerivWithin ℝ l (uncurry (paramJet V F j a p₀)) (univ ×ˢ Icc 0 S.T) (x,t)‖ ≤ S.ε*A*(C*G^p*B) ∧
        ‖iteratedFDerivWithin ℝ l (uncurry (paramJet V H j a p₀)) (univ ×ˢ Icc 0 S.T) (x,t)‖ ≤ S.ε^2*A*(C*G^p*B) ∧
        ‖iteratedFDerivWithin ℝ l (uncurry (slabRate S.T (paramJet V H j a p₀))) (univ ×ˢ Icc 0 S.T) (x,t)‖ ≤ S.ε^2*A*(C*G^p*B) := by
  obtain ⟨ds,hds,hSrc⟩ := cut_source_tube (P := P) hL hm₀ M hw
  obtain ⟨dr,hdr,hRad⟩ := TubeCutoff.uniform_radius (P := ℝ × P) hL hm₀ M
  refine ⟨min ds dr,lt_min hds hdr,?_⟩
  intro n J hJ
  have HJ : (n:ℝ)+4 ≤ J := by exact_mod_cast hJ
  obtain ⟨k,p,C,hSrc⟩ := hSrc (n+1) ((J:ℝ)-2) ((J:ℝ)-1)
    (by push_cast; linarith) (by push_cast; linarith)
  refine ⟨k,p,4*max 0 C,?_⟩
  intro V S b Y Γ Φ βₐ G A B U χ ho hT hc hε' hϱ hA hB hd hLog K γ e₁ e₂ hScale hTube hVel hClose
    hBg hField hCut hErr H F hHs hFs q n₀ hn₀ j hj p₀ hp a ha l hl x t ht hx
  let ε := S.ε
  let T := S.T
  let R := S.R
  let c := S.c
  have hε : 0 < ε := hScale.scales.2.1
  have hR := hScale.scales.2.2.2.1
  have hKu := hScale.unique
  let X (v : Q) (y : ℝ²) := tubePoint (γ · v.2) (e₁ · v.2) (e₂ · v.2) v.1 (ε • y)
  let E (v : Q) (y : ℝ²) := gpResidual ε (c*T) (U v.2.2) (X v y) (c*v.2.1) / (Complex.I*U v.2.2 (X v y) (c*v.2.1))
  let D : Set ℝ² := {y | 5 < ‖y‖ ∧ ‖y‖ < R}
  have hD : IsOpen D := (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have he (v : Q) (hv : v ∈ uSet K) (y : ℝ²) (hy : y ∈ D) :
      E v y = GLSolvability.psi w (residual hw L b S Y Φ βₐ U v) y :=
    family_residual_quotient hw hField hv (mem_ball_zero_iff.mpr hy.2) (by linarith [hy.1])
  have h₁ := restrict_normal hErr.phase hD (fun y hy ↦ ⟨by linarith [hy.1],hy.2⟩)
  have h₂ := restrict_normal hErr.amplitude hD (fun y hy ↦ ⟨by linarith [hy.1],hy.2⟩)
  have h₁' := CutSourceTube.symbol_congr h₁ (fun v hv y hy ↦ congrArg Complex.re (he v hv y hy))
  have h₂' := CutSourceTube.symbol_congr h₂ (fun v hv y hy ↦ congrArg Complex.im (he v hv y hy))
  have hUF (v : Q) (hv : v ∈ uSet K) (y : ℝ²) (hy : y ∈ ball 0 R) :
      U v.2.2 (X v y) (c*v.2.1) = Complex.exp (exponent w L b S Y Φ βₐ v y)*
        innerFactor w (correction hw L b S Y v) y ∧
      χ v.2.2 (X v y) (c*v.2.1) = matchingCutoff 8 y :=
    ⟨hField v.2.2 hv.2.2 (v.1,v.2.1) ⟨mem_univ _,hv.2.1⟩ y hy,hCut v hv y hy⟩
  have htr := hSrc (c := c) (U := U) (χ := χ) (Or.inr rfl) hT hε'
    (hd.trans (min_le_left _ _)) hLog hScale hTube hVel hBg hUF h₁' h₂'
  have heR : ε*R = 5*S.ϱ/4 := by
    have hne : S.ε ≠ 0 := hε.ne'
    change S.ε*S.R = _
    unfold SettingFamily.R
    field_simp [hne]
  have hdist : infDist x (range (γ · (t,p₀))) < ε*R := by
    obtain ⟨s,hs⟩ := hx
    refine (infDist_le_dist_of_mem (mem_range_self s)).trans_lt ?_
    rw [dist_eq_norm,heR]
    have H₀ := norm_sub_le_norm_sub_add_norm_sub x (Γ s (c*t,p₀)) (γ s (t,p₀))
    rw [norm_sub_rev (Γ s (c*t,p₀))] at H₀
    linarith [hClose s (t,p₀) ⟨ht,hp⟩]
  have htk : (t,p₀) ∈ K := ⟨ht,hp⟩
  have hrad := hRad (by omega : 2 ≤ k+3) hKu hTube (t,p₀) htk (ε*R)
    ⟨mul_pos hε (by linarith),hd.trans (min_le_right _ _)⟩
  obtain ⟨qpt,hq,hqx⟩ := (tubePoint_bijOn (hTube.framed (t,p₀) htk) hL (hTube.periodic (t,p₀) htk).1 hrad).surjOn hdist
  let y : ℝ² := ε⁻¹ • qpt.2
  have hy : ε • y = qpt.2 := by dsimp [y]; rw [smul_smul,mul_inv_cancel₀ hε.ne',one_smul]
  have hn : ε*‖y‖ = ‖qpt.2‖ := by simpa only [norm_smul,Real.norm_of_nonneg hε.le] using congrArg norm hy
  have hny : y ∈ ball 0 R := mem_ball_zero_iff.mpr
    (lt_of_mul_lt_mul_left (by rw [hn]; exact mem_ball_zero_iff.mp hq.2) hε.le)
  let v : Q := (qpt.1,t,p₀)
  have hv : v ∈ uSet K := ⟨mem_univ _,htk⟩
  have hxy : X v y = x := by dsimp only [X,v]; rw [hy]; exact hqx
  let H₀ (x : ℝ³) (v : ℝ × P) := H v.2 x v.1
  let H₁ (x : ℝ³) (v : ℝ × P) := fderivWithin ℝ (H₀ x) K v (1,0)
  let F₀ (x : ℝ³) (v : ℝ × P) := F v.2 x v.1
  have hRaw := (htr v hv y hny).2 (j+l) (by omega)
  change ‖iteratedFDerivWithin ℝ (j+l) (uncurry H₀) (univ ×ˢ K) (X v y,v.2)‖ ≤ _ ∧
    ‖iteratedFDerivWithin ℝ (j+l) (uncurry H₁) (univ ×ˢ K) (X v y,v.2)‖ ≤ _ ∧
    ‖iteratedFDerivWithin ℝ (j+l) (uncurry F₀) (univ ×ˢ K) (X v y,v.2)‖ ≤ _ at hRaw
  rw [hxy] at hRaw
  obtain ⟨hHbd,hHrbd,hFbd⟩ := hRaw
  have hC : C ≤ max 0 C := le_max_right _ _
  have hG := hScale.scales.1
  have heps := source_powers (c := c) hε (hε'.trans (by norm_num)) hc rfl hA hB J
  have hC₀ : 0 ≤ max 0 C * G^p := by positivity
  have hFnum : C*G^p*((B*ε^(J+1)*A)*ε^(-((J:ℝ)-2)-2) +
      (B*ε^(J+1)*A)*ε^(-((J:ℝ)-1))*(1+|Real.log ε|/c)) ≤ ε*A*(4*max 0 C*G^p*B) := by
    calc
      _ ≤ (max 0 C*G^p)*_ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hC (by positivity)) (by positivity)
      _ ≤ (max 0 C*G^p)*(4*B*(ε*A)) := mul_le_mul_of_nonneg_left heps.2 hC₀
      _ = _ := by ring
  have hHnum : C*G^p*((B*ε^(J+1)*A)*ε^(-((J:ℝ)-1))) ≤ ε^2*A*(4*max 0 C*G^p*B) := by
    rw [heps.1]
    have H : C*G^p ≤ 4*max 0 C*G^p := mul_le_mul_of_nonneg_right (by linarith [le_max_left 0 C]) (by positivity)
    exact (mul_le_mul_of_nonneg_right H (by positivity)).trans_eq (by ring)
  have hRateJs := hHs.slabRate ho.uniqueDiffOn hT
  have hHe : EqOn (uncurry H₁) (uncurry fun x (v : ℝ × P) ↦ slabRate T (H v.2) x v.1)
      (univ ×ˢ K) := by
    intro z hz
    let f (x : ℝ³) (v : ℝ × P) := H v.2 x v.1
    have Hs : ContDiffOn ℝ ∞ (uncurry f) (univ ×ˢ K) :=
      hHs.comp (show ContDiffOn ℝ ∞ (fun z : ℝ³ × (ℝ × P) ↦ (z.2.2,z.1,z.2.1)) (univ ×ˢ K) by fun_prop)
        (fun _ hz ↦ ⟨hz.2.2,hz.1,hz.2.1⟩)
    have hs : ContDiffOn ℝ ∞ (f z.1) K :=
      Hs.comp (freezeLeft (J := ℝ × P) z.1).contDiff.contDiffOn
        (fun _ hx ↦ ⟨mem_univ _,hx⟩)
    let L : ℝ →ᴬ[ℝ] (ℝ × P) := freezeRight z.2.2
    have hm : MapsTo L (Icc 0 T) K := fun _ h ↦ ⟨h,hz.2.2⟩
    have hd := ((hs z.2 hz.2).differentiableWithinAt (by simp)).hasFDerivWithinAt
    have h' := (hd.comp z.2.1 L.hasFDerivAt.hasFDerivWithinAt hm).fderivWithin
      (uniqueDiffOn_Icc hT z.2.1 hz.2.1)
    exact (congrArg (fun D : ℝ →L[ℝ] ℝ ↦ D 1) h').symm.trans fderivWithin_derivWithin
  have rateEq : EqOn (uncurry (slabRate T (paramJet V H j a p₀)))
      (uncurry (paramJet V (fun p ↦ slabRate T (H p)) j a p₀)) (univ ×ˢ Icc 0 T) :=
    fun z hz ↦ (paramJet_slabRate hHs ho hT j a hp z.1 hz.2).symm
  rw [rateEq.iteratedFDerivWithin l (show (x,t) ∈ (univ : Set ℝ³) ×ˢ Icc 0 T from ⟨mem_univ _,ht⟩)]
  refine ⟨?_,?_,?_⟩
  · exact (family_slab_jet_le hFs ho.uniqueDiffOn hT hp x ht j l a ha).trans (hFbd.trans hFnum)
  · exact (family_slab_jet_le hHs ho.uniqueDiffOn hT hp x ht j l a ha).trans (hHbd.trans hHnum)
  · have hMixed := family_slab_jet_le hRateJs ho.uniqueDiffOn hT hp x ht j l a ha
    change _ ≤ ‖iteratedFDerivWithin ℝ (j+l)
      (uncurry fun x (v : ℝ × P) ↦ slabRate T (H v.2) x v.1) (univ ×ˢ K) (x,t,p₀)‖ at hMixed
    rw [← hHe.iteratedFDerivWithin (j+l) (show (x,t,p₀) ∈ (univ : Set ℝ³) ×ˢ K from ⟨mem_univ _,ht,hp⟩)] at hMixed
    exact hMixed.trans (hHrbd.trans hHnum)

end GPFilament.CycleFamily
