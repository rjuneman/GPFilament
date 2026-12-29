/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.SymplecticDerivIdentity
import GPFilament.Linear.LiftStaticAxialRates
import GPFilament.Linear.LiftStaticExteriorNormal
import GPFilament.Linear.LiftEnergyCoreJets
import GPFilament.Linear.LiftEnergyMass
import GPFilament.Linear.LiftEnergyPointwise
import GPFilament.Linear.LiftEnergyTangentBounds
import GPFilament.Linear.LiftGramArea
import GPFilament.Linear.LiftGramCoordinates
import GPFilament.Linear.LiftTube
import GPFilament.Linear.LiftMeasure
import GPFilament.Linear.ProjectionsTransport

/-! # Inverse-radius bounds for the differentiated symplectic test -/

@[expose] public noncomputable section

open Set Metric Function Filter
open scoped ContDiff InnerProductSpace Topology

namespace GPFilament.SymplecticDeriv

open LiftStatic LiftSize Projections

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "Q" => ℝ × ℝ²
local notation "en" => fun i : Fin 2 ↦ (EuclideanSpace.single i (1 : ℝ) : ℝ²)

theorem axis_norm_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {B : FilamentData} {t s : ℝ} {y : ℝ²} {f : ℝ → ℝ² → E}
    (hf : DifferentiableAt ℝ (uncurry f) (s,y)) {A D K : ℝ}
    (hs : ‖deriv (fun u ↦ f u y) s‖ ≤ A)
    (hy : ‖fderiv ℝ (f s) y‖ ≤ D) (hK : |frameConnection (B.e₁ · t) (B.e₂ · t) s| ≤ K) :
    ‖along (axis B t) (uncurry f) (s,y)‖ ≤ A + K * ‖y‖ * D := by
  rw [axis,along_horizontal_eq hf]
  unfold horizontalDeriv angularDeriv
  refine (norm_sub_le _ _).trans (add_le_add hs ?_)
  rw [norm_smul,Real.norm_eq_abs]
  have h := (ContinuousLinearMap.le_opNorm _ (Exterior.quarterTurn y)).trans
    (mul_le_mul_of_nonneg_right hy (norm_nonneg (Exterior.quarterTurn y)))
  rw [Exterior.norm_quarterTurn] at h
  exact (mul_le_mul hK h (norm_nonneg _) ((abs_nonneg _).trans hK)).trans_eq (by ring)

theorem area_axis_bound {w K P B μ t} (H : IsLiftBackground w K P B μ t)
    (hd : B.d ≤ 1) (p : Q) (hp : ‖p.2‖ ≤ B.R) :
    ‖along (axis B t) (uncurry (B.area t)) p‖ ≤ K + 16 * K ^ 3 + 8 * K ^ 5 + 8 * K ^ 4 := by
  have ht := H.scales.2.2.2.2.2.2.2.2
  have hε := H.scales.2.2.2.1
  have hK := zero_lt_one.trans_le (gram_background_K H)
  have hc := (LiftGeometry.area_smooth H.toIsMovingTube).comp
    (show ContDiffOn ℝ ∞ (fun q : Q ↦ (q,t)) univ from (contDiff_id.prodMk contDiff_const).contDiffOn)
    (fun q _ ↦ ⟨mem_univ q,ht⟩)
  obtain ⟨a,ha,ha'⟩ := gram_area_section H hd GramParameter.along p.1 hp
  have ha'' : ‖deriv (fun u ↦ B.area t u p.2) p.1‖ ≤ K + 16 * K ^ 3 + 8 * K ^ 5 := by
    have hh : HasDerivAt (fun u ↦ B.area t u p.2) a p.1 :=
      hasDerivWithinAt_univ.mp ha
    rw [hh.deriv,Real.norm_eq_abs]
    exact ha'
  let u := p.1
  let v := p.2
  let l := speed B.γ t
  let b₁ := ⟪iteratedDeriv 2 (B.γ · t) u,B.e₁ u t⟫_ℝ
  let b₂ := ⟪iteratedDeriv 2 (B.γ · t) u,B.e₂ u t⟫_ℝ
  let L : ℝ² →L[ℝ] ℝ := b₁ • EuclideanSpace.proj (0 : Fin 2) + b₂ • EuclideanSpace.proj (1 : Fin 2)
  have heq : B.area t u = fun y ↦ l - (B.ε / l) * L y := funext fun y ↦ by
    simp [gram_area_eq H.toIsMovingTube ht,L,l,b₁,b₂]
  have hD : fderiv ℝ (B.area t u) v = -(B.ε / l) • L := by
    rw [heq]
    have hh := ((L.hasFDerivAt (x := v)).const_mul (B.ε / l) |>.const_sub l).fderiv
    change fderiv ℝ (fun y ↦ l - (B.ε / l) * L y) v = _ at hh
    rw [hh]
    exact (neg_smul _ _).symm
  have hframe (f : ℝ → ℝ → ℝ³) (hf : f ∈ ({B.γ,B.e₁,B.e₂} : Set _)) (k : ℕ) (hk : k ≤ 4) :
      ‖iteratedDeriv k (f · t) u‖ ≤ K := by
    simpa only [iteratedDerivWithin_zero] using H.curveJets f hf k hk 0 (by decide) u
  have hγ := hframe B.γ (by simp) 2 (by decide)
  have h₁ : ‖B.e₁ u t‖ ≤ K := by simpa using hframe B.e₁ (by simp) 0 (by decide)
  have h₂ : ‖B.e₂ u t‖ ≤ K := by simpa using hframe B.e₂ (by simp) 0 (by decide)
  have hLj (j : Fin 2) : ‖L (en j)‖ ≤ K ^ 2 := by
    have hb (x : ℝ³) (hx : ‖x‖ ≤ K) : |⟪iteratedDeriv 2 (B.γ · t) u,x⟫_ℝ| ≤ K ^ 2 :=
      (abs_real_inner_le_norm _ _).trans ((mul_le_mul hγ hx (norm_nonneg _) hK.le).trans_eq (by ring))
    fin_cases j <;> simpa [L,b₁,b₂,EuclideanSpace.single,Real.norm_eq_abs] using hb _ (by assumption)
  have hn := normal_opNorm_le L (sq_nonneg K) hLj
  have hi : l⁻¹ ≤ K := (inv_le_inv₀ (gram_speed_pos H) (inv_pos.mpr hK)).mpr H.speed_mem.1 |>.trans_eq
    (inv_inv K)
  have hqy : ‖fderiv ℝ (B.area t u) v‖ ≤ 2 * K ^ 3 * B.ε := by
    rw [hD,norm_smul,Real.norm_eq_abs,abs_neg,abs_of_nonneg (by positivity [gram_speed_pos H]),div_eq_mul_inv]
    exact (mul_le_mul (mul_le_mul_of_nonneg_left hi hε.le) hn (norm_nonneg _) (by positivity)).trans_eq (by ring)
  have hC : ContDiff ℝ ∞ (uncurry (B.area t)) := contDiffOn_univ.mp hc
  refine (axis_norm_bound (f := B.area t) (hC.differentiable (by simp) p) ha'' hqy (H.connection p.1)).trans ?_
  have hεr := (gram_scaled_radius H hd hp).1
  have hh := mul_le_mul_of_nonneg_left hεr (show 0 ≤ 2 * K ^ 4 by positivity)
  nlinarith only [hh]

theorem translation_as_normal {w K P B μ t} (H : IsLiftBackground w K P B μ t)
    (i : Fin 2) (p : Q) :
    B.translation t i p.1 p.2 =
      (matchingCutoff (B.R / 4) p.2 : ℂ) *
        fderiv ℝ (fun z ↦ B.V (B.point t p.1 z) t) p.2 (en i) := by
  have ht := H.scales.2.2.2.2.2.2.2.2
  have hV := (Regional.slice_smooth H.toIsRateBackground.toIsStaticBackground).differentiable (by simp)
  have hX := ((H.toIsMovingTube.tubes t ht).framed.hasFDerivAt_tubePoint p.1 p.2).comp p.2
    (hasFDerivAt_prodMk_right p.1 p.2)
  have hn := (hV (B.point t p.1 p.2)).hasFDerivAt.comp p.2 hX
  unfold FilamentData.translation
  rw [show (fun z ↦ B.V (B.point t p.1 z) t) = (B.V · t) ∘ B.point t p.1 from rfl,hn.fderiv]
  simp [tubeLinear_apply,FilamentData.normalVector]

theorem axis_matching_zero {B : FilamentData} {t : ℝ} (p : Q) (hy : p.2 ≠ 0) :
    along (axis B t) (fun q ↦ (matchingCutoff (B.R / 4) q.2 : ℂ)) p = 0 := by
  let f (r : ℝ) := (Real.smoothTransition ((225 - 256 * (r / (B.R / 4)) ^ 2) / 29) : ℂ)
  have hh : ContDiff ℝ ∞ (fun r : ℝ ↦ (r / (B.R / 4)) ^ 2) := (contDiff_id.div_const _).pow 2
  have hf : ContDiff ℝ ∞ f :=
    Complex.ofRealCLM.contDiff.comp (Real.smoothTransition.contDiff.comp
      ((contDiff_const.sub (contDiff_const.mul hh)).div_const _))
  have hg : ContDiff ℝ ∞ (uncurry (fun (_ : ℝ) (z : ℝ²) ↦ (matchingCutoff (B.R / 4) z : ℂ))) :=
    (Complex.ofRealCLM.contDiff.comp (Matching.cutoff_smooth _)).comp contDiff_snd
  change along (axis B t) (uncurry fun (_ : ℝ) z ↦ (matchingCutoff (B.R / 4) z : ℂ)) p = 0
  rw [axis,along_horizontal_eq (g := fun _ z ↦ (matchingCutoff (B.R / 4) z : ℂ))
    (hg.differentiable (by simp) p)]
  exact axialSection_radial (frameConnection (B.e₁ · t) (B.e₂ · t) p.1) hy
    (hf.differentiable (by simp) ‖p.2‖)

theorem translation_smooth_slice {K B t} (H : IsMovingTube K B) (ht : t ∈ Icc 0 B.T)
    (i : Fin 2) : ContDiff ℝ ∞ (uncurry fun s y ↦ B.translation t i s y) := by
  let X (p : Q) := (p,t)
  have hc : ContDiff ℝ ∞ X := contDiff_id.prodMk contDiff_const
  have hm : MapsTo X univ (univ ×ˢ Icc 0 B.T) := fun _ _ ↦ ⟨mem_univ _,ht⟩
  have h := contDiffOn_univ.mp ((LiftGeometry.translation_smooth H i).comp hc.contDiffOn hm)
  change ContDiff ℝ ∞ (fun p : Q ↦ B.translation t i p.1 p.2) at h
  exact h

theorem area_smooth_slice {K B t} (H : IsMovingTube K B) (ht : t ∈ Icc 0 B.T) :
    ContDiff ℝ ∞ (uncurry (B.area t)) := by
  let X (p : Q) := (p,t)
  have hc : ContDiff ℝ ∞ X := contDiff_id.prodMk contDiff_const
  have hm : MapsTo X univ (univ ×ˢ Icc 0 B.T) := fun _ _ ↦ ⟨mem_univ _,ht⟩
  have h := contDiffOn_univ.mp ((LiftGeometry.area_smooth H).comp hc.contDiffOn hm)
  change ContDiff ℝ ∞ (fun p : Q ↦ B.area t p.1 p.2) at h
  exact h

theorem along_const_mul {X : Q → Q} {f : Q → ℂ} {p : Q} (hf : DifferentiableAt ℝ f p) (z : ℂ) :
    along X (fun q ↦ z * f q) p = z * along X f p := by
  exact congrArg (fun L : Q →L[ℝ] ℂ ↦ L (X p)) (hf.hasFDerivAt.const_mul z).fderiv

set_option maxHeartbeats 850000 in
theorem translation_axis_bound {w : ℝ → ℝ} (hw : IsVortexProfile w) (K : ℝ) (P : ℕ) :
    ∃ C ≥ 0, ∀ {B : FilamentData} {μ : ℝ → ℝ² → ℝ → ℂ} {t : ℝ}, IsLiftBackground w K P B μ t → B.d ≤ 1 / 4 → B.ε ≤ 1 →
      K * B.ε * |Real.log B.ε| ≤ 1 → ∀ i (p : Q), p.2 ∈ ball 0 B.R →
        ‖along (axis B t) (uncurry fun s y ↦ B.translation t i s y) p‖ ≤ C * (max 1 ‖p.2‖)⁻¹ := by
  obtain ⟨A,hA,hcore⟩ := lift_raw_core_jet hw K
  obtain ⟨D,hD,hax⟩ := exterior_axial_normal_bound hw K P
  obtain ⟨E,hE,hnor⟩ := exterior_normal_second_bound hw K P
  let C₀ := (A + max K 0 * (2 * max K 0) * A) * max 1 (2 * K)
  let C := C₀ + D + max K 0 * E
  refine ⟨C,by dsimp only [C,C₀]; positivity,?_⟩
  intro B μ t H hd he hs i p hp
  let T := uncurry fun s y ↦ B.translation t i s y
  have ht := H.scales.2.2.2.2.2.2.2.2
  have hK := zero_lt_one.trans_le (gram_background_K H)
  have hd' : B.d ≤ 1 := hd.trans (by norm_num)
  have hTs : ContDiff ℝ ∞ T := translation_smooth_slice H.toIsMovingTube ht i
  by_cases hr : ‖p.2‖ ≤ 2 * B.r₁
  · have hh := (hcore H hs i p.1 p.2 hr).2
    have hsec : ‖deriv (fun u ↦ B.translation t i u p.2) p.1‖ ≤ A := by
      rw [show (fun u ↦ B.translation t i u p.2) =
        (fun u ↦ Complex.exp (Complex.I * B.Θ u p.2 t) * translationCore B t u i p.2)
        from funext fun u ↦ translation_eq_core_at H ht u i hp, norm_deriv_eq_norm_fderiv]
      exact hh.axial.gradient
    have hnor : ‖fderiv ℝ (B.translation t i p.1) p.2‖ ≤ A := by
      have hEq : B.translation t i p.1 =ᶠ[𝓝 p.2] fun z ↦
          Complex.exp (Complex.I * B.Θ p.1 z t) * translationCore B t p.1 i z := by
        filter_upwards [isOpen_ball.mem_nhds hp] with z hz using translation_eq_core_at H ht p.1 i hz
      rw [hEq.fderiv_eq]
      exact hh.normal.gradient
    have hcoef := H.scales.2.2.2.2.2.2.1
    have hb : ‖p.2‖ ≤ 2 * max K 0 := hr.trans (mul_le_mul_of_nonneg_left
      (hcoef.trans (le_max_left _ _)) (by norm_num))
    have hb' : max 1 ‖p.2‖ ≤ max 1 (2 * K) := max_le_max le_rfl (by linarith)
    rw [← div_eq_mul_inv]
    apply (le_div_iff₀ (zero_lt_one.trans_le (le_max_left 1 ‖p.2‖))).mpr
    exact (mul_le_mul ((axis_norm_bound (f := fun s y ↦ B.translation t i s y) (hTs.differentiable (by simp) p) hsec hnor (H.connection p.1)).trans
      (add_le_add_right (mul_le_mul_of_nonneg_right (mul_le_mul (le_max_left K 0) hb (norm_nonneg _) (le_max_right _ _)) hA) _))
      hb' (zero_le_one.trans (le_max_left _ _)) (by positivity)).trans
        (le_trans (le_add_of_nonneg_right hD) (le_add_of_nonneg_right (by positivity)))
  · have hr' : B.r₁ < ‖p.2‖ := by linarith [le_of_not_ge hr,H.scales.2.2.2.2.2.1]
    have hOne := H.scales.2.2.2.2.2.1.trans hr'.le
    have hr₀ := zero_lt_one.trans_le hOne
    let V := (B.V · t) ∘ uncurry (B.point t)
    let N (q : Q) := fderiv ℝ (fun z ↦ V (q.1,z)) q.2 (en i)
    let χ (q : Q) := (matchingCutoff (B.R / 4) q.2 : ℂ)
    have hVs := (Regional.slice_smooth H.toIsRateBackground.toIsStaticBackground).comp
      (Regional.point_smooth H.toIsRateBackground.toIsStaticBackground)
    have hN : ContDiff ℝ ∞ N := by
      have heq (q : Q) : N q = fderiv ℝ V q (0,en i) := by
        have h := (hVs.differentiable (by simp) q).hasFDerivAt.comp q.2 (hasFDerivAt_prodMk_right q.1 q.2)
        have h' := h.fderiv
        change fderiv ℝ (fun z ↦ V (q.1,z)) q.2 = _ at h'
        dsimp only [N]
        rw [h']
        rfl
      rw [funext heq]
      exact (hVs.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
    have hχ : ContDiff ℝ ∞ χ :=
      (Complex.ofRealCLM.contDiff.comp (Matching.cutoff_smooth _)).comp contDiff_snd
    have hEq : T = fun q ↦ χ q * N q := funext (translation_as_normal H i)
    change ‖along (axis B t) T p‖ ≤ _
    rw [hEq,along_mul (hχ.differentiable (by simp) p) (hN.differentiable (by simp) p),
      show along (axis B t) χ p = 0 from axis_matching_zero p (norm_pos_iff.mp hr₀),zero_mul,add_zero,norm_mul]
    have hNa : ‖along (axis B t) N p‖ ≤ (D + K * E) / ‖p.2‖ := by
      refine (axis_norm_bound (f := fun s y ↦ N (s,y)) (hN.differentiable (by simp) p)
        (hax H hd he p.1 p.2 hr'.le hp i) (hnor H hd' he p.1 p.2 hr' hp i) (H.connection p.1)).trans_eq ?_
      field_simp [hr₀.ne']
    rw [max_eq_right hOne,← div_eq_mul_inv]
    refine (mul_le_of_le_one_left (norm_nonneg _) ?_).trans (hNa.trans
      (div_le_div_of_nonneg_right ?_ hr₀.le))
    · simpa only [χ,Complex.norm_real,Real.norm_eq_abs] using gram_cutoff_abs_le B p.2
    · dsimp only [C]
      linarith only [mul_le_mul_of_nonneg_right (le_max_left K 0) hE,show 0 ≤ C₀ by positivity]

set_option maxHeartbeats 850000 in
theorem testRate_bounds {w : ℝ → ℝ} (hw : IsVortexProfile w) (K : ℝ) (P : ℕ) {m : ℝ} (hm : 0 < m) :
    ∃ C ≥ 0, ∀ {B : FilamentData} {μ : ℝ → ℝ² → ℝ → ℂ} {t : ℝ}, IsLiftBackground w K P B μ t → B.d ≤ 1 / 4 → B.ε ≤ 1 →
      K * B.ε * |Real.log B.ε| ≤ 1 → (∀ x, B.r₁ ≤ B.dist t x → m ≤ ‖B.V x t‖) →
      ∀ i (p : Q), p.2 ∈ ball 0 B.R →
        ‖testRate B t m i p‖ ≤ C * (max 1 ‖p.2‖)⁻¹ := by
  obtain ⟨A,hA,hT⟩ := lift_translation_le hw K P
  obtain ⟨D,hD,hax⟩ := translation_axis_bound hw K P
  obtain ⟨E,hE,hVa⟩ := exterior_axial_first_bound hw K P
  obtain ⟨F,hF,hVn⟩ := exterior_normal_first_bound hw K P
  let k := max K 0
  let M := k + 16 * k ^ 3 + 8 * k ^ 5 + 8 * k ^ 4
  let U := E + k * F
  let C := (M * A + 3 / 2 * k * D) + U * m⁻¹ * (3 / 2 * k * A)
  refine ⟨C,by dsimp only [C,U,M,k]; positivity,?_⟩
  intro B μ t H hd he hs hlower i p hp
  let X := uncurry (B.point t)
  let W := rotatedField B t ∘ X
  let V := (B.V · t) ∘ X
  let S := uncurry (B.area t)
  let T := uncurry fun s y ↦ B.translation t i s y
  let χ := B.cut ‖p.2‖
  let r := (max 1 ‖p.2‖)⁻¹
  have Hs := H.toIsRateBackground.toIsStaticBackground
  have ht := H.scales.2.2.2.2.2.2.2.2
  have hK := zero_lt_one.trans_le (gram_background_K H)
  have hk : k = K := max_eq_left hK.le
  have hr : 0 ≤ r := by dsimp only [r]; positivity
  have hr' := mem_ball_zero_iff.mp hp
  have hp' : ‖p.2‖ < Regional.radius B := by
    rw [Regional.radius,LiftGeometry.radius_eq]
    linarith [LiftGeometry.radius_pos H.toIsMovingTube]
  have hdb : B.d ≤ 1 := hd.trans (by norm_num)
  have hSl : ContDiff ℝ ∞ S := area_smooth_slice H.toIsMovingTube ht
  have hTl : ContDiff ℝ ∞ T := translation_smooth_slice H.toIsMovingTube ht i
  have hSv := (gram_area_value H p.1 hr'.le).1
  have hSa := area_axis_bound H hdb p hr'.le
  have hTv : ‖T p‖ ≤ A * r := hT H hdb he p.1 i p.2 hp
  have hTa : ‖along (axis B t) T p‖ ≤ D * r := hax H hd he hs i p hp
  have hEq : test B t i = fun q ↦ S q • (Complex.I * T q) := rfl
  have hIT : ‖Complex.I * T p‖ ≤ A * r := by simpa only [norm_mul,Complex.norm_I,one_mul] using hTv
  have hId : ‖along (axis B t) (fun q ↦ Complex.I * T q) p‖ ≤ D * r := by
    rw [along_const_mul (hTl.differentiable (by simp) p),norm_mul,Complex.norm_I,one_mul]
    exact hTa
  have htest : ‖test B t i p‖ ≤ (3 / 2 * k * A) * r := by
    rw [hEq,norm_smul,Real.norm_eq_abs]
    exact (mul_le_mul (hk.symm ▸ hSv) hIT (norm_nonneg _) (by positivity)).trans_eq (by ring)
  have htest' : ‖along (axis B t) (test B t i) p‖ ≤ (M * A + 3 / 2 * k * D) * r := by
    rw [hEq,along_smul (hSl.differentiable (by simp) p)
      ((contDiff_const.mul hTl).differentiable (by simp) p)]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul,norm_smul,Real.norm_eq_abs (S p)]
    exact (add_le_add (mul_le_mul (hk.symm ▸ hSv) hId (norm_nonneg _) (by positivity))
      (mul_le_mul (show ‖along (axis B t) S p‖ ≤ M by simpa only [M,hk] using hSa)
        hIT (norm_nonneg _) (by dsimp only [M,k]; positivity))).trans_eq (by ring)
  have hCorr : ‖χ • (star (along (axis B t) W p * smoothReciprocal m (W p)) * test B t i p)‖ ≤
      (U * m⁻¹ * (3 / 2 * k * A)) * r := by
    by_cases hχ : χ = 0
    · rw [hχ,zero_smul,norm_zero]
      dsimp only [U,k]; positivity
    have hr₁ : B.r₁ < ‖p.2‖ := lt_of_not_ge (fun h ↦ hχ (Regional.cut_zero Hs (norm_nonneg _) h))
    have hr₀ := zero_lt_one.trans_le (H.scales.2.2.2.2.2.1.trans hr₁.le)
    have hW : m ≤ ‖W p‖ := by
      have hdist : B.r₁ ≤ B.dist t (X p) := by
        change B.r₁ ≤ B.dist t (B.point t p.1 p.2)
        rw [Regional.dist_point Hs p.1 hp']
        exact hr₁.le
      have hh := hlower (X p) hdist
      simpa only [W,Function.comp_apply,rotatedField,norm_mul,Complex.norm_I,one_mul] using hh
    have hVs : ContDiff ℝ ∞ V := (Regional.slice_smooth Hs).comp (Regional.point_smooth Hs)
    have hv : ‖along (axis B t) V p‖ ≤ U := by
      refine (axis_norm_bound (f := fun s y ↦ V (s,y)) (hVs.differentiable (by simp) p)
        (hVa H hd he p.1 p.2 hr₁.le hr'.le) (hVn H hdb he p.1 p.2 hr₁.le hp) (H.connection p.1)).trans_eq ?_
      simp only [U,hk]
      field_simp [hr₀.ne']
    have hv' : ‖along (axis B t) W p‖ ≤ U := by
      change ‖along (axis B t) (fun q ↦ Complex.I * V q) p‖ ≤ U
      rw [along_const_mul (hVs.differentiable (by simp) p),norm_mul,Complex.norm_I,one_mul]
      exact hv
    have hχ' := Regional.cut_mem B ‖p.2‖
    rw [norm_smul,Real.norm_of_nonneg hχ'.1,smoothReciprocal_eq hm hW,norm_mul,norm_star,norm_mul,norm_inv]
    refine (mul_le_of_le_one_left (by positivity) hχ'.2).trans ?_
    exact (mul_le_mul (mul_le_mul hv' ((inv_le_inv₀ (hm.trans_le hW) hm).mpr hW)
      (inv_nonneg.mpr (norm_nonneg _)) (by dsimp only [U,k]; positivity)) htest (norm_nonneg _)
      (by dsimp only [U,k]; positivity)).trans_eq (by ring)
  change ‖along (axis B t) (test B t i) p + _‖ ≤ _
  exact ((norm_add_le _ _).trans (add_le_add htest' hCorr)).trans_eq (by dsimp only [C]; ring)

end GPFilament.SymplecticDeriv

end
