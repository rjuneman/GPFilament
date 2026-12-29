/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Phase.TemporalKernel
public import GPFilament.Phase.SpatialBounds

/-! # Uniform bounds for the integrated time-rate remainder -/

@[expose] public noncomputable section

open Set Filter MeasureTheory Function
open scoped Topology ContDiff InnerProductSpace Interval

namespace GPFilament.PhaseKernel

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

theorem temporalFullRest_smooth {L m ρ : ℝ} {M : ℕ → ℝ} {N : ℕ}
    {K : Set P} {lam : P → ℝ} {γ e₁ e₂ X : ℝ → P → ℝ³}
    (hK : Convex ℝ K) (hu : UniqueDiffOn ℝ K) (hf : IsTubeFamily L N M m K lam γ e₁ e₂)
    (hX : IsBoundedFamily N M K X)
    (hsep : ∀ s v, v ∈ K → ∀ (z : ℝ²), ‖z‖ < ρ → ∀ h, |h| ≤ L/2 →
      0 < ‖z‖+|h| → 0 < ‖tubePoint (γ · v) (e₁ · v) (e₂ · v) s z-γ (s+h) v‖) :
    ContDiffOn ℝ ∞
      (fun p : ((ℝ × P) × ℝ²) × ℝ ↦
        temporalFullRest (γ · p.1.1.2) (e₁ · p.1.1.2) (e₂ · p.1.1.2) (X · p.1.1.2) p.1.1.1 p.1.2 p.2)
      {p | p.1.1.2 ∈ K ∧ ‖p.1.2‖ < ρ ∧ |p.2| ≤ L/2 ∧ 0 < ‖p.1.2‖ + |p.2|} := by
  let H := ((ℝ × P) × ℝ²) × ℝ
  let S : Set H := {p | p.1.1.2 ∈ K ∧ ‖p.1.2‖ < ρ ∧ |p.2| ≤ L/2 ∧ 0 < ‖p.1.2‖ + |p.2|}
  obtain ⟨hData,hdom⟩ := localData_smooth_domain hK hu hf hsep
  let T (s : ℝ) (v : P) := deriv (X · v) s
  let Q (s : ℝ) (v : P) := deriv (T · v) s
  have hT : ContDiffOn ℝ ∞ (uncurry T) (univ ×ˢ K) := spatial_deriv_smooth hu hX.smooth
  have hQ : ContDiffOn ℝ ∞ (uncurry Q) (univ ×ˢ K) := spatial_deriv_smooth hu hT
  let base (p : H) := p.1.1
  let avg (p : H) := (p.1.1,p.2)
  have hc : ContDiff ℝ ∞ base := contDiff_fst.fst
  have hc' : ContDiff ℝ ∞ avg := contDiff_fst.fst.prodMk contDiff_snd
  have hc₀ : MapsTo base S (univ ×ˢ K) := fun _ h ↦ ⟨mem_univ _,h.1⟩
  have hc₁ : MapsTo avg S ((univ ×ˢ K) ×ˢ univ) := fun _ h ↦ ⟨⟨mem_univ _,h.1⟩,mem_univ _⟩
  have hX' := hX.smooth.comp hc.contDiffOn hc₀
  have hV := hT.comp hc.contDiffOn hc₀
  have hU := (weightedAverage_family_smooth hK hu hQ 1).comp hc'.contDiffOn hc₁
  refine (normalizedTemporal_smooth.comp (hData.prodMk (hX'.prodMk (hV.prodMk hU)))
    (fun p hp ↦ hdom hp)).congr ?_
  intro p hp
  have hx : ContDiff ℝ ∞ (X · p.1.1.2) := by
    apply contDiffOn_univ.mp
    let j : ℝ →ᴬ[ℝ] ℝ × P := freezeRight p.1.1.2
    exact hX.smooth.comp j.contDiff.contDiffOn
      (show MapsTo j univ (univ ×ˢ K) from fun _ _ ↦ ⟨mem_univ _,hp.1⟩)
  exact normalizedTemporal_eq (hf.framed _ hp.1) hx _ _ _ zero_lt_one
    (hsep p.1.1.1 p.1.1.2 hp.1 p.1.2 hp.2.1 p.2 hp.2.2.1 hp.2.2.2)
    (by simpa only [modelAt,localData,div_one,inv_one,one_smul] using (hdom hp).2)

set_option maxHeartbeats 3000000 in
theorem temporalRest_uniform {L m : ℝ} (hL : 0 < L) (hm : 0 < m) (M : ℕ → ℝ) :
    ∃ ρ > 0, ρ ≤ 1 ∧ ∀ N, ∃ B ≥ 0, ∀ {K : Set P} {lam : P → ℝ} {γ e₁ e₂ X : ℝ → P → ℝ³},
    Convex ℝ K → UniqueDiffOn ℝ K → IsTubeFamily L (N+3) M m K lam γ e₁ e₂ →
    IsBoundedFamily (N+3) M K X →
    ∀ n k, n+k ≤ N → ∀ s v, v ∈ K → ∀ (z : ℝ²) (h : ℝ),
      ‖z‖ < ρ → |h| ≤ L/2 → 0 < ‖z‖+|h| →
      (‖z‖+|h|)^k *
        ‖iteratedFDerivWithin ℝ n
          (fun p : ℝ × P ↦ iteratedFDeriv ℝ k
            (fun w ↦ temporalFullRest (γ · p.2) (e₁ · p.2) (e₂ · p.2) (X · p.2) p.1 w h) z)
          (univ ×ˢ K) (s,v)‖ ≤ B := by
  obtain ⟨ρ₀,hρ₀,hsep⟩ := tube_distance (P := P) hL hm M
  let ρ := min ρ₀ 1
  let ε := min m 1 / 8
  have hε : 0 < ε := div_pos (lt_min hm zero_lt_one) (by norm_num)
  refine ⟨ρ,lt_min hρ₀ zero_lt_one,min_le_right _ _,?_⟩
  intro N
  obtain ⟨D,hD,hdata⟩ := localData_jetBound (P := P) (M := M) (N := N) (1+L/2) (by positivity)
  obtain ⟨C,hC,hb⟩ := boundedFamily_jetBound (H := P) (E := ℝ³) (N+3) M
  obtain ⟨B,hB,hout⟩ := normalized_temporal_bound (H := (ℝ × P) × ℝ²) N
    (show 0 ≤ max D C by positivity) hε
  refine ⟨B,hB,?_⟩
  intro K lam γ e₁ e₂ X hK hu hf hX n k hnk s v hv z h hz hh he
  let e := ‖z‖+|h|
  let V : Set ℝ² := {w | ‖w‖ < ρ} ∩ Metric.ball z (e/2)
  let A := dilateAt e z
  let U := A ⁻¹' V
  have hV : IsOpen V := (isOpen_lt continuous_norm continuous_const).inter Metric.isOpen_ball
  have hU : IsOpen U := hV.preimage A.continuous
  have hzV : z ∈ V := ⟨hz,Metric.mem_ball_self (half_pos he)⟩
  have h₀ : (0 : ℝ²) ∈ U := by change z+e • (0:ℝ²) ∈ V; simpa using hzV
  have hUb (w : ℝ²) (hw : w ∈ U) : ‖w‖ ≤ 1 := by
    have H := (show A w ∈ V from hw).2
    rw [Metric.mem_ball,dist_eq_norm] at H
    change ‖z+e • w-z‖ < e/2 at H
    rw [add_sub_cancel_left,norm_smul,Real.norm_of_nonneg he.le] at H
    have H' : e * ‖w‖ < e * (1/2) := by convert H using 1; ring
    exact ((mul_lt_mul_iff_right₀ he).mp H').le.trans (by norm_num)
  have he' : |e| ≤ 1+L/2 := by rw [abs_of_pos he]; exact add_le_add (hz.le.trans (min_le_right _ _)) hh
  have hh' : |h/e| ≤ 1 := by
    rw [abs_div,abs_of_pos he,div_le_one he]
    exact le_add_of_nonneg_left (norm_nonneg _)
  have hz' : ‖e⁻¹ • z‖ ≤ 1 := by
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr he.le),inv_mul_eq_div,div_le_one he]
    exact le_add_of_nonneg_right (abs_nonneg _)
  let f (p : (ℝ × P) × ℝ²) := localData (γ · p.1.2) (e₁ · p.1.2) (e₂ · p.1.2) p.1.1 (A p.2) h e
  have hfData : JetBound N ((univ ×ˢ K) ×ˢ U) f D := by
    apply (hdata hK hu hU hUb hf.curve hf.fst hf.snd (e⁻¹ • z) h e hz' hh' he').congr
    intro p hp
    have H : e⁻¹ • A p.2 = e⁻¹ • z + p.2 := by
      change e⁻¹ • (z+e • p.2) = _
      rw [smul_add,smul_smul,inv_mul_cancel₀ he.ne',one_smul]
    simp only [f,localData,← map_smul,H]
  have hXu := hb hX
  have hVx := spatial_jetBound hu hXu
  have hQx := spatial_jetBound hu hVx
  have hX' := lift_jetBound hu hU (hXu.of_le_order (by omega : N ≤ N+3))
  have hV' := lift_jetBound hu hU (hVx.of_le_order (by omega : N ≤ N+2))
  have hU' := lift_jetBound hu hU (spatial_average_jetBound hK hu
    (hQx.of_le_order (by omega : N ≤ N+1)) 1 h)
  let u (p : (ℝ × P) × ℝ²) : TemporalData := (f p,X p.1.1 p.1.2,
    deriv (X · p.1.2) p.1.1,weightedAverage (deriv (deriv (X · p.1.2))) 1 p.1.1 h)
  have hs : UniqueDiffOn ℝ (((univ : Set ℝ) ×ˢ K) ×ˢ U) := (uniqueDiffOn_univ.prod hu).prod hU.uniqueDiffOn
  have huData : JetBound N ((univ ×ˢ K) ×ˢ U) u (max D C) := by
    apply ((hfData.pair (hX'.pair (hV'.pair hU' hs) hs) hs).mono (by simp)).congr
    intro p hp
    rfl
  have hlower (p : (ℝ × P) × ℝ²) (hp : p ∈ (univ ×ˢ K) ×ˢ U) :
      ε ≤ radiusAt (u p).1 ∧ ε ≤ modelAt (u p).1 := by
    have hap : A p.2 ∈ V := hp.2
    have hhV : ‖A p.2-z‖ < e/2 := by simpa only [Metric.mem_ball,dist_eq_norm] using hap.2
    have hc : ‖z‖ ≤ ‖A p.2‖ + ‖A p.2-z‖ := by
      simpa only [show A p.2 + -(A p.2-z) = z by abel,norm_neg] using norm_add_le (A p.2) (-(A p.2-z))
    have hsum : e/2 ≤ ‖A p.2‖ + |h| := by
      change (‖z‖+|h|)/2 ≤ _
      linarith
    have hdist := hsep (show 2 ≤ N+3 by omega) hu hf p.1.1 p.1.2 hp.1.2 (A p.2)
      (hap.1.trans_le (min_le_left _ _)) h hh
    exact localData_lower (hf.framed _ hp.1.2) hm
      (chord_speed_lower hL hf hp.1.2 p.1.1) _ _ _ he hsum hdist
  have hJ := hout hs huData hlower
  let G (p : (ℝ × P) × ℝ²) :=
    temporalFullRest (γ · p.1.2) (e₁ · p.1.2) (e₂ · p.1.2) (X · p.1.2) p.1.1 p.2 h
  have hEq : EqOn (fun p : (ℝ × P) × ℝ² ↦ G (p.1,A p.2)) (normalizedTemporalRest ∘ u)
      ((univ ×ˢ K) ×ˢ U) := by
    intro p hp
    have H := hlower p hp
    have hr : 0 < ‖tubePoint (γ · p.1.2) (e₁ · p.1.2) (e₂ · p.1.2) p.1.1 (A p.2) -
        γ (p.1.1+h) p.1.2‖ := by
      rw [offset_eq (hf.framed _ hp.1.2) _ _ _ he,norm_smul,Real.norm_of_nonneg he.le]
      exact mul_pos he (hε.trans_le H.1)
    have hd : 0 < normalizedModel h (NormalKernel.columns (e₁ p.1.1 p.1.2) (e₂ p.1.1 p.1.2) (A p.2))
        (deriv (γ · p.1.2) p.1.1) := by
      rw [model_scale _ _ h he]
      exact mul_pos he (hε.trans_le H.2)
    have hXfixed : ContDiff ℝ ∞ (X · p.1.2) := by
      apply contDiffOn_univ.mp
      let S : ℝ →ᴬ[ℝ] ℝ × P := freezeRight p.1.2
      exact hX.smooth.comp S.contDiff.contDiffOn (fun _ _ ↦ ⟨mem_univ _,hp.1.2⟩)
    exact normalizedTemporal_eq (hf.framed _ hp.1.2) hXfixed _ _ _ he hr hd
  let inv (q : (ℝ × P) × ℝ²) := (q.1,e⁻¹ • (q.2-z))
  have hi : ContDiff ℝ ∞ inv := by unfold inv; fun_prop
  have hleft (w : ℝ²) : A (e⁻¹ • (w-z)) = w := by
    change z+e • (e⁻¹ • (w-z)) = _
    rw [smul_smul,mul_inv_cancel₀ he.ne',one_smul]
    abel
  have hmaps : MapsTo inv ((univ ×ˢ K) ×ˢ V) ((univ ×ˢ K) ×ˢ U) := by
    intro q hq
    refine ⟨hq.1,?_⟩
    change A (e⁻¹ • (q.2-z)) ∈ V
    rw [hleft]
    exact hq.2
  have hg : ContDiffOn ℝ ∞ G ((univ ×ˢ K) ×ˢ V) := by
    refine ((hJ.smooth.congr hEq).comp hi.contDiffOn hmaps).congr ?_
    intro p _
    change G p = G (p.1,A (e⁻¹ • (p.2-z)))
    rw [hleft]
  have hp : (s,v) ∈ (univ : Set ℝ) ×ˢ K := ⟨mem_univ _,hv⟩
  have H := scaled_mixed_bound (S := (univ : Set ℝ) ×ˢ K) (f := G) (p := (s,v))
    (uniqueDiffOn_univ.prod hu) hV hp hzV hg n k he
  have hp0 : ((s,v),(0:ℝ²)) ∈ (univ ×ˢ K) ×ˢ U := ⟨hp,h₀⟩
  have Hj := hJ.bound (n+k) hnk _ hp0
  rw [← hEq.iteratedFDerivWithin (n+k) hp0] at Hj
  exact H.trans Hj

theorem integrated_temporal_symbol {L m : ℝ} (hL : 0 < L) (hm : 0 < m) (M : ℕ → ℝ) :
    ∃ ρ > 0, ∀ N, ∃ B, ∀ {K : Set P} {lam : P → ℝ} {γ e₁ e₂ X : ℝ → P → ℝ³},
    Convex ℝ K → UniqueDiffOn ℝ K → IsTubeFamily L (N+3) M m K lam γ e₁ e₂ →
    IsBoundedFamily (N+3) M K X →
    IsTubeSymbol N B ρ 0 0 K (fun s v z ↦
      ∫ h in -(L/2)..(L/2), temporalFullRest (γ · v) (e₁ · v) (e₂ · v) (X · v) s z h) := by
  obtain ⟨ρ₀,hρ₀,_,hker⟩ := temporalRest_uniform (P := P) hL hm M
  obtain ⟨ρ₁,hρ₁,hsep⟩ := tube_distance (P := P) hL hm M
  let ρ := min ρ₀ ρ₁
  refine ⟨ρ,lt_min hρ₀ hρ₁,?_⟩
  intro N
  obtain ⟨C,hC,hbound⟩ := hker N
  let a := L/2
  have ha : 0 < a := half_pos hL
  refine ⟨C*L,?_⟩
  intro K lam γ e₁ e₂ X hK hu hf hX
  let S : Set (ℝ × P) := univ ×ˢ K
  let V : Set ℝ² := {z | 0 < ‖z‖ ∧ ‖z‖ < ρ}
  have hs : Convex ℝ S := convex_univ.prod hK
  have hsu : UniqueDiffOn ℝ S := uniqueDiffOn_univ.prod hu
  have hV : IsOpen V := (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  let F (p : ((ℝ × P) × ℝ²) × ℝ) := temporalFullRest (γ · p.1.1.2) (e₁ · p.1.1.2)
    (e₂ · p.1.1.2) (X · p.1.1.2) p.1.1.1 p.1.2 p.2
  have hfAll := temporalFullRest_smooth hK hu hf hX (L := L) (ρ := ρ) (m := m)
    (fun s v hv z hz h hh hp ↦ lt_of_lt_of_le (offset_weight_pos hm (norm_nonneg z) hp)
      (hsep (by omega : 2 ≤ N+3) hu hf s v hv z (hz.trans_le (min_le_right _ _)) h hh))
  have hF : ContDiffOn ℝ ∞ F ((S ×ˢ V) ×ˢ Icc (-a) a) :=
    hfAll.mono fun _ hx ↦ ⟨hx.1.1.2,hx.1.2.2,abs_le.mpr hx.2,add_pos_of_pos_of_nonneg hx.1.2.1 (abs_nonneg _)⟩
  let U₀ : Set ((ℝ × P) × ℝ²) := univ ×ˢ V
  have hS₀ : Convex ℝ (S ×ˢ (univ : Set ℝ²)) := hs.prod convex_univ
  have hU₀ : IsOpen U₀ := isOpen_univ.prod hV
  have hD₀ : (S ×ˢ univ) ∩ U₀ = S ×ˢ V := by ext x; simp [U₀,Set.mem_prod]
  have hSu₀ : UniqueDiffOn ℝ ((S ×ˢ univ) ∩ U₀) := by rw [hD₀]; exact hsu.prod hV.uniqueDiffOn
  have hF₀ : ContDiffOn ℝ ∞ (fun p : (ℝ × P) × ℝ² ↦ ∫ h in -a..a, F (p,h)) (S ×ˢ V) := by
    rw [← hD₀]
    exact interval_integral_contDiffOn hS₀ hU₀ hSu₀ (by linarith) (by rwa [hD₀])
  refine ⟨hF₀,?_⟩
  intro n k hnk s v hv z hz hz'
  have hp : (s,v) ∈ S := ⟨mem_univ _,hv⟩
  have hzV : z ∈ V := ⟨hz,hz'⟩
  have hmixed := interval_integral_mixed hs isOpen_univ (by simpa only [inter_univ] using hsu)
    hV (a := -a) (b := a) (by linarith) (F := F)
    (by simpa only [inter_univ] using hF) n k (show (s,v) ∈ S ∩ univ from ⟨hp,mem_univ _⟩) hzV
  rw [inter_univ] at hmixed
  rw [hmixed.1]
  have H := intervalIntegral.norm_integral_le_of_norm_le_const
    (C := C*(‖z‖^k)⁻¹) (f := fun h ↦ iteratedFDerivWithin ℝ n
      (fun p ↦ iteratedFDeriv ℝ k (fun w ↦ F ((p,w),h)) z) S (s,v)) (a := -a) (b := a)
  have he : |a- -a| = L := by
    rw [abs_of_nonneg (by linarith : 0 ≤ a- -a)]
    dsimp only [a]
    ring
  rw [he] at H
  have H' := H fun h hh ↦ by
    have hh' : |h| ≤ L/2 := abs_le.mpr (Ioc_subset_Icc_self (by
      rwa [uIoc_of_le (by linarith : -a ≤ a)] at hh))
    have hhB := hbound hK hu hf hX n k hnk s v hv z h (hz'.trans_le (min_le_left _ _)) hh' (by positivity)
    rw [← div_eq_mul_inv]
    apply (le_div_iff₀ (pow_pos hz _)).mpr
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (le_add_of_nonneg_right (abs_nonneg h)) _)
      (norm_nonneg _)).trans hhB
  simpa only [sub_zero,zero_sub,zpow_neg,zpow_natCast,pow_zero,mul_one,mul_right_comm] using H'

end GPFilament.PhaseKernel

end
