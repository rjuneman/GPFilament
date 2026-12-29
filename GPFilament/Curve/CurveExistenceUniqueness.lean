/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Curve.CurveExistenceGauge
import GPFilament.Curve.CurveExistenceBounds

/-! # Continuation of uniqueness from small graphs -/

@[expose] public noncomputable section

open Set Filter MeasureTheory Function
open scoped Topology ContDiff InnerProductSpace Matrix Interval

namespace GPFilament.CurveExistence

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

variable {L T : ℝ} [Fact (0 < L)]

theorem modest_graph {R 𝔞 α c : ℝ} {b : ℝ → Background} (hT : 0 < T)
    (hb : IsBackgroundPath L T R 𝔞 α c b) {γ : ℝ → ℝ → ℝ³}
    (hγ : IsConstantSpeedFamily L T γ) :
    ∃ (f : ℝ → ℝ → ℝ²) (β : ℝ → ℝ) (g : ℝ → ℝ → ℝ),
      ContDiffOn ℝ ∞ (fun p : ℝ×ℝ ↦ (f p.1 p.2,β p.2,g p.1 p.2,speed γ p.2)) (timeSlab T) ∧
      (∀ t ∈ Icc 0 T, (graphFamily b f g · t) = (γ · t)) ∧
      (∀ t ∈ Icc 0 T, Periodic (f · t) L ∧ IsSmoothPeriodic L (g · t) ∧ circleMean L (g · t) = β t) ∧
      (∀ t ∈ Icc 0 T, ∀ {f' : ℝ → ℝ²} {g' : ℝ → ℝ}, (b t).graph f' g' = (γ · t) →
        (f · t) = f' ∧ (g · t) = g') := by
  let d (s t : ℝ) := γ s t - (b t).c s
  let f (s t : ℝ) : ℝ² := !₂[⟪d s t,(b t).e₁ s⟫_ℝ,⟪d s t,(b t).e₂ s⟫_ℝ]
  let g (s t : ℝ) := ⟪d s t,deriv (b t).c s⟫_ℝ
  let β (t : ℝ) := circleMean L (g · t)
  have hd := hγ.embedded.smooth.sub hb.smooth.fst
  have hc := contDiffOn_deriv hT (f := fun s t ↦ (b t).c s) hb.smooth.fst
  have hg : ContDiffOn ℝ ∞ (uncurry g) (timeSlab T) := hd.inner ℝ hc
  have hdP (t : ℝ) (ht : t ∈ Icc 0 T) : Periodic (d · t) L :=
    (hγ.embedded.periodic t ht).sub (hb.slice t ht).1.loop.periodic
  have hp (t : ℝ) (ht : t ∈ Icc 0 T) : Periodic (g · t) L :=
    periodic_inner (hdP t ht) (by simpa only [iteratedDeriv_one] using periodic_iterated (hb.slice t ht).1.loop.periodic 1)
  have hf : ContDiffOn ℝ ∞ (uncurry f) (timeSlab T) := by
    apply (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm.contDiff.comp_contDiffOn
    apply contDiffOn_pi.mpr
    intro i
    fin_cases i
    · exact hd.inner ℝ hb.smooth.snd.fst
    · exact hd.inner ℝ hb.smooth.snd.snd
  have hβ : ContDiffOn ℝ ∞ (fun p : ℝ×ℝ ↦ β p.2) (timeSlab T) := by
    let x := CurveMap.cutPath g hg hp
    let M : C(AddCircle L,ℝ) →L[ℝ] C(AddCircle L,ℝ) := ContinuousLinearMap.const (R := ℝ) (AddCircle L) ∘L ChartPrimitive.mean
    have H := smooth_eval_circle (z := x) hT (U := univ) M.contDiff.contDiffOn
      (fun a v _ ↦ ⟨mem_univ _,by ext s; exact ChartPrimitive.mean_translateCircle v a⟩)
      (fun _ _ ↦ mem_univ _)
    refine H.congr fun p hx ↦ ?_
    change β p.2 = ChartPrimitive.mean (CurveMap.circleAt x p.2)
    rw [ChartPrimitive.mean_apply]
    apply congrArg (circleMean L)
    funext s
    rw [CurveMap.circleAt_apply,CurveMap.cutPath_apply,ite_eq_left hx.2]
  have hlam := smooth_speed hT hγ.embedded
  refine ⟨f,β,g,hf.prodMk (hβ.prodMk (hg.prodMk hlam)),fun t ht ↦ ?_,fun t ht ↦ ?_,?_⟩
  · funext s
    have H := (hb.slice t ht).1.loop.framed.expand s (d s t)
    have H' : g s t • deriv (b t).c s + f s t 0 • (b t).e₁ s + f s t 1 • (b t).e₂ s = d s t := by
      simpa only [framedTangent,inv_one,one_smul,f,g,Matrix.cons_val_zero,Matrix.cons_val_one] using H
    change (b t).graph (f · t) (g · t) s = γ s t
    simp only [Background.graph]
    calc
      _ = (b t).c s + (g s t • deriv (b t).c s + f s t 0 • (b t).e₁ s + f s t 1 • (b t).e₂ s) := by abel
      _ = γ s t := by rw [H']; dsimp [d]; abel
  · refine ⟨fun s ↦ ?_,⟨contDiff_slice hg ht,hp t ht⟩,rfl⟩
    exact WithLp.ofLp_injective 2 (funext fun i ↦ by
      fin_cases i
      · exact (periodic_inner (hdP t ht) (hb.slice t ht).1.loop.periodic_fst) s
      · exact (periodic_inner (hdP t ht) (hb.slice t ht).1.loop.periodic_snd) s)
  · intro t ht f' g' he
    have B := (hb.slice t ht).1.loop.framed
    have vals (s : ℝ) : f s t = f' s ∧ g s t = g' s := by
      have Hd : d s t = g' s • deriv (b t).c s +
          (f' s 0 • (b t).e₁ s + f' s 1 • (b t).e₂ s) := by
        dsimp only [d]
        rw [← congrFun he s,Background.graph]
        abel
      have H := B.normal_coeffs s (f' s)
      have hτ : framedTangent 1 (b t).c s = deriv (b t).c s := by simp [framedTangent]
      rw [hτ] at H
      have H₁ := B.inner_tangent_fst s
      have H₂ := B.inner_tangent_snd s
      rw [hτ] at H₁ H₂
      refine ⟨WithLp.ofLp_injective 2 (funext fun i ↦ ?_),?_⟩
      · fin_cases i
        · change ⟪d s t,(b t).e₁ s⟫_ℝ = f' s 0
          rw [Hd,inner_add_left,real_inner_smul_left,H₁,mul_zero,zero_add,H.2.1]
        · change ⟪d s t,(b t).e₂ s⟫_ℝ = f' s 1
          rw [Hd,inner_add_left,real_inner_smul_left,H₂,mul_zero,zero_add,H.2.2]
      · change ⟪d s t,deriv (b t).c s⟫_ℝ = _
        rw [Hd,inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq,B.speed,H.1]
        ring
    exact ⟨funext fun s ↦ (vals s).1,funext fun s ↦ (vals s).2⟩

theorem close_near_time {E : Type*} [NormedAddCommGroup E] {f : ℝ → ℝ → E}
    (hf : ContinuousOn (uncurry f) (timeSlab T))
    (hp : ∀ t ∈ Icc 0 T, Periodic (f · t) L) {t : ℝ} (ht : t ∈ Icc 0 T) {r : ℝ}
    (h : ∀ s, ‖f s t‖ < r) :
    ∀ᶠ u in 𝓝[Icc 0 T] t, ∀ s, ‖f s u‖ < r := by
  have H (s : ℝ) (_ : s ∈ Icc 0 L) :
      {p : ℝ×ℝ | ‖f p.2 p.1‖ < r} ∈ (𝓝[Icc 0 T] t) ×ˢ 𝓝 s := by
    rw [← nhdsWithin_univ s,← nhdsWithin_prod_eq]
    have hm : MapsTo (fun p : ℝ × ℝ ↦ (p.2,p.1)) (Icc 0 T ×ˢ univ) (timeSlab T) :=
      fun p hp' ↦ ⟨hp'.2,hp'.1⟩
    have hc : ContinuousOn (fun p : ℝ×ℝ ↦ f p.2 p.1) (Icc 0 T ×ˢ univ) :=
      hf.comp (continuous_snd.prodMk continuous_fst).continuousOn hm
    exact (hc (t,s) ⟨ht,mem_univ _⟩).norm (gt_mem_nhds (h s))
  obtain ⟨V,hV,U,hU,hVU⟩ := Filter.mem_prod_iff.mp
    (isCompact_Icc.mem_prod_nhdsSet_of_forall (K := Icc 0 L) H)
  filter_upwards [hV,self_mem_nhdsWithin] with u hu hu'
  intro s
  obtain ⟨x,hx,he⟩ := periodic_representative (hp u hu') s
  rw [he]
  exact hVU (show (u,x) ∈ V ×ˢ U from ⟨hu,subset_of_mem_nhdsSet hU (Ico_subset_Icc_self hx)⟩)

theorem graph_equation_of_law {δ ε R 𝔞 ρ ρ₁ : ℝ} {w : ℝ → ℝ} {b : ℝ → Background}
    {f : ℝ → ℝ → ℝ²} {β : ℝ → ℝ} {g : ℝ → ℝ → ℝ}
    {U : Set C(AddCircle L,StateJet × BackgroundJet)}
    {G : C(AddCircle L,StateJet × BackgroundJet) → C(AddCircle L,ℝ² × ℝ)}
    {γ₀ γ : ℝ → ℝ → ℝ³} {a : ℝ → ℝ → ℝ} (hT : 0 < T) (hF : IsFieldMap L R ρ ρ₁ U G)
    (h : SolvesRefinedLaw L T δ ε w γ₀ γ a)
    (hb : IsBackgroundPath L T R 𝔞 |Real.log ε|⁻¹ (coreConstant w (δ/ε)) b)
    (hg : IsGraphPath L T ρ ρ₁ b f β g (speed γ))
    (he : ∀ t ∈ Icc 0 T, (graphFamily b f g · t) = (γ · t)) :
    SolvesGraphEquation T |Real.log ε|⁻¹ (coreConstant w (δ/ε)) b G f β := by
  intro t ht
  rw [hF.eq (hb.slice t ht).1 (hb.slice t ht).2 (hg.small t ht).1 (hg.small t ht).2 (hg.chart t ht)]
  congr 1
  funext s
  have hdt (x : ℝ) : derivWithin (graphFamily b f g x) (Icc 0 T) t =
      derivWithin (γ x) (Icc 0 T) t :=
    derivWithin_congr (fun τ hτ ↦ congrFun (he τ hτ) x) (congrFun (he t ht) x)
  have hΓ : (b t).graph (f · t) (g · t) = (γ · t) := he t ht
  simp only [reducedField,relativeVelocity,hΓ]
  simpa only [hdt,lift_of_law hT h ht] using graph_velocity_projection hb hg hT ht s

omit [Fact (0 < L)] in
theorem prefix_agreement_closed {E : Type*} [TopologicalSpace E] [T2Space E] {γ γ' : ℝ → ℝ → E}
    (hT : 0 ≤ T) (hγ : ContinuousOn (uncurry γ) (timeSlab T))
    (hγ' : ContinuousOn (uncurry γ') (timeSlab T)) :
    IsClosed {t ∈ Icc (0:ℝ) T | ∀ τ ∈ Icc 0 t, (γ · τ) = (γ' · τ)} := by
  let A (s τ : ℝ) := {t ∈ Icc (0:ℝ) T | γ s (min t τ) = γ' s (min t τ)}
  have hA (s τ : ℝ) (hτ : τ ∈ Icc 0 T) : IsClosed (A s τ) := by
    have hm : MapsTo (fun t : ℝ ↦ (s,min t τ)) (Icc 0 T) (timeSlab T) :=
      fun t ht ↦ ⟨mem_univ _,le_min ht.1 hτ.1,(min_le_left _ _).trans ht.2⟩
    have hc : Continuous (fun t : ℝ ↦ (s,min t τ)) :=
      continuous_const.prodMk (continuous_id.min continuous_const)
    exact isClosed_Icc.isClosed_eq (hγ.comp hc.continuousOn hm) (hγ'.comp hc.continuousOn hm)
  have he : {t ∈ Icc (0:ℝ) T | ∀ τ ∈ Icc 0 t, (γ · τ) = (γ' · τ)} =
      ⋂ (s : ℝ) (τ : Icc (0:ℝ) T), A s τ := by
    ext t
    simp only [A,mem_iInter,mem_ofPred_eq]
    constructor
    · intro ht s τ
      exact ⟨ht.1,congrFun (ht.2 _ ⟨le_min ht.1.1 τ.2.1,min_le_left _ _⟩) s⟩
    · intro ht
      have htc := (ht 0 ⟨0,⟨le_rfl,hT⟩⟩).1
      refine ⟨htc,fun τ hτ ↦ funext fun s ↦ ?_⟩
      have hτ' : τ ∈ Icc 0 T := ⟨hτ.1,hτ.2.trans htc.2⟩
      simpa only [min_eq_right hτ.2] using (ht s ⟨τ,hτ'⟩).2
  rw [he]
  exact isClosed_iInter fun s ↦ isClosed_iInter fun τ ↦ hA s τ τ.2

set_option maxHeartbeats 600000 in
theorem continue_unique {δ ε R 𝔞 ρ r ρ₁ : ℝ} {w : ℝ → ℝ} {b : ℝ → Background}
    {f : ℝ → ℝ → ℝ²} {β : ℝ → ℝ} {g : ℝ → ℝ → ℝ} {lam : ℝ → ℝ}
    {U : Set C(AddCircle L,StateJet × BackgroundJet)}
    {G : C(AddCircle L,StateJet × BackgroundJet) → C(AddCircle L,ℝ² × ℝ)}
    {γ₀ γ' : ℝ → ℝ → ℝ³} {a' : ℝ → ℝ → ℝ}
    (hT : 0 < T) (hrρ : r ≤ ρ)
    (hF : IsFieldMap L R ρ ρ₁ U G)
    (hb : IsBackgroundPath L T R 𝔞 |Real.log ε|⁻¹ (coreConstant w (δ/ε)) b)
    (hg : IsGraphPath L T r ρ₁ b f β g lam)
    (hsmall : ∀ t ∈ Icc 0 T, (∀ s, |g s t| < ρ₁) ∧ |lam t - 1| < ρ₁)
    (hγ : IsConstantSpeedFamily L T (graphFamily b f g))
    (hinit : ∀ s, graphFamily b f g s 0 = γ₀ s 0)
    (hG : SolvesGraphEquation T |Real.log ε|⁻¹ (coreConstant w (δ/ε)) b G f β)
    (hu : ∀ {S : ℝ} {f' : ℝ → ℝ → ℝ²} {β' : ℝ → ℝ} {g' : ℝ → ℝ → ℝ}
      {lam' : ℝ → ℝ}, 0 < S →
      IsBackgroundPath L S R 𝔞 |Real.log ε|⁻¹ (coreConstant w (δ/ε)) b →
      IsGraphPath L S r ρ₁ b f β g lam → IsGraphPath L S r ρ₁ b f' β' g' lam' →
      SolvesGraphEquation S |Real.log ε|⁻¹ (coreConstant w (δ/ε)) b G f β →
      SolvesGraphEquation S |Real.log ε|⁻¹ (coreConstant w (δ/ε)) b G f' β' →
      (∀ s, f s 0 = f' s 0) → β 0 = β' 0 → ∀ t ∈ Icc 0 S, (∀ s, f s t = f' s t) ∧ β t = β' t)
    (h' : SolvesRefinedLaw L T δ ε w γ₀ γ' a') :
    ∀ t ∈ Icc 0 T, ∀ s, γ' s t = graphFamily b f g s t := by
  let γ := graphFamily b f g
  obtain ⟨f',β',g',hs,heq,hper,hcoords⟩ := modest_graph hT hb h'.constant_speed
  let E := {t ∈ Icc (0:ℝ) T | ∀ τ ∈ Icc 0 t, (γ · τ) = (γ' · τ)}
  have h0 : 0 ∈ E := by
    refine ⟨⟨le_rfl,hT.le⟩,fun τ hτ ↦ ?_⟩
    have H := le_antisymm hτ.2 hτ.1
    subst τ
    exact funext fun s ↦ (hinit s).trans (h'.initial s).symm
  have hc : IsClosed E := prefix_agreement_closed hT.le hγ.embedded.smooth.continuousOn
    h'.constant_speed.embedded.smooth.continuousOn
  obtain ⟨t₀,ht₀,hmax⟩ := ((isCompact_Icc : IsCompact (Icc (0:ℝ) T)).of_isClosed_subset hc
    (fun _ hx ↦ hx.1)).exists_isMaxOn ⟨0,h0⟩ continuous_id.continuousOn
  suffices hh : t₀ = T by
    intro t ht s
    exact (congrFun (ht₀.2 t (by rwa [hh])) s).symm
  by_contra hn
  have htT : t₀ < T := lt_of_le_of_ne ht₀.1.2 hn
  have hproj (τ : ℝ) (hτ : τ ∈ Icc 0 t₀) :
      (f' · τ) = (f · τ) ∧ (g' · τ) = (g · τ) ∧ β' τ = β τ ∧ speed γ' τ = lam τ := by
    have hτ' := Icc_subset_Icc_right ht₀.1.2 hτ
    have hp := hcoords τ hτ' (ht₀.2 τ hτ)
    exact ⟨hp.1,hp.2,by rw [← (hper τ hτ').2.2,← (hg.chart τ hτ').mean,hp.2],
      (congrArg (fun w : ℝ → ℝ³ ↦ ‖deriv w 0‖) (ht₀.2 τ hτ).symm).trans (speed_eq_chart (hg.chart τ hτ'))⟩
  let good (τ : ℝ) := (∀ s, ∀ i ≤ 3, ‖iteratedDeriv i (f' · τ) s‖ < r) ∧
    |β' τ| < r ∧ (∀ s, |g' s τ| < ρ₁) ∧ |speed γ' τ-1| < ρ₁
  have hold (τ : ℝ) (hτ : τ ∈ Icc 0 t₀) : good τ := by
    have hp := hproj τ hτ
    have hτ' := Icc_subset_Icc_right ht₀.1.2 hτ
    exact ⟨fun s i hi ↦ by rw [hp.1]; exact (hg.small τ hτ').1 s i hi,
      by rw [hp.2.2.1]; exact (hg.small τ hτ').2,
      fun s ↦ by rw [congrFun hp.2.1 s]; exact (hsmall τ hτ').1 s,
      by rw [hp.2.2.2]; exact (hsmall τ hτ').2⟩
  have hg₀ := hold t₀ ⟨ht₀.1.1,le_rfl⟩
  have hfE (i : Fin 4) : ∀ᶠ u in 𝓝[Icc 0 T] t₀, ∀ s, ‖iteratedDeriv i.val (f' · u) s‖ < r :=
    close_near_time (contDiffOn_spaceJet hT hs.fst i.val).continuousOn
      (fun τ hτ ↦ periodic_iterated (hper τ hτ).1 i.val) ht₀.1
      (fun s ↦ hg₀.1 s i.val (by omega))
  have hgE := close_near_time (L := L) (f := g') hs.snd.snd.fst.continuousOn
    (fun τ hτ ↦ (hper τ hτ).2.1.periodic) ht₀.1
    (fun s ↦ by simpa only [Real.norm_eq_abs] using hg₀.2.2.1 s)
  have hcβ := hs.snd.fst.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
    (fun u hu' ↦ show (0,u) ∈ timeSlab T from ⟨mem_univ _,hu'⟩)
  have hclam := hs.snd.snd.snd.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
    (fun u hu' ↦ show (0,u) ∈ timeSlab T from ⟨mem_univ _,hu'⟩)
  have hnear : ∀ᶠ u in 𝓝[Icc 0 T] t₀, good u := by
    filter_upwards [Filter.eventually_all.mpr hfE,hgE,(hcβ t₀ ht₀.1).abs (gt_mem_nhds hg₀.2.1),
      ((hclam t₀ ht₀.1).sub_const 1).abs (gt_mem_nhds hg₀.2.2.2)] with u H J K Q
    exact ⟨fun s i hi ↦ H ⟨i,by omega⟩ s,K,fun s ↦ by simpa only [Real.norm_eq_abs] using J s,Q⟩
  obtain ⟨d,hd,hq⟩ := Metric.mem_nhdsWithin_iff.mp hnear
  let S := t₀ + min (d/2) ((T-t₀)/2)
  have hs₀ : t₀ < S := lt_add_of_pos_right _ (lt_min (half_pos hd) (by linarith))
  have hS : 0 < S := ht₀.1.1.trans_lt hs₀
  have hST : S ≤ T := by dsimp [S]; linarith [min_le_right (d/2) ((T-t₀)/2)]
  have hsub : Icc 0 S ⊆ Icc 0 T := Icc_subset_Icc_right hST
  have hslab : timeSlab S ⊆ timeSlab T := fun _ hx ↦ ⟨hx.1,hsub hx.2⟩
  have hgood (t : ℝ) (ht : t ∈ Icc 0 S) : good t := by
    by_cases h : t ≤ t₀
    · exact hold t ⟨ht.1,h⟩
    · refine hq ⟨?_,hsub ht⟩
      rw [Metric.mem_ball,Real.dist_eq,abs_of_nonneg (by linarith)]
      dsimp [S] at ht
      linarith [ht.2,min_le_left (d/2) ((T-t₀)/2)]
  have hbS : IsBackgroundPath L S R 𝔞 |Real.log ε|⁻¹ (coreConstant w (δ/ε)) b :=
    ⟨hb.smooth.mono hslab,fun t ht ↦ hb.slice t (hsub ht),
      fun s t ht ↦ (hb.rate s t (hsub ht)).mono hsub⟩
  have hgS : IsGraphPath L S r ρ₁ b f β g lam :=
    ⟨hg.smooth.mono hslab,fun t ht ↦ hg.chart t (hsub ht),fun t ht ↦ hg.small t (hsub ht)⟩
  have hgS' : IsGraphPath L S r ρ₁ b f' β' g' (speed γ') :=
    ⟨hs.mono hslab,fun t ht ↦
      ⟨⟨contDiff_slice hs.fst (hsub ht),(hper t (hsub ht)).1⟩,(hper t (hsub ht)).2.1,
        (hper t (hsub ht)).2.2,⟨fun s ↦ (hgood t ht).2.2.1 s |>.le,(hgood t ht).2.2.2.le⟩,
        fun s ↦ by
          change ‖deriv (graphFamily b f' g' · t) s‖ = speed γ' t
          rw [heq t (hsub ht)]
          exact h'.constant_speed.norm_deriv t (hsub ht) s⟩,
      fun t ht ↦ ⟨(hgood t ht).1,(hgood t ht).2.1⟩⟩
  have hLift' : SolvesRefinedLaw L S δ ε w γ₀ γ' a' := by
    refine ⟨⟨⟨h'.constant_speed.embedded.smooth.mono hslab,fun t ht ↦ h'.constant_speed.embedded.periodic t (hsub ht),
      fun t ht ↦ h'.constant_speed.embedded.injOn t (hsub ht),
      fun t ht ↦ h'.constant_speed.embedded.deriv_ne_zero t (hsub ht)⟩,
      fun t ht ↦ h'.constant_speed.norm_deriv t (hsub ht)⟩,h'.initial,h'.smooth.mono hslab,
      fun t ht ↦ h'.periodic t (hsub ht),fun t ht s ↦ ?_,fun t ht ↦ h'.gauge t (hsub ht),
      fun t ht ↦ h'.mean_zero t (hsub ht),h'.well_defined.1,h'.well_defined.2.1,
      fun t ht ↦ h'.well_defined.2.2 t (hsub ht)⟩
    exact ((timeSlice_differentiable h'.constant_speed.embedded.smooth (hsub ht) s).mono hsub
      |>.derivWithin (uniqueDiffOn_Icc hS t ht)).trans (h'.velocity t (hsub ht) s)
  have hEq' := graph_equation_of_law hS hF hLift' hbS
    (show IsGraphPath L S ρ ρ₁ b f' β' g' (speed γ') from
      ⟨hgS'.smooth,hgS'.chart,fun t ht ↦
        ⟨fun s i hi ↦ ((hgS'.small t ht).1 s i hi).trans_le hrρ,(hgS'.small t ht).2.trans_le hrρ⟩⟩)
    (fun t ht ↦ heq t (hsub ht))
  have hEq : SolvesGraphEquation S |Real.log ε|⁻¹ (coreConstant w (δ/ε)) b G f β := by
    intro t ht
    rw [← hG t (hsub ht)]
    apply congrArg (toCircle L)
    funext s
    have hf' := (timeSlice_differentiable (f := f) hg.smooth.fst (hsub ht) s).mono hsub
    have hβ' := (timeSlice_differentiable (f := fun _ t ↦ β t) hg.smooth.snd.fst (hsub ht) s).mono hsub
    exact Prod.ext (hf'.derivWithin (uniqueDiffOn_Icc hS t ht)) (hβ'.derivWithin (uniqueDiffOn_Icc hS t ht))
  have hp0 := hproj 0 ⟨le_rfl,ht₀.1.1⟩
  have hu' := hu hS hbS hgS hgS' hEq hEq' (fun s ↦ (congrFun hp0.1 s).symm) hp0.2.2.1.symm
  have hSE : S ∈ E := by
    refine ⟨⟨hS.le,hST⟩,fun t ht ↦ ?_⟩
    have hFf : (f · t) = (f' · t) := funext (hu' t ht).1
    have hFβ := (hu' t ht).2
    have h0' := hgS.chart t ht
    have h1' := hgS'.chart t ht
    rw [← hFf,← hFβ] at h1'
    have hchart := (hF.chart (hbS.slice t ht).1 (hbS.slice t ht).2 h0'.graph_smooth.1 h0'.graph_smooth.2
      (fun s i hi ↦ ((hgS.small t ht).1 s i hi).trans_le hrρ) ((hgS.small t ht).2.trans_le hrρ)).2
    obtain ⟨p,_,hp⟩ := hchart
    have H : ((g · t),lam t) = ((g' · t),speed γ' t) := (hp _ h0').trans (hp _ h1').symm
    rw [← heq t (hsub ht)]
    change (b t).graph (f · t) (g · t) = (b t).graph (f' · t) (g' · t)
    have hFg : (g · t) = (g' · t) := congrArg Prod.fst H
    rw [hFf,hFg]
  exact (not_le_of_gt hs₀) (hmax hSE)

end GPFilament.CurveExistence

end
