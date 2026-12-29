/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Curve.PathUniquenessEnergy
public import GPFilament.Curve.FieldData
public import GPFilament.Curve.CurveExistence
public import GPFilament.Curve.CurveMapField
public import GPFilament.Curve.CurveMapMain
public import GPFilament.Curve.PathUniquenessChart
public import GPFilament.Curve.PathUniquenessAssembly

@[expose] public noncomputable section

open Set
open scoped ContDiff

namespace GPFilament

open Function
open scoped ContDiff

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

theorem component_segment_small {ρ : ℝ}
    {f g : ℝ → ℝ²} {β γ θ : ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hfn : ∀ s, ∀ i ≤ 3, ‖iteratedDeriv i f s‖ < ρ)
    (hgn : ∀ s, ∀ i ≤ 3, ‖iteratedDeriv i g s‖ < ρ) (hβ : |β| < ρ) (hγ : |γ| < ρ)
    (hθ : θ ∈ Icc (0 : ℝ) 1) :
    (∀ s, ∀ i ≤ 3, ‖iteratedDeriv i ((1-θ) • f + θ • g) s‖ < ρ) ∧
      |(1-θ)*β + θ*γ| < ρ := by
  have hc : 0 ≤ 1-θ := sub_nonneg.mpr hθ.2
  have ha (x y : ℝ) (hx : x < ρ) (hy : y < ρ) : (1-θ)*x + θ*y < ρ := by
    have hm : max x y < ρ := max_lt hx hy
    calc
      _ ≤ (1-θ)*max x y + θ*max x y := add_le_add
        (mul_le_mul_of_nonneg_left (le_max_left _ _) hc)
        (mul_le_mul_of_nonneg_left (le_max_right _ _) hθ.1)
      _ = max x y := by ring
      _ < ρ := hm
  constructor
  · intro s i hi
    have hfi : ContDiffAt ℝ i f s := hf.contDiffAt.of_le (by simp)
    have hgi : ContDiffAt ℝ i g s := hg.contDiffAt.of_le (by simp)
    change ‖iteratedDeriv i (((1-θ) • f) + θ • g) s‖ < ρ
    have hadd : iteratedDeriv i (((1-θ) • f) + θ • g) s =
        iteratedDeriv i ((1-θ) • f) s + iteratedDeriv i (θ • g) s :=
      iteratedDeriv_add (hfi.const_smul (1-θ)) (hgi.const_smul θ)
    rw [hadd, iteratedDeriv_const_smul hfi, iteratedDeriv_const_smul hgi]
    exact (norm_add_le _ _).trans_lt (by
      simpa only [norm_smul, Real.norm_eq_abs, abs_of_nonneg hc, abs_of_nonneg hθ.1]
        using ha _ _ (hfn s i hi) (hgn s i hi))
  · exact (abs_add_le _ _).trans_lt (by
      simpa only [abs_mul, abs_of_nonneg hc, abs_of_nonneg hθ.1] using ha _ _ hβ hγ)


/-- The graph smallness hypotheses place every slice of the straight segment of
the two states inside the field domain. -/
theorem field_segment_mem {L R ρ ρ₁ 𝔞 δ 𝔠 : ℝ} [Fact (0 < L)]
    {U : Set C(AddCircle L, StateJet × BackgroundJet)}
    {𝔾 : C(AddCircle L, StateJet × BackgroundJet) → C(AddCircle L, ℝ² × ℝ)}
    (h𝔾 : IsFieldMap L R ρ ρ₁ U 𝔾) {b : Background} (hb : b.IsSmooth L 𝔞)
    (hbounded : b.IsBounded L R δ 𝔠) {f g : ℝ → ℝ²} {β γ θ : ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (hfp : Periodic f L) (hgp : Periodic g L)
    (hfn : ∀ s, ∀ i ≤ 3, ‖iteratedDeriv i f s‖ < ρ)
    (hgn : ∀ s, ∀ i ≤ 3, ‖iteratedDeriv i g s‖ < ρ) (hβ : |β| < ρ) (hγ : |γ| < ρ)
    (hθ : θ ∈ Icc (0 : ℝ) 1) :
    toCircle L (fun s ↦ (stateJet ((1-θ) • f + θ • g) ((1-θ)*β + θ*γ) s,
      backgroundJet b δ 𝔠 s)) ∈ U := by
  obtain ⟨hn,hm⟩ := component_segment_small hf hg hfn hgn hβ hγ hθ
  exact (h𝔾.chart hb hbounded ((hf.const_smul (1-θ)).add (hg.const_smul θ))
    (fun s ↦ by simp only [hfp s, hgp s]) hn hm).1

namespace PathUniqueness

open CurveMap LinearInverse
local notation "ℂ³" => EuclideanSpace ℂ (Fin 3)

variable {L T : ℝ} [Fact (0 < L)]

/-- View the normal state and its scalar mean as a graph on the time slab. -/
def ofComponents (f : ℝ → ℝ → ℝ²) (β : ℝ → ℝ)
    (hs : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ (f p.1 p.2, β p.2)) (univ ×ˢ Icc 0 T))
    (hp : ∀ t ∈ Icc 0 T, Periodic (f · t) L) : graphSpace L T := by
  let v := cutPath (L := L) (T := T) (fun s t ↦ split.symm (f s t, β t))
    (split.symm.contDiff.comp_contDiffOn hs)
    (fun t ht s ↦ congrArg split.symm (Prod.ext (hp t ht s) rfl))
  refine ⟨v, fun s s' t ↦ ?_⟩
  change (if t ∈ Icc 0 T then split.symm (f s t, β t) else 0) 2 =
    (if t ∈ Icc 0 T then split.symm (f s' t, β t) else 0) 2
  by_cases ht : t ∈ Icc 0 T
  · rw [ite_eq_left ht, ite_eq_left ht]
    rfl
  · rw [ite_eq_right ht, ite_eq_right ht]

omit [Fact (0 < L)] in
theorem ofComponents_eq {f : ℝ → ℝ → ℝ²} {β : ℝ → ℝ}
    {hs : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ (f p.1 p.2, β p.2)) (univ ×ˢ Icc 0 T)}
    {hp : ∀ t ∈ Icc 0 T, Periodic (f · t) L} {t : ℝ} (ht : t ∈ Icc 0 T) (s : ℝ) :
    (graphOf (ofComponents (L := L) f β hs hp) t s,meanOf (ofComponents (L := L) f β hs hp) t) =
      (f s t, β t) := by
  rw [← split_graph]
  change split (if t ∈ Icc 0 T then split.symm (f s t, β t) else 0) = _
  rw [ite_eq_left ht, split.apply_symm_apply]

theorem graphCoeff_zero_iff (w : graphSpace L T) (t : ℝ) :
    graphCoeff w t = 0 ↔ (∀ s, graphOf w t s = 0) ∧ meanOf w t = 0 := by
  constructor
  · intro h
    have H (s : ℝ) : (w.1 : ℝ → ℝ → StateValue) s t = 0 := by
      have hzero : stateFourier L (0 : ℝ → StateValue) = 0 := by
        have H : toCircle L (complexState ∘ (0 : ℝ → StateValue)) = 0 := by
          apply ContinuousMap.ext
          intro x
          induction x using QuotientAddGroup.induction_on with
          | H s =>
            have heq : complexState ∘ (0 : ℝ → StateValue) = (fun _ : ℝ ↦ (0 : ℂ³)) :=
              funext fun _ ↦ map_zero complexState
            rw [heq,toCircle_apply continuous_const (fun _ ↦ rfl)]
            rfl
        unfold stateFourier
        rw [H]
        change AddCircle.fourierCoeff (fun _ : AddCircle L ↦ (0 : ℂ³)) = 0
        rw [AddCircle.fourierCoeff_const]
        simp
      have he : stateFourier L (fun s ↦ (w.1 : ℝ → ℝ → StateValue) s t) +
          Complex.I • stateFourier L (0 : ℝ → StateValue) = stateFourier L 0 := by
        rw [hzero, smul_zero, add_zero, graphCoeff_eq]
        exact h
      exact congrFun (stateFourier_split_inj (pathSpace.smooth_space w.1 t)
        ⟨contDiff_const,fun _ ↦ rfl⟩ ⟨contDiff_const,fun _ ↦ rfl⟩ he) s
    constructor
    · intro s
      simpa only [split_graph, map_zero, Prod.fst_zero] using congrArg (fun x ↦ (split x).1) (H s)
    · simpa only [split_graph, map_zero, Prod.snd_zero] using congrArg (fun x ↦ (split x).2) (H 0)
  · rintro ⟨hf,hβ⟩
    rw [graphCoeff, show graphOf w t = 0 from funext hf, hβ]
    simp

/-- The nonlinear remainder input, expressed in the Fourier norms used by the
chart energy argument. -/
def HasQuadraticRemainder (L R ρ : ℝ) [Fact (0 < L)]
    (𝔾 : C(AddCircle L, StateJet × BackgroundJet) → C(AddCircle L, ℝ² × ℝ)) : Prop :=
  ∀ {T 𝔞 δ c : ℝ} {b : ℝ → Background} {z z' w : graphSpace L T},
    0 < T → IsBackgroundPath L T R 𝔞 δ c b →
    (∀ t ∈ Icc 0 T, ∀ s, (graphOf w t s,meanOf w t) =
      (graphOf z' t s - graphOf z t s, meanOf z' t - meanOf z t)) →
    (∀ t ∈ Icc 0 T, (∀ s, ∀ i ≤ 3, ‖iteratedDeriv i (graphOf z t) s‖ < ρ) ∧ |meanOf z t| < ρ) →
    (∀ t ∈ Icc 0 T, (∀ s, ∀ i ≤ 3, ‖iteratedDeriv i (graphOf z' t) s‖ < ρ) ∧ |meanOf z' t| < ρ) →
    ∃ (r : graphSpace L T) (k C : ℝ), 0 ≤ k ∧ 0 ≤ C ∧
      (∀ t ∈ Icc 0 T,
        let J := toCircle L fun s ↦ (jetOf z t s, backgroundJet (b t) δ c s)
        let J' := toCircle L fun s ↦ (jetOf z' t s, backgroundJet (b t) δ c s)
        let V := toCircle L fun s ↦ (jetOf w t s, (0 : BackgroundJet))
        𝔾 J' - 𝔾 J = fderiv ℝ 𝔾 J V + toCircle L (fun s ↦ (graphOf r t s,meanOf r t))) ∧
      ∀ t ∈ Icc 0 T, seqNorm 2 (graphCoeff r t) ≤ C * seqNorm k (graphCoeff w t) ^ 2

end PathUniqueness

open PathUniqueness CurveMap LinearInverse

/-- Assembly of the two chart hypotheses and the nonlinear remainder estimate. -/
theorem graph_path_unique_of_chart_of_remainder {L R ρ ρ₁ : ℝ} [Fact (0 < L)]
    {𝔾 : C(AddCircle L, StateJet × BackgroundJet) → C(AddCircle L, ℝ² × ℝ)}
    (h₈ : HasChartEquation L R ρ ρ₁ 𝔾) (h₁₉ : HasChartCoefficients L R ρ ρ₁)
    (hrem : HasQuadraticRemainder L R ρ 𝔾) : HasPathUniqueness L R ρ ρ₁ 𝔾 := by
  obtain ⟨r, hr, hrρ, hchart⟩ := chart_matrices_of_path h₈ h₁₉
  refine ⟨r, hr, hrρ, ?_⟩
  intro T 𝔞 δ c b f f' β β' g g' lam lam' hT hδ hδ₁ hb hf hf' he he' h₀ hβ₀
  let z := ofComponents (L := L) f β (hf.smooth.fst.prodMk hf.smooth.snd.fst)
    (fun t ht ↦ (hf.chart t ht).graph_smooth.2)
  let z' := ofComponents (L := L) f' β' (hf'.smooth.fst.prodMk hf'.smooth.snd.fst)
    (fun t ht ↦ (hf'.chart t ht).graph_smooth.2)
  let y := fun s t ↦ f' s t - f s t
  let γ := β' - β
  have hy : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ (y p.1 p.2, γ p.2)) (univ ×ˢ Icc 0 T) :=
    (hf'.smooth.fst.sub hf.smooth.fst).prodMk (hf'.smooth.snd.fst.sub hf.smooth.snd.fst)
  have hyp (t : ℝ) (ht : t ∈ Icc 0 T) : Periodic (y · t) L :=
    (hf'.chart t ht).graph_smooth.2.sub (hf.chart t ht).graph_smooth.2
  let w := ofComponents y γ hy hyp
  have hz (t : ℝ) (ht : t ∈ Icc 0 T) (s : ℝ) : (graphOf z t s,meanOf z t) = (f s t,β t) :=
    ofComponents_eq ht s
  have hz' (t : ℝ) (ht : t ∈ Icc 0 T) (s : ℝ) : (graphOf z' t s,meanOf z' t) = (f' s t,β' t) :=
    ofComponents_eq ht s
  have hw (t : ℝ) (ht : t ∈ Icc 0 T) (s : ℝ) : (graphOf w t s,meanOf w t) = (y s t,γ t) :=
    ofComponents_eq ht s
  have hzF (t : ℝ) (ht : t ∈ Icc 0 T) : graphOf z t = (f · t) :=
    funext fun s ↦ congrArg Prod.fst (hz t ht s)
  have hzF' (t : ℝ) (ht : t ∈ Icc 0 T) : graphOf z' t = (f' · t) :=
    funext fun s ↦ congrArg Prod.fst (hz' t ht s)
  have hzb (t : ℝ) (ht : t ∈ Icc 0 T) : meanOf z t = β t := congrArg Prod.snd (hz t ht 0)
  have hzb' (t : ℝ) (ht : t ∈ Icc 0 T) : meanOf z' t = β' t := congrArg Prod.snd (hz' t ht 0)
  have hwF (t : ℝ) (ht : t ∈ Icc 0 T) : graphOf w t = (y · t) :=
    funext fun s ↦ congrArg Prod.fst (hw t ht s)
  have hwb (t : ℝ) (ht : t ∈ Icc 0 T) : meanOf w t = γ t := congrArg Prod.snd (hw t ht 0)
  have hzf : IsGraphPath L T r ρ₁ b (fun s t ↦ graphOf z t s) (meanOf z) g lam := by
    refine ⟨hf.smooth.congr (fun p hp ↦ ?_), fun t ht ↦ ?_, fun t ht ↦ ?_⟩
    · rw [congr_fun (hzF p.2 hp.2) p.1, hzb p.2 hp.2]
    · simpa only [hzF t ht,hzb t ht] using hf.chart t ht
    · simpa only [hzF t ht,hzb t ht] using hf.small t ht
  have small (t : ℝ) (ht : t ∈ Icc 0 T) :
      (∀ s, ∀ i ≤ 3, ‖iteratedDeriv i (graphOf z t) s‖ < ρ) ∧ |meanOf z t| < ρ :=
    ⟨fun s i hi ↦ ((hzf.small t ht).1 s i hi).trans_le hrρ, ((hzf.small t ht).2).trans_le hrρ⟩
  have small' (t : ℝ) (ht : t ∈ Icc 0 T) :
      (∀ s, ∀ i ≤ 3, ‖iteratedDeriv i (graphOf z' t) s‖ < ρ) ∧ |meanOf z' t| < ρ := by
    rw [hzF' t ht,hzb' t ht]
    exact ⟨fun s i hi ↦ ((hf'.small t ht).1 s i hi).trans_le hrρ, ((hf'.small t ht).2).trans_le hrρ⟩
  obtain ⟨v,k,C,hk,hC,hre,hbound⟩ := hrem (z := z) (z' := z') (w := w) hT hb
    (fun t ht s ↦ by rw [hw t ht s,hzF t ht,hzF' t ht,hzb t ht,hzb' t ht]; rfl) small small'
  obtain ⟨S,S',A,M,Q,P,hS,hS',hA,hM,hQ,hP,hprincipal,hrows,hInv,hEq⟩ :=
    hchart hT hδ hb hzf
  have hv : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ (graphOf v p.2 p.1, meanOf v p.2)) (univ ×ˢ Icc 0 T) :=
    (split.contDiff.comp_contDiffOn v.1.2.1).congr (fun p _ ↦ (split_graph v p.1 p.2).symm)
  have hvp (t : ℝ) (_ht : t ∈ Icc 0 T) : Periodic (graphOf v t) L :=
    (pathSpace.smooth_space v.1 t).periodic.comp (fun a ↦ (split a).1)
  have rate_eq (u : graphSpace L T) (F : ℝ → ℝ → ℝ²) (B : ℝ → ℝ)
      (hu : ∀ t ∈ Icc 0 T, ∀ s, (graphOf u t s,meanOf u t) = (F s t,B t))
      (t : ℝ) (ht : t ∈ Icc 0 T) :
      toCircle L (rateOf u t) =
        toCircle L (fun s ↦ (derivWithin (F s) (Icc 0 T) t, derivWithin B (Icc 0 T) t)) := by
    congr 1
    funext s
    exact Prod.ext
      (derivWithin_congr (fun τ hτ ↦ congrArg Prod.fst (hu τ hτ s)) (congrArg Prod.fst (hu t ht s)))
      (derivWithin_congr (fun τ hτ ↦ congrArg Prod.snd (hu τ hτ s)) (congrArg Prod.snd (hu t ht s)))
  have hwsub : w = z' - z := by
    apply Subtype.ext
    apply Subtype.ext
    funext s t
    apply split.injective
    by_cases ht : t ∈ Icc 0 T
    · change split ((w.1 : ℝ → ℝ → StateValue) s t) =
        split ((z'.1 : ℝ → ℝ → StateValue) s t - (z.1 : ℝ → ℝ → StateValue) s t)
      rw [map_sub,split_graph,split_graph,split_graph, hw t ht s, hz t ht s,hz' t ht s]
      rfl
    · have hzero (u : pathSpace L T StateValue) : (u : ℝ → ℝ → StateValue) s t = 0 :=
        u.2.2.2 t ht s
      change split ((w.1 : ℝ → ℝ → StateValue) s t) =
        split ((z'.1 : ℝ → ℝ → StateValue) s t - (z.1 : ℝ → ℝ → StateValue) s t)
      rw [hzero,hzero,hzero,sub_zero]
  have hderiv (t : ℝ) (ht : t ∈ Icc 0 T) :
      toCircle L (fun s ↦ (derivWithin (y s) (Icc 0 T) t, derivWithin γ (Icc 0 T) t)) =
        𝔾 (toCircle L fun s ↦ (stateJet (f' · t) (β' t) s, backgroundJet (b t) δ c s)) -
        𝔾 (toCircle L fun s ↦ (stateJet (f · t) (β t) s, backgroundJet (b t) δ c s)) := by
    have H := congrArg Prod.fst (map_sub (linearData hT) z' z)
    change graphRate hT (z' - z) = graphRate hT z' - graphRate hT z at H
    rw [← rate_eq w y γ hw t ht, ← unpackState_rate hT w ht, hwsub, H, ← he t ht, ← he' t ht,
      ← rate_eq z f β hz t ht, ← rate_eq z' f' β' hz' t ht,
      ← unpackState_rate hT z ht, ← unpackState_rate hT z' ht, ← map_sub]
    apply congrArg unpackState
    apply ContinuousMap.ext
    intro x
    induction x using QuotientAddGroup.induction_on with
    | H s => simp only [sub_apply, circleAt_apply]; rfl
  have heq := hEq hy hyp hv hvp (fun t ht ↦ by
    have H := hre t ht
    dsimp only [jetOf] at H
    rw [hzF t ht,hzF' t ht,hzb t ht,hzb' t ht,hwF t ht,hwb t ht] at H
    simpa only [hderiv t ht,hzF t ht,hzb t ht] using H)
  have heq' (t : ℝ) (ht : t ∈ Icc 0 T) (n : ℤ) := heq t ht n
  have hz0 : graphCoeff w 0 = 0 := (graphCoeff_zero_iff w 0).2 (by
    have ht : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl,hT.le⟩
    rw [hwF _ ht, hwb _ ht]
    exact ⟨fun s ↦ sub_eq_zero.mpr (h₀ s).symm,sub_eq_zero.mpr hβ₀.symm⟩)
  have hzero := chart_coeff_eq_zero hT hδ hδ₁ hS hS' hA hM hQ hP hrows (fun t ht n ↦ by simpa only [show (3:ℝ) = ((3:ℕ):ℝ) by norm_num,Real.rpow_natCast] using hprincipal t ht n)
    (fun t ht a ha hm ↦ ⟨(hInv t ht a ha hm).1,(hInv t ht a ha hm).2.2.1,
      (hInv t ht a ha hm).2.2.2.2⟩)
    (fun t ht n ↦ by
      have hwc : EqOn (graphCoeff w) (fun τ ↦ directionCoeff L (y · τ) (γ τ)) (Icc 0 T) :=
        fun τ hτ ↦ by rw [graphCoeff,hwF τ hτ,hwb τ hτ]
      have h := (heq' t ht n).congr
        (fun τ hτ ↦ congrArg (fun u ↦ (S τ).apply u n) (hwc hτ)) (by rw [hwc ht])
      have htEq : graphCoeff w t = directionCoeff L (y · t) (γ t) := hwc ht
      rw [← htEq] at h
      exact h)
    hk hC hbound hz0
  intro t ht
  obtain ⟨hft,hbt⟩ := (graphCoeff_zero_iff w t).1 (hzero t ht)
  rw [hwF t ht] at hft
  rw [hwb t ht] at hbt
  exact ⟨fun s ↦ (sub_eq_zero.mp (hft s)).symm,(sub_eq_zero.mp hbt).symm⟩

end GPFilament
