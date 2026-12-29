/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.StageResidualFamilyChartRate
import GPFilament.Approximation.CurveStepFamilyRates
import GPFilament.Approximation.ChartForcingInputs
import GPFilament.Approximation.CurveStepFamilyRotation

/-! # Bounds for the unturned first-stage chart and all its normalized rates -/

@[expose] public noncomputable section

open Set Function ContinuousLinearMap
open scoped ContDiff

namespace GPFilament.FirstStageFamily

open PhaseKernel CurveStep ModulationTime ChartMotion ChartForcing StageResidualFamily

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-- The unturned first chart has uniformly bounded rates in fast time and in the slow parameter. -/
theorem first_chart_rates {w : ℝ → ℝ} {L T₀ R ρ ρ₁ 𝔞 c₀ : ℝ}
    [Fact (0 < L)] (hT₀ : 0 < T₀)
    {U : Set C(AddCircle L, StateJet × BackgroundJet)}
    {𝔾 : C(AddCircle L, StateJet × BackgroundJet) → C(AddCircle L, ℝ² × ℝ)}
    (h𝔾 : IsFieldMap L R ρ ρ₁ U 𝔾) {b : ℝ → Background}
    (hb : ∀ δ ∈ Icc (0:ℝ) 1, ∀ d, |d| ≤ c₀ → IsBackgroundPath L T₀ R 𝔞 δ d b)
    (hc₀ : ∀ r ≥ 1, |coreConstant w r| ≤ c₀) :
    ∃ r > 0, ∃ m₀ > 0, ∀ N : ℕ → ℝ, ∃ M : ℕ → ℝ, (∀ j, 0 ≤ M j) ∧
      ∀ {V : Set P} {u : ℝ → ℝ × P → ℝ² × ℝ}
        {g : ℝ → ℝ × P → ℝ} {ell : ℝ × P → ℝ} {G ε δ₀ c r₀ : ℝ} {n : ℕ},
      IsOpen V → Convex ℝ V → V.Nonempty → r₀ ≤ r →
      0 < ε → 0 < c → c ≤ 1 → c ≤ ε*G → 1 ≤ G → 1 ≤ δ₀/ε → |Real.log ε|⁻¹ ∈ Icc 0 1 →
      IsGraphFamily L r₀ (Icc 0 T₀ ×ˢ V) u →
      IsChartFamily L ρ₁ (Icc 0 T₀ ×ˢ V) (fun q ↦ b q.1) u g ell →
      (∀ j, IsBoundedFamily j N (Icc 0 T₀ ×ˢ V) u ∧
        HasSlowVariation V T₀ j (ε * N j) u) →
      let T := T₀/c
      let z (s : ℝ) (q : ℝ × P) := u s (c*q.1,q.2)
      let g₀ (s : ℝ) (q : ℝ × P) := g s (c*q.1,q.2)
      let l₀ (q : ℝ × P) := ell (c*q.1,q.2)
      let K := Icc 0 T ×ˢ V
      let Γ := chartGeometry L (fun q ↦ b (c*q.1)) z g₀ l₀
      let γ (s : ℝ) (q : ℝ × P) := (Γ s q).1
      let e₁ (s : ℝ) (q : ℝ × P) := (Γ s q).2.1.1
      let e₂ (s : ℝ) (q : ℝ × P) := (Γ s q).2.1.2
      IsTubeFamily L n M m₀ K l₀ γ e₁ e₂ ∧
      ∀ e : ℝ × P, ‖e‖ ≤ 1 →
        IsBoundedFamily n M K (familyDirectionalRate K (ε*G) e γ) ∧
        IsBoundedFamily n M K (familyDirectionalRate K (ε*G) e e₁) ∧
        IsBoundedFamily n M K (familyDirectionalRate K (ε*G) e e₂) := by
  obtain ⟨r,hr,m₀,hm₀,hChart⟩ := family_chart_orders (P := ℝ × P) (𝔞 := 𝔞) (c₀ := c₀) h𝔾
  have hc₀' := (abs_nonneg _).trans (hc₀ 1 le_rfl)
  choose B hB hBack using fun k ↦ stage_background_time_rate (P := P) hT₀ hb hc₀' (k+1)
  refine ⟨min r ρ,lt_min hr h𝔾.pos.1,m₀,hm₀,?_⟩
  intro N
  let J (k : ℕ) := orderBound N (k+10)+1
  let F (k : ℕ) := B k + (J k + J k) + 2
  obtain ⟨M,hM,H⟩ := hChart F
  refine ⟨M,hM,?_⟩
  intro V u g ell G ε δ₀ c r₀ n ho hv hne hr₀ he hc hc₁ hca hG hRatio hδ hGraph₀ hChart₀ hu
    T z g₀ l₀ K Γ γ e₁ e₂
  obtain ⟨p,hp⟩ := hne
  have hT : 0 < T := div_pos hT₀ hc
  have hce : c*T = T₀ := by dsimp [T]; field_simp
  have hK : UniqueDiffOn ℝ K := (uniqueDiffOn_Icc hT).prod ho.uniqueDiffOn
  have hm (q : ℝ × P) (hq : q ∈ K) : (c*q.1,q.2) ∈ Icc 0 T₀ ×ˢ V :=
    ⟨mul_mem hc hce hq.1,hq.2⟩
  let d := coreConstant w (δ₀/ε)
  let b₀ (v : ℝ × P) := b (c*v.1)
  let δ := |Real.log ε|⁻¹
  let f (s : ℝ) (v : ℝ × P) := (backgroundJet (b₀ v) δ d s,(b₀ v).c s)
  have hJ (k : ℕ) : 0 ≤ J k := add_nonneg (orderBound_nonneg _ _) zero_le_one
  have hBF k : B k ≤ F k := by dsimp [F]; linarith [hJ k]
  have hJF k : J k+2 ≤ F k := by dsimp [F]; linarith [hB k, hJ k]
  have hJJF k : J k+J k ≤ F k := by dsimp [F]; linarith [hB k]
  have hBG (k : ℕ) := hBack k ho.uniqueDiffOn hc hc₁ hce hδ (hc₀ _ hRatio)
  have hBn (k : ℕ) : IsBackgroundFamily L R 𝔞 δ d (k+1) (F k) K b₀ :=
    ⟨(hBG k).1.slice, finite_family_mono (hBG k).1.jet le_rfl (fun _ _ ↦ hBF k),
      finite_family_mono (hBG k).1.curve le_rfl (fun _ _ ↦ hBF k)⟩
  have huj (j : ℕ) : JetBound j (univ ×ˢ (Icc 0 T₀ ×ˢ V)) (uncurry u) (orderBound N j) :=
    ⟨orderBound_nonneg _ _, (hu j).1.smooth, fun i hi x hx ↦
      ((hu j).1.bound i hi x hx).trans (le_orderBound N hi)⟩
  have pull {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      {f : ℝ → ℝ × P → E} {j : ℕ} {B : ℝ}
      (hf : JetBound j (univ ×ˢ (Icc 0 T₀ ×ˢ V)) (uncurry f) B) :
      JetBound j (univ ×ˢ K) (uncurry fun s q ↦ f s (c*q.1,q.2)) B :=
    jet_of_family hf.nonneg
      (rescale_family_time hT₀ hT hc hc₁ hce ho.uniqueDiffOn hf.nonneg (family_of_jet hf))
  have hz (k : ℕ) (_ : k ≤ n) : JetBound (k+9) (univ ×ˢ K) (uncurry z) (J k) :=
    ((pull (huj (k+10))).of_le_order (by omega)).mono (le_add_of_nonneg_right zero_le_one)
  have hGraph : IsGraphFamily L r₀ K z := fun q hq ↦ hGraph₀ _ (hm q hq)
  have hRate (e : ℝ × P) (he₀ : ‖e‖ ≤ 1) (k : ℕ) (hk : k ≤ n) :
      IsBoundedFamily (k+9) (fun _ ↦ F k) K (familyDirectionalRate K (ε*G) e z) := by
    have Ht := (pull (family_time_jet (n := k+9) hT₀ ho.uniqueDiffOn (huj (k+10)))).mono
      (show orderBound N (k+10) ≤ J k from le_add_of_nonneg_right zero_le_one)
    have Ht' : JetBound (k+9) (univ ×ˢ K) (uncurry (familyDirectionalRate K c (1,0) z)) (J k) := by
      refine Ht.congr fun x hx ↦ ?_
      let f (t : ℝ) := u x.1 (t,x.2.2)
      have hf : ContDiffOn ℝ ∞ f (Icc 0 T₀) :=
        (huj 0).smooth.comp
          ((contDiff_const.prodMk (contDiff_id.prodMk contDiff_const)).contDiffOn)
          (fun t ht ↦ ⟨mem_univ _,ht,hx.2.2⟩)
      change c⁻¹ • fderivWithin ℝ (z x.1) K x.2 (1,0) =
        derivWithin f (Icc 0 T₀) (c*x.2.1)
      rw [← family_time_deriv_eq hT ho.uniqueDiffOn (hz k hk).smooth x.1 hx.2.1 hx.2.2]
      change c⁻¹ • derivWithin (fun t ↦ f (c*t)) (Icc 0 T) x.2.1 = _
      rw [rate_mul hc hT hce hx.2.1 (hf.differentiableOn (by simp) _ (hm _ hx.2).1),
        smul_smul, inv_mul_cancel₀ hc.ne', one_smul]
    have hNj : N (k+9) ≤ J k := by
      exact (le_orderBound N (by omega : k+9 ≤ k+10)).trans
        (le_add_of_nonneg_right zero_le_one)
    have hP₀ := (hu (k+9)).2 e.2 ((norm_snd_le e).trans he₀)
    have hP : JetBound (k+9) (univ ×ˢ K)
        (uncurry fun s q ↦ fderivWithin ℝ (z s) K q (0,e.2)) (ε*G*J k) := by
      have hN₀ : 0 ≤ ε * N (k+9) :=
        (norm_nonneg _).trans (hP₀.bound 0 (Nat.zero_le _) (0,0,p) ⟨mem_univ _,⟨le_rfl,hT₀.le⟩,hp⟩)
      refine ((pull (jet_of_family hN₀ hP₀)).mono ?_).congr ?_
      · calc
          ε * N (k+9) ≤ ε * J k := mul_le_mul_of_nonneg_left hNj he.le
          _ ≤ ε * G * J k := mul_le_mul_of_nonneg_right
            (by simpa using mul_le_mul_of_nonneg_left hG he.le) (hJ k)
      · intro x hx
        change fderivWithin ℝ (z x.1) (Icc 0 T ×ˢ V) (x.2.1,x.2.2) (0,e.2) =
          fderivWithin ℝ (fun q ↦ u x.1 (c*x.2.1,q)) V x.2.2 e.2
        rw [← parameter_rate_eq ho.uniqueDiffOn hT (hz k hk).smooth x.1 hx.2.1 hx.2.2]
    exact family_of_jet ((directional_rate_bound ho.uniqueDiffOn hT hc hca he₀ (hJ k)
      (hJ k) Ht' hP).mono (hJJF k))
  have hBackRate (e : ℝ × P) (he₀ : ‖e‖ ≤ 1) (k : ℕ) :
      IsBoundedFamily (k+1) (fun _ ↦ F k) K (familyDirectionalRate K (ε*G) e f) := by
    have Ht : JetBound (k+1) (univ ×ˢ K) (uncurry (familyDirectionalRate K c (1,0) f)) (B k) :=
      jet_of_family (hB k) (hBG k).2
    have Hs : ContDiffOn ℝ ∞ (uncurry f) (univ ×ˢ K) :=
      (hBG k).1.jet.smooth.prodMk (hBG k).1.curve.smooth
    have Hp : JetBound (k+1) (univ ×ˢ K)
        (uncurry fun s v ↦ fderivWithin ℝ (f s) K v (0,e.2)) (ε*G*0) := by
      rw [mul_zero]
      have hZero : JetBound (k+1) ((univ : Set ℝ) ×ˢ K) (fun _ ↦ (0 : BackgroundJet × ℝ³)) 0 := by
        simpa only [norm_zero] using JetBound.const (N := k+1) (S := univ ×ˢ K) (0 : BackgroundJet × ℝ³)
      refine hZero.congr ?_
      intro z hz₀
      change fderivWithin ℝ (f z.1) (Icc 0 T ×ˢ V) (z.2.1,z.2.2) (0,e.2) = 0
      rw [← parameter_rate_eq ho.uniqueDiffOn hT Hs z.1 hz₀.2.1 hz₀.2.2]
      simp [f,b₀]
    exact family_of_jet ((directional_rate_bound ho.uniqueDiffOn hT hc hca he₀ (hB k)
      le_rfl Ht Hp).mono (by simpa only [add_zero] using hBF k))
  have hOne (e : ℝ × P) (he₀ : ‖e‖ ≤ 1) :=
    H (c := ε*G) (e := e) ((convex_Icc 0 T).prod hv) hK
      (show K.Nonempty from ⟨(0,p),⟨le_rfl,hT.le⟩,hp⟩)
      hδ (hc₀ _ hRatio) (graph_small_mono hGraph (hr₀.trans (min_le_left _ _)))
      (fun k _ ↦ hBn k)
      (fun k hk ↦ family_of_jet ((hz k hk).mono ((le_add_of_nonneg_right (by norm_num)).trans (hJF k))))
      (fun k _ ↦ hBackRate e he₀ k) (hRate e he₀)
  -- Uniqueness identifies the chart constructed for each direction with the stage chart.
  have hUse (e : ℝ × P) (he₀ : ‖e‖ ≤ 1) :
      IsTubeFamily L n M m₀ K l₀ γ e₁ e₂ ∧
      IsBoundedFamily n M K (familyDirectionalRate K (ε*G) e γ) ∧
      IsBoundedFamily n M K (familyDirectionalRate K (ε*G) e e₁) ∧
      IsBoundedFamily n M K (familyDirectionalRate K (ε*G) e e₂) := by
    obtain ⟨g,lam,hc₁',hTube,hγ,h₁,h₂⟩ := hOne e he₀
    let Γ' := chartGeometry L b₀ z g lam
    have hSame (v : ℝ × P) (hq : v ∈ K) : ((g · v),lam v) = ((g₀ · v),l₀ v) :=
      (chart_slice_unique h𝔾 (hBn 0) (hr₀.trans (min_le_right _ _)) hGraph (hz n le_rfl).smooth hq).unique
        (hc₁' v hq) (hChart₀ _ (hm v hq))
    have EqΓ (s : ℝ) (v : ℝ × P) (hq : v ∈ K) : Γ' s v = Γ s v := by
      have h₁' : (g · v) = (g₀ · v) := congrArg Prod.fst (hSame v hq)
      have h₂' : lam v = l₀ v := congrArg Prod.snd (hSame v hq)
      simp only [Γ',Γ,chartGeometry,b₀,h₁',h₂']
    have transRate {u u' : ℝ → ℝ × P → ℝ³}
        (hEq : ∀ s v, v ∈ K → u' s v = u s v)
        (h : IsBoundedFamily n M K (familyDirectionalRate K (ε*G) e u')) :
        IsBoundedFamily n M K (familyDirectionalRate K (ε*G) e u) := by
      refine family_congr h (fun z hz₀ ↦ ?_)
      change (ε*G)⁻¹ • fderivWithin ℝ (u z.1) K z.2 e =
        (ε*G)⁻¹ • fderivWithin ℝ (u' z.1) K z.2 e
      rw [fderivWithin_congr (fun v hv₀ ↦ (hEq z.1 v hv₀).symm) (hEq z.1 z.2 hz₀.2).symm]
    have Eqγ s v hv₀ := congrArg Prod.fst (EqΓ s v hv₀)
    have Eq₁ s v hv₀ := congrArg (fun z : GeometryValue ↦ z.2.1.1) (EqΓ s v hv₀)
    have Eq₂ s v hv₀ := congrArg (fun z : GeometryValue ↦ z.2.1.2) (EqΓ s v hv₀)
    refine ⟨?_, transRate Eqγ hγ, transRate Eq₁ h₁, transRate Eq₂ h₂⟩
    have eqFun (u u' : ℝ → ℝ × P → ℝ³) (hEq : ∀ s v, v ∈ K → u' s v = u s v)
        (v : ℝ × P) (hv₀ : v ∈ K) : (u' · v) = (u · v) := funext (fun s ↦ hEq s v hv₀)
    refine ⟨?_,?_,?_,family_congr hTube.curve (fun z hz₀ ↦ (Eqγ z.1 z.2 hz₀.2).symm),
      family_congr hTube.fst (fun z hz₀ ↦ (Eq₁ z.1 z.2 hz₀.2).symm),
      family_congr hTube.snd (fun z hz₀ ↦ (Eq₂ z.1 z.2 hz₀.2).symm)⟩
    · intro v hv₀
      rw [← eqFun _ _ Eqγ v hv₀,← eqFun _ _ Eq₁ v hv₀,← eqFun _ _ Eq₂ v hv₀,
        ← (show lam v = l₀ v from congrArg Prod.snd (hSame v hv₀))]
      exact hTube.framed v hv₀
    · intro v hv₀
      rw [← eqFun _ _ Eqγ v hv₀,← eqFun _ _ Eq₁ v hv₀,← eqFun _ _ Eq₂ v hv₀]
      exact hTube.periodic v hv₀
    · intro v hv₀ s a ha
      change m₀ * |a| ≤ ‖(Γ (s+a) v).1 - (Γ s v).1‖
      rw [← Eqγ (s+a) v hv₀,← Eqγ s v hv₀]
      exact hTube.chord v hv₀ s a ha
  exact ⟨(hUse 0 (by simp)).1,fun e he₀ ↦ (hUse e he₀).2⟩

end GPFilament.FirstStageFamily

end
