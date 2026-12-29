/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.FamilySolve
public import GPFilament.Approximation.SlowVariation
public import GPFilament.Approximation.StageFamily
public import GPFilament.Approximation.VariationData
import GPFilament.Approximation.ChartMotionRates
import GPFilament.Approximation.MotionFamilyJets
import GPFilament.Approximation.SeedCurvePath
import GPFilament.Approximation.SeedCurveScales
import GPFilament.Phase.Geometry

/-! # Slow state estimates for the seed family -/

@[expose] public noncomputable section

open Set Function ContinuousLinearMap
open scoped ContDiff Matrix

namespace GPFilament.SeedCurve

open PhaseKernel ModulationTime CurveStep

local notation:74 v:74 " ×ₑ " v':75 => WithLp.toLp 2 (WithLp.ofLp v ⨯₃ WithLp.ofLp v')
local notation "State" => EuclideanSpace ℝ (Fin 2) × ℝ

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- Restricting the slab derivative to a parameter direction gives the derivative of the slice. -/
theorem seed_parameter_direction {T : ℝ} {V : Set P} {f : ℝ → ℝ × P → State}
    (hT : 0 < T) (hV : UniqueDiffOn ℝ V)
    (hf : ContDiffOn ℝ ∞ (uncurry f) (univ ×ˢ (Icc 0 T ×ˢ V)))
    {s t : ℝ} {p : P} (ht : t ∈ Icc 0 T) (hp : p ∈ V) (e : P) :
    fderivWithin ℝ (uncurry f) (univ ×ˢ (Icc 0 T ×ˢ V)) (s,t,p) (0,0,e) =
      fderivWithin ℝ (fun q ↦ f s (t,q)) V p e := by
  let K := Icc 0 T ×ˢ V
  have hK : UniqueDiffOn ℝ K := (uniqueDiffOn_Icc hT).prod hV
  have hSlice : ContDiffOn ℝ ∞ (f s) K :=
    hf.comp (freezeLeft (J := ℝ × P) s).contDiff.contDiffOn
      (fun _ hx ↦ ⟨mem_univ _,hx⟩)
  let A : P →ᴬ[ℝ] ℝ × P := freezeLeft t
  have hd := ((hSlice (t,p) ⟨ht,hp⟩).differentiableWithinAt (by simp)).hasFDerivWithinAt
  have hcomp := hd.comp p A.hasFDerivAt.hasFDerivWithinAt
    (show MapsTo A V K from fun _ hx ↦ ⟨ht,hx⟩)
  calc
    _ = fderivWithin ℝ (f s) K (t,p) (0,e) :=
      ChartMotion.parameterRate_slice hK hf (0,e) ⟨mem_univ _,ht,hp⟩
    _ = _ := (congrArg (fun D : P →L[ℝ] State ↦ D e)
      (hcomp.fderivWithin (hV p hp))).symm

/-- A joint difference of order `m+1` from a parameter-independent state controls the
variation through order `m`. -/
theorem seed_variation_of_gap {T B : ℝ} {m : ℕ} {V : Set P}
    {u : ℝ → ℝ × P → State} {v : ℝ → ℝ → State}
    (hT : 0 < T) (hV : IsOpen V) (hB : 0 ≤ B)
    (hu : IsBoundedFamily (m+1) (fun _ ↦ B) (Icc 0 T ×ˢ V) (u - fun s q ↦ v s q.1)) :
    HasSlowVariation V T m B u := by
  intro e he
  let K : Set (ℝ × P) := Icc 0 T ×ˢ V
  let f : ℝ → ℝ × P → State := u - fun s q ↦ v s q.1
  have hK : UniqueDiffOn ℝ K := (uniqueDiffOn_Icc hT).prod hV.uniqueDiffOn
  have h := MotionFamily.JetBound.directional (familyBound_jet hu hB)
    (uniqueDiffOn_univ.prod hK) (e := (0,0,e)) (by simpa [Prod.norm_def] using he)
  refine family_of_jet (h.congr fun x hx ↦ ?_)
  change fderivWithin ℝ (fun q ↦ u x.1 (x.2.1,q)) V x.2.2 e =
    fderivWithin ℝ (uncurry f) (univ ×ˢ K) (x.1,x.2.1,x.2.2) (0,0,e)
  rw [seed_parameter_direction hT hV.uniqueDiffOn hu.smooth hx.2.1 hx.2.2]
  have hSlice : ContDiffOn ℝ ∞ (fun q ↦ f x.1 (x.2.1,q)) V :=
    hu.smooth.comp (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id)).contDiffOn
      (fun q hq ↦ ⟨mem_univ _,hx.2.1,hq⟩)
  have hf := ((hSlice x.2.2 hx.2.2).differentiableWithinAt (by simp)).hasFDerivWithinAt
  have hu' := hf.add (hasFDerivWithinAt_const (v x.1 x.2.1) x.2.2 V)
  have hEq : (fun q ↦ f x.1 (x.2.1,q)) + (fun _ ↦ v x.1 x.2.1) =
      fun q ↦ u x.1 (x.2.1,q) := by
    funext q
    exact sub_add_cancel _ _
  rw [hEq] at hu'
  rw [hu'.fderivWithin (hV.uniqueDiffOn x.2.2 hx.2.2), add_zero]

/-- Bounds for the unforced state and its variations from the initial-data jet bounds. -/
theorem seed_unforced_estimates {T L ε δ : ℝ} {V : Set P}
    {g : ℝ → P → State} {u : ℝ → ℝ × P → State} {v : ℝ → ℝ → State}
    {Mg : ℕ → ℝ} {l : ℕ → ℕ} {C : ℕ → ℝ → ℝ}
    (hT : 0 < T) (hV : IsOpen V) (hε : 0 ≤ ε) (hε₁ : ε ≤ 1) (hδ₀ : 0 ≤ δ) (hδ : δ ≤ 1)
    (hC : ∀ n, Monotone (C n) ∧ ∀ G, 0 ≤ C n G)
    (hg : IsInitialGraph L Mg ε V g)
    (hu : ∀ n G, 0 ≤ G → IsBoundedFamily (l n) (fun _ ↦ G) V g →
      IsBoundedFamily n (fun _ ↦ C n G * (δ + G)) (Icc 0 T ×ˢ V) u)
    (hgap : ∀ n G, 0 ≤ G → IsBoundedFamily (l n) (fun _ ↦ G) V g →
      IsBoundedFamily n (fun _ ↦ C n G * G) (Icc 0 T ×ˢ V) (u - fun s q ↦ v s q.1)) :
    let a := fun n ↦ max 0 (Mg (l n))
    let N := fun n ↦ 1 + C n (a n) * (1 + a n) + C (n+1) (a (n+1)) * a (n+1)
    ∀ n, IsBoundedFamily n N (Icc 0 T ×ˢ V) u ∧
      HasSlowVariation V T n (ε * N n) u := by
  dsimp only
  let a := fun n ↦ max 0 (Mg (l n))
  let N := fun n ↦ 1 + C n (a n) * (1 + a n) + C (n+1) (a (n+1)) * a (n+1)
  change ∀ n, IsBoundedFamily n N (Icc 0 T ×ˢ V) u ∧ HasSlowVariation V T n (ε * N n) u
  have ha (n : ℕ) : 0 ≤ a n := le_max_left _ _
  have hG (n : ℕ) : IsBoundedFamily (l n) (fun _ ↦ a n * ε) V g :=
    familyBound_mono (hg.bound (l n)) le_rfl (mul_le_mul_of_nonneg_right (le_max_right _ _) hε)
  have hSmall (n : ℕ) : a n * ε ≤ a n := mul_le_of_le_one_right (ha n) hε₁
  have hMono (n : ℕ) : C n (a n * ε) ≤ C n (a n) := (hC n).1 (hSmall n)
  have hValue (n : ℕ) : C n (a n * ε) * (δ + a n * ε) ≤ N n := by
    calc
      _ ≤ C n (a n) * (1 + a n) :=
        mul_le_mul (hMono n) (add_le_add hδ (hSmall n)) (add_nonneg hδ₀ (mul_nonneg (ha n) hε)) ((hC n).2 _)
      _ ≤ N n := by
        dsimp only [N]
        linarith [mul_nonneg ((hC (n+1)).2 (a (n+1))) (ha (n+1))]
  intro n
  have hn := hu n _ (mul_nonneg (ha n) hε) (hG n)
  refine ⟨⟨hn.smooth,fun j hj x hx ↦ ?_⟩,?_⟩
  · exact ((hu j _ (mul_nonneg (ha j) hε) (hG j)).bound j le_rfl x hx).trans (hValue j)
  · apply seed_variation_of_gap hT hV (mul_nonneg hε (by
      dsimp only [N]
      positivity [(hC n).2 (a n), (hC (n+1)).2 (a (n+1)), ha n, ha (n+1)]))
    refine familyBound_mono (hgap (n+1) _ (mul_nonneg (ha (n+1)) hε) (hG (n+1))) le_rfl ?_
    calc
      _ ≤ C (n+1) (a (n+1)) * (a (n+1) * ε) :=
        mul_le_mul_of_nonneg_right (hMono (n+1)) (mul_nonneg (ha (n+1)) hε)
      _ = ε * (C (n+1) (a (n+1)) * a (n+1)) := by ring
      _ ≤ ε * N n := mul_le_mul_of_nonneg_left (by
        dsimp only [N]
        linarith [mul_nonneg ((hC n).2 (a n)) (show 0 ≤ 1 + a n by positivity)]) hε


/-- Adding a jointly small correction preserves slow variation with the sum of the budgets. -/
theorem seed_variation_add_gap {T B C : ℝ} {m : ℕ} {V : Set P} {u h : ℝ → ℝ × P → State}
    (hT : 0 < T) (hV : IsOpen V) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hu : ContDiffOn ℝ ∞ (uncurry u) (univ ×ˢ (Icc 0 T ×ˢ V)))
    (hu' : HasSlowVariation V T m B u)
    (hh : IsBoundedFamily (m+1) (fun _ ↦ C) (Icc 0 T ×ˢ V) h) :
    HasSlowVariation V T m (B+C) (u+h) := by
  have hh' : HasSlowVariation V T m C h :=
    seed_variation_of_gap (v := 0) hT hV hC
      (familyBound_congr hh (fun s q _ ↦ by change h s q - 0 = h s q; exact sub_zero _))
  intro e he
  refine familyBound_congr
    (familyBound_add ((uniqueDiffOn_Icc hT).prod hV.uniqueDiffOn) hB hC (hu' e he) (hh' e he)) ?_
  intro s q hq
  have hd {f : ℝ → ℝ × P → State}
      (hf : ContDiffOn ℝ ∞ (uncurry f) (univ ×ˢ (Icc 0 T ×ˢ V))) :
      DifferentiableWithinAt ℝ (fun p ↦ f s (q.1,p)) V q.2 :=
    (((hf.comp (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id)).contDiffOn
      (fun p hp ↦ ⟨mem_univ _,hq.1,hp⟩)) q.2 hq.2).differentiableWithinAt (by simp))
  change fderivWithin ℝ (fun p ↦ u s (q.1,p) + h s (q.1,p)) V q.2 e = _
  rw [show (fun p ↦ u s (q.1,p) + h s (q.1,p)) =
      (fun p ↦ u s (q.1,p)) + (fun p ↦ h s (q.1,p)) from rfl,
    fderivWithin_add (hV.uniqueDiffOn q.2 hq.2) (hd hu) (hd hh.smooth),add_apply]
  rfl

/-- Feed the scaled initial graphs into the slow solver and retain all orders of the
unforced state and the solver for the subsequent translation correction. -/
theorem seed_solve_chart_family {L T R ρ ρ₁ 𝔞 c₀ : ℝ} [Fact (0 < L)] (hT : 0 < T)
    {U : Set C(AddCircle L,StateJet × BackgroundJet)}
    {𝔾 : C(AddCircle L,StateJet × BackgroundJet) → C(AddCircle L,State)}
    (h𝔾 : IsFieldMap L R ρ ρ₁ U 𝔾) {b : ℝ → Background}
    (hb : ∀ δ ∈ Icc (0:ℝ) 1, ∀ c, |c| ≤ c₀ → IsBackgroundPath L T R 𝔞 δ c b)
    (hflow : ∀ t ∈ Icc 0 T, ∀ s, (b t).c' s = deriv (b t).c s ×ₑ deriv (deriv (b t).c) s)
    (Mg : ℕ → ℝ) :
    ∃ d > 0, ∃ a₀ > 0, ∃ (l : ℕ → ℕ) (D A N : ℕ → ℝ),
      (∀ j, 0 ≤ D j ∧ 0 ≤ A j ∧ 1 ≤ N j) ∧
      ∀ {V : Set P} {g : ℝ → P → State} {δ c ε : ℝ}, IsOpen V → Convex ℝ V →
        0 < δ → δ ≤ min d 1 → |c| ≤ c₀ → 0 < ε → ε ≤ 1 → Mg 520 * ε ≤ a₀ →
        IsInitialGraph L Mg ε V g →
        ∃ u₀ : ℝ → ℝ × P → State,
          (∀ q ∈ V, SolvedStateFrom T δ c 𝔾 b (g · q) (fun s t ↦ u₀ s (t,q)) 0) ∧
          (∀ j, IsBoundedFamily j N (Icc 0 T ×ˢ V) u₀ ∧ HasSlowVariation V T j (ε * N j) u₀) ∧
          (∀ j, IsBoundedFamily j (fun _ ↦ D j * (δ + A j * ε)) (Icc 0 T ×ˢ V) u₀) ∧
          ∀ {F : ℝ → ℝ × P → State}, (∀ q ∈ V, PeriodicState L T fun s t ↦ F s (t,q)) →
            (∀ j, ∃ B, IsBoundedFamily j (fun _ ↦ B) (Icc 0 T ×ˢ V) F) →
            (∀ q ∈ V, JetBound 520 (Slab T) (uncurry fun s t ↦ F s (t,q)) a₀) →
            ∃ u : ℝ → ℝ × P → State,
              (∀ q ∈ V, SolvedStateFrom T δ c 𝔾 b (g · q) (fun s t ↦ u s (t,q)) (fun s t ↦ F s (t,q))) ∧
              ∀ j B, 0 ≤ B → B ≤ 1 → IsBoundedFamily (l j) (fun _ ↦ B) (Icc 0 T ×ˢ V) F →
                IsBoundedFamily j (fun _ ↦ D j * (δ + A j * ε + B)) (Icc 0 T ×ˢ V) u ∧
                IsBoundedFamily j (fun _ ↦ D j * B) (Icc 0 T ×ˢ V) (u - u₀) := by
  obtain ⟨d,hd,a₀,ha₀,l,C,hC,hSolve⟩ := solve_slow_family hT h𝔾 hb hflow
  let A (j : ℕ) := max 0 (Mg (l j))
  let D (j : ℕ) := C j (A j)
  let N (j : ℕ) := 1 + D j * (1 + A j) + D (j+1) * A (j+1)
  have hA (j : ℕ) : 0 ≤ A j := le_max_left _ _
  have hD (j : ℕ) : 0 ≤ D j := (hC j).2 _
  refine ⟨d,hd,a₀,ha₀,l,D,A,N,fun j ↦ ⟨hD j,hA j,?_⟩,?_⟩
  · dsimp only [N]
    linarith [mul_nonneg (hD j) (show 0 ≤ 1 + A j by positivity),
      mul_nonneg (hD (j+1)) (hA (j+1))]
  intro V g δ c ε hV hVc hδ hδd hc hε hε₁ hg₀ hg
  have hG (j : ℕ) : IsBoundedFamily (l j) (fun _ ↦ A j * ε) V g :=
    familyBound_mono (hg.bound _) le_rfl (mul_le_mul_of_nonneg_right (le_max_right _ _) hε.le)
  have hC' (j : ℕ) : C j (A j * ε) ≤ D j := (hC j).1 (mul_le_of_le_one_right (hA j) hε₁)
  obtain ⟨u₀,hu₀,_,hU,⟨v,hΔ⟩,hForced⟩ :=
    hSolve hδ (hδd.trans (min_le_left _ _)) hc hV hVc hg.shape
      (fun j ↦ ⟨Mg j * ε,hg.bound j⟩)
      (fun q hq k hk s ↦ (slice_bound hV.uniqueDiffOn (hg.bound 520) hq hk s).trans hg₀)
  refine ⟨u₀,hu₀,?_,?_,?_⟩
  · exact seed_unforced_estimates hT hV hε.le hε₁ hδ.le (hδd.trans (min_le_right _ _)) hC hg hU hΔ
  · intro j
    exact familyBound_mono (hU j _ (mul_nonneg (hA j) hε.le) (hG j)) le_rfl
      (mul_le_mul_of_nonneg_right (hC' j) (add_nonneg hδ.le (mul_nonneg (hA j) hε.le)))
  · intro F hF hFb hFs
    obtain ⟨u,hu,_,hB⟩ := hForced hF hFb hFs
    refine ⟨u,hu,?_⟩
    intro j B hB₀ hB₁ hFB
    obtain ⟨hU',hΔ'⟩ := hB j _ _ (mul_nonneg (hA j) hε.le) hB₀ hB₁ (hG j) hFB
    exact ⟨familyBound_mono hU' le_rfl
      (mul_le_mul_of_nonneg_right (hC' j) (by positivity [hA j])),
      familyBound_mono hΔ' le_rfl (mul_le_mul_of_nonneg_right (hC' j) hB₀)⟩

theorem seed_graph_from_family {L T r : ℝ} {V : Set P} {u : ℝ → ℝ × P → State}
    (hT : 0 < T) (hV : UniqueDiffOn ℝ V) (hr : 0 < r)
    (hu : ∀ q ∈ V, SmoothState L T (fun s t ↦ u s (t,q)))
    (hSmall : IsBoundedFamily 3 (fun _ ↦ r/2) (Icc 0 T ×ˢ V) u) :
    IsGraphFamily L r (Icc 0 T ×ˢ V) u := by
  intro v hv
  exact small_graph_of_jet hT (hu v.2 hv.2) (half_lt_self hr)
    (slabFamily_point hT hV (half_pos hr).le hSmall hv.2) v.1 hv.1

/-- Recover the slice settings from joint slow bounds and a common system of scales. -/
theorem seed_setting_of_family_bounds {L T r ρ₁ G : ℝ} {V : Set P} {S : SettingFamily P}
    {N : ℕ → ℝ} {b : ℝ → Background} {m : ℕ}
    (hT : 0 < T) (hV : UniqueDiffOn ℝ V) (hr : 0 ≤ r) (_hN : ∀ i, 0 ≤ N i) (hG : 0 ≤ G)
    (hs : 0 < S.ε ∧ S.ε ≤ 1 / 3 ∧ 0 < S.T ∧ S.c * S.T = T ∧ 0 < S.ϱ ∧ 5*S.ϱ/4 ≤ S.δ)
    (hlog : 1 ≤ G ∧ |Real.log S.ε| ≤ G ∧ S.ε*(1+S.T) ≤ G ∧ Real.log (2+S.T) ≤ G ∧
      Real.log S.R ≤ G ∧ 1 ≤ G*S.ϱ ∧ S.ε*G ≤ 1)
    (hChart : IsGraphFamily L r (Icc 0 T ×ˢ V) S.u ∧
      IsChartFamily L ρ₁ (Icc 0 T ×ˢ V) (fun v ↦ b v.1) S.u S.gᵤ S.lamᵤ)
    (hSmall : IsBoundedFamily 60 (fun _ ↦ r/2) (Icc 0 T ×ˢ V) S.u)
    (hSlow : IsBoundedFamily m N (Icc 0 T ×ˢ V) S.u)
    (hForce : IsBoundedFamily m (fun _ ↦ S.ε*G) (Icc 0 T ×ˢ V) S.r)
    (hPer : ∀ v ∈ Icc 0 T ×ˢ V, Periodic (S.r · v) L ∧ ∀ s, (S.r s v).2 = (S.r 0 v).2) :
    IsSettingFamily V L T r ρ₁ N b m G S := by
  refine ⟨?_,hSmall,hSlow,hForce⟩
  intro q hq

  let Q : (ℝ × ℝ) →ᴬ[ℝ] ℝ × (ℝ × P) :=
    { toFun := fun v ↦ (v.1,v.2,q)
      linear := (LinearMap.fst ℝ ℝ ℝ).prod ((LinearMap.snd ℝ ℝ ℝ).prod 0)
      map_vadd' := fun a v ↦ by simp [Prod.add_def]
      cont := continuous_fst.prodMk (continuous_snd.prodMk continuous_const) }
  have hn : ‖Q.contLinear‖ ≤ 1 := by
    refine opNorm_le_bound _ zero_le_one fun v ↦ ?_
    change ‖(v.1,v.2,(0 : P))‖ ≤ 1*‖v‖
    simp [Prod.norm_def]
  have hK : UniqueDiffOn ℝ (univ ×ˢ (Icc 0 T ×ˢ V) : Set (ℝ × (ℝ × P))) :=
    uniqueDiffOn_univ.prod ((uniqueDiffOn_Icc hT).prod hV)
  have hm : MapsTo Q (Slab T) (univ ×ˢ (Icc 0 T ×ˢ V)) := fun v hv ↦ ⟨hv.1,hv.2,hq⟩
  have hz : IsBoundedFamily m N (Icc 0 T) (S.member q).u := by
    refine ⟨hSlow.smooth.comp Q.contDiff.contDiffOn hm,?_⟩
    intro i hi x hx
    change ‖iteratedFDerivWithin ℝ i (uncurry S.u ∘ Q) (Slab T) x‖ ≤ N i
    have h := affine_iterated_bound (n := i) Q hK (unique hT) hm hx
      (hSlow.smooth.of_le (by simp))
    exact h.trans ((mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hn)).trans
      (hSlow.bound i hi _ (hm hx)))
  exact ⟨hs,hlog,⟨fun t ht ↦ hChart.1 (t,q) ⟨ht,hq⟩,fun t ht ↦ hChart.2 (t,q) ⟨ht,hq⟩⟩,
    family_of_jet (slabFamily_point hT hV (by linarith) hSmall hq),hz,
    ⟨family_of_jet (slabFamily_point hT hV (mul_nonneg hs.1.le hG) hForce hq),
      fun t ht ↦ hPer (t,q) ⟨ht,hq⟩⟩⟩

/-- One logarithmic envelope dominates the setting, the forcing and the slow variation. -/
theorem seed_family_final_budget {l ε L B F C N : ℝ} {a p : ℕ}
    (hl : 1 ≤ l) (hε : 0 ≤ ε) (hL : 0 ≤ L) (hB : 0 ≤ B) (hF : 0 ≤ F) (hN : 0 ≤ N)
    (hLC : L ≤ C) (hFC : F ≤ C) (hNC : N+B ≤ C) (hp : 1 ≤ p) (ha : a ≤ p) :
    L*l ≤ C*l^p ∧ B*l^a*ε ≤ ε*(C*l^p) ∧ F*l^a*ε ≤ ε*(C*l^p) ∧
      ε*N + B*l^a*ε ≤ ε*(C*l^p) := by
  have H := mul_le_mul_of_nonneg_right (log_budget_mono hl (add_nonneg hN hB) hNC ha) hε
  have hBC : B ≤ C := (le_add_of_nonneg_left hN).trans hNC
  have H₀ := mul_le_mul_of_nonneg_right (log_budget_mono hl hB hBC ha) hε
  have H₁ := mul_le_mul_of_nonneg_right (log_budget_mono hl hF hFC ha) hε
  have H₂ := mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_right hN (one_le_pow₀ hl : 1 ≤ l^a)) hε
  refine ⟨?_,?_,?_,?_⟩
  · simpa only [pow_one] using log_budget_mono hl hL hLC hp
  · simpa only [mul_comm ε] using H₀
  · simpa only [mul_comm ε] using H₁
  · linarith [show (N+B)*l^a*ε = N*l^a*ε+B*l^a*ε by ring,
      show ε*(C*l^p) = C*l^p*ε by ring, show ε*N = N*ε by ring]

/-- The extra initial-graph term at each required order is covered by one finite forcing envelope. -/
theorem seed_family_low_gate {l ε BF D A r : ℝ} {p : ℕ}
    (hl : 1 ≤ l) (hε : 0 ≤ ε) (hBF : 0 ≤ BF) (hA : 0 ≤ A) (hD : 0 ≤ D)
    {A' D' : ℝ} (hA' : A ≤ A') (hD' : D ≤ D')
    (hGate : D'*(l⁻¹ + (BF+A')*l^p*ε) ≤ r) :
    D*(l⁻¹ + A*ε + BF*l^p*ε) ≤ r := by
  have hl₀ : 0 ≤ l := zero_le_one.trans hl
  have hD₀ : 0 ≤ D' := hD.trans hD'
  have H := mul_le_mul_of_nonneg_right ((hA').trans
    (le_mul_of_one_le_right (hA.trans hA') (one_le_pow₀ hl : 1 ≤ l^p))) hε
  have H' : l⁻¹ + A*ε + BF*l^p*ε ≤ l⁻¹ + (BF+A')*l^p*ε := by
    linarith [show (BF+A')*l^p*ε = BF*l^p*ε + A'*l^p*ε by ring]
  exact (mul_le_mul hD' H' (by positivity) hD₀).trans hGate

/-- Comparison of the logarithmic budgets for the residual, the batch and the final stage. -/
theorem seed_log_correction_budget {l L E H D C : ℝ} {a b p q : ℕ}
    (hl : 1 ≤ l) (hL : 0 ≤ L) (hE : 0 ≤ E) (hD : 0 ≤ D*H^b) (hLH : L ≤ H)
    (hEH : E ≤ H) (hDC : D*H^b ≤ C) (hq : 1 ≤ q) (ha : a ≤ q) (hb : q*b ≤ p) :
    L*l ≤ H*l^q ∧ E*l^a ≤ H*l^q ∧ D*(H*l^q)^b ≤ C*l^p := by
  refine ⟨?_,log_budget_mono hl hE hEH ha,?_⟩
  · simpa only [pow_one] using log_budget_mono hl hL hLH hq
  · rw [mul_pow,← pow_mul,← mul_assoc]
    exact log_budget_mono hl hD hDC hb

end GPFilament.SeedCurve

end
