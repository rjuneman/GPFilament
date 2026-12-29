/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.CurveStepFamilyDefect
public import GPFilament.Approximation.TubeStepFamilyJets
public import GPFilament.Approximation.CurveStepFamilyRates
public import GPFilament.Approximation.CurveStepFamilyIncrement
public import GPFilament.Approximation.CurveStepIncrement
import GPFilament.Approximation.ChartForcing
import GPFilament.Approximation.ChartForcingInputs
import GPFilament.Approximation.ModulationForcing
import GPFilament.Approximation.ModulationBounds
import GPFilament.Approximation.DefectIncrementBounds

/-! # The source of a linear increment in a stage family -/

@[expose] public noncomputable section

open Set Function ContinuousLinearMap
open scoped ContDiff

namespace GPFilament.CurveStep

open ModulationTime PhaseKernel ChartForcing FieldChart

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

theorem family_setting_mono {L T r ρ₁ G : ℝ} {N : ℕ → ℝ} {b : ℝ → Background} {V : Set P}
    {S : SettingFamily P} {m n : ℕ} (h : IsSettingFamily V L T r ρ₁ N b m G S) (hn : n ≤ m) :
    IsSettingFamily V L T r ρ₁ N b n G S :=
  ⟨fun p hp ↦ setting_mono (h.member p hp) hn,h.small,
    finite_family_mono h.slow hn (fun _ _ ↦ le_rfl),
    finite_family_mono h.forcing hn (fun _ _ ↦ le_rfl)⟩

theorem background_family_adjoin {L R 𝔞 δ d T : ℝ} {b : ℝ → Background} {N : ℝ} {k : ℕ}
    {V : Set P} (hT : 0 < T) (hV : UniqueDiffOn ℝ V) (hN : 0 ≤ N)
    (h : IsBackgroundFamily L R 𝔞 δ d k N (Icc 0 T) b) :
    IsBackgroundFamily L R 𝔞 δ d k N (Icc 0 T ×ˢ V) (fun v ↦ b v.1) :=
  let hm : MapsTo (fst ℝ ℝ P) (Icc 0 T ×ˢ V) (Icc 0 T) := fun _ hx ↦ hx.1
  ⟨fun _ ht ↦ h.slice _ ht.1,
    family_comp (fst ℝ ℝ P) (norm_fst_le ..) hm (uniqueDiffOn_Icc hT)
      ((uniqueDiffOn_Icc hT).prod hV) hN h.jet,
    family_comp (fst ℝ ℝ P) (norm_fst_le ..) hm (uniqueDiffOn_Icc hT)
      ((uniqueDiffOn_Icc hT).prod hV) hN h.curve⟩

def familyStageSource (L δ : ℝ) (b : ℝ → Background) (S : SettingFamily P)
    (X : StageFamily P) (s : ℝ) (v : ℝ × P) : State :=
  stageSource L δ b (S.member v.2) (X.member v.2) s v.1

def ambientPhase (f : P → ℝ³ → ℝ → ℝ) (x : ℝ³) (q : ℝ × P) : ℝ := f q.2 x q.1

theorem ambient_phase_jet {T B : ℝ} {n : ℕ} {V : Set P} {f : P → ℝ³ → ℝ → ℝ}
    (hT : 0 < T) (hV : UniqueDiffOn ℝ V)
    (h : JetBound n (V ×ˢ (univ ×ˢ Icc 0 T)) (fun z : P × ℝ³ × ℝ ↦ f z.1 z.2.1 z.2.2) B) :
    JetBound n (univ ×ˢ (Icc 0 T ×ˢ V)) (uncurry (ambientPhase f)) B := by
  let A : (ℝ³ × (ℝ × P)) →L[ℝ] (P × (ℝ³ × ℝ)) :=
    ((snd ℝ ℝ P).comp (snd ℝ ℝ³ (ℝ × P))).prod
      ((fst ℝ ℝ³ (ℝ × P)).prod ((fst ℝ ℝ P).comp (snd ℝ ℝ³ (ℝ × P))))
  have hA : ‖A‖ ≤ 1 := by
    refine A.opNorm_le_bound zero_le_one fun x ↦ ?_
    change max ‖x.2.2‖ (max ‖x.1‖ ‖x.2.1‖) ≤ 1 * max ‖x.1‖ (max ‖x.2.1‖ ‖x.2.2‖)
    rw [one_mul]
    exact max_le ((le_max_right _ _).trans (le_max_right _ _))
      (max_le (le_max_left _ _) ((le_max_left _ _).trans (le_max_right _ _)))
  exact h.affine A.toContinuousAffineMap (hV.prod (uniqueDiffOn_univ.prod (uniqueDiffOn_Icc hT)))
    (uniqueDiffOn_univ.prod ((uniqueDiffOn_Icc hT).prod hV))
    (fun x hx ↦ ⟨hx.2.2,hx.1,hx.2.1⟩) hA

theorem ambient_phase_positive {T B : ℝ} {n : ℕ} {V : Set P} {f : P → ℝ³ → ℝ → ℝ}
    (hT : 0 < T) (hV : UniqueDiffOn ℝ V) (hf : IsSmoothSlabFamily V T f)
    (hb : ∀ j, 1 ≤ j → j ≤ n → ∀ x ∈ V ×ˢ univ ×ˢ Icc 0 T,
      ‖iteratedFDerivWithin ℝ j (fun z : P × ℝ³ × ℝ ↦ f z.1 z.2.1 z.2.2) (V ×ˢ univ ×ˢ Icc 0 T) x‖ ≤ B) :
    ∀ j, 1 ≤ j → j ≤ n → ∀ x ∈ univ ×ˢ (Icc 0 T ×ˢ V),
      ‖iteratedFDerivWithin ℝ j (uncurry (ambientPhase f)) (univ ×ˢ (Icc 0 T ×ˢ V)) x‖ ≤ B := by
  let L := ((LinearIsometryEquiv.prodAssoc ℝ ℝ³ ℝ P).symm.trans
    (LinearIsometryEquiv.prodComm ℝ (ℝ³ × ℝ) P)).toContinuousLinearEquiv.toContinuousLinearMap
  have hL : ‖L‖ ≤ 1 := L.opNorm_le_bound zero_le_one fun x ↦ by
    rw [one_mul]
    exact (((LinearIsometryEquiv.prodAssoc ℝ ℝ³ ℝ P).symm.trans
      (LinearIsometryEquiv.prodComm ℝ (ℝ³ × ℝ) P)).norm_map x).le
  let S : Set (ℝ³ × (ℝ × P)) := univ ×ˢ (Icc 0 T ×ˢ V)
  let K : Set (P × ℝ³ × ℝ) := V ×ˢ univ ×ˢ Icc 0 T
  have hS : UniqueDiffOn ℝ S := uniqueDiffOn_univ.prod ((uniqueDiffOn_Icc hT).prod hV)
  have hK : UniqueDiffOn ℝ K := hV.prod (uniqueDiffOn_univ.prod (uniqueDiffOn_Icc hT))
  have hm : MapsTo L S K := fun x hx ↦ ⟨hx.2.2,hx.1,hx.2.1⟩
  intro j hj hj' x hx
  refine (affine_iterated_bound L.toContinuousAffineMap hK hS hm hx (hf.of_le (by simp))).trans ?_
  exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hL)).trans
    (hb j hj hj' _ (hm hx))

theorem family_wave_jet {T B : ℝ} {n : ℕ} {V : Set P} {f : P → ℝ³ → ℝ → ℝ}
    (hT : 0 < T) (hV : IsOpen V) (hB : 0 ≤ B)
    (hf : IsSmoothSlabFamily V T f) (h : OnJets V n f (HasSlabBound T n B)) :
    JetBound n (univ ×ˢ (Icc 0 T ×ˢ V)) (uncurry (ambientPhase f)) ((2:ℝ)^n*B) :=
  ambient_phase_jet hT hV.uniqueDiffOn (TubeStep.joint_jet_of_onJets hV hT hf n hB h)

set_option maxHeartbeats 1300000 in
theorem stage_family_source {L T R ρ ρ₁ 𝔞 c₀ : ℝ} [Fact (0 < L)] (hT : 0 < T)
    {U : Set C(AddCircle L,StateJet × BackgroundJet)}
    {𝔾 : C(AddCircle L,StateJet × BackgroundJet) → C(AddCircle L,State)}
    (h𝔾 : IsFieldMap L R ρ ρ₁ U 𝔾) {b : ℝ → Background}
    (hb : ∀ δ ∈ Icc (0:ℝ) 1, ∀ d, |d| ≤ c₀ → IsBackgroundPath L T R 𝔞 δ d b)
    (hc₀ : 0 ≤ c₀) :
    ∃ r > 0, ∀ N : ℕ → ℝ, ∃ C : ℕ → ℝ, (∀ k, 0 ≤ C k) ∧
      ∀ {w : ℝ → ℝ} {V : Set P} {r₀ A G : ℝ} {S : SettingFamily P} {X : StageFamily P} {j : ℕ},
      IsOpen V → Convex ℝ V → V.Nonempty → 0 ≤ A → r₀ ≤ r →
      IsSettingFamily V L T r₀ ρ₁ N b j G S → IsFamilyBase w V L r₀ ρ₁ 𝔾 b S j G A X →
      |coreConstant w (S.δ/S.ε)| ≤ c₀ → IsSmoothSlabFamily V S.T X.a →
      OnJets V j X.a (HasSlabBound S.T j A) →
      let K := Icc 0 S.T ×ˢ V
      let F := familyStageSource L |Real.log S.ε|⁻¹ b S X
      (∀ k, k+9 ≤ j → IsBoundedFamily k (fun _ ↦ C k*A) K F) ∧
        ∀ v ∈ K, Periodic (F · v) L ∧ ∀ s, (F s v).2 = (F 0 v).2 := by
  obtain ⟨r,hr,_,hF⟩ := forcing_increment (P := ℝ × P) (𝔞 := 𝔞) (c₀ := c₀) h𝔾
  choose B hB hBack using fun k ↦ backgrounds_rescaled hT hc₀ hb (k+1)
  refine ⟨r,hr,?_⟩
  intro N
  let M (k : ℕ) := orderBound N (k+9) + B k + 1
  choose C hC using fun k ↦ hF k (M k)
  let Q (k : ℕ) := 2*max (C k) 0*(2:ℝ)^(k+2)+1
  refine ⟨Q,fun k ↦ by unfold Q; positivity,?_⟩
  intro w V r₀ A G S X j ho hv hne hA hr₀ hS hX h𝔠 ha haB K F
  obtain ⟨p,hp⟩ := hne
  have hs := hS.member p hp
  obtain ⟨hc,hc₁,he,_,_,_,hδ,hηG,hεG,_⟩ := curve_scales hs
  have hT' : 0 < S.T := hs.scale.2.2.1
  have heT : S.c*S.T = T := hs.scale.2.2.2.1
  have hK : UniqueDiffOn ℝ K := (uniqueDiffOn_Icc hT').prod ho.uniqueDiffOn
  have hKc : Convex ℝ K := (convex_Icc 0 S.T).prod hv
  let δ := |Real.log S.ε|⁻¹
  let d := coreConstant w (S.δ/S.ε)
  have hc' : 0 < S.c := hc
  have hδ' : δ ∈ Icc 0 1 := hδ
  have hGraph : IsGraphFamily L r₀ K X.z := fun v hv ↦ (hX.base v.2 hv.2).chart.1 v.1 hv.1
  have hChart : IsChartFamily L ρ₁ K (fun v ↦ b (S.c*v.1)) X.z X.g X.lam :=
    fun v hv ↦ (hX.base v.2 hv.2).chart.2 v.1 hv.1
  refine ⟨?_,?_⟩
  · intro k hk
    have H := hBack k hδ' h𝔠 hc hc₁ heT
    have hbg := background_family_adjoin hT' ho.uniqueDiffOn (hB k) H
    have hBM : B k ≤ M k := by dsimp [M]; linarith [orderBound_nonneg N (k+9)]
    have hbg' : IsBackgroundFamily L R 𝔞 δ d (k+1) (M k) K (fun v ↦ b (S.c*v.1)) :=
      ⟨hbg.slice,finite_family_mono hbg.jet le_rfl (fun _ _ ↦ hBM),
        finite_family_mono hbg.curve le_rfl (fun _ _ ↦ hBM)⟩
    have hz := stage_family_state_bound hT ho.uniqueDiffOn ⟨p,hp⟩ hS hX hk
    have hzB : IsBoundedFamily (k+9) (fun _ ↦ M k) K X.z := family_of_jet
      (hz.mono (by have h : S.ε^(5/4:ℝ)*G ≤ 1 := hηG.trans hεG; dsimp [M]; linarith [hB k]))
    have hzero : IsBoundedFamily (k+9) (fun _ ↦ (0:ℝ)) K (0 : ℝ → ℝ × P → State) := by
      apply family_of_jet
      change JetBound (k+9) (univ ×ˢ K) (fun _ ↦ (0 : State)) 0
      simpa only [norm_zero] using
        (JetBound.const (N := k+9) (S := (univ : Set ℝ) ×ˢ K) (0 : State))
    have haj : OnJets V (k+2) X.a (HasSlabBound S.T (k+2) A) :=
      fun i hi p hp v hv ↦ ⟨(haB i (by omega) p hp v hv).1,
        fun l hl x t ht ↦ (haB i (by omega) p hp v hv).2 l (by omega) x t ht⟩
    have haJ := family_wave_jet hT' ho hA ha haj
    have haS := DefectIncrement.scale_jet (uniqueDiffOn_univ.prod hK) haJ (2*δ)
    rw [abs_of_nonneg (by positivity : 0 ≤ 2*δ)] at haS
    have hForce := (hC k (η := 0) (h := 0) (A := fun x v ↦ 2*δ*X.a v.2 x v.1)
      hδ' h𝔠 le_rfl zero_le_one haS.nonneg hKc hK hbg' (graph_small_mono hGraph hr₀)
      (by simpa only [add_zero] using graph_small_mono hGraph hr₀)
      hzB hzero hChart (by simpa only [add_zero] using hChart) haS.smooth
      (fun i _ hi x hx ↦ haS.bound i hi x hx)).1
    have hforce : JetBound k (univ ×ˢ K)
        (uncurry fun s v ↦ stageForcing L δ b (S.member v.2) (X.member v.2) (X.a v.2) s v.1)
        (2*max (C k) 0*(2:ℝ)^(k+2)*A) := by
      refine ⟨by positivity,hForce.smooth,fun i hi x hx ↦ (hForce.bound i hi x hx).trans ?_⟩
      have hh := mul_le_mul_of_nonneg_left hδ'.2 (by norm_num : (0:ℝ) ≤ 2)
      calc
        _ ≤ max (C k) 0 * (2*δ*((2:ℝ)^(k+2)*A)) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) haS.nonneg
        _ ≤ max (C k) 0 * (2*((2:ℝ)^(k+2)*A)) := by gcongr; linarith
        _ = _ := by ring
    have hG : 0 ≤ G := zero_le_one.trans hs.logs.1
    have hD := ((jet_of_family (mul_nonneg (mul_nonneg he.le hA) hG) hX.rest).of_le_order (by omega : k ≤ j)).mono
      (show S.ε*A*G ≤ A by
        have h := mul_le_of_le_one_left hA hs.logs.2.2.2.2.2.2
        linarith only [h, show S.ε*A*G = (S.member p).ε*G*A by change _ = S.ε*G*A; ring])
    have hd := DefectIncrement.scale_jet (uniqueDiffOn_univ.prod hK) hD (-1)
    have hsum := hforce.add hd (uniqueDiffOn_univ.prod hK)
    refine family_of_jet ((hsum.mono ?_).congr ?_)
    · simp only [abs_neg,abs_one,one_mul,Q]
      exact le_of_eq (by ring)
    · intro x _
      change stageForcing L δ b (S.member x.2.2) (X.member x.2.2) (X.a x.2.2) x.1 x.2.1 -
        X.D x.1 x.2 = _ + (-1:ℝ) • X.D x.1 x.2
      rw [neg_one_smul,sub_eq_add_neg]
      rfl
  · intro v hv
    have hbg := (hBack 0 hδ' h𝔠 hc hc₁ heT).slice v.1 hv.1
    have hchart := hChart v hv
    let Γ := (b (S.c*v.1)).graph (fun x ↦ (X.z x v).1) (X.g · v)
    have hΓ : IsSmoothPeriodic L Γ := ⟨graph_smooth hbg.1 hchart.graph_smooth.1 hchart.smooth.smooth,
      graph_periodic hbg.1 hchart.graph_smooth.2 hchart.smooth.periodic⟩
    have ha' : ContDiff ℝ ∞ (fun x ↦ 2*δ*X.a v.2 x v.1) :=
      contDiff_const.mul (family_space_slice (a := ambientPhase X.a)
        ((family_wave_jet hT' ho hA ha haB).smooth) hv)
    have hY := normalGradient_smooth (lam := X.lam v) hΓ ha'
    have hV : Periodic (fun s ↦ stageForcing L δ b (S.member v.2) (X.member v.2) (X.a v.2) s v.1) L :=
      forcing_periodic hbg.1 hΓ hY
    have hD := (hX.base v.2 hv.2).rest.2 v.1 hv.1
    refine ⟨hV.sub hD.1,fun s ↦ ?_⟩
    change (stageForcing L δ b (S.member v.2) (X.member v.2) (X.a v.2) s v.1).2 - (X.D s v).2 =
      (stageForcing L δ b (S.member v.2) (X.member v.2) (X.a v.2) 0 v.1).2 - (X.D 0 v).2
    rw [show (stageForcing L δ b (S.member v.2) (X.member v.2) (X.a v.2) s v.1).2 =
      (stageForcing L δ b (S.member v.2) (X.member v.2) (X.a v.2) 0 v.1).2 from rfl,show (X.D s v).2 = (X.D 0 v).2 from hD.2.1 s]

end GPFilament.CurveStep
