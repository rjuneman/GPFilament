/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.CurveStepFamilySource
import GPFilament.Approximation.Motion
import GPFilament.Approximation.ChartForcing
import GPFilament.Approximation.ModulationForcing
import GPFilament.Approximation.DefectIncrementBounds

/-! # The chart residual after inserting the wave and solving the linear equation -/

@[expose] public noncomputable section

open Set Function
open scoped ContDiff

namespace GPFilament.CurveStep

open ModulationTime PhaseKernel MotionTaylor FieldChart ChartForcing

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

theorem family_positive_smul {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    {S : Set Q} {f : Q → ℝ} {a B : ℝ} {n : ℕ} {x : Q}
    (hS : UniqueDiffOn ℝ S) (ha : 0 ≤ a) (hf : ContDiffOn ℝ ∞ f S) (hx : x ∈ S)
    (h : ‖iteratedFDerivWithin ℝ n f S x‖ ≤ B) :
    ‖iteratedFDerivWithin ℝ n (fun x ↦ a*f x) S x‖ ≤ a*B := by
  change ‖iteratedFDerivWithin ℝ n (a • f) S x‖ ≤ _
  rw [iteratedFDerivWithin_const_smul_apply ((hf x hx).of_le (by simp)) hS hx,norm_smul,
    Real.norm_eq_abs,abs_of_nonneg ha]
  exact mul_le_mul_of_nonneg_left h ha

set_option maxHeartbeats 2200000 in
theorem stage_family_remainder {L T R ρ ρ₁ 𝔞 c₀ : ℝ} [Fact (0 < L)] (hT : 0 < T)
    {U : Set C(AddCircle L,StateJet × BackgroundJet)} {𝔾 : C(AddCircle L,StateJet × BackgroundJet) → C(AddCircle L,State)}
    (h𝔾 : IsFieldMap L R ρ ρ₁ U 𝔾) {b : ℝ → Background}
    (hb : ∀ δ ∈ Icc (0:ℝ) 1, ∀ 𝔠, |𝔠| ≤ c₀ → IsBackgroundPath L T R 𝔞 δ 𝔠 b)
    (hc₀ : 0 ≤ c₀) :
    ∃ r > 0, r ≤ ρ/4 ∧ ∀ (k : ℕ) (N : ℕ → ℝ), ∃ C ≥ 0,
      ∀ {w : ℝ → ℝ} {V : Set P} {S : SettingFamily P} {X : StageFamily P} {r₀ G A H : ℝ}
        {g : ℝ → ℝ × P → State} {g₁ : ℝ → ℝ × P → ℝ} {lam₁ : ℝ × P → ℝ},
      IsOpen V → Convex ℝ V → V.Nonempty → 0 < r₀ → r₀ ≤ r → 0 ≤ A → 0 ≤ H → H ≤ 1 → H ≤ r₀/4 →
      IsSettingFamily V L T r₀ ρ₁ N b (k+9) G S → IsFamilyBase w V L r₀ ρ₁ 𝔾 b S (k+9) G A X →
      S.ε^(5/4:ℝ)*G ≤ r₀/4 → |coreConstant w (S.δ/S.ε)| ≤ c₀ →
      (∀ τ ∈ Icc 0 S.T ×ˢ V, Periodic (g · τ) L ∧ ∀ s, (g s τ).2 = (g 0 τ).2) → JetBound (k+9) (univ ×ˢ (Icc 0 S.T ×ˢ V)) (uncurry g) H →
      IsGraphFamily L r₀ (Icc 0 S.T ×ˢ V) (X.z+g) →
      IsChartFamily L ρ₁ (Icc 0 S.T ×ˢ V) (fun τ ↦ b (S.c*τ.1)) (X.z+g) g₁ lam₁ →
      IsSmoothSlabFamily V S.T X.a → OnJets V (k+9) X.a (HasSlabBound S.T (k+9) A) →
      let δ := |Real.log S.ε|⁻¹
      let d := coreConstant w (S.δ/S.ε)
      let u := fun s (τ : ℝ × P) ↦ S.u s (S.c*τ.1,τ.2)
      (∀ τ ∈ Icc 0 S.T ×ˢ V, ∀ s, S.c⁻¹ • derivWithin (fun t ↦ g s (t,τ.2)) (Icc 0 S.T) τ.1 =
        fderiv ℝ 𝔾 (chartJet L δ d (b (S.c*τ.1)) (u · τ)) (directionJet L (g · τ)) (s : AddCircle L) +
          familyStageSource L δ b S X s τ) →
      JetBound k (univ ×ˢ (Icc 0 S.T ×ˢ V)) (uncurry fun s (τ : ℝ × P) ↦
        familyChartDefect L S.c δ d S.T 𝔾 b (X.z+g) g₁ lam₁
          (ambientPhase (X.α+X.a)) s τ - S.r s (S.c*τ.1,τ.2))
        (C*(S.ε^(5/4:ℝ)*G + A + H)*H) := by
  obtain ⟨rF,hrF,_,hF⟩ := forcing_increment (P := ℝ × P) (𝔞 := 𝔞) (c₀ := c₀) h𝔾
  let r := min rF (ρ/4)
  refine ⟨r,lt_min hrF (by linarith [h𝔾.pos.1]),min_le_right _ _,?_⟩
  intro k N
  obtain ⟨B,hB,hBg⟩ := backgrounds_rescaled hT hc₀ hb (k+1)
  let M := orderBound N (k+9) + B + 1
  obtain ⟨C₀,hField⟩ := field_increment (P := ℝ × P) (𝔞 := 𝔞) (c₀ := c₀) h𝔾 k M
  obtain ⟨C₁,hForce⟩ := hF k M
  let C := max C₀ 0 + 2*max C₁ 0*(2:ℝ)^(k+2)
  refine ⟨C,by positivity,?_⟩
  intro w V S X r₀ G A H g g₁ lam₁ ho hv hne hr₀ hr₀' hA hH hH₁ hHr hS hX hηr h𝔠 hg hgB hGraph hChart ha haB δ d u hEq
  obtain ⟨p,hp⟩ := hne
  have hs := hS.member p hp
  obtain ⟨hc,hc₁,he,he₁,_,_,hδ,hte,ht₁,_⟩ := curve_scales hs
  have hT' := hs.scale.2.2.1
  have heT := hs.scale.2.2.2.1
  let K := Icc 0 S.T ×ˢ V
  have hK : UniqueDiffOn ℝ K := (uniqueDiffOn_Icc hT').prod ho.uniqueDiffOn
  have hKc : Convex ℝ K := (convex_Icc 0 S.T).prod hv
  have hZ : UniqueDiffOn ℝ (univ ×ˢ K : Set (ℝ × (ℝ × P))) := uniqueDiffOn_univ.prod hK
  have hc' : 0 < S.c := hc
  let η := S.ε^(5/4:ℝ)*G
  have hη : 0 ≤ η := mul_nonneg (Real.rpow_nonneg he.le _) ((by norm_num : (0:ℝ) ≤ 1).trans hs.logs.1)
  have hη₁ : η ≤ 1 := hte.trans ht₁
  let h := X.z-u
  let bs (τ : ℝ × P) := b (S.c*τ.1)
  have hZeq : u+h = X.z := by simp [h]
  have hzG : IsGraphFamily L r₀ K X.z := fun t ht ↦ (hX.base t.2 ht.2).chart.1 t.1 ht.1
  have hzC : IsChartFamily L ρ₁ K bs X.z X.g X.lam :=
    fun t ht ↦ (hX.base t.2 ht.2).chart.2 t.1 ht.1
  have hUs : ∀ τ ∈ K, Periodic (u · τ) L ∧ ∀ s, (u s τ).2 = (u 0 τ).2 := fun τ ht ↦
    let h := (hS.member τ.2 ht.2).graph.1 _ (mul_mem hc heT ht.1)
    ⟨h.1,h.2.1⟩
  have hZs : ∀ τ ∈ K, Periodic (X.z · τ) L ∧ ∀ s, (X.z s τ).2 = (X.z 0 τ).2 :=
    fun τ ht ↦ ⟨(hzG τ ht).1,(hzG τ ht).2.1⟩
  have hHs : ∀ τ ∈ K, Periodic (h · τ) L ∧ ∀ s, (h s τ).2 = (h 0 τ).2 := by
    intro τ ht
    refine ⟨(hZs τ ht).1.sub (hUs τ ht).1,fun s ↦ ?_⟩
    change (X.z s τ).2 - (u s τ).2 = (X.z 0 τ).2 - (u 0 τ).2
    rw [(hZs τ ht).2 s,(hUs τ ht).2 s]
  have hPer : ∀ f ∈ ({u,h,g} : Set (ℝ → ℝ × P → State)), ∀ τ ∈ K,
      Periodic (f · τ) L ∧ ∀ s, (f s τ).2 = (f 0 τ).2 := by
    intro f hf
    rcases (by simpa only [mem_insert_iff,mem_singleton_iff] using hf : f = u ∨ f = h ∨ f = g)
      with rfl | rfl | rfl
    · exact hUs
    · exact hHs
    · exact hg
  have hU₀ := rescale_family_time hT hT' hc' hc₁ heT ho.uniqueDiffOn (show 0 ≤ r₀/2 by positivity) hS.small
  have hUj := rescale_family_time hT hT' hc' hc₁ heT ho.uniqueDiffOn (orderBound_nonneg N (k+9))
    (finite_family_mono hS.slow le_rfl (fun _ hi ↦ le_orderBound N hi))
  have hU : IsBoundedFamily (k+9) (fun _ ↦ M) K u :=
    finite_family_mono hUj le_rfl (fun _ _ ↦ by dsimp [M]; linarith)
  have hHj : IsBoundedFamily (k+9) (fun _ ↦ η) K h := hX.near.1
  have hZj : IsBoundedFamily (k+9) (fun _ ↦ M) K X.z :=
    family_of_jet ((stage_family_state_bound hT ho.uniqueDiffOn ⟨p,hp⟩ hS hX le_rfl).mono (by dsimp [M,η] at *; linarith))
  have hSmall : ∀ f ∈ ({u,h,g} : Set (ℝ → ℝ × P → State)), ∀ τ ∈ K,
      ∀ s, ∀ i ≤ 3, ‖iteratedDeriv i (f · τ) s‖ < ρ/3 := by
    intro f hf τ ht s i hi
    have hRρ : r₀ ≤ ρ/4 := hr₀'.trans (min_le_right _ _)
    rcases (by simpa only [mem_insert_iff,mem_singleton_iff] using hf : f = u ∨ f = h ∨ f = g)
      with rfl | rfl | rfl
    · exact (slice_bound hK hU₀ ht (hi.trans (by decide : 3 ≤ 60)) s).trans_lt (by linarith)
    · exact (slice_bound hK hHj ht (hi.trans (by omega)) s).trans_lt (by linarith)
    · exact (slice_bound hK (family_of_jet hgB) ht (hi.trans (by omega)) s).trans_lt (by linarith)
  have hbg := background_family_adjoin hT' ho.uniqueDiffOn hB (hBg hδ h𝔠 hc hc₁ heT)
  have hBM : B ≤ M := by dsimp [M]; linarith [orderBound_nonneg N (k+9)]
  have hBg' : IsBackgroundFamily L R 𝔞 δ d (k+1) M K bs :=
    ⟨hbg.slice,family_of_jet ((jet_of_family hB hbg.jet).mono hBM),
      family_of_jet ((jet_of_family hB hbg.curve).mono hBM)⟩
  let J (z : ℝ → ℝ × P → State) (τ : ℝ × P) := chartJet L δ d (bs τ) (z · τ)
  let lin (s : ℝ) (τ : ℝ × P) := fderiv ℝ 𝔾 (J u τ) (directionJet L (g · τ)) (s : AddCircle L)
  let R₀ (s : ℝ) (τ : ℝ × P) := 𝔾 (J (X.z+g) τ) (s : AddCircle L) - 𝔾 (J X.z τ) (s : AddCircle L) - lin s τ
  let phaseForce (z : ℝ → ℝ × P → State) (g₀ : ℝ → ℝ × P → ℝ) (lam : ℝ × P → ℝ) (a : ℝ³ → ℝ × P → ℝ) (s : ℝ) (τ : ℝ × P) :=
    phaseForcing L (lam τ) (bs τ) ((bs τ).graph (fun x ↦ (z x τ).1) (g₀ · τ)) (fun x ↦ 2*δ*a x τ) s
  let R₁ := phaseForce (X.z+g) g₁ lam₁ (ambientPhase (X.α+X.a)) - phaseForce X.z X.g X.lam (ambientPhase (X.α+X.a))
  have hR₀ : IsBoundedFamily k (fun _ ↦ C₀*(η+H)*H) K R₀ := by
    have HH := hField hδ h𝔠 hKc hK hBg'.slice hBg'.jet hPer hSmall hU hHj
      (family_of_jet hgB) hη₁ hH₁
    dsimp only at HH
    rw [hZeq] at HH
    exact HH
  have hα : ContDiffOn ℝ ∞ (uncurry (ambientPhase X.α)) (univ ×ˢ K) := by
    exact hX.outer.1.1.comp (show ContDiffOn ℝ ∞ (fun x : ℝ³ × (ℝ × P) ↦ (x.2.2,x.1,x.2.1)) (univ ×ˢ K) by fun_prop)
      (fun x hx ↦ ⟨hx.2.2,hx.1,hx.2.1⟩)
  have haJ := family_wave_jet hT' ho hA ha (n := k+9) haB
  have ha' := haJ.smooth
  have hαa : ContDiffOn ℝ ∞ (uncurry (ambientPhase (X.α+X.a))) (univ ×ˢ K) := hα.add ha'
  have hrF : r₀ ≤ rF := hr₀'.trans (min_le_left _ _)
  let W := (2:ℝ)^(k+2)
  have hW : 1 ≤ W := one_le_pow₀ (by norm_num)
  have haLow := family_wave_jet hT' ho hA ha (n := k+2) (fun q hq p hp v hv ↦
    ⟨(haB q (by omega) p hp v hv).1,fun i hi x t ht ↦ (haB q (by omega) p hp v hv).2 i (by omega) x t ht⟩)
  have hAlphaSum : ∀ i, 1 ≤ i → i ≤ k+2 → ∀ x ∈ univ ×ˢ K,
      ‖iteratedFDerivWithin ℝ i (uncurry (ambientPhase (X.α+X.a))) (univ ×ˢ K) x‖ ≤ W*(η+A) := by
    intro i hi hi' x hx
    have hαJet := ambient_phase_positive hT' ho.uniqueDiffOn hX.outer.1.1
      (fun i hi hi' x hx ↦ hX.outer.2 i hi (by omega) x hx) (n := k+2)
    rw [show uncurry (ambientPhase (X.α+X.a)) =
      uncurry (ambientPhase X.α) + uncurry (ambientPhase X.a) by rfl,
      iteratedFDerivWithin_add_apply ((hα x hx).of_le (by simp)) ((ha' x hx).of_le (by simp))
        (uniqueDiffOn_univ.prod hK) hx]
    exact ((norm_add_le _ _).trans (add_le_add (hαJet i hi hi' x hx) (haLow.bound i hi' x hx))).trans
      (by rw [mul_add]; exact add_le_add (le_mul_of_one_le_left hη hW) le_rfl)
  have hR₁ : IsBoundedFamily k (fun _ ↦ C₁*(2*δ*(W*(η+A)))*H) K R₁ :=
    (hForce (a := 2*δ*(W*(η+A))) (A := fun x τ ↦ 2*δ*ambientPhase (X.α+X.a) x τ)
      hδ h𝔠 hH hH₁ (by dsimp [W]; positivity) hKc hK hBg'
      (graph_small_mono hzG hrF) (graph_small_mono hGraph hrF)
      hZj (family_of_jet hgB) hzC hChart (contDiffOn_const.mul hαa)
      (fun i hi hi' x hx ↦ family_positive_smul (uniqueDiffOn_univ.prod hK) (by positivity)
        hαa hx (hAlphaSum i hi hi' x hx))).2
  have hR₀' : JetBound k (univ ×ˢ (Icc 0 S.T ×ˢ V)) (uncurry R₀) (max C₀ 0*(η+A+H)*H) := by
    refine ⟨by positivity,hR₀.smooth,fun n hn p hp ↦ (hR₀.bound n hn p hp).trans ?_⟩
    gcongr
    · exact le_max_left _ _
    · linarith
  have hR₁' : JetBound k (univ ×ˢ (Icc 0 S.T ×ˢ V)) (uncurry R₁) (2*max C₁ 0*W*(η+A+H)*H) := by
    refine ⟨by positivity,hR₁.smooth,fun n hn p hp ↦ (hR₁.bound n hn p hp).trans ?_⟩
    calc
      _ ≤ max C₁ 0*(2*δ*(W*(η+A)))*H := by gcongr; exact le_max_left _ _
      _ ≤ max C₁ 0*(2*(W*(η+A+H)))*H :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by
          calc
            2*δ*(W*(η+A)) ≤ 2*(W*(η+A)) := by
              rw [mul_assoc]
              exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (by positivity) hδ.2) (by norm_num)
            _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hH) (zero_le_one.trans hW)) (by norm_num))
          (le_max_right _ _)) hH
      _ = _ := by ring
  refine (((DefectIncrement.scale_jet hZ hR₀' (-1)).add
    (DefectIncrement.scale_jet hZ hR₁' (-1)) hZ).mono ?_).congr ?_
  · simp only [abs_neg,abs_one,one_mul,C,W]
    exact le_of_eq (by ring)
  · rintro ⟨s,t⟩ hx
    have ht := hx.2
    have hΓ : IsSmoothPeriodic L ((bs t).graph (fun s ↦ (X.z s t).1) (X.g · t)) :=
      ⟨graph_smooth (hbg.slice t ht).1 (hzC t ht).graph_smooth.1 (hzC t ht).smooth.smooth,
        graph_periodic (hbg.slice t ht).1 (hzC t ht).graph_smooth.2 (hzC t ht).smooth.periodic⟩
    have hαs : ContDiff ℝ ∞ (fun x ↦ 2*δ*ambientPhase X.α x t) := contDiff_const.mul (family_space_slice hα ht)
    have has : ContDiff ℝ ∞ (fun x ↦ 2*δ*ambientPhase X.a x t) := contDiff_const.mul (family_space_slice ha' ht)
    have hVadd : phaseForce X.z X.g X.lam (ambientPhase (X.α+X.a)) s t = phaseForce X.z X.g X.lam (ambientPhase X.α) s t + phaseForce X.z X.g X.lam (ambientPhase X.a) s t := by
      have hE : (fun x ↦ 2*δ*(ambientPhase (X.α+X.a)) x t) =
          (fun x ↦ 2*δ*ambientPhase X.α x t) + (fun x ↦ 2*δ*ambientPhase X.a x t) :=
        funext fun _ ↦ mul_add _ _ _
      change chartForcing L (X.lam t) (bs t) _ (normalGradient _ _ _) s = _
      rw [hE,normalGradient_add hαs has]
      exact chartForcing_add (hbg.slice t ht).1 hΓ (normalGradient_smooth hΓ hαs).smooth.continuous
        (normalGradient_smooth hΓ has).smooth.continuous s
    have hDadd : derivWithin (fun τ ↦ (X.z+g) s (τ,t.2)) (Icc 0 S.T) t.1 =
        derivWithin (fun τ ↦ X.z s (τ,t.2)) (Icc 0 S.T) t.1 + derivWithin (fun τ ↦ g s (τ,t.2)) (Icc 0 S.T) t.1 :=
      derivWithin_add ((time_slice (family_slab_slice hZj.smooth ht.2) s).differentiableOn (by simp) _ ht.1)
        ((time_slice (family_slab_slice hgB.smooth ht.2) s).differentiableOn (by simp) _ ht.1)
    have hOld := ((hX.base t.2 ht.2).rest.2 t.1 ht.1).2.2 s
    change S.c⁻¹ • derivWithin (fun τ ↦ X.z s (τ,t.2)) (Icc 0 S.T) t.1 - 𝔾 (J X.z t) (s : AddCircle L) -
      phaseForce X.z X.g X.lam (ambientPhase X.α) s t = S.r s (S.c*t.1,t.2) + X.D s t at hOld
    change (S.c⁻¹ • derivWithin (fun τ ↦ (X.z+g) s (τ,t.2)) (Icc 0 S.T) t.1 - 𝔾 (J (X.z+g) t) (s : AddCircle L) -
      phaseForce (X.z+g) g₁ lam₁ (ambientPhase (X.α+X.a)) s t) - S.r s (S.c*t.1,t.2) = (-1:ℝ) • R₀ s t + (-1:ℝ) • R₁ s t
    have hL := hEq t ht s
    change S.c⁻¹ • derivWithin (fun τ ↦ g s (τ,t.2)) (Icc 0 S.T) t.1 = lin s t +
      (phaseForce X.z X.g X.lam (ambientPhase X.a) s t - X.D s t) at hL
    rw [hDadd,smul_add,hL,neg_one_smul,neg_one_smul]
    change _ = -(𝔾 (J (X.z+g) t) (s : AddCircle L) - 𝔾 (J X.z t) (s : AddCircle L) - lin s t) +
      -(phaseForce (X.z+g) g₁ lam₁ (ambientPhase (X.α+X.a)) s t - phaseForce X.z X.g X.lam (ambientPhase (X.α+X.a)) s t)
    have H : S.r s (S.c*t.1,t.2) = S.c⁻¹ • derivWithin (fun τ ↦ X.z s (τ,t.2)) (Icc 0 S.T) t.1 -
        𝔾 (J X.z t) (s : AddCircle L) - phaseForce X.z X.g X.lam (ambientPhase X.α) s t - X.D s t := by
      rw [hOld,add_sub_cancel_right]
    rw [hVadd,H]
    abel

end GPFilament.CurveStep
