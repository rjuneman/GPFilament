/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.ChartForcingOperator
public import GPFilament.Approximation.ChartForcingGradient
public import GPFilament.Approximation.ChartForcingInputs

/-! # The forcing from a phase and its change under a chart increment -/

@[expose] public noncomputable section

open Set Function
open scoped ContDiff InnerProductSpace NNReal

namespace GPFilament

open ChartForcing ChartMotion MotionTaylor PhaseKernel FieldRecovery FieldMaps FieldChart Coordinate

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

private theorem empty_forcing {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (k : ℕ) (B : ℕ → ℝ) (f : ℝ → P → ℝ² × ℝ) : IsBoundedFamily k B ∅ f :=
  ⟨fun _ h ↦ False.elim h.2,fun _ _ _ h ↦ False.elim h.2⟩

set_option maxHeartbeats 6000000 in
set_option synthInstance.maxHeartbeats 200000 in
/-- A7: the forcing of the curve by a phase `A`, for a family of small states. It has the size of the derivatives of `A`, and an increment `h` of the states of size `η` changes
it by at most `C η` times this size. -/
theorem forcing_increment {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {L R ρ ρ₁ 𝔞 c₀ : ℝ} [Fact (0 < L)] {U : Set C(AddCircle L, StateJet × BackgroundJet)}
    {𝔾 : C(AddCircle L, StateJet × BackgroundJet) → C(AddCircle L, ℝ² × ℝ)} (h𝔾 : IsFieldMap L R ρ ρ₁ U 𝔾) :
    ∃ r > 0, r ≤ ρ ∧ ∀ (k : ℕ) (N : ℝ), ∃ C : ℝ, ∀ {δ 𝔠 η a : ℝ} {K : Set P} {b : P → Background} {u h : ℝ → P → ℝ² × ℝ} {g g' : ℝ → P → ℝ} {lam lam' : P → ℝ}
      {A : ℝ³ → P → ℝ}, δ ∈ Icc (0 : ℝ) 1 → |𝔠| ≤ c₀ → 0 ≤ η → η ≤ 1 → 0 ≤ a → Convex ℝ K → UniqueDiffOn ℝ K → IsBackgroundFamily L R 𝔞 δ 𝔠 (k + 1) N K b →
      IsGraphFamily L r K u → IsGraphFamily L r K (u + h) → IsBoundedFamily (k + 9) (fun _ ↦ N) K u → IsBoundedFamily (k + 9) (fun _ ↦ η) K h →
      IsChartFamily L ρ₁ K b u g lam → IsChartFamily L ρ₁ K b (u + h) g' lam' → ContDiffOn ℝ ∞ (uncurry A) (univ ×ˢ K) →
      (∀ n, 1 ≤ n → n ≤ k + 2 → ∀ p ∈ univ ×ˢ K, ‖iteratedFDerivWithin ℝ n (uncurry A) (univ ×ˢ K) p‖ ≤ a) →
      let 𝒱 : (ℝ → P → ℝ² × ℝ) → (ℝ → P → ℝ) → (P → ℝ) → ℝ → P → ℝ² × ℝ := fun u g lam s v ↦
        let Γ := (b v).graph (fun s ↦ (u s v).1) (g · v)
        chartForcing L (lam v) (b v) Γ (fun s ↦ gradient (A · v) (Γ s) - ⟪gradient (A · v) (Γ s), ((lam v)⁻¹ • deriv Γ s)⟫_ℝ • ((lam v)⁻¹ • deriv Γ s)) s
      IsBoundedFamily k (fun _ ↦ C * a) K (𝒱 u g lam) ∧ IsBoundedFamily k (fun _ ↦ C * a * η) K (𝒱 (u + h) g' lam' - 𝒱 u g lam) := by
  classical
  by_cases hR : 0 < R
  swap
  · refine ⟨ρ,h𝔾.pos.1,le_rfl,fun k N ↦ ⟨1,?_⟩⟩
    intro δ 𝔠 η a K b u h g g' lam lam' A _ _ _ _ _ _ _ hb _ _ _ _ _ _ _ _ 𝒱
    have hK : K = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro v hv
      exact hR ((background_bound_one (hb.slice v hv).1 (hb.slice v hv).2).trans' zero_lt_one)
    subst K
    exact ⟨empty_forcing ..,empty_forcing ..⟩
  obtain ⟨r₁,hr₁,hr₁ρ,m,hm,hfamily⟩ := chart_family (P := P) (𝔞 := 𝔞) (c₀ := c₀) h𝔾
  obtain ⟨r₀,_,σ,hσ,K₀,⟨S⟩⟩ := FieldRecovery.exists_solver L (show 0 < R+1 by positivity)
  obtain ⟨r₂,hr₂,hr₂ρ,hr₂σ,hrec⟩ := exists_recoveredGraph S h𝔾 hR hσ
  let e := min r₁ r₂
  have he₁ : e ≤ r₁ := min_le_left _ _
  have he₂ : e ≤ r₂ := min_le_right _ _
  have heρ : e ≤ ρ := he₁.trans hr₁ρ
  refine ⟨e,lt_min hr₁ hr₂,heρ,?_⟩
  intro k N
  obtain ⟨Cγ,hfamily⟩ := hfamily k N
  let Bγ := max Cγ 0
  have hBγ : 0 ≤ Bγ := le_max_right _ _
  let M := max N 0
  have hM : 0 ≤ M := le_max_right _ _
  let B : NNReal := ⟨M+1,by linarith⟩
  let T := orbitCompact L e R B
  let O := chartReady S
  let F : Path L InputJet → (Path L ℝ³ →L[ℝ] ℝ² × ℝ) := forcingOperatorAt S (0 : AddCircle L)
  have hTO : T ⊆ O :=
    fun z hz ↦ FieldClosed.bounded_ready S (he₂.trans_lt hr₂σ) hz.2
  obtain ⟨C₀,hC₀,hF⟩ := compact_composition (F := F) (Z := ℝ × P) (chartReady_open S)
    (forcingOperatorAt_smooth S 0) (orbitCompact_compact e R B) hTO k hM
  let Cw := compositionBound k Bγ
  let Cd := (2:ℝ)^k * compositionBound k (Bγ+Bγ) * Bγ
  let C := (2:ℝ)^k * C₀ * Cw + (2:ℝ)^k * (C₀+C₀) * Cd
  have hCd : 0 ≤ Cd := by
    unfold Cd compositionBound
    positivity
  have hCw : 0 ≤ Cw := by
    unfold Cw compositionBound
    positivity
  have hC : (2:ℝ)^k * C₀ * Cw ≤ C := le_add_of_nonneg_right (by positivity)
  refine ⟨C,?_⟩
  intro δ 𝔠 η a K b u h g g' lam lam' A hδ h𝔠 hη hη₁ ha hK hKu hb hu hh huj hhj hchart hchart' hA hAb 𝒱
  by_cases hKne : K.Nonempty
  swap
  · have hKe : K = ∅ := not_nonempty_iff_eq_empty.mp hKne
    subst K
    exact ⟨empty_forcing ..,empty_forcing ..⟩
  let Z := Domain K
  have hZ : UniqueDiffOn ℝ Z := uniqueDiffOn_univ.prod hKu
  have hZc : Convex ℝ Z := convex_univ.prod hK
  obtain ⟨g₀,lam₀,hchart₀,_,hb₀,_,hinc⟩ :=
    hfamily hδ h𝔠 hK hKu hb (graph_small_mono hu he₁) huj
  have hsame (v : P) (hv : v ∈ K) : ((g · v),lam v) = ((g₀ · v),lam₀ v) :=
    (chart_slice_unique h𝔾 hb heρ hu huj.smooth hv).unique (hchart v hv) (hchart₀ v hv)
  let Γ (u₀ : ℝ → P → ℝ² × ℝ) (g₀ : ℝ → P → ℝ) (x : ℝ × P) : ℝ³ :=
    (b x.2).graph (fun s ↦ (u₀ s x.2).1) (g₀ · x.2) x.1
  let γ := Γ u g
  let γ' := Γ (u+h) g'
  let Δ := γ'-γ
  have hγeq : EqOn γ (Γ u g₀) Z := by
    intro x hx
    dsimp only [γ,Γ]
    have H : (g · x.2) = (g₀ · x.2) := congrArg Prod.fst (hsame x.2 hx.2)
    rw [H]
  have hγ : JetBound k Z γ Bγ :=
    ((familyJet hKne (family_clm_fst hZ (familyJet hKne hb₀))).congr hγeq).mono (le_max_left _ _)
  have hinc₀ := (hinc hη hη₁ (graph_small_mono hh he₁) hhj hchart').1
  have hΔ : JetBound k Z Δ (Bγ*η) := by
    let D := ContinuousLinearMap.fst ℝ ℝ³ ((ℝ³ × ℝ³) × ℝ)
    have H := jet_clm hZ (familyJet hKne hinc₀) D (ContinuousLinearMap.norm_fst_le ..)
    apply (H.congr (g := Δ) ?_).mono (mul_le_mul_of_nonneg_right (le_max_left _ _) hη)
    intro x hx
    change γ' x-γ x = Γ (u+h) g' x-Γ u g₀ x
    rw [hγeq hx]
  have hγ' : ContDiffOn ℝ ∞ γ' Z := by
    have hE : γ' = γ + Δ := by
      funext x
      simp only [Δ,Pi.add_apply,Pi.sub_apply,add_sub_cancel]
    rw [hE]
    exact hγ.smooth.add hΔ.smooth
  have Γp {u₀ : ℝ → P → ℝ² × ℝ} {g₀ : ℝ → P → ℝ} {lam₀ : P → ℝ}
      (hc : IsChartFamily L ρ₁ K b u₀ g₀ lam₀) : PeriodicFamily L K (Γ u₀ g₀) :=
    fun v hv ↦ graph_periodic (hb.slice v hv).1 (hc v hv).graph_smooth.2 (hc v hv).smooth.periodic
  let G := phaseGradient A K
  let W (q : ℝ × P → ℝ³) (x : ℝ × P) := G (q x,x.2)
  have hgrad : JetBound (k+1) (phaseDomain K) G a :=
    phaseGradient_jet hKu ha hA hAb
  have hW : JetBound k Z (W γ) (Cw*a) :=
    phaseComposition hKu (hgrad.of_le_order (show k ≤ k+1 by omega)) hγ
  have hW' : ContDiffOn ℝ ∞ (W γ') Z :=
    hgrad.smooth.comp (hγ'.prodMk contDiff_snd.contDiffOn) (fun _ hx ↦ ⟨mem_univ _,hx.2⟩)
  have hWd : JetBound k Z (W γ'-W γ) (Cd*a*η) := by
    apply (phaseGradient_increment hK hKu hη₁ hgrad hγ hΔ hBγ).congr
    intro x _
    change G (γ' x,x.2)-G (γ x,x.2) = G (γ x+(γ' x-γ x),x.2)-G (γ x,x.2)
    rw [add_sub_cancel]
  have Wp {q : ℝ × P → ℝ³} (hp : PeriodicFamily L K q) : PeriodicFamily L K (W q) :=
    fun v hv s ↦ congrArg (fun x ↦ G (x,v)) (hp v hv s)
  let w := circleFamily L (W γ)
  let w' := circleFamily L (W γ')
  have hw : JetBound k Z w (Cw*a) := circleFamily_bound hK hKu hW (Wp (Γp hchart))
  have hwd : JetBound k Z (w'-w) (Cd*a*η) :=
    (circleFamily_bound hK hKu hWd
      (fun v hv ↦ (Wp (Γp hchart') v hv).sub (Wp (Γp hchart) v hv))).congr
      (fun x hx ↦ (circleFamily_sub hW' hW.smooth (Wp (Γp hchart')) (Wp (Γp hchart)) hx).symm)
  let d (x : ℝ × P) := backgroundJet (b x.2) δ 𝔠 x.1
  let J (u₀ : ℝ → P → ℝ² × ℝ) := circleFamily L (chartInputFamily d u₀)
  let p := J u
  let q := circleFamily L (chartInputFamily 0 h)
  have hdp : PeriodicFamily L K d := backgroundFamily_periodic (fun v hv ↦ (hb.slice v hv).1)
  have hd : JetBound (k+1) Z d M := (familyJet hKne hb.jet).mono (le_max_left N 0)
  have hup : JetBound (k+9) Z (uncurry u) M := (familyJet hKne huj).mono (le_max_left N 0)
  have hhh := familyJet hKne hhj
  have hpp := inputFamily_periodic (L := L) (fun v hv ↦ (hu v hv).1) hdp
  have hqp : PeriodicFamily L K (chartInputFamily 0 h) :=
    inputFamily_periodic (graph_increment_periodic hu hh) (fun _ _ _ ↦ rfl)
  have hp₀ : JetBound (k+1) Z (chartInputFamily d u) M := inputFamily_jet hKu hup hd
  have hq₀ : JetBound (k+1) Z (chartInputFamily 0 h) η :=
    inputFamily_jet hKu hhh ((JetBound.const (N := k+1) (S := Z) (0 : BackgroundJet)).mono (by simpa using hη))
  have hp : JetBound (k+1) Z p M := circleFamily_bound hK hKu hp₀ hpp
  have hq : JetBound (k+1) Z q η := circleFamily_bound hK hKu hq₀ hqp
  have hline (t : ℝ) (ht : t ∈ MotionTaylor.unitInterval) :
      JetBound (k+9) Z (uncurry (u+t • h)) B := by
    have ht' : |t| ≤ 1 := abs_le.mpr ⟨by linarith [ht.1],ht.2⟩
    exact (hup.add (jet_const_smul hhh hZ ht') hZ).mono (by
      change M+η ≤ M+1
      exact add_le_add_right hη₁ M)
  have hseg (x : ℝ × P) (hx : x ∈ Z) (t : ℝ) (ht : t ∈ MotionTaylor.unitInterval) : p x+t • q x ∈ T := by
    rw [← inputOrbit_add_smul t huj.smooth hhj.smooth hp₀.smooth hq₀.smooth hpp hqp hx]
    have H : JetBound (k+1) Z (chartInputFamily d (u+t • h)) B :=
      inputFamily_jet hKu (hline t ht) (hd.mono (by
        change M ≤ M+1
        exact le_add_of_nonneg_right zero_le_one))
    exact orbit_mem hKu hb (graph_segment hu hh huj.smooth hhj.smooth ht) (hline t ht).smooth
      (H.of_le_order (show 1 ≤ k+1 by omega)) hx
  have hnext : EqOn (J (u+h)) (p+q) Z := fun x hx ↦ by
    simpa only [one_smul,Pi.add_apply] using inputOrbit_add_smul 1 huj.smooth hhj.smooth
      hp₀.smooth hq₀.smooth hpp hqp hx
  obtain ⟨hF₀,hFd,_,_⟩ := hF (v := 0) (w := 0) hZc hZ hη₁
    (hp.of_le_order (show k ≤ k+1 by omega)) (hq.of_le_order (show k ≤ k+1 by omega)) hseg
  have hF₁ : JetBound k Z (F ∘ (p+q)) (C₀+C₀) :=
    ((hF₀.add hFd hZ).congr (by
      intro x _
      change F ((p+q) x) = F (p x) + (F (p x+q x)-F (p x))
      rw [Pi.add_apply]
      exact (add_sub_cancel (F (p x)) (F (p x+q x))).symm)).mono
      (add_le_add_right (mul_le_of_le_one_right hC₀ hη₁) _)
  have hEval (u₀ : ℝ → P → ℝ² × ℝ) (g₀ : ℝ → P → ℝ) (l₀ : P → ℝ)
      (hu₀ : IsGraphFamily L e K u₀) (hus : ContDiffOn ℝ ∞ (uncurry u₀) Z)
      (hc : IsChartFamily L ρ₁ K b u₀ g₀ l₀) (hw₀ : ContDiffOn ℝ ∞ (W (Γ u₀ g₀)) Z) :
      EqOn (uncurry (𝒱 u₀ g₀ l₀))
        (fun x ↦ F (J u₀ x) (circleFamily L (W (Γ u₀ g₀)) x)) Z := by
    intro x hx
    let U₀ := input L (b x.2) (fun s ↦ (u₀ s x.2).1) (u₀ 0 x.2).2 δ 𝔠
    let V₀ := toCircle L fun s ↦ W (Γ u₀ g₀) (s,x.2)
    have hr := recovered_slice (S := S) hb hrec (graph_small_mono hu₀ he₂) hus hc hx.2
    have hf := (hc x.2 hx.2).graph_smooth
    have hs : ContDiffOn ℝ ∞ (chartInputFamily d u₀) Z := inputFamily_smooth hKu hus hd.smooth
    have hj : J u₀ x = translateCircle x.1 U₀ :=
      orbit_input hu₀ hs (inputFamily_periodic (fun v hv ↦ (hu₀ v hv).1) hdp) hx
    have hw₁ : circleFamily L (W (Γ u₀ g₀)) x = translateCircle x.1 V₀ :=
      circleFamily_translate hw₀ (Wp (Γp hc)) hx
    have hV (s : ℝ) : V₀ (s : AddCircle L) = gradient (A · x.2) (Γ u₀ g₀ (s,x.2)) :=
      (toCircle_apply (slice_smooth hw₀ hx.2).continuous (Wp (Γp hc) _ hx.2) s).trans
        (phaseGradient_eval hA _ hx.2)
    change 𝒱 u₀ g₀ l₀ x.1 x.2 =
      forcingOperatorAt S 0 (J u₀ x) (circleFamily L (W (Γ u₀ g₀)) x)
    rw [hj,hw₁,forcingOperatorAt_translate S x.1 hr.loopDomain.1,zero_add,
      forcingOperatorAt_actual S (hb.slice x.2 hx.2).1 hf.1 hf.2 hr]
    simp only [hV,𝒱,Γ]
  have hV := hEval u g lam hu huj.smooth hchart hW.smooth
  have hV' := hEval (u+h) g' lam' hh (huj.smooth.add hhj.smooth) hchart' hW'
  have H := (jet_eval hF₀ hw hZ).congr hV
  refine ⟨⟨H.smooth,fun j hj x hx ↦ (H.bound j hj x hx).trans ?_⟩,?_⟩
  · exact (le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_right hC ha)
  · have H₁ := jet_eval hF₁ hwd hZ
    have H₂ := jet_eval hFd hw hZ
    have H' : JetBound k Z (uncurry (𝒱 (u+h) g' lam' - 𝒱 u g lam)) (C*a*η) :=
      ((H₁.add H₂ hZ).congr (g := uncurry (𝒱 (u+h) g' lam' - 𝒱 u g lam)) (by
      intro x hx
      change 𝒱 (u+h) g' lam' x.1 x.2 - 𝒱 u g lam x.1 x.2 = _
      rw [show 𝒱 (u+h) g' lam' x.1 x.2 = _ from hV' hx,
        show 𝒱 u g lam x.1 x.2 = _ from hV hx]
      change F (J (u+h) x) (w' x) - F (p x) (w x) = _
      rw [hnext hx]
      simp only [Function.comp_apply,Pi.add_apply,Pi.sub_apply,map_sub,FunLike.coe_sub]
      abel)).mono (le_of_eq (by unfold C; ring))
    exact ⟨H'.smooth,H'.bound⟩

end GPFilament
