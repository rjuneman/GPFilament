/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Curve.TameInverse
public import GPFilament.Curve.CurveExistenceGeometry
public import GPFilament.Curve.CurveExistenceUniqueness

/-! # The corrected curve from the linear inverse -/

@[expose] public noncomputable section

open Set Filter MeasureTheory Function
open scoped Topology ContDiff InnerProductSpace Matrix Interval

namespace GPFilament

open CurveExistence CurveMap

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-- The conclusion of C16: two smooth paths of small graphs that solve the curve equation and agree at time zero are equal. The radius `ρ₂` does not
depend on the interval or on `ε`. -/
def HasPathUniqueness (L R ρ ρ₁ : ℝ) [Fact (0 < L)] (𝔾 : C(AddCircle L, StateJet × BackgroundJet) → C(AddCircle L, ℝ² × ℝ)) : Prop :=
    ∃ ρ₂ > 0, ρ₂ ≤ ρ ∧ ∀ {T 𝔞 δ 𝔠 : ℝ} {b : ℝ → Background} {f f' : ℝ → ℝ → ℝ²} {β β' : ℝ → ℝ} {g g' : ℝ → ℝ → ℝ} {lam lam' : ℝ → ℝ},
      0 < T → 0 < δ → δ ≤ 1 / 2 → IsBackgroundPath L T R 𝔞 δ 𝔠 b → IsGraphPath L T ρ₂ ρ₁ b f β g lam → IsGraphPath L T ρ₂ ρ₁ b f' β' g' lam' →
      (∀ t ∈ Icc 0 T, toCircle L (fun s ↦ (derivWithin (f s) (Icc 0 T) t, derivWithin β (Icc 0 T) t)) =
        𝔾 (toCircle L fun s ↦ (stateJet (f · t) (β t) s, backgroundJet (b t) δ 𝔠 s))) →
      (∀ t ∈ Icc 0 T, toCircle L (fun s ↦ (derivWithin (f' s) (Icc 0 T) t, derivWithin β' (Icc 0 T) t)) =
        𝔾 (toCircle L fun s ↦ (stateJet (f' · t) (β' t) s, backgroundJet (b t) δ 𝔠 s))) →
      (∀ s, f s 0 = f' s 0) → β 0 = β' 0 → ∀ t ∈ Icc 0 T, (∀ s, f s t = f' s t) ∧ β t = β' t

set_option maxHeartbeats 800000 in
/-- C12 from C10 and C16: Theorem 2 of the paper. For small `ε` the refined motion law has a solution on `[0, T]` that starts at the prescribed curve; it is the only one,
and it is `O(1/|log ε|)`-close to the prescribed flow in every Sobolev norm, together with its time derivatives. -/
theorem corrected_curve_of_inverse {L T δ : ℝ} [Fact (0 < L)] {γ₀ : ℝ → ℝ → ℝ³} (hγ₀ : IsAdmissibleFlow L T γ₀) {w : ℝ → ℝ} (hw : IsVortexProfile w) (hδ : 0 < δ)
    (hinv : ∀ {R ρ ρ₁ 𝔞 c₀ : ℝ} {U : Set C(AddCircle L, StateJet × BackgroundJet)}
      {𝔾 : C(AddCircle L, StateJet × BackgroundJet) → C(AddCircle L, ℝ² × ℝ)} {b : ℝ → Background}, IsFieldMap L R ρ ρ₁ U 𝔾 →
      (∀ δ ∈ Icc (0 : ℝ) 1, ∀ 𝔠, |𝔠| ≤ c₀ → IsBackgroundPath L T R 𝔞 δ 𝔠 b) → HasLinearInverse hγ₀.time_pos 𝔾 b c₀)
    (huniq : ∀ {R ρ ρ₁ : ℝ} {U : Set C(AddCircle L, StateJet × BackgroundJet)} {𝔾 : C(AddCircle L, StateJet × BackgroundJet) → C(AddCircle L, ℝ² × ℝ)},
      IsFieldMap L R ρ ρ₁ U 𝔾 → HasPathUniqueness L R ρ ρ₁ 𝔾) :
    ∃ ε₀ > 0, ε₀ < Real.exp (-2) ∧ ∃ C : ℕ → ℝ, ∀ ε ∈ Ioo 0 ε₀, ∃ (γ : ℝ → ℝ → ℝ³) (a : ℝ → ℝ → ℝ),
      SolvesRefinedLaw L T δ ε w γ₀ γ a ∧
      (∀ γ' a', SolvesRefinedLaw L T δ ε w γ₀ γ' a' → ∀ t ∈ Icc 0 T, ∀ s, γ' s t = γ s t) ∧
      ∀ t ∈ Icc 0 T, |speed γ t - 1| ≤ C 0 * |Real.log ε|⁻¹ ∧
        ∀ m j, circleNorm L m (fun s ↦ iteratedDerivWithin j (fun t ↦ γ s t - γ₀ s t) (Icc 0 T) t) ≤ C (m + 2 * j) * |Real.log ε|⁻¹ := by
  classical
  have hL : 0 < L := Fact.out
  have hT := hγ₀.time_pos
  obtain ⟨c₁,hc₁⟩ := coreConstant_bounded hw
  let c₀ := max 0 c₁
  obtain ⟨R,hR,𝔞,b,hb₀,hflow,hb⟩ := exists_background hγ₀ c₀
  obtain ⟨ρ₁,hρ₁,ρ,hρ,U,G,hG⟩ := field_tame (L := L) hR
  obtain ⟨ρ₂,hρ₂,hρ₂ρ,hunique⟩ := huniq hG
  obtain ⟨M,_,r,hr,η,hη,hηr,κ,hκ,d,hd,B,hsolve⟩ :=
    forced_family_of_inverse hT hG hb hflow (hinv hG hb)
  have hc₀ : 0 ≤ c₀ := le_max_left _ _
  have hbbase := hb 0 ⟨le_rfl,zero_le_one⟩ 0 (by simpa only [abs_zero] using hc₀)
  obtain ⟨r₁,hr₁,C₁,hC₁,hrec⟩ := recover_bounded hT hR hρ₂ hρ₁ hbbase B
  obtain ⟨K,hK,C,hest⟩ := recovered_estimates (L := L) hT C₁ hC₁
  let μ := min ρ₁ (min (R⁻¹/2) (1/2))
  have hμ : 0 < μ := lt_min hρ₁ (lt_min (half_pos (inv_pos.mpr hR)) (by norm_num))
  let p := min d (min (1/2) (min (r₁/(1+|B 0|)) (μ/(2*K))))
  have hp : 0 < p := lt_min hd (lt_min (by norm_num) (lt_min (by positivity) (by positivity)))
  let ε₀ := min (δ/2) (Real.exp (-(2+p⁻¹)))
  refine ⟨ε₀,lt_min (half_pos hδ) (Real.exp_pos _),?_ ,C,?_⟩
  · exact (min_le_right _ _).trans_lt (Real.exp_lt_exp.mpr (by linarith [inv_pos.mpr hp]))
  intro ε hε
  let α := |Real.log ε|⁻¹
  let c := coreConstant w (δ/ε)
  have hc' : 2 ≤ δ/ε := (le_div_iff₀ hε.1).mpr (by linarith [hε.2.trans_le (min_le_left (δ/2) (Real.exp (-(2+p⁻¹))))])
  have hc : |c| ≤ c₀ := (hc₁ _ hc').trans (le_max_right _ _)
  have hlog : Real.log ε < -(2+p⁻¹) :=
    (Real.log_lt_iff_lt_exp hε.1).mpr (hε.2.trans_le (min_le_right _ _))
  have hlogneg : Real.log ε < 0 := by linarith [inv_pos.mpr hp]
  have hα : 0 < α := inv_pos.mpr (abs_pos.mpr hlogneg.ne)
  have hαp : α < p := by
    dsimp only [α]
    rw [inv_lt_comm₀ (abs_pos.mpr hlogneg.ne) hp,abs_of_neg hlogneg]
    linarith
  have hαd : α ≤ d := hαp.le.trans (min_le_left _ _)
  have hα₂ : α ≤ 1/2 := hαp.le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hα₁ : α ≤ 1 := hα₂.trans (by norm_num)
  have hβα : IsBackgroundPath L T R 𝔞 α c b := hb α ⟨hα.le,hα₁⟩ c hc
  obtain ⟨Φ,D,hΦ,_,_,hsol,_⟩ := hsolve hα hαd hc
  have hM0 (n : ℕ) : M n (0 : graphSpace L T × initialSpace L) = 0 := (M n).map_zero'
  obtain ⟨z,hz,hzη,_,hzB⟩ := hsol 0 (by rw [hM0]; exact hκ.le)
  have hzB' (n : ℕ) : graphSeminorm hL hT n z ≤ B n * α := by
    simpa only [hM0,add_zero] using hzB n
  have hzlow : graphSeminorm hL hT 0 z ≤ r₁ := by
    have H := hαp.le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    have hh := (le_div_iff₀ (by positivity : 0 < 1+|B 0|)).mp H
    exact (hzB' 0).trans (by nlinarith only [hh,hα.le,mul_le_mul_of_nonneg_right (le_abs_self (B 0)) hα.le])
  have hzdom : graphSeminorm hL hT 0 z ≤ r :=
    ((graph_graded hL hT).mono (by decide : 0 ≤ 2) z).trans (hzη.trans hηr)
  let f (s t : ℝ) := graphOf z t s
  let β := meanOf z
  obtain ⟨g,lam,y,hg,hy,hyC⟩ := hrec α hα hα₁ z hzlow hzB'
  let γ := graphFamily b f g
  let a := gaugeField L α c γ
  have H := hest hα hyC (ξ := fun s t ↦ γ s t - (b t).c s) hy
  have hsmallK : K * α < μ := by
    have Hα := hαp.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    have H := (lt_div_iff₀ (by positivity : 0 < 2*K)).mp Hα
    nlinarith only [H,hμ]
  have hcl (t : ℝ) (ht : t ∈ Icc 0 T) (s : ℝ) :
      ‖deriv (γ · t) s - deriv (b t).c s‖ < μ := by
    have hs (u : ℝ) := (contDiff_slice (f := γ) (smooth_graph hβα hg hT) ht).differentiable (by simp) u
    have hb' (u : ℝ) := ((hβα.slice t ht).1.loop.framed.smooth.differentiable (by simp) u)
    exact (show ‖deriv (γ · t) s - deriv (b t).c s‖ ≤ K*α by
      rw [← deriv_sub (hs s) (hb' s)]; exact (H t ht).1 s |>.2).trans_lt hsmallK
  have hγ := graph_constant_speed hT hR hβα hg (fun t ht s ↦ (hcl t ht s).trans_le
    ((min_le_right _ _).trans (min_le_left _ _)))
  have htang (t : ℝ) (ht : t ∈ Icc 0 T) (s : ℝ) :
      0 < ⟪deriv (γ · t) s,deriv (b t).c s⟫_ℝ := by
    let x := deriv (γ · t) s
    let y := deriv (b t).c s
    have hy' : ‖y‖ = 1 := (hβα.slice t ht).1.loop.framed.speed s
    have hd' : ‖x-y‖ < 1/2 := (hcl t ht s).trans_le ((min_le_right _ _).trans (min_le_right _ _))
    have hi := neg_le_of_abs_le (abs_real_inner_le_norm (x-y) y)
    rw [inner_sub_left,real_inner_self_eq_norm_sq,hy'] at hi
    linarith
  have hzero : ∀ s, (z.1 : ℝ → ℝ → StateValue) s 0 = 0 := by
    intro s
    have H := (hΦ z hzdom).1 s
    rw [hz] at H
    exact H.symm
  have hf0 : (f · 0) = 0 := by
    funext s
    simp [f,graphOf,hzero]
  have hb0' : β 0 = 0 := by simp [β,meanOf,hzero]
  have hinit (s : ℝ) : γ s 0 = γ₀ s 0 := by
    have h0 : (0:ℝ) ∈ Icc 0 T := ⟨le_rfl,hT.le⟩
    have hg₀ : (b 0).IsChart L ρ₁ (f · 0) (β 0) (g · 0) (lam 0) := hg.chart 0 h0
    rw [hf0,hb0'] at hg₀
    have hgraph : (b 0).graph 0 0 = (b 0).c := by
      funext x
      simp [Background.graph]
    have H : (b 0).IsChart L ρ₁ 0 0 0 1 :=
      ⟨⟨contDiff_const,fun _ ↦ rfl⟩,⟨contDiff_const,fun _ ↦ rfl⟩,ChartPrimitive.mean_const 0,
        ⟨fun _ ↦ by simpa using hρ₁.le,by simpa using hρ₁.le⟩,fun s ↦ by
          rw [hgraph]; exact (hβα.slice 0 h0).1.loop.framed.speed s⟩
    have H' := (hG.chart (hβα.slice 0 h0).1 (hβα.slice 0 h0).2 (β := 0)
      H.graph_smooth.1 H.graph_smooth.2
      (fun s i hi ↦ by rw [← hf0]; exact ((hg.small 0 h0).1 s i hi).trans_le hρ₂ρ)
      (by simpa only [abs_zero] using hρ)).2
    obtain ⟨p,_,hp'⟩ := H'
    have hp₁ : ((g · 0),lam 0) = p := hp' ((g · 0),lam 0) hg₀
    have hp₂ : ((0 : ℝ → ℝ), (1 : ℝ)) = p := hp' (0,1) H
    have hzero' : (g · 0) = 0 := congrArg Prod.fst (hp₁.trans hp₂.symm)
    change (b 0).graph (f · 0) (g · 0) s = _
    rw [hf0,hzero',hgraph,hb₀]
  have hEq : SolvesGraphEquation T α c b G f β := by
    intro t ht
    have H := (hΦ z hzdom).2 t ht
    rw [hz] at H
    have h0 : toCircle L (fun s ↦ (graphOf (0 : graphSpace L T) t s,meanOf (0 : graphSpace L T) t)) = 0 := by
      have hh : (fun s ↦ (graphOf (0 : graphSpace L T) t s,meanOf (0 : graphSpace L T) t)) =
          (0 : ℝ → ℝ²×ℝ) := by
        funext s
        apply Prod.ext
        · exact WithLp.ofLp_injective 2 (funext fun i ↦ by fin_cases i <;> rfl)
        · rfl
      rw [hh]
      apply ContinuousMap.ext
      intro x
      obtain ⟨s,rfl⟩ := Quotient.exists_rep x
      exact toCircle_apply (L := L) (f := (0 : ℝ → ℝ²×ℝ)) continuous_const (fun _ ↦ rfl) s
    change toCircle L (rateOf z t) = G (toCircle L fun s ↦ (jetOf z t s,backgroundJet (b t) α c s)) +
      toCircle L (fun s ↦ (graphOf (0 : graphSpace L T) t s,meanOf (0 : graphSpace L T) t)) at H
    rw [h0,add_zero] at H
    exact H
  have hgρ : IsGraphPath L T ρ ρ₁ b f β g lam :=
    ⟨hg.smooth,hg.chart,fun t ht ↦
      ⟨fun s i hi ↦ ((hg.small t ht).1 s i hi).trans_le hρ₂ρ,(hg.small t ht).2.trans_le hρ₂ρ⟩⟩
  have hspeed (t : ℝ) (ht : t ∈ Icc 0 T) : speed γ t = lam t := speed_eq_chart (hg.chart t ht)
  have hv := graph_lift_identity hG hβα hgρ hT hEq hγ htang
    (fun t ht ↦ by rw [← hspeed t ht]; exact loopVelocity_smooth hT hγ ht)
  have hcut : 0 < δ/ε := div_pos hδ hε.1
  refine ⟨γ,a,law_of_lift hT hγ hinit (hw.pos hcut)
    (intervalIntegrable_coreIntegrand hw hcut.le)
    (fun t ht s ↦ by rw [hspeed t ht]; exact hv t ht s),?_,?_⟩
  · intro γ' a' h'
    apply continue_unique hT hρ₂ρ hG hβα hg
      (fun t ht ↦ ⟨fun s ↦ ((H t ht).1 s).1.trans_lt (hsmallK.trans_le (min_le_left _ _)),
        (H t ht).2.1.trans_lt (hsmallK.trans_le (min_le_left _ _))⟩) hγ hinit hEq _ h'
    intro S f' β' g' lam' hS hbS hgS hgS' heS heS' hf' hβ'
    exact hunique hS hα hα₂ hbS hgS hgS' heS heS' hf' hβ'
  · intro t ht
    refine ⟨by rw [hspeed t ht]; exact (H t ht).2.2.1,fun m j ↦ ?_⟩
    simpa only [hb₀] using (H t ht).2.2.2 m j

end GPFilament

end
