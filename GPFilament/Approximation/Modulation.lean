/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.ChartMotionData
import GPFilament.Approximation.ModulationBounds
import GPFilament.Approximation.ModulationForcing
import GPFilament.Approximation.MotionFamily
import GPFilament.Approximation.Motion
import GPFilament.Approximation.ChartForcing
import GPFilament.Approximation.MotionTaylorRemainder
import GPFilament.Phase.Geometry
import GPFilament.Phase.Quantitative

/-! # Phase forcing and the defect of the equation in the chart -/

@[expose] public noncomputable section

open Set Function
open scoped ContDiff InnerProductSpace Matrix

namespace GPFilament

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-- A7: the part of the velocity in the chart that the gradient of a phase `A` produces along the curve `Γ`. -/
def phaseForcing (L lam : ℝ) (b : Background) (Γ : ℝ → ℝ³) (A : ℝ³ → ℝ) (s : ℝ) : ℝ² × ℝ :=
  chartForcing L lam b Γ (fun s ↦ gradient A (Γ s) - ⟪gradient A (Γ s), lam⁻¹ • deriv Γ s⟫_ℝ • (lam⁻¹ • deriv Γ s)) s

/-- A7: the defect of a path of states `z` in the chart equation with the forcing of the phase `α`. The time is `t = c τ`; the background moves in `t`. -/
def chartDefect (L c δ 𝔠 T : ℝ) (𝔾 : C(AddCircle L, StateJet × BackgroundJet) → C(AddCircle L, ℝ² × ℝ)) (b : ℝ → Background) (z : ℝ → ℝ → ℝ² × ℝ) (g : ℝ → ℝ → ℝ) (lam : ℝ → ℝ)
    (α : ℝ³ → ℝ → ℝ) (s τ : ℝ) : ℝ² × ℝ :=
  c⁻¹ • derivWithin (z s) (Icc 0 T) τ - 𝔾 (toCircle L fun s ↦ (stateJet (fun s ↦ (z s τ).1) (z 0 τ).2 s, backgroundJet (b (c * τ)) δ 𝔠 s)) (s : AddCircle L)
    - phaseForcing L (lam τ) (b (c * τ)) ((b (c * τ)).graph (fun s ↦ (z s τ).1) (g · τ)) (fun x ↦ 2 * δ * α x τ) s

open ModulationTime MotionTaylor PhaseKernel ChartForcing FieldChart

/-- The last component of the forcing is a mean, so it is the same at every point. -/
private theorem phaseForcing_snd (L lam : ℝ) (b : Background) (Γ : ℝ → ℝ³) (A : ℝ³ → ℝ) (s x : ℝ) :
    (phaseForcing L lam b Γ A s).2 = (phaseForcing L lam b Γ A x).2 := by
  have h (r : ℝ) : (phaseForcing L lam b Γ A r).2 =
      circleMean L fun σ ↦ ⟪constantSpeedLift L lam Γ (normalGradient lam Γ A) σ,deriv b.c σ⟫_ℝ := rfl
  rw [h,h]

set_option maxHeartbeats 2400000 in
/-- A7 (Lemma 6.4, the modulation): the change `g` of the curve after a new phase `a` of the size `A`. It removes the forcing of `a` and the part `D` of the old defect; the new part of the defect
is smaller by the factor `η + A`, where `η` is the size of the old phase and of the distance to the slow curve `u`. -/
theorem modulation_step {L T R ρ ρ₁ 𝔞 c₀ : ℝ} [Fact (0 < L)] (hT : 0 < T) {U : Set C(AddCircle L, StateJet × BackgroundJet)} {𝔾 : C(AddCircle L, StateJet × BackgroundJet) → C(AddCircle L, ℝ² × ℝ)}
    (h𝔾 : IsFieldMap L R ρ ρ₁ U 𝔾) {b : ℝ → Background} (hb : ∀ δ ∈ Icc (0 : ℝ) 1, ∀ 𝔠, |𝔠| ≤ c₀ → IsBackgroundPath L T R 𝔞 δ 𝔠 b) :
    ∃ r₀ > 0, r₀ ≤ ρ ∧ ∃ δ₀ > 0, ∀ r ∈ Ioc 0 r₀, ∀ m : ℕ, ∃ m' : ℕ, ∀ N : ℝ, ∃ C : ℝ, ∀ {δ 𝔠 c T' η A : ℝ} {u h D : ℝ → ℝ → ℝ² × ℝ} {g₀ : ℝ → ℝ → ℝ} {lam₀ : ℝ → ℝ} {α a : ℝ³ → ℝ → ℝ},
      0 < δ → δ ≤ δ₀ → |𝔠| ≤ c₀ → 0 < c → c ≤ 1 → c * T' = T → 0 ≤ η → 0 ≤ A → C * (η + A) ≤ 1 →
      (∀ t ∈ Icc 0 T, Periodic (u · t) L ∧ ∀ s, (u s t).2 = (u 0 t).2) → IsBoundedFamily 60 (fun _ ↦ r / 2) (Icc 0 T) u → IsBoundedFamily m' (fun _ ↦ N) (Icc 0 T) u →
      (∀ f ∈ ({h, D} : Set (ℝ → ℝ → ℝ² × ℝ)), ∀ τ ∈ Icc 0 T', Periodic (f · τ) L ∧ ∀ s, (f s τ).2 = (f 0 τ).2) →
      IsBoundedFamily m' (fun _ ↦ η) (Icc 0 T') h → IsBoundedFamily m' (fun _ ↦ A) (Icc 0 T') D →
      let z : ℝ → ℝ → ℝ² × ℝ := fun s τ ↦ u s (c * τ) + h s τ
      IsChartFamily L ρ₁ (Icc 0 T') (fun τ ↦ b (c * τ)) z g₀ lam₀ → ContDiffOn ℝ ∞ (uncurry α) (univ ×ˢ Icc 0 T') → ContDiffOn ℝ ∞ (uncurry a) (univ ×ˢ Icc 0 T') →
      (∀ n, 1 ≤ n → n ≤ m' → ∀ p ∈ (univ : Set ℝ³) ×ˢ Icc 0 T', ‖iteratedFDerivWithin ℝ n (uncurry α) (univ ×ˢ Icc 0 T') p‖ ≤ η ∧ ‖iteratedFDerivWithin ℝ n (uncurry a) (univ ×ˢ Icc 0 T') p‖ ≤ A) →
      ∃ (g : ℝ → ℝ → ℝ² × ℝ) (g₁ : ℝ → ℝ → ℝ) (lam₁ : ℝ → ℝ), (∀ τ ∈ Icc 0 T', Periodic (g · τ) L ∧ ∀ s, (g s τ).2 = (g 0 τ).2) ∧ (∀ s, g s 0 = 0) ∧
        IsBoundedFamily m (fun _ ↦ C * A) (Icc 0 T') g ∧ IsBoundedFamily m (fun _ ↦ C * c * A) (Icc 0 T') (fun s ↦ derivWithin (g s) (Icc 0 T')) ∧
        IsGraphFamily L r (Icc 0 T') (z + g) ∧ IsChartFamily L ρ₁ (Icc 0 T') (fun τ ↦ b (c * τ)) (z + g) g₁ lam₁ ∧
        IsBoundedFamily m (fun _ ↦ C * (η + A) * A) (Icc 0 T') fun s τ ↦
          chartDefect L c δ 𝔠 T' 𝔾 b (z + g) g₁ lam₁ (α + a) s τ - (chartDefect L c δ 𝔠 T' 𝔾 b z g₀ lam₀ α s τ - D s τ) := by
  classical
  by_cases hc₀ : 0 ≤ c₀
  swap
  · exact ⟨ρ,h𝔾.pos.1,le_rfl,1,zero_lt_one,fun _ _ m ↦
      ⟨m,fun _ ↦ ⟨1,fun _ _ h𝔠 ↦ (hc₀ ((abs_nonneg _).trans h𝔠)).elim⟩⟩⟩
  obtain ⟨rI,hrI,dI,hdI,hI⟩ := curve_increment (P := ℝ) hT h𝔾 hb
  obtain ⟨rF,hrF,_,hF⟩ := forcing_increment (P := ℝ) (𝔞 := 𝔞) (c₀ := c₀) h𝔾
  obtain ⟨rG,hrG,_,_,_,hG⟩ := chart_family (P := ℝ) (𝔞 := 𝔞) (c₀ := c₀) h𝔾
  let r₀ := min (ρ/4) (min rI (min rF rG))
  have hr₀ : 0 < r₀ := lt_min (by linarith [h𝔾.pos.1]) (lt_min hrI (lt_min hrF hrG))
  have hrρ : r₀ ≤ ρ/4 := min_le_left _ _
  have hr₀I : r₀ ≤ rI := (min_le_right _ _).trans (min_le_left _ _)
  have hr₀F : r₀ ≤ rF := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hr₀G : r₀ ≤ rG := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨r₀,hr₀,by linarith [h𝔾.pos.1],min 1 dI,lt_min zero_lt_one hdI,?_⟩
  intro r hr m
  let k := m+9
  obtain ⟨p,hI⟩ := hI k
  let j := max (p+9) k
  let l := max (p+1) (m+1)
  refine ⟨j,?_⟩
  intro N
  obtain ⟨B,hB,hBkg⟩ := backgrounds_rescaled hT hc₀ hb l
  let N₀ := max N 0
  let M := N₀ + B + 2
  have hN₀ : 0 ≤ N₀ := le_max_right _ _
  have hM : 0 ≤ M := by positivity
  obtain ⟨C₀,hF₀⟩ := hF p M
  obtain ⟨C₁,hF₁⟩ := hF m M
  obtain ⟨_,hCharts⟩ := hG 0 M
  obtain ⟨C₂,hField⟩ := field_increment (P := ℝ) (𝔞 := 𝔞) (c₀ := c₀) h𝔾 m M
  obtain ⟨C₃,hSolve⟩ := hI N₀
  let F₀ := 2 * max C₀ 0 + 1
  let Q := max C₃ 0 * F₀
  let E := max C₂ 0 * (1+Q)*Q + max C₁ 0 * 2*Q
  let C := (1+Q) + (4/r)*(1+Q) + E
  have hrp : 0 < r := hr.1
  have hF₀p : 0 ≤ F₀ := by positivity
  have hQ : 0 ≤ Q := by positivity
  have hE : 0 ≤ E := by positivity
  have hC : 0 < C := by positivity
  refine ⟨C,?_⟩
  intro δ 𝔠 c T' η A u h D g₀ lam₀ α a hδ hd h𝔠 hc hc₁ he hη hA hsmall
    huP hu60 huj hPD hh hD z hchart hα ha hab
  have hT' := positive hc hT he
  have hK := uniqueDiffOn_Icc hT'
  have hKc : Convex ℝ (Icc 0 T') := convex_Icc 0 T'
  have hZ := unique hT'
  have hδ₁ : δ ∈ Icc (0:ℝ) 1 := ⟨hδ.le,hd.trans (min_le_left _ _)⟩
  have hC₁ : 1+Q ≤ C := by
    dsimp [C]
    linarith [show 0 ≤ (4/r)*(1+Q) by positivity]
  have hC₂ : (4/r)*(1+Q) ≤ C := by
    dsimp [C]
    linarith
  have hηQ : η+Q*A ≤ 1 := by
    have H := mul_le_mul_of_nonneg_right hC₁ (add_nonneg hη hA)
    nlinarith only [H,hsmall,mul_nonneg hQ hη,hA]
  have hηr : η+Q*A ≤ r/4 := by
    have H := (mul_le_mul_of_nonneg_right hC₂ (add_nonneg hη hA)).trans hsmall
    have H' := (div_le_iff₀ hrp).mp (show (4*(1+Q)*(η+A))/r ≤ 1 from by
      convert H using 1
      ring)
    nlinarith only [H',mul_nonneg hQ hη,hA]
  have hη₁ : η ≤ 1 := by linarith [mul_nonneg hQ hA]
  have hQA₁ : Q*A ≤ 1 := by linarith
  have hJP : p+9 ≤ j := le_max_left _ _
  have hJK : k ≤ j := le_max_right _ _
  let bs (τ : ℝ) := b (c*τ)
  have hBG (n : ℕ) (hn : n ≤ l) : IsBackgroundFamily L R 𝔞 δ 𝔠 n M (Icc 0 T') bs := by
    have H := hBkg hδ₁ h𝔠 hc hc₁ he
    have hBM : B ≤ M := by dsimp [M]; linarith
    exact ⟨H.slice, family_of_jet (((jet_of_family hB H.jet).of_le_order hn).mono hBM),
      family_of_jet (((jet_of_family hB H.curve).of_le_order hn).mono hBM)⟩
  let us : ℝ → ℝ → ℝ² × ℝ := fun s τ ↦ u s (c*τ)
  have hUsP (t : ℝ) (ht : t ∈ Icc 0 T') : Periodic (us · t) L ∧ ∀ s, (us s t).2 = (us 0 t).2 :=
    huP _ (mul_mem hc he ht)
  have hUs60 : IsBoundedFamily 60 (fun _ ↦ r/2) (Icc 0 T') us :=
    family_rescale hT hT' hc hc₁ he (by positivity) hu60
  have hUs : JetBound j (Slab T') (uncurry us) N₀ :=
    jet_of_family hN₀ (family_rescale hT hT' hc hc₁ he hN₀
      ⟨huj.smooth,fun n hn x hx ↦ (huj.bound n hn x hx).trans (le_max_left _ _)⟩)
  have hH := jet_of_family hη hh
  have hZP (t : ℝ) (ht : t ∈ Icc 0 T') :
      Periodic (z · t) L ∧ ∀ s, (z s t).2 = (z 0 t).2 := by
    have H := hPD h (by simp) t ht
    exact ⟨(hUsP t ht).1.add H.1,fun s ↦ by
      change (us s t).2+(h s t).2 = (us 0 t).2+(h 0 t).2
      rw [(hUsP t ht).2 s,H.2 s]⟩
  have hZb : JetBound j (Slab T') (uncurry z) (N₀+η) := hUs.add hH hZ
  have hZG : IsGraphFamily L r (Icc 0 T') z := by
    intro t ht
    refine ⟨(hZP t ht).1,(hZP t ht).2,fun s i hi ↦ ?_⟩
    have hUb := PhaseKernel.slice_bound hK hUs60 ht (hi.trans (by decide : 3 ≤ 60)) s
    have hHb := PhaseKernel.slice_bound hK hh ht (hi.trans (show 3 ≤ j by dsimp [j,k]; omega)) s
    change ‖iteratedDeriv i ((us · t) + (h · t)) s‖ < r
    have H₁ : ContDiff ℝ i (us · t) := (slice_smooth hUs.smooth ht).of_le (by simp)
    have H₂ : ContDiff ℝ i (h · t) := (slice_smooth hH.smooth ht).of_le (by simp)
    rw [iteratedDeriv_add H₁.contDiffAt H₂.contDiffAt]
    exact (norm_add_le _ _).trans_lt (by linarith [mul_nonneg hQ hA])
  have hZM {n : ℕ} (hn : n ≤ j) : IsBoundedFamily n (fun _ ↦ M) (Icc 0 T') z :=
    family_of_jet ((hZb.of_le_order hn).mono (by dsimp [M]; linarith))
  let V (v : ℝ → ℝ → ℝ² × ℝ) (e : ℝ → ℝ → ℝ) (ell : ℝ → ℝ)
      (a : ℝ³ → ℝ → ℝ) (s τ : ℝ) : ℝ² × ℝ :=
    phaseForcing L (ell τ) (bs τ) ((bs τ).graph (fun s ↦ (v s τ).1) (e · τ))
      (fun x ↦ 2*δ*a x τ) s
  have hVA : IsBoundedFamily p (fun _ ↦ C₀*(2*δ*A)) (Icc 0 T') (V z g₀ lam₀ a) := by
    have hzF := graph_small_mono hZG (hr.2.trans hr₀F)
    have hz0 : IsBoundedFamily (p+9) (fun _ ↦ (0:ℝ)) (Icc 0 T')
        (0 : ℝ → ℝ → ℝ² × ℝ) := by
      apply family_of_jet
      change JetBound (p+9) (Slab T') (fun _ ↦ (0 : ℝ² × ℝ)) 0
      simpa only [norm_zero] using (JetBound.const (N := p+9) (S := Slab T') (0 : ℝ² × ℝ))
    exact (hF₀ (η := 0) (a := 2*δ*A) (h := 0) (A := fun x τ ↦ 2*δ*a x τ)
      hδ₁ h𝔠 le_rfl zero_le_one (by positivity) hKc hK (hBG _ (le_max_left _ _))
      hzF (by simpa only [add_zero] using hzF) (hZM hJP) hz0 hchart (by simpa only [add_zero] using hchart)
      (contDiffOn_const.mul ha)
      (fun i hi hi' x hx ↦ positive_jets_smul hT' (by positivity) ha hx
        (hab i hi (by omega) x hx).2)).1
  have hVA' : JetBound p (Slab T') (uncurry (V z g₀ lam₀ a)) (2*max C₀ 0*A) := by
    have H : C₀*(2*δ*A) ≤ 2*max C₀ 0*A := calc
      _ ≤ max C₀ 0 * (2*δ*A) := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
      _ ≤ _ := by
        have hδA := mul_le_mul_of_nonneg_right hδ₁.2 hA
        nlinarith only [mul_le_mul_of_nonneg_left hδA (le_max_right C₀ 0)]
    exact ⟨by positivity,hVA.smooth,fun n hn x hx ↦ (hVA.bound n hn x hx).trans H⟩
  let f := V z g₀ lam₀ a - D
  have hf : JetBound p (Slab T') (uncurry f) (F₀*A) := by
    have H := hVA'.add (jet_const_smul ((jet_of_family hA hD).of_le_order (by omega : p ≤ j))
      hZ (show |(-1:ℝ)| ≤ 1 by norm_num)) hZ
    convert H using 1
    · funext x
      simp only [f,uncurry,neg_one_smul,sub_eq_add_neg,Pi.add_apply,Pi.neg_apply]
    · ring
  have hVs {v : ℝ → ℝ → ℝ² × ℝ} {e : ℝ → ℝ → ℝ} {l₀ : ℝ → ℝ}
      (hv : IsChartFamily L ρ₁ (Icc 0 T') bs v e l₀) {τ : ℝ} (ht : τ ∈ Icc 0 T') :
      IsSmoothPeriodic L ((bs τ).graph (fun s ↦ (v s τ).1) (e · τ)) := by
    have hb' := ((hBG 0 (by omega)).slice τ ht).1
    have h := hv τ ht
    exact ⟨graph_smooth hb' h.graph_smooth.1 h.smooth.smooth,
      graph_periodic hb' h.graph_smooth.2 h.smooth.periodic⟩
  have hVP {τ : ℝ} (ht : τ ∈ Icc 0 T') :
      Periodic (V z g₀ lam₀ a · τ) L ∧ ∀ s, (V z g₀ lam₀ a s τ).2 = (V z g₀ lam₀ a 0 τ).2 := by
    have hsa : ContDiff ℝ ∞ (a · τ) := space_slice ha ht
    have hsA : ContDiff ℝ ∞ (fun x ↦ 2*δ*a x τ) := contDiff_const.mul hsa
    have hp := normalGradient_smooth (lam := lam₀ τ) (hVs hchart ht) hsA
    exact ⟨forcing_periodic ((hBG 0 (by omega)).slice τ ht).1 (hVs hchart ht) hp,fun s ↦ phaseForcing_snd _ _ _ _ _ s 0⟩
  have hfP {τ : ℝ} (ht : τ ∈ Icc 0 T') : Periodic (f · τ) L ∧ ∀ s, (f s τ).2 = (f 0 τ).2 := by
    have Hd := hPD D (by simp) τ ht
    exact ⟨(hVP ht).1.sub Hd.1,fun s ↦ by
      change (V z g₀ lam₀ a s τ).2 - (D s τ).2 = (V z g₀ lam₀ a 0 τ).2 - (D 0 τ).2
      rw [(hVP ht).2 s,Hd.2 s]⟩
  let μ := c⁻¹
  have hμ : 1 ≤ μ := one_le_inv₀ hc |>.mpr hc₁
  have hμT : μ*T = T' := by rw [← he]; dsimp [μ]; field_simp
  let K : Set ℝ := univ
  let S := Icc (0:ℝ) T ×ˢ K
  let S' := Icc (0:ℝ) T' ×ˢ K
  have hS := (uniqueDiffOn_Icc hT).prod (uniqueDiffOn_univ (𝕜 := ℝ) (E := ℝ))
  have hS' := hK.prod (uniqueDiffOn_univ (𝕜 := ℝ) (E := ℝ))
  let uD (s : ℝ) (v : ℝ × ℝ) := u s v.1
  let fD (s : ℝ) (v : ℝ × ℝ) := f s (v.1/c)
  have huD : IsBoundedFamily p (fun _ ↦ N₀) S uD :=
    family_comp (ContinuousLinearMap.fst ℝ ℝ ℝ) (ContinuousLinearMap.norm_fst_le ..)
      (fun _ hx ↦ hx.1) (uniqueDiffOn_Icc hT) hS hN₀
      (family_of_jet ((jet_of_family hN₀ ⟨huj.smooth,fun n hn x hx ↦
        (huj.bound n hn x hx).trans (le_max_left _ _)⟩).of_le_order (by omega : p ≤ j)))
  have hfD : IsBoundedFamily p (fun _ ↦ F₀*A) (Icc 0 (μ*T) ×ˢ K)
      (fun s v ↦ fD s (v.1/μ,v.2)) := by
    rw [hμT]
    have H := family_comp (ContinuousLinearMap.fst ℝ ℝ ℝ) (ContinuousLinearMap.norm_fst_le ..)
      (fun _ (hx : _ ∈ S') ↦ hx.1) hK hS' (mul_nonneg hF₀p hA) (family_of_jet hf)
    have hEq : (fun s (v : ℝ × ℝ) ↦ fD s (v.1/μ,v.2)) = (fun s v ↦ f s v.1) := by
      funext s v
      change f s (v.1/μ/c) = f s v.1
      rw [show v.1/μ/c = v.1 by dsimp [μ]; field_simp]
    rw [hEq]
    exact H
  have hPD' : ∀ F ∈ ({uD,fD} : Set (ℝ → ℝ × ℝ → ℝ² × ℝ)), ∀ v ∈ S,
      Periodic (F · v) L ∧ ∀ s, (F s v).2 = (F 0 v).2 := by
    intro F hF v hv
    rcases (by simpa only [mem_insert_iff,mem_singleton_iff] using hF : F = uD ∨ F = fD)
      with rfl | rfl
    · exact huP _ hv.1
    · exact hfP (div_mem hc he hv.1)
  obtain ⟨G,hGs,hGP,hG0,hGE,hGF,hGR⟩ := hSolve hδ (hd.trans (min_le_right _ _))
    h𝔠 hμ (mul_nonneg hF₀p hA) (convex_univ : Convex ℝ K) uniqueDiffOn_univ hPD'
    (fun q _ ↦ ⟨hu60.smooth,fun n hn x hx ↦ (hu60.bound n hn x hx).trans
      ((half_le_self hrp.le).trans (hr.2.trans hr₀I))⟩) huD hfD
  let g (s τ : ℝ) := G s (τ/μ,0)
  let rate (s τ : ℝ) := derivWithin (fun t ↦ G s (t,0)) (Icc 0 T) (τ/μ)
  have hEst : C₃*(F₀*A) ≤ Q*A := by
    dsimp [Q]
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (mul_nonneg hF₀p hA)
  have pull {v : ℝ → ℝ × ℝ → ℝ² × ℝ}
      (hv : IsBoundedFamily k (fun _ ↦ C₃*(F₀*A)) (Icc 0 (μ*T) ×ˢ K) v) :
      JetBound k (Slab T') (uncurry fun s t ↦ v s (t,0)) (Q*A) := by
    rw [hμT] at hv
    exact jet_of_family (f := fun s t ↦ v s (t,0)) (by positivity) (family_comp (K := S') (V := Icc 0 T') (ContinuousLinearMap.inl ℝ ℝ ℝ)
      (ContinuousLinearMap.norm_inl_le_one ..) (fun _ hx ↦ ⟨hx,mem_univ _⟩) hS' hK
      (mul_nonneg hQ hA) ⟨hv.smooth,fun n hn x hx ↦ (hv.bound n hn x hx).trans hEst⟩)
  have hg := pull hGF
  have hR := pull hGR
  have hfT (τ : ℝ) : τ/μ = c*τ := by dsimp [μ]; field_simp
  have hgP (τ : ℝ) (ht : τ ∈ Icc 0 T') :
      Periodic (g · τ) L ∧ ∀ s, (g s τ).2 = (g 0 τ).2 :=
    hGP (τ/μ,0) ⟨by rw [hfT]; exact mul_mem hc he ht,mem_univ _⟩
  have hgRate (s τ : ℝ) (ht : τ ∈ Icc 0 T') :
      derivWithin (g s) (Icc 0 T') τ = c • rate s τ := by
    have hGs' : ContDiffOn ℝ ∞ (fun t ↦ G s (t,0)) (Icc 0 T) :=
      hGs.comp ((contDiff_const.prodMk (contDiff_id.prodMk contDiff_const)).contDiffOn)
        (fun _ hx ↦ ⟨mem_univ _,hx,mem_univ _⟩)
    have H := rate_mul hc hT' he ht (hGs'.differentiableOn (by simp) _ (mul_mem hc he ht))
    simpa only [g,rate,hfT] using H
  have hGRate : JetBound k (Slab T') (uncurry fun s ↦ derivWithin (g s) (Icc 0 T')) (c*(Q*A)) := by
    have H : JetBound k (Slab T') (c • uncurry rate) (c*(Q*A)) := by
      refine ⟨by positivity,hR.smooth.const_smul c,?_⟩
      intro i hi x hx
      rw [iteratedFDerivWithin_const_smul_apply ((hR.smooth x hx).of_le (by simp)) hZ hx,
        norm_smul,Real.norm_of_nonneg hc.le]
      exact mul_le_mul_of_nonneg_left (hR.bound i hi x hx) hc.le
    exact H.congr (fun x hx ↦ hgRate x.1 x.2 hx.2)
  have hNext := (hZb.of_le_order hJK).add hg hZ
  have hNextG : IsGraphFamily L r (Icc 0 T') (z+g) := by
    intro t ht
    refine ⟨(hZP t ht).1.add (hgP t ht).1,fun s ↦ ?_,fun s i hi ↦ ?_⟩
    · change (z s t).2+(g s t).2 = (z 0 t).2+(g 0 t).2
      rw [(hZP t ht).2 s,(hgP t ht).2 s]
    · have hUb := PhaseKernel.slice_bound hK hUs60 ht (hi.trans (by decide : 3 ≤ 60)) s
      have hHg : JetBound k (Slab T') (uncurry (h+g)) (η+Q*A) := (hH.of_le_order hJK).add hg hZ
      have hHb := PhaseKernel.slice_bound hK (family_of_jet hHg) ht (hi.trans (by dsimp [k]; omega)) s
      have hEq : ((z+g) · t) = (us · t) + ((h+g) · t) :=
        funext fun s ↦ add_assoc (us s t) (h s t) (g s t)
      rw [hEq]
      have H₁ : ContDiff ℝ i (us · t) := (slice_smooth hUs.smooth ht).of_le (by simp)
      have H₂ : ContDiff ℝ i ((h+g) · t) := (slice_smooth hHg.smooth ht).of_le (by simp)
      rw [iteratedDeriv_add H₁.contDiffAt H₂.contDiffAt]
      exact (norm_add_le _ _).trans_lt (by linarith)
  obtain ⟨g₁,lam₁,hChart,_,_,_,_⟩ := hCharts hδ₁ h𝔠 hKc hK (hBG 1 (by omega))
    (graph_small_mono hNextG (hr.2.trans hr₀G))
    (family_of_jet ((hNext.of_le_order (show 0+9 ≤ k by dsimp [k]; omega)).mono
      (by dsimp [M]; linarith)))
  let J (v : ℝ → ℝ → ℝ² × ℝ) (τ : ℝ) : C(AddCircle L,StateJet × BackgroundJet) :=
    toCircle L fun s ↦ (stateJet (fun s ↦ (v s τ).1) (v 0 τ).2 s,backgroundJet (bs τ) δ 𝔠 s)
  let lin (s τ : ℝ) : ℝ² × ℝ :=
    fderiv ℝ 𝔾 (J us τ)
      (toCircle L fun s ↦ (stateJet (fun s ↦ (g s τ).1) (g 0 τ).2 s,0)) (s : AddCircle L)
  have hLin (s τ : ℝ) (ht : τ ∈ Icc 0 T') : c⁻¹ • derivWithin (g s) (Icc 0 T') τ =
      lin s τ + V z g₀ lam₀ a s τ - D s τ := by
    rw [hgRate s τ ht,smul_smul,inv_mul_cancel₀ hc.ne',one_smul]
    have H := hGE (τ/μ,0) ⟨by rw [hfT]; exact mul_mem hc he ht,mem_univ _⟩ s
    have hJ : (toCircle L fun s ↦ (stateJet (fun x ↦ (uD x (τ/μ,0)).1)
        (uD 0 (τ/μ,0)).2 s,backgroundJet (b (τ/μ)) δ 𝔠 s)) = J us τ := by
      simp only [uD,us,bs,J,hfT]
    have hFD : fD s (τ/μ,0) = f s τ := by
      change f s (τ/μ/c) = _
      rw [hfT,mul_div_cancel_left₀ _ hc.ne']
    change rate s τ = _ at H
    rw [hJ,hFD] at H
    simpa only [f,Pi.sub_apply,add_sub_assoc,lin,g] using H
  have hFieldP : ∀ v ∈ ({us,h,g} : Set (ℝ → ℝ → ℝ² × ℝ)), ∀ t ∈ Icc 0 T',
      Periodic (v · t) L ∧ ∀ s, (v s t).2 = (v 0 t).2 := by
    intro v hv t ht
    have H := hPD h (by simp) t ht
    rcases (by simpa only [mem_insert_iff,mem_singleton_iff] using hv :
      v = us ∨ v = h ∨ v = g) with rfl | rfl | rfl
    · exact hUsP t ht
    · exact H
    · exact hgP t ht
  have hFieldSmall : ∀ v ∈ ({us,h,g} : Set (ℝ → ℝ → ℝ² × ℝ)), ∀ t ∈ Icc 0 T',
      ∀ s, ∀ i ≤ 3, ‖iteratedDeriv i (v · t) s‖ < ρ/3 := by
    intro v hv t ht s i hi
    have hrρ' : r ≤ ρ/4 := hr.2.trans hrρ
    rcases (by simpa only [mem_insert_iff,mem_singleton_iff] using hv :
      v = us ∨ v = h ∨ v = g) with rfl | rfl | rfl
    · exact (PhaseKernel.slice_bound hK hUs60 ht (hi.trans (by decide : 3 ≤ 60)) s).trans_lt
        (by linarith)
    · exact (PhaseKernel.slice_bound hK hh ht (hi.trans (by dsimp [j,k]; omega)) s).trans_lt
        (by linarith [mul_nonneg hQ hA])
    · exact (PhaseKernel.slice_bound hK (family_of_jet hg) ht (hi.trans (by dsimp [k]; omega)) s).trans_lt
        (by linarith)
  let R₀ (s τ : ℝ) := 𝔾 (J (z+g) τ) (s : AddCircle L) - 𝔾 (J z τ) (s : AddCircle L) - lin s τ
  let R₁ := V (z+g) g₁ lam₁ (α+a) - V z g₀ lam₀ (α+a)
  have hR₀ : IsBoundedFamily m (fun _ ↦ C₂*(η+Q*A)*(Q*A)) (Icc 0 T') R₀ :=
    hField hδ₁ h𝔠 hKc hK (hBG _ (le_max_right _ _)).slice (hBG _ (le_max_right _ _)).jet
      hFieldP hFieldSmall
      (family_of_jet ((hUs.of_le_order hJK).mono (by dsimp [M]; linarith)))
      (family_of_jet (hH.of_le_order hJK)) (family_of_jet hg) hη₁ hQA₁
  have hαa : ContDiffOn ℝ ∞ (uncurry (α+a)) (univ ×ˢ Icc 0 T') := hα.add ha
  have hR₁ : IsBoundedFamily m (fun _ ↦ C₁*(2*δ*(η+A))*(Q*A)) (Icc 0 T') R₁ :=
    (hF₁ (a := 2*δ*(η+A)) (A := fun x τ ↦ 2*δ*(α+a) x τ) hδ₁ h𝔠
      (mul_nonneg hQ hA) hQA₁ (by positivity) hKc hK (hBG _ (le_max_right _ _))
      (graph_small_mono hZG (hr.2.trans hr₀F)) (graph_small_mono hNextG (hr.2.trans hr₀F))
      (hZM hJK) (family_of_jet hg) hchart hChart (contDiffOn_const.mul hαa)
      (fun i hi hi' x hx ↦ positive_jets_smul hT' (by positivity) hαa hx
        (positive_jets_add hT' hα ha hx
          (hab i hi (by dsimp [j,k]; omega) x hx).1 (hab i hi (by dsimp [j,k]; omega) x hx).2))).2
  have hR₀' : JetBound m (Slab T') (uncurry R₀) (max C₂ 0*(1+Q)*Q*(η+A)*A) := by
    refine ⟨by positivity,hR₀.smooth,fun n hn x hx ↦ (hR₀.bound n hn x hx).trans ?_⟩
    calc
      _ ≤ max C₂ 0*(η+Q*A)*(Q*A) := by gcongr; exact le_max_left _ _
      _ ≤ max C₂ 0*((1+Q)*(η+A))*(Q*A) := by
        gcongr
        nlinarith only [mul_nonneg hQ hη,hA]
      _ = _ := by ring
  have hR₁' : JetBound m (Slab T') (uncurry R₁) (max C₁ 0*2*Q*(η+A)*A) := by
    refine ⟨by positivity,hR₁.smooth,fun n hn x hx ↦ (hR₁.bound n hn x hx).trans ?_⟩
    calc
      _ ≤ max C₁ 0*(2*δ*(η+A))*(Q*A) := by gcongr; exact le_max_left _ _
      _ ≤ max C₁ 0*(2*(η+A))*(Q*A) := by
        gcongr
        linarith [hδ₁.2]
      _ = _ := by ring
  refine ⟨g,g₁,lam₁,hgP,fun s ↦ by simpa [g] using hG0 s 0 (mem_univ _),?_,?_,hNextG,hChart,?_⟩
  · exact family_of_jet ((hg.of_le_order (by dsimp [k]; omega)).mono
      (mul_le_mul_of_nonneg_right (by linarith) hA))
  · exact family_of_jet ((hGRate.of_le_order (by dsimp [k]; omega)).mono (by
      have H := mul_le_mul_of_nonneg_right (show Q ≤ C by linarith) (mul_nonneg hc.le hA)
      convert H using 1 <;> ring))
  have hRn := (jet_const_smul hR₀' hZ (show |(-1:ℝ)| ≤ 1 by norm_num)).add
    (jet_const_smul hR₁' hZ (show |(-1:ℝ)| ≤ 1 by norm_num)) hZ
  refine family_of_jet ((hRn.mono (show _ ≤ C*(η+A)*A from ?_)).congr ?_)
  · rw [← add_mul,← add_mul]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (show E ≤ C by dsimp [C]; linarith [show 0 ≤ 4/r*(1+Q) by positivity])
      (add_nonneg hη hA)) hA
  · rintro ⟨s,t⟩ hx
    have ht := hx.2
    have hαs : ContDiff ℝ ∞ (fun x ↦ 2*δ*α x t) := contDiff_const.mul (space_slice hα ht)
    have has : ContDiff ℝ ∞ (fun x ↦ 2*δ*a x t) := contDiff_const.mul (space_slice ha ht)
    have hVadd : V z g₀ lam₀ (α+a) s t = V z g₀ lam₀ α s t + V z g₀ lam₀ a s t := by
      have hE : (fun x ↦ 2*δ*(α+a) x t) =
          (fun x ↦ 2*δ*α x t) + (fun x ↦ 2*δ*a x t) := by
        funext x
        exact mul_add _ _ _
      change chartForcing L (lam₀ t) (bs t) _ (normalGradient _ _ _) s = _
      rw [hE,normalGradient_add hαs has]
      exact chartForcing_add ((hBG 0 (by omega)).slice _ ht).1 (hVs hchart ht)
        (normalGradient_smooth (hVs hchart ht) hαs).smooth.continuous
        (normalGradient_smooth (hVs hchart ht) has).smooth.continuous s
    have hDadd : derivWithin ((z+g) s) (Icc 0 T') t =
        derivWithin (z s) (Icc 0 T') t + derivWithin (g s) (Icc 0 T') t :=
      derivWithin_add ((time_slice hZb.smooth s).differentiableOn (by simp) _ ht)
        ((time_slice hg.smooth s).differentiableOn (by simp) _ ht)
    change (c⁻¹ • derivWithin ((z+g) s) (Icc 0 T') t - 𝔾 (J (z+g) t) (s : AddCircle L) -
      V (z+g) g₁ lam₁ (α+a) s t) -
      (c⁻¹ • derivWithin (z s) (Icc 0 T') t - 𝔾 (J z t) (s : AddCircle L) -
        V z g₀ lam₀ α s t - D s t) = (-1:ℝ) • R₀ s t + (-1:ℝ) • R₁ s t
    rw [hDadd,smul_add,hLin s t ht,neg_one_smul,neg_one_smul,← sub_eq_add_neg]
    change _ = -(𝔾 (J (z+g) t) (s : AddCircle L) - 𝔾 (J z t) (s : AddCircle L) - lin s t) -
      (V (z+g) g₁ lam₁ (α+a) s t - V z g₀ lam₀ (α+a) s t)
    rw [hVadd]
    abel

end GPFilament

