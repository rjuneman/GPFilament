/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Conclusion.Exact
public import GPFilament.Conclusion.Zeros
public import GPFilament.Conclusion.Displacement
public import GPFilament.Conclusion.Profile
public import GPFilament.Conclusion.Exterior

@[expose] public noncomputable section

open Set Metric Function Filter
open scoped ContDiff InnerProductSpace Matrix Topology

namespace GPFilament

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

private theorem shrink_construction {L T : ℝ} {γ₀ : ℝ → ℝ → ℝ³}
    {w : ℝ → ℝ} {N P : ℕ} {M B a b : ℝ} {D : ℝ → TerminalStage}
    (h : IsConstruction L T γ₀ w N M B P b D) (hab : a ≤ b) :
    IsConstruction L T γ₀ w N M B P a D :=
  ⟨fun ε hε ↦ h.stage ε ⟨hε.1,hε.2.trans_le hab⟩,h.core,h.modulus,h.exterior⟩

private theorem small_distance {C r : ℝ} (hC : 0 < C) (hr : 0 < r) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), C/|Real.log ε| < r := by
  filter_upwards [Real.tendsto_log_nhdsGT_zero.eventually (eventually_le_atBot (-(1+C/r)))]
    with ε hε
  have H : 1+C/r ≤ |Real.log ε| := by
    simpa only [neg_neg] using (neg_le_neg hε).trans (neg_le_abs (Real.log ε))
  have hpos : 0 < |Real.log ε| := (by positivity : 0 < 1+C/r).trans_le H
  have H' := mul_le_mul_of_nonneg_left H hr.le
  rw [show r*(1+C/r) = r+C by field_simp [hr.ne']] at H'
  exact (div_lt_iff₀ hpos).mpr (by linarith only [H',hr])

private theorem small_log_square :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ε^2 ≤ |Real.log ε|⁻¹ := by
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one, ExactBounds.small_log 1 1] with ε hε hlog
  have hpos := abs_pos.mpr (Real.log_neg hε.1 hε.2).ne
  have H : |Real.log ε| ≤ ε⁻¹ := by simpa only [one_mul,pow_one] using hlog
  have H' := mul_le_mul_of_nonneg_left H hε.1.le
  rw [mul_inv_cancel₀ hε.1.ne'] at H'
  have He : ε^2 ≤ ε := by nlinarith only [mul_le_mul_of_nonneg_left hε.2.le hε.1.le]
  apply He.trans
  rw [← one_div,le_div_iff₀ hpos]
  exact H'

/-- Section 9 of the paper: the conclusions of the main theorems follow from the construction of every order (Theorem 3) and the linear estimate (Theorem 4). -/
theorem filament_of_construction {L T : ℝ} {γ₀ : ℝ → ℝ → ℝ³} (hγ₀ : IsAdmissibleFlow L T γ₀) {ρ₀ : ℝ} (hρ₀ : IsUniformTubeRadius L T γ₀ ρ₀) {w : ℝ → ℝ}
    (hw : IsVortexProfile w) {Λ : ℝ} (hΛ : 0 ≤ Λ)
    (h : ∀ (N : ℕ) (M : ℝ), ∃ (δ B ε₀ : ℝ) (P : ℕ) (D : ℝ → TerminalStage) (γ₁ : ℝ → ℝ → ℝ → ℝ³) (a : ℝ → ℝ → ℝ → ℝ), 0 < δ ∧ δ < ρ₀ / 2 ∧ 0 < ε₀ ∧
      IsConstruction L T γ₀ w N M B P ε₀ D ∧ HasStageLinearBound T Λ B ε₀ D ∧ ∀ ε ∈ Ioo 0 ε₀, SolvesRefinedLaw L T δ ε w γ₀ (γ₁ ε) (a ε) ∧
        ∀ t ∈ Icc 0 T, sobolevNorm L N (fun s ↦ (D ε).Γ s t - γ₁ ε s t) ≤ B * ε * |Real.log ε| ^ P) (q : ℕ) :
    ∃ (C ε₀ : ℝ) (F : FilamentFamily), 0 < C ∧ 0 < ε₀ ∧ ε₀ < Real.exp (-2) ∧ HasFilament L T γ₀ ρ₀ w C ε₀ F ∧
      ∃ (δ Cq bq : ℝ) (γ₁ : ℝ → ℝ → ℝ → ℝ³) (a : ℝ → ℝ → ℝ → ℝ), 0 < δ ∧ δ < ρ₀ / 2 ∧ 0 < Cq ∧ 0 ≤ bq ∧ ∀ ε ∈ Ioo 0 ε₀,
        SolvesRefinedLaw L T δ ε w γ₀ (γ₁ ε) (a ε) ∧ ∀ t ∈ Icc 0 T, sobolevNorm L q (fun s ↦ F.γ ε s t - γ₁ ε s t) ≤ Cq * ε * |Real.log ε| ^ bq := by
  classical
  let p := max q 1
  have hp : 1 ≤ p := le_max_right _ _
  have hqp : q ≤ p := le_max_left _ _
  obtain ⟨N₀,M₀,hExact⟩ := exact_solution hγ₀.time_pos hΛ (p+1) ((p:ℝ)+2)
  let N := max N₀ (max q (p+1))
  have hN : p+1 ≤ N := (le_max_right _ _).trans (le_max_right _ _)
  have hq : q ≤ N := (le_max_left _ _).trans (le_max_right _ _)
  obtain ⟨δ,B,E₀,P,D,γ₁,a,hδ,hδρ,hE₀,hConstruction,hLinear,hRefined⟩ := h N M₀
  obtain ⟨E₁,hE₁,hSol⟩ := hExact N (le_max_left _ _) M₀ le_rfl hE₀ hConstruction hLinear
  let E₂ := min E₁ 1
  have hE₂ : 0 < E₂ := lt_min hE₁.1 zero_lt_one
  have hE₂₀ : E₂ ≤ E₀ := (min_le_left _ _).trans hE₁.2
  have hConstruction₂ := shrink_construction hConstruction hE₂₀
  have hηEx (ε : ℝ) : ∃ η : ℝ³ → ℝ → ℂ, ε ∈ Ioo 0 E₂ →
      ContDiffOn ℝ ∞ (uncurry η) (univ ×ˢ Icc 0 T) ∧ IsFiniteEnergySolution ε T ((D ε).U + η) ∧
        ∀ j ≤ p+1, ∀ t ∈ Icc 0 T, ∀ x, ‖iteratedFDeriv ℝ j (η · t) x‖ ≤ ε^(p+2) := by
    by_cases hε : ε ∈ Ioo 0 E₂
    · obtain ⟨η,hη,_,hFinite,hJet⟩ := hSol ε ⟨hε.1,hε.2.trans_le (min_le_left _ _)⟩
      refine ⟨η,fun _ ↦ ⟨hη.1,hFinite,fun j hj t ht x ↦ ?_⟩⟩
      have H := hJet j hj t ht x
      rw [← Nat.cast_ofNat (R := ℝ) (n := 2),← Nat.cast_add,Real.rpow_natCast] at H
      exact H
    · exact ⟨0,fun hε' ↦ (hε hε').elim⟩
  choose η hη using hηEx
  obtain ⟨C₀,E₃,hE₃,hZero⟩ := zero_curve hγ₀ hw hp hN hE₂ hConstruction₂
  have hE₃₂ : Ioo (0:ℝ) E₃ ⊆ Ioo 0 E₂ := Ioo_subset_Ioo_right hE₃.2
  have hConstruction₃ := shrink_construction hConstruction₂ hE₃.2
  have hγEx (ε : ℝ) : ∃ γ : ℝ → ℝ → ℝ³, ε ∈ Ioo 0 E₃ →
      IsEmbeddedFamily L T γ ∧ (∀ t ∈ Icc 0 T, {x | (D ε).U x t + η ε x t = 0} = range (γ · t)) ∧
      ∀ k ≤ p, ∀ t ∈ Icc 0 T, ∀ s, ‖iteratedDeriv k (fun s ↦ γ s t-(D ε).Γ s t) s‖ ≤ C₀*ε^2 := by
    by_cases hε : ε ∈ Ioo 0 E₃
    · obtain ⟨γ,hγ,hz,hclose⟩ := hZero ε hε (η ε) (hη ε (hE₃₂ hε)).1 (hη ε (hE₃₂ hε)).2.2
      exact ⟨γ,fun _ ↦ ⟨hγ,hz,hclose⟩⟩
    · exact ⟨γ₀,fun hε' ↦ (hε hε').elim⟩
  choose γ hγ using hγEx
  have hη₃ (ε : ℝ) (hε : ε ∈ Ioo 0 E₃) :
      ContDiffOn ℝ ∞ (uncurry (η ε)) (univ ×ˢ Icc 0 T) ∧
      ∀ j ≤ 2, ∀ t ∈ Icc 0 T, ∀ x, ‖iteratedFDeriv ℝ j (η ε · t) x‖ ≤ ε^3 := by
    have H := hη ε (hE₃₂ hε)
    refine ⟨H.1,fun j hj t ht x ↦ (H.2.2 j (by omega) t ht x).trans ?_⟩
    exact pow_le_pow_of_le_one hε.1.le ((hE₃₂ hε).2.le.trans (min_le_right _ _)) (by omega)
  have hγ₃ (ε : ℝ) (hε : ε ∈ Ioo 0 E₃) :
      IsEmbeddedFamily L T (γ ε) ∧ (∀ t ∈ Icc 0 T, ∀ s, (D ε).U (γ ε s t) t + η ε (γ ε s t) t = 0) ∧
      ∀ k ≤ 1, ∀ t ∈ Icc 0 T, ∀ s, ‖iteratedDeriv k (fun s ↦ γ ε s t-(D ε).Γ s t) s‖ ≤ C₀*ε^2 := by
    obtain ⟨hγ',hz,hclose⟩ := hγ ε hε
    refine ⟨hγ',fun t ht s ↦ ?_,fun k hk ↦ hclose k (hk.trans hp)⟩
    change γ ε s t ∈ {x | (D ε).U x t + η ε x t = 0}
    rw [hz t ht]
    exact mem_range_self s
  obtain ⟨E₄,hE₄,e₁,e₂,hFrame,hCore⟩ := true_frame_limit hγ₀ hw (show 2 ≤ N by omega)
    hE₃.1 hConstruction₃ hη₃ hγ₃
  let F : FilamentFamily := ⟨fun ε ↦ (D ε).U + η ε, γ, e₁, e₂, fun ε ↦ (D ε).β⟩
  let C := 1 + max B 0 + max C₀ 0
  have hC : 0 < C := by dsimp [C]; positivity
  have hC' : max B 0 + max C₀ 0 ≤ C := by dsimp [C]; linarith
  obtain ⟨b,hb,hb'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (small_log_square.and (small_distance hC (half_pos hρ₀.1)))
  let E := min E₄ (min b (Real.exp (-2)/2))
  have hE : 0 < E := lt_min hE₄.1 (lt_min hb (half_pos (Real.exp_pos _)))
  have hEexp : E < Real.exp (-2) :=
    ((min_le_right _ _).trans (min_le_right _ _)).trans_lt (half_lt_self (Real.exp_pos _))
  have hE₄' : Ioo (0:ℝ) E ⊆ Ioo 0 E₄ := Ioo_subset_Ioo_right (min_le_left _ _)
  have hE₃' : Ioo (0:ℝ) E ⊆ Ioo 0 E₃ := fun _ hε ↦ Ioo_subset_Ioo_right hE₄.2 (hE₄' hε)
  have hE₀' : Ioo (0:ℝ) E ⊆ Ioo 0 E₀ := fun _ hε ↦ Ioo_subset_Ioo_right hE₂₀ (hE₃₂ (hE₃' hε))
  have hbE : Ioo (0:ℝ) E ⊆ Ioo 0 b :=
    Ioo_subset_Ioo_right ((min_le_right _ _).trans (min_le_left _ _))
  have hlog (ε : ℝ) (hε : ε ∈ Ioo 0 E) : 1 ≤ |Real.log ε| := by
    have H := Real.log_lt_log hε.1 (hε.2.trans hEexp)
    rw [Real.log_exp] at H
    linarith only [H,neg_le_abs (Real.log ε)]
  have hDispl (ε : ℝ) (hε : ε ∈ Ioo 0 E) (t : ℝ) (ht : t ∈ Icc 0 T) (s : ℝ) :
      ‖γ ε s t-γ₀ s t‖ ≤ C/|Real.log ε| := by
    have H := (hγ ε (hE₃' hε)).2.2 0 (Nat.zero_le _) t ht s
    rw [iteratedDeriv_zero] at H
    have H' := (hConstruction.stage ε (hE₀' hε)).curve_le t ht s
    have hlog' : 0 ≤ |Real.log ε|⁻¹ := by positivity
    have hC₀ : 0 ≤ max C₀ 0 := le_max_right _ _
    have hεLog := (hb' (hbE hε)).1
    calc
      _ ≤ ‖γ ε s t-(D ε).Γ s t‖ + ‖(D ε).Γ s t-γ₀ s t‖ := by
        simpa only [dist_eq_norm] using dist_triangle (γ ε s t) ((D ε).Γ s t) (γ₀ s t)
      _ ≤ C₀*ε^2+B/|Real.log ε| := add_le_add H H'.1
      _ ≤ max C₀ 0*|Real.log ε|⁻¹ + max B 0/|Real.log ε| :=
        add_le_add ((mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)).trans
          (mul_le_mul_of_nonneg_left hεLog hC₀)) (div_le_div_of_nonneg_right (le_max_left _ _) (abs_nonneg _))
      _ ≤ _ := by
        rw [div_eq_mul_inv,div_eq_mul_inv,← add_mul,add_comm]
        exact mul_le_mul_of_nonneg_right hC' hlog'
  refine ⟨C,E,F,hC,hE,hEexp,?_,?_⟩
  · refine ⟨fun ε hε ↦ (hη ε (hE₃₂ (hE₃' hε))).2.1,fun ε hε ↦ (hγ ε (hE₃' hε)).1,
      fun ε hε ↦ (hFrame ε (hE₄' hε)).1,fun ε hε ↦ (hConstruction.stage ε (hE₀' hε)).phase.2,
      ?_,?_,fun ε hε ↦ (hFrame ε (hE₄' hε)).2,hCore,?_⟩
    · intro ε hε t ht
      ext x
      have hz := (hγ ε (hE₃' hε)).2.1 t ht
      change (infDist x (range (γ₀ · t)) < ρ₀/2 ∧
        (D ε).U x t + η ε x t = 0) ↔ x ∈ range (γ ε · t)
      constructor
      · intro H
        have H' : x ∈ {x | (D ε).U x t + η ε x t = 0} := H.2
        rwa [hz] at H'
      · rintro ⟨s,rfl⟩
        have hi := infDist_le_dist_of_mem (x := γ ε s t) (mem_range_self (f := (γ₀ · t)) s)
        rw [dist_eq_norm] at hi
        exact ⟨hi.trans_lt ((hDispl ε hε t ht s).trans_lt (hb' (hbE hε)).2),
          (hγ₃ ε (hE₃' hε)).2.1 t ht s⟩
    · intro ε hε t ht
      apply hausdorffDist_le_of_mem_dist (show 0 ≤ C / |Real.log ε| by positivity)
      · rintro _ ⟨s,rfl⟩
        exact ⟨γ₀ s t,mem_range_self s,by rw [dist_eq_norm]; exact hDispl ε hε t ht s⟩
      · rintro _ ⟨s,rfl⟩
        exact ⟨γ ε s t,mem_range_self s,by rw [dist_comm,dist_eq_norm]; exact hDispl ε hε t ht s⟩
    · intro K hK hK₀ ϑ hϑ
      exact current_limit hγ₀ hE₃.1 hConstruction₃ (fun ε hε ↦
        ⟨(hη₃ ε hε).1,fun j hj ↦ (hη₃ ε hε).2 j (by omega)⟩) hK hK₀ hϑ
  · let Q := √((q+1)*L) * max C₀ 0
    let Cq := 1+Q+max B 0
    have hQ : 0 ≤ Q := by dsimp [Q]; positivity
    have hCq : 0 < Cq := by dsimp [Cq]; positivity
    refine ⟨δ,Cq,(P:ℝ),γ₁,a,hδ,hδρ,hCq,Nat.cast_nonneg _,fun ε hε ↦ ?_⟩
    obtain ⟨hLaw,hΓ⟩ := hRefined ε (hE₀' hε)
    refine ⟨hLaw,fun t ht ↦ ?_⟩
    have H := zero_graph_sobolev (A := max C₀ 0 * ε^2) hγ₀.length_pos hq
      (Zeros.slice_smooth (hγ ε (hE₃' hε)).1.smooth ht)
      (Zeros.slice_smooth (hConstruction.stage ε (hE₀' hε)).embedded.smooth ht)
      (Zeros.slice_smooth hLaw.constant_speed.embedded.smooth ht)
      (fun k hk s ↦ ((hγ ε (hE₃' hε)).2.2 k (hk.trans hqp) t ht s).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))) (hΓ t ht)
    refine H.trans ?_
    have hε₁ : ε ≤ 1 := (hE₃₂ (hE₃' hε)).2.le.trans (min_le_right _ _)
    have hεsq : ε^2 ≤ ε := by nlinarith only [mul_le_mul_of_nonneg_left hε₁ hε.1.le]
    have hlogP : 1 ≤ |Real.log ε|^P := one_le_pow₀ (hlog ε hε)
    rw [Real.rpow_natCast]
    calc
      _ = Q*ε^2+B*ε*|Real.log ε|^P := by dsimp [Q]; ring
      _ ≤ Q*(ε*|Real.log ε|^P) + max B 0*(ε*|Real.log ε|^P) := by
        rw [mul_assoc B]
        exact add_le_add (mul_le_mul_of_nonneg_left (hεsq.trans
          (le_mul_of_one_le_right hε.1.le hlogP)) hQ)
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (mul_nonneg hε.1.le (pow_nonneg (abs_nonneg _) _)))
      _ ≤ Cq*ε*|Real.log ε|^P := by
        rw [← add_mul,mul_assoc Cq]
        exact mul_le_mul_of_nonneg_right (by dsimp [Cq]; linarith) (mul_nonneg hε.1.le (pow_nonneg (abs_nonneg _) _))

end GPFilament
