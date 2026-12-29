/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Conclusion.ZerosPerturbation
public import GPFilament.Conclusion.ZeroFamily

@[expose] public noncomputable section

open Set Metric Function Filter
open scoped ContDiff InnerProductSpace Matrix Real Topology

namespace GPFilament

open Zeros

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-- F6 and F12: a small perturbation of the terminal approximation vanishes exactly on one closed curve, which is close to the centre. -/
theorem zero_curve {L T : ℝ} {γ₀ : ℝ → ℝ → ℝ³} (hγ₀ : IsAdmissibleFlow L T γ₀) {w : ℝ → ℝ} (hw : IsVortexProfile w) {p N : ℕ} (hp : 1 ≤ p) (hN : p + 1 ≤ N)
    {M B ε₀ : ℝ} {P : ℕ} {D : ℝ → TerminalStage} (hε₀ : 0 < ε₀) (h : IsConstruction L T γ₀ w N M B P ε₀ D) : ∃ C : ℝ, ∃ ε₁ ∈ Ioc 0 ε₀, ∀ ε ∈ Ioo 0 ε₁,
      ∀ η : ℝ³ → ℝ → ℂ, ContDiffOn ℝ ∞ (Function.uncurry η) (univ ×ˢ Icc 0 T) → (∀ j ≤ p + 1, ∀ t ∈ Icc 0 T, ∀ x, ‖iteratedFDeriv ℝ j (η · t) x‖ ≤ ε ^ (p + 2)) →
      ∃ γ : ℝ → ℝ → ℝ³, IsEmbeddedFamily L T γ ∧ (∀ t ∈ Icc 0 T, {x | (D ε).U x t + η x t = 0} = range (γ · t)) ∧
        ∀ k ≤ p, ∀ t ∈ Icc 0 T, ∀ s, ‖iteratedDeriv k (fun s ↦ γ s t - (D ε).Γ s t) s‖ ≤ C * ε ^ 2 := by
  obtain ⟨A,r,hr,hr₁,hAr⟩ := vortex_equiv hw
  obtain ⟨d,hd,hEmbedded⟩ := graph_embedded hγ₀
  obtain ⟨c,hc,Cζ,hFamily⟩ := zero_family (P := ℝ) A hr B p
  let B₀ := max B 0
  have hB₀ : 0 ≤ B₀ := le_max_right _ _
  obtain ⟨E,hE,hPert⟩ := perturbation_jets B₀ hB₀ (p+1)
  let Q := max Cζ 0 * E
  let C := 2*(2:ℝ)^p*Q*B₀
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hAi : 0 < ‖(A.symm : ℂ →L[ℝ] ℝ²)‖ := by
    apply norm_pos_iff.mpr
    intro he
    have H := congrArg (fun L : ℂ →L[ℝ] ℝ² ↦ L 1) he
    change A.symm 1 = 0 at H
    exact one_ne_zero (A.symm.injective (H.trans A.symm.map_zero.symm))
  let a := (8*‖(A.symm : ℂ →L[ℝ] ℝ²)‖)⁻¹
  have ha : 0 < a := by dsimp [a]; positivity
  have hcore := h.core 1 zero_lt_one a ha
  obtain ⟨b,hb,hmod⟩ := h.modulus r hr
  have hlog := ExactBounds.small_log B P
  have hlog' : ∀ᶠ ε in 𝓝[>] (0:ℝ), B/|Real.log ε| ≤ d/2 := by
    filter_upwards [Real.tendsto_log_nhdsGT_zero.eventually (eventually_le_atBot (-(1+2*|B|/d)))]
      with ε hε
    have H : 1+2*|B|/d ≤ |Real.log ε| := by
      simpa only [neg_neg] using (neg_le_neg hε).trans (neg_le_abs (Real.log ε))
    have hpos : 0 < |Real.log ε| := (by positivity : 0 < 1+2*|B|/d).trans_le H
    apply (div_le_iff₀ hpos).mpr
    have H' := mul_le_mul_of_nonneg_left H (show 0 ≤ d/2 by positivity)
    have H'' : (d/2)*(1+2*|B|/d) = d/2+|B| := by field_simp
    rw [H''] at H'
    linarith [le_abs_self B]
  obtain ⟨u,hu,hu'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (hcore.and (hmod.and (hlog.and hlog')))
  let δ := min 1 (min b (min (c/(1+E)) (d/(2*(1+C)))))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  let ε₁ := min ε₀ (min u δ)
  refine ⟨C,ε₁,⟨lt_min hε₀ (lt_min hu hδ),min_le_left _ _⟩,?_⟩
  intro ε hε η hη hηj
  have hpos : 0 < ε := hε.1
  have hε₀' : ε ∈ Ioo 0 ε₀ := ⟨hpos,hε.2.trans_le (min_le_left _ _)⟩
  have huε : ε ∈ Ioo 0 u := ⟨hpos,hε.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))⟩
  have hδε : ε < δ := hε.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hε₁' : ε ≤ 1 := hδε.le.trans (min_le_left _ _)
  have hεb : ε < b := hδε.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hεc : ε*(1+E) ≤ c := (le_div_iff₀ (by positivity)).mp
    (hδε.le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have hεd : ε*(2*(1+C)) ≤ d := (le_div_iff₀ (by positivity)).mp
    (hδε.le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
  obtain ⟨hCore,hMod,hLog,hLog'⟩ := hu' huε
  let S := D ε
  let ν := ε⁻¹
  let ρ := E*ε^(p+2)
  have hν : 1 ≤ ν := (one_le_inv₀ hpos).mpr hε₁'
  have hρ : 0 ≤ ρ := by dsimp [ρ]; positivity
  have hpow (j : ℕ) (hj : j ≤ p+2) :
      ε^(p+2)*ν^j = ε^(p+2-j) := by
    dsimp [ν]
    rw [inv_pow,pow_sub₀ _ hpos.ne' hj]
  have hρν : ρ*ν ≤ c := by
    dsimp [ρ]
    rw [mul_assoc,← pow_one ν,hpow 1 (by omega)]
    have H := pow_le_pow_of_le_one hpos.le hε₁' (show 1 ≤ p+2-1 by omega)
    rw [pow_one] at H
    exact (mul_le_mul_of_nonneg_left H (by linarith)).trans (by nlinarith only [hεc,hpos.le])
  have hεsmall : ε^(p+2) < b := by
    have H := pow_le_pow_of_le_one hpos.le hε₁' (show 1 ≤ p+2 by omega)
    exact H.trans_lt (by rwa [pow_one])
  have hCε : C*ε^2 ≤ d/2 := by
    have hsq : ε^2 ≤ ε := by nlinarith only [mul_le_mul_of_nonneg_left hε₁' hpos.le]
    nlinarith only [hεd,mul_le_mul_of_nonneg_left hsq hC,hpos.le]
  have hStage := h.stage ε hε₀'
  have hT := hγ₀.time_pos
  let H := S.profile ε
  let e := perturbation S ε η
  have hH : ContDiffOn ℝ ∞ (fun z : (ℝ × ℝ) × ℝ² ↦ H z.1.1 z.1.2 z.2)
      ((univ ×ˢ Icc 0 T) ×ˢ ball 0 r) :=
    (profile_smooth hStage.bounded.1 hStage.embedded.smooth hStage.frame.smooth.1 hStage.frame.smooth.2
      hStage.phase.1).mono (prod_mono_right (subset_univ _))
  have he : ContDiffOn ℝ ∞ (fun z : (ℝ × ℝ) × ℝ² ↦ e z.1.1 z.1.2 z.2)
      ((univ ×ˢ Icc 0 T) ×ˢ ball 0 r) :=
    (perturbation_smooth hη hStage.embedded.smooth hStage.frame.smooth.1 hStage.frame.smooth.2
      hStage.phase.1).mono (prod_mono_right (subset_univ _))
  have hCent (s t : ℝ) (ht : t ∈ Icc 0 T) :
      H s t 0 = 0 ∧ ∀ y ∈ ball (0:ℝ²) r,
        ‖fderiv ℝ (H s t) y - A‖ ≤ (4*‖(A.symm : ℂ →L[ℝ] ℝ²)‖)⁻¹ := by
    refine ⟨?_,fun y hy ↦ ?_⟩
    · have hzero : S.U (S.Γ s t) t = 0 := hStage.centred t ht s
      simp [H,TerminalStage.profile,tubePoint,hzero]
    · have hY := mem_ball_zero_iff.mp hy
      have h := hCore t ht s y (hY.le.trans hr₁)
      have hd' : ‖fderiv ℝ (H s t) y - fderiv ℝ (vortex w) y‖ ≤ a := by
        linarith [norm_nonneg (H s t y - vortex w y)]
      calc
        _ ≤ ‖fderiv ℝ (H s t) y - fderiv ℝ (vortex w) y‖ +
            ‖fderiv ℝ (vortex w) y - A‖ := by
          simpa only [dist_eq_norm] using dist_triangle (fderiv ℝ (H s t) y)
            (fderiv ℝ (vortex w) y) (A : ℝ² →L[ℝ] ℂ)
        _ ≤ a+a := add_le_add hd' (hAr y hy)
        _ = _ := by dsimp [a]; field_simp [hAi.ne']; ring
  have hJets (j : ℕ) (hj : j ≤ p+1) (s t : ℝ) (ht : t ∈ Icc 0 T) (y : ℝ²) (hy : y ∈ ball 0 r) :
      ‖iteratedFDeriv ℝ j (fun z : ℝ × ℝ² ↦ H z.1 t z.2) (s,y)‖ ≤ B ∧
        ‖iteratedFDeriv ℝ j (fun z : ℝ × ℝ² ↦ e z.1 t z.2) (s,y)‖ ≤ ρ*ν^j := by
    have hy' := (mem_ball_zero_iff.mp hy).trans_le hr₁
    refine ⟨hStage.profile_le j (hj.trans hN) t ht s y hy',?_⟩
    exact hPert hpos.le hε₁' (by positivity) hν
      (slice_smooth hStage.embedded.smooth ht) (slice_smooth hStage.frame.smooth.1 ht)
      (slice_smooth hStage.frame.smooth.2 ht) (slice_smooth hStage.phase.1 ht) (spatial_slice hη ht)
      (fun l hl u ↦ by
        obtain ⟨h₁,h₂,h₃⟩ := hStage.jets_le l (hl.trans hN) t ht u
        exact ⟨h₁.trans (le_max_left _ _),h₂.trans (le_max_left _ _),h₃.trans (le_max_left _ _)⟩)
      (fun l hl hl' u ↦ (hStage.phase_le l (hl.trans hN) hl' t ht u).trans hLog)
      (fun l hl x ↦ hηj l hl t ht x) j hj s y hy'.le
  obtain ⟨ζ,hζ,hζSpec⟩ := hFamily (convex_Icc 0 T) (uniqueDiffOn_Icc hT)
    hρ hν hρν hH he hCent hJets
  let γ (s t : ℝ) := tubePoint (S.Γ · t) (S.e₁ · t) (S.e₂ · t) s (ε • ζ s t)
  have hγ : ContDiffOn ℝ ∞ (uncurry γ) (univ ×ˢ Icc 0 T) := by
    have hc (i : Fin 2) : ContDiffOn ℝ ∞ (fun z : ℝ × ℝ ↦ (ε • ζ z.1 z.2) i)
        (univ ×ˢ Icc 0 T) :=
      (EuclideanSpace.proj i : ℝ² →L[ℝ] ℝ).contDiff.comp_contDiffOn
        (show ContDiffOn ℝ ∞ (fun z : ℝ × ℝ ↦ ε • ζ z.1 z.2)
          (univ ×ˢ Icc 0 T) from hζ.const_smul ε)
    exact (hStage.embedded.smooth.add ((hc 0).smul hStage.frame.smooth.1)).add
      ((hc 1).smul hStage.frame.smooth.2)
  have hperiod (t : ℝ) (ht : t ∈ Icc 0 T) (s : ℝ) (y : ℝ²) :
      H (s+L) t y = H s t y ∧ e (s+L) t y = e s t y := by
    have hΓ : S.Γ (s+L) t = S.Γ s t := hStage.embedded.periodic t ht s
    have he₁ : S.e₁ (s+L) t = S.e₁ s t := (hStage.frame.periodic t ht).1 s
    have he₂ : S.e₂ (s+L) t = S.e₂ s t := (hStage.frame.periodic t ht).2 s
    have hβ : S.β (s+L) t = S.β s t := hStage.phase.2 t ht s
    simp [H,e,TerminalStage.profile,perturbation,tubePoint,hΓ,he₁,he₂,hβ]
  have hζp (t : ℝ) (ht : t ∈ Icc 0 T) : Periodic (ζ · t) L := by
    intro s
    have hz := (hζSpec (s+L) t ht).1
    have H := ((hζSpec (s+L) t ht).2.1 (ζ (s+L) t) hz).mpr rfl
    rw [(hperiod t ht s (ζ (s+L) t)).1,(hperiod t ht s (ζ (s+L) t)).2] at H
    exact ((hζSpec s t ht).2.1 _ hz).mp H
  have hγp (t : ℝ) (ht : t ∈ Icc 0 T) : Periodic (γ · t) L := by
    intro s
    have hΓ : S.Γ (s+L) t = S.Γ s t := hStage.embedded.periodic t ht s
    have he₁ : S.e₁ (s+L) t = S.e₁ s t := (hStage.frame.periodic t ht).1 s
    have he₂ : S.e₂ (s+L) t = S.e₂ s t := (hStage.frame.periodic t ht).2 s
    have hZ : ζ (s+L) t = ζ s t := hζp t ht s
    simp [γ,tubePoint,hΓ,he₁,he₂,hZ]
  have hζB (t : ℝ) (ht : t ∈ Icc 0 T) (j : ℕ) (hj : j ≤ p) (s : ℝ) :
      ‖iteratedDeriv j (ζ · t) s‖ ≤ Q*ε^2 := by
    refine ((hζSpec s t ht).2.2 j hj).trans ?_
    calc
      _ ≤ max Cζ 0 * ρ * ν^j :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hρ) (by positivity)
      _ = Q * ε^(p+2-j) := by
        dsimp [Q,ρ]
        rw [mul_assoc, mul_assoc,hpow j (by omega),← mul_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hpos.le hε₁'
        (show 2 ≤ p+2-j by omega)) hQ
  have hDisp (j : ℕ) (hj : j ≤ p) (t : ℝ) (ht : t ∈ Icc 0 T) (s : ℝ) :
      ‖iteratedDeriv j (fun s ↦ γ s t - S.Γ s t) s‖ ≤ C*ε^2 := by
    have H := displacement_jets (f := (S.Γ · t)) hpos.le (show 0 ≤ Q*ε^2 by positivity) hB₀
      (slice_smooth hζ ht) (slice_smooth hStage.frame.smooth.1 ht) (slice_smooth hStage.frame.smooth.2 ht)
      (hζB t ht) (fun j hj u ↦
        ⟨((hStage.jets_le j (by omega) t ht u).2.1.trans (le_max_left _ _)),
          ((hStage.jets_le j (by omega) t ht u).2.2.trans (le_max_left _ _))⟩) hj s
    refine H.trans ?_
    have heq : ε*(2*(2:ℝ)^p*(Q*ε^2)*B₀) = ε*(C*ε^2) := by dsimp [C]; ring
    rw [heq]
    exact mul_le_of_le_one_left (by positivity) hε₁'
  have hEmb := hEmbedded hγ hγp (fun t ht s ↦ by
    have H := hDisp 1 hp t ht s
    rw [iteratedDeriv_one] at H
    change ‖deriv ((γ · t) - (S.Γ · t)) s‖ ≤ C*ε^2 at H
    have hc : ContDiff ℝ ∞ (S.Γ · t) := slice_smooth hStage.embedded.smooth ht
    rw [deriv_sub ((slice_smooth hγ ht).differentiable (by simp) s)
      (hc.differentiable (by simp) s)] at H
    have hΓ := (hStage.curve_le t ht s).2.trans hLog'
    have Htri := dist_triangle (deriv (γ · t) s) (deriv (S.Γ · t) s) (deriv (γ₀ · t) s)
    simp only [dist_eq_norm] at Htri
    exact Htri.trans
      ((add_le_add (H.trans hCε) hΓ).trans_eq (by ring)))
  have hiff (s t : ℝ) (y : ℝ²) :
      H s t y + e s t y = 0 ↔
        S.U (tubePoint (S.Γ · t) (S.e₁ · t) (S.e₂ · t) s (ε • y)) t +
        η (tubePoint (S.Γ · t) (S.e₁ · t) (S.e₂ · t) s (ε • y)) t = 0 := by
    change phaseFactor (S.β s t) * _ + phaseFactor (S.β s t) * _ = 0 ↔ _
    rw [← mul_add,mul_eq_zero]
    exact or_iff_right (Complex.exp_ne_zero _)
  refine ⟨γ,hEmb,?_,hDisp⟩
  intro t ht
  ext x
  constructor
  · intro hx
    change S.U x t+η x t = 0 at hx
    have hηx : ‖η x t‖ ≤ ε^(p+2) := by simpa only [norm_iteratedFDeriv_zero] using
      (hηj 0 (Nat.zero_le _) t ht x)
    have hx' : infDist x (range (S.Γ · t)) < ε*r := by
      by_contra ht'
      have H := hMod t ht x (le_of_not_gt ht')
      rw [eq_neg_of_add_eq_zero_left hx,norm_neg] at H
      exact (not_lt_of_ge (H.trans hηx)) hεsmall
    obtain ⟨s,y,hy,hs⟩ := normal_representation hγ₀.length_pos hStage.embedded hStage.frame ht x hpos hx'
    have hz := ((hζSpec s t ht).2.1 y hy).mp ((hiff s t y).mpr (by rw [← hs]; exact hx))
    exact ⟨s,by rw [hs,hz]⟩
  · rintro ⟨s,rfl⟩
    exact (hiff s t (ζ s t)).mp (((hζSpec s t ht).2.1 _ (hζSpec s t ht).1).mpr rfl)

end GPFilament
