/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.TubeCutoffGeometry
public import GPFilament.Approximation.TubeCutoffJets
public import GPFilament.Approximation.TransferSymbolInverse

/-! # A smooth cutoff around a family of curves -/

@[expose] public noncomputable section

open Set Metric Function Filter
open scoped ContDiff Topology InnerProductSpace

namespace GPFilament

open TubeCutoff TransferSymbol

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "Fiber" => ℝ × ℝ²

private def profile (ρ a : ℝ) : ℝ :=
  Real.smoothTransition ((225 - 256 * (a / ρ) ^ 2) / 29)

private theorem profile_zero {ρ a : ℝ} (hρ : 0 < ρ) (ha : 15/16 * ρ ≤ a) : profile ρ a = 0 := by
  apply Real.smoothTransition.zero_of_nonpos
  have H := (le_div_iff₀ hρ).mpr ha
  have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 15/16) H 2
  linarith

private theorem profile_one {ρ a : ℝ} (hρ : 0 < ρ) (ha₀ : 0 ≤ a) (ha : a ≤ 7/8 * ρ) : profile ρ a = 1 := by
  apply Real.smoothTransition.one_of_one_le
  have H := (div_le_iff₀ hρ).mpr ha
  have hh := pow_le_pow_left₀ (div_nonneg ha₀ hρ.le) H 2
  linarith

set_option maxHeartbeats 600000 in
/-- A7: a cutoff around a family of curves, as a smooth function of the point and the parameters. In the tube it is the cutoff of radius `ρ` in the normal plane. Each derivative
costs a factor `1/ρ`; with `ρ` of the size `ε` it is a cutoff at the core, with a fixed `ρ` a cutoff in space. -/
theorem tube_cutoff {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {L m : ℝ} (hL : 0 < L) (hm : 0 < m) (M : ℕ → ℝ) :
    ∃ d > 0, ∀ k : ℕ, ∃ C : ℝ, ∀ {ρ : ℝ} {K : Set P} {lam : P → ℝ} {γ e₁ e₂ : ℝ → P → ℝ³}, 0 < ρ → ρ ≤ d → Convex ℝ K → UniqueDiffOn ℝ K →
      IsTubeFamily L (k + 3) M m K lam γ e₁ e₂ → ∃ ζ : ℝ³ → P → ℝ, ContDiffOn ℝ ∞ (uncurry ζ) (univ ×ˢ K) ∧
        (∀ v ∈ K, ∀ s, ∀ z : ℝ², ‖z‖ < d → ζ (tubePoint (γ · v) (e₁ · v) (e₂ · v) s z) v = matchingCutoff ρ z) ∧
        (∀ v ∈ K, ∀ x, ζ x v ∈ Icc (0 : ℝ) 1 ∧ ((∀ s, ρ ≤ ‖x - γ s v‖) → ζ x v = 0) ∧ ∀ s, ‖x - γ s v‖ ≤ 7 / 8 * ρ → ζ x v = 1) ∧
        ∀ n ≤ k, ∀ x, ∀ v ∈ K, ‖iteratedFDerivWithin ℝ n (uncurry ζ) (univ ×ˢ K) (x, v)‖ ≤ C * (ρ ^ n)⁻¹ := by
  obtain ⟨r,hr,hRadius⟩ := uniform_radius (P := P) hL hm M
  obtain ⟨R,hR,hR₁,D,hInv⟩ := tube_deriv_invertible (P := P) hL hm M
  let d := min r R
  have hd : 0 < d := lt_min hr hR
  have hd₁ : d ≤ 1 := (min_le_right r R).trans hR₁
  refine ⟨d,hd,fun k ↦ ?_⟩
  obtain ⟨B,hB,hForward⟩ := tubeMap_jet (P := P) (k+3) M hd₁
  obtain ⟨A,hA,hInverse⟩ := local_inverse_jet (P := P) (H := Fiber) (X := ℝ³) (k+2) (D := D) hB
  obtain ⟨Bζ,hBζ,hCut⟩ := cutoff_bound k
  let C := (Nat.factorial k : ℝ) * Bζ * A^k
  have hC : 0 ≤ C := mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hBζ) (pow_nonneg (zero_le_one.trans hA) _)
  refine ⟨C,?_⟩
  intro ρ K lam γ e₁ e₂ hρ hρd hK hKu hF
  let S : Set (ℝ³ × P) := univ ×ˢ K
  let U := tubeDomain d
  let G := tubeMap γ e₁ e₂
  let distAxis (x : ℝ³) (v : P) := infDist x (range (γ · v))
  let ζ (x : ℝ³) (v : P) := profile ρ (distAxis x v)
  have hc : ∀ v ∈ K, IsTubeRadius L (γ · v) d :=
    fun v hv ↦ hRadius (N := k+3) (by omega) hKu hF v hv d ⟨hd,min_le_left _ _⟩
  have hchart (v : P) (hv : v ∈ K) (s : ℝ) (z : ℝ²) (hz : ‖z‖ < d) :
      ζ (tubePoint (γ · v) (e₁ · v) (e₂ · v) s z) v = matchingCutoff ρ z := by
    change profile ρ (infDist (tubePoint (γ · v) (e₁ · v) (e₂ · v) s z) (range (γ · v))) = _
    rw [chart_distance hL (hF.framed v hv) (hF.periodic v hv) (hc v hv) s hz]
    rfl
  have hvalue (v : P) (_ : v ∈ K) (x : ℝ³) :
      ζ x v ∈ Icc (0:ℝ) 1 ∧ ((∀ s, ρ ≤ ‖x - γ s v‖) → ζ x v = 0) ∧
        ∀ s, ‖x - γ s v‖ ≤ 7/8*ρ → ζ x v = 1 := by
    refine ⟨⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩,fun h ↦ ?_,fun s hs ↦ ?_⟩
    · have hdist : ρ ≤ distAxis x v := (le_infDist (range_nonempty _)).mpr (by
        rintro _ ⟨s,rfl⟩
        simpa only [dist_eq_norm] using h s)
      exact profile_zero hρ (by linarith)
    · apply profile_one hρ infDist_nonneg
      exact (infDist_le_dist_of_mem (mem_range_self s)).trans (by simpa only [dist_eq_norm] using hs)
  have hG := hForward hKu hF
  have hGI := shrink_inverse (min_le_right r R) (hInv (N := k+3) (by omega) hKu hF)
  have hU : IsOpen U := isOpen_univ.prod isOpen_ball
  have hUC : Convex ℝ U := convex_univ.prod (convex_ball _ _)
  have hS : UniqueDiffOn ℝ S := uniqueDiffOn_univ.prod hKu
  have hρ₁ : ρ ≤ 1 := hρd.trans hd₁
  have hlocal (p : ℝ³ × P) (hp : p ∈ S) :
      ContDiffWithinAt ℝ ∞ (uncurry ζ) S p ∧
        ∀ n ≤ k, ‖iteratedFDerivWithin ℝ n (uncurry ζ) S p‖ ≤ C * (ρ ^ n)⁻¹ := by
    have hset (V : Set (ℝ³ × P)) (hV : IsOpen V) (hpV : p ∈ V) : V ∩ S =ᶠ[𝓝 p] S := by
      filter_upwards [hV.mem_nhds hpV] with q hq
      exact ⟨fun h ↦ h.2,fun h ↦ ⟨hq,h⟩⟩
    by_cases hnear : distAxis p.1 p.2 < d
    · obtain ⟨a,ha,hea⟩ := (tubePoint_bijOn (hF.framed p.2 hp.2) hL (hF.periodic p.2 hp.2).1
        (hc p.2 hp.2)).surjOn hnear
      have haU : a ∈ U := ⟨mem_univ _,ha.2⟩
      have hforward : forward G (a,p.2) = p := Prod.ext hea rfl
      obtain ⟨V,hV,hpV,I,_,hIV,hI,hEq,hIJ⟩ := hInverse hU hUC hK hKu haU hp.2 hG hGI
      rw [hforward] at hpV
      let S' := V ∩ S
      have hp' : p ∈ S' := ⟨hpV,hp⟩
      let Lz : Fiber × P →L[ℝ] ℝ² :=
        (ContinuousLinearMap.snd ℝ ℝ ℝ²).comp (ContinuousLinearMap.fst ℝ Fiber P)
      let Z := Lz ∘ I
      have hZ : ContDiffOn ℝ ∞ Z S' := Lz.contDiff.comp_contDiffOn hI
      have hLz : ‖Lz‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w ↦ by
        change ‖w.1.2‖ ≤ 1 * ‖w‖
        simpa only [one_mul] using (norm_snd_le w.1).trans (norm_fst_le w)
      have hS' : UniqueDiffOn ℝ S' := by rw [show S' = S ∩ V from inter_comm ..]; exact hS.inter hV
      have hmatch : EqOn (uncurry ζ) (matchingCutoff ρ ∘ Z) S' := by
        intro q hq
        have hqI := hIV hq
        have h := hEq q hq
        have heV : (I q).2 = q.2 := congrArg Prod.snd h
        have heX : tubePoint (γ · (I q).2) (e₁ · (I q).2) (e₂ · (I q).2) (I q).1.1 (I q).1.2 = q.1 :=
          congrArg Prod.fst h
        change ζ q.1 q.2 = matchingCutoff ρ (I q).1.2
        rw [← heV,← heX]
        exact hchart _ hqI.2 _ _ (mem_ball_zero_iff.mp hqI.1.2)
      have hcomp := (Matching.cutoff_smooth ρ).comp_contDiffOn hZ
      refine ⟨((hcomp.congr hmatch) p hp').congr_set (hset V hV hpV),fun n hn ↦ ?_⟩
      have hZJ (i : ℕ) (hi : 1 ≤ i) (hin : i ≤ n) : ‖iteratedFDerivWithin ℝ i Z S' p‖ ≤ A^i :=
        calc
          _ ≤ ‖Lz‖ * ‖iteratedFDerivWithin ℝ i I S' p‖ :=
            Lz.norm_iteratedFDerivWithin_comp_left (hI p hp') hS' hp' (by simp)
          _ ≤ 1 * A := mul_le_mul hLz (hIJ i hi (by omega) p hp') (norm_nonneg _) zero_le_one
          _ ≤ _ := by simpa only [one_mul,pow_one] using pow_le_pow_right₀ hA hi
      have houter (i : ℕ) (hi : i ≤ n) :
          ‖iteratedFDerivWithin ℝ i (matchingCutoff ρ) univ (Z p)‖ ≤ Bζ * (ρ^n)⁻¹ := by
        rw [iteratedFDerivWithin_univ]
        exact (hCut hρ i (hi.trans hn) _).trans
          (mul_le_mul_of_nonneg_left (inv_anti₀ (pow_pos hρ _) (pow_le_pow_of_le_one hρ.le hρ₁ hi)) hBζ)
      have hcJ := norm_iteratedFDerivWithin_comp_le (Matching.cutoff_smooth ρ).contDiffOn hZ
        (by simp : (n : ℕ∞ω) ≤ ∞) uniqueDiffOn_univ hS' (mapsTo_univ _ _) hp' houter hZJ
      rw [← iteratedFDerivWithin_congr_set (hset V hV hpV) n, iteratedFDerivWithin_congr hmatch hp' n]
      refine hcJ.trans ?_
      calc
        _ = ((Nat.factorial n : ℝ) * Bζ * A^n) * (ρ^n)⁻¹ := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (mul_le_mul (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.factorial_le hn) hBζ)
            (pow_le_pow_right₀ hA hn) (pow_nonneg (zero_le_one.trans hA) _) (by positivity))
          (inv_nonneg.mpr (pow_nonneg hρ.le _))
    · let a := 15/16*ρ
      have hlt : a < d := (by dsimp only [a]; linarith : a < ρ).trans_le hρd
      obtain ⟨V,hV,hpV,hsep⟩ := separated_neighborhood hL hF.curve.smooth (fun v hv ↦ (hF.periodic v hv).1)
        (p := p) hp.2 (a := a) (fun s ↦ hlt.trans_le ((le_of_not_gt hnear).trans
          (by simpa only [dist_eq_norm] using infDist_le_dist_of_mem (x := p.1) (mem_range_self (f := (γ · p.2)) s))))
      have hp' : p ∈ V ∩ S := ⟨hpV,hp⟩
      have he : EqOn (uncurry ζ) (fun _ ↦ (0:ℝ)) (V ∩ S) := by
        intro q hq
        apply profile_zero hρ
        apply (le_infDist (range_nonempty _)).mpr
        rintro _ ⟨s,rfl⟩
        exact (hsep q ⟨hq.2,hq.1⟩ s).le.trans_eq (dist_eq_norm _ _).symm
      refine ⟨((contDiffOn_const.congr he) p hp').congr_set (hset V hV hpV),fun n _ ↦ ?_⟩
      rw [← iteratedFDerivWithin_congr_set (hset V hV hpV) n, iteratedFDerivWithin_congr he hp' n]
      simp [mul_nonneg hC (inv_nonneg.mpr (pow_nonneg hρ.le n))]
  exact ⟨ζ,fun p hp ↦ (hlocal p hp).1,hchart,hvalue,fun n hn x v hv ↦ (hlocal (x,v) ⟨mem_univ _,hv⟩).2 n hn⟩

end GPFilament

end
