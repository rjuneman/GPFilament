/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Curve.ChartCoefficients
public import GPFilament.Curve.Evolution
public import GPFilament.Curve.LinearInverseSystem
public import GPFilament.Curve.LinearInverseReturn
public import GPFilament.Approximation.MotionLinearEnergy
public import GPFilament.Approximation.MotionLinearFourier

/-! # The spatial estimate for the linearised curve equation -/

@[expose] public noncomputable section

open Set
open scoped ContDiff

namespace GPFilament

open CurveMap LinearInverse MotionLinear TimeScaled

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℂ³" => EuclideanSpace ℂ (Fin 3)
local notation "Mat" => OpMatrix ℂ³

set_option maxHeartbeats 1500000 in
/-- A4, first part: the estimate for the linearised curve equation at a fixed base, uniformly in time and with the loss of finitely many derivatives in space. Each
derivative in time of the forcing may cost a factor `μ`; the solution and its first derivative in time cost nothing. -/
theorem linear_curve_spatial {L T R ρ ρ₁ 𝔞 c₀ : ℝ} [Fact (0 < L)] (hT : 0 < T) {U : Set C(AddCircle L, StateJet × BackgroundJet)}
    {𝔾 : C(AddCircle L, StateJet × BackgroundJet) → C(AddCircle L, ℝ² × ℝ)} (h𝔾 : IsFieldMap L R ρ ρ₁ U 𝔾) {b : ℝ → Background}
    (hb : ∀ δ ∈ Icc (0 : ℝ) 1, ∀ 𝔠, |𝔠| ≤ c₀ → IsBackgroundPath L T R 𝔞 δ 𝔠 b) :
    ∃ r > 0, ∃ δ₀ > 0, ∀ m : ℕ, ∃ m' n : ℕ, ∀ N : ℝ, ∃ C : ℝ, ∀ {δ 𝔠 r' μ A : ℝ} {D : graphSpace L T → graphSpace L T → graphSpace L T × initialSpace L},
      r' ≤ r → 0 < δ → δ ≤ δ₀ → |𝔠| ≤ c₀ → 1 ≤ μ → IsCurveDerivative hT 𝔾 δ 𝔠 r' b D → ∀ z w, graphSeminorm Fact.out hT 0 z ≤ r' → graphSeminorm Fact.out hT n z ≤ N →
      circleNorm L m' ((D z w).2 : ℝ → StateValue) ≤ A →
      (∀ j a, j + a ≤ m' → ∀ t ∈ Icc 0 T, circleNorm L a (mixedDeriv T j 0 ((D z w).1.1 : ℝ → ℝ → StateValue) · t) ≤ A * μ ^ j) →
      ∀ t ∈ Icc 0 T, circleNorm L m ((w.1 : ℝ → ℝ → StateValue) · t) ≤ C * A ∧
        ∀ j a, j + a ≤ m → circleNorm L a (mixedDeriv T (j + 1) 0 (w.1 : ℝ → ℝ → StateValue) · t) ≤ C * A * μ ^ j := by
  classical
  have hL : 0 < L := Fact.out
  by_cases hc₀ : 0 ≤ c₀
  swap
  · exact ⟨1,zero_lt_one,1,zero_lt_one,fun _ ↦ ⟨0,0,fun _ ↦ ⟨0,fun _ _ _ hc ↦
      (hc₀ ((abs_nonneg _).trans hc)).elim⟩⟩⟩
  have ht₀ : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl,hT.le⟩
  have hb₀ := hb 0 ⟨le_rfl,zero_le_one⟩ 0 (by simpa using hc₀)
  obtain ⟨r,hr,B,CP,hB,hCP,hChart⟩ :=
    chart_matrix_paths hT h𝔾.pos.2 hb₀ (linear_chart_equation h𝔾) (chart_coefficients h𝔾)
  obtain ⟨_,_,hGraph⟩ := graphCoeff_tame (L := L) hT
  let dWeight := ∑' k : ℤ, freqWeight k ^ (-2 : ℝ)
  let K := dWeight * (B 2 * (1+r))
  let Bmass := 3 * (B 4 * (1+r))
  let BE := dWeight * (Bmass+Bmass+Bmass)
  have hdWeight : 0 ≤ dWeight := tsum_nonneg fun k ↦ Real.rpow_nonneg (freqWeight_pos k).le _
  have hK : 0 ≤ K := mul_nonneg hdWeight (mul_nonneg (hB 2) (by linarith))
  let δ₀ := min (1/2) (1+(K+1)*T)⁻¹
  have hden : 0 < 1+(K+1)*T := by positivity
  have hδ₀ : 0 < δ₀ := lt_min (by norm_num) (inv_pos.mpr hden)
  obtain ⟨CE,hCE,hEnergy⟩ := curve_energy_for_solution (K := K) (B := BE) hT
  refine ⟨r,hr,δ₀,hδ₀,?_⟩
  intro m
  let J := m+1
  let s := 3*J
  let s' := s+3
  let g := 2*J+s'+11
  refine ⟨J+s+1,J,fun N ↦ ?_⟩
  let B' (p : ℕ) := max (B p) (CP 3 p)
  have hB' (p : ℕ) : 0 ≤ B' p := (hB p).trans (le_max_left _ _)
  obtain ⟨M,hM,hMatrix⟩ := matrixJet_bound (L := L) hT J s' B' hB' N
  let KO := max 1 (3 : ℝ)⁻¹
  have hKO : 0 ≤ KO := zero_le_one.trans (le_max_left _ _)
  obtain ⟨G,hG,hTime⟩ := time_jet_bound hT 4 m s hM hKO
  let Major := dWeight*(M+M+M)
  have hMajor : 0 ≤ Major := mul_nonneg hdWeight (by positivity)
  let F (p : ℕ) := (2 : ℝ)^p * (Real.sqrt L)⁻¹ * (1+L^p)
  let Fmax := ∑ p ∈ Finset.range (s+2), F p
  have hF (p : ℕ) : 0 ≤ F p := by dsimp [F]; positivity
  have hFmax : 0 ≤ Fmax := Finset.sum_nonneg fun p _ ↦ hF p
  have hFle {p : ℕ} (hp : p ≤ s+1) : F p ≤ Fmax :=
    Finset.single_le_sum (fun p _ ↦ hF p) (Finset.mem_range.mpr (by omega))
  let P := productConstant M s' J
  have hP : 0 ≤ P := productConstant_nonneg hM _
  let BF := P*Fmax
  have hBF : 0 ≤ BF := mul_nonneg hP hFmax
  let E := CE s*(1+Major)
  have hE : 0 ≤ E := mul_nonneg (hCE _) (by positivity)
  let Bsol := (1+E)*BF
  have hBsol : 0 ≤ Bsol := by dsimp only [Bsol]; positivity
  have hBFsol : BF ≤ Bsol := le_mul_of_one_le_left hBF (le_add_of_nonneg_right hE)
  let Bout := Real.sqrt (m+1 : ℝ) * (Real.sqrt L * (max 1 L⁻¹)^m)
  have hBout : 0 ≤ Bout := by dsimp [Bout]; positivity
  refine ⟨Bout*(P*G*Bsol),?_⟩
  intro δ 𝔠 r' μ A D hr' hδ hd h𝔠 hμ hD z w hz hN hInitial hForce
  let d := D z w
  have hA : 0 ≤ A := (circleNorm_nonneg _ _ _).trans hInitial
  have hz' := hz.trans hr'
  have hg : pathSeminorm hL hT g z.1 ≤ N :=
    ((isGraded_path hL hT).mono (by dsimp only [g,s',s]; omega : g ≤ 40+20*J) z.1).trans hN
  have hδhalf : δ ≤ 1/2 := hd.trans (min_le_left _ _)
  have hδ₁ : |δ| ≤ 1 := by rw [abs_of_pos hδ]; linarith
  have hδinv : 2 ≤ δ⁻¹ := (le_inv_comm₀ (by norm_num) hδ).mpr (by simpa using hδhalf)
  have hKT : (K+1)*T ≤ δ⁻¹ := by
    have H := (le_inv_comm₀ hden hδ).mpr (hd.trans (min_le_right _ _))
    exact (by linarith : (K+1)*T ≤ 1+(K+1)*T).trans H
  have hbδ := hb δ ⟨hδ.le,by linarith⟩ 𝔠 h𝔠
  obtain ⟨f,lam,S,S',A₁,M₁,Q,P₁,hS,hS',hA₁,hM₁,hQ,hQ',hP₁,hDiag,hPr,hRows,hInv,hChartEq⟩ :=
    hChart hδ hbδ hz'
  let sys := chartSystem L δ 𝔠 b (fun x t ↦ graphOf z t x) f lam Q
  let sys' := compressSystem sys Q
  have hmassK (t : ℝ) (ht : t ∈ Icc 0 T) : dWeight * (M₁ t).mass 2 ≤ K :=
    mul_le_mul_of_nonneg_left (matrixMass_low hB hM₁ hz' (p := 2) (by decide) ht) hdWeight
  have hmassB (t : ℝ) (ht : t ∈ Icc 0 T) : (A₁ t).mass 4 + (M₁ t).mass 4 + (Q t).mass 4 ≤ Bmass := by
    have HA := matrixMass_low hB hA₁ hz' (p := 4) (by decide) ht
    have HM := matrixMass_low hB hM₁ hz' (p := 4) (by decide) ht
    have HQ := matrixMass_low hB hQ hz' (p := 4) (by decide) ht
    change (A₁ t).mass (4 : ℝ) ≤ B 4*(1+r) at HA
    change (M₁ t).mass (4 : ℝ) ≤ B 4*(1+r) at HM
    change (Q t).mass (4 : ℝ) ≤ B 4*(1+r) at HQ
    dsimp [Bmass]
    linarith
  have h₃ : (2 : ℝ) < 3 := by norm_num
  obtain ⟨major,κ,hAd,hMaj⟩ := compressed_chart_admissible hT b (fun x t ↦ graphOf z t x) f lam
    hA₁.1 hM₁.1 hQ.1 (hP₁ 3 h₃).1 hRows
    (fun t ht k ↦ by
      simpa only [show (3:ℝ) = ((3:ℕ):ℝ) by norm_num,Real.rpow_natCast] using hPr 3 h₃ t ht k)
    hmassK hmassB
  have hmat {X : ℝ → Mat} (hX : MatrixPathBound hT z B X) : JetMassBound T J s' M X :=
    hMatrix (hX.enlarge (fun _ ↦ le_max_left _ _)) hg
  have hmatP : JetMassBound T J s' M (P₁ 3) :=
    hMatrix ((hP₁ 3 h₃).enlarge (fun _ ↦ le_max_right _ _)) hg
  have hmajor : (∑' k, freqWeight k ^ ((s : ℝ)+1) * major k) ≤ Major :=
    hMaj ((s : ℝ)+1) M M M (fun t ht ↦ by
      have hm (X : ℝ → Mat) (hX : MatrixPathBound hT z B X) :
          (X t).mass ((s : ℝ)+1+2) ≤ M := by
        have H := (hmat hX).2 0 (Nat.zero_le _) s' le_rfl t ht
        have he : (s' : ℝ) = (s : ℝ)+1+2 := by dsimp only [s']; push_cast; ring
        rwa [matJet_zero,he] at H
      exact ⟨hm A₁ hA₁,hm M₁ hM₁,hm Q hQ⟩)
  let V (t : ℝ) := (S t).apply (graphCoeff w t)
  let H (t : ℝ) := (S t).apply (graphCoeff d.1 t)
  let V₀ := (S 0).apply (stateFourier L d.2.1)
  have hV : IsSmoothSeq T V := smooth_action hT hS.1 (hGraph w).1
  have hH : IsSmoothSeq T H := smooth_action hT hS.1 (hGraph d.1).1
  have hVr (t : ℝ) (ht : t ∈ Icc 0 T) : IsRapid (V t) :=
    by simpa only [iteratedDerivWithin_zero] using uniformRapid (hV.2 0) ht
  have hS₀ : IsRapid (fun k ↦ S 0 k) :=
    by simpa only [iteratedDerivWithin_zero] using (Classical.choose_spec (hS.1.2 0 0) 0 ht₀).1
  have hi := stateFourier_rapid d.2.2.1
  have hV₀r : IsRapid V₀ := (action_bound 0 le_rfl (S 0) _ hS₀ hi).1
  have hforward (t : ℝ) (ht : t ∈ Icc 0 T) (k : ℤ) :
      HasDerivWithinAt (V · k) (sys'.apply δ⁻¹ t (V t) k + H t k) (Icc 0 T) t := by
    have hmean := (hInv t ht _ (graphCoeff_rapid w t) (graphCoeff_mean w t)).1
    have hQmean := (hInv t ht _ (hVr t ht) hmean).2.2.1
    rw [compressed_apply_eq sys (fun j k ↦ rfl) (hVr t ht) hmean hQmean]
    have smooth (v : graphSpace L T) :
        ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ (graphOf v p.2 p.1,meanOf v p.2)) (timeSlab T) := by
      have h := split.contDiff.comp_contDiffOn (pathSpace.smooth v.1)
      exact h.fst.prodMk (h.snd.comp (contDiff_const.prodMk contDiff_snd).contDiffOn
        (fun _ hx ↦ ⟨mem_univ _,hx.2⟩))
    exact hChartEq (smooth w) (fun t _ ↦ (graphOf_smooth w t).periodic)
      (smooth d.1) (fun t _ ↦ (graphOf_smooth d.1 t).periodic) (hD z w hz).2 t ht k
  have hsol : sys'.IsSolution δ⁻¹ T H V₀ V := by
    refine ⟨fun p ↦ ?_,?_,hforward⟩
    · obtain ⟨R,hR⟩ := hV.2 0 p
      exact ⟨R,fun t ht ↦ by simpa only [iteratedDerivWithin_zero] using (hR t ht).symm⟩
    · change (S 0).apply (graphCoeff w 0) = (S 0).apply (stateFourier L d.2.1)
      have he : (fun x ↦ (w.1 : ℝ → ℝ → StateValue) x 0) = d.2.1 :=
        (funext (hD z w hz).1).symm
      rw [graphCoeff,← graphCoeff_eq,he]
  have hinput (j : ℕ) (hj : j ≤ J) (p : ℕ) (hp : p ≤ s+1) (t : ℝ) (ht : t ∈ Icc 0 T) :
      seqNorm p (seqJet T (graphCoeff d.1) j t) ≤ Fmax * A * μ^j := by
    refine (graphCoeff_spatial_jet_le hT d.1 j p ht).trans ?_
    exact (mul_le_mul (hFle hp) (hForce j p (by omega) t ht)
      (circleNorm_nonneg _ _ _) hFmax).trans_eq (by ring)
  have hforced (j : ℕ) (hj : j ≤ J) (p : ℕ) (hp : p ≤ s+1) (t : ℝ) (ht : t ∈ Icc 0 T) :
      seqNorm p (seqJet T H j t) ≤ BF * A * μ^j := by
    have hnon : 0 ≤ Fmax * A * μ^j := by positivity
    refine (apply_jet_le hT hM hnon (hmat hS) (hGraph d.1).1 hj (by omega : p ≤ s') ht
      (fun i hi ↦ (hinput i (hi.trans hj) p hp t ht).trans ?_)).trans_eq (by dsimp only [BF]; ring)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hμ hi) (by positivity)
  have hstart : seqNorm (s+1 : ℕ) V₀ ≤ BF * A := by
    have hSN (p : ℕ) (hp : p ≤ s') : (S 0).mass p ≤ M :=
      by simpa only [matJet_zero] using (hmat hS).2 0 (Nat.zero_le _) p hp 0 ht₀
    have hb (p : ℕ) (hp : p ≤ s+1) : seqNorm p (stateFourier L d.2.1) ≤ Fmax * A :=
      (initialCoeff_bound d.2 p).trans (mul_le_mul (hFle hp)
        ((circleNorm_mono hL.le (show p ≤ J+s+1 by omega)).trans hInitial)
        (circleNorm_nonneg _ _ _) hFmax)
    have hab := action_bound ((s+1 : ℕ) : ℝ) (Nat.cast_nonneg _) (S 0) _ hS₀ hi
    have hPow : (2 : ℝ)^((s+1 : ℕ) : ℝ) ≤ (2 : ℝ)^(s':ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by exact_mod_cast (show s+1 ≤ s' by omega))
    have hsum : (S 0).mass 0 * seqNorm (s+1 : ℕ) (stateFourier L d.2.1) +
        (S 0).mass (s+1 : ℕ) * seqNorm 0 (stateFourier L d.2.1) ≤
          M*(Fmax*A)+M*(Fmax*A) := add_le_add
      (mul_le_mul (by simpa only [Nat.cast_zero] using hSN 0 (Nat.zero_le _)) (hb _ le_rfl)
        (seqNorm_nonneg _ _) hM)
      (mul_le_mul (hSN _ (by omega)) (by simpa only [Nat.cast_zero] using hb 0 (Nat.zero_le _))
        (seqNorm_nonneg _ _) hM)
    have hsum₀ : 0 ≤ (S 0).mass 0 * seqNorm (s+1 : ℕ) (stateFourier L d.2.1) +
        (S 0).mass (s+1 : ℕ) * seqNorm 0 (stateFourier L d.2.1) :=
      add_nonneg (mul_nonneg (mass_nonneg _ _) (seqNorm_nonneg _ _))
        (mul_nonneg (mass_nonneg _ _) (seqNorm_nonneg _ _))
    refine hab.2.trans ((mul_le_mul hPow hsum hsum₀ (by positivity)).trans ?_)
    dsimp only [BF,P,productConstant]
    rw [max_eq_left (Nat.cast_nonneg s')]
    have hle : 1 ≤ (2 : ℝ)^J := one_le_pow₀ (by norm_num)
    nlinarith only [mul_nonneg (sub_nonneg.mpr hle)
      (show 0 ≤ (2 : ℝ)^(s':ℝ) * (2*M*(Fmax*A)) by positivity)]
  have hs : 1 ≤ s := by dsimp [s,J]; omega
  have hEsp := hEnergy hδinv hKT hAd hH hV₀r hsol s hs (mul_nonneg hBF hA) hMajor hstart
    (fun t ht ↦ by simpa only [seqJet_zero,pow_zero,mul_one] using hforced 0 (Nat.zero_le _) (s+1) le_rfl t ht)
    hmajor
  let Bsys := chartBlocks (P₁ 3) A₁ M₁ (fun t ↦ compress (Q t))
  have hBsys (i : Fin 4) : JetMassBound T m s M (Bsys i) := by
    have narrow (X : ℝ → Mat) (hX : JetMassBound T J s' M X) : JetMassBound T m s M X :=
      ⟨hX.1,fun j hj p hp t ht ↦ hX.2 j (by omega) p (by omega) t ht⟩
    fin_cases i
    · exact narrow _ hmatP
    · exact narrow _ (hmat hA₁)
    · exact narrow _ (hmat hM₁)
    · exact narrow _ (hmat hQ')
  have hODE (t : ℝ) (ht : t ∈ Icc 0 T) (k : ℤ) :
      HasDerivWithinAt (V · k)
        ((∑ i, (Bsys i t).apply (fun l ↦ chartOrders 3 δ i l • V t l) k) + H t k) (Icc 0 T) t := by
    rw [← chart_apply_blocks h₃ hδ₁ (sys := sys') (fun j l hj ↦ hDiag 3 h₃ t ht j l hj)
      (hPr 3 h₃ t ht) (fun j l ↦ ⟨(hRows t ht j l).1,(hRows t ht j l).2,rfl⟩) (hVr t ht)]
    exact hforward t ht k
  have hBsolA : 0 ≤ Bsol*A := mul_nonneg hBsol hA
  have hVbound := hTime hBsolA hμ hBsys (chartOrders_le_max h₃ hδ₁) hV hH hODE
    (fun p hp t ht ↦ (hEsp p hp t ht).trans (by
      dsimp only [Bsol,E]; nlinarith only [mul_nonneg hBF hA]))
    (fun j hj p hp t ht ↦ (hforced j (by omega) p (by omega) t ht).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        hBFsol hA) (by positivity)))
  have hBack (j : ℕ) (hj : j ≤ J) (p : ℕ) (hp : 3*j+p ≤ s) (t : ℝ) (ht : t ∈ Icc 0 T) :
      seqNorm p (seqJet T (graphCoeff w) j t) ≤ (P*G*Bsol)*A*μ^(j-1) := by
    have he : seqJet T (graphCoeff w) j t = seqJet T (fun τ ↦ (S' τ).apply (V τ)) j t := by
      funext k
      exact iteratedDerivWithin_congr (fun τ hτ ↦ congrFun
        ((hInv τ hτ _ (graphCoeff_rapid w τ) (graphCoeff_mean w τ)).2.2.2.2.symm) k) ht
    rw [he]
    have hnon : 0 ≤ G*(Bsol*A)*μ^(j-1) := by positivity
    refine (apply_jet_le hT hM hnon (hmat hS') hV hj (by omega : p ≤ s') ht
      (fun i hi ↦ (hVbound i (by omega) p (by omega) t ht).trans ?_)).trans_eq (by ring)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hμ (by omega)) (by positivity)
  intro t ht
  constructor
  · have H := (circleNorm_le_graphCoeff_jet hT w (le_rfl (a := m)) 0 ht).trans
        (mul_le_mul_of_nonneg_left (hBack 0 (Nat.zero_le _) m (by dsimp [s,J]; omega) t ht) hBout)
    simpa only [mixedDeriv_zero_zero,Nat.zero_sub,pow_zero,mul_one,mul_assoc,Bout] using H
  · intro j a hja
    have H := (circleNorm_le_graphCoeff_jet hT w (by omega : a ≤ m) (j+1) ht).trans
        (mul_le_mul_of_nonneg_left (hBack (j+1) (by dsimp [J]; omega) a (by dsimp [s,J]; omega) t ht) hBout)
    simpa only [Nat.add_sub_cancel,mul_assoc,Bout] using H

end GPFilament

end
