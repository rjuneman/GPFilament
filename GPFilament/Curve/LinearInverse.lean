/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Curve.TameInverse
public import GPFilament.Curve.LinearSystem
public import GPFilament.Curve.LinearInverseTimeBounds
public import GPFilament.Curve.LinearInverseReturn

/-! # The uniform tame inverse of the linearised curve equation -/

@[expose] public noncomputable section

open Set Filter
open scoped ContDiff Topology

namespace GPFilament

open LinearInverse TimeScaled CurveMap

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℂ³" => EuclideanSpace ℂ (Fin 3)

set_option maxHeartbeats 1500000 in
/-- C10 from C8 and C19: the linearised curve equation has a unique smooth solution, with the loss of 20 derivatives and with constants that do not
depend on `ε` (Proposition 4.8). -/
theorem linear_curve_inverse_of_chart {L T R ρ ρ₁ 𝔞 c₀ : ℝ} [Fact (0 < L)] (hT : 0 < T) {U : Set C(AddCircle L, StateJet × BackgroundJet)}
    {𝔾 : C(AddCircle L, StateJet × BackgroundJet) → C(AddCircle L, ℝ² × ℝ)} (h𝔾 : IsFieldMap L R ρ ρ₁ U 𝔾) {b : ℝ → Background}
    (hb : ∀ δ ∈ Icc (0 : ℝ) 1, ∀ 𝔠, |𝔠| ≤ c₀ → IsBackgroundPath L T R 𝔞 δ 𝔠 b)
    (h₈ : HasChartEquation L R ρ ρ₁ 𝔾) (h₁₉ : HasChartCoefficients L R ρ ρ₁) : HasLinearInverse hT 𝔾 b c₀ := by
  classical
  have hL : 0 < L := Fact.out
  by_cases hc₀ : 0 ≤ c₀
  swap
  · exact ⟨1,zero_lt_one,1,zero_lt_one,0,fun _ _ _ hc ↦
      (hc₀ ((abs_nonneg _).trans hc)).elim⟩
  have hb₀ := hb 0 ⟨le_rfl,zero_le_one⟩ 0 (by simpa using hc₀)
  obtain ⟨r,hr,C,CP,hC,hCP,hChart⟩ := chart_matrix_paths hT h𝔾.pos.2 hb₀ h₈ h₁₉
  obtain ⟨BD,hBD,hData⟩ := transformed_data_bounds (L := L) hT r C hC
  let dWeight := ∑' j : ℤ, freqWeight j ^ (-2 : ℝ)
  let K := dWeight * (C 2 * (1+r))
  let Bmass := 3 * (C 4 * (1+r))
  let BE := dWeight * (Bmass+Bmass+Bmass)
  have hdWeight : 0 ≤ dWeight := tsum_nonneg fun n ↦ Real.rpow_nonneg (freqWeight_pos n).le _
  have hK : 0 ≤ K := mul_nonneg hdWeight (mul_nonneg (hC 2) (by linarith))
  obtain ⟨CE,hCE⟩ := linear_curve_energy (F := ℂ³) (K := K) (B := BE) hT
  let δ₀ := min (1/2) (1+(K+1)*T)⁻¹
  have hden : 0 < 1+(K+1)*T := by positivity
  have hδ₀ : 0 < δ₀ := lt_min (by norm_num) (inv_pos.mpr hden)
  let Dlow := BD 2 * (2+r)
  let E₀ := |CE 1| * (Dlow + BE * Dlow)
  let m (n : ℕ) := 40+20*n
  let c (n : ℕ) := m n+2
  let E₁ (n : ℕ) :=
    |CE (c n)| * (BD (c n+1) + dWeight*(3*C (evenCeil (c n+3)))*Dlow)
  let E (n : ℕ) := max E₀ (E₁ n)
  have hDL : 0 ≤ Dlow := mul_nonneg (hBD 2) (by linarith)
  have hBE : 0 ≤ BE := by
    have hb : 0 ≤ Bmass := mul_nonneg (by norm_num) (mul_nonneg (hC 4) (by linarith))
    exact mul_nonneg hdWeight (add_nonneg (add_nonneg hb hb) hb)
  have hE₀ : 0 ≤ E₀ := mul_nonneg (abs_nonneg _) (add_nonneg hDL (mul_nonneg hBE hDL))
  have hE (n : ℕ) : 0 ≤ E n := hE₀.trans (le_max_left _ _)
  have hTimeExists (n : ℕ) := time_bounds_at_grade (L := L) hT n r (E n) C (CP (gradeOrder n)) hC (hCP _)
  choose BT hBT hTime using hTimeExists
  let CFinal (n : ℕ) := (pathIndices (m n)).card * (Real.sqrt L * (max 1 L⁻¹)^(m n) * BT n)
  refine ⟨r,hr,δ₀,hδ₀,CFinal,?_⟩
  intro δ 𝔠 r' M D hr' hδ hd h𝔠 hM hD z hz d
  have hz' := hz.trans hr'
  have hδhalf : δ ≤ 1/2 := hd.trans (min_le_left _ _)
  have hδ₁ : |δ| ≤ 1 := by rw [abs_of_pos hδ]; linarith
  have hδinv : 2 ≤ δ⁻¹ := (le_inv_comm₀ (by norm_num) hδ).mpr (by simpa using hδhalf)
  have hKT : (K+1)*T ≤ δ⁻¹ := by
    have H := (le_inv_comm₀ hden hδ).mpr (hd.trans (min_le_right _ _))
    exact (by linarith : (K+1)*T ≤ 1+(K+1)*T).trans H
  have hbδ := hb δ ⟨hδ.le,by linarith⟩ 𝔠 h𝔠
  obtain ⟨g,lam,S,S',A,M',Q,P,hS,hS',hA,hM',hQ,hQ',hP,hDiag,hPr,hRows,hInv,hChartEq⟩ := hChart hδ hbδ hz'
  let sys := chartSystem L δ 𝔠 b (fun s t ↦ graphOf z t s) g lam Q
  let sys' := compressSystem sys Q
  have hmassK (t : ℝ) (ht : t ∈ Icc 0 T) : dWeight * (M' t).mass 2 ≤ K :=
    mul_le_mul_of_nonneg_left (matrixMass_low hC hM' hz' (p := 2) (by decide) ht) hdWeight
  have hmassB (t : ℝ) (ht : t ∈ Icc 0 T) : (A t).mass 4 + (M' t).mass 4 + (Q t).mass 4 ≤ Bmass := by
    have HA := matrixMass_low hC hA hz' (p := 4) (by decide) ht
    have HM := matrixMass_low hC hM' hz' (p := 4) (by decide) ht
    have HQ := matrixMass_low hC hQ hz' (p := 4) (by decide) ht
    change (A t).mass (4:ℝ) ≤ C 4*(1+r) at HA
    change (M' t).mass (4:ℝ) ≤ C 4*(1+r) at HM
    change (Q t).mass (4:ℝ) ≤ C 4*(1+r) at HQ
    dsimp [Bmass]
    linarith
  obtain ⟨major,κ,hAd,hMaj⟩ := compressed_chart_admissible hT b (fun s t ↦ graphOf z t s) g lam
    hA.1 hM'.1 hQ.1 (hP 3 (by norm_num)).1 hRows
    (fun t ht n ↦ by
      simpa only [show (3:ℝ) = ((3:ℕ):ℝ) by norm_num,Real.rpow_natCast] using hPr 3 (by norm_num) t ht n) hmassK hmassB
  let H (t : ℝ) := (S t).apply (graphCoeff d.1 t)
  let V₀ := (S 0).apply (stateFourier L d.2.1)
  let Dsp (p : ℕ) := BD p * (dataNorm hT p d +
      (1+pathSeminorm hL hT (evenCeil p+10) z.1) * dataNorm hT 0 d)
  have hDsp₀ (p : ℕ) : 0 ≤ Dsp p := mul_nonneg (hBD _) (add_nonneg
    (dataNorm_nonneg _ _ _) (mul_nonneg (by positivity) (dataNorm_nonneg _ _ _)))
  have hData' := hData hS hz' d
  obtain ⟨V,hV,hUniq,hVE⟩ := hCE (D := Dsp) hδinv hKT hAd hData'.2.1
    (fun t ht ↦ by simpa [seqJet] using ((hData'.1.2 0 0).choose_spec t ht).1)
    (fun n ↦ (hData'.1.1 n).continuousOn) hData'.2.2
  have hV' (s : ℝ) : ∃ R, ∀ t ∈ Icc 0 T, IsRapid (V t) ∧ seqNorm s (V t) ≤ R := by
    obtain ⟨R,H⟩ := hV.bounded s
    exact ⟨R,fun t ht ↦ (H t ht).symm⟩
  have hVr (t : ℝ) (ht : t ∈ Icc 0 T) : IsRapid (V t) := ((hV' 0).choose_spec t ht).1
  have hzero : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl,hT.le⟩
  have hVm := compressed_solution_mean_mode hT hV
    (hInv 0 hzero _ (stateFourier_rapid d.2.2.1) (initialCoeff_mean d.2)).1
    (fun t ht ↦ (hInv t ht _ (graphCoeff_rapid _ _) (graphCoeff_mean _ _)).1)
  have hODE (α : ℝ) (hα : 2 < α) (t : ℝ) (ht : t ∈ Icc 0 T) (k : ℤ) :
      HasDerivWithinAt (V · k)
        (∑ i, (chartBlocks (P α) A M' (fun t ↦ compress (Q t)) i t).apply
          (fun j ↦ chartOrders α δ i j • V t j) k + H t k) (Icc 0 T) t := by
    rw [← chart_apply_blocks hα hδ₁ (sys := sys') (fun j k hj ↦ hDiag α hα t ht j k hj)
      (hPr α hα t ht) (fun j k ↦ ⟨(hRows t ht j k).1,(hRows t ht j k).2,rfl⟩) (hVr t ht)]
    exact hV.equation t ht k
  obtain ⟨KO,hKO,hOrders⟩ := chartOrders_bound (show (2:ℝ) < 3 by norm_num) hδ₁
  obtain ⟨_,_,hVS⟩ := time_scaled (F := ℂ³) 4 KO (-1) 3 (by norm_num)
  have hVS' : IsSmoothSeq T V := (hVS (A := 0) (μ := 1) hT le_rfl le_rfl
    (by intro i; fin_cases i; exacts [(hP 3 (by norm_num)).1,hA.1,hM'.1,hQ'.1])
    hOrders hData'.1 hV' (hODE 3 (by norm_num))
    (fun _ j q hq hj _ _ ↦ by nlinarith [Nat.cast_nonneg (α := ℝ) j])
    (fun q hq hc _ _ ↦ by linarith)
    (fun j q hq hj _ _ ↦ by nlinarith [Nat.cast_nonneg (α := ℝ) j])).1
  let Y := fun t ↦ (S' t).apply (V t)
  have hY := smooth_action hT hS'.1 hVS'
  obtain ⟨w₁,w₂,hw,hwmix⟩ := synthesize_chart_direction (L := L) hT hY
    (fun t ht ↦ (hInv t ht _ (hVr t ht) (hVm t ht)).2.1)
  have hForward (w : graphSpace L T) (t : ℝ) (ht : t ∈ Icc 0 T) (k : ℤ) :
      HasDerivWithinAt (fun τ ↦ (S τ).apply (graphCoeff w τ) k)
        (sys'.apply δ⁻¹ t ((S t).apply (graphCoeff w t)) k + (S t).apply (graphCoeff (D z w).1 t) k)
          (Icc 0 T) t := by
    let V := fun t ↦ (S t).apply (graphCoeff w t)
    obtain ⟨_,_,G⟩ := graphCoeff_tame (L := L) hT
    have hV : IsRapid (V t) := by simpa [seqJet] using (((smooth_action hT hS.1 (G w).1).2 0 0).choose_spec t ht).1
    have hmean := (hInv t ht _ (graphCoeff_rapid w t) (graphCoeff_mean w t)).1
    have hQmean := (hInv t ht _ hV hmean).2.2.1
    rw [compressed_apply_eq sys (fun j k ↦ rfl) hV hmean hQmean]
    have smooth (w : graphSpace L T) :
        ContDiffOn ℝ ∞ (fun p : ℝ×ℝ ↦ (graphOf w p.2 p.1,meanOf w p.2)) (timeSlab T) := by
      have h := split.contDiff.comp_contDiffOn (pathSpace.smooth w.1)
      exact h.fst.prodMk (h.snd.comp (contDiff_const.prodMk contDiff_snd).contDiffOn
        (fun _ hx ↦ ⟨mem_univ _,hx.2⟩))
    exact hChartEq (smooth w) (fun t _ ↦ (graphOf_smooth w t).periodic)
      (smooth (D z w).1) (fun t _ ↦ (graphOf_smooth (D z w).1 t).periodic) (hD z w hz).2 t ht k
  obtain ⟨hsol,huniq⟩ := real_direction_of_system hT hS.1
    (fun t ht v hv hm ↦ ⟨(hInv t ht v hv hm).1,(hInv t ht v hv hm).2.1,(hInv t ht v hv hm).2.2.2⟩)
    (fun t ht v w hv hw n ↦ chart_apply_add_I hδ₁ (sys := sys')
      (P := P 3) (A := A) (M := M') (Q := fun t ↦ compress (Q t)) (t := t)
      (fun j k hj ↦ hDiag 3 (by norm_num) t ht j k hj)
      (fun n ↦ by simpa only [sys',compressSystem,sys,show (3:ℝ) = ((3:ℕ):ℝ) by norm_num,
        Real.rpow_natCast] using hPr 3 (by norm_num) t ht n)
      (fun j k ↦ ⟨(hRows t ht j k).1,(hRows t ht j k).2,rfl⟩) hv hw n)
    (fun w ↦ (hD z w hz).1) hForward hV hUniq (fun t ht ↦ funext (hw t ht)) hVr hVm
  refine ⟨w₁,hsol,huniq,fun n ↦ ?_⟩
  let Dhi := M (n+1) d
  let Dlo := M 1 d
  let Z := graphSeminorm hL hT (n+1) z
  have hZ : 0 ≤ Z := apply_nonneg _ _
  have hDhi : 0 ≤ Dhi := apply_nonneg _ _
  have hDlo : 0 ≤ Dlo := apply_nonneg _ _
  have hlow : dataNorm hT 60 d = Dlo := dataNorm_grade hT hM 1 d
  have hgrade : m n+20 = 40+20*(n+1) := by dsimp [m]; omega
  have hhigh : dataNorm hT (m n+20) d = Dhi := by
    rw [hgrade]
    exact dataNorm_grade hT hM (n+1) d
  have hNhi {p : ℕ} (hp : p ≤ m n+20) : dataNorm hT p d ≤ Dhi :=
    (dataNorm_mono hT hp d).trans_eq hhigh
  have hNlo {p : ℕ} (hp : p ≤ 60) : dataNorm hT p d ≤ Dlo :=
    (dataNorm_mono hT hp d).trans_eq hlow
  have hZhi {p : ℕ} (hp : p ≤ m n+20) : pathSeminorm hL hT p z.1 ≤ Z := by
    rw [hgrade] at hp
    exact (isGraded_path hL hT).mono hp z.1
  have hZlo {p : ℕ} (hp : p ≤ 40) : pathSeminorm hL hT p z.1 ≤ r :=
    ((isGraded_path hL hT).mono hp z.1).trans hz'
  have hD2 : Dsp 2 ≤ Dlow * Dlo := by
    dsimp only [Dsp,Dlow]
    have H := mul_le_mul_of_nonneg_left (add_le_add (hNlo (by decide : 2 ≤ 60))
      (mul_le_mul (add_le_add (le_refl (1:ℝ)) (hZlo (p := evenCeil 2+10) (by decide))) (hNlo (by decide : 0 ≤ 60))
        (dataNorm_nonneg _ _ _) (by positivity))) (hBD 2)
    exact H.trans_eq (by ring)
  have hcpos : (0 : ℝ) < c n := by dsimp [c,m]; positivity
  have hTimeE (a : ℝ) (ha : 0 < a) (ha' : Dlo ≤ a) :
      graphSeminorm hL hT n w₁ ≤ CFinal n * (Dhi+(1+Z)*a) := by
    let μ := (1+Z+Dhi/a)^((c n : ℝ)⁻¹)
    have hbase : 1 ≤ 1+Z+Dhi/a := by linarith [div_nonneg hDhi ha.le]
    have hμ : 1 ≤ μ := Real.one_le_rpow hbase (inv_nonneg.mpr hcpos.le)
    have hμc : μ^(c n) = 1+Z+Dhi/a := by
      rw [← Real.rpow_natCast]
      dsimp only [μ]
      rw [← Real.rpow_mul (by positivity : 0 ≤ 1+Z+Dhi/a),inv_mul_cancel₀ hcpos.ne',Real.rpow_one]
    have hμid : a * μ^(c n) = Dhi+(1+Z)*a := by rw [hμc]; field_simp [ha.ne']; ring
    have hEhi (t : ℝ) (ht : t ∈ Icc 0 T) : seqNorm (c n) (V t) ≤ E₁ n * (a*μ^(c n)) := by
      have hp : evenCeil (c n+3)+10 ≤ m n+20 := by
        have h := evenCeil_le_add_one (c n+3)
        dsimp only [c] at h
        dsimp only [c]
        omega
      have hmass (X : ℝ → OpMatrix ℂ³) (hX : MatrixPathBound hT z C X) (τ : ℝ) (hτ : τ ∈ Icc 0 T) :
          (X τ).mass ((c n : ℝ)+1+2) ≤ C (evenCeil (c n+3))*(1+Z) := by
        have H := matrixMass_int hX (j := 0) (p := c n+3) hτ
        push_cast at H
        simp only [iteratedDerivWithin_zero,zero_add] at H
        rw [show (c n : ℝ)+1+2 = (c n : ℝ)+3 by ring]
        exact H.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl (hZhi hp)) (hC _))
      have hM := hMaj ((c n:ℝ)+1) _ _ _ (fun τ hτ ↦ ⟨hmass A hA τ hτ,hmass M' hM' τ hτ,hmass Q hQ τ hτ⟩)
      have hd' : Dsp (c n+1) ≤ BD (c n+1) * (a*μ^(c n)) := by
        rw [hμid]
        have hj : evenCeil (c n+1)+10 ≤ m n+20 := by
          have H := evenCeil_le_add_one (c n+1)
          dsimp only [c] at H
          dsimp only [c]
          omega
        exact mul_le_mul_of_nonneg_left (add_le_add (hNhi (by dsimp only [c]; omega))
          (mul_le_mul (add_le_add le_rfl (hZhi hj)) ((hNlo (by decide : 0 ≤ 60)).trans ha')
            (dataNorm_nonneg _ _ _) (by positivity))) (hBD _)
      have hh := hVE (c n) (by dsimp [c,m]; omega) t ht
      have haμ : 0 ≤ a*μ^(c n) := by positivity
      have hMlo : 0 ≤ ∑' j, freqWeight j ^ ((c n:ℝ)+1) * major j :=
        tsum_nonneg fun j ↦ mul_nonneg (Real.rpow_nonneg (freqWeight_pos j).le _) (hAd.nonneg_c hzero j)
      let J := dWeight*(3*C (evenCeil (c n+3)))
      have hJ : 0 ≤ J := mul_nonneg hdWeight (mul_nonneg (by norm_num) (hC _))
      have hM' : (∑' j, freqWeight j ^ ((c n:ℝ)+1) * major j) ≤ J*(1+Z) :=
        hM.trans_eq (by dsimp only [J,dWeight]; ring)
      have h' : (∑' j, freqWeight j ^ ((c n:ℝ)+1) * major j) * Dsp 2 ≤
          J*Dlow*(a*μ^(c n)) := calc
        _ ≤ J*(1+Z)*(Dlow*a) := mul_le_mul hM' (hD2.trans (mul_le_mul_of_nonneg_left ha' hDL))
          (hDsp₀ _) (mul_nonneg hJ (by positivity))
        _ = J*Dlow*((1+Z)*a) := by ring
        _ ≤ _ := by
          rw [hμid]
          exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hDhi) (mul_nonneg hJ hDL)
      have hsum : 0 ≤ Dsp (c n+1) + (∑' j, freqWeight j ^ ((c n:ℝ)+1) * major j)*Dsp 2 :=
        add_nonneg (hDsp₀ _) (mul_nonneg hMlo (hDsp₀ _))
      exact hh.trans ((mul_le_mul_of_nonneg_right (le_abs_self _) hsum).trans
        ((mul_le_mul_of_nonneg_left (add_le_add hd' h') (abs_nonneg _)).trans_eq (by dsimp only [E₁,J]; ring)))
    have hElo (t : ℝ) (ht : t ∈ Icc 0 T) : seqNorm 0 (V t) ≤ E₀*a := by
      have H := hVE 1 le_rfl t ht
      have hr := ((hVr t ht).square 1).norm_mono (by norm_num : (0:ℝ) ≤ 1)
      have hD : Dsp 2 ≤ Dlow*a := hD2.trans (mul_le_mul_of_nonneg_left ha' hDL)
      have hMaj₀ := hAd.sum_c
      simp only [Nat.cast_one,show (1:ℝ)+1 = 2 by norm_num] at H
      calc
        _ ≤ _ := hr
        _ ≤ _ := H
        _ ≤ |CE 1| * (Dlow*a+BE*(Dlow*a)) := by
          have hmaj₀ : 0 ≤ ∑' j, freqWeight j ^ (2:ℝ) * major j :=
            tsum_nonneg fun j ↦ mul_nonneg (Real.rpow_nonneg (freqWeight_pos j).le _) (hAd.nonneg_c hzero j)
          have hsum := add_nonneg (hDsp₀ 2) (mul_nonneg hmaj₀ (hDsp₀ 2))
          apply (mul_le_mul_of_nonneg_right (le_abs_self (CE 1)) hsum).trans
          exact mul_le_mul_of_nonneg_left (add_le_add hD
            (mul_le_mul hMaj₀ hD (hDsp₀ _) hBE)) (abs_nonneg _)
        _ = _ := by dsimp only [E₀]; ring
    have hsZ : pathSeminorm hL hT (12+c n) z.1 ≤ μ^(c n) := by
      exact (hZhi (p := 12+c n) (by dsimp only [c]; omega)).trans
        (by rw [hμc]; linarith [div_nonneg hDhi ha.le])
    have hsD : dataNorm hT (12+c n) d ≤ a*μ^(c n) :=
      (hNhi (p := 12+c n) (by dsimp only [c]; omega)).trans
        (by rw [hμid]; exact le_add_of_nonneg_right (mul_nonneg (by positivity) ha.le))
    have haμ : 0 ≤ a*μ^(c n) := by positivity
    have hEnd (t : ℝ) (ht : t ∈ Icc 0 T) : seqNorm 0 (V t) ≤ E n*a ∧
        seqNorm (c n) (V t) ≤ E n*a*μ^(c n) :=
      ⟨(hElo t ht).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) ha.le),
        (hEhi t ht).trans (by rw [mul_assoc (E n) a]; exact mul_le_mul_of_nonneg_right (le_max_right E₀ (E₁ n)) haμ)⟩
    have hh := hTime n ha hμ hδ₁ hz' hsZ (hlow.le.trans ha') hsD
      hS hS' hA hM' hQ' (hP (gradeOrder n) (gradeOrder_gt n)) hV' (hODE _ (gradeOrder_gt n)) hEnd
    change pathSeminorm hL hT (m n) w₁.1 ≤ _
    rw [pathSeminorm_apply,← hμid]
    refine (pathNorm_le_of_mixed_bound hT _ (B := Real.sqrt L*(max 1 L⁻¹)^(m n)*BT n*a*μ^(c n))
      (fun j p hj t ht ↦ ?_)).trans_eq (by dsimp only [CFinal]; ring)
    have hpow : L⁻¹^p ≤ (max 1 L⁻¹)^(m n) :=
      (pow_le_pow_left₀ (inv_nonneg.mpr hL.le) (le_max_right _ _) _).trans
        (pow_le_pow_right₀ (le_max_left _ _) (by omega))
    exact ((hwmix j p t ht).1.trans (mul_le_mul
      (mul_le_mul_of_nonneg_left hpow (Real.sqrt_nonneg _)) (hh j p hj t ht)
      (seqNorm_nonneg _ _) (by positivity))).trans_eq (by ring)
  have hlim : ∀ ε > 0, graphSeminorm hL hT n w₁ ≤ CFinal n * (Dhi+(1+Z)*(Dlo+ε)) :=
    fun ε hε ↦ hTimeE (Dlo+ε) (by linarith) (by linarith)
  have hcont : Continuous (fun ε : ℝ ↦ CFinal n * (Dhi+(1+Z)*(Dlo+ε))) := by fun_prop
  have he := ge_of_tendsto ((hcont.continuousAt (x := (0:ℝ))).continuousWithinAt (s := Ioi (0 : ℝ)).tendsto)
    (eventually_mem_nhdsWithin.mono fun ε hε ↦ hlim ε hε)
  simpa [Dhi,Dlo,Z] using he

end GPFilament
