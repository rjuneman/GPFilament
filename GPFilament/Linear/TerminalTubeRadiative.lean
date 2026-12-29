/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.TerminalTubeCoreProfiles
public import GPFilament.Linear.TerminalTubeModulusCombine
import GPFilament.Approximation.ModulationTime
import GPFilament.Linear.TerminalTubeRates
import GPFilament.Approximation.TubeComparisonBackground

/-! # The seed and accumulated batches in the slow terminal coordinates -/

@[expose] public noncomputable section

open Set Metric Function
open scoped ContDiff

namespace GPFilament.TerminalTube

open PhaseKernel ProfileUpdate InnerField SymbolCalculus

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "H" => ℝ × ℝ²
local notation "U" => Set.prod (univ : Set ℝ) (ball (0 : ℝ²) 9)

theorem radiative_jets {w : ℝ → ℝ} (hw : IsVortexProfile w) :
    ∃ B ≥ 0, ∀ {T T' c ε R A G : ℝ} {m : ℕ},
      0 < T → 0 < T' → 0 < c → c*T' = T → 0 < ε → ε ≤ 1 → c⁻¹ ≤ 2*ε⁻¹ →
      24 ≤ R → ε*R ≤ 1 → 0 ≤ A → 1 ≤ G → 5 ≤ m → IsStageScale G ε R (Icc 0 T') →
      ∀ {f g : (ℝ × ℝ) → ℝ² → ℂ},
      IsFieldSymbol w m (ε^2*G) 0 0 (uSet (Icc 0 T)) R f →
      IsSplitSymbol w m (A*ε^(9/4:ℝ)) ε (uSet (Icc 0 T')) R g →
      let f' (p : H) (t : ℝ) := f (p.1,t) p.2
      let g' (p : H) (t : ℝ) := g (p.1,t/c) p.2
      let W := GLSolvability.vortex w
      let V := profileAnnulus R
      TimeJets T U 3 f' (B*G*ε^2) (B*G*ε^2) (B*G*ε^2) ∧
      TimeJets T U 3 g' (B*A*G*ε^(9/4:ℝ)) (B*A*G*ε^(5/4:ℝ)) (B*A*G*ε^(1/4:ℝ)) ∧
      ContDiffOn ℝ ∞ (uncurry (fun p y ↦ f p y / W y)) (uSet (Icc 0 T) ×ˢ V) ∧
      ContDiffOn ℝ ∞ (uncurry (fun p y ↦ g (p.1,p.2/c) y / W y)) (uSet (Icc 0 T) ×ˢ V) ∧
      (∀ i k q, i+k ≤ 3 → q ≤ 2 → ∀ s t, t ∈ Icc 0 T → ∀ y : ℝ², 4 ≤ ‖y‖ → ‖y‖ < R →
        ‖tubeJet T (fun s y t ↦ f (s,t) y / W y) i k q s y t‖ ≤ 2*G*ε^2*‖y‖^(-(i:ℝ))) ∧
      ∀ i k q, i+k ≤ 3 → q ≤ 2 → ∀ s t, t ∈ Icc 0 T → ∀ y : ℝ², 4 ≤ ‖y‖ → ‖y‖ < R →
        ‖tubeJet T (fun s y t ↦ g (s,t/c) y / W y) i k q s y t‖ ≤
          if q=0 then (3*(2*A))*ε^2*‖y‖^(-(i:ℝ)) else (8*(2*A))*ε^(9/4-q:ℝ)*
            (‖y‖^(-2-i:ℝ)+(if i=0 then 1 else ε*‖y‖^(1-i:ℝ))) := by
  obtain ⟨B,hB,hCore⟩ := core_complex_symbol hw 5
  obtain ⟨C,hSplit⟩ := IsSplitSymbol.sum (w := w) 5
  let D := max B (4*B * |C|)
  refine ⟨D,hB.trans (le_max_left _ _),?_⟩
  intro T T' c ε R A G m hT hT' hc hcT hε he₁ hInv hR heR hA hG hm hs f g hf hg f' g' W V
  have hG₀ := zero_le_one.trans hG
  have hD₀ : 0 ≤ D := hB.trans (le_max_left _ _)
  have hg₅ : IsSplitSymbol w 5 (A*ε^(9/4:ℝ)) ε (uSet (Icc 0 T')) R g := by
    obtain ⟨a,b,h,ha,hb⟩ := hg
    exact ⟨a,b,h,TubeComparison.field_mono ha hm le_rfl,TubeComparison.field_mono hb hm le_rfl⟩
  have hF := hCore hT (by positivity : 0 ≤ ε^2*G) (by norm_num : (0:ℝ) ≤ 1)
    le_rfl (by linarith : 9 ≤ R) (TubeComparison.field_mono hf hm le_rfl)
  have hG₁ := hSplit hs (by positivity : 0 ≤ A*ε^(9/4:ℝ)) hg₅
  have hC : C*G*(A*ε^(9/4:ℝ)) ≤ |C| * G * (A*ε^(9/4:ℝ)) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self C) hG₀) (by positivity)
  have hG₂ := TubeComparison.field_mono hG₁ le_rfl hC
  have hGG := hCore hT' (by positivity : 0 ≤ |C| *G*(A*ε^(9/4:ℝ))) (by norm_num : (0:ℝ) ≤ 1)
    (by norm_num : (-1:ℝ) ≤ 0) (by linarith : 9 ≤ R) hG₂
  have hfJ := core_symbol_timeJets hT hT (by norm_num : (0:ℝ)<1) (by rw [one_mul])
    (by positivity : 0 ≤ B*(ε^2*G)) hF
  have hfJ' : TimeJets T U 3 f' (B*(ε^2*G)) (B*(ε^2*G)) (B*(ε^2*G)) := by
    simpa only [inv_one,one_pow,one_mul,div_one,f'] using hfJ
  have hgJ := core_symbol_timeJets hT hT' hc hcT (by positivity : 0 ≤ B*(|C| *G*(A*ε^(9/4:ℝ)))) hGG
  have hDB : B ≤ D := le_max_left _ _
  have hDC : 4*B * |C| ≤ D := le_max_right _ _
  have hSeed : B*(ε^2*G) ≤ D*G*ε^2 := by
    have hh := mul_le_mul_of_nonneg_right hDB (by positivity : 0 ≤ ε^2*G)
    linarith only [show D*G*ε^2 = D*(ε^2*G) by ring,hh]
  have hFast (q : ℕ) (hq : q ≤ 2) :
      c⁻¹^q*(B*(|C| *G*(A*ε^(9/4:ℝ)))) ≤ D*A*G*ε^(9/4-q:ℝ) := by
    have hq' : (2:ℝ)^q ≤ 4 := by
      simpa only [show (2:ℝ)^2=4 by norm_num] using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hq
    have hd : (2:ℝ)^q * (B * |C|) ≤ D := (mul_le_mul_of_nonneg_right hq' (by positivity)).trans
      (hDC.trans' (by ring_nf; exact le_rfl))
    calc
      _ = (B * |C| *G*A)*(c⁻¹^q*ε^(9/4:ℝ)) := by ring
      _ ≤ (B * |C| *G*A)*((2:ℝ)^q*ε^(9/4-q:ℝ)) :=
        mul_le_mul_of_nonneg_left (fast_cost_le hc hε hInv q) (by positivity)
      _ = ((2:ℝ)^q*(B * |C|))*(A*G*ε^(9/4-q:ℝ)) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_right hd (by positivity)).trans_eq (by ring)
  have hFast₀ := hFast 0 (by decide)
  have hFast₁ := hFast 1 (by decide)
  have hFast₂ := hFast 2 le_rfl
  simp only [pow_zero,one_mul,Nat.cast_zero,sub_zero] at hFast₀
  simp only [pow_one,Nat.cast_one,show (9/4:ℝ)-1=5/4 by norm_num] at hFast₁
  simp only [Nat.cast_ofNat,show (9/4:ℝ)-2=1/4 by norm_num] at hFast₂
  have hU (T : ℝ) (hT : 0 < T) := (uniqueDiffOn_univ (𝕜 := ℝ) (E := ℝ)).prod (uniqueDiffOn_Icc hT)
  have hfs := ratio_symbol hw (hU T hT) (by positivity : 0 ≤ ε^2*G) (le_refl (0:ℝ)) hf
  have hgs := ratio_symbol hw (hU T' hT') (by positivity : 0 ≤ |C| *G*(A*ε^(9/4:ℝ)))
    (by norm_num : (-1:ℝ) ≤ 0) hG₂
  have hNorm : ‖Complex.ofRealCLM‖+‖Complex.I • Complex.ofRealCLM‖ = 2 := by
    simp [norm_smul,Complex.ofRealCLM_norm]
    norm_num
  have hgr : ContDiffOn ℝ ∞ (uncurry (fun p y ↦ g (p.1,p.2/c) y / W y)) (uSet (Icc 0 T) ×ˢ V) :=
    hgs.smooth.comp (f := fun p : (ℝ × ℝ) × ℝ² ↦ ((p.1.1,p.1.2/c),p.2))
      (((contDiff_fst.comp contDiff_fst).prodMk ((contDiff_snd.comp contDiff_fst).div_const c)).prodMk
        contDiff_snd).contDiffOn
      (fun p hp ↦ ⟨⟨hp.1.1,ModulationTime.div_mem hc hcT hp.1.2⟩,hp.2⟩)
  refine ⟨hfJ'.mono hSeed hSeed hSeed,hgJ.mono hFast₀ hFast₁ hFast₂,hfs.smooth,hgr,?_,?_⟩
  · intro i k q hik hq s t ht y hr hy
    have hyV : y ∈ V := ⟨by linarith,hy⟩
    have hSym := symbol_mixed_bound hT (profileAnnulus_open R) hfs ht hyV (by omega : i+k+q ≤ m) (s := s)
    rw [hNorm,zero_sub] at hSym
    exact hSym.trans ((mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos (by linarith : 0 < ‖y‖) (by linarith : ‖y‖ ≤ 1+‖y‖)
        (neg_nonpos.mpr (Nat.cast_nonneg _))) (by positivity)).trans_eq (by ring))
  · simpa only [hNorm] using batch_ratio_jets hw hT hT' hc hcT hε he₁ hInv hA heR hm hg

end GPFilament.TerminalTube
