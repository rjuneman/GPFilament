/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.Elliptic
public import GPFilament.Approximation.SeedCurveGram
import GPFilament.Approximation.TubeStepPhase
import GPFilament.Approximation.TubeStepResidual
import GPFilament.Approximation.InnerFieldSymbol
import GPFilament.Approximation.TubeComparisonBackground

/-! # The cut slow batch and its residual in physical time -/

@[expose] public noncomputable section

open Set Metric Function Filter InnerProductSpace
open scoped ContDiff InnerProductSpace Laplacian

namespace GPFilament.SeedCurve

open PhaseKernel ProfileUpdate SymbolCalculus WaveResidual InnerField TubeComparison TubeStep

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

theorem stageResidual_congr {w : ℝ → ℝ} {K : Set P} {V : Set ℝ²}
    {op : TubeCoefficients P} {κ κ' Ξ Ξ' : Family P}
    (hV : IsOpen V) (hk : EqOn (fun z : (ℝ × P) × ℝ² ↦ Complex.exp (κ z.1 z.2))
      (fun z ↦ Complex.exp (κ' z.1 z.2)) (uSet K ×ˢ V))
    (hx : EqOn (uncurry Ξ) (uncurry Ξ') (uSet K ×ˢ V))
    {v : ℝ × P} (hv : v ∈ uSet K) {y : ℝ²} (hy : y ∈ V) :
    stageResidual w op K κ Ξ v y = stageResidual w op K κ' Ξ' v y := by
  let f (v : ℝ × P) (y : ℝ²) := Complex.exp (κ v y)*innerFactor w (Ξ v) y
  let g (v : ℝ × P) (y : ℝ²) := Complex.exp (κ' v y)*innerFactor w (Ξ' v) y
  have he : EqOn (uncurry f) (uncurry g) (uSet K ×ˢ V) := by
    intro z hz
    change Complex.exp (κ z.1 z.2)*innerFactor w (Ξ z.1) z.2 =
      Complex.exp (κ' z.1 z.2)*innerFactor w (Ξ' z.1) z.2
    have H := hx hz
    have H' := hk hz
    change Ξ z.1 z.2 = Ξ' z.1 z.2 at H
    simp only [innerFactor,logPart,H,H']
  have hlap : (Δ (f v)) y = (Δ (g v)) y :=
    (laplacian_congr_nhds (f₁ := f v) (f₂ := g v) (eventually_of_mem (hV.mem_nhds hy)
      (fun z hz ↦ he (x := (v,z)) ⟨hv,hz⟩))).self_of_nhds
  have hd (i : Direction) : D K op.τ i f v y = D K op.τ i g v y :=
    D_congr hV he op.τ i (x := (v,y)) ⟨hv,hy⟩
  have hdd (i j : Direction) :
      D K op.τ i (D K op.τ j f) v y = D K op.τ i (D K op.τ j g) v y :=
    D_congr hV (D_congr hV he op.τ j) op.τ i (x := (v,y)) ⟨hv,hy⟩
  have hop : op.apply K f v y = op.apply K g v y := by
    have Htime : paramDeriv K op.τ f v y = paramDeriv K op.τ g v y := hd .time
    have Ha : alongDeriv f v y = alongDeriv g v y := hd .along
    have Haa : alongDeriv (alongDeriv f) v y = alongDeriv (alongDeriv g) v y := hdd .along .along
    unfold TubeCoefficients.apply
    rw [hlap,Htime,Ha,Haa]
    simp only [show ∀ j, alongDeriv (normalDeriv j f) v y = alongDeriv (normalDeriv j g) v y from
      fun j ↦ hdd .along (.normal j),
      show ∀ j k, normalDeriv j (normalDeriv k f) v y = normalDeriv j (normalDeriv k g) v y from
        fun j k ↦ hdd (.normal j) (.normal k),
      show ∀ j, normalDeriv j f v y = normalDeriv j g v y from fun j ↦ hd (.normal j)]
  have hf : f v y = g v y := he (x := (v,y)) ⟨hv,hy⟩
  have hκ : Complex.exp (κ v y) = Complex.exp (κ' v y) := hk (x := (v,y)) ⟨hv,hy⟩
  have hΞ : Ξ v y = Ξ' v y := hx (x := (v,y)) ⟨hv,hy⟩
  change (op.apply K f v y + (1-‖f v y‖^2 : ℝ)*f v y) /
      Complex.exp (κ v y+logPart w (Ξ v) y) =
    (op.apply K g v y + (1-‖g v y‖^2 : ℝ)*g v y) /
      Complex.exp (κ' v y+logPart w (Ξ' v) y)
  rw [hop,hf,Complex.exp_add,Complex.exp_add,hκ]
  simp only [logPart,hΞ]

theorem cut_slow_symbol {w : ℝ → ℝ} (n : ℕ) :
    ∃ C ≥ 0, ∀ {K : Set P} {B R : ℝ} {f : Family P}, UniqueDiffOn ℝ K → 20 ≤ R → 0 ≤ B →
      IsFieldSymbol w n B 0 0 (uSet K) R f →
      IsFieldSymbol w n (C*B) 0 0 (uSet K) R (cutProfile R f) := by
  obtain ⟨A,hA,hCut⟩ := matching_envelope (Q := ℝ × P) n
  let C := (2:ℝ)^n*A
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  intro K B R f hK hR hB h
  have hS : UniqueDiffOn ℝ (uSet K) := uniqueDiffOn_univ.prod hK
  have hV := TubeComparison.annulus_open R
  have hVR : TubeComparison.annulus R ⊆ ball 0 R := fun _ hy ↦ mem_ball_zero_iff.mpr hy.2
  have hc := (hCut hR hS isOpen_ball (ball_subset_ball (by linarith : 5 ≤ R))).ofReal hS isOpen_ball
  have hc' := hCut hR hS hV hVR
  have core := hc.mul hS isOpen_ball (Envelope.ofSymbol h.core)
  have tail {f : (ℝ × P) → ℝ² → ℝ} (hf : IsSymbol n B 0 (uSet K) (TubeComparison.annulus R) f) :
      IsSymbol n (C*B) 0 (uSet K) (TubeComparison.annulus R)
        (fun v y ↦ matchingCutoff (R/2) y*f v y) := by
    let L : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.mul ℝ ℝ
    refine Envelope.toSymbol ((Envelope.bilinear hS hV L hc' (Envelope.ofSymbol hf)).mono ?_)
    intro y hy
    rw [Real.rpow_zero,mul_one,mul_one]
    rw [show ‖L‖*(2:ℝ)^n*A*B = ‖L‖*(C*B) by dsimp [C]; ring]
    exact mul_le_of_le_one_left (by positivity) (ContinuousLinearMap.opNorm_mul_le ℝ ℝ)
  refine ⟨Envelope.toSymbol (core.mono (fun _ _ ↦ by simp only [Real.rpow_zero,mul_one,C]; exact le_rfl)),?_ ,?_⟩
  · exact symbol_congr (tail h.phase) (fun z hz ↦ by
      change matchingCutoff (R/2) z.2 * (GLSolvability.psi w (f z.1) z.2).re =
        (GLSolvability.psi w (cutProfile R f z.1) z.2).re
      simp only [GLSolvability.psi,cutProfile,mul_div_assoc,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero])
  · exact symbol_congr (tail h.amplitude) (fun z hz ↦ by
      change matchingCutoff (R/2) z.2 * (GLSolvability.psi w (f z.1) z.2).im =
        (GLSolvability.psi w (cutProfile R f z.1) z.2).im
      simp only [GLSolvability.psi,cutProfile,mul_div_assoc,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero])

theorem seed_batch {w : ℝ → ℝ} (hw : IsVortexProfile w) {J : ℕ} (hJ : 2 ≤ J) (m : ℕ) :
    ∃ (m' p q : ℕ) (C D : ℝ), m ≤ m' ∧ 0 < C ∧ 0 < D ∧
      ∀ {K : Set P} {G ε R L : ℝ} {op : TubeCoefficients P} {κ Ξ : Family P},
        IsStageScale G ε R K → C*G^p*ε ≤ 1 → IsSmallOperator m' G ε K R op → op.σ = 0 →
        IsSmallBackground w m' G ε K R κ Ξ → IsStagePeriodic op K R L κ Ξ →
        IsFieldSymbol w m' (ε^2*G) (-2) 0 (uSet K) R (stageResidual w op K κ Ξ) →
        (∀ j, IsSymbol m' (ε^3*G) 0 (uSet K) univ
          (fun v (_ : ℝ²) ↦ cutoffMoment w R (stageResidual w op K κ Ξ v) j)) →
        ∃ Θ : Family P, (∀ v, Θ v 0 = 0) ∧ (∀ s t y, Θ (s+L,t) y = Θ (s,t) y) ∧
          (∀ v y, 15/32*R ≤ ‖y‖ → Θ v y = 0) ∧
          IsFieldSymbol w m (ε^2*(D*G^q)) 0 0 (uSet K) R Θ ∧
          IsSmallBackground w m (D*G^q) ε K R κ (Ξ+Θ) ∧
          IsFieldSymbol w m ((D*G^q)*ε^(J+1)) (J-3) (J-1) (uSet K) R
            (stageResidual w op K κ (Ξ+Θ)) := by
  classical
  obtain ⟨k,p,C,hSlow⟩ := slow_batch hw hJ m
  obtain ⟨A,hA,hCut⟩ := cut_slow_symbol (P := P) (w := w) m
  let m' := max k m
  let S := 1 + max C 0 + A * max C 0
  let D := 1 + S
  let q := max 1 (p+1)
  have hS : 0 < S := by dsimp [S]; positivity
  have hC₀ : C ≤ max C 1 := le_max_left _ _
  have hC₁ : max C 1 > 0 := zero_lt_one.trans_le (le_max_right _ _)
  have hD₀ : 0 < D := by dsimp [D]; linarith
  refine ⟨m',p,q,max C 1,D,le_max_right _ _,hC₁,hD₀,?_⟩
  intro K G ε R L op κ Ξ hs hGate hop hσ hBg hPer hE hMom
  have hG := hs.scales.1
  have hε := hs.scales.2.1
  have hR := hs.scales.2.2.2.1
  have hk : k ≤ m' := le_max_left _ _
  have hm : m ≤ m' := le_max_right _ _
  have hGate' : C*G^p*ε ≤ 1 := (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hC₀ (by positivity)) hε.le).trans hGate
  obtain ⟨φ,_,hZero,hPeriodic,hφ,hErr⟩ := hSlow hs hGate'
    (small_operator_mono hk le_rfl hε.le hop) hσ (small_background_mono hk le_rfl hε.le hBg)
    (field_mono hE hk le_rfl) (fun j ↦ (hMom j).mono hk le_rfl)
  let Θ (v : ℝ × P) (y : ℝ²) := if v.2 ∈ K then cutProfile R φ v y else 0
  have hEq : ∀ v ∈ uSet K, ∀ y, Θ v y = cutProfile R φ v y := fun v hv y ↦ ite_eq_left hv.2
  have hφ' := hCut hs.unique hR (by positivity) (field_mono hφ le_rfl (show C*G^p*ε^2 ≤ max C 0*G^p*ε^2 by
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) (sq_nonneg _)))
  have hΘ : IsFieldSymbol w m (ε^2*(S*G^p)) 0 0 (uSet K) R Θ := by
    refine field_congr (field_mono hφ' le_rfl ?_) (by linarith) (fun v hv y _ ↦ (hEq v hv y).symm)
    calc
      _ = ε^2*(A*max C 0)*G^p := by ring
      _ ≤ ε^2*S*G^p := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (show A * max C 0 ≤ S by dsimp [S]; linarith [le_max_right C 0])
          (sq_nonneg ε)) (pow_nonneg (zero_le_one.trans hG) _)
      _ = _ := mul_assoc _ _ _
  have hDg : S*G^p ≤ D*G^q := mul_le_mul (by dsimp [D]; linarith)
    (pow_le_pow_right₀ hG (by unfold q; omega)) (by positivity) hD₀.le
  refine ⟨Θ,?_ ,?_ ,?_ ,field_mono hΘ le_rfl (mul_le_mul_of_nonneg_left hDg (sq_nonneg _)),?_ ,?_⟩
  · intro v
    by_cases hv : v.2 ∈ K <;> simp [Θ,hv,cutProfile,hZero v]
  · intro s t y
    by_cases ht : t ∈ K
    · simp [Θ,ht,cutProfile,hPeriodic L hPer s t ht y]
    · simp [Θ,ht]
  · intro v y hy
    by_cases ht : v.2 ∈ K
    · simp [Θ,ht,cutProfile,Matching.cutoff_zero (by linarith : 0 < R/2)
        (by linarith : 15/16 * (R/2) ≤ ‖y‖)]
    · simp [Θ,ht]
  · have hKor : IsFieldSymbol w m (ε*(S*G^(p+1))) 0 (-1) (uSet K) R Θ := by
      have h := hΘ.amplitude.weaken (p' := -1) (by positivity) (by linarith : 0 ≤ R)
        (fun y hy ↦ mem_ball_zero_iff.mpr hy.2)
      have hEpsR := hs.scales.2.2.2.2.1
      have hRate : ε^2*(S*G^p)*(1+R)^max ((0:ℝ)-(-1)) 0 ≤ ε*(S*G^(p+1)) := by
        rw [show max ((0:ℝ)-(-1)) 0 = 1 by norm_num,Real.rpow_one,pow_succ]
        calc
          _ = ε*(S*G^p)*(ε*(1+R)) := by ring
          _ ≤ _ := (mul_le_mul_of_nonneg_left hEpsR (by positivity)).trans_eq (by ring)
      exact ⟨hΘ.core.mono le_rfl
        ((le_mul_of_one_le_right (by positivity : 0 ≤ ε^2*(S*G^p)) (by linarith : 1 ≤ 1+R)).trans
          (by simpa only [show max ((0:ℝ)-(-1)) 0 = 1 by norm_num,Real.rpow_one] using hRate)),
        hΘ.phase.mono le_rfl
          ((le_mul_of_one_le_right (by positivity : 0 ≤ ε^2*(S*G^p)) (by linarith : 1 ≤ 1+R)).trans
            (by simpa only [show max ((0:ℝ)-(-1)) 0 = 1 by norm_num,Real.rpow_one] using hRate)),
        h.mono le_rfl hRate⟩
    have H := small_background_mono hm le_rfl hε.le hBg
    have hSum := field_add (uniqueDiffOn_univ.prod hs.unique) H.correction hKor
    have hRate : G + S*G^(p+1) ≤ D*G^q := by
      calc
        _ ≤ G^q + S*G^q := add_le_add
          (by simpa only [pow_one] using pow_le_pow_right₀ hG (le_max_left 1 (p+1)))
          (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hG (le_max_right 1 (p+1))) hS.le)
        _ = _ := by dsimp [D]; ring
    have H' := small_background_mono le_rfl (le_trans (le_add_of_nonneg_right (by positivity)) hRate) hε.le H
    exact ⟨H'.smooth,H'.modulus,H'.normal,H'.along,H'.param,
      field_mono hSum le_rfl (by rw [← mul_add]; gcongr)⟩
  · have hB : C*G^p ≤ D*G^q := by
      refine (mul_le_mul_of_nonneg_right ?_ (pow_nonneg (zero_le_one.trans hG) p)).trans hDg
      dsimp [S]
      linarith [le_max_left C 0,mul_nonneg hA (le_max_right C 0)]
    refine field_congr (field_mono hErr le_rfl (mul_le_mul_of_nonneg_right hB (by positivity)))
      (by linarith) (fun v hv y hy ↦ ?_)
    have he : EqOn (uncurry (Ξ+cutProfile R φ)) (uncurry (Ξ+Θ)) (uSet K ×ˢ ball 0 R) :=
      fun z hz ↦ by change Ξ z.1 z.2 + _ = Ξ z.1 z.2 + _; rw [hEq z.1 hz.1]
    exact stageResidual_congr isOpen_ball (fun _ _ ↦ rfl) he hv hy

end GPFilament.SeedCurve
