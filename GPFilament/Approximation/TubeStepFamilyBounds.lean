/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.TubeStepStage
public import GPFilament.Approximation.CurveStepFamilySource
public import GPFilament.Approximation.CurveStepFamilyInterpolation
import GPFilament.Approximation.ParamJetCalculus
import GPFilament.Approximation.ChartForcingInputs
import GPFilament.Approximation.ChartForcingGradient
public import GPFilament.Approximation.InnerResidualVortexDrift

/-! # Joint bounds for the outer factors and the axis source -/

@[expose] public noncomputable section

open Set Metric Function ContinuousLinearMap GLSolvability
open scoped ContDiff

namespace GPFilament.TubeStep

open SymbolCalculus PhaseKernel ProfileUpdate WaveResidual InnerField TubeComparison

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
local notation "TubeQ" => ℝ × (ℝ × P)

open CurveStep

theorem family_axis_symbol (M : ℕ → ℝ) (n : ℕ) :
    ∃ C ≥ 0, ∀ {V : Set P} {T B : ℝ} {γ : ℝ → ℝ × P → ℝ³}
    {F : P → ℝ³ → ℝ → ℝ},
      IsOpen V → 0 < T → IsBoundedFamily n M (Icc 0 T ×ˢ V) γ →
      IsSmoothSlabFamily V T F → 0 ≤ B →
      OnJets V n F (HasSlabBound T n B) →
      IsSymbol n (C*B) 0 (uSet (Icc 0 T ×ˢ V)) univ
        (fun v _ ↦ F v.2.2 (γ v.1 v.2) v.2.1) := by
  obtain ⟨J,hJ,hJet⟩ := boundedFamily_jetBound (H := ℝ × P) (E := ℝ³) n M
  refine ⟨ChartForcing.compositionBound n J * (2:ℝ)^n,by unfold ChartForcing.compositionBound; positivity,?_⟩
  intro V T B γ F ho hT hγ hF hB hFB
  have hK := (uniqueDiffOn_Icc hT).prod ho.uniqueDiffOn
  have h := ChartForcing.phaseComposition hK (family_wave_jet hT ho hB hF hFB) (hJet hγ)
  rw [← mul_assoc] at h
  exact frozen_symbol (uniqueDiffOn_univ.prod hK) isOpen_univ h

theorem slab_family_rate_bound {V : Set P} {T B : ℝ} {n : ℕ} {a : P → ℝ³ → ℝ → ℝ}
    (ho : IsOpen V) (hT : 0 < T) (ha : IsSmoothSlabFamily V T a)
    (h : ∀ j ≤ n, ∀ p ∈ V, ∀ v : Fin j → P, (∀ i, ‖v i‖ ≤ 1) →
      HasSlabBound T n B (slabRate T (paramJet V a j v p))) :
    OnJets V n (fun p ↦ slabRate T (a p)) (HasSlabBound T n B) := by
  intro j hj p hp v hv
  have H := h j hj p hp v hv
  have E : EqOn (uncurry (paramJet V (fun p ↦ slabRate T (a p)) j v p))
      (uncurry (slabRate T (paramJet V a j v p))) (univ ×ˢ Icc 0 T) :=
    fun z hz ↦ paramJet_slabRate ha ho hT j v hp z.1 hz.2
  exact ⟨H.1,fun k hk x t ht ↦ by
    rw [E.iteratedFDerivWithin k (show (x,t) ∈ (univ : Set ℝ³) ×ˢ Icc 0 T from ⟨mem_univ _,ht⟩)]
    exact H.2 k hk x t ht⟩

theorem family_wave_zero {V : Set P} {q m : ℕ} {ε T A B B' : ℝ}
    {F H a b : P → ℝ³ → ℝ → ℝ} (h : IsOuterWaveFamily V q ε T m A B B' F H a b)
    (p : P) (hp : p ∈ V) : IsOuterWave ε T m A B B' (F p) (H p) (a p) (b p) := by
  have E (f : P → ℝ³ → ℝ → ℝ) : paramJet V f 0 Fin.elim0 p = f p := by
    funext x t
    simp [paramJet,iteratedFDerivWithin_zero_apply]
  simpa only [E] using h 0 (Nat.zero_le _) p hp Fin.elim0 (fun i ↦ i.elim0)

theorem wave_value_mono {T ε A A₁ B B' : ℝ} {m : ℕ} {F H a b : ℝ³ → ℝ → ℝ}
    (h : IsOuterWave ε T m A B B' F H a b) (hA : A ≤ A₁) :
    IsOuterWave ε T m A₁ B B' F H a b := by
  have hs {f} (H : HasSlabBound T m A f) : HasSlabBound T m A₁ f :=
    ⟨H.1.trans hA,fun j hj x t ht ↦ (H.2 j hj x t ht).trans hA⟩
  have hq {f} (H : HasSobolevBound T m A f) : HasSobolevBound T m A₁ f :=
    ⟨H.1.trans hA,fun j hj t ht ↦ ⟨(H.2 j hj t ht).1, (H.2 j hj t ht).2.trans (pow_le_pow_left₀ H.1 hA 2)⟩⟩
  exact ⟨h.smooth,h.initial,h.wave,h.amplitude,hs h.value,
    fun j ↦ ⟨hs (h.gradient j).1,hq (h.gradient j).2⟩,⟨hs h.rate.1,hq h.rate.2⟩,
    h.size,h.size_rate⟩

theorem family_defect_error {w : ℝ → ℝ} (hw : IsVortexProfile w) (n : ℕ) :
    ∃ C ≥ 0, ∀ {T R ε B : ℝ} {K : Set P} {e : TubeQ → ℝ²},
      UniqueDiffOn ℝ (Icc 0 T ×ˢ K) → 5 ≤ R → 0 ≤ ε →
      JetBound n (uSet (Icc 0 T ×ˢ K)) e B →
      IsFieldSymbol w n (C*ε*B) (-1) 0 (uSet (Icc 0 T ×ˢ K)) R
        (fun v y ↦ Complex.I*ε*fderiv ℝ (vortex w) y (e v)) := by
  obtain ⟨C₀,hC₀,hCore⟩ := core_fixed_symbol (Q := TubeQ)
    ((hw.toGL.contDiff_vortex.fderiv_right (by simp))) n
  obtain ⟨C₁,hC₁,hExt⟩ := vortex_derivative_symbols (Q := TubeQ) hw n
  obtain ⟨C₂,hPatch⟩ := IsFieldSymbol.of_core (Q := TubeQ) hw n (-1) 0
  let L : (ℝ² →L[ℝ] ℂ) →L[ℝ] ℝ² →L[ℝ] ℂ := ContinuousLinearMap.id ℝ _
  let D := max C₁ (‖L‖*2^n*C₀)
  refine ⟨max 0 C₂*D,by positivity,?_⟩
  intro T R ε B K e hK hR hε he
  let S := uSet (Icc 0 T ×ˢ K)
  let V : Set ℝ² := {y | 3 < ‖y‖ ∧ ‖y‖ < R}
  have hS : UniqueDiffOn ℝ S := uniqueDiffOn_univ.prod hK
  have hV : IsOpen V :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hB := he.nonneg
  have hD : 0 ≤ D := hC₁.trans (le_max_left _ _)
  let f (v : TubeQ) (y : ℝ²) := Complex.I*fderiv ℝ (vortex w) y (e v)
  have hN : ‖((Complex.I • ContinuousLinearMap.id ℝ ℂ))‖ ≤ 1 := by
    refine opNorm_le_bound _ zero_le_one fun z ↦ ?_
    change ‖Complex.I*z‖ ≤ 1*‖z‖
    rw [norm_mul,Complex.norm_I]
  have hY := (Envelope.ofSymbol (hCore hS)).bilinear hS isOpen_ball L
    (Envelope.ofSymbol (frozen_symbol hS isOpen_ball he))
  have hfr : IsSymbol n (D*B) 0 S (ball 0 5) f := by
    have H := hY.linear hS isOpen_ball ((Complex.I • ContinuousLinearMap.id ℝ ℂ))
    refine Envelope.toSymbol (H.mono (fun y _ ↦ ?_))
    simp only [Real.rpow_zero,mul_one]
    calc
      _ ≤ ‖L‖*2^n*C₀*B := by
        simpa [mul_assoc] using mul_le_of_le_one_left
          (show 0 ≤ ‖L‖*2^n*C₀*B by positivity) hN
      _ ≤ D*B := mul_le_mul_of_nonneg_right
        (show ‖L‖*2^n*C₀ ≤ D from le_max_right C₁ _) hB
  have ⟨hfP,hfA⟩ := hExt hS hV (fun _ hy ↦ hy.1) hB (frozen_symbol hS hV he)
  have weaken {p q : ℝ} {g : TubeQ → ℝ² → ℝ} (hp : p ≤ q) (h : IsSymbol n (C₁*B) p S V g) :
      IsSymbol n (D*B) q S V g := by
    apply Envelope.toSymbol ((Envelope.ofSymbol h).mono ?_)
    intro y hy
    exact mul_le_mul (mul_le_mul_of_nonneg_right (le_max_left _ _) hB)
      (Real.rpow_le_rpow_of_exponent_le (one_le_scale y) hp)
      (Real.rpow_nonneg (scale_pos y).le _) (mul_nonneg hD hB)
  have hfP' : IsSymbol n (D*B) (-1) S V (fun v y ↦ (psi w (f v) y).re) :=
    weaken (by norm_num : (0:ℝ)-3 ≤ -1) hfP
  have hfA' : IsSymbol n (D*B) 0 S V (fun v y ↦ (psi w (f v) y).im) :=
    weaken (by norm_num : (0:ℝ)-1 ≤ 0) hfA
  have hf := hPatch hS (mul_nonneg hD hB) hR hfr hfP' hfA'
  let sm := ε • ContinuousLinearMap.id ℝ ℂ
  have hsm : ‖sm‖ = ε := by
    simp [sm,norm_smul,Real.norm_of_nonneg hε]
  have hBudget : ‖sm‖ * (C₂*(D*B)) ≤ max 0 C₂*D*ε*B := by
    rw [hsm]
    calc
      _ = C₂*(D*ε*B) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)).trans_eq (by ring)
  have H (v : TubeQ) (y : ℝ²) : Complex.I*ε*fderiv ℝ (vortex w) y (e v) = (ε:ℂ)*f v y := by
    unfold f
    ring
  refine ⟨?_,?_,?_⟩
  · exact symbol_congr ((SymbolCalculus.linear sm hS isOpen_ball hf.core).mono le_rfl hBudget)
      (fun p _ ↦ (H p.1 p.2).symm)
  · refine symbol_congr ((SymbolCalculus.linear (ε • ContinuousLinearMap.id ℝ ℝ)
      hS (annulus_open R) hf.phase).mono le_rfl ?_) (fun p _ ↦ ?_)
    · simpa [norm_smul,Real.norm_of_nonneg hε,hsm] using hBudget
    · change ε*(f p.1 p.2/(Complex.I*vortex w p.2)).re =
        ((Complex.I*ε*fderiv ℝ (vortex w) p.2 (e p.1))/(Complex.I*vortex w p.2)).re
      calc
        _ = ((ε:ℂ)*(f p.1 p.2/(Complex.I*vortex w p.2))).re := by simp [Complex.mul_re]
        _ = _ := by rw [H,← mul_div_assoc]
  · refine symbol_congr ((SymbolCalculus.linear (ε • ContinuousLinearMap.id ℝ ℝ)
      hS (annulus_open R) hf.amplitude).mono le_rfl ?_) (fun p _ ↦ ?_)
    · simpa [norm_smul,Real.norm_of_nonneg hε,hsm] using hBudget
    · change ε*(f p.1 p.2/(Complex.I*vortex w p.2)).im =
        ((Complex.I*ε*fderiv ℝ (vortex w) p.2 (e p.1))/(Complex.I*vortex w p.2)).im
      calc
        _ = ((ε:ℂ)*(f p.1 p.2/(Complex.I*vortex w p.2))).im := by simp [Complex.mul_im]
        _ = _ := by rw [H,← mul_div_assoc]

theorem family_outer_ambient {V : Set P} {T A B D : ℝ} {n : ℕ} {a b : P → ℝ³ → ℝ → ℝ}
    (hT : 0 < T) (hu : UniqueDiffOn ℝ V) (hA : 0 < A)
    (ha : IsSmoothSlabFamily V T a)
    (haB : ∀ j, 1 ≤ j → j ≤ n+2 → ∀ x ∈ V ×ˢ univ ×ˢ Icc 0 T,
      ‖iteratedFDerivWithin ℝ j (fun z : P × ℝ³ × ℝ ↦ a z.1 z.2.1 z.2.2)
        (V ×ˢ univ ×ˢ Icc 0 T) x‖ ≤ D)
    (hb : JetBound (n+2) (univ ×ˢ (Icc 0 T ×ˢ V)) (uncurry (ambientPhase b)) B) :
    let K := Icc 0 T ×ˢ (V ×ˢ Icc 0 A)
    let F (x : ℝ³) (p : ℝ × (P × ℝ)) := Complex.I * a p.2.1 x p.1 - b p.2.1 x p.1
    ContDiffOn ℝ ∞ (uncurry F) (univ ×ˢ K) ∧
      (∀ j ≤ n+1, ∀ z ∈ (univ : Set ℝ³) ×ˢ K,
        ‖iteratedFDerivWithin ℝ j (uncurry fun x v ↦ (F x v).re) (univ ×ˢ K) z‖ ≤ B) ∧
      (∀ j, 1 ≤ j → j ≤ n+2 → ∀ z ∈ (univ : Set ℝ³) ×ˢ K,
        ‖iteratedFDerivWithin ℝ j (uncurry F) (univ ×ˢ K) z‖ ≤ D+B) := by
  intro K F
  let L : (ℝ³ × (ℝ × (P × ℝ))) →L[ℝ] (ℝ³ × (ℝ × P)) :=
    (fst ℝ ℝ³ _).prod (((fst ℝ ℝ _).prod ((fst ℝ P ℝ).comp (snd ℝ ℝ _))).comp (snd ℝ ℝ³ _))
  have hL : ‖L‖ ≤ 1 := by
    refine L.opNorm_le_bound zero_le_one fun x ↦ ?_
    change max ‖x.1‖ (max ‖x.2.1‖ ‖x.2.2.1‖) ≤ 1 * max ‖x.1‖ (max ‖x.2.1‖ (max ‖x.2.2.1‖ ‖x.2.2.2‖))
    rw [one_mul]
    exact max_le_max le_rfl (max_le_max le_rfl (le_max_left _ _))
  let S := (univ : Set ℝ³) ×ˢ K
  let S₀ := (univ : Set ℝ³) ×ˢ (Icc 0 T ×ˢ V)
  have hS : UniqueDiffOn ℝ S := uniqueDiffOn_univ.prod
    ((uniqueDiffOn_Icc hT).prod (hu.prod (uniqueDiffOn_Icc hA)))
  have hS₀ : UniqueDiffOn ℝ S₀ := uniqueDiffOn_univ.prod ((uniqueDiffOn_Icc hT).prod hu)
  have hm : MapsTo L S S₀ := fun _ hz ↦ ⟨hz.1,hz.2.1,hz.2.2.1⟩
  let a₀ := uncurry (ambientPhase a)
  have ha₀ : ContDiffOn ℝ ∞ a₀ S₀ := by
    refine ha.comp (show ContDiffOn ℝ ∞ (fun x : ℝ³ × (ℝ × P) ↦ (x.2.2,x.1,x.2.1)) S₀ by fun_prop)
      (fun x hx ↦ ⟨hx.2.2,hx.1,hx.2.1⟩)
  have ha' := ha₀.comp L.contDiff.contDiffOn hm
  let b₀ := uncurry (ambientPhase b)
  have hb' : JetBound (n+2) S (b₀ ∘ L) B := hb.affine L.toContinuousAffineMap hS₀ hS hm hL
  have ha'B (j : ℕ) (hj : 1 ≤ j) (hj' : j ≤ n+2) (x : ℝ³ × (ℝ × (P × ℝ))) (hx : x ∈ S) :
      ‖iteratedFDerivWithin ℝ j (a₀ ∘ L) S x‖ ≤ D := by
    have H := affine_iterated_bound (n := j) L.toContinuousAffineMap hS₀ hS hm hx (ha₀.of_le (by simp))
    exact H.trans ((mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hL)).trans
      (ambient_phase_positive hT hu ha haB j hj hj' _ (hm hx)))
  let I₀ : ℝ →L[ℝ] ℂ := Complex.I • Complex.ofRealCLM
  have hI : ‖I₀‖ ≤ 1 := by
    refine I₀.opNorm_le_bound zero_le_one fun x ↦ ?_
    change ‖Complex.I * (x : ℂ)‖ ≤ 1 * ‖x‖
    simp
  have hR : ‖Complex.ofRealCLM‖ ≤ 1 := by
    refine Complex.ofRealCLM.opNorm_le_bound zero_le_one fun x ↦ ?_
    simp
  have eF : uncurry F = I₀ ∘ (a₀ ∘ L) - Complex.ofRealCLM ∘ (b₀ ∘ L) := rfl
  refine ⟨eF ▸ (I₀.contDiff.comp_contDiffOn ha').sub
    (Complex.ofRealCLM.contDiff.comp_contDiffOn hb'.smooth),?_,?_⟩
  · intro j hj z hz
    have he : (uncurry fun x v ↦ (F x v).re) = -(b₀ ∘ L) := by
      funext z
      simp [F,L,b₀,ambientPhase,Complex.mul_re,uncurry]
    rw [he]
    change ‖iteratedFDerivWithin ℝ j (-(b₀ ∘ L)) S z‖ ≤ B
    rw [iteratedFDerivWithin_neg_apply hS hz,norm_neg]
    exact hb'.bound j (by omega) z hz
  · intro j hj hj' z hz
    rw [eF]
    change ‖iteratedFDerivWithin ℝ j (I₀ ∘ (a₀ ∘ L) - Complex.ofRealCLM ∘ (b₀ ∘ L)) S z‖ ≤ D+B
    rw [iteratedFDerivWithin_sub_apply
      ((I₀.contDiff.comp_contDiffOn ha' z hz).of_le (by simp))
      ((Complex.ofRealCLM.contDiff.comp_contDiffOn hb'.smooth z hz).of_le (by simp)) hS hz]
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · exact (I₀.norm_iteratedFDerivWithin_comp_left (ha' z hz) hS hz (by simp)).trans
        ((mul_le_of_le_one_left (norm_nonneg _) hI).trans (ha'B j hj hj' z hz))
    · exact (Complex.ofRealCLM.norm_iteratedFDerivWithin_comp_left (hb'.smooth z hz) hS hz (by simp)).trans
        ((mul_le_of_le_one_left (norm_nonneg _) hR).trans (hb'.bound j hj' z hz))

theorem family_outer_phase_add {V : Set P} {T A η : ℝ} {a α : P → ℝ³ → ℝ → ℝ}
    {n : ℕ} (hT : 0 < T) (ho : IsOpen V) (hη : A ≤ η)
    (hα : IsSmoothSlabFamily V T α)
    (hαB : ∀ j, 1 ≤ j → j ≤ n+2 → ∀ x ∈ V ×ˢ univ ×ˢ Icc 0 T,
      ‖iteratedFDerivWithin ℝ j (fun z : P × ℝ³ × ℝ ↦ α z.1 z.2.1 z.2.2)
          (V ×ˢ univ ×ˢ Icc 0 T) x‖ ≤ η)
    (haRaw : JetBound (n+2) (V ×ˢ univ ×ˢ Icc 0 T) (fun z : P × ℝ³ × ℝ ↦ a z.1 z.2.1 z.2.2)
      ((2:ℝ)^(n+2)*A)) :
    ∀ j, 1 ≤ j → j ≤ n+2 → ∀ x ∈ V ×ˢ univ ×ˢ Icc 0 T,
      ‖iteratedFDerivWithin ℝ j (fun z : P × ℝ³ × ℝ ↦ (α+a) z.1 z.2.1 z.2.2)
          (V ×ˢ univ ×ˢ Icc 0 T) x‖ ≤ ((2:ℝ)^(n+2)+1)*η := by
  intro j hj hj' x hx
  change ‖iteratedFDerivWithin ℝ j
    ((fun z : P × ℝ³ × ℝ ↦ α z.1 z.2.1 z.2.2) + (fun z ↦ a z.1 z.2.1 z.2.2))
    (V ×ˢ univ ×ˢ Icc 0 T) x‖ ≤ _
  rw [iteratedFDerivWithin_add_apply ((hα x hx).of_le (by simp))
    ((haRaw.smooth x hx).of_le (by simp))
    (ho.uniqueDiffOn.prod (uniqueDiffOn_univ.prod (uniqueDiffOn_Icc hT))) hx]
  exact (norm_add_le _ _).trans ((add_le_add (hαB j hj hj' x hx)
    ((haRaw.bound j hj' x hx).trans (mul_le_mul_of_nonneg_left hη (by positivity)))).trans_eq (by ring))


theorem family_tube_radius {ρ dI dC dW dO dF : ℝ} (hρ : 0 < ρ)
    (hI : 0 < dI) (hC : 0 < dC) (hW : 0 < dW) (hO : 0 < dO) (hF : 0 < dF) :
    ∃ d > 0, d ≤ 1/2 ∧ d ≤ ρ ∧ d ≤ dI ∧ d ≤ dC ∧ d ≤ dW ∧ d ≤ dO ∧ d ≤ dF := by
  refine ⟨min (min (1/2) ρ) (min dI (min dC (min dW (min dO dF)))), ?_, ?_⟩
  · exact lt_min (lt_min (by norm_num) hρ) (lt_min hI (lt_min hC (lt_min hW (lt_min hO hF))))
  · exact ⟨(min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
      (min_le_right _ _).trans (min_le_left _ _),
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)),
      (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))),
      (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_left _ _)))),
      (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_right _ _))))⟩

theorem tube_square_le {ε : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1) : ε^2 ≤ ε^(5/4:ℝ) := by
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_ge hε hε₁ (by norm_num)

theorem tube_quarter_ge {ε : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1) : ε ≤ ε^(1/4:ℝ) := by
  simpa only [Real.rpow_one] using
    Real.rpow_le_rpow_of_exponent_ge hε hε₁ (by norm_num : (1/4:ℝ) ≤ 1)

theorem tube_scaled_delta {ε δ d : ℝ} (hε : 0 < ε) (hδ : δ ≤ d) : ε*(δ/ε) ≤ d := by
  have H : ε*(δ/ε) = δ := by field_simp [hε.ne']
  rwa [H]

theorem family_outer_budget {ε G C D β : ℝ} (hε : 0 ≤ ε) (hεle : ε^2 ≤ ε^(5/4:ℝ))
    (hPow : ε^(5/4:ℝ) ≤ ε) (hG : 0 ≤ G) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hβ : β ≤ ε^2*G) :
    let η := ε^(5/4:ℝ)*G
    let V := ((3*D+1)*C+1)*G
    C*(2*D*ε^2*G) ≤ ε^2*V ∧ C*(η+D*β) ≤ ε*V ∧
      C*((D+1)*η+2*D*ε^2*G) ≤ ε*V ∧ C*ε*((D+1)*η+2*D*ε^2*G) ≤ ε^2*V := by
  intro η V
  have H := mul_le_mul_of_nonneg_left (hεle.trans hPow) (by positivity : 0 ≤ 2*C*D*G)
  have H' := mul_le_mul_of_nonneg_left hPow (by positivity : 0 ≤ C*(D+1)*G)
  have Hβ := mul_le_mul_of_nonneg_left hβ (by positivity : 0 ≤ C*D)
  have H₀ := mul_le_mul_of_nonneg_left (hεle.trans hPow) (by positivity : 0 ≤ C*D*G)
  have H₁ := mul_le_mul_of_nonneg_left hPow (by positivity : 0 ≤ C*G)
  have H₂ : C*((D+1)*η+2*D*ε^2*G) ≤ ε*V := by
    dsimp [η,V]
    nlinarith only [H,H',mul_nonneg hε hG]
  refine ⟨?_,?_,H₂,?_⟩
  · dsimp [V]
    nlinarith only [show 0 ≤ ε^2*G by positivity, show 0 ≤ C*ε^2*G by positivity,
      show 0 ≤ C*D*ε^2*G by positivity]
  · dsimp [η,V]
    nlinarith only [Hβ,H₀,H₁,mul_nonneg hε hG,show 0 ≤ C*D*G*ε by positivity]
  · convert mul_le_mul_of_nonneg_left H₂ hε using 1 <;> ring

end GPFilament.TubeStep
