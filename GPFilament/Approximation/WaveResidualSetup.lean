/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.WaveResidualPhaseJets

@[expose] public noncomputable section

open Set Metric Function
open scoped ContDiff InnerProductSpace

namespace GPFilament.WaveResidual

open ProfileUpdate SymbolCalculus

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

def realMaterial (ε c : ℝ) (γ e₁ e₂ : ℝ → ℝ × P → ℝ³) (f : P → ℝ³ → ℝ → ℝ)
    (v : ℝ × (ℝ × P)) (y : ℝ²) : ℝ :=
  f v.2.2 (materialPoint ε γ e₁ e₂ v y) (c*v.2.1)

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
theorem realMaterial_eq (ε c : ℝ) (γ e₁ e₂ : ℝ → ℝ × P → ℝ³) (f : P → ℝ³ → ℝ → ℝ) :
    realMaterial ε c γ e₁ e₂ f =
      pulled ε γ e₁ e₂ (fun x (p : ℝ × P) ↦ f p.2 x (c*p.1)) := rfl

theorem fast_smooth_physical {ε c T : ℝ} (hc : c = ε*|Real.log ε|/√2) (hc₀ : 0 < c) (hT : 0 < T)
    {K : Set P} (hK : UniqueDiffOn ℝ K) {a : P → ℝ³ → ℝ → ℝ}
    (h : ContDiffOn ℝ ∞ (uncurry fun x (p : ℝ × P) ↦ a p.2 x (c*p.1)) (univ ×ˢ (Icc 0 T ×ˢ K)))
    {q : P} (hq : q ∈ K) :
    ContDiffOn ℝ ∞ (uncurry (fastDeriv ε (c*T) (a q))) (univ ×ˢ Icc 0 (c*T)) := by
  let F (x : ℝ³) (p : ℝ × P) := a p.2 x (c*p.1)
  let S := Icc 0 T ×ˢ K
  let A (p : ℝ³ × ℝ) : ℝ³ × (ℝ × P) := (p.1,(p.2/c,q))
  have hA : ContDiff ℝ ∞ A := by unfold A; fun_prop
  have hm : MapsTo A (univ ×ˢ Icc 0 (c*T)) (univ ×ˢ S) := by
    intro p hp
    exact ⟨mem_univ _,⟨div_nonneg hp.2.1 hc₀.le,
      (div_le_iff₀ hc₀).mpr (by simpa [mul_comm] using hp.2.2)⟩,hq⟩
  refine ((fastMap_smooth ((uniqueDiffOn_Icc hT).prod hK) h).comp hA.contDiffOn hm).congr (fun z hz ↦ ?_)
  have H := fastMap_eq hc hc₀ hT hK h (hm hz).2 z.1
  change fastDeriv ε (c*T) (a q) z.1 z.2 = fastMap F S z.1 (z.2/c,q)
  rw [H]
  congr 1
  change z.2 = c * (z.2/c)
  field_simp [hc₀.ne']

structure MaterialPhaseJets (k : ℕ) (K : Set P) (V : Set ℝ²) (ε A C : ℝ)
    (a : Family P) : Prop where
  value : IsSymbol k (C*A) 0 (uSet K) V a
  gap : IsSymbol k (C*ε*A) 1 (uSet K) V (fun v y ↦ a v y-a v 0)
  normal : ∀ i, IsSymbol k (C*ε*A) 0 (uSet K) V (normalDeriv i a)
  normal_gap : ∀ i, IsSymbol k (C*ε^2*A) 1 (uSet K) V
    (fun v y ↦ normalDeriv i a v y-normalDeriv i a v 0)

theorem MaterialPhaseJets.restrict {k : ℕ} {K : Set P} {U V : Set ℝ²} {ε A C : ℝ} {a : Family P}
    (h : MaterialPhaseJets k K U ε A C a) (hV : IsOpen V) (hVU : V ⊆ U) :
    MaterialPhaseJets k K V ε A C a :=
  ⟨restrict_normal h.value hV hVU,restrict_normal h.gap hV hVU,
    fun j ↦ restrict_normal (h.normal j) hV hVU,fun j ↦ restrict_normal (h.normal_gap j) hV hVU⟩

theorem MaterialPhaseJets.mono {k k' : ℕ} {K : Set P} {V : Set ℝ²} {ε A C C' : ℝ} {a : Family P}
    (h : MaterialPhaseJets k K V ε A C a) (hk : k' ≤ k) (hε : 0 ≤ ε) (hA : 0 ≤ A) (hC : C ≤ C') :
    MaterialPhaseJets k' K V ε A C' a :=
  ⟨h.value.mono hk (mul_le_mul_of_nonneg_right hC hA),
    h.gap.mono hk (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC hε) hA),
    fun j ↦ (h.normal j).mono hk (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC hε) hA),
    fun j ↦ (h.normal_gap j).mono hk (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hC (sq_nonneg ε)) hA)⟩

def complexCast (f : ℝ × P → ℝ² → ℝ) : Family P := fun v y ↦ f v y

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
theorem normal_cast (f : ℝ × P → ℝ² → ℝ) {v : ℝ × P} {y : ℝ²}
    (hf : DifferentiableAt ℝ (f v) y) (j : Fin 2) :
    normalDeriv j (complexCast f) v y = (fderiv ℝ (f v) y (EuclideanSpace.single j 1) : ℂ) :=
  congrArg (fun L : ℝ² →L[ℝ] ℂ ↦ L (EuclideanSpace.single j 1))
    (Complex.ofRealCLM.hasFDerivAt.comp y hf.hasFDerivAt).fderiv

theorem material_phase_pair {L m : ℝ} (hL : 0 < L) (hm : 0 < m) (M : ℕ → ℝ) (k : ℕ) :
    ∃ C ≥ 0, ∀ {ε c R T d A : ℝ} {K : Set P} {lam : ℝ × P → ℝ}
      {γ e₁ e₂ : ℝ → ℝ × P → ℝ³} {a : P → ℝ³ → ℝ → ℝ},
      c = ε*|Real.log ε|/√2 → 0 < c → 0 < T → Convex ℝ (Icc 0 T ×ˢ K) →
      UniqueDiffOn ℝ (Icc 0 T ×ˢ K) → d ≤ 1 → 0 < ε → ε ≤ 1 → ε*R ≤ d →
      0 ≤ A → IsTubeFamily L (k+3) M m (Icc 0 T ×ˢ K) lam γ e₁ e₂ →
      let S : Set (ℝ × P) := Icc 0 T ×ˢ K
      let F (x : ℝ³) (v : ℝ × P) := a v.2 x (c*v.1)
      ContDiffOn ℝ ∞ (uncurry F) (univ ×ˢ S) →
      (∀ j ≤ k+3, ∀ v ∈ uSet S, ∀ y ∈ ball (0:ℝ²) R,
        ‖iteratedFDerivWithin ℝ j (uncurry F) (univ ×ˢ S) (materialPoint ε γ e₁ e₂ v y,v.2)‖ ≤ A) →
      MaterialPhaseJets k S (ball 0 R) ε A C (complexCast (realMaterial ε c γ e₁ e₂ a)) ∧
        MaterialPhaseJets k S (ball 0 R) ε A C
          (complexCast (realMaterial ε c γ e₁ e₂ (fun q ↦ fastDeriv ε (c*T) (a q)))) := by
  obtain ⟨C,hC,H⟩ := phase_pullback_jets (P := ℝ × P) hL hm M k
  refine ⟨C,hC,?_⟩
  intro ε c R T d A K lam γ e₁ e₂ a hc hc₀ hT hConv hUnique hd hε hε₁ hdR hA hframe S' F' Fsmooth hF
  let S := Icc 0 T ×ˢ K
  let U := uSet S
  let V := ball (0:ℝ²) R
  let F (x : ℝ³) (p : ℝ × P) := a p.2 x (c*p.1)
  have hS : UniqueDiffOn ℝ U := uniqueDiffOn_univ.prod hUnique
  have hLoc (f : ℝ³ → ℝ × P → ℝ) (hf : ContDiffOn ℝ ∞ (uncurry f) (univ ×ˢ S))
      (hb : ∀ j ≤ k+2, ∀ v ∈ U, ∀ y ∈ V,
        ‖iteratedFDerivWithin ℝ j (uncurry f) (univ ×ˢ S) (materialPoint ε γ e₁ e₂ v y,v.2)‖ ≤ A) :
      MaterialPhaseJets k S V ε A C (complexCast (pulled ε γ e₁ e₂ f)) := by
    obtain ⟨h₀,h₁,h₂⟩ := H hConv hUnique hd hε hε₁ hdR hA hframe hf hb
    have H₀ := SymbolCalculus.linear Complex.ofRealCLM hS isOpen_ball h₀
    have H₁ := SymbolCalculus.linear Complex.ofRealCLM hS isOpen_ball h₁
    have he (v : ℝ × (ℝ × P)) (hv : v ∈ U) (y : ℝ²) (hy : y ∈ V) (i : Fin 2) :
        normalDeriv i (complexCast (pulled ε γ e₁ e₂ f)) v y =
          (normalEvaluation (E := ℝ) i γ e₁ e₂ ε S f v y : ℂ) := by
      have hh := smooth_section_left h₀.smooth hv
      exact (normal_cast _ ((hh.differentiableOn (by simp) y hy).differentiableAt
        (isOpen_ball.mem_nhds hy)) i).trans (congrArg Complex.ofReal (normalEvaluation_eq hf hv.2 ε y i))
    refine ⟨?_,?_,fun i ↦ ?_,fun i ↦ ?_⟩
    · rw [Complex.ofRealCLM_norm,one_mul] at H₀
      exact symbol_congr H₀ (fun _ _ ↦ rfl)
    · simpa only [Complex.ofRealCLM_norm,one_mul,Complex.ofRealCLM_apply,Complex.ofReal_sub,complexCast] using H₁
    · have HE := SymbolCalculus.linear Complex.ofRealCLM hS isOpen_ball (h₂ i).1
      rw [Complex.ofRealCLM_norm,one_mul] at HE
      exact symbol_congr HE (fun z hz ↦ (he z.1 hz.1 z.2 hz.2 i).symm)
    · have HE := SymbolCalculus.linear Complex.ofRealCLM hS isOpen_ball (h₂ i).2
      rw [Complex.ofRealCLM_norm,one_mul] at HE
      refine symbol_congr HE (fun z hz ↦ ?_)
      have hR : 0 < R := (norm_nonneg _).trans_lt (mem_ball_zero_iff.mp hz.2)
      change ((normalEvaluation (E := ℝ) i γ e₁ e₂ ε S f z.1 z.2 - normalEvaluation (E := ℝ) i γ e₁ e₂ ε S f z.1 0 : ℝ) : ℂ) = _
      rw [Complex.ofReal_sub,← he z.1 hz.1 z.2 hz.2 i,← he z.1 hz.1 0 (mem_ball_self hR) i]
      rfl
  refine ⟨hLoc F Fsmooth (fun j hj ↦ hF j (by omega)),?_⟩
  have H' := hLoc (fastMap F S) (fastMap_smooth hUnique Fsmooth) (fun j hj v hv y hy ↦
    (fastMap_jet hUnique Fsmooth hv.2 _ j).trans (hF (j+1) (by omega) v hv y hy))
  have hEq : EqOn (uncurry (complexCast (pulled ε γ e₁ e₂ (fastMap F S))))
      (uncurry (complexCast (realMaterial ε c γ e₁ e₂ (fun q ↦ fastDeriv ε (c*T) (a q))))) (U ×ˢ V) :=
    fun z hz ↦ congrArg Complex.ofReal (fastMap_eq hc hc₀ hT (parameter_unique hT.le hUnique)
      Fsmooth hz.1.2 (materialPoint ε γ e₁ e₂ z.1 z.2))
  have hdEq (v : ℝ × (ℝ × P)) (hv : v ∈ U) (i : Fin 2) (y : ℝ²) (hy : y ∈ V) :
      normalDeriv i (complexCast (pulled ε γ e₁ e₂ (fastMap F S))) v y =
        normalDeriv i (complexCast (realMaterial ε c γ e₁ e₂ (fun q ↦ fastDeriv ε (c*T) (a q)))) v y :=
    D_congr isOpen_ball hEq (1,0) (.normal i) (x := (v,y)) ⟨hv,hy⟩
  refine ⟨symbol_congr H'.value hEq,symbol_congr H'.gap (fun z hz ↦ ?_),
    fun i ↦ symbol_congr (H'.normal i) (fun z hz ↦ hdEq z.1 hz.1 i z.2 hz.2),
    fun i ↦ symbol_congr (H'.normal_gap i) (fun z hz ↦ ?_)⟩
  · have hR : 0 < R := (norm_nonneg _).trans_lt (mem_ball_zero_iff.mp hz.2)
    exact congrArg₂ (· - ·) (hEq (x := z) hz) (hEq (x := (z.1,0)) ⟨hz.1,mem_ball_self hR⟩)
  · have hR : 0 < R := (norm_nonneg _).trans_lt (mem_ball_zero_iff.mp hz.2)
    exact congrArg₂ (· - ·) (hdEq z.1 hz.1 i z.2 hz.2) (hdEq z.1 hz.1 i 0 (mem_ball_self hR))

/-- The frozen normal jet of the material phase is the spatial gradient on
the filament projected onto the normal frame and multiplied by `ε`. -/
theorem leading_normal_jet {ε c T : ℝ}
    {K : Set P} {γ e₁ e₂ : ℝ → ℝ × P → ℝ³} {a : P → ℝ³ → ℝ → ℝ}
    (hs : ContDiffOn ℝ ∞ (uncurry fun x (p : ℝ × P) ↦ a p.2 x (c*p.1))
      (univ ×ˢ (Icc 0 T ×ˢ K)))
    {v : ℝ × (ℝ × P)} (hv : v ∈ uSet (Icc 0 T ×ˢ K)) (j : Fin 2) :
    normalDeriv j (complexCast (realMaterial ε c γ e₁ e₂ a)) v 0 =
      ((ε*⟪gradient (a v.2.2 · (c*v.2.1)) (γ v.1 v.2), ![e₁ v.1 v.2,e₂ v.1 v.2] j⟫_ℝ : ℝ) : ℂ) := by
  let F (x : ℝ³) (p : ℝ × P) := a p.2 x (c*p.1)
  have hn : ContDiff ℝ ∞ (pulled ε γ e₁ e₂ F v) := by
    have hF : ContDiff ℝ ∞ (F · v.2) := by
      rw [← contDiffOn_univ]
      exact hs.comp (contDiff_id.prodMk contDiff_const).contDiffOn (fun _ _ ↦ ⟨mem_univ _,hv.2⟩)
    apply hF.comp
    unfold tubePoint
    fun_prop
  rw [show (realMaterial ε c γ e₁ e₂ a) = pulled ε γ e₁ e₂ F from rfl,
    normal_cast _ (hn.differentiable (by simp) 0), normalEvaluation_eq hs hv.2 ε 0 j]
  unfold normalEvaluation
  rw [spatialMap_eq hs hv.2]
  simp only [smul_zero,tubePoint,PiLp.zero_apply,zero_smul,add_zero,smul_eq_mul]
  change ((ε*fderiv ℝ (F · v.2) (γ v.1 v.2) (![e₁ v.1 v.2,e₂ v.1 v.2] j) : ℝ) : ℂ) = _
  rw [inner_gradient_left]

end GPFilament.WaveResidual
