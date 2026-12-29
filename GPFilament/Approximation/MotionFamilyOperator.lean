/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Phase.Quantitative
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Analysis.Calculus.FDeriv.CompCLM

/-! # Differentiating a family of inverses with loss of derivatives -/

@[expose] public noncomputable section

open Set Filter Function ContinuousLinearMap Asymptotics
open scoped ContDiff Topology

set_option maxSynthPendingDepth 8

namespace GPFilament.MotionFamily

open PhaseKernel

structure Scale (W : Type) [AddCommGroup W] [Module ℝ W] where
  E : ℕ → Type
  normed : ∀ i, NormedAddCommGroup (E i)
  space : ∀ i, NormedSpace ℝ (E i)
  complete : ∀ i, CompleteSpace (E i)
  jet : ∀ i, W →ₗ[ℝ] E i
  dense : ∀ i, DenseRange (jet i)
  lower : ∀ {i j}, i ≤ j → E j →L[ℝ] E i
  lower_jet : ∀ {i j} (h : i ≤ j) w, lower h (jet j w) = jet i w
  lower_norm : ∀ {i j} (h : i ≤ j), ‖lower h‖ ≤ 1

attribute [instance] Scale.normed Scale.space Scale.complete

variable {P X Y Z W : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [AddCommGroup W] [Module ℝ W] {K : Set P}

structure FiniteBound (n : ℕ) (K : Set P) (f : P → X) (C : ℝ) : Prop where
  nonneg : 0 ≤ C
  smooth : ContDiffOn ℝ (n : ℕ∞ω) f K
  bound : ∀ j ≤ n, ∀ p ∈ K, ‖iteratedFDerivWithin ℝ j f K p‖ ≤ C

namespace FiniteBound

theorem mono {n : ℕ} {f : P → X} {A B : ℝ} (h : FiniteBound n K f A) (hAB : A ≤ B) :
    FiniteBound n K f B :=
  ⟨h.nonneg.trans hAB,h.smooth,fun j hj p hp ↦ (h.bound j hj p hp).trans hAB⟩

theorem clm {n : ℕ} {f : P → X} {A : ℝ} (hK : UniqueDiffOn ℝ K) (h : FiniteBound n K f A)
    (F : X →L[ℝ] Y) : FiniteBound n K (F ∘ f) (‖F‖*A) :=
  ⟨mul_nonneg (norm_nonneg _) h.nonneg,F.contDiff.comp_contDiffOn h.smooth,fun j hj x hx ↦
    (F.norm_iteratedFDerivWithin_comp_left (h.smooth x hx) hK hx (by exact_mod_cast hj)).trans
      (mul_le_mul_of_nonneg_left (h.bound j hj x hx) (norm_nonneg _))⟩

theorem bilinear {n : ℕ} {f : P → X} {g : P → Y} {A B : ℝ} (hK : UniqueDiffOn ℝ K)
    (F : X →L[ℝ] Y →L[ℝ] Z) (hf : FiniteBound n K f A) (hg : FiniteBound n K g B) :
    FiniteBound n K (fun x ↦ F (f x) (g x)) (‖F‖*(2:ℝ)^n*A*B) := by
  refine ⟨by positivity [hf.nonneg,hg.nonneg],(F.contDiff.comp_contDiffOn hf.smooth).clm_apply hg.smooth,?_⟩
  intro j hj x hx
  have hj' : (j : ℕ∞ω) ≤ n := by exact_mod_cast hj
  refine (bilinear_iterated_bound F hK hx (hf.smooth.of_le hj') (hg.smooth.of_le hj')
    hf.nonneg hg.nonneg (fun i hi ↦ hf.bound i (hi.trans hj) x hx)
    (fun i hi ↦ hg.bound i (hi.trans hj) x hx)).trans ?_
  gcongr <;> first | exact hf.nonneg | exact hg.nonneg | norm_num

theorem derivative {n : ℕ} {f : P → X} {A : ℝ} (hK : UniqueDiffOn ℝ K)
    (h : FiniteBound (n+1) K f A) : FiniteBound n K (fderivWithin ℝ f K) A := by
  refine ⟨h.nonneg,h.smooth.fderivWithin hK (by simp),?_⟩
  intro j hj x hx
  rw [norm_iteratedFDerivWithin_fderivWithin hK hx]
  exact h.bound (j+1) (by omega) x hx

end FiniteBound

namespace Scale

variable (J : Scale W)

def Extends {i j : ℕ} (a : W →ₗ[ℝ] W) (F : J.E j →L[ℝ] J.E i) : Prop :=
  ∀ w, F (J.jet j w) = J.jet i (a w)

theorem eq_on_dense {i j : ℕ} {F G : J.E j →L[ℝ] J.E i}
    (h : ∀ w, F (J.jet j w) = G (J.jet j w)) : F = G :=
  ContinuousLinearMap.ext (fun x ↦ isClosed_property (J.dense j) (isClosed_eq F.continuous G.continuous) h x)

def extend (i j : ℕ) (a : W →ₗ[ℝ] W) : J.E j →L[ℝ] J.E i :=
  ((J.jet i).comp a).extendOfNorm (J.jet j)

theorem extend_spec {i j : ℕ} {a : W →ₗ[ℝ] W} {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ w, ‖J.jet i (a w)‖ ≤ B * ‖J.jet j w‖) :
    J.Extends a (J.extend i j a) ∧ ‖J.extend i j a‖ ≤ B :=
  ⟨LinearMap.extendOfNorm_eq (J.dense j) ⟨B,h⟩,
    LinearMap.opNorm_extendOfNorm_le (J.dense j) hB h⟩

theorem extend_larger {i j k : ℕ} (hjk : j ≤ k) {a : W →ₗ[ℝ] W} {F : J.E j →L[ℝ] J.E i}
    (h : J.Extends a F) : J.Extends a (F.comp (J.lower hjk)) := by
  intro w
  rw [ContinuousLinearMap.comp_apply,J.lower_jet,h]

theorem extend_larger_norm {i j k : ℕ} (hjk : j ≤ k) (F : J.E j →L[ℝ] J.E i) :
    ‖F.comp (J.lower hjk)‖ ≤ ‖F‖ :=
  (F.opNorm_comp_le _).trans (mul_le_of_le_one_right (norm_nonneg _) (J.lower_norm hjk))

end Scale

/-- Composition can be differentiated in its first factor when that factor vanishes
and the second factor is continuous at the point. -/
theorem hasFDerivWithinAt_comp_zero {a : P → Y →L[ℝ] Z} {b : P → X →L[ℝ] Y}
    {d : P →L[ℝ] Y →L[ℝ] Z} {x : P} (ha : HasFDerivWithinAt a d K x)
    (h₀ : a x = 0) (hb : ContinuousWithinAt b K x) :
    HasFDerivWithinAt (fun y ↦ (a y).comp (b y))
      ((ContinuousLinearMap.compL ℝ X Y Z).flip (b x) |>.comp d) K x := by
  have hd := ((ContinuousLinearMap.compL ℝ X Y Z).flip (b x)).comp_hasFDerivWithinAt ha
  have hz : (fun y ↦ (a y).comp (b y) - (a y).comp (b x)) =o[𝓝[K] x] fun y ↦ y-x := by
    have hda : a =O[𝓝[K] x] fun y ↦ y-x := by
      simpa only [h₀,sub_zero] using ha.isBigO_sub
    obtain ⟨C,hC,hlim⟩ := hda.exists_nonneg
    rw [Asymptotics.isLittleO_iff]
    intro ε hε
    have hr : 0 < ε/(C+1) := div_pos hε (by linarith)
    have hdb : ∀ᶠ y in 𝓝[K] x, ‖b y-b x‖ < ε/(C+1) := by
      have H : b ⁻¹' Metric.ball (b x) (ε/(C+1)) ∈ 𝓝[K] x :=
        hb (Metric.ball_mem_nhds (b x) hr)
      filter_upwards [H] with y hy
      simpa only [dist_eq_norm] using Metric.mem_ball.mp hy
    have hCr : C*(ε/(C+1)) ≤ ε := by
      rw [← mul_div_assoc,div_le_iff₀ (by linarith : 0 < C+1)]
      nlinarith
    filter_upwards [hlim.bound,hdb] with y hy hy'
    rw [← comp_sub]
    calc
      _ ≤ ‖a y‖ * ‖b y-b x‖ := (a y).opNorm_comp_le _
      _ ≤ (C*‖y-x‖)*(ε/(C+1)) := mul_le_mul hy hy'.le (norm_nonneg _) (by positivity)
      _ = (C*(ε/(C+1)))*‖y-x‖ := by ring
      _ ≤ ε*‖y-x‖ := mul_le_mul_of_nonneg_right hCr (norm_nonneg _)
  rw [hasFDerivWithinAt_iff_isLittleO] at hd ⊢
  refine (hd.add hz).congr_left (fun y ↦ ?_)
  change (a y).comp (b x) - (a x).comp (b x) - _ + ((a y).comp (b y) - (a y).comp (b x)) =
    (a y).comp (b y) - (a x).comp (b x) - _
  abel

/-- Uniform loss and operator bounds suffice to differentiate the inverse identity
at lower orders of the scale. -/
def inverseLoss (a : ℕ → ℕ → ℕ) (s : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0,i => max (s i) (s (a 0 (s i)))
  | n+1,i => max (s i) (inverseLoss a s n (a (n+1) (inverseLoss a s n i)))

def inverseBound (a : ℕ → ℕ → ℕ) (A : ℕ → ℕ → ℝ) (s : ℕ → ℕ) (S : ℕ → ℝ) :
    ℕ → ℕ → ℝ
  | 0,i => S i
  | n+1,i => max (S i) (((2:ℝ)^(2*n)) * inverseBound a A s S n i *
      A (n+1) (inverseLoss a s n i) * inverseBound a A s S n (a (n+1) (inverseLoss a s n i)))

def inverseReach (a : ℕ → ℕ → ℕ) (s : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0,i => max i (max (s i) (a 0 (s i)))
  | n+1,i => max i (max (inverseLoss a s n i)
      (max (inverseReach a s n i) (inverseReach a s n (a (n+1) (inverseLoss a s n i)))))


section Composition

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

def composeLeft : (Y →L[ℝ] Z) →L[ℝ] (P →L[ℝ] X →L[ℝ] Y) →L[ℝ] P →L[ℝ] X →L[ℝ] Z :=
  (ContinuousLinearMap.compL ℝ P (X →L[ℝ] Y) (X →L[ℝ] Z)).comp (ContinuousLinearMap.compL ℝ X Y Z)

def composeRight : (V →L[ℝ] X) →L[ℝ] (P →L[ℝ] X →L[ℝ] Z) →L[ℝ] P →L[ℝ] V →L[ℝ] Z :=
  (ContinuousLinearMap.compL ℝ P (X →L[ℝ] Z) (V →L[ℝ] Z)).comp
    (ContinuousLinearMap.compL ℝ V X Z).flip

theorem norm_composeLeft : ‖composeLeft (P := P) (X := X) (Y := Y) (Z := Z)‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro F
  rw [one_mul]
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro G
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  change ‖F.comp (G v)‖ ≤ _
  exact ((F.opNorm_comp_le (G v)).trans (mul_le_mul_of_nonneg_left (G.le_opNorm v) (norm_nonneg _))).trans_eq
    (mul_assoc _ _ _).symm

theorem norm_composeRight : ‖composeRight (P := P) (X := X) (Z := Z) (V := V)‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro F
  rw [one_mul]
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro G
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  change ‖(G v).comp F‖ ≤ _
  exact ((G v).opNorm_comp_le F).trans ((mul_le_mul_of_nonneg_right (G.le_opNorm v) (norm_nonneg _)).trans_eq (by ring))

end Composition

namespace Scale

variable (J : Scale W)
variable {a S : P → W →ₗ[ℝ] W} {s : ℕ → ℕ} {M : ℕ → ℝ}

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
theorem extension_at_le {i j : ℕ} (hS : 0 ≤ M i ∧
    ∀ x ∈ K, ∀ w, ‖J.jet i (S x w)‖ ≤ M i * ‖J.jet (s i) w‖) (hij : s i ≤ j) :
    ∀ x ∈ K, J.Extends (S x) (J.extend i j (S x)) ∧ ‖J.extend i j (S x)‖ ≤ M i := by
  intro x hx
  refine J.extend_spec hS.1 fun w ↦ (hS.2 x hx w).trans ?_
  apply mul_le_mul_of_nonneg_left _ hS.1
  rw [← J.lower_jet hij w]
  exact ((J.lower hij).le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) (J.lower_norm hij))

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
theorem difference {i j k l : ℕ} {F : P → J.E l →L[ℝ] J.E i}
    {B : P → J.E j →L[ℝ] J.E i} {D : P → J.E k →L[ℝ] J.E j} {E : P → J.E l →L[ℝ] J.E k}
    (hF : ∀ x ∈ K, J.Extends (S x) (F x))
    (hB : ∀ x ∈ K, J.Extends (S x) (B x))
    (hD : ∀ x ∈ K, J.Extends (a x) (D x))
    (hE : ∀ x ∈ K, J.Extends (S x) (E x))
    (hId : ∀ x ∈ K, ∀ y ∈ K, ∀ w, S y w - S x w = S x (a y (S y w) - a x (S y w)))
    {x y : P} (hx : x ∈ K) (hy : y ∈ K) :
    F y - F x = ((B x).comp (D y-D x)).comp (E y) := by
  apply J.eq_on_dense
  intro w
  simp only [sub_apply,ContinuousLinearMap.comp_apply]
  rw [hF y hy w,hF x hx w,hE y hy w,hD y hy (S y w),hD x hx (S y w),← (J.jet j).map_sub,
    hB x hx (a y (S y w)-a x (S y w)),← map_sub]
  exact congrArg (J.jet i) (hId x hx y hy w)

theorem smooth_inverse_at (hK : UniqueDiffOn ℝ K) {aLoss : ℕ → ℕ → ℕ} {A : ℕ → ℕ → ℝ}
    (hId : ∀ x ∈ K, ∀ y ∈ K, ∀ w, S y w - S x w = S x (a y (S y w) - a x (S y w)))
    (n i : ℕ)
    (ha : ∀ m ≤ n, ∀ j ≤ inverseReach aLoss s n i,
      ∃ D : P → J.E (aLoss m j) →L[ℝ] J.E j,
        FiniteBound m K D (A m j) ∧ ∀ x ∈ K, J.Extends (a x) (D x))
    (hS : ∀ j ≤ inverseReach aLoss s n i,
      0 ≤ M j ∧ ∀ x ∈ K, ∀ w, ‖J.jet j (S x w)‖ ≤ M j * ‖J.jet (s j) w‖) :
    ∃ B : P → J.E (inverseLoss aLoss s n i) →L[ℝ] J.E i,
      FiniteBound n K B (inverseBound aLoss A s M n i) ∧ ∀ x ∈ K, J.Extends (S x) (B x) := by
  induction n generalizing i with
  | zero =>
    let j := s i
    let k := aLoss 0 j
    let l := max j (s k)
    change ∃ F : P → J.E l →L[ℝ] J.E i, FiniteBound 0 K F (M i) ∧ _
    have hSi := hS i (le_max_left _ _)
    have hSk := hS k ((le_max_right _ _).trans (le_max_right _ _))
    obtain ⟨D,hD,hDe⟩ := ha 0 le_rfl j ((le_max_left _ _).trans (le_max_right _ _))
    let B (x : P) := J.extend i j (S x)
    let E (x : P) := (J.extend k (s k) (S x)).comp (J.lower (le_max_right j (s k)))
    let F (x : P) := J.extend i l (S x)
    have hB (x : P) (hx : x ∈ K) := J.extension_at_le (S := S) (s := s) hSi (i := i) le_rfl x hx
    have hE (x : P) (hx : x ∈ K) : J.Extends (S x) (E x) ∧ ‖E x‖ ≤ M k := by
      have H := J.extension_at_le (S := S) (s := s) hSk (i := k) le_rfl x hx
      exact ⟨J.extend_larger _ H.1,(J.extend_larger_norm _ _).trans H.2⟩
    have hF (x : P) (hx : x ∈ K) := J.extension_at_le (S := S) (s := s) hSi (i := i) (le_max_left j (s k)) x hx
    refine ⟨F,⟨hSi.1,contDiffOn_zero.mpr ?_,?_⟩,fun x hx ↦ (hF x hx).1⟩
    · intro x hx
      rw [Metric.continuousWithinAt_iff]
      intro ε hε
      let C := M i*M k
      have hC : 0 ≤ C := mul_nonneg hSi.1 hSk.1
      have hε' : 0 < ε/(C+1) := div_pos hε (by linarith)
      obtain ⟨d,hd,hδ⟩ := Metric.continuousWithinAt_iff.mp
        (hD.smooth.continuousOn x hx) _ hε'
      refine ⟨d,hd,fun y hy hy' ↦ ?_⟩
      rw [dist_eq_norm,J.difference (fun q hq ↦ (hF q hq).1) (fun q hq ↦ (hB q hq).1)
        hDe (fun q hq ↦ (hE q hq).1) hId hx hy]
      have hD' : ‖D y-D x‖ < ε/(C+1) := by simpa only [dist_eq_norm] using hδ hy hy'
      calc
        _ ≤ (M i*‖D y-D x‖)*M k := (((B x).comp (D y-D x)).opNorm_comp_le (E y)).trans
          (mul_le_mul (((B x).opNorm_comp_le _).trans (mul_le_mul_of_nonneg_right (hB x hx).2 (norm_nonneg _)))
            (hE y hy).2 (norm_nonneg _) (mul_nonneg hSi.1 (norm_nonneg _)))
        _ = C*‖D y-D x‖ := by dsimp only [C]; ring
        _ ≤ C*(ε/(C+1)) := mul_le_mul_of_nonneg_left hD'.le hC
        _ < ε := by
          rw [← mul_div_assoc,div_lt_iff₀ (by linarith : 0 < C+1)]
          nlinarith
    · intro j hj x hx
      have hzero : j = 0 := Nat.eq_zero_of_le_zero hj
      subst j
      simpa only [norm_iteratedFDerivWithin_zero] using (hF x hx).2
  | succ n ih =>
    let j := inverseLoss aLoss s n i
    let k := aLoss (n+1) j
    let l := inverseLoss aLoss s n k
    let l' := max (s i) l
    change ∃ F : P → J.E l' →L[ℝ] J.E i, FiniteBound (n+1) K F (inverseBound aLoss A s M (n+1) i) ∧ _
    have hSi := hS i (le_max_left _ _)
    have hj : j ≤ inverseReach aLoss s (n+1) i :=
      (le_max_left _ _).trans (le_max_right _ _)
    have hi' : inverseReach aLoss s n i ≤ inverseReach aLoss s (n+1) i :=
      ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
    have hk' : inverseReach aLoss s n k ≤ inverseReach aLoss s (n+1) i :=
      ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
    obtain ⟨B,hB,hBe⟩ := ih i (fun m hm f hf ↦ ha m (by omega) f (hf.trans hi'))
      (fun f hf ↦ hS f (hf.trans hi'))
    obtain ⟨D,hD,hDe⟩ := ha (n+1) le_rfl j hj
    obtain ⟨E₀,hE₀,hE₀e⟩ := ih k (fun m hm f hf ↦ ha m (by omega) f (hf.trans hk'))
      (fun f hf ↦ hS f (hf.trans hk'))
    let E (x : P) := (E₀ x).comp (J.lower (le_max_right (s i) l))
    have hEe (x : P) (hx : x ∈ K) : J.Extends (S x) (E x) :=
      J.extend_larger _ (hE₀e x hx)
    have hE : FiniteBound n K E (inverseBound aLoss A s M n k) := by
      let F := (ContinuousLinearMap.compL ℝ (J.E l') (J.E l) (J.E k)).flip (J.lower (le_max_right (s i) l))
      refine (hE₀.clm hK F).mono (mul_le_of_le_one_left hE₀.nonneg ?_)
      exact F.opNorm_le_bound zero_le_one fun G ↦ (J.extend_larger_norm _ G).trans_eq (one_mul _).symm
    let F (x : P) := J.extend i l' (S x)
    have hF (x : P) (hx : x ∈ K) := J.extension_at_le (S := S) (s := s) hSi (i := i) (le_max_left (s i) l) x hx
    let G (x : P) := composeRight (E x) (composeLeft (B x) (fderivWithin ℝ D K x))
    have hG₀ := hB.bilinear hK (composeLeft (P := P) (X := J.E k) (Y := J.E j) (Z := J.E i)) (hD.derivative hK)
    have hG₁ := hE.bilinear hK (composeRight (P := P) (X := J.E k) (Z := J.E i) (V := J.E l')) hG₀
    have hG : FiniteBound n K G (inverseBound aLoss A s M (n+1) i) := by
      refine hG₁.mono ?_
      apply le_max_of_le_right
      have H₁ := norm_composeLeft (P := P) (X := J.E k) (Y := J.E j) (Z := J.E i)
      have H₂ := norm_composeRight (P := P) (X := J.E k) (V := J.E l') (Z := J.E i)
      calc
        _ ≤ 1*(2:ℝ)^n*inverseBound aLoss A s M n k *
            (1*(2:ℝ)^n*inverseBound aLoss A s M n i*A (n+1) j) := by
          have hA := hD.nonneg
          have hB := hB.nonneg
          have hE := hE.nonneg
          gcongr
        _ = _ := by
          change _ = (2:ℝ)^(2*n)*inverseBound aLoss A s M n i*A (n+1) j*inverseBound aLoss A s M n k
          rw [show 2*n = n+n by omega,pow_add]
          ring
    have hDer (x : P) (hx : x ∈ K) : HasFDerivWithinAt F (G x) K x := by
      have hd := (hD.smooth x hx).differentiableWithinAt (by simp) |>.hasFDerivWithinAt
      let Q := ContinuousLinearMap.compL ℝ (J.E k) (J.E j) (J.E i) (B x)
      have hh := hasFDerivWithinAt_comp_zero
        (Q.comp_hasFDerivWithinAt (hd.sub (hasFDerivWithinAt_const (D x) x K)))
        (by simp) (hE.smooth.continuousOn x hx)
      have he : EqOn (fun y ↦ (B x).comp (D y-D x) |>.comp (E y)) (fun y ↦ F y-F x) K :=
        fun y hy ↦ (J.difference (fun z hz ↦ (hF z hz).1) hBe hDe hEe hId hx hy).symm
      have hh' : HasFDerivWithinAt (fun y ↦ F y-F x) _ K x :=
        hh.congr (fun y hy ↦ (he hy).symm) (he hx).symm
      have H := hh'.add (hasFDerivWithinAt_const (F x) x K)
      convert H.congr (f₁ := F) (fun y _ ↦ by simp) (by simp) using 1
      simp only [sub_zero,add_zero]
      rfl
    refine ⟨F,⟨hSi.1.trans (le_max_left _ _),?_,?_⟩,fun x hx ↦ (hF x hx).1⟩
    · rw [Nat.cast_succ,contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn hK]
      exact ⟨by simp,G,hG.smooth,hDer⟩
    · intro d hd x hx
      cases d with
      | zero => rw [norm_iteratedFDerivWithin_zero]; exact (hF x hx).2.trans (le_max_left _ _)
      | succ d =>
        rw [← norm_iteratedFDerivWithin_fderivWithin hK hx,
          (show EqOn (fderivWithin ℝ F K) G K from fun y hy ↦ (hDer y hy).fderivWithin (hK y hy)).iteratedFDerivWithin d hx]
        exact hG.bound d (by omega) x hx

end Scale

end GPFilament.MotionFamily

end
