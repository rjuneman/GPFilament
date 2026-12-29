/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Wave.KirchhoffFormula
import all GPFilament.Wave.KirchhoffFormula
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! # Spatial weights, derivatives in fixed directions, and the wave operator -/

@[expose] public section

open MeasureTheory Set Metric Function Filter InnerProductSpace
open scoped ContDiff Laplacian Topology InnerProductSpace

noncomputable section

namespace GPFilament.Wave

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "P" => ℝ³ × ℝ

/-- The spatial weight `⟨x⟩`. -/
def bracket (x : ℝ³) : ℝ := √(1 + ‖x‖ ^ 2)

/-- The cubic spatial decay weight. -/
def weight (x : ℝ³) : ℝ := (bracket x ^ 3)⁻¹

theorem bracket_pos (x : ℝ³) : 0 < bracket x := Real.sqrt_pos.2 (by positivity)

theorem bracket_sq (x : ℝ³) : bracket x ^ 2 = 1 + ‖x‖ ^ 2 := Real.sq_sqrt (by positivity)

theorem one_le_bracket (x : ℝ³) : 1 ≤ bracket x :=
  (sq_le_sq₀ zero_le_one (bracket_pos x).le).1 (by rw [bracket_sq]; nlinarith [sq_nonneg ‖x‖])

theorem norm_le_bracket (x : ℝ³) : ‖x‖ ≤ bracket x :=
  (sq_le_sq₀ (norm_nonneg _) (bracket_pos x).le).1 (by rw [bracket_sq]; linarith)

theorem bracket_le_one_add_norm (x : ℝ³) : bracket x ≤ 1 + ‖x‖ :=
  (sq_le_sq₀ (bracket_pos x).le (by positivity)).1
    (by rw [bracket_sq]; nlinarith [norm_nonneg x])

@[fun_prop] theorem continuous_weight : Continuous weight :=
  Continuous.inv₀ (by unfold bracket; fun_prop) (fun x ↦ pow_ne_zero _ (bracket_pos x).ne')

theorem weight_nonneg (x : ℝ³) : 0 ≤ weight x := inv_nonneg.mpr (pow_nonneg (bracket_pos x).le _)

theorem weight_shift (x y : ℝ³) {R : ℝ} (hy : ‖y‖ ≤ R) :
    weight (x + y) ≤ (2 + R) ^ 3 * weight x := by
  have hR : 0 ≤ R := (norm_nonneg _).trans hy
  have hx : ‖x‖ ≤ ‖x + y‖ + R := by
    simpa using (norm_sub_le (x + y) y).trans (add_le_add_right hy _)
  have h : bracket x ≤ (2 + R) * bracket (x + y) := by
    nlinarith [bracket_le_one_add_norm x, norm_le_bracket (x+y), one_le_bracket (x+y),
      mul_nonneg hR (sub_nonneg.mpr (one_le_bracket (x+y)))]
  unfold weight
  rw [← div_eq_mul_inv]
  apply (le_div_iff₀ (pow_pos (bracket_pos x) _)).2
  rw [inv_mul_eq_div, div_le_iff₀ (pow_pos (bracket_pos (x+y)) _), ← mul_pow]
  exact pow_le_pow_left₀ (bracket_pos x).le h _

theorem weight_le_reciprocal (x : ℝ³) : weight x ≤ (bracket x)⁻¹ := by
  apply inv_anti₀ (bracket_pos x)
  nlinarith [one_le_bracket x, mul_nonneg (sub_nonneg.mpr (one_le_bracket x)) (sq_nonneg (bracket x))]

theorem slab_uniqueDiff {T : ℝ} (hT : 0 < T) :
    UniqueDiffOn ℝ (univ ×ˢ Icc 0 T : Set P) := uniqueDiffOn_univ.prod (uniqueDiffOn_Icc hT)

theorem slab_jet_eq {T : ℝ} (hT : 0 < T) {f g : P → ℝ} (hg : ContDiff ℝ ∞ g)
    (he : EqOn f g (univ ×ˢ Icc 0 T)) (k : ℕ) {p : P} (hp : p ∈ univ ×ˢ Icc 0 T) :
    iteratedFDerivWithin ℝ k f (univ ×ˢ Icc 0 T) p = iteratedFDeriv ℝ k g p := by
  rw [iteratedFDerivWithin_congr he hp, iteratedFDerivWithin_eq_iteratedFDeriv (slab_uniqueDiff hT)
    ((hg.of_le (by simp)).contDiffAt) hp]

theorem smooth_extension {T : ℝ} (hT : 0 < T) {F : ℝ³ → ℝ → ℝ}
    (hF : ContDiffOn ℝ ∞ (uncurry F) (univ ×ˢ Icc 0 T)) :
    ∃ G : ℝ³ → ℝ → ℝ, ContDiff ℝ ∞ (uncurry G) ∧ EqOn (uncurry F) (uncurry G) (univ ×ˢ Icc 0 T) ∧
      EqOn (uncurry (kirchhoff F)) (uncurry (kirchhoff G)) (univ ×ˢ Icc 0 T) := by
  obtain ⟨G, hG, he⟩ := GPFilament.exists_smooth_extension hT hF
  exact ⟨G, hG, fun p hp ↦ (he p.1 p.2 hp.2).symm,
    fun p hp ↦ GPFilament.kirchhoff_congr (fun x t ht ↦ (he x t ht).symm) p.1 hp.2⟩

theorem smooth_kirchhoff {G : ℝ³ → ℝ → ℝ} (hg : ContDiff ℝ ∞ (uncurry G)) :
    ContDiff ℝ ∞ (uncurry (kirchhoff G)) := GPFilament.kirchhoff_contDiff hg

theorem jet_step {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} (hf : ContDiff ℝ ∞ f) {n : ℕ} (u : Fin (n+1) → E) (x : E) :
    iteratedFDeriv ℝ (n+1) f x u =
      fderiv ℝ (fun y ↦ iteratedFDeriv ℝ n f y (Fin.tail u)) x (u 0) :=
  DifferentiableAt.iteratedFDeriv_succ_apply_left'
    (hf.differentiable_iteratedFDeriv (m := n) (by simp) x)

theorem smooth_jet_param {E D : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup D] [NormedSpace ℝ D] {G : E → D → ℝ}
    (hG : ContDiff ℝ ∞ (uncurry G)) (n : ℕ) :
    ContDiff ℝ ∞ (fun p : E × D ↦ iteratedFDeriv ℝ n (G · p.2) p.1) := by
  induction n with
  | zero =>
    simp_rw [iteratedFDeriv_zero_eq_comp, comp_apply]
    exact (continuousMultilinearCurryFin0 ℝ E ℝ).symm.contDiff.comp hG
  | succ n ih =>
    rw [← contDiffOn_univ, ← univ_prod_univ]
    let H (x : E) (z : D) := iteratedFDeriv ℝ n (G · z) x
    have h0 : ContDiffOn ℝ (∞ + 1) (uncurry H) (univ ×ˢ univ) :=
      (ih.of_le (by simp)).contDiffOn
    have h := ContDiffOn.fderiv_left isOpen_univ h0
    exact ((continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n+1) ↦ E) ℝ).symm.contDiff.comp_contDiffOn h).congr
      (fun p _ ↦ by rw [iteratedFDeriv_succ_eq_comp_left]; rfl)

theorem jet_integral_apply {E D : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup D] [NormedSpace ℝ D] [MeasurableSpace D] [BorelSpace D]
    {μ : Measure D} [IsLocallyFiniteMeasure μ] {S K : Set D} (hK : IsCompact K) (hS : S ⊆ K)
    {G : E → D → ℝ} (hG : ContDiff ℝ ∞ (uncurry G)) (n : ℕ) (p : E) (v : Fin n → E) :
    iteratedFDeriv ℝ n (fun x ↦ ∫ z in S, G x z ∂μ) p v =
      ∫ z in S, iteratedFDeriv ℝ n (G · z) p v ∂μ := by
  have hs := hG.parametric_integral (μ := μ) hK hS ((measure_mono hS).trans_lt hK.measure_lt_top).ne
  induction n generalizing p with
  | zero => simp [iteratedFDeriv_zero_apply]
  | succ n ih =>
    rw [jet_step hs]
    simp_rw [ih]
    let H (x : E) (z : D) := iteratedFDeriv ℝ n (G · z) x (Fin.tail v)
    have hH : ContDiff ℝ ∞ (uncurry H) :=
      show ContDiff ℝ ∞ ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin n ↦ E) ℝ (Fin.tail v)) ∘
        (fun p : E × D ↦ iteratedFDeriv ℝ n (G · p.2) p.1)) from
        (ContinuousMultilinearMap.apply ℝ _ _ (Fin.tail v)).contDiff.comp (smooth_jet_param hG n)
    rw [GPFilament.param_fderiv hK hS hH]
    apply integral_congr_ae
    exact .of_forall fun z ↦ (jet_step (hG.comp (contDiff_id.prodMk contDiff_const)) v p).symm

/-- A fixed directional derivative in space-time. -/
def dir (v : P) (f : P → ℝ) (p : P) : ℝ := fderiv ℝ f p v

/-- The spatial coordinate directions embedded in space-time. -/
def spatial (j : Fin 3) : P := (EuclideanSpace.single j 1, 0)

/-- The time direction in space-time. -/
def temporal : P := (0, 1)

theorem norm_spatial (j : Fin 3) : ‖spatial j‖ = 1 := by simp [spatial, Prod.norm_def, EuclideanSpace.single, PiLp.norm_single]

theorem norm_temporal : ‖temporal‖ = 1 := by simp [temporal, Prod.norm_def]

@[fun_prop] theorem dir_smooth {f : P → ℝ} (hf : ContDiff ℝ ∞ f) (v : P) :
    ContDiff ℝ ∞ (dir v f) := (hf.fderiv_right (by simp)).clm_apply contDiff_const

theorem dir_comm {f : P → ℝ} (hf : ContDiff ℝ ∞ f) (u v : P) :
    dir u (dir v f) = dir v (dir u f) := by
  funext p
  have hd := (hf.fderiv_right (by simp : (1 : ℕ∞ω) + 1 ≤ ∞)).differentiable (by simp) p
  change fderiv ℝ (fun x ↦ fderiv ℝ f x v) p u = fderiv ℝ (fun x ↦ fderiv ℝ f x u) p v
  have hh (w : P) := ((ContinuousLinearMap.apply ℝ ℝ w).hasFDerivAt.comp p hd.hasFDerivAt).fderiv
  change (fderiv ℝ ((ContinuousLinearMap.apply ℝ ℝ v) ∘ fderiv ℝ f) p) u =
    (fderiv ℝ ((ContinuousLinearMap.apply ℝ ℝ u) ∘ fderiv ℝ f) p) v
  rw [hh v, hh u]
  exact hf.contDiffAt.isSymmSndFDerivAt (by simp) u v

theorem dir_time {f : P → ℝ} (hf : ContDiff ℝ ∞ f) (x : ℝ³) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ f (x,s)) (dir temporal f (x,t)) t :=
  ((hf.differentiable (by simp) (x,t)).hasFDerivAt.comp_hasDerivAt t
    (HasDerivAt.prodMk (hasDerivAt_const t x) (hasDerivAt_id t)))

theorem dir_space {f : P → ℝ} (hf : ContDiff ℝ ∞ f) (x : ℝ³) (t : ℝ) (i : Fin 3) :
    fderiv ℝ (fun y ↦ f (y,t)) x (EuclideanSpace.single i 1) = dir (spatial i) f (x,t) := by
  have h := (hf.differentiable (by simp) (x,t)).hasFDerivAt.comp x
    ((hasFDerivAt_id x).prodMk (hasFDerivAt_const t x))
  exact congrArg (fun L : ℝ³ →L[ℝ] ℝ ↦ L (EuclideanSpace.single i 1)) h.fderiv

/-- The wave operator written in fixed coordinate directions. -/
def waveOp (f : P → ℝ) (p : P) : ℝ :=
  (∑ i : Fin 3, dir (spatial i) (dir (spatial i) f) p) - dir temporal (dir temporal f) p

@[fun_prop] theorem waveOp_smooth {f : P → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (waveOp f) := by
  unfold waveOp
  apply ContDiff.sub
  · exact ContDiff.sum (fun i _ ↦ dir_smooth (dir_smooth hf _) _)
  · fun_prop

theorem kirchhoff_waveOp {G : ℝ³ → ℝ → ℝ} (hG : ContDiff ℝ ∞ (uncurry G)) (p : P)
    (ht : 0 ≤ p.2) : waveOp (uncurry (kirchhoff G)) p = uncurry G p := by
  let f := uncurry (kirchhoff G)
  have hf := smooth_kirchhoff hG
  have htime : deriv (deriv (kirchhoff G p.1)) p.2 = dir temporal (dir temporal f) p := by
    have e : deriv (kirchhoff G p.1) = fun t ↦ dir temporal f (p.1,t) :=
      funext fun t ↦ (dir_time hf p.1 t).deriv
    rw [e, (dir_time (dir_smooth hf _) p.1 p.2).deriv]
  have hspace : (Δ (kirchhoff G · p.2)) p.1 =
      ∑ i : Fin 3, dir (spatial i) (dir (spatial i) f) p := by
    rw [laplacian_eq_iteratedFDeriv_orthonormalBasis _ (EuclideanSpace.basisFun (Fin 3) ℝ)]
    apply Finset.sum_congr rfl
    intro i _
    rw [EuclideanSpace.basisFun_apply]
    have hs : ContDiff ℝ ∞ (kirchhoff G · p.2) :=
      hf.comp (show ContDiff ℝ ∞ (fun x : ℝ³ ↦ (x,p.2)) by fun_prop)
    rw [jet_step hs]
    have he : (fun y ↦ iteratedFDeriv ℝ 1 (kirchhoff G · p.2) y ![EuclideanSpace.single i 1]) =
        fun y ↦ dir (spatial i) f (y,p.2) := by
      funext y
      rw [iteratedFDeriv_one_apply]
      exact dir_space hf y p.2 i
    erw [he]
    exact dir_space (dir_smooth hf _) p.1 p.2 i
  have hw := (GPFilament.kirchhoff_global_solves hG p.1).2.2 p.2 ht
  change -_ + _ = (uncurry G) p at hw
  rw [htime, hspace] at hw
  unfold waveOp
  linarith

private theorem dir_waveOp {f : P → ℝ} (hf : ContDiff ℝ ∞ f) (u : P) :
    waveOp (dir u f) = dir u (waveOp f) := by
  funext p
  have hh (v : P) : dir v (dir v (dir u f)) = dir u (dir v (dir v f)) := by
    rw [dir_comm hf v u, dir_comm (dir_smooth hf v) v u]
  unfold waveOp
  simp_rw [hh]
  change _ = fderiv ℝ (fun y ↦ (∑ i, dir (spatial i) (dir (spatial i) f) y) -
    dir temporal (dir temporal f) y) p u
  have hd (v : P) : DifferentiableAt ℝ (dir v (dir v f)) p :=
    ((dir_smooth (dir_smooth hf v) v).differentiable (by simp)) p
  rw [fderiv_fun_sub (DifferentiableAt.fun_sum fun i _ ↦ hd (spatial i)) (hd temporal),
    fderiv_fun_sum (fun i _ ↦ hd (spatial i))]
  simp [dir]

/-- The wave equation commutes with every fixed evaluation of the space-time derivative tensor. -/
theorem waveOp_jet {f g : P → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (he : ∀ p : P, 0 < p.2 → waveOp f p = g p) {n : ℕ} (u : Fin n → P) (p : P) (hp : 0 < p.2) :
    waveOp (fun y ↦ iteratedFDeriv ℝ n f y u) p = iteratedFDeriv ℝ n g p u := by
  induction n generalizing p with
  | zero => simp [iteratedFDeriv_zero_apply, he p hp]
  | succ n ih =>
    simp_rw [jet_step hf u, jet_step hg u]
    change waveOp (dir (u 0) _) p = dir (u 0) _ p
    have h : ContDiff ℝ ∞ (fun y ↦ iteratedFDeriv ℝ n f y (Fin.tail u)) :=
      (ContinuousMultilinearMap.apply ℝ (fun _ : Fin n ↦ P) ℝ (Fin.tail u)).contDiff.comp
        (hf.iteratedFDeriv_right (by simp))
    rw [dir_waveOp h]
    unfold dir
    have hh : waveOp (fun y ↦ iteratedFDeriv ℝ n f y (Fin.tail u)) =ᶠ[𝓝 p]
        (fun y ↦ iteratedFDeriv ℝ n g y (Fin.tail u)) :=
      (continuous_snd.continuousAt.eventually (Ioi_mem_nhds hp)).mono fun y hy ↦ ih (Fin.tail u) y hy
    rw [hh.fderiv_eq]

end GPFilament.Wave

end
