/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Geometry.CurveFamilies
public import GPFilament.Analysis.Slab
public import GPFilament.Analysis.CrossProduct
public import GPFilament.ODE.Joint
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-! # Smooth periodic normal frames of embedded curves -/

@[expose] public section

open Set Function Filter
open scoped Topology InnerProductSpace Matrix

noncomputable section

namespace GPFilament.Prelim

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

private theorem inner_eq_dot (x y : ℝ³) : ⟪x, y⟫_ℝ = x.ofLp ⬝ᵥ y.ofLp := by
  simp only [PiLp.inner_apply, Real.inner_apply, dotProduct]

private theorem inner_cross_left (x y : ℝ³) : ⟪x, cross x y⟫_ℝ = 0 := by
  rw [inner_eq_dot]
  exact dot_self_cross _ _

private theorem inner_cross_right (x y : ℝ³) : ⟪y, cross x y⟫_ℝ = 0 := by
  rw [inner_eq_dot]
  exact dot_cross_self _ _

private theorem cross_skew (w x y : ℝ³) :
    ⟪x, cross w y⟫_ℝ + ⟪cross w x, y⟫_ℝ = 0 := by
  rw [real_inner_comm y (cross w x), inner_eq_dot, inner_eq_dot]
  change x.ofLp ⬝ᵥ (w.ofLp ⨯₃ y.ofLp) + y.ofLp ⬝ᵥ (w.ofLp ⨯₃ x.ofLp) = 0
  rw [triple_product_permutation x.ofLp w.ofLp y.ofLp,
    triple_product_permutation y.ofLp w.ofLp x.ofLp]
  rw [← cross_anticomm x.ofLp y.ofLp, dotProduct_neg, neg_add_cancel]

private theorem cross_triple (x y z : ℝ³) :
    cross (cross x y) z = ⟪x, z⟫_ℝ • y - ⟪y, z⟫_ℝ • x := by
  rw [inner_eq_dot, inner_eq_dot]
  exact congrArg (WithLp.toLp 2) (cross_cross_eq_smul_sub_smul x.ofLp y.ofLp z.ofLp)

private theorem cross_triple_right (x y z : ℝ³) :
    cross x (cross y z) = ⟪x, z⟫_ℝ • y - ⟪y, x⟫_ℝ • z := by
  rw [inner_eq_dot, inner_eq_dot]
  exact congrArg (WithLp.toLp 2) (cross_cross_eq_smul_sub_smul' x.ofLp y.ofLp z.ofLp)

private theorem cross_norm_one {x y : ℝ³} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (hxy : ⟪x, y⟫_ℝ = 0) : ‖cross x y‖ = 1 := by
  have hh : ⟪cross x y, cross x y⟫_ℝ =
      ⟪x, x⟫_ℝ * ⟪y, y⟫_ℝ - ⟪x, y⟫_ℝ * ⟪y, x⟫_ℝ := by
    simp only [inner_eq_dot]
    exact cross_dot_cross x.ofLp y.ofLp x.ofLp y.ofLp
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
    hx, hy, hxy, zero_mul, sub_zero, one_pow, mul_one] at hh
  nlinarith [norm_nonneg (cross x y)]

private theorem const_of_zero {f : ℝ → ℝ} {S : Set ℝ} (hS : Convex ℝ S)
    (hf : ∀ t ∈ S, HasDerivWithinAt f 0 S t) {s t : ℝ} (hs : s ∈ S) (ht : t ∈ S) :
    f t = f s := by
  have h := hS.norm_image_sub_le_of_norm_hasDerivWithin_le hf
    (fun _ _ => norm_zero.le) hs ht
  exact sub_eq_zero.mp (norm_le_zero_iff.mp (by simpa only [zero_mul] using h))

private theorem conserved_inner {w x y : ℝ → ℝ³} {S : Set ℝ} (hS : Convex ℝ S)
    (hx : ∀ t ∈ S, HasDerivWithinAt x (cross (w t) (x t)) S t)
    (hy : ∀ t ∈ S, HasDerivWithinAt y (cross (w t) (y t)) S t)
    {s t : ℝ} (hs : s ∈ S) (ht : t ∈ S) :
    ⟪x t, y t⟫_ℝ = ⟪x s, y s⟫_ℝ :=
  const_of_zero hS (fun r hr =>
    ((hx r hr).inner ℝ (hy r hr)).congr_deriv (cross_skew (w r) (x r) (y r))) hs ht

private theorem skew_unique {w x y : ℝ → ℝ³} {S : Set ℝ} (hS : Convex ℝ S)
    (hx : ∀ t ∈ S, HasDerivWithinAt x (cross (w t) (x t)) S t)
    (hy : ∀ t ∈ S, HasDerivWithinAt y (cross (w t) (y t)) S t)
    {s t : ℝ} (hs : s ∈ S) (ht : t ∈ S) (he : x s = y s) : x t = y t := by
  have hd (r : ℝ) (hr : r ∈ S) :
      HasDerivWithinAt (x - y) (cross (w r) ((x - y) r)) S r := by
    have hh := (hx r hr).sub (hy r hr)
    simpa only [Pi.sub_apply, ← crossCLM_apply, map_sub] using hh
  have hh := conserved_inner hS hd hd hs ht
  simpa only [Pi.sub_apply, he, sub_self, inner_zero_left, inner_self_eq_zero, sub_eq_zero] using hh

private theorem tangent_derivative {τ : ℝ → ℝ³} {S : Set ℝ} {t : ℝ} {d : ℝ³}
    (ht : t ∈ S) (hu : UniqueDiffWithinAt ℝ S t)
    (hτ : HasDerivWithinAt τ d S t) (hn : ∀ x ∈ S, ‖τ x‖ = 1) :
    HasDerivWithinAt τ (cross (cross (τ t) d) (τ t)) S t := by
  have hi := hτ.inner ℝ hτ
  have hc : HasDerivWithinAt (fun x => ⟪τ x, τ x⟫_ℝ) 0 S t :=
    (hasDerivWithinAt_const t S (1 : ℝ)).congr_of_mem
      (fun x hx => by rw [real_inner_self_eq_norm_sq, hn x hx, one_pow]) ht
  have hz := (hi.derivWithin hu).symm.trans (hc.derivWithin hu)
  have he := real_inner_comm d (τ t)
  have horth : ⟪d, τ t⟫_ℝ = 0 := by linarith
  rw [cross_triple, real_inner_self_eq_norm_sq, hn t ht, one_pow, one_smul, horth,
    zero_smul, sub_zero]
  exact hτ

private theorem global_rotation {w : ℝ → ℝ³} (hw : ContDiff ℝ ∞ w) (v : ℝ³) :
    ∃ e : ℝ → ℝ³, ContDiff ℝ ∞ e ∧ e 0 = v ∧
      ∀ s, HasDerivAt e (cross (w s) (e s)) s := by
  let S (r : ℝ) := Icc (-r) r
  have hc : Continuous (fun x => crossCLM (w x)) := crossCLM.continuous.comp hw.continuous
  have hlocal (r : ℝ) (hr : 0 < r) :
      ∃ e : ℝ → ℝ³, e 0 = v ∧ ∀ t ∈ S r,
        HasDerivWithinAt e (cross (w t) (e t)) (S r) t := by
    obtain ⟨U, hU⟩ := exists_isPropagator (a := -r) (b := r) hc.continuousOn
    have h0 : (0 : ℝ) ∈ S r := ⟨by linarith, hr.le⟩
    refine ⟨fun t => U t 0 v, ?_, fun t ht => ?_⟩
    · change U 0 0 v = v
      rw [hU.self 0 h0]
      rfl
    ·
      have hd := (hU.hasDerivWithinAt 0 h0 t ht).clm_apply (hasDerivWithinAt_const t (S r) v)
      simpa [crossCLM_apply] using hd
  choose e he hd using hlocal
  let R (x : ℝ) := |x| + 1
  have hR (x : ℝ) : 0 < R x := by dsimp [R]; positivity
  let g (x : ℝ) := e (R x) (hR x) x
  have ha (x : ℝ) : x ∈ Ioo (-(R x)) (R x) :=
    ⟨by dsimp [R]; linarith [neg_abs_le x], by dsimp [R]; linarith [le_abs_self x]⟩
  have agree (s x : ℝ) (hx : x ∈ S (R s)) : g x = e (R s) (hR s) x := by
    have hh := skew_unique (w := w) (s := 0) (t := x) ((convex_Icc _ _).inter (convex_Icc _ _))
      (fun t ht => (hd (R x) (hR x) t ht.1).mono inter_subset_left)
      (fun t ht => (hd (R s) (hR s) t ht.2).mono inter_subset_right)
    exact hh ⟨⟨by linarith [hR x], (hR x).le⟩, ⟨by linarith [hR s], (hR s).le⟩⟩
      ⟨Ioo_subset_Icc_self (ha x), hx⟩ ((he _ _).trans (he _ _).symm)
  have hg (x : ℝ) : HasDerivAt g (cross (w x) (g x)) x := by
    have hx : S (R x) ∈ 𝓝 x :=
      mem_of_superset (Ioo_mem_nhds (ha x).1 (ha x).2) Ioo_subset_Icc_self
    have hh := (hd (R x) (hR x) x (Ioo_subset_Icc_self (ha x))).hasDerivAt hx
    rw [← agree x x (Ioo_subset_Icc_self (ha x))] at hh
    exact hh.congr_of_eventuallyEq (by filter_upwards [hx] with y hy using agree x y hy)
  refine ⟨g, contDiff_infty.mpr ?_, he _ _, hg⟩
  intro n
  induction n with
  | zero => exact contDiff_zero.mpr (continuous_iff_continuousAt.mpr fun x => (hg x).continuousAt)
  | succ n ih =>
    refine (contDiff_succ_iff_deriv (n := (n : WithTop ℕ∞))).mpr
      ⟨fun x => (hg x).differentiableAt, by simp, ?_⟩
    have hc' : ContDiff ℝ n (fun x => cross (w x) (g x)) := by
      simpa only [Function.comp_apply, crossCLM_apply] using
        (crossCLM.contDiff.comp (hw.of_le (by simp))).clm_apply ih
    rwa [show deriv g = fun x => cross (w x) (g x) from funext fun x => (hg x).deriv]

private theorem unit_normal {x : ℝ³} (hx : ‖x‖ = 1) :
    ∃ e : ℝ³, ‖e‖ = 1 ∧ ⟪e, x⟫_ℝ = 0 := by
  let : Fact (Module.finrank ℝ ℝ³ = 2 + 1) := ⟨by simp⟩
  have hx₀ : x ≠ 0 := by intro h; simp [h] at hx
  let b := OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ) 2 hx₀
  exact ⟨(b 0 : ℝ³), b.norm_eq_one 0, Submodule.mem_orthogonal_singleton_iff_inner_left.mp
    (b 0).property⟩

private theorem norm_sq_orthogonal_pair {x y : ℝ³} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (hxy : ⟪x, y⟫_ℝ = 0) (a b : ℝ) :
    ‖a • x + b • y‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [norm_add_sq_real, norm_smul, norm_smul, hx, hy, real_inner_smul_left,
    real_inner_smul_right, hxy]
  simp [Real.norm_eq_abs, sq_abs]

private theorem normal_angle {x y z : ℝ³} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hz : ‖z‖ = 1)
    (hxy : ⟪x, y⟫_ℝ = 0) (hxz : ⟪x, z⟫_ℝ = 0) :
    ∃ α : ℝ, z = Real.cos α • y + Real.sin α • cross x y := by
  let w := cross x y
  let bvec : Fin 3 → ℝ³ := ![x, y, w]
  have hw : ‖w‖ = 1 := cross_norm_one hx hy hxy
  have hxw : ⟪x, w⟫_ℝ = 0 := inner_cross_left x y
  have hyw : ⟪y, w⟫_ℝ = 0 := inner_cross_right x y
  have hyx : ⟪y, x⟫_ℝ = 0 := (real_inner_comm x y).trans hxy
  have hwx : ⟪w, x⟫_ℝ = 0 := (real_inner_comm x w).trans hxw
  have hwy : ⟪w, y⟫_ℝ = 0 := (real_inner_comm y w).trans hyw
  have hon : Orthonormal ℝ bvec := by
    rw [orthonormal_iff_ite]
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [bvec, hx, hy, hw, hxy, hxw, hyw, hyx, hwx, hwy]
  let b := basisOfOrthonormalOfCardEqFinrank hon (by simp : Fintype.card (Fin 3) =
    Module.finrank ℝ ℝ³)
  have hb : (b : Fin 3 → ℝ³) = bvec := coe_basisOfOrthonormalOfCardEqFinrank _ _
  let B := b.toOrthonormalBasis (hb ▸ hon)
  have hB : (B : Fin 3 → ℝ³) = bvec :=
    (Module.Basis.coe_toOrthonormalBasis _ _).trans hb
  let a := ⟪y, z⟫_ℝ
  let c := ⟪w, z⟫_ℝ
  have hrepr : a • y + c • w = z := by
    simpa [hB, bvec, Fin.sum_univ_three, hxz, a, c] using B.sum_repr' z
  let k : ℂ := ⟨a, c⟩
  have hsq := norm_sq_orthogonal_pair hy hw hyw a c
  rw [hrepr, hz, one_pow] at hsq
  have hn : ‖k‖ = 1 := by
    have hh : ‖k‖ ^ 2 = 1 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      change a * a + c * c = 1
      simpa only [pow_two] using hsq.symm
    nlinarith [norm_nonneg k]
  have hk : k ≠ 0 := by intro h; simp [h] at hn
  refine ⟨k.arg, ?_⟩
  rw [Complex.cos_arg hk, Complex.sin_arg, hn, div_one, div_one]
  exact hrepr.symm

private theorem periodic_deriv {f : ℝ → ℝ³} {L : ℝ} (hf : Periodic f L) :
    Periodic (deriv f) L :=
  fun s => (deriv_comp_add_const f L s).symm.trans (congrArg (fun g => deriv g s) (funext hf))

private theorem cross_smooth {f g : ℝ → ℝ³} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (fun x => cross (f x) (g x)) := by
  simpa only [Function.comp_apply, crossCLM_apply] using
    (crossCLM.contDiff.comp hf).clm_apply hg

private theorem rotate_normal {x y : ℝ³} {α β : ℝ} :
    Real.cos (β + α) • (Real.cos α • x + Real.sin α • y) -
      Real.sin (β + α) • (Real.cos α • y - Real.sin α • x) =
        Real.cos β • x - Real.sin β • y := by
  have h := Real.sin_sq_add_cos_sq α
  have hc : Real.cos (β + α) * Real.cos α + Real.sin (β + α) * Real.sin α = Real.cos β := by
    rw [Real.cos_add, Real.sin_add]
    linear_combination Real.cos β * h
  have hs : Real.cos (β + α) * Real.sin α - Real.sin (β + α) * Real.cos α = -Real.sin β := by
    rw [Real.cos_add, Real.sin_add]
    linear_combination -Real.sin β * h
  calc
    _ = (Real.cos (β + α) * Real.cos α + Real.sin (β + α) * Real.sin α) • x +
        (Real.cos (β + α) * Real.sin α - Real.sin (β + α) * Real.cos α) • y := by module
    _ = _ := by rw [hc, hs, neg_smul, ← sub_eq_add_neg]

/-- A smooth periodic unit tangent field admits a smooth periodic unit normal. -/
theorem exists_periodic_unitNormal {L : ℝ} (hL : 0 < L) {τ : ℝ → ℝ³} (hτ : ContDiff ℝ ∞ τ)
    (hp : Periodic τ L) (hn : ∀ s, ‖τ s‖ = 1) :
    ∃ e : ℝ → ℝ³, ContDiff ℝ ∞ e ∧ Periodic e L ∧ (∀ s, ‖e s‖ = 1) ∧
      ∀ s, ⟪e s, τ s⟫_ℝ = 0 := by
  let w (s : ℝ) := cross (τ s) (deriv τ s)
  have hw : ContDiff ℝ ∞ w := cross_smooth hτ (contDiff_infty_iff_deriv.mp hτ).2
  have hwp : Periodic w L := fun s => by
    dsimp [w]
    rw [hp s, periodic_deriv hp s]
  obtain ⟨v, hv, hvτ⟩ := unit_normal (hn 0)
  obtain ⟨e, he, he₀, hed⟩ := global_rotation hw v
  have hτd (s : ℝ) : HasDerivAt τ (cross (w s) (τ s)) s := by
    have hd := (hτ.differentiable (by simp) s).hasDerivAt
    exact (tangent_derivative (mem_univ s) uniqueDiffWithinAt_univ hd.hasDerivWithinAt
      (fun x _ => hn x)).hasDerivAt Filter.univ_mem
  have hne (s : ℝ) : ‖e s‖ = 1 := by
    have hh := conserved_inner convex_univ (fun x _ => (hed x).hasDerivWithinAt)
      (fun x _ => (hed x).hasDerivWithinAt) (mem_univ (0 : ℝ)) (mem_univ s)
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, he₀, hv] at hh
    nlinarith [norm_nonneg (e s)]
  have heτ (s : ℝ) : ⟪e s, τ s⟫_ℝ = 0 :=
    (conserved_inner convex_univ (fun x _ => (hed x).hasDerivWithinAt)
      (fun x _ => (hτd x).hasDerivWithinAt) (mem_univ (0 : ℝ)) (mem_univ s)).trans
        (by rwa [he₀])
  let f (s : ℝ) := cross (τ s) (e s)
  have hnf (s : ℝ) : ‖f s‖ = 1 :=
    cross_norm_one (hn s) (hne s) ((real_inner_comm _ _).trans (heτ s))
  have hfd (s : ℝ) : HasDerivAt f (cross (w s) (f s)) s := by
    have hh := crossCLM.hasDerivAt_of_bilinear (fun _ => hτd s) (fun _ => hed s)
    apply hh.congr_deriv
    simp only [crossCLM_apply]
    change cross (τ s) (cross (w s) (e s)) + cross (cross (w s) (τ s)) (e s) = _
    rw [add_comm]
    exact (congrArg (WithLp.toLp 2)
      (leibniz_cross (w s).ofLp (τ s).ofLp (e s).ofLp)).symm
  obtain ⟨α, hα⟩ := normal_angle (hn 0) (hne 0) (hne L)
    ((real_inner_comm _ _).trans (heτ 0)) (by rw [real_inner_comm, ← hp 0, zero_add, heτ])
  have shift (s : ℝ) : e (s + L) = Real.cos α • e s + Real.sin α • f s := by
    have hl (x : ℝ) : HasDerivAt (fun y => e (y + L)) (cross (w x) (e (x + L))) x := by
      rw [← hwp x]
      exact (hed (x + L)).comp_add_const x L
    have hr (x : ℝ) : HasDerivAt (fun y => Real.cos α • e y + Real.sin α • f y)
        (cross (w x) (Real.cos α • e x + Real.sin α • f x)) x := by
      have hh := ((hed x).const_smul (Real.cos α)).add ((hfd x).const_smul (Real.sin α))
      change HasDerivAt (fun y => Real.cos α • e y + Real.sin α • f y) _ x at hh
      simpa only [← crossCLM_apply, map_add, map_smul] using hh
    exact skew_unique convex_univ (fun x _ => (hl x).hasDerivWithinAt)
      (fun x _ => (hr x).hasDerivWithinAt) (mem_univ (0 : ℝ)) (mem_univ s)
      (by simpa only [zero_add] using hα)
  have shiftf (s : ℝ) : f (s + L) = Real.cos α • f s - Real.sin α • e s := by
    have hh : cross (τ s) (f s) = -e s := by
      dsimp [f]
      rw [cross_triple_right, real_inner_comm (e s) (τ s), heτ,
        real_inner_self_eq_norm_sq, hn, one_pow, zero_smul, one_smul, zero_sub]
    change cross (τ (s + L)) (e (s + L)) = _
    rw [hp s, shift s, ← crossCLM_apply, map_add, map_smul, map_smul,
      crossCLM_apply, crossCLM_apply, hh, smul_neg, ← sub_eq_add_neg]
  let β (s : ℝ) := α * s / L
  let e₁ (s : ℝ) := Real.cos (β s) • e s - Real.sin (β s) • f s
  have hβ : ContDiff ℝ ∞ β := by unfold β; fun_prop
  refine ⟨e₁, ((Real.contDiff_cos.comp hβ).smul he).sub
    ((Real.contDiff_sin.comp hβ).smul (cross_smooth hτ he)), ?_, ?_, ?_⟩
  · intro s
    have hβ' : β (s + L) = β s + α := by dsimp [β]; field_simp [hL.ne']
    simp only [e₁, hβ', shift, shiftf]
    exact rotate_normal
  · intro s
    have hh := norm_sq_orthogonal_pair (hne s) (hnf s) (inner_cross_right (τ s) (e s))
      (Real.cos (β s)) (-Real.sin (β s))
    rw [neg_smul, ← sub_eq_add_neg, neg_sq] at hh
    change ‖e₁ s‖ ^ 2 = _ at hh
    nlinarith [norm_nonneg (e₁ s), Real.sin_sq_add_cos_sq (β s)]
  · intro s
    have hh : ⟪f s, τ s⟫_ℝ = 0 :=
      (real_inner_comm (τ s) (f s)).trans (inner_cross_left (τ s) (e s))
    simp only [e₁, inner_sub_left, real_inner_smul_left, heτ s, hh, mul_zero, sub_self]

private theorem cross_smoothOn {T : ℝ} {x y : ℝ → ℝ → ℝ³}
    (hx : ContDiffOn ℝ ∞ (uncurry x) (Icc 0 T ×ˢ univ))
    (hy : ContDiffOn ℝ ∞ (uncurry y) (Icc 0 T ×ˢ univ)) :
    ContDiffOn ℝ ∞ (uncurry fun t s => cross (x t s) (y t s)) (Icc 0 T ×ˢ univ) := by
  change ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => cross (x p.1 p.2) (y p.1 p.2)) (Icc 0 T ×ˢ univ)
  simpa only [uncurry, Function.comp_apply, crossCLM_apply] using
    (crossCLM.contDiff.comp_contDiffOn hx).clm_apply hy

private theorem slab_rotation {T : ℝ} (hT : 0 < T) {w : ℝ → ℝ → ℝ³}
    (hw : ContDiffOn ℝ ∞ (uncurry w) (Icc 0 T ×ˢ univ)) {e₀ : ℝ → ℝ³}
    (he : ContDiff ℝ ∞ e₀) :
    ∃ e : ℝ → ℝ → ℝ³, ContDiffOn ℝ ∞ (uncurry e) (Icc 0 T ×ˢ univ) ∧
      (∀ s, e 0 s = e₀ s) ∧ ∀ s t, t ∈ Icc 0 T →
        HasDerivWithinAt (fun r => e r s) (cross (w t s) (e t s)) (Icc 0 T) t := by
  let A (t s : ℝ) := crossCLM (w t s)
  have hA : ContDiffOn ℝ ∞ (uncurry A) (Icc 0 T ×ˢ univ) :=
    crossCLM.contDiff.comp_contDiffOn hw
  have hslice (s : ℝ) : ContinuousOn (fun t => A t s) (Icc 0 T) :=
    hA.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun t ht => ⟨ht, mem_univ s⟩)
  have hex (s : ℝ) : ∃ U, IsPropagator (fun t => A t s) 0 T U :=
    exists_isPropagator (hslice s)
  choose U hU using hex
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT.le⟩
  let e (t s : ℝ) := U s t 0 (e₀ s)
  have he₀ (s : ℝ) : e 0 s = e₀ s := by
    dsimp [e]
    rw [(hU s).self _ h0]
    rfl
  have hes : ContDiffOn ℝ ∞ (uncurry e) (Icc 0 T ×ˢ univ) := by
    have hu := IsPropagator.contDiffOn_joint hT isOpen_univ hA (fun s _ => hU s)
    let f (z : ℝ × ℝ) : (ℝ × ℝ) × ℝ := ((z.1, 0), z.2)
    have hf : ContDiff ℝ ∞ f := by unfold f; fun_prop
    have hm : MapsTo f (Icc 0 T ×ˢ univ) ((Icc 0 T ×ˢ Icc 0 T) ×ˢ univ) :=
      fun z hz => ⟨⟨hz.1, h0⟩, hz.2⟩
    exact (hu.comp hf.contDiffOn hm).clm_apply (he.comp contDiff_snd).contDiffOn
  have hder (s t : ℝ) (ht : t ∈ Icc 0 T) :
      HasDerivWithinAt (fun r => e r s) (cross (w t s) (e t s)) (Icc 0 T) t := by
    have hh := ((hU s).hasDerivWithinAt 0 h0 t ht).clm_apply
      (hasDerivWithinAt_const t (Icc 0 T) (e₀ s))
    simpa [e, A, crossCLM_apply] using hh
  exact ⟨e, hes, he₀, hder⟩

/-- A periodic unit normal extends by parallel transport in time across the slab. -/
theorem exists_timeParallel_unitNormal {L T : ℝ} (hT : 0 < T) {τ : ℝ → ℝ → ℝ³}
    (hτ : ContDiffOn ℝ ∞ (uncurry τ) (Icc 0 T ×ˢ univ)) (hp : ∀ t ∈ Icc 0 T, Periodic (τ t) L)
    (hn : ∀ t ∈ Icc 0 T, ∀ s, ‖τ t s‖ = 1) {e₀ : ℝ → ℝ³} (he : ContDiff ℝ ∞ e₀)
    (hep : Periodic e₀ L) (hen : ∀ s, ‖e₀ s‖ = 1) (heτ : ∀ s, ⟪e₀ s, τ 0 s⟫_ℝ = 0) :
    ∃ e : ℝ → ℝ → ℝ³, ContDiffOn ℝ ∞ (uncurry e) (Icc 0 T ×ˢ univ) ∧ e 0 = e₀ ∧
      ∀ t ∈ Icc 0 T, Periodic (e t) L ∧ ∀ s, ‖e t s‖ = 1 ∧ ⟪e t s, τ t s⟫_ℝ = 0 ∧
        derivWithin (fun r => e r s) (Icc 0 T) t =
          -⟪e t s, derivWithin (fun r => τ r s) (Icc 0 T) t⟫_ℝ • τ t s := by
  let d (t s : ℝ) := derivWithin (fun r => τ r s) (Icc 0 T) t
  let w (t s : ℝ) := cross (τ t s) (d t s)
  have hd : ContDiffOn ℝ ∞ (uncurry d) (Icc 0 T ×ˢ univ) := contDiffOn_derivWithin_fst hT hτ
  have hw : ContDiffOn ℝ ∞ (uncurry w) (Icc 0 T ×ˢ univ) := cross_smoothOn hτ hd
  obtain ⟨e, hes, he₀, hder⟩ := slab_rotation hT hw he
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT.le⟩
  have hτder (s t : ℝ) (ht : t ∈ Icc 0 T) :
      HasDerivWithinAt (fun r => τ r s) (cross (w t s) (τ t s)) (Icc 0 T) t := by
    have hτs : ContDiffOn ℝ ∞ (fun r => τ r s) (Icc 0 T) :=
      hτ.comp (contDiff_id.prodMk contDiff_const).contDiffOn (fun r hr => ⟨hr, mem_univ s⟩)
    exact tangent_derivative ht (uniqueDiffOn_Icc hT t ht)
      ((hτs.differentiableOn (by simp) t ht).hasDerivWithinAt) (fun r hr => hn r hr s)
  have hwp (t : ℝ) (ht : t ∈ Icc 0 T) : Periodic (w t) L := by
    intro s
    have hh : d t (s + L) = d t s :=
      derivWithin_congr (fun r hr => hp r hr s) (hp t ht s)
    change cross (τ t (s + L)) (d t (s + L)) = cross (τ t s) (d t s)
    rw [hp t ht s, hh]
  refine ⟨e, hes, funext he₀, fun t ht => ⟨?_, fun s => ?_⟩⟩
  · intro s
    have hshift (r : ℝ) (hr : r ∈ Icc 0 T) :
        HasDerivWithinAt (fun x => e x (s + L)) (cross (w r s) (e r (s + L))) (Icc 0 T) r := by
      rw [← hwp r hr s]
      exact hder (s + L) r hr
    exact skew_unique (convex_Icc 0 T) hshift (hder s) h0 ht
      (by rw [he₀, he₀, hep s])
  · have hh := conserved_inner (convex_Icc 0 T) (hder s) (hder s) h0 ht
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, he₀, hen] at hh
    have heτ' : ⟪e t s, τ t s⟫_ℝ = 0 :=
      (conserved_inner (convex_Icc 0 T) (hder s) (hτder s) h0 ht).trans (by rw [he₀, heτ])
    refine ⟨by nlinarith [norm_nonneg (e t s)], heτ', ?_⟩
    rw [(hder s t ht).derivWithin (uniqueDiffOn_Icc hT t ht)]
    change cross (cross (τ t s) (d t s)) (e t s) = -⟪e t s, d t s⟫_ℝ • τ t s
    rw [cross_triple, real_inner_comm (e t s) (τ t s), heτ', zero_smul, zero_sub,
      ← neg_smul, real_inner_comm (e t s) (d t s)]

/-- A smooth embedded family has a smooth periodic positively oriented normal frame. -/
theorem IsEmbeddedFamily.exists_isNormalFrame {L T : ℝ} {γ : ℝ → ℝ → ℝ³}
    (hγ : IsEmbeddedFamily L T γ) (hL : 0 < L) (hT : 0 < T) :
    ∃ e₁ e₂, IsNormalFrame L T γ e₁ e₂ := by
  let τ (t : ℝ) := unitTangent (γ t)
  have hd := contDiffOn_deriv_snd hT hγ.contDiffOn
  have hne (p : ℝ × ℝ) (hp : p ∈ Icc 0 T ×ˢ univ) : deriv (γ p.1) p.2 ≠ 0 :=
    hγ.deriv_ne_zero p.1 hp.1 p.2
  have hτ : ContDiffOn ℝ ∞ (uncurry τ) (Icc 0 T ×ˢ univ) :=
    ((hd.norm ℝ hne).inv (fun p hp => norm_ne_zero_iff.mpr (hne p hp))).smul hd
  have hp (t : ℝ) (ht : t ∈ Icc 0 T) : Periodic (τ t) L := fun s => by
    change ‖deriv (γ t) (s + L)‖⁻¹ • deriv (γ t) (s + L) =
      ‖deriv (γ t) s‖⁻¹ • deriv (γ t) s
    rw [periodic_deriv (hγ.periodic t ht) s]
  have hn (t : ℝ) (ht : t ∈ Icc 0 T) (s : ℝ) : ‖τ t s‖ = 1 := by
    have h := norm_ne_zero_iff.mpr (hγ.deriv_ne_zero t ht s)
    simp [τ, unitTangent, norm_smul, h]
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT.le⟩
  obtain ⟨e₀, h₀, h₀p, h₀n, h₀τ⟩ := exists_periodic_unitNormal hL (contDiff_slice h0 hτ)
    (hp 0 h0) (hn 0 h0)
  obtain ⟨e, hes, _, hprop⟩ := exists_timeParallel_unitNormal hT hτ hp hn h₀ h₀p h₀n h₀τ
  let f (t s : ℝ) := cross (τ t s) (e t s)
  have hfs : ContDiffOn ℝ ∞ (uncurry f) (Icc 0 T ×ˢ univ) := cross_smoothOn hτ hes
  refine ⟨e, f, ⟨hes, hfs, fun t ht => (hprop t ht).1, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro t ht s
    change cross (τ t (s + L)) (e t (s + L)) = cross (τ t s) (e t s)
    rw [hp t ht s, (hprop t ht).1 s]
  · exact fun t ht s => ((hprop t ht).2 s).1
  · intro t ht s
    exact cross_norm_one (hn t ht s) ((hprop t ht).2 s).1
      ((real_inner_comm _ _).trans ((hprop t ht).2 s).2.1)
  · exact fun t _ s => inner_cross_right (τ t s) (e t s)
  · intro t ht s
    change cross (e t s) (cross (τ t s) (e t s)) = τ t s
    rw [cross_triple_right, real_inner_self_eq_norm_sq, ((hprop t ht).2 s).1, one_pow, one_smul,
      real_inner_comm (e t s) (τ t s), ((hprop t ht).2 s).2.1, zero_smul, sub_zero]

end GPFilament.Prelim
