/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Phase.Quantitative
import GPFilament.Approximation.ModulationTime
import GPFilament.Approximation.MotionTaylorState
import GPFilament.Approximation.PullbackSymbolRescale

/-! # Mixed derivatives on a local slow-time segment -/

@[expose] public noncomputable section

open Set Metric Function ContinuousLinearMap Filter
open scoped ContDiff Topology

namespace GPFilament.StageSlow

open PhaseKernel

abbrev Parameter := ℝ × (ℝ × ℝ)

def box (J I : Set ℝ) (a : ℝ) : Set Parameter := J ×ˢ (I ×ˢ Icc 0 a)

def localInterval (T t r : ℝ) : Set ℝ := Icc (max 0 (t-r)) (min T (t+r))

theorem local_nontrivial {T t r : ℝ} (hT : 0 < T) (ht : t ∈ Icc 0 T) (hr : 0 < r) :
    max 0 (t-r) < min T (t+r) := by
  rw [lt_min_iff,max_lt_iff,max_lt_iff]
  exact ⟨⟨hT,by linarith [ht.2]⟩,⟨by linarith [ht.1],by linarith⟩⟩

theorem local_mem {T t r : ℝ} (ht : t ∈ Icc 0 T) (hr : 0 ≤ r) :
    t ∈ localInterval T t r :=
  ⟨max_le ht.1 (by linarith),le_min ht.2 (by linarith)⟩

theorem local_subset {T t r : ℝ} : localInterval T t r ⊆ Icc 0 T :=
  fun _ h ↦ ⟨(le_max_left _ _).trans h.1,h.2.trans (min_le_left _ _)⟩

theorem time_localize {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T t r : ℝ} (hr : 0 < r) (q : ℕ) (f : ℝ → E) :
    iteratedDerivWithin q f (Icc 0 T) t = iteratedDerivWithin q f (localInterval T t r) t := by
  have hI : Icc (t-r) (t+r) ∈ 𝓝 t :=
    Filter.mem_of_superset (Ioo_mem_nhds (by linarith) (by linarith)) Ioo_subset_Icc_self
  simp only [iteratedDerivWithin_eq_iteratedFDerivWithin]
  rw [← iteratedFDerivWithin_inter (s := Icc 0 T) hI, Icc_inter_Icc]
  rfl

theorem box_unique {J I : Set ℝ} {a : ℝ} (hJ : UniqueDiffOn ℝ J) (hI : UniqueDiffOn ℝ I)
    (ha : 0 < a) : UniqueDiffOn ℝ (box J I a) :=
  hJ.prod (hI.prod (uniqueDiffOn_Icc ha))

theorem box_convex {J I : Set ℝ} (hJ : Convex ℝ J) (hI : Convex ℝ I) (a : ℝ) :
    Convex ℝ (box J I a) := hJ.prod (hI.prod (convex_Icc 0 a))

def shift {P Q : Type} [NormedAddCommGroup P] [NormedAddCommGroup Q]
    [NormedSpace ℝ P] [NormedSpace ℝ Q] (A : P →L[ℝ] Q) (b : Q) : P →ᴬ[ℝ] Q :=
  { toFun := fun x ↦ A x + b
    linear := A.toLinearMap
    map_vadd' := fun x y ↦ by
      change A (y+x) + b = A y + (A x + b)
      rw [map_add,add_assoc]
    cont := A.continuous.add continuous_const }

def lineLinear (v : Parameter) : ℝ →L[ℝ] Parameter := (ContinuousLinearMap.id ℝ ℝ).smulRight v

def line (v z : Parameter) : ℝ →ᴬ[ℝ] Parameter := shift (lineLinear v) z

theorem line_norm (v z : Parameter) : ‖(line v z).contLinear‖ ≤ ‖v‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun t ↦ ?_
  change ‖t • v‖ ≤ ‖v‖ * ‖t‖
  rw [norm_smul,mul_comm]

private theorem line_derivative {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {D : Set Parameter} {V : Set ℝ} {f : Parameter → E} {t : ℝ}
    (hu : UniqueDiffOn ℝ D) (hV : UniqueDiffOn ℝ V) (hs : ContDiffOn ℝ ∞ f D)
    {v z : Parameter} (hm : MapsTo (line v z) V D) (ht : t ∈ V) (q : ℕ) :
    iteratedDerivWithin q (f ∘ line v z) V t =
      iteratedFDerivWithin ℝ q f D (line v z t) (fun _ ↦ v) := by
  rw [iteratedDerivWithin_eq_iteratedFDerivWithin,
    affine_iterated (line v z) hu hV hm ht (hs.of_le (by simp))]
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply]
  congr 1
  funext j
  change (1:ℝ) • v = v
  exact one_smul _ _

set_option maxHeartbeats 550000 in
theorem time_pull_bound {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {J I V : Set ℝ} {a c σ τ₀ B : ℝ} {f : Parameter → E} {t : ℝ}
    (hJ : Convex ℝ J) (hI : Convex ℝ I) (huJ : UniqueDiffOn ℝ J) (huI : UniqueDiffOn ℝ I)
    (huV : UniqueDiffOn ℝ V) (ha : 0 < a) (hc : 0 < c) (hc₁ : c ≤ 1) (hσ : σ ∈ Icc 0 a)
    (hσc : σ ≤ c^2) (hτ₀ : τ₀ ∈ I) (ht : t ∈ V)
    (hm : ∀ s ∈ V, s ∈ J ∧ s/c ∈ I)
    (hf : JetBound 3 (box J I a) f B)
    (hflat : ∀ s ∈ J, ∀ τ ∈ I, f (s,τ,0) = f (s,τ₀,0))
    {q : ℕ} (hq : q ≤ 2) :
    ‖iteratedDerivWithin q (fun s ↦ f (s,s/c,σ)) V t‖ ≤ 2*B := by
  let D := box J I a
  let v : Parameter := (1,c⁻¹,0)
  let v₀ : Parameter := (1,0,0)
  let z : Parameter := (0,0,σ)
  let z₀ : Parameter := (0,τ₀,0)
  have he (s : ℝ) : line v z s = (s,s/c,σ) := by
    change (s*1+0,s*c⁻¹+0,s*0+σ) = _
    simp [div_eq_mul_inv]
  have he₀ (s : ℝ) : line v 0 s = (s,s/c,0) := by
    change (s*1+0,s*c⁻¹+0,s*0+0) = _
    simp [div_eq_mul_inv]
  have heF (s : ℝ) : line v₀ z₀ s = (s,τ₀,0) := by
    change (s*1+0,s*0+τ₀,s*0+0) = _
    simp
  have hzero : (0:ℝ) ∈ Icc 0 a := ⟨le_rfl,ha.le⟩
  have hmap : MapsTo (line v z) V D := fun s hs ↦ by rw [he]; exact ⟨(hm s hs).1,(hm s hs).2,hσ⟩
  have hmap₀ : MapsTo (line v 0) V D := fun s hs ↦ by rw [he₀]; exact ⟨(hm s hs).1,(hm s hs).2,hzero⟩
  have hmapF : MapsTo (line v₀ z₀) V D := fun s hs ↦ by rw [heF]; exact ⟨(hm s hs).1,hτ₀,hzero⟩
  have hu := box_unique huJ huI ha
  have hder := line_derivative hu huV hf.smooth hmap ht q
  have hder₀ := line_derivative hu huV hf.smooth hmap₀ ht q
  have hderF := line_derivative hu huV hf.smooth hmapF ht q
  have hEq : EqOn (f ∘ line v 0) (f ∘ line v₀ z₀) V := fun s hs ↦ by
    change f (line v 0 s) = f (line v₀ z₀ s)
    rw [he₀,heF]
    exact hflat s (hm s hs).1 _ (hm s hs).2
  have hL := PullbackSymbol.jet_lipschitz hf (box_convex hJ hI a) hu hq (hmap₀ ht) (hmap ht)
  have hdist : ‖line v z t-line v 0 t‖ = σ := by
    rw [he,he₀]
    simp [Prod.norm_def,Real.norm_eq_abs,abs_of_nonneg hσ.1,hσ.1]
  rw [hdist] at hL
  have hInv : 1 ≤ c⁻¹ := (one_le_inv₀ hc).2 hc₁
  have hnv : ‖v‖ = c⁻¹ := by
    simp [v,Prod.norm_def,abs_of_pos hc,max_eq_left (inv_nonneg.mpr hc.le),max_eq_right hInv]
  have hnv₀ : ‖v₀‖ = 1 := by simp [v₀,Prod.norm_def]
  have hDiff := ContinuousMultilinearMap.le_of_opNorm_le hL (fun _ : Fin q ↦ v)
  simp only [sub_apply,Finset.prod_const,Finset.card_univ,Fintype.card_fin,
    ← hder,← hder₀] at hDiff
  have hBase := ContinuousMultilinearMap.le_of_opNorm_le
    (hf.bound q (by omega) _ (hmapF ht)) (fun _ : Fin q ↦ v₀)
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin,hnv₀,one_pow,mul_one,← hderF] at hBase
  have hCost : σ * ‖v‖^q ≤ 1 := by
    rw [hnv]
    calc
      _ ≤ c^2 * (c⁻¹)^2 := mul_le_mul hσc (pow_le_pow_right₀ hInv hq) (by positivity) (sq_nonneg _)
      _ = 1 := by rw [← mul_pow,mul_inv_cancel₀ hc.ne',one_pow]
  have hsum : ‖iteratedDerivWithin q (f ∘ line v z) V t‖ ≤ 2*B := calc
    _ ≤ ‖iteratedDerivWithin q (f ∘ line v z) V t-iteratedDerivWithin q (f ∘ line v 0) V t‖ +
      ‖iteratedDerivWithin q (f ∘ line v 0) V t‖ := by
      simpa only [sub_add_cancel] using norm_add_le
        (iteratedDerivWithin q (f ∘ line v z) V t-iteratedDerivWithin q (f ∘ line v 0) V t)
        (iteratedDerivWithin q (f ∘ line v 0) V t)
    _ ≤ B*σ*(‖v‖^q)+B := add_le_add hDiff (by rwa [iteratedDerivWithin_congr hEq ht])
    _ = B*(σ*‖v‖^q)+B := by ring
    _ ≤ _ := by linarith [mul_le_of_le_one_right hf.nonneg hCost]
  simpa only [Function.comp_def,he] using hsum

theorem mixed_time_pull_bound {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {J I V : Set ℝ} {a c σ τ₀ B : ℝ} {f : ℝ → Parameter → E} {s t : ℝ} {k q : ℕ}
    (hJ : Convex ℝ J) (hI : Convex ℝ I) (huJ : UniqueDiffOn ℝ J) (huI : UniqueDiffOn ℝ I)
    (huV : UniqueDiffOn ℝ V) (ha : 0 < a) (hc : 0 < c) (hc₁ : c ≤ 1) (hσ : σ ∈ Icc 0 a)
    (hσc : σ ≤ c^2) (hτ₀ : τ₀ ∈ I) (ht : t ∈ V)
    (hm : ∀ u ∈ V, u ∈ J ∧ u/c ∈ I)
    (hf : JetBound (3+k) (univ ×ˢ box J I a) (uncurry f) B)
    (hflat : ∀ s, ∀ u ∈ J, ∀ τ ∈ I, f s (u,τ,0) = f s (u,τ₀,0)) (hq : q ≤ 2) :
    ‖iteratedDerivWithin q (fun u ↦ iteratedDeriv k (fun x ↦ f x (u,u/c,σ)) s) V t‖ ≤ 2*B := by
  let D := box J I a
  have hu : UniqueDiffOn ℝ D := box_unique huJ huI ha
  have hF := MotionTaylor.spatial_iterated hu hf
  let A := freezeLeft (J := Parameter) s
  have hA : ‖A.contLinear‖ ≤ 1 := (ContinuousLinearMap.norm_inr_le_one ℝ ℝ Parameter)
  have hs : JetBound 3 D (fun v ↦ iteratedDeriv k (f · v) s) B :=
    hF.affine A (uniqueDiffOn_univ.prod hu) hu (fun _ hv ↦ ⟨mem_univ _,hv⟩) hA
  apply time_pull_bound hJ hI huJ huI huV ha hc hc₁ hσ hσc hτ₀ ht hm hs _ hq
  intro u hu' τ hτ
  rw [show (f · (u,τ,0)) = (f · (u,τ₀,0)) from funext (fun x ↦ hflat x u hu' τ hτ)]

end GPFilament.StageSlow
