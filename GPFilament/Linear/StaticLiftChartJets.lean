/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.CalculusJets
public import GPFilament.Linear.LiftGramParameter
public import GPFilament.Linear.LiftStaticDirections

/-! # Pointwise jets in a chart with the normal coordinates dilated -/

@[expose] public noncomputable section

open Set Metric Function Filter
open scoped ContDiff Topology

namespace GPFilament.StaticLift

open PhaseKernel SymbolCalculus

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "Q" => ℝ × ℝ²

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

def dilatedChart (d : ℝ) (y : ℝ²) (u : Q) : Q := (u.1, y + d • u.2)

theorem dilatedChart_smooth (d : ℝ) (y : ℝ²) :
    ContDiff ℝ ∞ (dilatedChart d y) :=
  contDiff_fst.prodMk (contDiff_const.add (contDiff_snd.const_smul d))

structure JetAt {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (m : ℕ) (f : X → E) (x : X) (A : ℝ) : Prop where
  smooth : ContDiffAt ℝ ∞ f x
  bound : ∀ i ≤ m, ‖iteratedFDeriv ℝ i f x‖ ≤ A

namespace JetAt

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem value {m : ℕ} {f : X → E} {x : X} {A : ℝ} (h : JetAt m f x A) :
    ‖f x‖ ≤ A := by simpa only [norm_iteratedFDeriv_zero] using h.bound 0 m.zero_le

theorem nonneg {m : ℕ} {f : X → E} {x : X} {A : ℝ} (h : JetAt m f x A) : 0 ≤ A :=
  (norm_nonneg _).trans h.value

theorem mono {m n : ℕ} {f : X → E} {x : X} {A B : ℝ} (h : JetAt m f x A)
    (hn : n ≤ m) (hAB : A ≤ B) : JetAt n f x B :=
  ⟨h.smooth, fun i hi ↦ (h.bound i (hi.trans hn)).trans hAB⟩

theorem congr_nhds {m : ℕ} {x : X} {f g : X → E} {A : ℝ}
    (h : JetAt m f x A) (he : g =ᶠ[𝓝 x] f) : JetAt m g x A := by
  refine ⟨h.smooth.congr_of_eventuallyEq he, fun i hi ↦ ?_⟩
  have hu : g =ᶠ[𝓝[univ] x] f := by simpa using he
  have he' := hu.iteratedFDerivWithin_eq (𝕜 := ℝ) he.eq_of_nhds i
  rw [iteratedFDerivWithin_univ,iteratedFDerivWithin_univ] at he'
  rw [he']
  exact h.bound i hi

theorem bilinear {m : ℕ} {f : X → E} {g : X → F} {x : X} {A B : ℝ}
    (hf : JetAt m f x A) (hg : JetAt m g x B) (L : E →L[ℝ] F →L[ℝ] G) :
    JetAt m (fun u ↦ L (f u) (g u)) x (‖L‖*(2:ℝ)^m*A*B) := by
  have hs : ContDiffAt ℝ ∞ (fun u ↦ L (f u) (g u)) x :=
    L.isBoundedBilinearMap.contDiff.contDiffAt.comp x (hf.smooth.prodMk hg.smooth)
  refine ⟨hs, fun i hi ↦ ?_⟩
  obtain ⟨U,hU,hx,hfU,hgU⟩ :
      ∃ U, IsOpen U ∧ x ∈ U ∧ ContDiffOn ℝ i f U ∧ ContDiffOn ℝ i g U := by
    obtain ⟨U,hU,hUx,hfU⟩ :=
      (hf.smooth.contDiffWithinAt (s := univ)).contDiffOn' (m := (i : ℕ∞ω)) (by simp) (by simp)
    obtain ⟨V,hV,hVx,hgV⟩ :=
      (hg.smooth.contDiffWithinAt (s := univ)).contDiffOn' (m := (i : ℕ∞ω)) (by simp) (by simp)
    simp only [insert_eq_of_mem (mem_univ x),univ_inter] at hfU hgV
    exact ⟨U ∩ V,hU.inter hV,⟨hUx,hVx⟩,hfU.mono inter_subset_left,hgV.mono inter_subset_right⟩
  rw [← iteratedFDerivWithin_of_isOpen _ hU hx]
  have h := bilinear_iterated_bound L hU.uniqueDiffOn hx hfU hgU hf.nonneg hg.nonneg
    (fun j hj ↦ by rw [iteratedFDerivWithin_of_isOpen _ hU hx]; exact hf.bound j (hj.trans hi))
    (fun j hj ↦ by rw [iteratedFDerivWithin_of_isOpen _ hU hx]; exact hg.bound j (hj.trans hi))
  have hh := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hi
  exact h.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh (norm_nonneg L)) hf.nonneg) hg.nonneg)

theorem fderiv {m : ℕ} {f : X → E} {x : X} {A : ℝ} (h : JetAt (m+1) f x A) :
    JetAt m (fderiv ℝ f) x A := by
  refine ⟨h.smooth.fderiv_right (m := ∞) (by simp),fun i hi ↦ ?_⟩
  rw [norm_iteratedFDeriv_fderiv]
  exact h.bound (i+1) (Nat.add_le_add_right hi 1)

theorem along {m : ℕ} {f : X → E} {Y : X → X} {x : X} {A B : ℝ}
    (hf : JetAt (m+1) f x A) (hY : JetAt m Y x B) :
    JetAt m (LiftStatic.along Y f) x ((2:ℝ)^m*A*B) := by
  let L : (X →L[ℝ] E) →L[ℝ] X →L[ℝ] E := ContinuousLinearMap.id ℝ _
  exact (hf.fderiv.bilinear hY L).mono le_rfl (by
    have hL : ‖L‖ ≤ 1 := ContinuousLinearMap.norm_id_le
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hL (by positivity)) hf.nonneg) hY.nonneg).trans_eq (by ring))

theorem clm {m : ℕ} {f : X → E} {x : X} {A : ℝ} (hf : JetAt m f x A)
    (L : E →L[ℝ] F) : JetAt m (L ∘ f) x (‖L‖*A) := by
  refine ⟨L.contDiff.contDiffAt.comp x hf.smooth,fun i hi ↦ ?_⟩
  exact (L.norm_iteratedFDeriv_comp_left hf.smooth (by simp)).trans
    (mul_le_mul_of_nonneg_left (hf.bound i hi) (norm_nonneg L))

theorem add {m : ℕ} {f g : X → E} {x : X} {A B : ℝ}
    (hf : JetAt m f x A) (hg : JetAt m g x B) : JetAt m (f+g) x (A+B) := by
  refine ⟨hf.smooth.add hg.smooth,fun i hi ↦ ?_⟩
  rw [iteratedFDeriv_add_apply (hf.smooth.of_le (by simp)) (hg.smooth.of_le (by simp))]
  exact (norm_add_le ..).trans (add_le_add (hf.bound i hi) (hg.bound i hi))

theorem comp {m : ℕ} {f : X → E} {g : E → F} {x : X} {A B : ℝ} (hf : JetAt m f x A)
    (hg : JetAt m g (f x) B) :
    JetAt m (g ∘ f) x ((m.factorial:ℝ)*B*(max 1 A)^m) := by
  refine ⟨hg.smooth.comp x hf.smooth,fun i hi ↦ ?_⟩
  let k := max 1 A
  obtain ⟨S,hS,hx,hfS⟩ :=
    (hf.smooth.contDiffWithinAt (s := univ)).contDiffOn' (m := (i : ℕ∞ω)) (by simp) (by simp)
  obtain ⟨U,hU,hfx,hgU⟩ :=
    (hg.smooth.contDiffWithinAt (s := univ)).contDiffOn' (m := (i : ℕ∞ω)) (by simp) (by simp)
  simp only [insert_eq_of_mem (mem_univ _),univ_inter] at hfS hgU
  have hh : S ∩ f ⁻¹' U ∈ 𝓝 x :=
    inter_mem (hS.mem_nhds hx) (hf.smooth.continuousAt.eventually (hU.mem_nhds hfx))
  obtain ⟨D,hD,hDo,hxD⟩ := _root_.mem_nhds_iff.mp hh
  have ht : MapsTo f D U := fun p hp ↦ (hD hp).2
  rw [← iteratedFDerivWithin_of_isOpen _ hDo hxD]
  refine (norm_iteratedFDerivWithin_comp_le hgU (hfS.mono (fun p hp ↦ (hD hp).1)) le_rfl
    hU.uniqueDiffOn hDo.uniqueDiffOn ht hxD (C := B) (D := k) ?_ ?_).trans ?_
  · intro j hj
    rw [iteratedFDerivWithin_of_isOpen _ hU hfx]
    exact hg.bound j (hj.trans hi)
  · intro j hj hj'
    rw [iteratedFDerivWithin_of_isOpen _ hDo hxD]
    exact ((hf.bound j (hj'.trans hi)).trans (le_max_right _ _)).trans (le_self_pow₀ (le_max_left _ _) (by omega))
  · exact mul_le_mul
      (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.factorial_le hi) hg.nonneg)
      (pow_le_pow_right₀ (le_max_left _ _) hi) (by positivity) (by positivity [hg.nonneg])

end JetAt

theorem jetAt_of_mixed {f : Q → E} {J : Set ℝ} {D : Set ℝ²} {s : ℝ} {y : ℝ²}
    {d A : ℝ} {m : ℕ} (hJ : IsOpen J) (hD : IsOpen D) (hs : s ∈ J) (hy : y ∈ D)
    (hd : 0 < d) (hA : 0 ≤ A) (hf : ContDiffOn ℝ ∞ f (J ×ˢ D))
    (hb : ∀ j k, j+k ≤ m →
      d^k * ‖iteratedDeriv j (fun z ↦ iteratedFDeriv ℝ k (fun v ↦ f (z,v)) y) s‖ ≤ A) :
    JetAt m (f ∘ dilatedChart d y) (s,0) ((2:ℝ)^m*A) := by
  let R := dilateAt d y
  let V := R ⁻¹' D
  let g (z : ℝ) (v : ℝ²) := f (z,R v)
  have hV : IsOpen V := hD.preimage R.continuous
  have h0 : (0 : ℝ²) ∈ V := by simpa [V,R,dilateAt] using hy
  have hg : ContDiffOn ℝ ∞ (uncurry g) (J ×ˢ V) :=
    hf.comp (dilatedChart_smooth d y).contDiffOn (fun p hp ↦ ⟨hp.1,hp.2⟩)
  have hm (j k : ℕ) (hjk : j+k ≤ m) :
      ‖iteratedFDerivWithin ℝ j (fun z ↦ iteratedFDeriv ℝ k (g z) 0) J s‖ ≤ A := by
    have he : EqOn (fun z ↦ iteratedFDeriv ℝ k (g z) 0)
        (d^k • fun z ↦ iteratedFDeriv ℝ k (fun v ↦ f (z,v)) y) J := fun z hz ↦
      iterated_dilateAt hD hy k ((smooth_section_left (f := fun z v ↦ f (z,v)) hf hz).of_le
        (by simp : (k : ℕ∞ω) ≤ ∞)) d
    have hFs := partial_iterated_smooth hJ.uniqueDiffOn hD hy hf k
    rw [he.iteratedFDerivWithin j hs,
      iteratedFDerivWithin_const_smul_apply ((hFs s hs).of_le (by simp : (j : ℕ∞ω) ≤ ∞))
        hJ.uniqueDiffOn hs, norm_smul,Real.norm_of_nonneg (pow_nonneg hd.le _),
      iteratedFDerivWithin_of_isOpen _ hJ hs, norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    exact hb j k hjk
  refine ⟨hg.contDiffAt ((hJ.prod hV).mem_nhds ⟨hs,h0⟩), fun n hn ↦ ?_⟩
  have H := joint_jet_bound hJ.uniqueDiffOn hV hg hs h0 n hA (fun j k hj a b ↦ by
    rw [mixed_eval hJ.uniqueDiffOn hV hg hs h0 a b]
    exact ContinuousMultilinearMap.le_of_opNorm_le
      (ContinuousMultilinearMap.le_of_opNorm_le (hm j k (hj.trans hn)) a) b)
  rw [iteratedFDerivWithin_of_isOpen _ (hJ.prod hV) ⟨hs,h0⟩] at H
  exact H.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hn) hA)

theorem tubeJet_zero_time {F : ℝ → ℝ² → ℝ → E} {T s t : ℝ} {y : ℝ²}
    {i k : ℕ} :
    tubeJet T F i k 0 s y t = iteratedDeriv k (fun z ↦ iteratedFDeriv ℝ i (fun v ↦ F z v t) y) s := by
  simp only [tubeJet,iteratedDerivWithin_zero]

theorem normal_mixed_le {f : Q → E} {J : Set ℝ} {D : Set ℝ²} {s : ℝ} {y a : ℝ²}
    (hJ : IsOpen J) (hD : IsOpen D) (hs : s ∈ J) (hy : y ∈ D)
    (hf : ContDiffOn ℝ ∞ f (J ×ˢ D)) (j k : ℕ) :
    ‖iteratedDeriv j (fun z ↦ iteratedFDeriv ℝ k
      (fun v ↦ fderiv ℝ (fun u ↦ f (z,u)) v a) y) s‖ ≤
      ‖iteratedDeriv j (fun z ↦ iteratedFDeriv ℝ (k+1) (fun u ↦ f (z,u)) y) s‖ * ‖a‖ := by
  let I := continuousMultilinearCurryRightEquiv' ℝ k ℝ² E
  let J' := (ContinuousLinearMap.flipMultilinearEquiv ℝ (fun _ : Fin k ↦ ℝ²) ℝ² E).symm
  let L : (ℝ² [×(k+1)]→L[ℝ] E) →L[ℝ] (ℝ² [×k]→L[ℝ] E) :=
    (ContinuousLinearMap.apply ℝ _ a).comp (J'.toContinuousLinearMap.comp I.toLinearIsometry.toContinuousLinearMap)
  have he : (fun z ↦ iteratedFDeriv ℝ k (fun v ↦ fderiv ℝ (fun u ↦ f (z,u)) v a) y)
      =ᶠ[𝓝 s] L ∘ fun z ↦ iteratedFDeriv ℝ (k+1) (fun u ↦ f (z,u)) y := by
    filter_upwards [hJ.mem_nhds hs] with z hz
    ext b
    exact normalOp_iterated_apply hD (smooth_section_left (f := fun z v ↦ f (z,v)) hf hz) hy b a
  have hL : ‖L‖ ≤ ‖a‖ := by
    refine L.opNorm_le_bound (norm_nonneg _) fun A ↦ ?_
    refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun u ↦ ?_
    change ‖A (Fin.snoc u a)‖ ≤ _
    refine (A.le_opNorm (Fin.snoc u a)).trans_eq ?_
    simp only [Fin.prod_univ_castSucc,Fin.snoc_castSucc,Fin.snoc_last]
    ring
  have hc := (partial_iterated_smooth hJ.uniqueDiffOn hD hy hf (k+1)).contDiffAt (hJ.mem_nhds hs)
  rw [← norm_iteratedFDeriv_eq_norm_iteratedDeriv,← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  have he' := (he.filter_mono (nhdsWithin_le_nhds (s := (univ : Set ℝ)))).iteratedFDerivWithin_eq
    (𝕜 := ℝ) he.eq_of_nhds j
  rw [iteratedFDerivWithin_univ,iteratedFDerivWithin_univ] at he'
  rw [he']
  exact (L.norm_iteratedFDeriv_comp_left hc (by simp)).trans
    ((mul_le_mul_of_nonneg_right hL (norm_nonneg _)).trans_eq (mul_comm _ _))

theorem jetAt_of_normal_mixed {f : Q → E} {J : Set ℝ} {D : Set ℝ²} {s : ℝ} {y a : ℝ²}
    {d A : ℝ} {m : ℕ} (hJ : IsOpen J) (hD : IsOpen D) (hs : s ∈ J) (hy : y ∈ D)
    (hd : 0 < d) (hA : 0 ≤ A) (hf : ContDiffOn ℝ ∞ f (J ×ˢ D))
    (hb : ∀ j k, j+k ≤ m →
      d^(k+1) * ‖iteratedDeriv j (fun z ↦ iteratedFDeriv ℝ (k+1) (fun v ↦ f (z,v)) y) s‖ ≤ A) :
    JetAt m ((fun q : Q ↦ fderiv ℝ (fun v ↦ f (q.1,v)) q.2 a) ∘ dilatedChart d y)
      (s,0) ((2:ℝ)^m*(A*‖a‖/d)) := by
  refine jetAt_of_mixed hJ hD hs hy hd (by positivity)
    (smooth_normalOp (f := fun z v ↦ f (z,v)) hJ.uniqueDiffOn hD hf a) (fun j k hjk ↦ ?_)
  refine (mul_le_mul_of_nonneg_left (normal_mixed_le hJ hD hs hy hf j k) (pow_nonneg hd.le _)).trans ?_
  apply (le_div_iff₀ hd).2
  have h := mul_le_mul_of_nonneg_right (hb j k hjk) (norm_nonneg a)
  convert h using 1
  rw [pow_succ]
  ring

end GPFilament.StaticLift

end
