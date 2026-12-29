/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.InitialGraphFamilyCalculus
public import GPFilament.Approximation.TransferSymbolInverse

/-! # Joint jets of the inverse arclength coordinate -/

@[expose] public noncomputable section

open Set Function Filter ContinuousLinearMap
open scoped ContDiff

namespace GPFilament.InitialGraphFamily

open PhaseKernel TransferSymbol

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

private def dilation (a : ℝ) (ha : a ≠ 0) : ℝ ≃L[ℝ] ℝ where
  toLinearEquiv :=
    { toFun := fun x ↦ a*x
      invFun := fun x ↦ a⁻¹*x
      left_inv := fun x ↦ by field_simp
      right_inv := fun x ↦ by field_simp
      map_add' := fun x y ↦ by ring
      map_smul' := fun x y ↦ by simp [smul_eq_mul]; ring }
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

private def translate (a : ℝ) : (ℝ × P) →ᴬ[ℝ] ℝ × P :=
  { toFun := fun p ↦ (p.1+a,p.2)
    linear := LinearMap.id
    map_vadd' := fun p q ↦ by ext <;> simp [add_assoc]
    cont := by fun_prop }

private theorem translate_norm (a : ℝ) : ‖(translate (P := P) a).contLinear‖ ≤ 1 :=
  ContinuousLinearMap.norm_id_le

set_option maxHeartbeats 1000000 in
/-- A uniformly nondegenerate perturbation of the identity has uniformly bounded positive-order
inverse jets. The values of the inverse coordinate itself need not be bounded. -/
theorem inverse_jets (N : ℕ) {B : ℝ} (hB : 0 ≤ B) :
    ∃ C ≥ 1, ∀ {V : Set P} {ε : ℝ} {A σ : ℝ → P → ℝ},
      IsOpen V → Convex ℝ V → 0 ≤ ε → ε ≤ 1 →
      JetBound (N+1) (univ ×ˢ V) (uncurry A) B →
      (∀ p ∈ V, StrictMono (fun s ↦ s+ε*A s p)) →
      (∀ p ∈ V, ∀ s, s = σ s p + ε*A (σ s p) p) →
      (∀ p ∈ V, ∀ s, (1/3 : ℝ) ≤ deriv (fun s ↦ s+ε*A s p) s) →
      ContDiffOn ℝ ∞ (fun x : ℝ × P ↦ (σ x.1 x.2,x.2)) (univ ×ˢ V) ∧
        ∀ j ≤ N, 1 ≤ j → ∀ x ∈ univ ×ˢ V,
          ‖iteratedFDerivWithin ℝ j (fun x : ℝ × P ↦ (σ x.1 x.2,x.2)) (univ ×ˢ V) x‖ ≤ C := by
  obtain ⟨C,hC,h⟩ := local_inverse_jet (H := ℝ) (X := ℝ) (P := P) N (D := 3)
    (show 0 ≤ 1+B by positivity)
  refine ⟨C,hC,?_⟩
  intro V ε A σ hV hVc he he₁ hA hm hright hder
  let S : Set (ℝ × P) := univ ×ˢ V
  have hS : IsOpen S := isOpen_univ.prod hV
  let I : ℝ × P → ℝ × P := fun x ↦ (σ x.1 x.2,x.2)
  have hl (x : ℝ × P) (hx : x ∈ S) :
      ∃ U, IsOpen U ∧ x ∈ U ∧ ContDiffOn ℝ ∞ I (U ∩ S) ∧
        ∀ j ≤ N, 1 ≤ j → ‖iteratedFDerivWithin ℝ j I (U ∩ S) x‖ ≤ C := by
    let a := σ x.1 x.2
    let U := Ioo (a-1) (a+1)
    let T := U ×ˢ V
    have hu : IsOpen U := isOpen_Ioo
    have ht : IsOpen T := hu.prod hV
    let G : ℝ × P → ℝ := fun y ↦ (y.1-a) + ε*A y.1 y.2
    have hAt : JetBound (N+1) T (uncurry A) B :=
      (hA.affine (translate 0) hS.uniqueDiffOn ht.uniqueDiffOn
        (fun y hy ↦ ⟨mem_univ _,hy.2⟩) (translate_norm 0)).congr
          (fun y _ ↦ by simp [translate])
    have h₁ : JetBound (N+1) T (fun y : ℝ × P ↦ y.1-a) 1 := by
      let T₀ : Set (ℝ × P) := Ioo (-1:ℝ) 1 ×ˢ V
      have ht₀ : IsOpen T₀ := isOpen_Ioo.prod hV
      have hb₀ : JetBound (N+1) T₀ (fst ℝ ℝ P) 1 :=
        JetBound.linear _ ht₀.uniqueDiffOn (ContinuousLinearMap.norm_fst_le ℝ ℝ P) (fun y hy ↦
          abs_le.mpr ⟨hy.1.1.le,hy.1.2.le⟩)
      exact (hb₀.affine (translate (-a)) ht₀.uniqueDiffOn ht.uniqueDiffOn
        (fun y hy ↦ ⟨⟨by change -1 < y.1 + -a; linarith [hy.1.1],
          by change y.1 + -a < 1; linarith [hy.1.2]⟩,hy.2⟩) (translate_norm _)).congr
        (fun y _ ↦ rfl)
    have h₂ : JetBound (N+1) T (fun y ↦ ε*A y.1 y.2) B := by
      let M := ε • ContinuousLinearMap.id ℝ ℝ
      have hM : ‖M‖ ≤ 1 := by
        dsimp only [M]
        rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg he]
        exact (mul_le_of_le_one_right he ContinuousLinearMap.norm_id_le).trans he₁
      exact ((hAt.clm M ht.uniqueDiffOn).mono
        (mul_le_of_le_one_left hB hM)).congr (fun _ _ ↦ rfl)
    have hG : JetBound (N+1) T G (1+B) := h₁.add h₂ ht.uniqueDiffOn
    have hfib (q : ℝ × P) (hq : q ∈ T) :
        ∃ e : ℝ ≃L[ℝ] ℝ, fiberDeriv G U V q = (e : ℝ →L[ℝ] ℝ) ∧ ‖(e.symm : ℝ →L[ℝ] ℝ)‖ ≤ 3 := by
      let d := deriv (fun s ↦ s+ε*A s q.2) q.1
      have hd : (1/3 : ℝ) ≤ d := hder q.2 hq.2 q.1
      have hd' : 0 < d := (by norm_num : (0:ℝ) < 1/3).trans_le hd
      let e := dilation d hd'.ne'
      have hGd := ((hG.smooth q hq).contDiffAt (ht.mem_nhds hq)).differentiableAt (by simp)
      have hdEq : fiberDeriv G U V q 1 = d := by
        have hLine : HasDerivAt (fun s : ℝ ↦ (s,q.2)) (1,0) q.1 :=
          (hasDerivAt_id q.1).prodMk (hasDerivAt_const _ _)
        have hEq : (fun s ↦ s+ε*A s q.2) = fun s ↦ G (s,q.2)+a := by
          funext s
          dsimp [G]
          ring
        change fiberDeriv G U V q 1 = deriv (fun s ↦ s+ε*A s q.2) q.1
        rw [hEq]
        have hF : HasFDerivAt G (fderiv ℝ G q) (q.1,q.2) := hGd.hasFDerivAt
        have hcD := HasFDerivAt.comp_hasDerivAt q.1 hF hLine
        have hD : HasDerivAt (fun s ↦ G (s,q.2)+a) ((fderiv ℝ G q) (1,0)) q.1 :=
          hcD.add_const a
        rw [hD.deriv]
        change (fderivWithin ℝ G T q) (1,0) = (fderiv ℝ G q) (1,0)
        rw [fderivWithin_of_mem_nhds (ht.mem_nhds hq)]
      refine ⟨e,?_,?_⟩
      · apply ContinuousLinearMap.ext
        intro r
        calc
          fiberDeriv G U V q r = fiberDeriv G U V q (r • (1:ℝ)) := by rw [smul_eq_mul,mul_one]
          _ = r • d := by rw [map_smul,hdEq]
          _ = e r := mul_comm _ _
      · apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
        intro r
        change ‖d⁻¹*r‖ ≤ 3*‖r‖
        rw [norm_mul, Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hd')]
        exact mul_le_mul_of_nonneg_right (by rw [← one_div,div_le_iff₀ hd']; linarith) (norm_nonneg _)
    obtain ⟨W,hW,hWx,J,_,_,hJs,hJr,hJb⟩ := h hu (convex_Ioo ..) hVc hV.uniqueDiffOn
      (show a ∈ U by dsimp [U]; constructor <;> linarith) hx.2 hG hfib
    let W' := (translate (P := P) (-a)) ⁻¹' W
    have hW' : IsOpen W' := (translate (P := P) (-a)).continuous.isOpen_preimage _ hW
    have hxW : x ∈ W' := by
      change translate (-a) x ∈ W
      have hh := hright x.2 hx.2 x.1
      have heq : translate (-a) x = forward G (a,x.2) := by
        apply Prod.ext
        · change x.1 + -a = a-a+ε*A a x.2
          dsimp [a] at *
          linarith
        · rfl
      rw [heq]
      exact hWx
    have hmap : MapsTo (translate (P := P) (-a)) (W' ∩ S) (W ∩ S) :=
      fun z hz ↦ ⟨hz.1,mem_univ _,hz.2.2⟩
    have hEq : EqOn I (J ∘ translate (-a)) (W' ∩ S) := by
      intro z hz
      have hh := hJr _ (hmap hz)
      have hp := congrArg Prod.snd hh
      change (J (translate (-a) z)).2 = z.2 at hp
      have hh' := congrArg Prod.fst hh
      change G (J (translate (-a) z)) = z.1 + -a at hh'
      have heq : (J (translate (-a) z)).1 + ε*A (J (translate (-a) z)).1 z.2 = z.1 := by
        unfold G at hh'
        rw [hp] at hh'
        linarith
      exact Prod.ext ((hm z.2 hz.2.2).injective ((hright z.2 hz.2.2 z.1).symm.trans heq.symm)) hp.symm
    have hU' : UniqueDiffOn ℝ (W' ∩ S) := (hW'.inter hS).uniqueDiffOn
    refine ⟨W',hW',hxW,(hJs.comp (translate (P := P) (-a)).contDiff.contDiffOn hmap).congr hEq,?_⟩
    intro j hj hj'
    rw [hEq.iteratedFDerivWithin j ⟨hxW,hx⟩]
    let τ := translate (P := P) (-a)
    have hWu : UniqueDiffOn ℝ (W ∩ S) := (hW.inter hS).uniqueDiffOn
    have hjSmooth : ContDiffOn ℝ (j : ℕ∞ω) J (W ∩ S) := hJs.of_le (by simp)
    have hJx : ‖iteratedFDerivWithin ℝ j J (W ∩ S) (τ x)‖ ≤ C :=
      hJb j hj' hj (τ x) (hmap ⟨hxW,hx⟩)
    have hNorm : ‖τ.contLinear‖ ^ j ≤ 1 := pow_le_one₀ (norm_nonneg _) (translate_norm (P := P) (-a))
    calc
      _ ≤ ‖iteratedFDerivWithin ℝ j J (W ∩ S) (τ x)‖ * ‖τ.contLinear‖ ^ j :=
        affine_iterated_bound (f := J) (n := j) (x := x) τ hWu hU' hmap ⟨hxW,hx⟩ hjSmooth
      _ ≤ ‖iteratedFDerivWithin ℝ j J (W ∩ S) (τ x)‖ :=
        mul_le_of_le_one_right (norm_nonneg _) hNorm
      _ ≤ C := hJx
  refine ⟨?_,?_⟩
  · intro x hx
    obtain ⟨U,hU,hxU,hi,_⟩ := hl x hx
    exact (hi x ⟨hxU,hx⟩).mono_of_mem_nhdsWithin
      (inter_mem (mem_nhdsWithin_of_mem_nhds (hU.mem_nhds hxU)) self_mem_nhdsWithin)
  · intro j hj hj' x hx
    obtain ⟨U,hU,hxU,_,hi⟩ := hl x hx
    have hh := hi j hj hj'
    rw [iteratedFDerivWithin_of_isOpen j (hU.inter hS) ⟨hxU,hx⟩] at hh
    rwa [iteratedFDerivWithin_of_isOpen j hS hx]

end GPFilament.InitialGraphFamily

end
