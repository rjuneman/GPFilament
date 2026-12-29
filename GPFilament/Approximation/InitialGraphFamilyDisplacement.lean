/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.InitialGraphFamilySpeed

/-! # The reparametrized displacement from the reference curve -/

@[expose] public noncomputable section

open Set Function MeasureTheory ContinuousLinearMap
open scoped ContDiff

namespace GPFilament.InitialGraphFamily

open PhaseKernel

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

def displacement (b : Background) (ε : ℝ) (h : ℝ → P → ℝ³) (R : ℝ → P → ℝ)
    (s : ℝ) (p : P) : ℝ³ :=
  R s p • (∫ t in (0:ℝ)..1, deriv b.c (s + t*(ε*R s p))) + h (s+ε*R s p) p

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
theorem displacement_eq {L 𝔞 : ℝ} {b : Background} (hb : b.IsSmooth L 𝔞)
    (ε : ℝ) (h : ℝ → P → ℝ³) (R : ℝ → P → ℝ) (s : ℝ) (p : P) :
    b.c s + ε • displacement b ε h R s p =
      b.c (s+ε*R s p) + ε • h (s+ε*R s p) p := by
  have hc := hb.loop.framed.smooth
  have hd (t : ℝ) : HasDerivAt (fun t ↦ b.c (s+t*(ε*R s p)))
      ((ε*R s p) • deriv b.c (s+t*(ε*R s p))) t := by
    have hh : HasDerivAt (fun t ↦ s+t*(ε*R s p)) (ε*R s p) t := by
      change HasDerivAt ((fun _ : ℝ ↦ s) + fun y : ℝ ↦ y*(ε*R s p)) (ε*R s p) t
      simpa only [one_mul,zero_add,id_eq] using
        (hasDerivAt_const t s).add ((hasDerivAt_id t).mul_const (ε*R s p))
    exact ((hc.differentiable (by simp) _).hasDerivAt).scomp t hh
  have hline : Continuous (fun t : ℝ ↦ s+t*(ε*R s p)) := by fun_prop
  have hcv : Continuous (fun t : ℝ ↦ deriv b.c (s+t*(ε*R s p))) :=
    (hc.deriv' (n := ∞)).continuous.comp hline
  have hint : IntervalIntegrable (fun t : ℝ ↦ (ε*R s p) • deriv b.c (s+t*(ε*R s p))) volume 0 1 := by
    have hh := (continuous_const (X := ℝ) (y := ε*R s p)).smul hcv
    change Continuous (fun t ↦ (ε*R s p) • deriv b.c (s+t*(ε*R s p))) at hh
    exact hh.intervalIntegrable 0 1
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hd t) hint
  simp only [intervalIntegral.integral_smul, one_mul,zero_mul,add_zero] at hi
  rw [displacement,smul_add,smul_smul,hi]
  abel

theorem displacement_bound {L 𝔞 : ℝ} (hL : 0 < L) {b : Background} (hb : b.IsSmooth L 𝔞)
    (N : ℕ) {B C : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C) :
    ∃ D ≥ 0, ∀ {V : Set P} {ε : ℝ} {h : ℝ → P → ℝ³} {R : ℝ → P → ℝ}, IsOpen V →
      Convex ℝ V → 0 ≤ ε → ε ≤ 1 →
      JetBound N (univ ×ˢ V) (uncurry h) B → JetBound N (univ ×ˢ V) (uncurry R) C →
      JetBound N (univ ×ˢ V) (uncurry (displacement b ε h R)) D := by
  obtain ⟨K,hK,hc⟩ := fixed_bound (P := P) hL (f := deriv b.c)
    (hb.loop.framed.smooth.deriv' (n := ∞)) (FieldChart.periodic_deriv hb.loop.periodic) N
  let M := ‖ContinuousLinearMap.mul ℝ ℝ‖*(2:ℝ)^N*C*1
  let J := N.factorial*K*(max 1 (1+M))^N
  let H := N.factorial*B*(max 1 (1+C))^N
  let D := ‖ContinuousLinearMap.lsmul ℝ ℝ (E := ℝ³)‖*(2:ℝ)^N*C*J+H
  refine ⟨D,by positivity,?_⟩
  intro V ε h R hV hVc he he₁ hh hR
  let S : Set (ℝ × P) := univ ×ˢ V
  have hS : IsOpen S := isOpen_univ.prod hV
  let Q : Set ((ℝ × P) × ℝ) := S ×ˢ Icc 0 1
  have hQ : UniqueDiffOn ℝ Q := hS.uniqueDiffOn.prod (uniqueDiffOn_Icc (by norm_num : (0:ℝ) < 1))
  have hm := (scale_bound hR hS.uniqueDiffOn ε).mono (D := C)
    (by rw [abs_of_nonneg he]; exact mul_le_of_le_one_left hC he₁)
  have hf := hm.affine (fst ℝ (ℝ × P) ℝ).toContinuousAffineMap hS.uniqueDiffOn hQ
    (fun x hx ↦ hx.1) (ContinuousLinearMap.norm_fst_le ..)
  have ht : JetBound N Q (snd ℝ (ℝ × P) ℝ) 1 :=
    JetBound.linear _ hQ (ContinuousLinearMap.norm_snd_le ..)
      (fun x hx ↦ abs_le.mpr ⟨(by norm_num : (-1:ℝ) ≤ 0).trans hx.2.1,hx.2.2⟩)
  have hProd := hf.bilinear (ContinuousLinearMap.mul ℝ ℝ) ht hQ
  let inl' := inl ℝ ℝ P
  have hDis := (hProd.clm inl' hQ).mono (mul_le_of_le_one_left (by positivity : 0 ≤ M) (norm_inl_le_one ..))
  let G (q : (ℝ × P) × ℝ) : ℝ × P := q.1 + inl' ((ε*R q.1.1 q.1.2)*q.2)
  have hG : ContDiffOn ℝ ∞ G Q := (fst ℝ (ℝ × P) ℝ).contDiff.contDiffOn.add hDis.smooth
  have hGm : MapsTo G Q S := fun q hq ↦ ⟨mem_univ _,by simpa [G,inl',inl_apply] using hq.1.2⟩
  have hGc := comp_bound hQ hS.uniqueDiffOn hG (hc hV) hGm (le_max_left 1 (1+M))
    (fun j hj hj' x hx ↦ (positive_add_linear hQ (fst ℝ (ℝ × P) ℝ) hDis hj hj' hx).trans
      ((add_le_add (ContinuousLinearMap.norm_fst_le ℝ (ℝ × P) ℝ) (le_refl M)).trans
        (le_max_right 1 (1+M))))
  have hi := integral_bound hS (convex_univ.prod hVc) (by norm_num : (0:ℝ) < 1)
    (hGc.congr (g := uncurry fun x t ↦ deriv b.c (x.1+t*(ε*R x.1 x.2)))
      (fun x _ ↦ by
        change deriv b.c (x.1.1+x.2*(ε*R x.1.1 x.1.2)) =
          deriv b.c (x.1.1+((ε*R x.1.1 x.1.2)*x.2))
        rw [mul_comm x.2]))
  have hi' : JetBound N S (fun x : ℝ × P ↦ ∫ t in (0:ℝ)..1, deriv b.c (x.1+t*(ε*R x.1 x.2))) J := by
    simpa only [sub_zero,one_mul,J] using hi
  have hD := (hm.clm inl' hS.uniqueDiffOn).mono (mul_le_of_le_one_left hC (norm_inl_le_one ..))
  let I (x : ℝ × P) := x + inl' (ε*R x.1 x.2)
  have hIs : ContDiffOn ℝ ∞ I S := contDiffOn_id.add hD.smooth
  have hIm : MapsTo I S S := fun x hx ↦ ⟨mem_univ _,by simpa [I,inl',inl_apply] using hx.2⟩
  have hI := comp_bound hS.uniqueDiffOn hS.uniqueDiffOn hIs hh hIm (le_max_left 1 (1+C))
    (fun j hj hj' x hx ↦ (positive_add_linear hS.uniqueDiffOn (ContinuousLinearMap.id ℝ (ℝ × P))
      hD hj hj' hx).trans ((add_le_add (norm_id_le (𝕜 := ℝ) (E := ℝ × P)) (le_refl C)).trans
        (le_max_right 1 (1+C))))
  exact ((hR.bilinear (ContinuousLinearMap.lsmul ℝ ℝ (E := ℝ³)) hi' hS.uniqueDiffOn).add hI
    hS.uniqueDiffOn).congr (fun _ _ ↦ by simp [displacement,Function.uncurry,I,inl',inl_apply])

end GPFilament.InitialGraphFamily

end
