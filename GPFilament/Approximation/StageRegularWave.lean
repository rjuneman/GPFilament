/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.StageRegularSlab
public import GPFilament.Approximation.StageRegularEnergy
public import GPFilament.Approximation.OuterWave
import all GPFilament.Wave.KirchhoffFormula

/-! # All-order estimates for the stage wave -/

@[expose] public noncomputable section

open Set MeasureTheory Function InnerProductSpace
open scoped ContDiff Laplacian

namespace GPFilament

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-- A9: an outer function that is smooth on the slab, with bounds of every order. No size is recorded. -/
structure IsOuterRegular (T : ℝ) (f : ℝ³ → ℝ → ℝ) : Prop where
  smooth : ContDiffOn ℝ ∞ (uncurry f) (univ ×ˢ Icc 0 T)
  bound : ∀ k, ∃ A, HasSlabBound T k A f ∧ (∀ j, HasSobolevBound T k A (slabDeriv f j)) ∧ HasSobolevBound T k A (slabRate T f)

namespace StageRegular

open Wave

theorem outerBounded {T : ℝ} {a : ℝ³ → ℝ → ℝ} (ha : IsOuterRegular T a) :
    Bounded univ T (uncurry a) :=
  bounded_of_bound ha.smooth fun k ↦ ⟨_,(ha.bound k).choose_spec.1⟩

theorem outerDirections {T : ℝ} (hT : 0 < T) {a : ℝ³ → ℝ → ℝ} (ha : IsOuterRegular T a) :
    (∀ j, Square univ T (direction univ T (spaceDir j) (uncurry a))) ∧
      Square univ T (direction univ T timeDir (uncurry a)) := by
  have hd (v : Point) := ((outerBounded ha).dir (unique isOpen_univ hT) v).smooth
  constructor
  · intro j
    have he : EqOn (uncurry (slabDeriv a j)) (direction univ T (spaceDir j) (uncurry a)) (domain univ T) :=
      fun p hp ↦ (space_direction isOpen_univ hp ha.smooth j).symm
    exact (square_of_sobolev hT ((hd _).congr he) fun k ↦ ⟨_,(ha.bound k).choose_spec.2.1 j⟩).congr he.symm
  · have he : EqOn (uncurry (slabRate T a)) (direction univ T timeDir (uncurry a)) (domain univ T) :=
      fun _ hp ↦ (time_direction hT hp ha.smooth).symm
    exact (square_of_sobolev hT ((hd _).congr he) fun k ↦ ⟨_,(ha.bound k).choose_spec.2.2⟩).congr he.symm

private theorem outer_of_directions {T : ℝ} (hT : 0 < T) {a : ℝ³ → ℝ → ℝ}
    (ha : Bounded univ T (uncurry a))
    (hgrad : ∀ j, Square univ T (direction univ T (spaceDir j) (uncurry a)))
    (hrate : Square univ T (direction univ T timeDir (uncurry a))) : IsOuterRegular T a := by
  refine ⟨ha.smooth,fun n ↦ ?_⟩
  have hgs (j : Fin 3) : ∃ A, HasSobolevBound T n A (slabDeriv a j) :=
    Square.sobolev hT (f := slabDeriv a j) ((hgrad j).congr fun _ hp ↦ (space_direction isOpen_univ hp ha.smooth j).symm) n
  choose D hD using hgs
  obtain ⟨C,hC⟩ := Square.sobolev hT (f := slabRate T a)
    (hrate.congr fun _ hp ↦ (time_direction hT hp ha.smooth).symm) n
  obtain ⟨B,hB⟩ := ha n
  let M := B+C+∑ j, D j
  have hDj (j : Fin 3) : 0 ≤ D j := (hD j).1
  have hs : 0 ≤ ∑ j, D j := Finset.sum_nonneg fun j _ ↦ hDj j
  have hb : B ≤ M := by dsimp [M]; linarith [hC.1]
  have hc : C ≤ M := by dsimp [M]; linarith [hB.nonneg]
  have hd (j : Fin 3) : D j ≤ M := by
    have hh := Finset.single_le_sum (f := D) (fun j _ ↦ hDj j) (Finset.mem_univ j)
    dsimp [M]; linarith [hB.nonneg,hC.1]
  have hmono {B : ℝ} {f : ℝ³ → ℝ → ℝ} (hf : HasSobolevBound T n B f) (h : B ≤ M) :
      HasSobolevBound T n M f :=
    ⟨hf.1.trans h,fun k hk t ht ↦ ⟨(hf.2 k hk t ht).1,
      (hf.2 k hk t ht).2.trans (pow_le_pow_left₀ hf.1 h 2)⟩⟩
  exact ⟨M,⟨hB.nonneg.trans hb,fun k hk x t ht ↦ (hB.bound k hk _ ⟨mem_univ _,ht⟩).trans hb⟩,
    fun j ↦ hmono (hD j) (hd j),hmono hC hc⟩

private theorem bound_dominated {T : ℝ} {f g : Point → ℝ} {C A : ℝ}
    (hf : Continuous f) (hC : 0 ≤ C)
    (hg : ∀ t ∈ Icc 0 T, Integrable (fun x ↦ g (x,t)^2) ∧ ∫ x, g (x,t)^2 ≤ A)
    (h : ∀ t ∈ Icc 0 T, ∀ x, f (x,t)^2 ≤ C * g (x,t)^2) : L2Slab T f := by
  refine ⟨C*A,fun t ht ↦ ?_⟩
  have hG := (hg t ht).1.const_mul C
  have hi := hG.mono' (((hf.comp (continuous_id.prodMk continuous_const)).pow 2).aestronglyMeasurable)
    (.of_forall fun x ↦ (Real.norm_of_nonneg (sq_nonneg _)).trans_le (h t ht x))
  exact ⟨hi,(integral_mono hi hG (h t ht)).trans
    (by rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left (hg t ht).2 hC)⟩

private theorem difference_L2 {T : ℝ} {f g : Point → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hF : L2Slab T f) (hG : L2Slab T g) : L2Slab T (f-g) := by
  obtain ⟨B,hB⟩ := hF
  obtain ⟨C,hC⟩ := hG
  refine ⟨2*(B+C),fun t ht ↦ ?_⟩
  obtain ⟨hi,hI⟩ := hB t ht
  obtain ⟨hj,hJ⟩ := hC t ht
  have he (x : ℝ³) : (f (x,t)-g (x,t))^2 ≤ 2*(f (x,t)^2+g (x,t)^2) := by
    nlinarith only [sq_nonneg (f (x,t)+g (x,t))]
  have hh := (hi.add hj).const_mul 2
  have hk := hh.mono' ((((hf.sub hg).comp (continuous_id.prodMk continuous_const)).pow 2).aestronglyMeasurable)
    (.of_forall fun x ↦ (Real.norm_of_nonneg (sq_nonneg _)).trans_le (he x))
  refine ⟨hk,(integral_mono hk hh he).trans ?_⟩
  rw [integral_const_mul]
  simp only [Pi.add_apply]
  rw [integral_add hi hj]
  linarith

private theorem dir_extension_eq {T : ℝ} (hT : 0 < T) {f g : Point → ℝ}
    (hg : ContDiff ℝ ∞ g) (he : EqOn f g (domain univ T)) (v : Point) :
    EqOn (direction univ T v f) (dir v g) (domain univ T) := by
  intro p hp
  unfold direction dir
  rw [fderivWithin_congr he (he hp),
    fderivWithin_eq_fderiv (unique isOpen_univ hT _ hp) (hg.differentiable (by simp) _)]

private theorem extension_energy {T A : ℝ} (hT : 0 < T) {a : ℝ³ → ℝ → ℝ} {g : Point → ℝ}
    (hg : ContDiff ℝ ∞ g) (he : EqOn (uncurry a) g (domain univ T))
    (h : HasSobolevBound T 1 A a) :
    L2Slab T g ∧ ∀ u, L2Slab T (dir u g) := by
  have hl (k : ℕ) (hk : k ≤ 1) (t : ℝ) (ht : t ∈ Icc 0 T) :
      Integrable (fun x ↦ ‖iteratedFDeriv ℝ k g (x,t)‖^2) ∧
        ∫ x, ‖iteratedFDeriv ℝ k g (x,t)‖^2 ≤ A^2 := by
    have heq : (fun x : ℝ³ ↦ ‖iteratedFDeriv ℝ k g (x,t)‖^2) =
        (fun x : ℝ³ ↦ ‖iteratedFDerivWithin ℝ k (uncurry a) (domain univ T) (x,t)‖^2) :=
      funext fun x ↦ congrArg (fun jet ↦ ‖jet‖^2)
        (slab_jet_eq hT hg he k (p := (x,t)) ⟨mem_univ _,ht⟩).symm
    rw [heq]
    exact h.2 k hk t ht
  constructor
  · exact ⟨A^2,fun t ht ↦ by
      simpa only [norm_iteratedFDeriv_zero,Real.norm_eq_abs,sq_abs] using hl 0 (by decide) t ht⟩
  · intro u
    let B (p : Point) := ‖fderiv ℝ g p‖
    refine bound_dominated ((dir_smooth hg u).continuous) (C := ‖u‖^2) (A := A^2) (by positivity)
      (g := B) (fun t ht ↦ by simpa only [B,norm_iteratedFDeriv_one] using hl 1 le_rfl t ht) ?_
    intro t ht x
    have hn := (fderiv ℝ g (x,t)).le_opNorm u
    rw [← sq_abs (dir u g (x,t)),← mul_pow,mul_comm (‖u‖)]
    exact pow_le_pow_left₀ (abs_nonneg _) hn 2

private theorem kirchhoff_bounds {T : ℝ} (hT : 0 < T) {F : ℝ³ → ℝ → ℝ}
    (hF : Square univ T (uncurry F)) :
    Bounded univ T (uncurry (kirchhoff F)) ∧
    ∀ v, Square univ T (direction univ T v (uncurry (kirchhoff F))) := by
  let f := uncurry (kirchhoff F)
  have hf : ContDiffOn ℝ ∞ f (domain univ T) := kirchhoff_contDiffOn hT hF.1
  have hu := unique (W := (univ : Set ℝ³)) isOpen_univ hT
  constructor
  · intro n
    obtain ⟨D,hD⟩ := global_wave_energy (n+2)
    obtain ⟨A,hA⟩ := hF.sobolev hT (n+2+3)
    refine ⟨max (D*(1+T)*A) 0,⟨le_max_right _ _,hf,fun k hk p hp ↦ ?_⟩⟩
    exact ((hD hT hF.1 hA).2 k (by omega) p.1 p.2 hp.2).trans (le_max_left _ _)
  · intro v
    let A₀ := ContinuousLinearMap.apply ℝ ℝ v
    refine ⟨A₀.contDiff.comp_contDiffOn (hf.fderivWithin hu (by simp)),fun n ↦ ?_⟩
    obtain ⟨D,hD⟩ := global_wave_energy n
    obtain ⟨A,hA⟩ := hF.sobolev hT (n+3)
    refine ⟨‖A₀‖^2*((n+1)*(D*(1+T)*A)^2), fun t ht ↦ ?_⟩
    let S (x : ℝ³) := ∑ k ∈ Finset.range (n+1), ‖iteratedFDerivWithin ℝ (k+1) f (domain univ T) (x,t)‖^2
    have hn (x : ℝ³) : 0 ≤ S x := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hi (k : ℕ) (hk : k ∈ Finset.range (n+1)) :=
      (hD hT hF.1 hA).1 (k+1) (by omega) (by have := Finset.mem_range.mp hk; omega) t ht
    have hS : Integrable S := integrable_finsetSum _ fun k hk ↦ (hi k hk).1
    have hI : ∫ x, S x ≤ (n+1)*(D*(1+T)*A)^2 := by
      unfold S
      rw [integral_finsetSum _ (fun k hk ↦ (hi k hk).1)]
      exact (Finset.sum_le_sum (fun k hk ↦ (hi k hk).2)).trans_eq (by simp)
    have hsq (x : ℝ³) : (√(S x))^2 = S x := Real.sq_sqrt (hn x)
    have hsi : IntegrableOn (fun x ↦ (√(S x))^2) (univ : Set ℝ³) := by simpa only [hsq,integrableOn_univ] using hS
    have hsb : ∫ x in (univ : Set ℝ³), (√(S x))^2 ≤ (n+1)*(D*(1+T)*A)^2 := by
      simpa only [hsq,setIntegral_univ] using hI
    obtain ⟨hj,hh⟩ := Square.scale_majorant (B := ‖A₀‖) hsi hsb
    refine ⟨fun x ↦ ‖A₀‖*√(S x),hj,hh,fun k hk x hx ↦ ?_⟩
    apply (derivative_size hu hf ⟨hx,ht⟩ v k).trans
    refine mul_le_mul_of_nonneg_left ((sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).1 ?_) A₀.opNorm_nonneg
    rw [hsq]
    exact Finset.single_le_sum (f := fun k ↦ ‖iteratedFDerivWithin ℝ (k+1) f (domain univ T) (x,t)‖^2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_range.mpr (by omega))

private theorem dir_sub {f g : Point → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (v : Point) (p : Point) : dir v (f-g) p = dir v f p - dir v g p := by
  unfold dir
  rw [fderiv_sub (hf.differentiable (by simp) p) (hg.differentiable (by simp) p)]
  rfl

private theorem waveOp_sub {f g : Point → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (p : Point) : waveOp (f-g) p = waveOp f p - waveOp g p := by
  have he (v : Point) : dir v (f-g) = dir v f - dir v g := funext (dir_sub hf hg v)
  unfold waveOp
  simp_rw [he,dir_sub (dir_smooth hf _) (dir_smooth hg _),Finset.sum_sub_distrib]
  ring

private theorem waveOp_eq {g : Point → ℝ} (hg : ContDiff ℝ ∞ g) (x : ℝ³) (t : ℝ) :
    waveOp g (x,t) = -dir temporal (dir temporal g) (x,t) + (Δ (fun y ↦ g (y,t))) x := by
  have hL : (Δ (fun y ↦ g (y,t))) x = ∑ j : Fin 3, dir (spatial j) (dir (spatial j) g) (x,t) := by
    rw [laplacian_eq_iteratedFDeriv_orthonormalBasis _ (EuclideanSpace.basisFun (Fin 3) ℝ)]
    apply Finset.sum_congr rfl
    intro j _
    rw [EuclideanSpace.basisFun_apply,iteratedFDeriv_two_apply]
    let E := EuclideanSpace.single j (1 : ℝ)
    have hG : ContDiff ℝ ∞ (fun y ↦ g (y,t)) := hg.comp (by fun_prop)
    have H := ((ContinuousLinearMap.apply ℝ ℝ E).hasFDerivAt.comp x
      ((hG.fderiv_right (m := 1) (by simp)).differentiable (by simp) x).hasFDerivAt).fderiv
    have H' := DFunLike.congr_fun H E
    change fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ g (z,t)) y E) x E =
      fderiv ℝ (fderiv ℝ (fun z ↦ g (z,t))) x E E at H'
    change fderiv ℝ (fderiv ℝ (fun y ↦ g (y,t))) x E E = _
    rw [← H']
    simp_rw [show ∀ y, fderiv ℝ (fun z ↦ g (z,t)) y E = dir (spatial j) g (y,t) from
      fun y ↦ dir_space hg y t j]
    exact dir_space (dir_smooth hg _) x t j
  rw [hL,waveOp]
  ring

private theorem wave_equation_extension {T : ℝ} (hT : 0 < T) {a : ℝ³ → ℝ → ℝ} {g : Point → ℝ}
    (hg : ContDiff ℝ ∞ g) (he : EqOn (uncurry a) g (domain univ T))
    (x : ℝ³) (t : ℝ) (ht : t ∈ Icc 0 T) :
    dir temporal g (x,t) = slabRate T a x t ∧
      waveOp g (x,t) = -slabRate T (slabRate T a) x t + (Δ (a · t)) x := by
  have he₀ (r : ℝ) (hr : r ∈ Icc 0 T) : a x r = g (x,r) := @he (x,r) ⟨mem_univ _,hr⟩
  have hrate : EqOn (slabRate T a x) (fun r ↦ dir temporal g (x,r)) (Icc 0 T) := by
    intro r hr
    rw [slabRate,derivWithin_congr he₀ (he₀ _ hr)]
    exact (dir_time hg x r).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hT _ hr)
  have hh : slabRate T (slabRate T a) x t = dir temporal (dir temporal g) (x,t) := by
    rw [slabRate,derivWithin_congr hrate (hrate ht)]
    exact (dir_time (dir_smooth hg temporal) x t).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hT _ ht)
  refine ⟨(hrate ht).symm,?_⟩
  rw [hh,show (a · t) = (fun y ↦ g (y,t)) from funext (fun y ↦ @he (y,t) ⟨mem_univ _,ht⟩)]
  exact waveOp_eq hg x t

theorem regular_wave {ε T A B D : ℝ} {m : ℕ} (hm : 1 ≤ m) (hT : 0 < T)
    {F H a b : ℝ³ → ℝ → ℝ} (h : IsOuterWave ε T m A B D F H a b)
    (hF : Square univ T (uncurry F)) (hH : Square univ T (uncurry H))
    (hHb : Bounded univ T (uncurry H)) :
    IsOuterRegular T a ∧ IsOuterRegular T b ∧ (∀ k, ∃ C, HasSobolevBound T k C b) := by
  obtain ⟨K,hK⟩ := kirchhoff_bounds hT hF
  obtain ⟨A',hA',eA⟩ := GPFilament.exists_smooth_extension hT h.smooth.1
  obtain ⟨K',hK',eK⟩ := GPFilament.exists_smooth_extension hT K.smooth
  let w := uncurry A' - uncurry K'
  have hw : ContDiff ℝ ∞ w := hA'.sub hK'
  have haEq : EqOn (uncurry a) (uncurry A') (domain univ T) := fun p hp ↦ (eA p.1 p.2 hp.2).symm
  have hkEq : EqOn (uncurry (kirchhoff F)) (uncurry K') (domain univ T) := fun p hp ↦ (eK p.1 p.2 hp.2).symm
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl,hT.le⟩
  have hwEq (x : ℝ³) (t : ℝ) (ht : t ∈ Icc 0 T) : waveOp w (x,t) = 0 := by
    have ha := (wave_equation_extension hT hA' haEq x t ht).2
    have hk := (wave_equation_extension hT hK' hkEq x t ht).2
    rw [waveOp_sub hA' hK',ha,hk,h.wave x t ht]
    exact sub_eq_zero.mpr ((kirchhoff_solves hT hF.1 x).2.2 t ht).symm
  have hw0 (x : ℝ³) : w (x,0) = 0 ∧ dir temporal w (x,0) = 0 := by
    constructor
    · change A' x 0 - K' x 0 = 0
      rw [eA _ _ h0,eK _ _ h0,(h.initial x).1,(kirchhoff_solves hT hF.1 x).1,sub_self]
    · change dir temporal (uncurry A' - uncurry K') (x,0) = 0
      rw [dir_sub hA' hK',(wave_equation_extension hT hA' haEq x 0 h0).1,
        (wave_equation_extension hT hK' hkEq x 0 h0).1,(h.initial x).2]
      exact sub_eq_zero.mpr (kirchhoff_solves hT hF.1 x).2.1.symm
  have hdA (v : Point) (hv : EnergyDirection v) :
      L2Slab T (dir v (uncurry A')) ∧ ∀ u, L2Slab T (dir u (dir v (uncurry A'))) := by
    have he := dir_extension_eq hT hA' haEq v
    have hd {f : ℝ³ → ℝ → ℝ} (hf : HasSobolevBound T m A f)
        (he' : EqOn (uncurry f) (direction univ T v (uncurry a)) (domain univ T)) :=
      extension_energy hT (dir_smooth hA' v) (he'.trans he) ⟨hf.1,fun k hk ↦ hf.2 k (hk.trans hm)⟩
    cases hv with
    | time => exact hd h.rate.2 (fun p hp ↦ (time_direction hT hp h.smooth.1).symm)
    | space j => exact hd (h.gradient j).2 (fun p hp ↦ (space_direction isOpen_univ hp h.smooth.1 j).symm)
  have hdK (v : Point) : L2Slab T (dir v (uncurry K')) ∧ ∀ u, L2Slab T (dir u (dir v (uncurry K'))) := by
    let f := curry (direction univ T v (uncurry (kirchhoff F)))
    obtain ⟨C,hC⟩ := Square.sobolev hT (f := f) (hK v) 1
    exact extension_energy hT (a := f) (dir_smooth hK' v) (dir_extension_eq hT hK' hkEq v) hC
  have hdir (v : Point) : dir v w = dir v (uncurry A') - dir v (uncurry K') :=
    funext fun p ↦ dir_sub hA' hK' v p
  have hdiff (v : Point) (hv : EnergyDirection v) : L2Slab T (dir v w) := by
    rw [hdir]
    exact difference_L2 (dir_smooth hA' v).continuous (dir_smooth hK' v).continuous (hdA v hv).1 (hdK v).1
  have hdiff₂ (u v : Point) (hv : EnergyDirection v) : L2Slab T (dir u (dir v w)) := by
    rw [hdir]
    rw [show dir u (dir v (uncurry A') - dir v (uncurry K')) =
      dir u (dir v (uncurry A')) - dir u (dir v (uncurry K')) from
        funext (dir_sub (dir_smooth hA' v) (dir_smooth hK' v) u)]
    exact difference_L2 (dir_smooth (dir_smooth hA' v) u).continuous
      (dir_smooth (dir_smooth hK' v) u).continuous ((hdA v hv).2 u) ((hdK v).2 u)
  have hz := wave_zero hT hw hdiff hdiff₂ hwEq hw0
  have he : EqOn (uncurry a) (uncurry (kirchhoff F)) (domain univ T) := by
    intro p hp
    have H := hz p.1 p.2 hp.2
    change A' p.1 p.2 - K' p.1 p.2 = 0 at H
    exact (haEq hp).trans ((sub_eq_zero.mp H).trans (hkEq hp).symm)
  have ha := K.congr he
  have hu := unique (W := (univ : Set ℝ³)) isOpen_univ hT
  have has (v : Point) : Square univ T (direction univ T v (uncurry a)) :=
    (hK v).congr fun p hp ↦ by rw [direction,direction,fderivWithin_congr he (he hp)]
  let M : ℝ →L[ℝ] ℝ := ((√2*ε) : ℝ) • ContinuousLinearMap.id ℝ ℝ
  let H₀ : ℝ →L[ℝ] ℝ := (1/2 : ℝ) • ContinuousLinearMap.id ℝ ℝ
  have hbEq : EqOn (uncurry b) (H₀ ∘ (uncurry H + M ∘ direction univ T timeDir (uncurry a))) (domain univ T) := by
    intro p hp
    change b p.1 p.2 = (1/2)*(H p.1 p.2+(√2*ε)*direction univ T timeDir (uncurry a) p)
    rw [show direction univ T timeDir (uncurry a) p = slabRate T a p.1 p.2 from
      time_direction hT hp ha.smooth,h.amplitude p.1 p.2 hp.2]
    ring
  have hb := (((hHb.add hu ((ha.dir hu timeDir).clm hu M)).clm hu H₀)).congr hbEq
  have hbs := (((hH.add MeasurableSet.univ hu ((has timeDir).clm hu M)).clm hu H₀)).congr hbEq
  exact ⟨outer_of_directions hT ha (fun _ ↦ has _) (has _),
    outer_of_directions hT hb (fun _ ↦ hbs.dir hu _) (hbs.dir hu _), hbs.sobolev hT⟩

end StageRegular
end GPFilament
