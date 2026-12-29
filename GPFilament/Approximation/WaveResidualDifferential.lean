/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.WaveResidualSetup
public import GPFilament.Approximation.WaveResidualExteriorBounds

@[expose] public noncomputable section

open Set Metric Function
open scoped ContDiff

namespace GPFilament.WaveResidual

open SymbolCalculus ProfileUpdate

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

theorem symbol_direction {m : ℕ} {B p : ℝ} {K : Set P} {V : Set ℝ²} {f : Family P}
    {τ : P} (hτ : ‖τ‖ ≤ 1) (hK : UniqueDiffOn ℝ K) (hV : IsOpen V) (hB : 0 ≤ B)
    (h : IsSymbol (m+1) B p (uSet K) V f) (j : Direction) :
    IsSymbol m B (p-j.normalCount) (uSet K) V (D K τ j f) := by
  have hU : UniqueDiffOn ℝ (uSet K) := uniqueDiffOn_univ.prod hK
  have he {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      {p : ℝ} {g : ℝ × P → ℝ² → E →L[ℝ] ℂ}
      (hg : IsSymbol m B p (uSet K) V g) (a : E) (ha : ‖a‖ ≤ 1) :
      IsSymbol m B p (uSet K) V (fun v y ↦ g v y a) := by
    let L : (E →L[ℝ] ℂ) →L[ℝ] ℂ := ContinuousLinearMap.apply ℝ ℂ a
    have hL : ‖L‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun B ↦
        (B.le_opNorm a).trans ((mul_le_of_le_one_right (norm_nonneg B) ha).trans_eq (one_mul _).symm)
    exact (SymbolCalculus.linear L hU hV hg).mono le_rfl (mul_le_of_le_one_left hB hL)
  cases j with
  | along =>
    have H := he (h.fderiv_param hU hV) (1,0) (by simp [Prod.norm_def])
    simp only [Direction.normalCount,Nat.cast_zero,sub_zero]
    exact symbol_congr H (fun z hz ↦ (along_eq_paramOp hK hV h.smooth hz.1 hz.2).symm)
  | time =>
    have H := he (h.fderiv_param hU hV) (0,τ) (by simpa [Prod.norm_def] using hτ)
    simp only [Direction.normalCount,Nat.cast_zero,sub_zero]
    exact symbol_congr H (fun z hz ↦ (time_eq_paramOp hK hV h.smooth hz.1 hz.2 τ).symm)
  | normal i =>
    simp only [Direction.normalCount,Nat.cast_one]
    exact he (h.fderiv_normal hU hV) (EuclideanSpace.single i 1)
      (by simp [EuclideanSpace.single,PiLp.norm_single])

theorem D_linear {K : Set P} {V : Set ℝ²} {f : Family P} (L : ℂ →L[ℝ] ℂ)
    (hK : UniqueDiffOn ℝ K) (hV : IsOpen V) (hf : Smooth K V f)
    {v : ℝ × P} (hv : v ∈ uSet K) {y : ℝ²} (hy : y ∈ V) (τ : P) (j : Direction) :
    D K τ j (fun v y ↦ L (f v y)) v y = L (D K τ j f v y) := by
  have hc : Smooth K V (fun v y ↦ L (f v y)) := L.contDiff.comp_contDiffOn hf
  have hU : UniqueDiffOn ℝ (uSet K) := uniqueDiffOn_univ.prod hK
  have hp := ((smooth_section_right (f := f) hf hy).differentiableOn (by simp)) v hv
  have hn := ((smooth_section_left (f := f) hf hv).contDiffAt (hV.mem_nhds hy)).differentiableAt (by simp)
  have he (z : ℝ × P) :
      fderivWithin ℝ (fun v ↦ L (f v y)) (uSet K) v z =
      L (fderivWithin ℝ (fun v ↦ f v y) (uSet K) v z) :=
    congrArg (fun A : (ℝ × P) →L[ℝ] ℂ ↦ A z)
      ((L.hasFDerivAt.comp_hasFDerivWithinAt v hp.hasFDerivWithinAt).fderivWithin (hU v hv))
  cases j with
  | along =>
    change alongDeriv (fun v y ↦ L (f v y)) v y = L (alongDeriv f v y)
    rw [along_eq_paramOp hK hV hc hv hy,along_eq_paramOp hK hV hf hv hy]
    exact he (1,0)
  | time =>
    change paramDeriv K τ (fun v y ↦ L (f v y)) v y = L (paramDeriv K τ f v y)
    rw [time_eq_paramOp hK hV hc hv hy τ,time_eq_paramOp hK hV hf hv hy τ]
    exact he (0,τ)
  | normal i =>
    exact congrArg (fun A : ℝ² →L[ℝ] ℂ ↦ A (EuclideanSpace.single i 1))
      (L.hasFDerivAt.comp y hn.hasFDerivAt).fderiv

theorem D_im_zero {K : Set P} {V : Set ℝ²} {f : Family P}
    (hK : UniqueDiffOn ℝ K) (hV : IsOpen V) (hf : Smooth K V f)
    (he : ∀ v ∈ uSet K, ∀ y ∈ V, (f v y).im = 0)
    {v : ℝ × P} (hv : v ∈ uSet K) {y : ℝ²} (hy : y ∈ V) (τ : P) (j : Direction) :
    (D K τ j f v y).im = 0 := by
  let L : ℂ →L[ℝ] ℂ := Complex.ofRealCLM.comp Complex.imCLM
  have he' : EqOn (uncurry fun v y ↦ L (f v y)) (uncurry fun _ _ ↦ (0:ℂ)) (uSet K ×ˢ V) :=
    fun z hz ↦ by change ((f z.1 z.2).im : ℂ) = 0; rw [he z.1 hz.1 z.2 hz.2,Complex.ofReal_zero]
  have H := D_congr hV he' τ j (x := (v,y)) ⟨hv,hy⟩
  change D K τ j (fun v y ↦ L (f v y)) v y = D K τ j (fun _ _ ↦ (0:ℂ)) v y at H
  rw [D_linear L hK hV hf hv hy,D_const] at H
  exact Complex.ofReal_eq_zero.mp H

theorem phase_scaled_jets {K : Set P} {V : Set ℝ²} {m : ℕ} {ε A C : ℝ} (hε : 0 < ε)
    (hC : 0 ≤ C) (hA : 0 ≤ A) {τ : P} (hτ : ‖τ‖ ≤ 1)
    (hK : UniqueDiffOn ℝ K) (hV : IsOpen V) {a : Family P}
    (h : MaterialPhaseJets (m+1) K V ε A C a) :
    ScaledJets m K V ε (fun j ↦ D K τ j a) (fun _ ↦ C*ε*A) := by
  have D₀ := symbol_direction hτ hK hV (mul_nonneg hC hA) h.value .along
  have hnorm : C*A = C*ε*A/ε := by field_simp [hε.ne']
  have D₀' := Envelope.ofSymbol D₀
  refine ⟨fun _ _ ↦ by positivity,?_ ,fun i ↦ ?_⟩
  · simpa only [Direction.normalCount,Nat.cast_zero,sub_zero,Real.rpow_zero,mul_one,← hnorm] using D₀'
  · have H := Envelope.ofSymbol ((h.normal i).mono (Nat.le_succ m) le_rfl)
    simpa only [D,Real.rpow_zero,mul_one] using H

theorem D_smul {K : Set P} {V : Set ℝ²} {f : Family P}
    (hK : UniqueDiffOn ℝ K) (hV : IsOpen V) (hf : Smooth K V f) {v : ℝ × P} (hv : v ∈ uSet K)
    {y : ℝ²} (hy : y ∈ V) (τ : P) (j : Direction) (a : ℂ) :
    D K τ j (fun v y ↦ a*f v y) v y = a*D K τ j f v y := by
  have H := D_mul (f := fun _ _ ↦ a) (g := f) hK hV contDiffOn_const hf hv hy τ j
  rw [D_const,mul_zero,add_zero] at H
  exact H

def combine (a b : ℂ) (f g : Family P) : Family P := fun v y ↦ a*f v y+b*g v y

theorem combine_smooth {K : Set P} {V : Set ℝ²} {f g : Family P}
    (hf : Smooth K V f) (hg : Smooth K V g) (a b : ℂ) : Smooth K V (combine a b f g) :=
  (hf.const_smul a).add (hg.const_smul b)

theorem D_combine {K : Set P} {V : Set ℝ²} {f g : Family P}
    (hK : UniqueDiffOn ℝ K) (hV : IsOpen V) (hf : Smooth K V f) (hg : Smooth K V g)
    (a b : ℂ) (τ : P) (j : Direction) :
    EqOn (uncurry (D K τ j (combine a b f g))) (uncurry (combine a b (D K τ j f) (D K τ j g)))
      (uSet K ×ˢ V) := by
  intro z hz
  have hf' : Smooth K V (fun v y ↦ a*f v y) := hf.const_smul a
  have hg' : Smooth K V (fun v y ↦ b*g v y) := hg.const_smul b
  have H := D_add hK hV hf' hg' hz.1 hz.2 τ j
  change _ = _ at H
  exact H.trans (congrArg₂ (· + ·) (D_smul hK hV hf hz.1 hz.2 τ j a)
    (D_smul hK hV hg hz.1 hz.2 τ j b))

theorem DD_combine {K : Set P} {V : Set ℝ²} {f g : Family P}
    (hK : UniqueDiffOn ℝ K) (hV : IsOpen V) (hf : Smooth K V f) (hg : Smooth K V g)
    (a b : ℂ) (τ : P) (i j : Direction) :
    EqOn (uncurry (D K τ i (D K τ j (combine a b f g))))
      (uncurry (combine a b (D K τ i (D K τ j f)) (D K τ i (D K τ j g)))) (uSet K ×ˢ V) := by
  intro z hz
  have H := D_congr hV (D_combine hK hV hf hg a b τ j) τ i hz
  exact H.trans (D_combine hK hV (D_smooth hK hV hf τ j) (D_smooth hK hV hg τ j) a b τ i hz)

theorem amplitude_symbols {K : Set P} {V : Set ℝ²} {m : ℕ}
    {ε G A A' C : ℝ} (hε : 0 < ε) (hG : 1 ≤ G) (hA : 0 ≤ A) (hA' : 0 ≤ A') (hC : 1 ≤ C)
    (hK : UniqueDiffOn ℝ K) (hV : IsOpen V) {τ : P} (hτ : ‖τ‖ ≤ 1)
    {aτ H : Family P}
    (hAτ : MaterialPhaseJets (m+2) K V ε A C aτ)
    (hH : IsSymbol (m+2) (ε^4*A'*G) 2 (uSet K) V H) :
    let b := combine ((√2*ε/2 : ℝ) : ℂ) (1/2) aτ H
    let B₀ (y : ℝ²) := C*(ε*A+ε^4*A'*G*scale y^2)
    let B₁ (y : ℝ²) := C*(ε^2*A+ε^4*A'*G*scale y)
    let B₂ (y : ℝ²) := C*(ε^2*A*(scale y)⁻¹+ε^4*A'*G)
    Envelope m (uSet K) V b B₀ ∧
    (∀ i : Fin 2, Envelope (m+1) (uSet K) V (D K τ (if i=0 then .along else .time) b) B₀) ∧
    (∀ j, Envelope (m+1) (uSet K) V (D K τ (.normal j) b) B₁) ∧
    Envelope m (uSet K) V (D K τ .along (D K τ .along b)) B₀ ∧
    (∀ j, Envelope m (uSet K) V (D K τ .along (D K τ (.normal j) b)) B₁) ∧
    (∀ j k, Envelope m (uSet K) V (D K τ (.normal j) (D K τ (.normal k) b)) B₂) := by
  let L : ℂ := (√2*ε/2 : ℝ)
  let N := (1/2:ℂ)
  have hU : UniqueDiffOn ℝ (uSet K) := uniqueDiffOn_univ.prod hK
  have hC₀ : 0 ≤ C := zero_le_one.trans hC
  have hG₀ : 0 ≤ G := zero_le_one.trans hG
  have hF : 0 ≤ C*A := mul_nonneg hC₀ hA
  have hF' : 0 ≤ C*ε*A := by positivity
  have hH₀ : 0 ≤ ε^4*A'*G := by positivity
  have hL : ‖L‖ ≤ ε := by
    dsimp [L]
    rw [Complex.norm_real,Real.norm_of_nonneg (by positivity)]
    have H := mul_le_mul_of_nonneg_right (show √(2:ℝ) ≤ 2 from Real.sqrt_le_iff.mpr (by norm_num)) hε.le
    linarith
  have hN : ‖N‖ ≤ C := by
    dsimp [N]
    rw [norm_div,norm_one,Complex.norm_ofNat]
    linarith
  have combineBound {i : ℕ} {a b : Family P} {F G : ℝ² → ℝ}
      (ha : Envelope i (uSet K) V a F) (hb : Envelope i (uSet K) V b G)
      (hF : ∀ y ∈ V, 0 ≤ F y) (hG : ∀ y ∈ V, 0 ≤ G y) :
      Envelope i (uSet K) V (combine L N a b) (fun y ↦ ε*F y+C*G y) :=
    ((ha.scalar hU hV L).add hU hV (hb.scalar hU hV N)).mono (fun y hy ↦
      add_le_add (mul_le_mul_of_nonneg_right hL (hF y hy)) (mul_le_mul_of_nonneg_right hN (hG y hy)))
  have sym {i : ℕ} {a b : Family P} {X Y p q : ℝ}
      (ha : IsSymbol i X p (uSet K) V a) (hb : IsSymbol i Y q (uSet K) V b)
      (hX : 0 ≤ X) (hY : 0 ≤ Y) :
      Envelope i (uSet K) V (combine L N a b)
        (fun y ↦ ε*(X*scale y^p)+C*(Y*scale y^q)) :=
    combineBound (.ofSymbol ha) (.ofSymbol hb)
      (fun y _ ↦ mul_nonneg hX (Real.rpow_nonneg (scale_pos y).le _))
      (fun y _ ↦ mul_nonneg hY (Real.rpow_nonneg (scale_pos y).le _))
  have h0 := sym (hAτ.value.mono (by omega : m ≤ m+2) le_rfl) (hH.mono (by omega) le_rfl) hF hH₀
  have hAD (d : Direction) := symbol_direction hτ hK hV hF hAτ.value d
  have hHD (d : Direction) := symbol_direction hτ hK hV hH₀ hH d
  have hDD (i j : Direction) := DD_combine hK hV hAτ.value.smooth hH.smooth L N τ i j
  have hD (i : Direction) := D_combine hK hV hAτ.value.smooth hH.smooth L N τ i
  dsimp only
  refine ⟨h0.mono (fun y hy ↦ ?_),fun i ↦ ?_,fun j ↦ ?_,?_,fun j ↦ ?_,fun j l ↦ ?_⟩
  · rw [Real.rpow_zero,mul_one,Real.rpow_two]
    ring_nf
    exact le_rfl
  · let d := if i=0 then Direction.along else Direction.time
    have H := (sym (hAD d) (hHD d) hF hH₀).congr (hD d).symm
    have he : d.normalCount = 0 := by unfold d; split <;> rfl
    refine H.mono (fun y hy ↦ ?_)
    rw [he,Nat.cast_zero,sub_zero,sub_zero,Real.rpow_zero,mul_one,Real.rpow_two]
    ring_nf
    exact le_rfl
  · have H := (sym ((hAτ.normal j).mono (by omega : m+1 ≤ m+2) le_rfl)
      (hHD (.normal j)) hF' hH₀).congr (hD (.normal j)).symm
    refine H.mono (fun y hy ↦ ?_)
    simp only [Direction.normalCount,Nat.cast_one,show (2:ℝ)-1=1 by norm_num,
      Real.rpow_zero,mul_one,Real.rpow_one]
    ring_nf
    exact le_rfl
  · have H := (sym (symbol_direction hτ hK hV hF (hAD .along) .along)
      (symbol_direction hτ hK hV hH₀ (hHD .along) .along) hF hH₀).congr (hDD .along .along).symm
    refine H.mono (fun y hy ↦ ?_)
    simp only [Direction.normalCount,Nat.cast_zero,sub_zero,Real.rpow_zero,mul_one,Real.rpow_two]
    ring_nf
    exact le_rfl
  · have H := (sym (symbol_direction hτ hK hV hF' ((hAτ.normal j).mono (by omega) le_rfl) .along)
      (symbol_direction hτ hK hV hH₀ (hHD (.normal j)) .along) hF' hH₀).congr (hDD .along (.normal j)).symm
    refine H.mono (fun y hy ↦ ?_)
    simp only [Direction.normalCount,Nat.cast_one,Nat.cast_zero,sub_zero,show (2:ℝ)-1=1 by norm_num,
      Real.rpow_zero,mul_one,Real.rpow_one]
    ring_nf
    exact le_rfl
  · have H := (sym (symbol_direction hτ hK hV hF' ((hAτ.normal l).mono (by omega) le_rfl) (.normal j))
      (symbol_direction hτ hK hV hH₀ (hHD (.normal l)) (.normal j)) hF' hH₀).congr
        (hDD (.normal j) (.normal l)).symm
    refine H.mono (fun y hy ↦ ?_)
    simp only [Direction.normalCount,Nat.cast_one,show (2:ℝ)-1-1=0 by norm_num,
      Real.rpow_zero,mul_one,zero_sub,Real.rpow_neg_one]
    ring_nf
    exact le_rfl

end GPFilament.WaveResidual
