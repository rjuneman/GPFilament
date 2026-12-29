/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.UpdateDifferential

/-! # The product formulas for the tube operator -/

@[expose] public noncomputable section

open Set Function
open scoped ContDiff Laplacian

namespace GPFilament.ProfileUpdate

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

def secondSum (T : TubeCoefficients P) (v : ℝ × P) (y : ℝ²) (u : Direction → Direction → ℂ) : ℂ :=
  (∑ i, u (.normal i) (.normal i)) + T.a v y * u .along .along
  + ∑ j, T.a₁ j v y * u .along (.normal j)
  + ∑ j, ∑ k, T.a₂ j k v y * u (.normal j) (.normal k)

def firstSum (T : TubeCoefficients P) (v : ℝ × P) (y : ℝ²) (u : Direction → ℂ) : ℂ :=
  Complex.I * T.σ * u .time + T.b 0 v y * u .along + T.b 1 v y * u .time
    + ∑ j, T.b₁ j v y * u (.normal j)

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
theorem secondSum_add (T : TubeCoefficients P) (v : ℝ × P) (y : ℝ²)
    (u w : Direction → Direction → ℂ) :
    secondSum T v y (fun i j ↦ u i j + w i j) = secondSum T v y u + secondSum T v y w := by
  simp only [secondSum,mul_add,Finset.sum_add_distrib]
  ring

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
theorem secondSum_mul (T : TubeCoefficients P) (v : ℝ × P) (y : ℝ²)
    (a : ℂ) (u : Direction → Direction → ℂ) :
    secondSum T v y (fun i j ↦ a * u i j) = a * secondSum T v y u := by
  simp only [secondSum,mul_add,Finset.mul_sum]
  have h (c d : ℂ) : c*(a*d) = a*(c*d) := by ring
  simp only [h]

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
theorem firstSum_add (T : TubeCoefficients P) (v : ℝ × P) (y : ℝ²)
    (u w : Direction → ℂ) :
    firstSum T v y (fun i ↦ u i + w i) = firstSum T v y u + firstSum T v y w := by
  simp only [firstSum,mul_add,Finset.sum_add_distrib]
  ring

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
theorem firstSum_mul (T : TubeCoefficients P) (v : ℝ × P) (y : ℝ²)
    (a : ℂ) (u : Direction → ℂ) :
    firstSum T v y (fun i ↦ a * u i) = a * firstSum T v y u := by
  simp only [firstSum,mul_add,Finset.mul_sum]
  have h (c d : ℂ) : c*(a*d) = a*(c*d) := by ring
  simp only [h]

def op (T : TubeCoefficients P) (K : Set P) (f : Family P) (v : ℝ × P) (y : ℝ²) : ℂ :=
  secondSum T v y (fun i j ↦ D K T.τ i (D K T.τ j f) v y)
    + firstSum T v y (fun i ↦ D K T.τ i f v y)

def gamma (T : TubeCoefficients P) (K : Set P) (f g : Family P) (v : ℝ × P) (y : ℝ²) : ℂ :=
  secondSum T v y (fun i j ↦ D K T.τ i f v y * D K T.τ j g v y)

def symGamma (T : TubeCoefficients P) (K : Set P) (f g : Family P) (v : ℝ × P) (y : ℝ²) : ℂ :=
  gamma T K f g v y + gamma T K g f v y

def flat : TubeCoefficients P where
  σ := 0
  τ := 0
  a := 0
  a₁ := 0
  a₂ := 0
  b := 0
  b₁ := 0

theorem apply_eq_op {T : TubeCoefficients P} {K : Set P} {V : Set ℝ²} {f : Family P}
    (hV : IsOpen V) (hf : Smooth K V f) {v : ℝ × P} (hv : v ∈ uSet K)
    {y : ℝ²} (hy : y ∈ V) :
    T.apply K f v y = op T K f v y := by
  rw [TubeCoefficients.apply,laplacian_eq_normal hV hf hv hy]
  simp only [op,secondSum,firstSum,D]
  ring

theorem op_flat {K : Set P} {V : Set ℝ²} {f : Family P} (hV : IsOpen V)
    (hf : Smooth K V f) {v : ℝ × P} (hv : v ∈ uSet K) {y : ℝ²} (hy : y ∈ V) :
    op flat K f v y = Δ (f v) y := by
  rw [laplacian_eq_normal hV hf hv hy]
  simp [op,secondSum,firstSum,D,flat]

theorem op_add {T : TubeCoefficients P} {K : Set P} {V : Set ℝ²} {f g : Family P}
    (hK : UniqueDiffOn ℝ K) (hV : IsOpen V) (hf : Smooth K V f) (hg : Smooth K V g)
    {v : ℝ × P} (hv : v ∈ uSet K) {y : ℝ²} (hy : y ∈ V) :
    op T K (f+g) v y = op T K f v y + op T K g v y := by
  have he (j : Direction) :
      EqOn (uncurry (D K T.τ j (f+g))) (uncurry (D K T.τ j f + D K T.τ j g)) (uSet K ×ˢ V) :=
    fun z hz ↦ D_add hK hV hf hg hz.1 hz.2 T.τ j
  have h₂ (i j : Direction) : D K T.τ i (D K T.τ j (f+g)) v y =
      D K T.τ i (D K T.τ j f) v y + D K T.τ i (D K T.τ j g) v y :=
    (D_congr hV (he j) T.τ i (show (v,y) ∈ uSet K ×ˢ V from ⟨hv,hy⟩)).trans
      (D_add hK hV (D_smooth hK hV hf T.τ j) (D_smooth hK hV hg T.τ j) hv hy T.τ i)
  unfold op
  rw [show (fun i j ↦ D K T.τ i (D K T.τ j (f+g)) v y) = _ from funext fun i ↦ funext (h₂ i),
    show (fun i ↦ D K T.τ i (f+g) v y) = _ from funext (D_add hK hV hf hg hv hy T.τ),
    secondSum_add,firstSum_add]
  ring

theorem gamma_add_left {T : TubeCoefficients P} {K : Set P} {V : Set ℝ²} {f g h : Family P}
    (hK : UniqueDiffOn ℝ K) (hV : IsOpen V) (hf : Smooth K V f) (hg : Smooth K V g)
    {v : ℝ × P} (hv : v ∈ uSet K) {y : ℝ²} (hy : y ∈ V) :
    gamma T K (f+g) h v y = gamma T K f h v y + gamma T K g h v y := by
  unfold gamma
  rw [show (fun i j ↦ D K T.τ i (f+g) v y * D K T.τ j h v y) = _ from
    funext fun i ↦ funext fun j ↦ by rw [D_add hK hV hf hg hv hy,add_mul],
    secondSum_add]

theorem gamma_add_right {T : TubeCoefficients P} {K : Set P} {V : Set ℝ²} {f g h : Family P}
    (hK : UniqueDiffOn ℝ K) (hV : IsOpen V) (hg : Smooth K V g) (hh : Smooth K V h)
    {v : ℝ × P} (hv : v ∈ uSet K) {y : ℝ²} (hy : y ∈ V) :
    gamma T K f (g+h) v y = gamma T K f g v y + gamma T K f h v y := by
  unfold gamma
  rw [show (fun i j ↦ D K T.τ i f v y * D K T.τ j (g+h) v y) = _ from
    funext fun i ↦ funext fun j ↦ by rw [D_add hK hV hg hh hv hy,mul_add],
    secondSum_add]

theorem op_mul {T : TubeCoefficients P} {K : Set P} {V : Set ℝ²} {f g : Family P}
    (hK : UniqueDiffOn ℝ K) (hV : IsOpen V) (hf : Smooth K V f) (hg : Smooth K V g)
    {v : ℝ × P} (hv : v ∈ uSet K) {y : ℝ²} (hy : y ∈ V) :
    op T K (f*g) v y = f v y * op T K g v y + g v y * op T K f v y + symGamma T K f g v y := by
  have h₂ (i j : Direction) : D K T.τ i (D K T.τ j (f*g)) v y =
      (f v y * D K T.τ i (D K T.τ j g) v y + g v y * D K T.τ i (D K T.τ j f) v y)
      + (D K T.τ i f v y * D K T.τ j g v y + D K T.τ i g v y * D K T.τ j f v y) := by
    let Fj := D K T.τ j f
    let Gj := D K T.τ j g
    have hF := D_smooth hK hV hf T.τ j
    have hG := D_smooth hK hV hg T.τ j
    have he : EqOn (uncurry (D K T.τ j (f*g))) (uncurry (f*Gj+g*Fj)) (uSet K ×ˢ V) :=
      fun z hz ↦ D_mul hK hV hf hg hz.1 hz.2 T.τ j
    have H : D K T.τ i (D K T.τ j (f*g)) v y = D K T.τ i (f*Gj+g*Fj) v y :=
      D_congr hV he T.τ i (show (v,y) ∈ uSet K ×ˢ V from ⟨hv,hy⟩)
    rw [H, D_add (f := f*Gj) (g := g*Fj) hK hV (hf.mul hG) (hg.mul hF) hv hy,
      D_mul (g := Gj) hK hV hf hG hv hy,D_mul (g := Fj) hK hV hg hF hv hy]
    change f v y * D K T.τ i Gj v y + Gj v y * D K T.τ i f v y +
      (g v y * D K T.τ i Fj v y + Fj v y * D K T.τ i g v y) = _
    change _ = _ + (D K T.τ i f v y * Gj v y + D K T.τ i g v y * Fj v y)
    ring
  unfold op symGamma gamma
  rw [show (fun i j ↦ D K T.τ i (D K T.τ j (f*g)) v y) = _ from funext fun i ↦ funext (h₂ i),
    show (fun i ↦ D K T.τ i (f*g) v y) = _ from funext (D_mul hK hV hf hg hv hy T.τ)]
  simp only [secondSum_add,secondSum_mul,firstSum_add,firstSum_mul]
  ring

theorem op_exp {T : TubeCoefficients P} {K : Set P} {V : Set ℝ²} {f : Family P}
    (hK : UniqueDiffOn ℝ K) (hV : IsOpen V) (hf : Smooth K V f)
    {v : ℝ × P} (hv : v ∈ uSet K) {y : ℝ²} (hy : y ∈ V) :
    op T K (fun v y ↦ Complex.exp (f v y)) v y =
      Complex.exp (f v y) * (op T K f v y + gamma T K f f v y) := by
  let e (v : ℝ × P) (y : ℝ²) := Complex.exp (f v y)
  have he : Smooth K V e := Complex.contDiff_exp.comp_contDiffOn hf
  have h₂ (i j : Direction) : D K T.τ i (D K T.τ j e) v y =
      e v y * D K T.τ i (D K T.τ j f) v y + e v y * (D K T.τ i f v y * D K T.τ j f v y) := by
    let Fj := D K T.τ j f
    have hF := D_smooth hK hV hf T.τ j
    have hEq : EqOn (uncurry (D K T.τ j e)) (uncurry (e*Fj)) (uSet K ×ˢ V) :=
      fun z hz ↦ D_exp hK hV hf hz.1 hz.2 T.τ j
    have H : D K T.τ i (D K T.τ j e) v y = D K T.τ i (e*Fj) v y :=
      D_congr hV hEq T.τ i (show (v,y) ∈ uSet K ×ˢ V from ⟨hv,hy⟩)
    rw [H, D_mul (g := Fj) hK hV he hF hv hy,
      show D K T.τ i e v y = _ from D_exp hK hV hf hv hy T.τ i]
    change _ + Fj v y * (_ * _) = _
    ring
  change op T K e v y = _
  unfold op gamma
  rw [show (fun i j ↦ D K T.τ i (D K T.τ j e) v y) = _ from funext fun i ↦ funext (h₂ i),
    show (fun i ↦ D K T.τ i e v y) = _ from funext (D_exp hK hV hf hv hy T.τ)]
  simp only [secondSum_add,secondSum_mul,firstSum_mul]
  ring

theorem op_congr {T : TubeCoefficients P} {K : Set P} {V : Set ℝ²} {f g : Family P}
    (hV : IsOpen V) (he : EqOn (uncurry f) (uncurry g) (uSet K ×ˢ V)) :
    EqOn (uncurry (op T K f)) (uncurry (op T K g)) (uSet K ×ˢ V) := by
  intro z hz
  have h₁ (i : Direction) := D_congr hV he T.τ i
  have h₂ (i j : Direction) := D_congr hV (h₁ j) T.τ i
  change op T K f z.1 z.2 = op T K g z.1 z.2
  unfold op
  congr 1
  · exact congrArg (secondSum T z.1 z.2) (funext fun i ↦ funext fun j ↦ h₂ i j hz)
  · exact congrArg (firstSum T z.1 z.2) (funext fun i ↦ h₁ i hz)

theorem gamma_congr {T : TubeCoefficients P} {K : Set P} {V : Set ℝ²}
    {f f' g g' : Family P} (hV : IsOpen V)
    (hf : EqOn (uncurry f) (uncurry f') (uSet K ×ˢ V))
    (hg : EqOn (uncurry g) (uncurry g') (uSet K ×ˢ V)) :
    EqOn (uncurry (gamma T K f g)) (uncurry (gamma T K f' g')) (uSet K ×ˢ V) := by
  intro z hz
  exact congrArg (secondSum T z.1 z.2) (funext fun i ↦ funext fun j ↦
    congrArg₂ (· * ·) (D_congr hV hf T.τ i hz) (D_congr hV hg T.τ j hz))

theorem op_zero (T : TubeCoefficients P) (K : Set P) (v : ℝ × P) (y : ℝ²) :
    op T K (fun _ _ ↦ 0) v y = 0 := by
  have he (j : Direction) : D K T.τ j (fun _ _ ↦ 0) = fun _ _ ↦ 0 :=
    funext fun v ↦ funext fun y ↦ D_const (K := K) T.τ j 0 v y
  simp [op,secondSum,firstSum,he]

theorem gamma_zero_left (T : TubeCoefficients P) (K : Set P) (g : Family P)
    (v : ℝ × P) (y : ℝ²) : gamma T K (fun _ _ ↦ 0) g v y = 0 := by
  simp [gamma,secondSum,D_const]

theorem gamma_zero_right (T : TubeCoefficients P) (K : Set P) (f : Family P)
    (v : ℝ × P) (y : ℝ²) : gamma T K f (fun _ _ ↦ 0) v y = 0 := by
  simp [gamma,secondSum,D_const]

end GPFilament.ProfileUpdate
