/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.UpdateAnalytic
public import GPFilament.Approximation.UpdateResidual

/-! # Bounds for the nonplanar terms of the tube operator -/

@[expose] public noncomputable section

open Set Metric Function
open scoped ContDiff

namespace GPFilament.ProfileUpdate

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

open SymbolCalculus

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

def secondTail (T : TubeCoefficients P) (v : ℝ × P) (y : ℝ²) (u : Direction → Direction → ℂ) : ℂ :=
  T.a v y * u .along .along + ∑ j, T.a₁ j v y * u .along (.normal j)
    + ∑ j, ∑ k, T.a₂ j k v y * u (.normal j) (.normal k)

def paramTail (T : TubeCoefficients P) (v : ℝ × P) (y : ℝ²) (u : Direction → ℂ) : ℂ :=
  T.b 0 v y * u .along + T.b 1 v y * u .time

def driftTail (T : TubeCoefficients P) (v : ℝ × P) (y : ℝ²) (u : Direction → ℂ) : ℂ :=
  ∑ j, T.b₁ j v y * u (.normal j)

def nonTimeOp (T : TubeCoefficients P) (K : Set P) (f : Family P) (v : ℝ × P) (y : ℝ²) : ℂ :=
  secondTail T v y (fun i j ↦ D K T.τ i (D K T.τ j f) v y)
    + paramTail T v y (fun i ↦ D K T.τ i f v y)
    + driftTail T v y (fun i ↦ D K T.τ i f v y)

theorem gammaError_formula (T : TubeCoefficients P) (K : Set P) (f g : Family P)
    (v : ℝ × P) (y : ℝ²) :
    gammaError T K f g v y = secondTail T v y (fun i j ↦ D K T.τ i f v y * D K T.τ j g v y) := by
  simp only [gammaError,Pi.sub_apply,gamma,secondSum,secondTail,flat,Pi.zero_apply,Complex.ofReal_zero,
    zero_mul,Finset.sum_const_zero,add_zero,D]
  ring

theorem opError_formula (T : TubeCoefficients P) (K : Set P) (f : Family P) (v : ℝ × P) (y : ℝ²) :
    opError T K f v y = nonTimeOp T K f v y + Complex.I * T.σ * D K T.τ .time f v y := by
  simp only [opError,Pi.sub_apply,op,secondSum,firstSum,nonTimeOp,secondTail,paramTail,driftTail,
    flat,Pi.zero_apply,Complex.ofReal_zero,zero_mul,mul_zero,Finset.sum_const_zero,add_zero,D]
  ring

abbrev small : Rate := fun d ↦ d.ε*d.G
abbrev eps2 : Rate := fun d ↦ d.ε^2*d.G
abbrev size (A : Rate) : Field ℂ := fun d _ _ ↦ A d
abbrev uniform : Rate := fun _ ↦ 1
abbrev bgG : Rate := fun d ↦ d.G
abbrev bgG2 : Rate := fun d ↦ d.G^2
abbrev amp : Rate := fun d ↦ d.B

namespace Estimate

variable {S : Input → Prop} {V : Region} {m : ℕ} {A B : Rate} {p q : ℝ}

theorem reindex {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : Field E}
    (h : Estimate S m V A p f) (hr : ∀ d, S d → A d = B d) (hp : p = q) :
    Estimate S m V B q f := by
  obtain ⟨C,hC,h⟩ := h
  exact ⟨C,hC,fun d hd ↦ hr d hd ▸ hp ▸ h d hd⟩

theorem scalar {f : Field ℂ} (hV : ∀ d, IsOpen (V d)) (h : Estimate S m V A p f) (r : ℂ) :
    Estimate S m V A p (fun d v y ↦ r * f d v y) :=
  h.linear hV (ContinuousLinearMap.mul ℝ ℂ r)

end Estimate

variable {S : Input → Prop} {w : ℝ → ℝ} {a b : ℝ} {N m : ℕ} {V : Region} {A B : Rate} {p q : ℝ}

def J (i : Direction) (f : Field ℂ) : Field ℂ := fun d ↦ D d.K d.T.τ i (f d)

theorem good_tau (d : Input) (h : Good w N a b d) : ‖d.T.τ‖ ≤ 1 := h.1.time.2

theorem good_along (hV : ∀ d, IsOpen (V d)) (hsub : ∀ d, V d ⊆ full d)
    (hm : m ≤ N) :
    Estimate (Good w N a b) m V eps2 0 (fun d v y ↦ (d.T.a v y : ℂ)) :=
  (Estimate.of_symbol (fun _ hd ↦ (hd.1.along).mono hm le_rfl)).restrict hV hsub
    |>.linear hV Complex.ofRealCLM

theorem good_mixed (hV : ∀ d, IsOpen (V d)) (hsub : ∀ d, V d ⊆ full d)
    (hm : m ≤ N) (j : Fin 2) :
    Estimate (Good w N a b) m V eps2 1 (fun d v y ↦ (d.T.a₁ j v y : ℂ)) :=
  (Estimate.of_symbol (fun _ hd ↦ (hd.1.mixed j).mono hm le_rfl)).restrict hV hsub
    |>.linear hV Complex.ofRealCLM

theorem good_normal (hV : ∀ d, IsOpen (V d)) (hsub : ∀ d, V d ⊆ full d)
    (hm : m ≤ N) (j k : Fin 2) :
    Estimate (Good w N a b) m V eps2 2 (fun d v y ↦ (d.T.a₂ j k v y : ℂ)) :=
  (Estimate.of_symbol (fun _ hd ↦ (hd.1.normal j k).mono hm le_rfl)).restrict hV hsub
    |>.linear hV Complex.ofRealCLM

theorem good_params (hV : ∀ d, IsOpen (V d)) (hsub : ∀ d, V d ⊆ full d)
    (hm : m ≤ N) (j : Fin 2) :
    Estimate (Good w N a b) m V eps2 0 (fun d ↦ d.T.b j) :=
  (Estimate.of_symbol (fun _ hd ↦ (hd.1.params j).mono hm le_rfl)).restrict hV hsub

theorem good_drift (hV : ∀ d, IsOpen (V d)) (hsub : ∀ d, V d ⊆ full d)
    (hm : m ≤ N) (j : Fin 2) :
    Estimate (Good w N a b) m V small 0 (fun d ↦ d.T.b₁ j) :=
  (Estimate.of_symbol (fun _ hd ↦ (hd.1.drift j).mono hm le_rfl)).restrict hV hsub

theorem good_sigma (_hV : ∀ d, IsOpen (V d)) :
    Estimate (Good w N a b) m V (fun d ↦ d.ε) 0 (fun d _ _ ↦ (d.T.σ : ℂ)) := by
  refine ⟨2,by norm_num,fun d hd ↦ ⟨contDiffOn_const,?_⟩⟩
  intro v hv y hy n hn
  cases n with
  | zero =>
    rw [norm_iteratedFDerivWithin_zero,Real.rpow_zero,mul_one,Complex.norm_real,Real.norm_eq_abs]
    exact hd.1.time.1
  | succ n =>
    rw [iteratedFDerivWithin_const_of_ne (Nat.succ_ne_zero _),Pi.zero_apply,norm_zero,Real.rpow_zero,mul_one]
    exact mul_nonneg (by norm_num) d.eps_pos.le

theorem secondTail_bound {f : Direction → Direction → Field ℂ}
    (hV : ∀ d, IsOpen (V d)) (hsub : ∀ d, V d ⊆ full d) (hm : m ≤ N)
    (hA : ∀ d, Good w N a b d → 0 ≤ A d)
    (h : ∀ i j, Estimate (Good w N a b) m V A (p - i.normalCount - j.normalCount) (f i j)) :
    Estimate (Good w N a b) m V (fun d ↦ eps2 d*A d) p
      (fun d v y ↦ secondTail d.T v y (fun i j ↦ f i j d v y)) := by
  have ha := Estimate.mul hV (good_along hV hsub hm) (h .along .along)
  have ha' := ha.reindex (fun _ _ ↦ rfl) (show (0:ℝ)+(p-Direction.along.normalCount-Direction.along.normalCount) = p by simp [Direction.normalCount])
  have hm' (j : Fin 2) := (Estimate.mul hV (good_mixed hV hsub hm j) (h .along (.normal j))).reindex
    (fun _ _ ↦ rfl) (show (1:ℝ)+(p-Direction.along.normalCount-(Direction.normal j).normalCount) = p by simp [Direction.normalCount])
  have hn' (j k : Fin 2) := (Estimate.mul hV (good_normal hV hsub hm j k) (h (.normal j) (.normal k))).reindex
    (fun _ _ ↦ rfl) (show (2:ℝ)+(p-(Direction.normal j).normalCount-(Direction.normal k).normalCount) = p by simp [Direction.normalCount]; ring)
  have hB (d : Input) (hd : Good w N a b d) : 0 ≤ eps2 d*A d := by
    exact mul_nonneg (mul_nonneg (sq_nonneg _) d.G_pos.le) (hA d hd)
  have H := (ha'.add hV (Estimate.sum hV (fun j (_ : j ∈ (Finset.univ : Finset (Fin 2))) ↦ hm' j) hB)).add hV
    (Estimate.sum hV (fun j (_ : j ∈ (Finset.univ : Finset (Fin 2))) ↦
      Estimate.sum hV (fun k (_ : k ∈ (Finset.univ : Finset (Fin 2))) ↦ hn' j k) hB) hB)
  exact H.congr (fun _ _ _ _ ↦ by rfl)

theorem gammaError_bound {f g : Field ℂ}
    (hV : ∀ d, IsOpen (V d)) (hsub : ∀ d, V d ⊆ full d) (hm : m ≤ N)
    (hA : ∀ d, Good w N a b d → 0 ≤ A d) (hB : ∀ d, Good w N a b d → 0 ≤ B d)
    (hf : ∀ i, Estimate (Good w N a b) m V A (p-i.normalCount) (J i f))
    (hg : ∀ i, Estimate (Good w N a b) m V B (q-i.normalCount) (J i g)) :
    Estimate (Good w N a b) m V (fun d ↦ d.ε*d.G^2*A d*B d) (p+q-1)
      (fun d ↦ gammaError d.T d.K (f d) (g d)) := by
  have h (i j : Direction) := (Estimate.mul hV (hf i) (hg j)).reindex
    (fun _ _ ↦ rfl) (show p-i.normalCount+(q-j.normalCount) = p+q-i.normalCount-j.normalCount by ring)
  have H := secondTail_bound hV hsub hm (fun d hd ↦ mul_nonneg (hA d hd) (hB d hd)) h
  have H' := H.congr (g := fun d ↦ gammaError d.T d.K (f d) (g d))
    (fun d _ z _ ↦ (gammaError_formula d.T d.K (f d) (g d) z.1 z.2).symm)
  have H'' := (H'.reindex (fun d _ ↦ by unfold eps2; ring) rfl :
    Estimate (Good w N a b) m V (fun d ↦ d.ε^1*(d.ε*d.G*A d*B d)) (p+q)
      (fun d ↦ gammaError d.T d.K (f d) (g d)))
  exact (H''.trade hsub).reindex (fun d _ ↦ by ring) (by norm_num)

theorem flatGamma_bound {f g : Field ℂ} (hV : ∀ d, IsOpen (V d))
    (hA : ∀ d, S d → 0 ≤ A d) (hB : ∀ d, S d → 0 ≤ B d)
    (hf : ∀ i, Estimate S m V A (p-1) (J (.normal i) f))
    (hg : ∀ i, Estimate S m V B (q-1) (J (.normal i) g)) :
    Estimate S m V (fun d ↦ A d*B d) (p+q-2)
      (fun d ↦ gamma flat d.K (f d) (g d)) := by
  have H := Estimate.sum hV
    (fun i (_ : i ∈ (Finset.univ : Finset (Fin 2))) ↦ Estimate.mul hV (hf i) (hg i))
    (fun d hd ↦ mul_nonneg (hA d hd) (hB d hd))
  refine (H.reindex (fun _ _ ↦ rfl) (by ring)).congr ?_
  intro d hd z hz
  change _ = gamma flat d.K (f d) (g d) z.1 z.2
  simp [uncurry,J,gamma,secondSum,flat,D]

theorem nonTime_bound {f : Field ℂ} (hV : ∀ d, IsOpen (V d)) (hsub : ∀ d, V d ⊆ full d)
    (hm : m ≤ N) (hA : ∀ d, Good w N a b d → 0 ≤ A d)
    (h₁ : ∀ i, Estimate (Good w N a b) m V A (p-i.normalCount) (J i f))
    (h₂ : ∀ i j, Estimate (Good w N a b) m V A (p-i.normalCount-j.normalCount) (J i (J j f))) :
    Estimate (Good w N a b) m V (fun d ↦ d.ε*d.G^2*A d) (p-1)
      (fun d ↦ nonTimeOp d.T d.K (f d)) := by
  let rate (d : Input) := d.ε*d.G^2*A d
  have ha := secondTail_bound hV hsub hm hA h₂
  have hp0 := (Estimate.mul hV (good_params hV hsub hm 0) (h₁ .along)).reindex
    (fun _ _ ↦ rfl) (show (0:ℝ)+(p-Direction.along.normalCount) = p by simp [Direction.normalCount])
  have hp1 := (Estimate.mul hV (good_params hV hsub hm 1) (h₁ .time)).reindex
    (fun _ _ ↦ rfl) (show (0:ℝ)+(p-Direction.time.normalCount) = p by simp [Direction.normalCount])
  have hh := ha.add hV (hp0.add hV hp1)
  have he : Estimate (Good w N a b) m V (fun d ↦ d.ε^1*(d.ε*d.G*A d)) p _ :=
    hh.reindex (fun d _ ↦ by unfold eps2; ring) rfl
  have H := (he.trade hsub).reindex (B := rate) (fun d _ ↦ by dsimp [rate]; ring) (show p - (1:ℕ) = p-1 by norm_num)
  have hD (j : Fin 2) := (Estimate.mul hV (good_drift hV hsub hm j) (h₁ (.normal j))).reindex
    (fun _ _ ↦ rfl) (show (0:ℝ)+(p-(Direction.normal j).normalCount) = p-1 by simp [Direction.normalCount])
  have hd := Estimate.sum hV (fun j (_ : j ∈ (Finset.univ : Finset (Fin 2))) ↦ hD j)
    (fun d hd ↦ mul_nonneg (mul_nonneg d.eps_pos.le d.G_pos.le) (hA d hd))
  have hd' := by
    refine hd.scale (B := rate) (c := 1) zero_le_one ?_
    intro d dh
    rw [one_mul]
    change d.ε*d.G*A d ≤ d.ε*d.G^2*A d
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (le_self_pow₀ d.scale.scales.1 (by decide : 2 ≠ 0)) d.eps_pos.le) (hA d dh)
  exact (H.add hV hd').congr (fun d hd z hz ↦ by
    simp only [uncurry,Pi.mul_apply,nonTimeOp,paramTail,driftTail,J])

theorem timeOp_bound {f : Field ℂ} (hV : ∀ d, IsOpen (V d))
    (hf : Estimate (Good w N a b) m V A p (J .time f)) :
    Estimate (Good w N a b) m V (fun d ↦ d.ε*A d) p
      (fun d v y ↦ Complex.I * d.T.σ * J .time f d v y) := by
  have H := Estimate.mul hV (good_sigma hV) hf
  exact ((H.scalar hV Complex.I).reindex (fun _ _ ↦ rfl) (zero_add _)).congr
    (fun d _ z _ ↦ by
      change Complex.I*((d.T.σ : ℂ)*J .time f d z.1 z.2) =
        (Complex.I*(d.T.σ : ℂ))*J .time f d z.1 z.2
      exact (mul_assoc _ _ _).symm)

theorem noTime_for {f : Field ℂ} (hV : ∀ d, IsOpen (V d)) (hsub : ∀ d, V d ⊆ full d)
    (hm : m ≤ N) (hA : ∀ d, Good w N a b d → 0 ≤ A d)
    (hf : Estimate (Good w N a b) (m+2) V A p f) :
    Estimate (Good w N a b) m V (fun d ↦ d.ε*d.G^2*A d) (p-1)
      (fun d ↦ nonTimeOp d.T d.K (f d)) := by
  have h (i : Direction) := Estimate.derivative (m := m+1) hV hf hA good_tau i
  have h₂ (i j : Direction) := (Estimate.derivative hV (h j) hA good_tau i).reindex
    (fun _ _ ↦ rfl) (show p-j.normalCount-i.normalCount = p-i.normalCount-j.normalCount by ring)
  exact nonTime_bound hV hsub hm hA (fun i ↦ (h i).mono (Nat.le_succ m) le_rfl hA (fun _ _ ↦ le_rfl)) h₂

theorem flatOp_for {f : Field ℂ} (hV : ∀ d, IsOpen (V d))
    (hA : ∀ d, Good w N a b d → 0 ≤ A d)
    (hf : Estimate (Good w N a b) (m+2) V A p f) :
    Estimate (Good w N a b) m V A (p-2) (fun d ↦ op flat d.K (f d)) := by
  have h (i : Fin 2) := (Estimate.derivative hV
    (Estimate.derivative (m := m+1) hV hf hA good_tau (.normal i)) hA good_tau (.normal i)).reindex
    (fun _ _ ↦ rfl) (show p-(Direction.normal i).normalCount-(Direction.normal i).normalCount = p-2 by simp [Direction.normalCount]; ring)
  have H := Estimate.sum hV (fun i (_ : i ∈ (Finset.univ : Finset (Fin 2))) ↦ h i) hA
  exact H.congr (fun d _ z _ ↦ by
    change (∑ i, J (.normal i) (J (.normal i) f) d z.1 z.2) = op flat d.K (f d) z.1 z.2
    simp [J,op,secondSum,firstSum,flat,D])

end GPFilament.ProfileUpdate
