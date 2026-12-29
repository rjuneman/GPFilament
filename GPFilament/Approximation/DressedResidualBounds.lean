/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.Update
import GPFilament.Approximation.UpdateJetBounds

/-! # Symbol estimates for an added exponent -/

@[expose] public noncomputable section

open Set Metric Function
open scoped ContDiff

namespace GPFilament.DressedResidual

open ProfileUpdate SymbolCalculus

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

def background (d : Input) : Input := {d with φ := 0}

structure Valid (w : ℝ → ℝ) (N : ℕ) (d : Input) : Prop where
  good : Good w N 0 0 (background d)
  smooth : Smooth d.K (full d) d.φ
  re : IsSymbol N (eps2 d) 0 (uSet d.K) (full d) (fun v y ↦ (d.φ v y).re)
  normal : ∀ j, IsSymbol N (eps2 d) 0 (uSet d.K) (full d) (normalDeriv j d.φ)
  along : IsSymbol N (small d) 0 (uSet d.K) (full d) (alongDeriv d.φ)
  param : ∀ u, ‖u‖ ≤ 1 → IsSymbol N (small d) 0 (uSet d.K) (full d) (paramDeriv d.K u d.φ)

theorem lift {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {w : ℝ → ℝ} {N m : ℕ}
    {V : Region} {A : Rate} {p : ℝ} {f : ProfileUpdate.Field E} (h : Estimate (Good w N 0 0) m V A p f) :
    Estimate (Valid w N) m (fun d ↦ V (background d)) (fun d ↦ A (background d))
      p (fun d ↦ f (background d)) := by
  obtain ⟨C,hC,H⟩ := h
  exact ⟨C,hC,fun d hd ↦ H (background d) hd.good⟩

abbrev added : ProfileUpdate.Field ℂ := fun d ↦ d.φ
abbrev epsG2 : Rate := fun d ↦ d.ε*d.G^2
abbrev target : Rate := fun d ↦ d.ε^2*d.G^6

variable {w : ℝ → ℝ} {N m : ℕ} {V : Region} {A B : Rate} {p q : ℝ}

theorem tau (d : Input) (hd : Valid w N d) : ‖d.T.τ‖ ≤ 1 := hd.good.1.time.2

theorem finish {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ProfileUpdate.Field E}
    (h : Estimate (Valid w N) m V A p f) (hp : p ≤ q)
    (hA : ∀ d, Valid w N d → 0 ≤ A d)
    (hle : ∀ d, Valid w N d → A d ≤ target d) :
    Estimate (Valid w N) m V target q f :=
  h.mono le_rfl hp hA hle

theorem epsG2_le (d : Input) : small d ≤ epsG2 d :=
  mul_le_mul_of_nonneg_left (le_self_pow₀ d.scale.scales.1 (by decide : 2 ≠ 0)) d.eps_pos.le

theorem size_mono (d : Input) {i j : ℕ} (h : i ≤ j) :
    d.ε^2*d.G^i ≤ d.ε^2*d.G^j :=
  mul_le_mul_of_nonneg_left (pow_le_pow_right₀ d.scale.scales.1 h) (sq_nonneg _)

theorem normal_added (hV : ∀ d, IsOpen (V d)) (hsub : ∀ d, V d ⊆ full d)
    (hm : m ≤ N) (j : Fin 2) :
    Estimate (Valid w N) m V eps2 0 (J (.normal j) added) :=
  (Estimate.of_symbol (fun d (hd : Valid w N d) ↦ (hd.normal j).mono hm le_rfl)).restrict hV hsub

theorem added_jet (hV : ∀ d, IsOpen (V d)) (hsub : ∀ d, V d ⊆ full d)
    (hm : m ≤ N) (i : Direction) :
    Estimate (Valid w N) m V epsG2 (0-i.normalCount) (J i added) := by
  cases i with
  | normal j =>
    have H := (normal_added (w := w) hV hsub hm j).reindex
      (B := fun d ↦ d.ε^1*(d.ε*d.G)) (fun _ _ ↦ by dsimp [eps2]; ring) rfl
    exact (H.trade hsub).reindex (fun d _ ↦ by dsimp [epsG2]; ring) (by simp [Direction.normalCount])
  | along =>
    have H := (Estimate.of_symbol (fun d (hd : Valid w N d) ↦ hd.along.mono hm le_rfl)).restrict hV hsub
    exact (H.mono le_rfl (by simp [Direction.normalCount]) (fun d _ ↦ okSmall d)
      (fun d _ ↦ epsG2_le d)).congr (fun _ _ _ _ ↦ rfl)
  | time =>
    have H := (Estimate.of_symbol (fun d (hd : Valid w N d) ↦
      (hd.param d.T.τ (tau d hd)).mono hm le_rfl)).restrict hV hsub
    exact (H.mono le_rfl (by simp [Direction.normalCount]) (fun d _ ↦ okSmall d)
      (fun d _ ↦ epsG2_le d)).congr (fun _ _ _ _ ↦ rfl)

theorem second_tail {f : Direction → Direction → ProfileUpdate.Field ℂ}
    (hV : ∀ d, IsOpen (V d)) (hsub : ∀ d, V d ⊆ full d) (hm : m ≤ N)
    (hA : ∀ d, Valid w N d → 0 ≤ A d)
    (h : ∀ i j, Estimate (Valid w N) m V A (p - i.normalCount - j.normalCount) (f i j)) :
    Estimate (Valid w N) m V (fun d ↦ eps2 d*A d) p
      (fun d v y ↦ secondTail d.T v y (fun i j ↦ f i j d v y)) := by
  have ca := ((Estimate.of_symbol (fun d (hd : Valid w N d) ↦ hd.good.1.along.mono hm le_rfl)).restrict
    hV hsub).linear hV Complex.ofRealCLM
  have cm (j : Fin 2) := ((Estimate.of_symbol (fun d (hd : Valid w N d) ↦
    (hd.good.1.mixed j).mono hm le_rfl)).restrict hV hsub).linear hV Complex.ofRealCLM
  have cn (j k : Fin 2) := ((Estimate.of_symbol (fun d (hd : Valid w N d) ↦
    (hd.good.1.normal j k).mono hm le_rfl)).restrict hV hsub).linear hV Complex.ofRealCLM
  have ha' := (Estimate.mul hV ca (h .along .along)).reindex (fun _ _ ↦ rfl)
    (show (0:ℝ)+(p-Direction.along.normalCount-Direction.along.normalCount) = p by simp [Direction.normalCount])
  have hm' (j : Fin 2) := (Estimate.mul hV (cm j) (h .along (.normal j))).reindex
    (fun _ _ ↦ rfl) (show (1:ℝ)+(p-Direction.along.normalCount-(Direction.normal j).normalCount) = p by simp [Direction.normalCount])
  have hn' (j k : Fin 2) := (Estimate.mul hV (cn j k) (h (.normal j) (.normal k))).reindex
    (fun _ _ ↦ rfl) (show (2:ℝ)+(p-(Direction.normal j).normalCount-(Direction.normal k).normalCount) = p by simp [Direction.normalCount]; ring)
  have hB (d : Input) (hd : Valid w N d) : 0 ≤ eps2 d*A d :=
    mul_nonneg (mul_nonneg (sq_nonneg _) d.G_pos.le) (hA d hd)
  exact (ha'.add hV (Estimate.sum hV (fun j (_ : j ∈ (Finset.univ : Finset (Fin 2))) ↦ hm' j) hB)).add hV
    (Estimate.sum hV (fun j (_ : j ∈ (Finset.univ : Finset (Fin 2))) ↦
      Estimate.sum hV (fun k (_ : k ∈ (Finset.univ : Finset (Fin 2))) ↦ hn' j k) hB) hB)

theorem gamma_tail {f g : ProfileUpdate.Field ℂ}
    (hV : ∀ d, IsOpen (V d)) (hsub : ∀ d, V d ⊆ full d) (hm : m ≤ N)
    (hA : ∀ d, Valid w N d → 0 ≤ A d) (hB : ∀ d, Valid w N d → 0 ≤ B d)
    (hf : ∀ i, Estimate (Valid w N) m V A (p-i.normalCount) (J i f))
    (hg : ∀ i, Estimate (Valid w N) m V B (q-i.normalCount) (J i g)) :
    Estimate (Valid w N) m V (fun d ↦ d.ε*d.G^2*A d*B d) (p+q-1)
      (fun d ↦ gammaError d.T d.K (f d) (g d)) := by
  have h (i j : Direction) := (Estimate.mul hV (hf i) (hg j)).reindex
    (fun _ _ ↦ rfl) (show p-i.normalCount+(q-j.normalCount) = p+q-i.normalCount-j.normalCount by ring)
  have H := second_tail hV hsub hm (fun d hd ↦ mul_nonneg (hA d hd) (hB d hd)) h
  have H' := H.congr (g := fun d ↦ gammaError d.T d.K (f d) (g d))
    (fun d _ z _ ↦ (gammaError_formula d.T d.K (f d) (g d) z.1 z.2).symm)
  have H'' := (H'.reindex (fun d _ ↦ by unfold eps2; ring) rfl :
    Estimate (Valid w N) m V (fun d ↦ d.ε^1*(d.ε*d.G*A d*B d)) (p+q)
      (fun d ↦ gammaError d.T d.K (f d) (g d)))
  exact (H''.trade hsub).reindex (fun d _ ↦ by ring) (by norm_num)

theorem non_time (hV : ∀ d, IsOpen (V d)) (hsub : ∀ d, V d ⊆ full d)
    (hm : m+1 ≤ N) :
    Estimate (Valid w N) m V (fun d ↦ d.ε^2*d.G^4) (-1)
      (fun d ↦ nonTimeOp d.T d.K (added d)) := by
  let R : Rate := fun d ↦ d.ε^2*d.G^4
  have ok (d : Input) (_ : Valid w N d) : 0 ≤ epsG2 d := mul_nonneg d.eps_pos.le (sq_nonneg _)
  have h₁ (i : Direction) := added_jet (w := w) hV hsub (Nat.le_succ m |>.trans hm) i
  have h₂ (i j : Direction) := (Estimate.derivative hV (added_jet (w := w) hV hsub hm j) ok tau i).reindex
    (fun _ _ ↦ rfl) (show (0:ℝ)-j.normalCount-i.normalCount=0-i.normalCount-j.normalCount by ring)
  have ha := second_tail hV hsub (Nat.le_succ m |>.trans hm) ok h₂
  have param (i : Fin 2) := (Estimate.of_symbol (fun d (hd : Valid w N d) ↦
    (hd.good.1.params i).mono (Nat.le_succ m |>.trans hm) le_rfl)).restrict hV hsub
  have hp0 := (Estimate.mul hV (param 0) (h₁ .along)).reindex (fun _ _ ↦ rfl)
    (show (0:ℝ)+(0-Direction.along.normalCount) = 0 by simp [Direction.normalCount])
  have hp1 := (Estimate.mul hV (param 1) (h₁ .time)).reindex (fun _ _ ↦ rfl)
    (show (0:ℝ)+(0-Direction.time.normalCount) = 0 by simp [Direction.normalCount])
  have he : Estimate (Valid w N) m V (fun d ↦ d.ε^1*(d.ε^2*d.G^3)) 0 _ :=
    (ha.add hV (hp0.add hV hp1)).reindex (fun d _ ↦ by dsimp [eps2,epsG2]; ring) rfl
  have H := (he.trade hsub).reindex (B := R) (fun d _ ↦ by dsimp [R]; ring)
    (show (0:ℝ)-(1:ℕ) = -1 by norm_num)
  have drift (j : Fin 2) := (Estimate.of_symbol (fun d (hd : Valid w N d) ↦
    (hd.good.1.drift j).mono (Nat.le_succ m |>.trans hm) le_rfl)).restrict hV hsub
  have hD (j : Fin 2) := (Estimate.mul hV (drift j) (h₁ (.normal j))).reindex
    (fun _ _ ↦ rfl) (show (0:ℝ)+(0-(Direction.normal j).normalCount) = -1 by simp [Direction.normalCount])
  have hd := Estimate.sum hV (fun j (_ : j ∈ (Finset.univ : Finset (Fin 2))) ↦ hD j)
    (fun d hv ↦ mul_nonneg (okSmall d) (ok d hv))
  have hd' := hd.mono le_rfl le_rfl (fun d hv ↦ mul_nonneg (okSmall d) (ok d hv))
    (show ∀ d, Valid w N d → small d*epsG2 d ≤ R d from fun d hd ↦ by
      rw [show small d*epsG2 d = d.ε^2*d.G^3 by dsimp [small,epsG2]; ring]
      exact size_mono d (by decide : 3 ≤ 4))
  exact (H.add hV hd').congr (fun d hd z hz ↦ rfl)

theorem time_term (hV : ∀ d, IsOpen (V d)) (hsub : ∀ d, V d ⊆ full d)
    (hm : m+1 ≤ N) :
    Estimate (Valid w N) m V eps2 0
      (fun d v y ↦ Complex.I * d.T.σ * J .time added d v y) := by
  have hσ := lift (good_sigma (w := w) (a := 0) (b := 0) (N := N) (m := m) (V := full) full_open)
  have H := (Estimate.of_symbol (fun d (hd : Valid w N d) ↦
    (hd.param d.T.τ (tau d hd)).mono (Nat.le_succ m |>.trans hm) le_rfl)).restrict hV hsub
  exact (((Estimate.mul hV (hσ.restrict hV hsub) H).scalar hV Complex.I).reindex
    (fun d _ ↦ by dsimp [eps2,small,background]; ring) (by norm_num)).congr (fun d _ z _ ↦ by
      change Complex.I * ((d.T.σ : ℂ) * J .time added d z.1 z.2) = _
      exact (mul_assoc _ _ _).symm)

end GPFilament.DressedResidual

end
