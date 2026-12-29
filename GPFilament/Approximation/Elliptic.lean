/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.UpdateVortex
public import GPFilament.Approximation.EllipticFirstRadiative

/-! # The slow and radiative elliptic batches -/

@[expose] public noncomputable section

open Set Metric Function MeasureTheory
open scoped ContDiff InnerProductSpace Real

namespace GPFilament

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

namespace EllipticBatch

open ProfileUpdate SymbolCalculus

local notation "Fields" => ProfileUpdate.Field

theorem batch_output {w : ℝ → ℝ} {S : Input → Prop} {m n θ : ℕ} {C₀ : ℝ} {k₀ : ℕ}
    (hC₀ : 1 ≤ C₀) {g : Fields ℂ}
    (h : output w (fun d ↦ S d ∧ Gate C₀ k₀ d) m θ baseProfile g)
    (hr : ready w (fun d ↦ S d ∧ Gate C₀ k₀ d) m n θ (baseProfile+cutCorrection g)) :
    ∃ (C : ℝ) (k : ℕ), ∀ d, S d → Gate C k d →
      HasBatch w d.T d.K d.R d.κ d.Ξ m (Size C k d*epsPower (2-θ) amp d) 0 (-(θ:ℝ))
        (Size C k d*epsPower n amp d) (nextOrders n θ).1 (nextOrders n θ).2 := by
  obtain ⟨k₁,C₁,hC₁,H₁⟩ := h.2.2
  obtain ⟨k₂,C₂,hC₂,H₂⟩ := hr
  let C := max C₀ (max C₁ C₂)
  let k := max k₀ (max k₁ k₂)
  have hc₁ : C₁ ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hc₂ : C₂ ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  have hk₁ : k₁ ≤ k := (le_max_left _ _).trans (le_max_right _ _)
  have hk₂ : k₂ ≤ k := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨C,k,fun d hd hGate ↦ ?_⟩
  have H : S d ∧ Gate C₀ k₀ d :=
    ⟨hd,gate_mono (zero_le_one.trans hC₀) (le_max_left _ _) (le_max_left _ _) d hGate⟩
  refine ⟨g d,(h.1 d H).1,(h.1 d H).2,?_,?_,?_⟩
  · intro u hu s q hq y
    exact h.2.1 d H u hu (x := ((s,q),y)) ⟨⟨mem_univ _,hq⟩,mem_univ _⟩
  · refine field_mono_pointwise (H₁ d H) le_rfl ?_
    have h' := mul_le_mul_of_nonneg_right (size_mono hC₁ hc₁ hk₁ d) (epsPower_nonneg d (2-θ) d.nonneg_B)
    exact (by dsimp [gPower,Size]; ring : C₁*gPower k₁ (epsPower (2-θ) amp) d =
      Size C₁ k₁ d*epsPower (2-θ) amp d).le.trans h'
  · refine field_mono_pointwise (H₂ d H) le_rfl ?_
    have h' := mul_le_mul_of_nonneg_right (size_mono hC₂ hc₂ hk₂ d) (epsPower_nonneg d n d.nonneg_B)
    exact (by dsimp [gPower,Size]; ring : C₂*gPower k₂ (epsPower n amp) d =
      Size C₂ k₂ d*epsPower n amp d).le.trans h'

def SlowData (w : ℝ → ℝ) (N : ℕ) (d : Input) : Prop :=
  StageData w N 0 d ∧ d.B = 1 ∧
  IsFieldSymbol w N (d.ε^2*d.G) (-2) 0 (uSet d.K) d.R (residual w baseProfile d) ∧
  ∀ j, IsSymbol N (d.ε^3*d.G) 0 (uSet d.K) univ (moment w (residual w baseProfile) j d)

def radCoefficient : Fields ℝ := fun d v _ ↦ (d.φ v 0).re

def RadiativeData (w : ℝ → ℝ) (N : ℕ) (d : Input) : Prop :=
  StageData w N 1 d ∧ IsSymbol N (d.B*d.G) 0 (uSet d.K) univ (radCoefficient d) ∧
    IsFieldSymbol w N (d.ε^2*d.B*d.G) (-1) 0 (uSet d.K) d.R
      (radiativeError w baseProfile radCoefficient d)

theorem slow_final {w : ℝ → ℝ} (hw : IsVortexProfile w) {J : ℕ} (hJ : 2 ≤ J) (m : ℕ) :
    ∃ (M k : ℕ) (C : ℝ), ∀ d, SlowData w M d → Gate C k d →
      HasBatch w d.T d.K d.R d.κ d.Ξ m (C*d.G^k*d.ε^2) 0 0
        (C*d.G^k*d.ε^(J+1)) ((J:ℝ)-3) ((J:ℝ)-1) := by
  obtain ⟨N,hm,H⟩ := elliptic_chain hw 0 (J-2) m (by decide) 3 (by decide) (by decide)
  obtain ⟨M,hNM,H₀⟩ := first_slow hw N
  let S := SlowData w M
  have hS (d : Input) (hd : S d) := hd.1
  have hR : ready w S M 2 0 baseProfile := by
    refine ⟨1, FieldBound.of_symbol (fun d hd ↦ ?_)⟩
    have H := hd.2.2.1
    have he : gPower 1 (epsPower 2 amp) d = d.ε^2*d.G := by dsimp [gPower,epsPower,amp]; rw [hd.2.1]; ring
    simpa [he,radius,nextOrders,show (2:ℝ)-4 = -2 by norm_num] using H
  have hm₀ (j : Fin 2) : Estimate S M (fun _ ↦ univ) slowMomentRate 0 (moment w (residual w baseProfile) j) :=
    Estimate.of_symbol (fun d hd ↦ by
      have he : slowMomentRate d = d.ε^3*d.G := by dsimp [slowMomentRate,gPower,epsPower,amp]; rw [hd.2.1]; ring
      rw [he]; exact hd.2.2.2 j)
  obtain ⟨f,C₀,k₀,hC₀,hk₀,hf,hΞ,hRf⟩ := H₀ hS hR hm₀
  obtain ⟨g,C,k,hC,hk,hg,hRg⟩ := join_first hC₀ hk₀ hm hNM H hS hf hΞ hRf
  obtain ⟨C',k',H'⟩ := batch_output hC hg hRg
  refine ⟨M,k',C',fun d hd ht ↦ ?_⟩
  have h := H' d hd ht
  have he : 3+(J-2)=J+1 := by omega
  rw [he] at h
  have h₀ : Size C' k' d*epsPower (2-0) amp d = C'*d.G^k'*d.ε^2 := by
    simp [Size,epsPower,amp,hd.2.1]
  have h₁ : Size C' k' d*epsPower (J+1) amp d = C'*d.G^k'*d.ε^(J+1) := by
    simp [Size,epsPower,amp,hd.2.1]
  rw [h₀,h₁] at h
  simpa [nextOrders,Nat.cast_add,show (J:ℝ)+1-4 = (J:ℝ)-3 by ring, show (J:ℝ)+1-2 = (J:ℝ)-1 by ring] using h

theorem radiative_final {w : ℝ → ℝ} (hw : IsVortexProfile w) {J : ℕ} (hJ : 2 ≤ J) (m : ℕ) :
    ∃ (M k : ℕ) (C : ℝ), ∀ d, RadiativeData w M d → Gate C k d →
      HasBatch w d.T d.K d.R d.κ d.Ξ m (C*d.G^k*d.ε*d.B) 0 (-1)
        (C*d.G^k*d.ε^(J+1)*d.B) ((J:ℝ)-2) ((J:ℝ)-1) := by
  obtain ⟨N,hm,H⟩ := elliptic_chain hw 1 (J-1) m (by decide) 2 (by decide) (by decide)
  obtain ⟨M,hNM,H₀⟩ := first_radiative hw N
  let S := RadiativeData w M
  have hS (d : Input) (hd : S d) := hd.1
  have hc : Estimate S M (fun _ ↦ univ) (gPower 1 amp) 0 radCoefficient :=
    Estimate.of_symbol (fun d hd ↦ by simpa [gPower,amp,mul_comm] using hd.2.1)
  have he : FieldBound w S M (gPower 1 (epsPower 2 amp)) (-1) 0 radius
      (radiativeError w baseProfile radCoefficient) :=
    FieldBound.of_symbol (fun d hd ↦ by
      have h : gPower 1 (epsPower 2 amp) d = d.ε^2*d.B*d.G := by dsimp [gPower,epsPower,amp]; ring
      rw [h]; exact hd.2.2)
  obtain ⟨f,C₀,k₀,hC₀,hk₀,hf,hΞ,hRf⟩ := H₀ hS hc he (fun _ _ _ ↦ rfl)
  obtain ⟨g,C,k,hC,hk,hg,hRg⟩ := join_first hC₀ hk₀ hm hNM H hS hf hΞ hRf
  obtain ⟨C',k',H'⟩ := batch_output hC hg hRg
  refine ⟨M,k',C',fun d hd ht ↦ ?_⟩
  have h := H' d hd ht
  have eq : 2+(J-1)=J+1 := by omega
  rw [eq] at h
  have h₀ : Size C' k' d*epsPower (2-1) amp d = C'*d.G^k'*d.ε*d.B := by
    simp [Size,epsPower,amp]; ring
  have h₁ : Size C' k' d*epsPower (J+1) amp d = C'*d.G^k'*d.ε^(J+1)*d.B := by
    dsimp [Size,epsPower,amp]; ring
  rw [h₀,h₁] at h
  simpa [nextOrders,Nat.cast_add,show (J:ℝ)+1-4+1=(J:ℝ)-2 by ring, show (J:ℝ)+1-2=(J:ℝ)-1 by ring] using h

end EllipticBatch

/-- A2 (Lemma 6.2 (a)): slow data. -/
theorem slow_batch {w : ℝ → ℝ} (hw : IsVortexProfile w) {J : ℕ} (hJ : 2 ≤ J) (m : ℕ) : ∃ (m' q : ℕ) (C : ℝ),
    ∀ {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {K : Set P} {G ε R : ℝ} {𝒯 : TubeCoefficients P} {κ Ξ : ℝ × P → ℝ² → ℂ},
      IsStageScale G ε R K → C * G ^ q * ε ≤ 1 → IsSmallOperator m' G ε K R 𝒯 → 𝒯.σ = 0 → IsSmallBackground w m' G ε K R κ Ξ →
      IsFieldSymbol w m' (ε ^ 2 * G) (-2) 0 (univ ×ˢ K) R (stageResidual w 𝒯 K κ Ξ) →
      (∀ j : Fin 2, IsSymbol m' (ε ^ 3 * G) 0 (univ ×ˢ K) univ (fun v (_ : ℝ²) ↦
        ∫ y, matchingCutoff R y * ⟪stageResidual w 𝒯 K κ Ξ v y, fderiv ℝ (GLSolvability.vortex w) y (EuclideanSpace.single j 1)⟫_ℝ)) →
      HasBatch w 𝒯 K R κ Ξ m (C * G ^ q * ε ^ 2) 0 0 (C * G ^ q * ε ^ (J + 1)) (J - 3) (J - 1) := by
  obtain ⟨M,k,C,H⟩ := EllipticBatch.slow_final hw hJ m
  refine ⟨M,k,C,?_⟩
  intro P hP hP' K G ε R T κ Ξ hs ht hT hσ hb hr hm
  let d : ProfileUpdate.Input := ⟨P,K,G,ε,R,1,T,κ,Ξ,0,hs,zero_le_one⟩
  have hd : EllipticBatch.SlowData w M d :=
    ⟨⟨⟨hT,hb⟩,le_rfl,fun _ ↦ hσ⟩,rfl,hr,hm⟩
  have ht' : EllipticBatch.Gate C k d := by
    change ε*(C*G^k) ≤ 1
    linarith [show ε*(C*G^k) = C*G^k*ε by ring]
  exact H d hd ht'

/-- A3 (Lemma 6.2 (b)): radiative data. -/
theorem radiative_batch {w : ℝ → ℝ} (hw : IsVortexProfile w) {J : ℕ} (hJ : 2 ≤ J) (m : ℕ) : ∃ (m' q : ℕ) (C : ℝ),
    ∀ {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {K : Set P} {G ε R A : ℝ} {𝒯 : TubeCoefficients P} {κ Ξ : ℝ × P → ℝ² → ℂ} {c : ℝ × P → ℝ},
      IsStageScale G ε R K → C * G ^ q * ε ≤ 1 → 0 ≤ A → A ≤ 1 → IsSmallOperator m' G ε K R 𝒯 → IsSmallBackground w m' G ε K R κ Ξ →
      IsSymbol m' (A * G) 0 (univ ×ˢ K) univ (fun v (_ : ℝ²) ↦ c v) →
      IsFieldSymbol w m' (ε ^ 2 * A * G) (-1) 0 (univ ×ˢ K) R (fun v y ↦ stageResidual w 𝒯 K κ Ξ v y -
        Complex.I * GLSolvability.vortex w y * (Complex.I * (√2 * ε * c v * (1 - w ‖y‖ ^ 2) : ℝ))) →
      HasBatch w 𝒯 K R κ Ξ m (C * G ^ q * ε * A) 0 (-1) (C * G ^ q * ε ^ (J + 1) * A) (J - 2) (J - 1) := by
  obtain ⟨M,k,C,H⟩ := EllipticBatch.radiative_final hw hJ m
  refine ⟨M,k,C,?_⟩
  intro P hP hP' K G ε R A T κ Ξ c hs ht hA hA' hT hb hc hr
  let d : ProfileUpdate.Input := ⟨P,K,G,ε,R,A,T,κ,Ξ,fun v _ ↦ (c v : ℂ),hs,hA⟩
  have hd : EllipticBatch.RadiativeData w M d := by
    refine ⟨⟨⟨hT,hb⟩,hA',fun h ↦ by omega⟩,hc,?_⟩
    have he : EllipticBatch.radiativeError w EllipticBatch.baseProfile EllipticBatch.radCoefficient d =
        (fun v y ↦ stageResidual w T K κ Ξ v y -
          Complex.I*GLSolvability.vortex w y*(Complex.I*((√2*ε*c v*(1-w ‖y‖^2):ℝ):ℂ))) := by
      funext v y
      change stageResidual w T K κ Ξ v y -
        ((√2*ε*c v : ℝ):ℂ)*EllipticBatch.radialProfile w y = _
      rw [EllipticBatch.radialProfile_eq hw]
      push_cast
      ring
    rw [he]
    exact hr
  have ht' : EllipticBatch.Gate C k d := by
    change ε*(C*G^k) ≤ 1
    linarith [show ε*(C*G^k) = C*G^k*ε by ring]
  exact H d hd ht'

end GPFilament
