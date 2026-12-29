/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.EllipticSplitChain

/-! # The two parts of a radiative elliptic batch -/

@[expose] public noncomputable section

open Set Metric Function
open scoped ContDiff Real

namespace GPFilament

open EllipticBatch ProfileUpdate SymbolCalculus

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-- A3: a correction in two parts: the first of the size `B`, which decays like `r⁻²`, the second of the size `ε B`, with a phase that grows at most like `r`. -/
def IsSplitSymbol {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q] (w : ℝ → ℝ) (m : ℕ) (B ε : ℝ) (K : Set Q) (R : ℝ) (Ψ : Q → ℝ² → ℂ) : Prop :=
  ∃ Φ₁ Φ₂ : Q → ℝ² → ℂ, (∀ v ∈ K, ∀ y, Ψ v y = Φ₁ v y + Φ₂ v y) ∧ IsFieldSymbol w m B (-2) (-2) K R Φ₁ ∧ IsFieldSymbol w m (ε * B) 1 0 K R Φ₂

private theorem split_pointwise {w : ℝ → ℝ} {S : Input → Prop} {m : ℕ} {a b : ℝ}
    {rate : Rate} {f : ProfileUpdate.Field ℂ} (h : PolyField w S m rate a b radius f) :
    ∃ (C : ℝ) (k : ℕ), 0 ≤ C ∧ ∀ d, S d →
      IsFieldSymbol w m (Size C k d*rate d) a b (uSet d.K) d.R (f d) := by
  obtain ⟨k,C,hC,H⟩ := h
  exact ⟨C,k,hC,fun d hd ↦ by simpa only [Size,gPower,mul_assoc,radius] using H d hd⟩

private theorem split_batch_data {w : ℝ → ℝ} (hw : IsVortexProfile w) {J : ℕ} (hJ : 2 ≤ J) (m : ℕ) :
    ∃ (M k : ℕ) (C : ℝ), ∀ d, RadiativeData w M d → Gate C k d →
      ∃ Φ : Family d.P,
        Smooth d.K univ Φ ∧ (∀ v, Φ v 0 = 0) ∧
        (∀ u, IsStagePeriodic d.T d.K d.R u d.κ d.Ξ → ∀ s, ∀ q ∈ d.K, ∀ y, Φ (s+u,q) y = Φ (s,q) y) ∧
        IsSplitSymbol w m (C*d.G^k*d.ε*d.B) d.ε (uSet d.K) d.R Φ ∧
        IsSplitSymbol w m (C*d.G^k*d.ε*d.B) d.ε (uSet d.K) d.R (cutProfile d.R Φ) ∧
        IsFieldSymbol w m (C*d.G^k*d.ε^(J+1)*d.B) ((J:ℝ)-2) ((J:ℝ)-1) (uSet d.K) d.R
          (stageResidual w d.T d.K d.κ (d.Ξ+cutProfile d.R Φ)) := by
  obtain ⟨M,f,g,C₀,k₀,hC₀,hSmooth,hPeriod,hFirst,hHigher,hRes⟩ := radiative_split_data hw hJ m
  have hNonneg (n : ℕ) (d : Input) := epsPower_nonneg d n (A := amp) d.nonneg_B
  obtain ⟨C₁,k₁,hC₁,H₁⟩ := split_pointwise hFirst
  obtain ⟨C₂,k₂,hC₂,H₂⟩ := split_pointwise hHigher
  obtain ⟨C₃,k₃,hC₃,H₃⟩ := split_pointwise (hFirst.cut (fun d _ ↦ hNonneg 1 d))
  obtain ⟨C₄,k₄,hC₄,H₄⟩ := split_pointwise (hHigher.cut (fun d _ ↦ hNonneg 2 d))
  obtain ⟨C₅,k₅,hC₅,H₅⟩ := split_pointwise hRes
  let C := C₀+C₁+C₂+C₃+C₄+C₅
  let k := k₀+k₁+k₂+k₃+k₄+k₅
  refine ⟨M,k,C,fun d hd ht ↦ ?_⟩
  have H : RadiativeData w M d ∧ Gate C₀ k₀ d := ⟨hd,gate_mono (zero_le_one.trans hC₀) (show C₀ ≤ C by dsimp [C]; linarith)
    (show k₀ ≤ k by dsimp [k]; omega) d ht⟩
  have enlarge {c : ℝ} {j n : ℕ} {a b : ℝ} {ψ : Family d.P}
      (hc : 0 ≤ c) (hCc : c ≤ C) (hkj : j ≤ k)
      (h : IsFieldSymbol w m (Size c j d * epsPower n amp d) a b (uSet d.K) d.R ψ) :
      IsFieldSymbol w m (C*d.G^k*d.ε^n*d.B) a b (uSet d.K) d.R ψ := by
    refine field_mono_pointwise h le_rfl ((mul_le_mul_of_nonneg_right (size_mono hc hCc hkj d) (hNonneg n d)).trans_eq ?_)
    dsimp [Size,epsPower,amp]
    ring
  have E₁ := enlarge hC₁ (by dsimp [C]; linarith) (by dsimp [k]; omega) (H₁ d H)
  have E₂ := enlarge hC₂ (by dsimp [C]; linarith) (by dsimp [k]; omega) (H₂ d H)
  have E₃ := enlarge hC₃ (by dsimp [C]; linarith) (by dsimp [k]; omega) (H₃ d H)
  have E₄ := enlarge hC₄ (by dsimp [C]; linarith) (by dsimp [k]; omega) (H₄ d H)
  have E₅ := enlarge hC₅ (by dsimp [C]; linarith) (by dsimp [k]; omega) (H₅ d H)
  have h₁ : C*d.G^k*d.ε^1*d.B = C*d.G^k*d.ε*d.B := by rw [pow_one]
  have h₂ : C*d.G^k*d.ε^2*d.B = d.ε*(C*d.G^k*d.ε*d.B) := by ring
  rw [h₁] at E₁ E₃
  rw [h₂] at E₂ E₄
  have hSmoothCentered := hSmooth d H
  refine ⟨(f+g) d,hSmoothCentered.1,hSmoothCentered.2,?_,
    ⟨f d,g d,fun _ _ _ ↦ rfl,E₁,E₂⟩,
    ⟨cutCorrection f d,cutCorrection g d,fun v _ y ↦ ?_,E₃,E₄⟩,?_⟩
  · intro u hu s q hq y
    exact hPeriod d H u hu (x := ((s,q),y)) ⟨⟨mem_univ _,hq⟩,mem_univ _⟩
  · exact congrArg (fun F : ProfileUpdate.Field ℂ ↦ F d v y) (cut_add f g)
  · simpa only [nextOrders,Nat.cast_add,Nat.cast_one,show (J:ℝ)+1-4+1=(J:ℝ)-2 by ring,
      show (J:ℝ)+1-2=(J:ℝ)-1 by ring,EllipticBatch.residual,baseProfile,cutCorrection,Pi.add_apply] using E₅

/-- A3 (Lemma 6.2 (b)) with the two parts of the correction. -/
theorem radiative_batch_split {w : ℝ → ℝ} (hw : IsVortexProfile w) {J : ℕ} (hJ : 2 ≤ J) (m : ℕ) : ∃ (m' q : ℕ) (C : ℝ),
    ∀ {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {K : Set P} {G ε R A : ℝ} {𝒯 : TubeCoefficients P} {κ Ξ : ℝ × P → ℝ² → ℂ} {c : ℝ × P → ℝ},
      IsStageScale G ε R K → C * G ^ q * ε ≤ 1 → 0 ≤ A → A ≤ 1 → IsSmallOperator m' G ε K R 𝒯 → IsSmallBackground w m' G ε K R κ Ξ →
      IsSymbol m' (A * G) 0 (univ ×ˢ K) univ (fun v (_ : ℝ²) ↦ c v) →
      IsFieldSymbol w m' (ε ^ 2 * A * G) (-1) 0 (univ ×ˢ K) R (fun v y ↦ stageResidual w 𝒯 K κ Ξ v y -
        Complex.I * GLSolvability.vortex w y * (Complex.I * (√2 * ε * c v * (1 - w ‖y‖ ^ 2) : ℝ))) →
      ∃ Φ : ℝ × P → ℝ² → ℂ, ContDiffOn ℝ ∞ (Function.uncurry Φ) ((univ ×ˢ K) ×ˢ univ) ∧ (∀ v, Φ v 0 = 0) ∧
        (∀ u, IsStagePeriodic 𝒯 K R u κ Ξ → ∀ s, ∀ q ∈ K, ∀ y, Φ (s + u, q) y = Φ (s, q) y) ∧
        IsSplitSymbol w m (C * G ^ q * ε * A) ε (univ ×ˢ K) R Φ ∧ IsSplitSymbol w m (C * G ^ q * ε * A) ε (univ ×ˢ K) R (cutProfile R Φ) ∧
        IsFieldSymbol w m (C * G ^ q * ε ^ (J + 1) * A) (J - 2) (J - 1) (univ ×ˢ K) R (stageResidual w 𝒯 K κ fun v y ↦ Ξ v y + cutProfile R Φ v y) := by
  obtain ⟨M,k,C,H⟩ := split_batch_data hw hJ m
  refine ⟨M,k,C,?_⟩
  intro P hP hP' K G ε R A T κ Ξ c hs ht hA hA' hT hb hc hr
  let d : ProfileUpdate.Input := ⟨P,K,G,ε,R,A,T,κ,Ξ,fun v _ ↦ (c v : ℂ),hs,hA⟩
  have hd : RadiativeData w M d := by
    refine ⟨⟨⟨hT,hb⟩,hA',fun h ↦ by omega⟩,hc,?_⟩
    have he : radiativeError w baseProfile radCoefficient d =
        (fun v y ↦ stageResidual w T K κ Ξ v y -
          Complex.I*GLSolvability.vortex w y*(Complex.I*((√2*ε*c v*(1-w ‖y‖^2):ℝ):ℂ))) := by
      funext v y
      change stageResidual w T K κ Ξ v y -
        ((√2*ε*c v : ℝ):ℂ)*radialProfile w y = _
      rw [radialProfile_eq hw]
      push_cast
      ring
    rw [he]
    exact hr
  have ht' : Gate C k d := by
    change ε*(C*G^k) ≤ 1
    rwa [mul_comm ε]
  exact H d hd ht'

/-- The bound of the sum of the two parts, in the form of `HasBatch`. -/
theorem IsSplitSymbol.sum {w : ℝ → ℝ} (m : ℕ) : ∃ C : ℝ, ∀ {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {K : Set P} {G ε R B : ℝ} {Ψ : ℝ × P → ℝ² → ℂ},
    IsStageScale G ε R K → 0 ≤ B → IsSplitSymbol w m B ε (univ ×ˢ K) R Ψ → IsFieldSymbol w m (C * G * B) 0 (-1) (univ ×ˢ K) R Ψ := by
  refine ⟨2,?_⟩
  intro P _ _ K G ε R B Ψ hs hB hSplit
  obtain ⟨f,g,he,hf,hg⟩ := hSplit
  let V : Set ℝ² := {y | 1 < ‖y‖ ∧ ‖y‖ < R}
  have hV : IsOpen V :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hD : UniqueDiffOn ℝ (uSet K) := uniqueDiffOn_univ.prod hs.unique
  have hG := hs.scales.1
  have hε := hs.scales.2.1
  have hR : 0 ≤ R := by linarith [hs.scales.2.2.2.1]
  have hεR := hs.scales.2.2.2.2.1
  have h₁ : B ≤ G*B := le_mul_of_one_le_left hB hG
  have h₂ : ε*B ≤ G*B := by
    apply mul_le_mul_of_nonneg_right _ hB
    exact (le_mul_of_one_le_right hε.le (by linarith : 1 ≤ 1+R)).trans hεR
  have h₃ : ε*B*(1+R) ≤ G*B := by
    calc
      _ = ε*(1+R)*B := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hεR hB
  have hVsub : V ⊆ ball 0 R := fun _ hy ↦ mem_ball_zero_iff.mpr hy.2
  have hfPhase := (hf.phase.weaken (p' := 0) hB hR hVsub).mono le_rfl
    (by norm_num; exact h₁ : B*(1+R)^max ((-2:ℝ)-0) 0 ≤ G*B)
  have hfAmp := (hf.amplitude.weaken (p' := -1) hB hR hVsub).mono le_rfl
    (by norm_num; exact h₁ : B*(1+R)^max ((-2:ℝ)-(-1)) 0 ≤ G*B)
  have hgPhase := (hg.phase.weaken (p' := 0) (mul_nonneg hε.le hB) hR hVsub).mono le_rfl
    (by norm_num; exact h₃ : ε*B*(1+R)^max ((1:ℝ)-0) 0 ≤ G*B)
  have hgAmp := (hg.amplitude.weaken (p' := -1) (mul_nonneg hε.le hB) hR hVsub).mono le_rfl
    (by norm_num; exact h₃ : ε*B*(1+R)^max ((0:ℝ)-(-1)) 0 ≤ G*B)
  have hCore := (hf.core.mono le_rfl h₁).add hD isOpen_ball (hg.core.mono le_rfl h₂)
  have hRate : G*B+G*B = 2*G*B := by ring
  refine ⟨symbol_congr (hCore.mono le_rfl hRate.le) (fun z hz ↦ (he z.1 hz.1 z.2).symm),?_,?_⟩
  · refine symbol_congr ((hfPhase.add hD hV hgPhase).mono le_rfl hRate.le) (fun z hz ↦ ?_)
    simp [uncurry,he z.1 hz.1 z.2,GLSolvability.psi,add_div]
  · refine symbol_congr ((hfAmp.add hD hV hgAmp).mono le_rfl hRate.le) (fun z hz ↦ ?_)
    simp [uncurry,he z.1 hz.1 z.2,GLSolvability.psi,add_div]

end GPFilament
