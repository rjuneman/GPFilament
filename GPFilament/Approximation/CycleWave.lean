/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.CycleWaveIdentity
public import GPFilament.Approximation.CycleWaveBounds

/-! # The next wave and exterior residual of an approximation cycle -/

@[expose] public noncomputable section

open Set Filter Function
open scoped ContDiff Topology InnerProductSpace Laplacian

namespace GPFilament

open CycleWave
open FarSource (Smooth Field slab)

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

set_option maxHeartbeats 1500000 in
/-- A7 (Lemma 6.4), the outer half of one step: after the wave `a`, `b` of the size `A` and the displacement `g` of the curve, the source of the new field `U` gives the next wave, of the size
`ε^(1/2) A`. The bounds in the tube of radius `ϱ` are hypotheses; from the radius `3ϱ/4` on, the source comes from the exact residual. The curve `Γ` is slow; all curves of the construction stay near it. -/
theorem cycle_wave {L m₀ : ℝ} (hL : 0 < L) (hm : 0 < m₀) (M : ℕ → ℝ) : ∃ d > 0, ∀ ϱ : ℝ, 0 < ϱ → ϱ ≤ d → ∀ m : ℕ, ∃ (n p : ℕ) (C : ℝ),
    ∀ {ε T G A B β₀ : ℝ} {lam : ℝ → ℝ} {Γ f₁ f₂ γ g : ℝ → ℝ → ℝ³} {α β a b H₁ H₂ F₀ χ : ℝ³ → ℝ → ℝ} {U : ℝ³ → ℝ → ℂ},
      0 < ε → ε ≤ 1 / 2 → 0 < T → 1 ≤ G → |Real.log ε| ≤ G → C * G ^ p * ε ≤ 1 → ε * (1 + T) ≤ G → Real.log (2 + T) ≤ G →
      0 ≤ A → A ≤ ε → B ≤ ε ^ 2 * G → B ≤ A * G → 0 ≤ β₀ → β₀ ≤ ε ^ 2 * G → β₀ * B ≤ ε ^ 3 * A * G →
      let c : ℝ := ε * |Real.log ε| / √2
      IsTubeFamily L (n + 3) M m₀ (Icc 0 (c * T)) lam Γ f₁ f₂ → (∀ τ ∈ Icc 0 T, Periodic (γ · τ) L ∧ Periodic (g · τ) L) →
      (∀ s, ∀ τ ∈ Icc 0 T, ‖γ s τ - Γ s (c * τ)‖ ≤ ϱ / 32 ∧ ‖g s τ‖ ≤ ϱ / 32) → IsBoundedFamily n M (Icc 0 T) γ → IsBoundedFamily n (fun _ ↦ A * G) (Icc 0 T) g →
      IsBoundedFamily n (fun _ ↦ ε * G) (Icc 0 T) (fun s ↦ derivWithin (γ s) (Icc 0 T)) → IsBoundedFamily n (fun _ ↦ ε * A * G) (Icc 0 T) (fun s ↦ derivWithin (g s) (Icc 0 T)) →
      (∀ f ∈ ({α, β, H₂} : Set (ℝ³ → ℝ → ℝ)), ContDiffOn ℝ ∞ (uncurry f) (univ ×ˢ Icc 0 T)) → (∀ j, HasSlabBound T n (ε * G) (slabDeriv α j)) → HasSlabBound T n β₀ β →
      IsOuterWave ε T n A B (ε * A * G) F₀ H₂ a b → IsExteriorWave L T ε (3 / 4 * ϱ) Γ γ α β H₁ H₂ a →
      ContDiffOn ℝ ∞ (uncurry U) (univ ×ˢ Icc 0 (c * T)) → ContDiffOn ℝ ∞ (uncurry χ) (univ ×ˢ Icc 0 (c * T)) →
      (∀ x, ∀ t ∈ Icc 0 (c * T), U x t = 0 → ∀ᶠ q in 𝓝[univ ×ˢ Icc 0 (c * T)] (x, t), uncurry χ q = 1) →
      IsExteriorField L T c (2 / 3 * ϱ) Γ (γ + g) (α + a) (β + b) χ U →
      let H₁' : ℝ³ → ℝ → ℝ := fun x τ ↦ (cutResidual ε (c * T) χ U x (c * τ)).re
      let H₂' : ℝ³ → ℝ → ℝ := fun x τ ↦ (cutResidual ε (c * T) χ U x (c * τ)).im
      let F : ℝ³ → ℝ → ℝ := fun x τ ↦ cutSource ε (c * T) χ U x (c * τ)
      (∀ k ≤ n, ∀ x, ∀ τ ∈ Icc 0 T, (∃ s, ‖x - Γ s (c * τ)‖ ≤ ϱ) → ‖iteratedFDerivWithin ℝ k (uncurry F) (univ ×ˢ Icc 0 T) (x, τ)‖ ≤ ε * A * G ∧
        ‖iteratedFDerivWithin ℝ k (uncurry H₂') (univ ×ˢ Icc 0 T) (x, τ)‖ ≤ ε ^ 2 * A * G ∧
        ‖iteratedFDerivWithin ℝ k (uncurry (slabRate T H₂')) (univ ×ˢ Icc 0 T) (x, τ)‖ ≤ ε ^ 2 * A * G) →
      let a' : ℝ³ → ℝ → ℝ := kirchhoff F
      let b' : ℝ³ → ℝ → ℝ := fun x τ ↦ (H₂' x τ + √2 * ε * slabRate T a' x τ) / 2
      IsOuterWave ε T m (C * G ^ p * (√ε * A)) (C * G ^ p * (ε * √ε * A)) (C * G ^ p * (ε * √ε * A)) F H₂' a' b' ∧
        ContDiffOn ℝ ∞ (uncurry H₂') (univ ×ˢ Icc 0 T) ∧ IsExteriorWave L T ε (3 / 4 * ϱ) Γ (γ + g) (α + a) (β + b) H₁' H₂' a' := by
  obtain ⟨d,hd,hCut⟩ := moving_cutoffs hL hm M
  obtain ⟨η,hη,hηc,hFar⟩ := far_wave_bounds
  refine ⟨d,hd,?_⟩
  intro ϱ hϱ hϱd m
  let R := cycleBall M ϱ
  obtain ⟨N,pW,CW,hNext⟩ := next_wave hη hηc R m
  obtain ⟨pF,CF,hpF,hCF,hFar'⟩ := hFar hL (half_pos hϱ) (cycleBall_pos M hϱ) M N
  obtain ⟨K,hK,hCut'⟩ := hCut ϱ hϱ hϱd (N+6)
  let n := N+7
  let p := pF+pW
  let D := CF*K^pF
  let W := |CW| * K^pW * D
  let C := D+2*W
  have hK₀ : 0 ≤ K := zero_le_one.trans hK
  have hD₀ : 0 ≤ D := by dsimp [D]; positivity
  have hW₀ : 0 ≤ W := by dsimp [W]; positivity
  have hDC : D ≤ C := by dsimp [C]; linarith
  have hWC : W ≤ C := by dsimp [C]; linarith
  have hW2C : 2*W ≤ C := by dsimp [C]; linarith
  refine ⟨n,p,C,?_⟩
  intro ε T G A B β₀ lam Γ f₁ f₂ γ g α β a b H₁ H₂ F₀ χ U hε hε₂ hT hG hlog hsmall hlen hlogT
    hA hAe hBe hBA hβ₀ hβe hβB c hΓ hper hClose hγ hg hγt hgt hSm hαb hβb hW hOld hU hχ hz hE H₁' H₂' F hNear a' b'
  have hε₁ : ε < 1 := by linarith
  have hc : 0 < c := FarResidual.scale_pos hε hε₁
  have hc₁ : c ≤ 1 := scale_le_one hε hε₁
  have hcG : c ≤ ε*G := scale_le hε hlog
  have hG₀ : 0 ≤ G := zero_le_one.trans hG
  let J := K*G
  have hJG : G ≤ J := le_mul_of_one_le_left hG₀ hK
  have hJ : 1 ≤ J := hG.trans hJG
  have hSJ : CF*J^pF*ε ≤ 1 := by
    calc
      _ = D*G^pF*ε := by simp only [J,D,mul_pow,mul_assoc]
      _ ≤ C*G^p*ε := mul_le_mul_of_nonneg_right
        (mul_le_mul hDC (pow_le_pow_right₀ hG (Nat.le_add_right pF pW)) (pow_nonneg hG₀ _)
          (hD₀.trans hDC)) hε.le
      _ ≤ _ := hsmall
  let AF := CF*J^pF*A
  have hAF : 0 ≤ AF := by dsimp [AF]; positivity
  have hAGF : A*G ≤ AF := by
    have H : G ≤ J^pF := hJG.trans (by simpa only [pow_one] using pow_le_pow_right₀ hJ hpF)
    calc
      _ ≤ A*J^pF := mul_le_mul_of_nonneg_left H hA
      _ = (1:ℝ)*J^pF*A := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCF (pow_nonneg (hG₀.trans hJG) _)) hA
  have hAFeq : AF = D*G^pF*A := by simp only [AF,J,D,mul_pow,mul_assoc]
  have hεA : ε ≤ 1 := hε₁.le
  have hα : Smooth T α := hSm _ (by simp)
  have hβ : Smooth T β := hSm _ (by simp)
  have hH₂ : Smooth T H₂ := hSm _ (by simp)
  have hΓs := hΓ.curve.smooth
  have hpΓ (t : ℝ) (ht : t ∈ Icc 0 (c*T)) := (hΓ.periodic t ht).1
  obtain ⟨χ₁,ζ,hcuts⟩ := hCut' hc hc₁ hT hΓ
  have hcutJ : K ≤ J := le_mul_of_one_le_right hK₀ hG
  have hζb := slab_mono hcuts.far_bound le_rfl hcutJ
  have hζt : HasSlabBound T (N+6) (ε*J) (slabRate T ζ) :=
    slab_mono hcuts.far_rate le_rfl ((mul_le_mul_of_nonneg_right hcG hK₀).trans_eq (by dsimp only [J]; ring))
  have hζsep (x : ℝ³) (τ : ℝ) (ht : τ ∈ Icc 0 T) (hζ₀ : ζ x τ ≠ 0) :
      ∀ s, ∀ σ ∈ Icc (0:ℝ) 1, ϱ/2 ≤ ‖x - (γ s τ + σ • g s τ)‖ :=
    curve_separation hClose (by linarith : ϱ/2 ≤ 91/120*ϱ-ϱ/16) ht
      (fun s ↦ (hcuts.far_zero x τ ht hζ₀ s).le)
  have hW' : IsOuterWave ε T (N+4) A B (ε*A*J) F₀ H₂ a b := by
    have hN : N+4 ≤ n := by dsimp [n]; omega
    have hBT := mul_le_mul_of_nonneg_left hJG (mul_nonneg hε.le hA)
    exact ⟨hW.smooth,hW.initial,hW.wave,hW.amplitude,slab_mono hW.value hN le_rfl,
      (fun j ↦ ⟨slab_mono (hW.gradient j).1 hN le_rfl,sobolev_mono (hW.gradient j).2 hN le_rfl⟩),
      ⟨slab_mono hW.rate.1 hN le_rfl,sobolev_mono hW.rate.2 hN le_rfl⟩,
      ⟨slab_mono hW.size.1 hN le_rfl,sobolev_mono hW.size.2 hN le_rfl⟩,
      ⟨slab_mono hW.size_rate.1 hN hBT,sobolev_mono hW.size_rate.2 hN hBT⟩⟩
  let V : ℝ³ → ℝ → ℝ³ := fun x τ ↦ ζ x τ • velocity L γ x τ
  let Φ : Field := fun x τ ↦ ζ x τ * increment L γ g x τ
  have hFarResult := hFar' hε hεA hT hJ hSJ hA hAe
    (hBe.trans (mul_le_mul_of_nonneg_left hJG (sq_nonneg _)))
    (hBA.trans (mul_le_mul_of_nonneg_left hJG hA))
    (hβe.trans (mul_le_mul_of_nonneg_left hJG (sq_nonneg _)))
    (hβB.trans (mul_le_mul_of_nonneg_left hJG (by positivity))) hper
    (family_mono hγ (by dsimp [n]; omega) (fun _ _ ↦ le_rfl))
    (family_mono hg (by dsimp [n]; omega) (fun _ _ ↦ mul_le_mul_of_nonneg_left hJG hA))
    (family_mono hγt (by dsimp [n]; omega) (fun _ _ ↦ mul_le_mul_of_nonneg_left hJG hε.le))
    (family_mono hgt (by dsimp [n]; omega) (fun _ _ ↦ mul_le_mul_of_nonneg_left hJG (by positivity)))
    hcuts.far_smooth hζb hζt hζsep hcuts.far_ball hα hβ
    (fun j ↦ slab_mono (hαb j) (by dsimp [n]; omega) (mul_le_mul_of_nonneg_left hJG hε.le))
    (slab_mono hβb (by dsimp [n]; omega) le_rfl) hW'
  change Smooth T Φ ∧ FarWaveBounds η ε T N AF (farSource ε T V α β a b Φ) (farImag ε T V α β a b Φ) at hFarResult
  obtain ⟨hΦ,hfar⟩ := hFarResult
  let H := farImag ε T V α β a b Φ
  have hb : ∀ x, ∀ τ ∈ Icc 0 T, b x τ = FarResidual.amplitude ε T H₂ a x τ := hW.amplitude
  have hsm : ∀ f ∈ ({α,β,a,H₂} : Set Field), Smooth T f := by
    intro f hf
    simp only [mem_insert_iff,mem_singleton_iff] at hf
    rcases hf with rfl|rfl|rfl|rfl
    exacts [hα,hβ,hW.smooth.1,hH₂]
  have hraw := exterior_cut_residual hL hε hε₁ hT hϱ hΓs hpΓ hγ.smooth hg.smooth hper hClose hsm hb hOld hE
  obtain ⟨hR,_,_⟩ := cut_source_smooth hε (mul_pos hc hT) hU hχ hz
  obtain ⟨_,hH₂',hF⟩ := cut_fields_smooth hε hT hc hU hχ hz
  have htail := far_tail_identity hL hc hT hϱ hΓs hpΓ hγ.smooth hg.smooth hper hClose hα hβ
    hW.smooth.1 hW.smooth.2 hE hR hcuts.far_one hraw hΦ
  obtain ⟨F₁,F₂,coeff,hF₁,hF₂,hcoeff,hF₁b,hF₂b,hcoeffb,hFarSplit⟩ := hfar.source
  have hsm' : ∀ f ∈ ({χ₁,F,F₁,F₂,H₂',H} : Set Field), Smooth T f := by
    intro f hf
    simp only [mem_insert_iff,mem_singleton_iff] at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl|rfl
    exacts [hcuts.near_smooth,hF,hF₁,hF₂,hH₂',hfar.smooth]
  have hnear (k : ℕ) (hk : k ≤ N) (x : ℝ³) (τ : ℝ) (ht : τ ∈ Icc 0 T)
      (hx : (x,τ) ∈ tsupport (uncurry χ₁)) :
      FarSource.jet T F k x τ ≤ ε*AF ∧ FarSource.jet T H₂' k x τ ≤ ε^2*AF ∧
        FarSource.jet T (slabRate T H₂') k x τ ≤ ε^2*AF := by
    obtain ⟨h₁,h₂,h₃⟩ := hNear k (by dsimp [n]; omega) x τ ht (hcuts.support x τ ht hx).2
    have h1 := mul_le_mul_of_nonneg_left hAGF hε.le
    have h2 := mul_le_mul_of_nonneg_left hAGF (sq_nonneg ε)
    exact ⟨h₁.trans (by simpa only [mul_assoc] using h1),
      h₂.trans (by simpa only [mul_assoc] using h2),h₃.trans (by simpa only [mul_assoc] using h2)⟩
  have hext (x : ℝ³) (τ : ℝ) (ht : τ ∈ Icc 0 T) (hx : χ₁ x τ ≠ 1) :
      F x τ = F₁ x τ + (∑ j, coeff j τ * fderiv ℝ (newtonPotential η) x (EuclideanSpace.single j 1)) + F₂ x τ ∧
        H₂' x τ = H x τ := by
    have hx' : StrictExterior Γ c (13/15*ϱ) x τ := fun s ↦
      (by linarith : 13/15*ϱ < 7/8*ϱ).trans (hcuts.near_one x τ ht hx s)
    obtain ⟨he₁,he₂⟩ := htail x τ ht hx'
    exact ⟨he₁.trans (hFarSplit x τ ht),he₂⟩
  obtain ⟨ha',hb',hzero',hsolve,hAVal,hAD,hAt,hAtS,hBb,hBbS,hBbt,hBbtS⟩ :=
    hNext (G := J) (A := AF) (h := ε^2*AF) (h' := ε^2*AF) hε hεA hT hJ (hlen.trans hJG) (hlogT.trans hJG)
      hAF (by positivity) (by positivity) hsm' hcoeff
      (slab_mono hcuts.near_bound (by omega) hcutJ)
      (fun x t ht hx ↦ (hcuts.support x t ht hx).1) hnear hext hF₁b hcoeffb hF₂b
      hfar.imag.1 hfar.imag.2 hfar.imag_rate.1 hfar.imag_rate.2
  have hPhaseConst : |CW| * J^pW * AF = W*G^p*A := by
    rw [hAFeq]
    simp only [J,W,p,mul_pow,pow_add]
    ring
  have hPhaseOut : CW*J^pW*(√ε*AF) ≤ C*G^p*(√ε*A) := by
    calc
      _ ≤ |CW| * J^pW*(√ε*AF) := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_abs_self _) (pow_nonneg (hG₀.trans hJG) _)) (by positivity)
      _ = (|CW| * J^pW * AF) * √ε := by ring
      _ = W*G^p*(√ε*A) := by rw [hPhaseConst]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hWC (pow_nonneg hG₀ _)) (by positivity)
  have hεsq : ε^2 ≤ ε*√ε := by
    rw [pow_two]
    exact mul_le_mul_of_nonneg_left ((Real.le_sqrt hε.le hε.le).mpr (by nlinarith)) hε.le
  have hAmpOut : CW*J^pW*(ε^2*AF+ε*(√ε*AF)) ≤ C*G^p*(ε*√ε*A) := by
    have hmul := mul_le_mul_of_nonneg_right hεsq hAF
    calc
      _ ≤ |CW| *J^pW*(ε^2*AF+ε*(√ε*AF)) := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_abs_self _) (pow_nonneg (hG₀.trans hJG) _)) (by positivity)
      _ ≤ |CW| *J^pW*(2*(ε*√ε)*AF) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = (|CW| * J^pW * AF) * (2*(ε*√ε)) := by ring
      _ = (2*W)*G^p*(ε*√ε*A) := by rw [hPhaseConst]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hW2C (pow_nonneg hG₀ _)) (by positivity)
  refine ⟨⟨⟨ha',hb'⟩,hzero',hsolve,(fun _ _ _ ↦ rfl),
    slab_mono hAVal le_rfl hPhaseOut,
    (fun j ↦ ⟨slab_mono (hAD j).1 le_rfl hPhaseOut,sobolev_mono (hAD j).2 le_rfl hPhaseOut⟩),
    ⟨slab_mono hAt le_rfl hPhaseOut,sobolev_mono hAtS le_rfl hPhaseOut⟩,
    ⟨slab_mono hBb le_rfl hAmpOut,sobolev_mono hBbS le_rfl hAmpOut⟩,
    ⟨slab_mono hBbt le_rfl hAmpOut,sobolev_mono hBbtS le_rfl hAmpOut⟩⟩,hH₂',?_⟩
  have hav (x : ℝ³) (τ : ℝ) (ht : τ ∈ Icc 0 T) (hx : Exterior Γ c (3/4*ϱ) x τ) (s : ℝ) :
      x ≠ (γ+g) s τ := by
    have H := curve_separation hClose (by linarith : ϱ/2 ≤ 3/4*ϱ-ϱ/16) ht hx s 1 (right_mem_Icc.mpr zero_le_one)
    simpa only [Pi.add_apply,one_smul] using (sub_ne_zero.mp (norm_pos_iff.mp ((half_pos hϱ).trans_le H)))
  exact exterior_wave_of_cut hL hε hε₁ hT (r := 2/3*ϱ) (r' := 3/4*ϱ) (by linarith)
    (Γ := Γ) (γ := γ+g) (α := α+a) (β := β+b) (χ := χ) (a := a') (U := U)
    hΓs hpΓ (hγ.smooth.add hg.smooth) (fun τ ht ↦ (hper τ ht).1.add (hper τ ht).2) hav
    (hα.add hW.smooth.1) (hβ.add hW.smooth.2) hU hχ hz hE hsolve

end GPFilament

end
