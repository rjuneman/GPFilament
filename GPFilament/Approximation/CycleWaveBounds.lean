/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.OuterWave
public import GPFilament.Approximation.FarPhase
public import GPFilament.Approximation.FarSource
public import GPFilament.Approximation.NextWave
import GPFilament.Approximation.FarSourceSplit

/-! # The estimates used to pass from the phase increment to the next wave -/

@[expose] public noncomputable section

open Set Function
open scoped ContDiff InnerProductSpace Laplacian

namespace GPFilament.CycleWave

open FarSource

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

theorem slab_mono {T A A' : ℝ} {m n : ℕ} {f : Field}
    (h : HasSlabBound T n A f) (hn : m ≤ n) (hA : A ≤ A') : HasSlabBound T m A' f :=
  ⟨h.1.trans hA,fun k hk x t ht ↦ (h.2 k (hk.trans hn) x t ht).trans hA⟩

theorem sobolev_mono {T A A' : ℝ} {m n : ℕ} {f : Field}
    (h : HasSobolevBound T n A f) (hn : m ≤ n) (hA : A ≤ A') : HasSobolevBound T m A' f :=
  ⟨h.1.trans hA,fun k hk t ht ↦
    let H := h.2 k (hk.trans hn) t ht
    ⟨H.1,H.2.trans (pow_le_pow_left₀ h.1 hA 2)⟩⟩

theorem cubic_mono {T A A' : ℝ} {m n : ℕ} {f : Field}
    (h : HasCubicDecay T n A f) (hn : m ≤ n) (hA : A ≤ A') : HasCubicDecay T m A' f :=
  fun k hk x t ht ↦ (h k (hk.trans hn) x t ht).trans
    (mul_le_mul_of_nonneg_right hA (Wave.weight_nonneg x))

theorem family_mono {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m n : ℕ} {A A' : ℕ → ℝ} {K : Set ℝ} {f : ℝ → ℝ → E}
    (h : IsBoundedFamily n A K f) (hn : m ≤ n) (hA : ∀ k ≤ m, A k ≤ A' k) :
    IsBoundedFamily m A' K f :=
  ⟨h.smooth,fun k hk p hp ↦ (h.bound k (hk.trans hn) p hp).trans (hA k hk)⟩

theorem tube_family_mono {L m₀ : ℝ} {m n : ℕ} {M : ℕ → ℝ} {K : Set ℝ} {lam : ℝ → ℝ}
    {Γ f₁ f₂ : ℝ → ℝ → ℝ³}
    (h : IsTubeFamily L n M m₀ K lam Γ f₁ f₂) (hn : m ≤ n) : IsTubeFamily L m M m₀ K lam Γ f₁ f₂ :=
  ⟨h.framed,h.periodic,h.chord,family_mono h.curve hn (fun _ _ ↦ le_rfl),
    family_mono h.fst hn (fun _ _ ↦ le_rfl),family_mono h.snd hn (fun _ _ ↦ le_rfl)⟩

structure FarWaveBounds (η : ℝ³ → ℝ) (ε T : ℝ) (N : ℕ) (A : ℝ) (F H : Field) : Prop where
  smooth : Smooth T H
  imag : HasSlabBound T N (ε^2*A) H ∧ HasSobolevBound T N (ε^2*A) H
  imag_rate : HasSlabBound T N (ε^2*A) (slabRate T H) ∧ HasSobolevBound T N (ε^2*A) (slabRate T H)
  source : ∃ (F₁ F₂ : Field) (coeff : Fin 3 → ℝ → ℝ),
    Smooth T F₁ ∧ Smooth T F₂ ∧ (∀ j, ContDiffOn ℝ ∞ (coeff j) (Icc 0 T)) ∧
    HasCubicDecay T N (ε*A) F₁ ∧ HasSobolevBound T N (ε^2*A) F₂ ∧
    (∀ j, ∀ k ≤ N, ∀ t ∈ Icc 0 T, |iteratedDerivWithin k (coeff j) (Icc 0 T) t| ≤ ε*A) ∧
    ∀ x, ∀ t ∈ Icc 0 T, F x t = F₁ x t +
      (∑ j, coeff j t * fderiv ℝ (newtonPotential η) x (EuclideanSpace.single j 1)) + F₂ x t

set_option maxHeartbeats 1300000 in
/-- The far phase and the next source use the same fixed dipoles that enter the wave estimate. -/
theorem far_wave_bounds : ∃ η : ℝ³ → ℝ, ContDiff ℝ ∞ η ∧ HasCompactSupport η ∧
    ∀ {L r R : ℝ}, 0 < L → 0 < r → 0 < R → ∀ (M : ℕ → ℝ) (N : ℕ),
      ∃ (p : ℕ) (C : ℝ), 1 ≤ p ∧ 1 ≤ C ∧
      ∀ {ε T G A B β₀ : ℝ} {γ g : ℝ → ℝ → ℝ³} {α β a b H F₀ ζ : Field},
        0 < ε → ε ≤ 1 → 0 < T → 1 ≤ G → C*G^p*ε ≤ 1 →
        0 ≤ A → A ≤ ε → B ≤ ε^2*G → B ≤ A*G → β₀ ≤ ε^2*G → β₀*B ≤ ε^3*A*G →
        (∀ τ ∈ Icc 0 T, Periodic (γ · τ) L ∧ Periodic (g · τ) L) →
        IsBoundedFamily (N+6) M (Icc 0 T) γ → IsBoundedFamily (N+6) (fun _ ↦ A*G) (Icc 0 T) g →
        IsBoundedFamily (N+6) (fun _ ↦ ε*G) (Icc 0 T) (fun s ↦ derivWithin (γ s) (Icc 0 T)) →
        IsBoundedFamily (N+6) (fun _ ↦ ε*A*G) (Icc 0 T) (fun s ↦ derivWithin (g s) (Icc 0 T)) →
        Smooth T ζ → HasSlabBound T (N+6) G ζ → HasSlabBound T (N+6) (ε*G) (slabRate T ζ) →
        (∀ x, ∀ τ ∈ Icc 0 T, ζ x τ ≠ 0 → ∀ s, ∀ σ ∈ Icc (0:ℝ) 1, r ≤ ‖x - (γ s τ + σ • g s τ)‖) →
        (∀ x, ∀ τ ∈ Icc 0 T, R ≤ ‖x‖ → ζ x τ = 1) →
        Smooth T α → Smooth T β → (∀ j, HasSlabBound T (N+4) (ε*G) (slabDeriv α j)) →
        HasSlabBound T (N+4) β₀ β → IsOuterWave ε T (N+4) A B (ε*A*G) F₀ H a b →
        let V : ℝ³ → ℝ → ℝ³ := fun x τ ↦ ζ x τ • loopBiotSavart L (γ · τ) x
        let Φ : Field := fun x τ ↦ ζ x τ * phaseIncrement L (γ · τ) (g · τ) x
        Smooth T Φ ∧ FarWaveBounds η ε T N (C*G^p*A)
          (farSource ε T V α β a b Φ) (farImag ε T V α β a b Φ) := by
  obtain ⟨η,hη,hηc,hPhase⟩ := far_phase
  refine ⟨η,hη,hηc,?_⟩
  intro L r R hL hr hR M N
  obtain ⟨pP,CP,hP⟩ := hPhase hL hr hR M N
  obtain ⟨pS,CS,hS⟩ := far_source N
  let P := pP+1
  let K := 1+|CP|
  let p := max P (P*pS)
  let C := ((N:ℝ)+2)*(1+K+|CS| *K^pS)
  have hK : 1 ≤ K := by dsimp [K]; linarith [abs_nonneg CP]
  have hK₀ := zero_le_one.trans hK
  have hpP : P ≤ p := le_max_left _ _
  have hpS : P*pS ≤ p := le_max_right _ _
  have hp : 1 ≤ p := (by dsimp [P]; omega : 1 ≤ P).trans hpP
  have hCK : K ≤ C := by
    change K ≤ ((N:ℝ)+2)*(1+K+|CS| * K^pS)
    calc
      K ≤ 1+K+|CS| * K^pS := by linarith [mul_nonneg (abs_nonneg CS) (pow_nonneg hK₀ pS)]
      _ ≤ _ := le_mul_of_one_le_left (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) N])
  have hC : 1 ≤ C := hK.trans hCK
  refine ⟨p,C,hp,hC,?_⟩
  intro ε T G A B β₀ γ g α β a b H F₀ ζ hε hε₁ hT hG hsmall hA hAe hBe hBA hβe hβB
    hper hγ hg hγt hgt hζ hζb hζr hsep hcut hα hβ hαb hβb hW V Φ
  let J := K*G^P
  have hG₀ := zero_le_one.trans hG
  have hGJ : G ≤ J := by
    calc
      G = 1*G^1 := by rw [one_mul,pow_one]
      _ ≤ _ := mul_le_mul hK (pow_le_pow_right₀ hG (by dsimp [P]; omega)) (pow_nonneg hG₀ _) hK₀
  have hJ : 1 ≤ J := hG.trans hGJ
  have hJsmall : ε*J ≤ 1 := by
    calc
      ε*J = K*G^P*ε := by dsimp [J]; ring
      _ ≤ C*G^p*ε := mul_le_mul_of_nonneg_right (mul_le_mul hCK
        (pow_le_pow_right₀ hG hpP) (pow_nonneg hG₀ _) (zero_le_one.trans hC)) hε.le
      _ ≤ _ := hsmall
  have hεG : ε*G ≤ 1 := (mul_le_mul_of_nonneg_left hGJ hε.le).trans hJsmall
  obtain ⟨hV,hΦ,hVP,hΦP,hΦt,coeff,R₀,hcs,hRs,hcb,hΦtt,hRb⟩ :=
    hP hε hT hG hA hεG ((mul_le_mul_of_nonneg_right hAe hG₀).trans hεG)
      hper hγ hg hγt hgt hζ (fun k hk x t ht ↦ ⟨hζb.2 k hk x t ht,hζr.2 k hk x t ht⟩) hsep hcut
  have hPJ : CP*G^pP ≤ J := mul_le_mul ((le_abs_self CP).trans (le_add_of_nonneg_left zero_le_one))
    (pow_le_pow_right₀ hG (Nat.le_succ _)) (pow_nonneg hG₀ _) hK₀
  let D (x : ℝ³) (τ : ℝ) := ∑ j, coeff j τ * fderiv ℝ (newtonPotential η) x (EuclideanSpace.single j 1)
  have hΦt' (k : ℕ) (hk : k ≤ N+4) (x : ℝ³) (t : ℝ) (ht : t ∈ Icc 0 T) :
      jet T (slabRate T Φ) k x t ≤ ε*A*J*(1+‖x‖^2)⁻¹ := by
    refine (hΦt k hk x t ht).trans ?_
    have H := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hPJ (mul_nonneg hε.le hA))
      (show 0 ≤ (1+‖x‖^2)⁻¹ by positivity)
    simpa only [mul_comm J (ε*A)] using H
  have hΦP' (j : Fin 3) : HasCubicDecay T (N+4) (A*J) (slabDeriv Φ j) := by
    apply cubic_mono (hΦP j) le_rfl
    simpa only [mul_comm J A] using mul_le_mul_of_nonneg_right hPJ hA
  have hRb' : HasCubicDecay T N (ε*A*J) R₀ := by
    apply cubic_mono hRb le_rfl
    simpa only [mul_comm J (ε*A)] using mul_le_mul_of_nonneg_right hPJ (mul_nonneg hε.le hA)
  have hbt : ε*A*G ≤ ε*A*J := mul_le_mul_of_nonneg_left hGJ (mul_nonneg hε.le hA)
  have hField : ∀ f ∈ ({α, β, a, b, Φ, R₀} : Set Field), Smooth T f := by
    intro f hf
    simp only [mem_insert_iff, mem_singleton_iff] at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl|rfl
    exacts [hα,hβ,hW.smooth.1,hW.smooth.2,hΦ,hRs]
  let i : Input N :=
    ⟨ε,T,J,A,B,β₀,V,α,β,a,b,Φ,D,R₀,hε,hε₁,hT,hJ,hJsmall,hA,hAe,
      hBe.trans (mul_le_mul_of_nonneg_left hGJ (sq_nonneg _)),
      hBA.trans (mul_le_mul_of_nonneg_left hGJ hA),
      hβe.trans (mul_le_mul_of_nonneg_left hGJ (sq_nonneg _)),
      hβB.trans (mul_le_mul_of_nonneg_left hGJ (by positivity)),hV,hField,
      (fun j ↦ cubic_mono (hVP j) le_rfl hPJ),
      (fun j ↦ slab_mono (hαb j) le_rfl (mul_le_mul_of_nonneg_left hGJ hε.le)),
      hβb,hW.gradient,hW.rate.1,hW.rate.2,hW.size.1,hW.size.2,
      slab_mono hW.size_rate.1 le_rfl hbt,sobolev_mono hW.size_rate.2 le_rfl hbt,
      hΦP',hΦt',hΦtt,hRb'⟩
  obtain ⟨hHB,hHS,F₁,F₂,hF₁,hF₂,hF,hF₁b,hF₂b⟩ :=
    hS (G := J) (A := A) (B := B) (β₀ := β₀) (α := α) (β := β) (a := a) (b := b)
      (V := V) (Φ := Φ) (D := D) (R := R₀) i.ep i.e₁ i.tp i.g₁ i.eg i.an i.ae
      i.be i.ba i.βe i.βb i.sv i.sf i.vj i.αj i.βj i.aj i.atB i.atS i.bJ i.bS i.btB i.btS i.Φj i.Φt i.Φtt i.Rj
  have hSbound : CS*J^pS ≤ |CS| *K^pS*G^p := by
    calc
      _ ≤ |CS| *J^pS := mul_le_mul_of_nonneg_right (le_abs_self _) (pow_nonneg (zero_le_one.trans hJ) _)
      _ = |CS| *K^pS*G^(P*pS) := by simp only [J,mul_pow,← pow_mul,mul_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hG hpS) (by positivity)
  have hCbase : |CS| *K^pS ≤ C := by
    change |CS| *K^pS ≤ ((N:ℝ)+2)*(1+K+|CS| *K^pS)
    exact (le_add_of_nonneg_left (by positivity : 0 ≤ 1+K)).trans
      (le_mul_of_one_le_left (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) N]))
  have hamp₀ : CS*J^pS*(ε^2*A) ≤ ε^2*(C*G^p*A) := by
    have H := mul_le_mul_of_nonneg_right
      (hSbound.trans (mul_le_mul_of_nonneg_right hCbase (pow_nonneg hG₀ _))) (by positivity : 0 ≤ ε^2*A)
    exact H.trans_eq (by ring)
  have hsrc : CS*J^pS*(ε*A) ≤ ε*(C*G^p*A) := by
    have H := mul_le_mul_of_nonneg_right
      (hSbound.trans (mul_le_mul_of_nonneg_right hCbase (pow_nonneg hG₀ _))) (by positivity : 0 ≤ ε*A)
    exact H.trans_eq (by ring)
  have hCB : CP*G^pP*(ε*A) ≤ ε*(C*G^p*A) := by
    have hJ' : J ≤ C*G^p := mul_le_mul hCK (pow_le_pow_right₀ hG hpP) (pow_nonneg hG₀ _) (zero_le_one.trans hC)
    exact (mul_le_mul_of_nonneg_right (hPJ.trans hJ') (by positivity : 0 ≤ ε*A)).trans_eq (by ring)
  have hRateBound : ((N:ℝ)+2)*(CS*J^pS*(ε^2*A)) ≤ ε^2*(C*G^p*A) := by
    have H := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hSbound (by positivity : 0 ≤ ε^2*A)) (by positivity : 0 ≤ (N:ℝ)+2)
    refine H.trans ?_
    dsimp only [C]
    calc
      _ = ((N:ℝ)+2)* (|CS| *K^pS) * (G^p*(ε^2*A)) := by ring
      _ ≤ ((N:ℝ)+2)*(1+K+|CS| *K^pS) * (G^p*(ε^2*A)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity : 0 ≤ 1+K))
          (by positivity)) (by positivity)
      _ = _ := by ring
  have hFi : Smooth T (farImag ε T V α β a b Φ) := by
    obtain ⟨_,_,hi⟩ := imag_bound (m := N)
    exact ((hi i).congr (fun x t ht ↦ imag_eq i x ht)).1
  have hrate := (weighted_of_slab hFi hHB).rate hT
  have hrateS := (square_of_sobolev hT hFi hHS).rate hT
  refine ⟨hΦ,⟨hFi,⟨slab_mono hHB (by omega) hamp₀,sobolev_mono hHS (by omega) hamp₀⟩,
    ⟨slab_mono hrate.slabBound le_rfl hamp₀,?_⟩,?_⟩⟩
  · apply sobolev_mono (hrateS.sobolevBound hT) le_rfl
    push_cast
    simpa only [add_assoc,one_add_one_eq_two] using hRateBound
  · refine ⟨F₁,F₂,coeff,hF₁,hF₂,hcs,cubic_mono hF₁b le_rfl hsrc,sobolev_mono hF₂b le_rfl hamp₀,
      fun j k hk t ht ↦ (hcb j k (by omega) t ht).trans hCB, hF⟩

end GPFilament.CycleWave
