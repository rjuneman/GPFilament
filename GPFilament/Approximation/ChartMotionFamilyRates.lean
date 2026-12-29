/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.ChartMotionInput

/-! # Rates of the recovered chart and the increment -/

@[expose] public noncomputable section

open Set Function
open scoped ContDiff

namespace GPFilament.ChartMotion

open MotionTaylor PhaseKernel FieldRecovery FieldChart

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

variable {L : ℝ} [Fact (0 < L)] {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
variable {K : Set P}
variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]

theorem jet_congr {f g : ℝ × P → X} {k : ℕ} {B : ℝ}
    (hf : JetBound k (Domain K) f B) (he : EqOn g f (Domain K)) :
    JetBound k (Domain K) g B :=
  ⟨hf.nonneg,hf.smooth.congr he,fun j hj x hx ↦ by
    rw [he.iteratedFDerivWithin j hx]; exact hf.bound j hj x hx⟩

theorem rateJet (hKu : UniqueDiffOn ℝ K) (hKne : K.Nonempty) {f : ℝ × P → X}
    (hf : ContDiffOn ℝ ∞ f (Domain K)) {n : ℕ} {B κ : ℝ} {e : P}
    (hr : IsBoundedFamily n (fun _ ↦ B) K (fun s v ↦ κ • fderivWithin ℝ (fun w ↦ f (s,w)) K v e)) :
    JetBound n (Domain K) (parameterRate K (κ • e) f) B :=
  jet_congr (familyJet hKne hr) (fun _ hx ↦ parameterRate_scaled hKu hf κ e hx)

def backgroundPair (b : P → Background) (δ 𝔠 : ℝ) (x : ℝ × P) : BackgroundJet × ℝ³ :=
  (backgroundJet (b x.2) δ 𝔠 x.1,(b x.2).c x.1)

theorem chart_rate_jets (hK : Convex ℝ K) (hKu : UniqueDiffOn ℝ K) (hKne : K.Nonempty)
    {b : P → Background} {δ 𝔠 : ℝ} {u : ℝ → P → ℝ² × ℝ} {r : ℝ} {d : ℝ × P → BackgroundJet}
    (hdsm : ContDiffOn ℝ ∞ (backgroundPair b δ 𝔠) (Domain K))
    (husm : ContDiffOn ℝ ∞ (uncurry u) (Domain K)) (hu : IsGraphFamily L r K u)
    (hd : d = Prod.fst ∘ backgroundPair b δ 𝔠)
    (hdp : PeriodicFamily L K d) {k : ℕ} {B κ : ℝ} {e : P}
    (hbr : IsBoundedFamily (k+1) (fun _ ↦ B) K (fun s v ↦ κ • fderivWithin ℝ
      (fun w ↦ backgroundPair b δ 𝔠 (s,w)) K v e))
    (hur : IsBoundedFamily (k+9) (fun _ ↦ B) K
      (fun s v ↦ κ • fderivWithin ℝ (u s) K v e)) :
    JetBound k (Domain K) (parameterRate K (κ • e) (circleFamily L (chartInputFamily d u))) B := by
  subst d
  let A := ContinuousLinearMap.fst ℝ BackgroundJet ℝ³
  have hZ : UniqueDiffOn ℝ (Domain K) := uniqueDiffOn_univ.prod hKu
  have hdsm' : ContDiffOn ℝ ∞ (Prod.fst ∘ backgroundPair b δ 𝔠) (Domain K) :=
    A.contDiff.comp_contDiffOn hdsm
  have H := (rateJet hKu hKne hdsm hbr).of_le_order (show k ≤ k+1 by omega)
  have hD := jet_clm hZ H A (ContinuousLinearMap.norm_fst_le ℝ BackgroundJet ℝ³)
  exact inputOrbit_rate_bound hK hKu husm hdsm'
    (inputFamily_periodic (fun v hv ↦ (hu v hv).1) hdp) _
    ((rateJet hKu hKne husm hur).of_le_order (show k+8 ≤ k+9 by omega))
    (jet_congr hD (fun _ hx ↦ parameterRate_clm hKu hdsm A _ hx))

theorem increment_rate_jets (hK : Convex ℝ K) (hKu : UniqueDiffOn ℝ K) (hKne : K.Nonempty)
    {h : ℝ → P → ℝ² × ℝ} (hsm : ContDiffOn ℝ ∞ (uncurry h) (Domain K))
    (hp : PeriodicFamily L K (uncurry h)) {k : ℕ} {η κ : ℝ} {e : P}
    (hr : IsBoundedFamily (k+9) (fun _ ↦ η) K (fun s v ↦ κ • fderivWithin ℝ (h s) K v e)) :
    JetBound k (Domain K) (parameterRate K (κ • e) (circleFamily L (chartInputFamily 0 h))) η := by
  have H := rateJet hKu hKne hsm hr
  have hzero : JetBound k (Domain K) (parameterRate K (κ • e) (0 : ℝ × P → BackgroundJet)) 0 := by
    have H₀ : JetBound k (Domain K) (fun _ : ℝ × P ↦ (0 : BackgroundJet)) 0 := by
      simpa only [norm_zero] using JetBound.const (N := k) (S := Domain K) (0 : BackgroundJet)
    exact jet_congr H₀ (fun x _ ↦ by simp [parameterRate])
  exact inputOrbit_rate_bound hK hKu hsm contDiffOn_const (inputFamily_periodic hp (fun _ _ _ ↦ rfl)) _
    (H.of_le_order (show k+8 ≤ k+9 by omega)) (hzero.mono H.nonneg)

def baseGeometry (b : P → Background) (x : ℝ × P) : GeometryValue := ((b x.2).c x.1,0,0)

theorem background_curve_rate (hKu : UniqueDiffOn ℝ K) (hKne : K.Nonempty)
    {b : P → Background} {δ 𝔠 : ℝ}
    (hsm : ContDiffOn ℝ ∞ (backgroundPair b δ 𝔠) (Domain K)) {k : ℕ} {B κ : ℝ} {e : P}
    (hbr : IsBoundedFamily (k+1) (fun _ ↦ B) K (fun s v ↦ κ • fderivWithin ℝ
      (fun w ↦ backgroundPair b δ 𝔠 (s,w)) K v e)) :
    JetBound k (Domain K) (parameterRate K (κ • e) (baseGeometry b)) B := by
  let A : BackgroundJet × ℝ³ →L[ℝ] GeometryValue :=
    (ContinuousLinearMap.snd ℝ BackgroundJet ℝ³).prod 0
  have hA : ‖A‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro x
    change ‖(x.2,(0 : (ℝ³ × ℝ³) × ℝ))‖ ≤ _
    simpa using norm_snd_le x
  have hZ : UniqueDiffOn ℝ (Domain K) := uniqueDiffOn_univ.prod hKu
  have H := (rateJet hKu hKne hsm hbr).of_le_order (show k ≤ k+1 by omega)
  exact jet_congr (jet_clm hZ H A hA) (fun _ hx ↦ parameterRate_clm hKu hsm A _ hx)

theorem geometry_rate_eval (hKu : UniqueDiffOn ℝ K)
    {O : Set X} (hO : IsOpen O) {F : X → Y} (hF : ContDiffOn ℝ ∞ F O)
    {p : ℝ × P → X} {b g : ℝ × P → Y}
    (hp : ContDiffOn ℝ ∞ p (Domain K)) (hb : ContDiffOn ℝ ∞ b (Domain K))
    (hm : MapsTo p (Domain K) O) (he : EqOn g (fun x ↦ F (p x)+b x) (Domain K))
    (κ : ℝ) (e : P) {x : ℝ × P} (hx : x ∈ Domain K) :
    κ • fderivWithin ℝ (fun v ↦ g (x.1,v)) K x.2 e =
      fderiv ℝ F (p x) (parameterRate K (κ • e) p x) + parameterRate K (κ • e) b x := by
  have hs : ContDiffOn ℝ ∞ (F ∘ p) (Domain K) := hF.comp hp hm
  have hg := (hs.add hb).congr he
  rw [← parameterRate_scaled hKu hg κ e hx, parameterRate_congr he _ hx]
  change parameterRate K (κ • e) ((F ∘ p)+b) x = _
  rw [parameterRate_add hKu hs hb _ hx, parameterRate_comp hKu hO hF hp hm _ hx]

theorem increment_rate_eval (hKu : UniqueDiffOn ℝ K)
    {O : Set X} (hO : IsOpen O) {F : X → Y} (hF : ContDiffOn ℝ ∞ F O)
    {p a : ℝ × P → X} {g : ℝ × P → Y}
    (hp : ContDiffOn ℝ ∞ p (Domain K)) (ha : ContDiffOn ℝ ∞ a (Domain K))
    (he : EqOn g (fun x ↦ F (p x+a x)-F (p x)) (Domain K))
    (hm : MapsTo p (Domain K) O) (hm' : MapsTo (p+a) (Domain K) O)
    (κ : ℝ) (e : P) {x : ℝ × P} (hx : x ∈ Domain K) :
    κ • fderivWithin ℝ (fun v ↦ g (x.1,v)) K x.2 e =
      fderiv ℝ F (p x+a x) (parameterRate K (κ • e) p x + parameterRate K (κ • e) a x) -
        fderiv ℝ F (p x) (parameterRate K (κ • e) p x) := by
  have h₁ : ContDiffOn ℝ ∞ (F ∘ (p+a)) (Domain K) := hF.comp (hp.add ha) hm'
  have h₂ := hF.comp hp hm
  have hg := (h₁.sub h₂).congr he
  rw [← parameterRate_scaled hKu hg κ e hx, parameterRate_congr he _ hx]
  have hsub : parameterRate K (κ • e) (fun x ↦ F (p x+a x)-F (p x)) x =
      parameterRate K (κ • e) (F ∘ (p+a)) x - parameterRate K (κ • e) (F ∘ p) x := by
    unfold parameterRate
    have H := (((h₁ x hx).differentiableWithinAt (by simp)).hasFDerivWithinAt.sub
      ((h₂ x hx).differentiableWithinAt (by simp)).hasFDerivWithinAt).fderivWithin
        ((uniqueDiffOn_univ.prod hKu) x hx)
    exact congrArg (fun A : (ℝ × P) →L[ℝ] Y ↦ A (0,κ • e)) H
  have hpa : ContDiffOn ℝ ∞ (p+a) (Domain K) := hp.add ha
  rw [hsub,parameterRate_comp hKu hO hF hpa hm' _ hx,
    parameterRate_comp hKu hO hF hp hm _ hx, parameterRate_add hKu hp ha _ hx]
  rfl

theorem family_clm_fst {f : ℝ × P → GeometryValue} {k : ℕ} {B : ℝ}
    (hZ : UniqueDiffOn ℝ (Domain K)) (h : JetBound k (Domain K) f B) :
    IsBoundedFamily k (fun _ ↦ B) K (fun s v ↦ (f (s,v)).1) := by
  have H := jet_clm hZ h (ContinuousLinearMap.fst ℝ ℝ³ ((ℝ³ × ℝ³) × ℝ))
    (ContinuousLinearMap.norm_fst_le ..)
  exact ⟨H.smooth,H.bound⟩

private theorem frame_jet {f : ℝ × P → GeometryValue} {k : ℕ} {B : ℝ}
    (hZ : UniqueDiffOn ℝ (Domain K)) (h : JetBound k (Domain K) f B) :
    JetBound k (Domain K) (fun x ↦ (f x).2.1) B :=
  jet_clm hZ (jet_clm hZ h (ContinuousLinearMap.snd ℝ ℝ³ ((ℝ³ × ℝ³) × ℝ))
    (ContinuousLinearMap.norm_snd_le ..)) (ContinuousLinearMap.fst ℝ (ℝ³ × ℝ³) ℝ)
    (ContinuousLinearMap.norm_fst_le ..)

theorem family_clm_snd_fst_fst {f : ℝ × P → GeometryValue} {k : ℕ} {B : ℝ}
    (hZ : UniqueDiffOn ℝ (Domain K)) (h : JetBound k (Domain K) f B) :
    IsBoundedFamily k (fun _ ↦ B) K (fun s v ↦ (f (s,v)).2.1.1) := by
  have H := jet_clm hZ (frame_jet hZ h) (ContinuousLinearMap.fst ℝ ℝ³ ℝ³)
    (ContinuousLinearMap.norm_fst_le ..)
  exact ⟨H.smooth,H.bound⟩

theorem family_clm_snd_fst_snd {f : ℝ × P → GeometryValue} {k : ℕ} {B : ℝ}
    (hZ : UniqueDiffOn ℝ (Domain K)) (h : JetBound k (Domain K) f B) :
    IsBoundedFamily k (fun _ ↦ B) K (fun s v ↦ (f (s,v)).2.1.2) := by
  have H := jet_clm hZ (frame_jet hZ h) (ContinuousLinearMap.snd ℝ ℝ³ ℝ³)
    (ContinuousLinearMap.norm_snd_le ..)
  exact ⟨H.smooth,H.bound⟩

end GPFilament.ChartMotion
