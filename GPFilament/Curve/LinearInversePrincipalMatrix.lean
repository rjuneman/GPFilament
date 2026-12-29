/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Curve.LinearInversePrincipal
public import GPFilament.Curve.PathMatrices

/-! # The principal matrix as an equivariant map of the jets -/

@[expose] public noncomputable section

open Set Function
open scoped ENNReal ContDiff InnerProductSpace

namespace GPFilament.LinearInverse

open CurveMap PathMatrices

local notation "ℂ³" => EuclideanSpace ℂ (Fin 3)
local notation "EndC" => (ℂ³ →L[ℂ] ℂ³)

def principalBlock : ℝ × ℝ →L[ℝ] EndC :=
  ((1/2 : ℝ) • (ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ)).smulRight
      (normalIncl ∘L rotC ∘L normalProj) +
  ((1/2 : ℝ) • (ContinuousLinearMap.fst ℝ ℝ ℝ - ContinuousLinearMap.snd ℝ ℝ ℝ)).smulRight
      (normalIncl ∘L (Complex.I • ContinuousLinearMap.id ℂ _) ∘L normalProj)

theorem principalBlock_apply (p q : ℝ) :
    principalBlock (p,q) = normalIncl ∘L rotSymbol p q ∘L normalProj := by
  apply ContinuousLinearMap.ext
  intro x
  simp [principalBlock,rotSymbol,div_eq_mul_inv,
    RCLike.real_smul_eq_coe_smul (K := ℂ),smul_smul,map_add]
  congr 2 <;> ring

private theorem blockRows_bound (p : BoundedReal × BoundedReal) (n : ℤ) :
    ‖principalBlock (p.1 n,p.2 n)‖ ≤ ‖principalBlock‖ * ‖p‖ :=
  (principalBlock.le_opNorm _).trans (mul_le_mul_of_nonneg_left (max_le
    ((lp.norm_apply_le_norm ENNReal.top_ne_zero p.1 n).trans (le_max_left _ _))
    ((lp.norm_apply_le_norm ENNReal.top_ne_zero p.2 n).trans (le_max_right _ _))) (norm_nonneg _))

private def blockRows : BoundedReal × BoundedReal →L[ℝ] lp (fun _ : ℤ ↦ EndC) ∞ :=
  LinearMap.mkContinuous
    { toFun := fun p ↦ OpMatrix.boundedRow (fun n ↦ principalBlock (p.1 n,p.2 n))
        (blockRows_bound p)
      map_add' := fun p q ↦ lp.ext (funext fun n ↦ principalBlock.map_add (p.1 n,p.2 n) (q.1 n,q.2 n))
      map_smul' := fun a p ↦ lp.ext (funext fun n ↦ principalBlock.map_smul a (p.1 n,p.2 n)) }
    ‖principalBlock‖ fun p ↦ OpMatrix.norm_boundedRow_le _ (blockRows_bound p)

variable {L T : ℝ} [Fact (0 < L)]

private def parameterMean (A : LinearJet →L[ℝ] ℝ) : C(AddCircle L,LinearJet) →L[ℝ] ℝ :=
  ChartPrimitive.mean ∘L A.compLeftContinuous ℝ (AddCircle L)

private theorem parameterMean_translate (A : LinearJet →L[ℝ] ℝ) (u : C(AddCircle L,LinearJet)) (x : ℝ) :
    parameterMean A (translateCircle x u) = parameterMean A u :=
  ChartPrimitive.mean_translateCircle (A.compLeftContinuous ℝ (AddCircle L) u) x

private def jetDelta : LinearJet →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).comp
    ((ContinuousLinearMap.snd ℝ (Fin 11 → Fin 6 → EuclideanSpace ℝ (Fin 3)) (ℝ × ℝ)).comp
      ((ContinuousLinearMap.snd ℝ StateJet BackgroundJet).comp
        (ContinuousLinearMap.fst ℝ (StateJet × BackgroundJet) RateJet)))

private def jetCore : LinearJet →L[ℝ] ℝ :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).comp
    ((ContinuousLinearMap.snd ℝ (Fin 11 → Fin 6 → EuclideanSpace ℝ (Fin 3)) (ℝ × ℝ)).comp
      ((ContinuousLinearMap.snd ℝ StateJet BackgroundJet).comp
        (ContinuousLinearMap.fst ℝ (StateJet × BackgroundJet) RateJet)))

private theorem parameterMean_actual {R 𝔞 : ℝ} (hT : 0 < T) {b : ℝ → Background}
    (hb : IsBackgroundPath L T R 𝔞 0 0 b) (δ c : ℝ) (z : graphSpace L T)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    let u := toCircle L (linearJet T δ c b (fun s t ↦ graphOf z t s) (meanOf z) t)
    parameterMean jetDelta u = δ ∧ parameterMean jetCore u = c := by
  let v := linearJetPath hT hb δ c z
  have he (s : ℝ) : linearJet T δ c b (fun s t ↦ graphOf z t s) (meanOf z) t s =
      jetModel.symm ((v : ℝ → ℝ → JetModel) s t) :=
    (linearJetPath_decode hT hb δ c z s t ht).symm
  have huv (s : ℝ) : toCircle L (linearJet T δ c b (fun s t ↦ graphOf z t s) (meanOf z) t) (s : AddCircle L) =
      linearJet T δ c b (fun s t ↦ graphOf z t s) (meanOf z) t s := by
    rw [funext he]
    exact toCircle_apply (jetModel.symm.continuous.comp (pathSpace.smooth_space v t).smooth.continuous)
      ((pathSpace.periodic v t).comp jetModel.symm) s
  constructor
  · change circleMean L (fun s ↦ jetDelta (toCircle L _ (s : AddCircle L))) = δ
    simp_rw [huv,show ∀ s, jetDelta (linearJet T δ c b (fun s t ↦ graphOf z t s) (meanOf z) t s) = δ from fun _ ↦ rfl]
    exact ChartPrimitive.mean_const _
  · change circleMean L (fun s ↦ jetCore (toCircle L _ (s : AddCircle L))) = c
    simp_rw [huv,show ∀ s, jetCore (linearJet T δ c b (fun s t ↦ graphOf z t s) (meanOf z) t s) = c from fun _ ↦ rfl]
    exact ChartPrimitive.mean_const _

/-- An equivariant bounded Fourier matrix whose diagonal, multiplied by `freqWeight^a`,
is the principal symbol of the chart system. -/
theorem principal_matrix_of_jet {a : ℝ} (ha : 2 < a) {W : Set C(AddCircle L,LinearJet)}
    {ell θ : C(AddCircle L,LinearJet) → ℝ} (he : ContDiffOn ℝ ∞ ell W)
    (hθ : ContDiffOn ℝ ∞ θ W) (hp : ∀ u ∈ W, 0 < ell u)
    (ht : ∀ x : ℝ, ∀ u ∈ W, ell (translateCircle x u) = ell u ∧ θ (translateCircle x u) = θ u) :
    ∃ B : C(AddCircle L,LinearJet) → OpMatrix ℂ³,
      ContDiffOn ℝ ∞ B W ∧
      (∀ x : ℝ, ∀ u ∈ W, OpMatrix.IsTranslate L x (B u) (B (translateCircle x u))) ∧
      (∀ u ∈ W, ∀ j k, j ≠ 0 → B u j k = 0) ∧
      ∀ {R 𝔞 : ℝ} (_hT : 0 < T) {b : ℝ → Background}
        (_hb : IsBackgroundPath L T R 𝔞 0 0 b) (δ c : ℝ) (z : graphSpace L T)
        {t : ℝ} (_ht : t ∈ Icc 0 T),
        let u := toCircle L (linearJet T δ c b (fun s t ↦ graphOf z t s) (meanOf z) t)
        u ∈ W → ∀ n, (freqWeight n^a : ℝ) • B u 0 n =
          principalBlock (principalSymbol (ell u) (θ u) δ c n,principalSymbol (ell u) (-θ u) δ c n) := by
  obtain ⟨P,hP,hPv⟩ := normalized_principal_smooth ha
  obtain ⟨diag,hdiag,hzero,_⟩ := OpMatrix.exists_diagonal (F := ℂ³)
  let X (sign : ℝ) (u : C(AddCircle L,LinearJet)) :=
    (ell u,sign * θ u,parameterMean jetDelta u,parameterMean jetCore u)
  let δj := parameterMean (L := L) jetDelta
  let cj := parameterMean (L := L) jetCore
  have hX (sign : ℝ) : ContDiffOn ℝ ∞ (X sign) W :=
    he.prodMk ((contDiffOn_const.mul hθ).prodMk (δj.contDiff.contDiffOn.prodMk cj.contDiff.contDiffOn))
  have hXt (sign x : ℝ) (u : C(AddCircle L,LinearJet)) (hu : u ∈ W) :
      X sign (translateCircle x u) = X sign u := by
    rcases ht x u hu with ⟨he,hθ⟩
    simp only [X,he,hθ,parameterMean_translate]
  let M (u : C(AddCircle L,LinearJet)) := blockRows (P (X 1 u),P (X (-1) u))
  refine ⟨fun u ↦ diag (M u), (diag.restrictScalars ℝ).contDiff.comp_contDiffOn
    (blockRows.contDiff.comp_contDiffOn ((hP.comp (hX 1) hp).prodMk (hP.comp (hX (-1)) hp))),
    ?_, fun u _ j k hj ↦ hzero (M u) j k hj,?_⟩
  · intro x u hu j k
    change diag (M (translateCircle x u)) j k = _
    dsimp only [M]
    rw [hXt 1 x u hu,hXt (-1) x u hu]
    by_cases hj : j = 0
    · simp [hj]
    · rw [hzero _ _ _ hj,smul_zero]
  · intro R 𝔞 hT b hb δ c z t ht u hu n
    have H := parameterMean_actual hT hb δ c z ht
    change parameterMean jetDelta u = δ ∧ parameterMean jetCore u = c at H
    rw [hdiag]
    change (freqWeight n^a : ℝ) • principalBlock (P (X 1 u) n,P (X (-1) u) n) = _
    rw [hPv _ (hp u hu),hPv _ (hp u hu),← map_smul]
    apply congrArg principalBlock
    have hn : freqWeight n^a ≠ 0 := (Real.rpow_pos_of_pos (freqWeight_pos n) _).ne'
    simp [X,H.1,H.2,smul_eq_mul,div_eq_mul_inv,mul_comm (freqWeight n^a),hn]

end GPFilament.LinearInverse

end
