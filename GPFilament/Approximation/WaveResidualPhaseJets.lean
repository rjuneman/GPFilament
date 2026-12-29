/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.WaveResidualMaterial
public import GPFilament.Approximation.WaveResidualEnvelope

@[expose] public noncomputable section

open Set Metric Function
open scoped ContDiff InnerProductSpace Matrix Topology Laplacian

namespace GPFilament.WaveResidual

open PhaseKernel ProfileUpdate SymbolCalculus

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

variable {P E : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

def pulled (ε : ℝ) (γ e₁ e₂ : ℝ → P → ℝ³) (f : ℝ³ → P → E) (v : ℝ × P) (y : ℝ²) : E :=
  f (tubePoint (γ · v.2) (e₁ · v.2) (e₂ · v.2) v.1 (ε • y)) v.2

def trace (f : ℝ × P → ℝ² → E) (v : ℝ × P) (_ : ℝ²) : E := f v 0

theorem frozen_symbol {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    {K : Set Q} {D : Set ℝ²} {n : ℕ} {B : ℝ} {f : Q → E}
    (hK : UniqueDiffOn ℝ K) (hD : IsOpen D) (hf : JetBound n K f B) :
    IsSymbol n B 0 K D (fun v _ ↦ f v) := by
  let A := ContinuousLinearMap.fst ℝ Q ℝ²
  refine ⟨hf.smooth.comp A.contDiff.contDiffOn (fun _ hz ↦ hz.1),fun v hv y hy i hi ↦ ?_⟩
  have H := hf.affine A.toContinuousAffineMap hK (domain_uniqueDiff hK hD y)
    (fun z hz ↦ hz.1) (ContinuousLinearMap.norm_fst_le _ _ _)
  change ‖iteratedFDerivWithin ℝ i (f ∘ A.toContinuousAffineMap) (domain K D y) (v,0)‖ ≤ B*scale y^0
  rw [Real.rpow_zero,mul_one]
  exact H.bound i hi (v,0) (center_mem hv hy)

def normalEvaluation (i : Fin 2) (γ e₁ e₂ : ℝ → P → ℝ³)
    (ε : ℝ) (K : Set P) (f : ℝ³ → P → E) (v : ℝ × P) (y : ℝ²) : E :=
  ε • spatialMap f K (tubePoint (γ · v.2) (e₁ · v.2) (e₂ · v.2) v.1 (ε • y)) v.2
    (![e₁ v.1 v.2,e₂ v.1 v.2] i)

theorem normalEvaluation_eq {F : ℝ³ → P → E} {K : Set P} {γ e₁ e₂ : ℝ → P → ℝ³}
    (hF : ContDiffOn ℝ ∞ (uncurry F) (univ ×ˢ K)) {v : ℝ × P} (hv : v.2 ∈ K) (ε : ℝ)
    (y : ℝ²) (i : Fin 2) :
    fderiv ℝ (pulled ε γ e₁ e₂ F v) y (EuclideanSpace.single i 1) =
      normalEvaluation i γ e₁ e₂ ε K F v y := by
  let N : ℝ² →L[ℝ] ℝ³ :=
    ε • ((EuclideanSpace.proj 0).smulRight (e₁ v.1 v.2) + (EuclideanSpace.proj 1).smulRight (e₂ v.1 v.2))
  have hN (z : ℝ²) : γ v.1 v.2 + N z = tubePoint (γ · v.2) (e₁ · v.2) (e₂ · v.2) v.1 (ε • z) := by
    change γ v.1 v.2 + ε • (z 0 • e₁ v.1 v.2 + z 1 • e₂ v.1 v.2) = _
    simp only [tubePoint,PiLp.smul_apply,smul_smul,smul_add]
    abel
  have hs : ContDiff ℝ ∞ (F · v.2) := by
    rw [← contDiffOn_univ]
    exact hF.comp (contDiff_id.prodMk contDiff_const).contDiffOn (fun _ _ ↦ ⟨mem_univ _,hv⟩)
  have HD := ((hs.differentiable (by simp) (γ v.1 v.2 + N y)).hasFDerivAt.comp y
    (N.hasFDerivAt.const_add (γ v.1 v.2))).fderiv
  have He : pulled ε γ e₁ e₂ F v = fun z ↦ F (γ v.1 v.2 + N z) v.2 :=
    funext fun z ↦ congrArg (F · v.2) (hN z).symm
  have HD' : fderiv ℝ (fun z ↦ F (γ v.1 v.2 + N z) v.2) y =
      (fderiv ℝ (F · v.2) (γ v.1 v.2 + N y)).comp N := HD
  rw [He,HD',normalEvaluation,spatialMap_eq hF hv,← hN]
  change fderiv ℝ (F · v.2) (γ v.1 v.2+N y) (N (EuclideanSpace.single i 1)) = _
  have HE : N (EuclideanSpace.single i 1) = ε • ![e₁ v.1 v.2,e₂ v.1 v.2] i := by
    change ε • ((EuclideanSpace.single i (1:ℝ) : ℝ²) 0 • e₁ v.1 v.2 +
      (EuclideanSpace.single i (1:ℝ) : ℝ²) 1 • e₂ v.1 v.2) = _
    fin_cases i <;> simp
  rw [HE,map_smul]

theorem phase_pullback_jets {L m : ℝ} (hL : 0 < L) (hm : 0 < m) (M : ℕ → ℝ) (n : ℕ) :
    ∃ C ≥ 0, ∀ {ε d R A : ℝ} {K : Set P} {lam : P → ℝ}
      {γ e₁ e₂ : ℝ → P → ℝ³} {f : ℝ³ → P → ℝ},
      Convex ℝ K → UniqueDiffOn ℝ K → d ≤ 1 → 0 < ε → ε ≤ 1 → ε*R ≤ d →
      0 ≤ A → IsTubeFamily L (n+3) M m K lam γ e₁ e₂ →
      ContDiffOn ℝ ∞ (uncurry f) (univ ×ˢ K) →
      (∀ j ≤ n+2, ∀ v ∈ uSet K, ∀ y ∈ ball (0:ℝ²) R,
        ‖iteratedFDerivWithin ℝ j (uncurry f) (univ ×ˢ K)
          (tubePoint (γ · v.2) (e₁ · v.2) (e₂ · v.2) v.1 (ε • y),v.2)‖ ≤ A) →
      let f' := pulled ε γ e₁ e₂ f
      IsSymbol n (C*A) 0 (uSet K) (ball 0 R) f' ∧
      IsSymbol n (C*ε*A) 1 (uSet K) (ball 0 R) (fun v y ↦ f' v y-f' v 0) ∧
      ∀ i : Fin 2, let F := normalEvaluation i γ e₁ e₂ ε K f
        IsSymbol n (C*ε*A) 0 (uSet K) (ball 0 R) F ∧
        IsSymbol n (C*ε^2*A) 1 (uSet K) (ball 0 R) (fun v y ↦ F v y-F v 0) := by
  obtain ⟨C,h⟩ := pullback_symbol (P := P) (E := ℝ) hL hm M n
  obtain ⟨C',h'⟩ := pullback_symbol (P := P) (E := ℝ³ →L[ℝ] ℝ) hL hm M n
  obtain ⟨J,hJ,hFrame⟩ := boundedFamily_jetBound (H := P) (E := ℝ³) (n+3) M
  let L := ContinuousLinearMap.id ℝ (ℝ³ →L[ℝ] ℝ)
  let B := max C 0 + ‖L‖ * 2^n * J * max C' 0
  have hB : 0 ≤ B := by dsimp [B]; positivity
  refine ⟨B,hB,?_⟩
  intro ε d R A K lam γ e₁ e₂ f hK hKu hd hε hε₁ hdR hA hf hs hx
  let U := uSet K
  let V := ball (0:ℝ²) R
  have hU : UniqueDiffOn ℝ U := uniqueDiffOn_univ.prod hKu
  have hBC : C ≤ B := (le_max_left _ _).trans (le_add_of_nonneg_right (by positivity))
  have hp (j : ℕ) (hj : j ≤ n+2) (s : ℝ) (v : P) (hv : v ∈ K) (z : ℝ²) (hz : ‖z‖ < ε*R) :
      ‖iteratedFDerivWithin ℝ j (uncurry f) (univ ×ˢ K)
        (tubePoint (γ · v) (e₁ · v) (e₂ · v) s z,v)‖ ≤ A := by
    have hy : ε⁻¹ • z ∈ ball (0:ℝ²) R := by
      rw [mem_ball_zero_iff,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hε.le),← div_eq_inv_mul]
      exact (div_lt_iff₀ hε).mpr (by simpa only [mul_comm] using hz)
    have H := hx j hj (s,v) ⟨mem_univ _,hv⟩ (ε⁻¹ • z) hy
    simpa [smul_smul,hε.ne'] using H
  obtain ⟨hf₀,hf₁⟩ := h (d := ε*R) hK hKu (hdR.trans hd) hε hε₁ le_rfl hf hs
    (fun j hj ↦ hp j (by omega))
  obtain ⟨hg₀,hg₁⟩ := h' (d := ε*R) hK hKu (hdR.trans hd) hε hε₁ le_rfl hf (spatialMap_smooth hKu hs)
    (fun j hj s v hv z hz ↦ (spatialMap_jet hKu hs hv _ j).trans (hp (j+1) (by omega) s v hv z hz))
  have hg₀' : IsSymbol n (max C' 0*A) 0 U V (pulled ε γ e₁ e₂ (spatialMap f K)) :=
    hg₀.mono le_rfl (mul_le_mul_of_nonneg_right (le_max_left _ _) hA)
  have hg₁' : IsSymbol n (max C' 0*ε*A) 1 U V
      (fun v y ↦ pulled ε γ e₁ e₂ (spatialMap f K) v y - spatialMap f K (γ v.1 v.2) v.2) :=
    hg₁.mono le_rfl (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hε.le) hA)
  dsimp only
  refine ⟨hf₀.mono le_rfl (mul_le_mul_of_nonneg_right hBC hA),?_ ,?_⟩
  · have H : IsSymbol n (C*ε*A) 1 U V (fun v y ↦ pulled ε γ e₁ e₂ f v y-pulled ε γ e₁ e₂ f v 0) := by
      convert hf₁ using 1
      funext v y
      simp [pulled,tubePoint]
    exact H.mono le_rfl (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hBC hε.le) hA)
  · intro i
    let e (v : ℝ × P) := ![e₁ v.1 v.2,e₂ v.1 v.2] i
    have he : JetBound (n+3) U e J := by
      fin_cases i
      · exact hFrame hf.fst
      · exact hFrame hf.snd
    have he' : IsSymbol n J 0 U V (fun v _ ↦ e v) := frozen_symbol hU isOpen_ball (he.of_le_order (by omega))
    -- The bilinear estimate has explicit norm factor.
    have hProd {a q : ℝ} {g : (ℝ × P) → ℝ² → (ℝ³ →L[ℝ] ℝ)}
        (hg : IsSymbol n a q U V g) :
        Envelope n U V (fun v y ↦ ε • L (g v y) (e v))
          (fun y ↦ ε*(‖L‖*2^n*J*a)*scale y^q) := by
      let S : ℝ →L[ℝ] ℝ := ε • ContinuousLinearMap.id ℝ ℝ
      have hS : ‖S‖ = ε := by
        dsimp [S]
        rw [norm_smul,ContinuousLinearMap.norm_id,mul_one,Real.norm_of_nonneg hε.le]
      have H := (Envelope.bilinear hU isOpen_ball L (Envelope.ofSymbol hg) (Envelope.ofSymbol he')).linear hU isOpen_ball S
      refine H.mono (fun y hy ↦ ?_)
      rw [hS,Real.rpow_zero,mul_one]
      ring_nf
      exact le_rfl
    have F₀ := hProd hg₀'
    have F₁ := hProd hg₁'
    have HB : ‖L‖*2^n*J*max C' 0 ≤ B := le_add_of_nonneg_left (le_max_right _ _)
    have H₀ : IsSymbol n (B*ε*A) 0 U V (normalEvaluation i γ e₁ e₂ ε K f) := by
      apply Envelope.toSymbol
      refine F₀.mono (fun y hy ↦ ?_)
      rw [show ε*(‖L‖*2^n*J*(max C' 0*A)) = (‖L‖*2^n*J*max C' 0)*ε*A by ring]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right HB hε.le) hA) (Real.rpow_nonneg (scale_pos y).le _)
    refine ⟨H₀,Envelope.toSymbol (?_)⟩
    refine (F₁.congr (fun z hz ↦ ?_)).mono (fun y hy ↦ ?_)
    · change ε • L (pulled ε γ e₁ e₂ (spatialMap f K) z.1 z.2 -
        spatialMap f K (γ z.1.1 z.1.2) z.1.2) (e z.1) = _
      simp only [map_sub]
      simp [uncurry,normalEvaluation,pulled,tubePoint,L,e,mul_sub]
    · rw [show ε*(‖L‖*2^n*J*(max C' 0*ε*A)) = (‖L‖*2^n*J*max C' 0)*ε^2*A by ring]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right HB (sq_nonneg _)) hA) (Real.rpow_nonneg (scale_pos y).le _)

end GPFilament.WaveResidual
