/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.InnerResidualCutoffWeights
public import GPFilament.Approximation.WaveResidualVortex

/-! # The cut-off commutator in phase and amplitude variables -/

@[expose] public noncomputable section

open Set Metric Function Filter
open scoped ContDiff Laplacian Topology

namespace GPFilament.InnerField

open WaveResidual SymbolCalculus ProfileUpdate

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

def cutoffCommutator (R : ℝ) (f : ℝ² → ℂ) (y : ℝ²) : ℂ :=
  let χ (z : ℝ²) := (matchingCutoff (R/2) z : ℂ)
  (Δ χ) y * f y +
    2 * ∑ j : Fin 2, fderiv ℝ χ y (EuclideanSpace.single j 1) * fderiv ℝ f y (EuclideanSpace.single j 1)

theorem cutoffCommutator_psi {w : ℝ → ℝ} (hw : IsVortexProfile w) {R : ℝ}
    {f : ℝ² → ℂ} {y : ℝ²} (hy : y ≠ 0) (hf : ContDiffAt ℝ ∞ f y) :
    let χ (z : ℝ²) := (matchingCutoff (R/2) z : ℂ)
    let ψ := GLSolvability.psi w f
    GLSolvability.psi w (cutoffCommutator R f) y =
      (Δ χ) y * ψ y + 2 * ∑ j : Fin 2, fderiv ℝ χ y (EuclideanSpace.single j 1) *
        (fderiv ℝ ψ y (EuclideanSpace.single j 1) + vortexLogDerivative w j y * ψ y) := by
  dsimp only
  let W := GLSolvability.vortex w
  let ψ := GLSolvability.psi w f
  let χ (z : ℝ²) := (matchingCutoff (R/2) z : ℂ)
  have hW : W y ≠ 0 := hw.toGL.vortex_ne_zero hy
  have hIW : Complex.I * W y ≠ 0 := mul_ne_zero Complex.I_ne_zero hW
  have hWs : ContDiffAt ℝ ∞ W y := hw.toGL.contDiff_vortex.contDiffAt
  have hi : ContDiffAt ℝ ∞ (fun z ↦ Complex.I * W z) y := contDiffAt_const.mul hWs
  have hψ : ContDiffAt ℝ ∞ ψ y := by
    change ContDiffAt ℝ ∞ (fun z ↦ f z / (Complex.I * W z)) y
    simp only [div_eq_mul_inv]
    exact hf.mul (hi.inv hIW)
  have he : f =ᶠ[𝓝 y] fun z ↦ (Complex.I*W z)*ψ z := by
    filter_upwards [isOpen_ne.mem_nhds hy] with z hz
    change f z = (Complex.I * W z) * (f z / (Complex.I * W z))
    rw [mul_comm (Complex.I * W z), div_mul_cancel₀ _ (mul_ne_zero Complex.I_ne_zero (hw.toGL.vortex_ne_zero hz))]
  have hfd (j : Fin 2) : fderiv ℝ f y (EuclideanSpace.single j 1) / (Complex.I*W y) =
      fderiv ℝ ψ y (EuclideanSpace.single j 1) + vortexLogDerivative w j y * ψ y := by
    rw [he.fderiv_eq, fderiv_fun_mul (hi.differentiableAt (by simp)) (hψ.differentiableAt (by simp))]
    simp only [add_apply]
    have hIW' : fderiv ℝ (fun z ↦ Complex.I * W z) y =
        Complex.I • fderiv ℝ W y := fderiv_const_mul (hWs.differentiableAt (by simp)) _
    rw [hIW']
    simp only [FunLike.coe_smul,Pi.smul_apply,smul_eq_mul,vortexLogDerivative]
    change _ = _ + fderiv ℝ W y (EuclideanSpace.single j 1) / W y * ψ y
    field_simp [hW,Complex.I_ne_zero]
  change cutoffCommutator R f y / (Complex.I*W y) = _
  unfold cutoffCommutator
  rw [add_div,mul_div_assoc,mul_div_assoc,Finset.sum_div]
  simp_rw [mul_div_assoc,hfd]
  rfl

theorem cutoffCommutator_zero {R : ℝ} (hR : 0 < R) {f : ℝ² → ℂ} {y : ℝ²}
    (hy : ‖y‖ < 7/16*R) : cutoffCommutator R f y = 0 := by
  let χ (z : ℝ²) := (matchingCutoff (R/2) z : ℂ)
  have hU : IsOpen {z : ℝ² | ‖z‖ < 7/16*R} := isOpen_lt continuous_norm continuous_const
  have H : χ =ᶠ[𝓝 y] fun _ ↦ 1 := by
    filter_upwards [hU.mem_nhds hy] with z hz
    have hz' : ‖z‖ ≤ 7/8*(R/2) := by linarith [show ‖z‖ < 7/16*R from hz]
    simp [χ,Matching.cutoff_one (show 0 < R/2 by positivity) hz']
  have hLap : (Δ χ) y = 0 := by
    have H' := (H.iteratedFDeriv ℝ 2).eq_of_nhds
    rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
    dsimp only
    rw [H']
    exact congrFun (InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis
      (f := fun _ : ℝ² ↦ (1:ℂ))).symm y |>.trans (by simp)
  have hDer : fderiv ℝ χ y = 0 := by
    rw [H.fderiv_eq]
    simp
  change (Δ χ) y * f y +
    2 * ∑ j : Fin 2, fderiv ℝ χ y (EuclideanSpace.single j 1) * fderiv ℝ f y (EuclideanSpace.single j 1) = 0
  rw [hLap,hDer]
  simp

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

theorem cutoffCommutator_symbol {w : ℝ → ℝ} (hw : IsVortexProfile w) (n : ℕ) :
    ∃ B ≥ 0, ∀ {R ε G A : ℝ} {K : Set P} {V : Set ℝ²} {f : Family P},
      20 ≤ R → 0 < ε → 1 ≤ G → 1 ≤ G*ε*R → 0 ≤ A →
      UniqueDiffOn ℝ K → IsOpen V → V ⊆ ball 0 R → (∀ y ∈ V, 3 < ‖y‖) →
      (∀ v ∈ uSet K, ∀ y ∈ V, ContDiffAt ℝ ∞ (f v) y) →
      IsSymbol (n+1) (ε*A) (-1) (uSet K) V (fun v ↦ GLSolvability.psi w (f v)) →
      IsSymbol n (B*A*ε^2*G) (-2) (uSet K) V
        (fun v ↦ GLSolvability.psi w (cutoffCommutator R (f v))) := by
  obtain ⟨C,hC,hcut⟩ := matching_envelope (Q := ℝ × P) (n+2)
  obtain ⟨J,hJ,hlog⟩ := vortex_log_jets (Q := ℝ × P) hw n
  let c := (2:ℝ)^n*C
  let b := 2*c+4*c*(1+(2:ℝ)^n*J)
  have hc : 0 ≤ c := by unfold c; positivity
  have hb : 0 ≤ b := by unfold b; positivity
  refine ⟨4*b,by positivity,?_⟩
  intro R ε G A K V f hR hε hG hAnn hA hK hV hSub hV' hf hpsi
  let S := uSet K
  let Ψ : Family P := fun v ↦ GLSolvability.psi w (f v)
  let χ : Family P := fun _ y ↦ (matchingCutoff (R/2) y : ℂ)
  have hS : UniqueDiffOn ℝ S := uniqueDiffOn_univ.prod hK
  have hzero : ‖(0:P)‖ ≤ 1 := by simp
  have hs : IsSymbol (n+2) C 0 S V χ := by
    apply Envelope.toSymbol
    rw [show (fun y : ℝ² ↦ C * scale y ^ (0:ℝ)) = fun _ ↦ C by funext y; simp]
    exact (hcut hR hS hV hSub).ofReal hS hV
  let N (j : Fin 2) (g : Family P) := D K (0:P) (.normal j) g
  have hχ (j : Fin 2) : IsSymbol (n+1) C (-1) S V (N j χ) := by
    simpa only [Direction.normalCount,Nat.cast_one,zero_sub] using
      (directional_symbol hK hV hC hzero hs (.normal j))
  have hχχ (j : Fin 2) : IsSymbol n C (-2) S V (N j (N j χ)) := by
    simpa only [Direction.normalCount,Nat.cast_one,show (-1:ℝ)-1 = -2 by norm_num] using
      (directional_symbol hK hV hC hzero (hχ j) (.normal j))
  have hΨ (j : Fin 2) : IsSymbol n (ε*A) (-2) S V (N j Ψ) := by
    simpa only [Direction.normalCount,Nat.cast_one,show (-1:ℝ)-1 = -2 by norm_num] using
      (directional_symbol hK hV (mul_nonneg hε.le hA) hzero hpsi (.normal j))
  have hΨ' := hpsi.mono (Nat.le_succ n) le_rfl
  have hTotal : IsSymbol n (ε*(b*A)) (-3) S V
      (fun v ↦ GLSolvability.psi w (cutoffCommutator R (f v))) := by
    have H₁ := Envelope.sum Finset.univ hS hV (fun (j : Fin 2) _ ↦
      (Envelope.ofSymbol (hχχ j)).mul hS hV (Envelope.ofSymbol hΨ'))
    have H₂ := Envelope.sum Finset.univ hS hV (fun (j : Fin 2) _ ↦
      (Envelope.ofSymbol ((hχ j).mono (Nat.le_succ n) le_rfl)).mul hS hV
        ((Envelope.ofSymbol (hΨ j)).add hS hV
          ((Envelope.ofSymbol (hlog hS hV hV' j).1).mul hS hV (Envelope.ofSymbol hΨ'))))
    refine Envelope.toSymbol (((H₁.add hS hV (H₂.scalar hS hV 2)).congr ?_).mono ?_)
    · intro z hz
      have hy : z.2 ≠ 0 := norm_pos_iff.mp ((by norm_num : (0:ℝ)<3).trans (hV' _ hz.2))
      simp only [uncurry]
      rw [cutoffCommutator_psi hw hy (hf _ hz.1 _ hz.2),laplacian_eq_normal hV hs.smooth hz.1 hz.2,
        Finset.sum_mul]
      rfl
    · intro y hy
      simp only [Finset.sum_const,Finset.card_fin,nsmul_eq_mul,Complex.norm_ofNat]
      unfold b c
      rw [show (-3:ℝ) = -2 + -1 by norm_num,Real.rpow_add (scale_pos y)]
      rw [show (-2:ℝ) = -1 + -1 by norm_num,Real.rpow_add (scale_pos y)]
      ring_nf
      rfl
  have H := matching_trade hV hε (show 0 < R by linarith) hG hAnn (mul_nonneg hb hA)
    (show IsSymbol n (ε*(b*A)) ((-2:ℝ)-1) S V _ from by simpa only [show (-2:ℝ)-1 = -3 by norm_num] using hTotal)
    (by intro v hv y hy hyr
        change cutoffCommutator R (f v) y / (Complex.I * GLSolvability.vortex w y) = 0
        rw [cutoffCommutator_zero (show 0 < R by linarith) hyr,zero_div])
  exact H.mono le_rfl (by ring_nf; rfl)

end GPFilament.InnerField
