/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.InnerFieldProfileBounds
public import GPFilament.Approximation.InnerFieldFrameBounds

/-! # The cut first correction as a family of symbols -/

@[expose] public noncomputable section

open Set Function Metric
open scoped ContDiff InnerProductSpace Matrix

namespace GPFilament.InnerField

open PhaseKernel MotionTaylor SymbolCalculus WaveResidual LeadingProfile

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

variable {Q E : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {S : Set Q} {D : Set ℝ²}

theorem linearCombination_envelope {n : ℕ} {a : Q → ℝ²} {B : ℝ} {M : ℝ² → ℝ}
    {f : Fin 2 → Q → ℝ² → E}
    (hS : UniqueDiffOn ℝ S) (hD : IsOpen D) (ha : JetBound n S a B)
    (hf : ∀ i, Envelope n S D (f i) M) :
    Envelope n S D (fun v y ↦ ∑ i, (a v i) • f i v y)
      (fun y ↦ 2*‖(ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] E →L[ℝ] E)‖*(2:ℝ)^n*B*M y) := by
  let L : ℝ →L[ℝ] E →L[ℝ] E := ContinuousLinearMap.lsmul ℝ ℝ
  have ha' (i : Fin 2) : Envelope n S D (fun v _ ↦ a v i) (fun _ ↦ B) := by
    let A : ℝ² →L[ℝ] ℝ := EuclideanSpace.proj i
    have hA : ‖A‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
        rw [one_mul]
        change ‖x i‖ ≤ ‖x‖
        exact PiLp.norm_apply_le x i
    exact parameter_envelope hS hD (jet_clm hS ha A hA)
  have he (i : Fin 2) : Envelope n S D (fun v y ↦ a v i • f i v y)
      (fun y ↦ ‖L‖*(2:ℝ)^n*B*M y) :=
    Envelope.bilinear hS hD L (ha' i) (hf i)
  apply (Envelope.sum Finset.univ hS hD (fun i _ ↦ he i)).mono
  intro y _
  rw [Fin.sum_univ_two]
  dsimp only [L]
  exact le_of_eq (by ring)

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {K : Set P}
variable {w : ℝ → ℝ}

def coreBasis (w : ℝ → ℝ) (i : Fin 2) := corePhase w (EuclideanSpace.single i 1)

def coreBasisPhase (i : Fin 2) (y : ℝ²) : ℝ :=
  (phaseCutoff y-1) * ((1/2:ℝ) * y i)

theorem coreBasisPhase_smooth (i : Fin 2) : ContDiff ℝ ∞ (coreBasisPhase i) := by
  let A : ℝ² →L[ℝ] ℝ := EuclideanSpace.proj i
  have H : ContDiff ℝ ∞ (A : ℝ² → ℝ) := A.contDiff
  exact (cutoff_smooth.sub contDiff_const).mul (contDiff_const.mul H)

theorem coreBasisPhase_zero (i : Fin 2) {y : ℝ²} (hy : 2 ≤ ‖y‖) : coreBasisPhase i y = 0 := by
  simp [coreBasisPhase,cutoff_one hy]

theorem coreBasis_eq (i : Fin 2) (y : ℝ²) :
    coreBasis w i y = (Complex.I * GLSolvability.vortex w y) * (coreBasisPhase i y : ℂ) := by
  unfold coreBasis corePhase coreBasisPhase
  rw [vortex_eq,EuclideanSpace.inner_single_left]
  simp
  ring

theorem corePhase_sum (b y : ℝ²) :
    corePhase w b y = ∑ i : Fin 2, b i • coreBasis w i y := by
  rw [Fin.sum_univ_two,coreBasis_eq,coreBasis_eq]
  unfold corePhase coreBasisPhase
  rw [vortex_eq,innerPlane]
  simp only [Complex.real_smul]
  push_cast
  ring

theorem firstCorrection_sum {R₁ : ℝ} (hw : IsVortexProfile w) (k b y : ℝ²) :
    firstCorrection hw R₁ k b y =
      (∑ i : Fin 2, k i • firstProfile hw R₁ i y) +
        ∑ i : Fin 2, b i • (-coreBasis w i y) := by
  unfold firstCorrection
  rw [corePhase_sum]
  simp [smul_neg,Finset.sum_neg_distrib,Complex.real_smul,add_comm]

theorem psi_coreBasis (hw : IsVortexProfile w) (i : Fin 2) {y : ℝ²} (hy : y ≠ 0) :
    GLSolvability.psi w (coreBasis w i) y = (coreBasisPhase i y : ℂ) := by
  rw [GLSolvability.psi,coreBasis_eq,mul_comm,mul_div_cancel_right₀ _ (mul_ne_zero
    Complex.I_ne_zero (hw.toGL.vortex_ne_zero hy))]

theorem coreBasis_envelopes (hw : IsVortexProfile w) (n : ℕ) :
    ∃ B ≥ 0, ∀ {S : Set (ℝ × P)}, UniqueDiffOn ℝ S → ∀ {R : ℝ} (i : Fin 2),
      Envelope n S (ball 0 5) (fun _ y ↦ -coreBasis w i y) (fun _ ↦ B) ∧
      Envelope n S (profileAnnulus R) (fun _ y ↦ (GLSolvability.psi w (fun z ↦ -coreBasis w i z) y).re)
        (fun y ↦ B*(scale y)⁻¹) ∧
      Envelope n S (profileAnnulus R) (fun _ y ↦ (GLSolvability.psi w (fun z ↦ -coreBasis w i z) y).im)
        (fun y ↦ B*(scale y)⁻¹) := by
  have hC (i : Fin 2) : ContDiff ℝ ∞ (fun y ↦ -coreBasis w i y) :=
    (core_slice_smooth hw (EuclideanSpace.single i 1)).neg
  have hz (i : Fin 2) (y : ℝ²) (hy : 2 ≤ ‖y‖) : -coreBasis w i y = 0 := by
    simp [coreBasis_eq,coreBasisPhase_zero i hy]
  choose B hB hb using fun i : Fin 2 ↦ compact_normal_envelope (Q := ℝ × P) n 0 (hC i)
    (by norm_num : (0:ℝ) ≤ 2) (hz i)
  choose A hA ha using fun i : Fin 2 ↦ compact_normal_envelope (Q := ℝ × P) n (-1)
    (coreBasisPhase_smooth i).neg (by norm_num : (0:ℝ) ≤ 2) (fun y hy ↦ by simp [coreBasisPhase_zero i hy])
  let C := (∑ i : Fin 2, B i) + ∑ i : Fin 2, A i
  have hC₀ : 0 ≤ C := add_nonneg (Finset.sum_nonneg fun i _ ↦ hB i) (Finset.sum_nonneg fun i _ ↦ hA i)
  have hCB (i : Fin 2) : B i ≤ C := (Finset.single_le_sum (fun j _ ↦ hB j)
    (Finset.mem_univ i)).trans (le_add_of_nonneg_right (Finset.sum_nonneg fun j _ ↦ hA j))
  have hCA (i : Fin 2) : A i ≤ C := (Finset.single_le_sum (fun j _ ↦ hA j)
    (Finset.mem_univ i)).trans (le_add_of_nonneg_left (Finset.sum_nonneg fun j _ ↦ hB j))
  refine ⟨C,hC₀,?_⟩
  intro S hS R i
  refine ⟨(hb i hS isOpen_ball).mono (by simpa using fun _ _ ↦ hCB i),?_,?_⟩
  · have H := ha i hS (profileAnnulus_open R)
    apply (H.mono (fun y _ ↦ ?_)).congr
    · intro z hz
      have hy : z.2 ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hz.2.1)
      change -coreBasisPhase i z.2 =
        (-coreBasis w i z.2 / (Complex.I * GLSolvability.vortex w z.2)).re
      rw [neg_div,show coreBasis w i z.2 / _ = _ from psi_coreBasis hw i hy]
      simp
    · rw [Real.rpow_neg_one]
      exact mul_le_mul_of_nonneg_right (hCA i) (inv_nonneg.mpr (scale_pos y).le)
  · apply ((Envelope.const (Q := ℝ × P) (m := n) (S := S) (D := profileAnnulus R) (0 : ℝ)).mono (fun y _ ↦ by
      rw [norm_zero]
      exact mul_nonneg hC₀ (inv_nonneg.mpr (scale_pos y).le))).congr
    intro z hz
    have hy : z.2 ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hz.2.1)
    change 0 = (-coreBasis w i z.2 / (Complex.I * GLSolvability.vortex w z.2)).im
    rw [neg_div,show coreBasis w i z.2 / _ = _ from psi_coreBasis hw i hy]
    simp

/-- The cut-off first profile in terms of its two planar coefficients. -/
def correctionFromFrame {Q : Type} {w : ℝ → ℝ} (hw : IsVortexProfile w) (ε R R₁ : ℝ)
    (k b : Q → ℝ²) (v : Q) (y : ℝ²) : ℂ :=
  (matchingCutoff (R/2) y : ℂ) * ((ε : ℂ) * firstCorrection hw R₁ (k v) (b v) y)

theorem correction_mul_bounds (hw : IsVortexProfile w) (n : ℕ) {A J : ℝ} (hA : 0 ≤ A)
    {χ : ℝ → ℝ² → ℝ} (hJ : 0 ≤ J)
    (hCut : ∀ {R : ℝ}, 20 ≤ R → ∀ {S : Set (ℝ × P)} {D : Set ℝ²},
      UniqueDiffOn ℝ S → IsOpen D → D ⊆ ball 0 R →
      Envelope n S D (fun _ y ↦ χ R y) (fun _ ↦ J)) :
    ∃ B ≥ 0, ∃ p : ℕ, ∀ {ε R R₁ G : ℝ} {K : Set P} {k b : ℝ × P → ℝ²},
      0 < ε → 20 ≤ R → R ≤ R₁ → Real.log R₁ ≤ G → 1 ≤ G → UniqueDiffOn ℝ K →
      JetBound n (Domain K) k A → JetBound n (Domain K) b (A*G) →
      IsFieldSymbol w n (ε*(B*G^p)) (-1) (-1) (Domain K) R (fun v y ↦ (χ R y : ℂ) * ((ε : ℂ) * firstCorrection hw R₁ (k v) (b v) y)) := by
  obtain ⟨B,hB,p,hProfile⟩ := profile_envelopes (Q := ℝ × P) hw n
  obtain ⟨D,hD,hCore⟩ := coreBasis_envelopes (P := P) hw n
  let cE (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] : ℝ :=
    2 * ‖(ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] E →L[ℝ] E)‖ * (2:ℝ)^n
  let C := (2:ℝ)^n * J * (max (cE ℂ) (cE ℝ) * A * (B+D))
  refine ⟨C,by unfold C cE; positivity,p+1,?_⟩
  intro ε R R₁ G K k b hε hR hRR₁ hlogR hG hKu hk hb
  let S := Domain K
  let V := profileAnnulus R
  have hS : UniqueDiffOn ℝ S := uniqueDiffOn_univ.prod hKu
  have hV : IsOpen V := profileAnnulus_open R
  have hG₀ : 0 ≤ G := by linarith
  let c := (max (cE ℂ) (cE ℝ) * A * (B+D))
  have hC₀ : 0 ≤ c := by unfold c cE; positivity
  have hpow : 1 ≤ G^p := one_le_pow₀ hG
  have hpow' : 1 ≤ G^(p+1) := one_le_pow₀ hG
  have hsum {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (hE : cE E ≤ max (cE ℂ) (cE ℝ)) :
      cE E*A*(B*G^p) + cE E*(A*G)*D ≤ c * G^(p+1) := by
    have hEn : 0 ≤ cE E := by unfold cE; positivity
    have hBn := mul_nonneg (mul_nonneg hEn hA) hB
    have hDn := mul_nonneg (mul_nonneg hEn hA) hD
    have h₁ : G^p ≤ G^(p+1) := by rw [pow_succ]; exact le_mul_of_one_le_right (pow_nonneg hG₀ _) hG
    have h₂ : G ≤ G^(p+1) := by rw [pow_succ]; exact le_mul_of_one_le_left hG₀ hpow
    calc
      _ = (cE E*A*B)*G^p + (cE E*A*D)*G := by ring
      _ ≤ (cE E*A*B)*G^(p+1) + (cE E*A*D)*G^(p+1) :=
        add_le_add (mul_le_mul_of_nonneg_left h₁ hBn) (mul_le_mul_of_nonneg_left h₂ hDn)
      _ = (cE E*A*(B+D))*G^(p+1) := by ring
      _ ≤ _ := by unfold c; gcongr
  let Ξ (v : ℝ × P) (y : ℝ²) := (χ R y : ℂ) * ((ε : ℂ) * firstCorrection hw R₁ (k v) (b v) y)
  have cut {U : Set ℝ²} (hU : IsOpen U) (hUR : U ⊆ ball 0 R) :=
    hCut hR hS hU hUR
  have hcore :=
    (linearCombination_envelope hS isOpen_ball hk
      (fun i ↦ (hProfile hR hRR₁ hG hlogR hS i).1)).add hS isOpen_ball
      (linearCombination_envelope hS isOpen_ball hb (fun i ↦ (hCore hS (R := R) i).1))
  have hcore' : Envelope n S (ball 0 5) (fun v y ↦ firstCorrection hw R₁ (k v) (b v) y)
      (fun _ ↦ c*G^(p+1)) :=
    (hcore.mono (fun _ _ ↦ (by
      have h := hsum (E := ℂ) (le_max_left _ _)
      have H : cE ℂ*A*B ≤ cE ℂ*A*(B*G^p) :=
        mul_le_mul_of_nonneg_left (le_mul_of_one_le_right hB hpow) (by unfold cE; positivity)
      dsimp only [cE] at h H
      exact (add_le_add_left H _).trans h))).congr
        (fun z _ ↦ (firstCorrection_sum hw (k z.1) (b z.1) z.2).symm)
  have hc := (cut isOpen_ball (ball_subset_ball (show (5:ℝ) ≤ R by linarith))).ofReal hS isOpen_ball
  have Hc := ((hc.mul hS isOpen_ball hcore').scalar hS isOpen_ball (ε : ℂ)).congr (g := Ξ)
    (fun z _ ↦ by
      change ((ε : ℂ) * ((χ R z.2 : ℂ) * firstCorrection hw R₁ (k z.1) (b z.1) z.2)) =
        (χ R z.2 : ℂ) * ((ε : ℂ) * firstCorrection hw R₁ (k z.1) (b z.1) z.2)
      ring)
  have hc₀ : IsSymbol n (ε*(C*G^(p+1))) 0 S (ball 0 5) Ξ := by
    apply Envelope.toSymbol (Hc.mono (fun _ _ ↦ ?_))
    rw [Complex.norm_real,Real.norm_of_nonneg hε.le,Real.rpow_zero,mul_one]
    dsimp only [C,c]
    exact le_of_eq (by ring)
  have hc' := cut hV (fun y hy ↦ mem_ball_zero_iff.mpr hy.2)
  let π (j : Fin 2) : ℂ →L[ℝ] ℝ := if j = 0 then Complex.reCLM else Complex.imCLM
  have htail (j : Fin 2) :
      Envelope n S V (fun v y ↦ π j (GLSolvability.psi w (Ξ v) y))
        (fun y ↦ (ε*(C*G^(p+1)))*(scale y)⁻¹) := by
    have hp (i : Fin 2) : Envelope n S V (fun _ y ↦ π j (GLSolvability.psi w (firstProfile hw R₁ i) y))
        (fun y ↦ (B*G^p)*(scale y)⁻¹) := by
      fin_cases j
      · exact (hProfile hR hRR₁ hG hlogR hS i).2.1
      · exact (hProfile hR hRR₁ hG hlogR hS i).2.2
    have hd (i : Fin 2) : Envelope n S V (fun _ y ↦ π j (GLSolvability.psi w (fun z ↦ -coreBasis w i z) y))
        (fun y ↦ D*(scale y)⁻¹) := by
      fin_cases j
      · exact (hCore hS (R := R) i).2.1
      · exact (hCore hS (R := R) i).2.2
    have H := (linearCombination_envelope hS hV hk hp).add hS hV (linearCombination_envelope hS hV hb hd)
    have H' : Envelope n S V (fun v y ↦ π j (GLSolvability.psi w (firstCorrection hw R₁ (k v) (b v)) y))
        (fun y ↦ (c*G^(p+1))*(scale y)⁻¹) := by
      apply (H.mono (fun y _ ↦ ?_)).congr
      · intro z hz
        change (∑ i, k z.1 i • π j (GLSolvability.psi w (firstProfile hw R₁ i) z.2)) +
          (∑ i, b z.1 i • π j (GLSolvability.psi w (fun z ↦ -coreBasis w i z) z.2)) =
          π j (GLSolvability.psi w (firstCorrection hw R₁ (k z.1) (b z.1)) z.2)
        rw [GLSolvability.psi,firstCorrection_sum,add_div,Finset.sum_div,Finset.sum_div,map_add,map_sum,map_sum]
        have smul_div' (a : ℝ) (z w : ℂ) : (a • z) / w = a • (z/w) := by
          simp only [Complex.real_smul,mul_div_assoc]
        simp only [GLSolvability.psi,smul_div',map_smul]
      · have hb := mul_le_mul_of_nonneg_right (hsum (E := ℝ) (le_max_right _ _)) (inv_nonneg.mpr (scale_pos y).le)
        convert hb using 1
        dsimp only [cE]
        ring
    have H'' := Envelope.bilinear hS hV (ContinuousLinearMap.mul ℝ ℝ) hc' H'
    have hL : ‖ContinuousLinearMap.mul ℝ ℝ‖ ≤ 1 := ContinuousLinearMap.opNorm_mul_le ℝ ℝ
    let A₀ : ℝ →L[ℝ] ℝ := ε • ContinuousLinearMap.id ℝ ℝ
    have hN : ‖A₀‖ ≤ ε := by
      rw [show A₀ = ε • ContinuousLinearMap.id ℝ ℝ from rfl,norm_smul,Real.norm_of_nonneg hε.le]
      exact mul_le_of_le_one_right hε.le ContinuousLinearMap.norm_id_le
    refine ((H''.linear hS hV A₀).mono (fun y _ ↦ ?_)).congr ?_
    · have hY : 0 ≤ (c*G^(p+1))*(scale y)⁻¹ := by positivity [scale_pos y]
      calc
        _ ≤ ε * (1*(2:ℝ)^n*J*((c*G^(p+1))*(scale y)⁻¹)) :=
          mul_le_mul hN
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hL (by positivity)) hJ) hY)
            (by positivity) hε.le
        _ = _ := by unfold C c; ring
    · intro z hz
      change ε * (χ R z.2 * π j (GLSolvability.psi w (firstCorrection hw R₁ (k z.1) (b z.1)) z.2)) =
        π j (GLSolvability.psi w (Ξ z.1) z.2)
      unfold GLSolvability.psi Ξ
      rw [mul_div_assoc,mul_div_assoc,← Complex.real_smul,← Complex.real_smul,map_smul,map_smul]
      ring
  refine ⟨hc₀,?_,?_⟩
  · have H := htail 0
    exact (H.mono (fun y _ ↦ le_of_eq (by rw [Real.rpow_neg_one]))).toSymbol
  · have H := htail 1
    exact (H.mono (fun y _ ↦ le_of_eq (by rw [Real.rpow_neg_one]))).toSymbol

theorem correction_from_frame_bounds (hw : IsVortexProfile w) (n : ℕ) {A : ℝ} (hA : 0 ≤ A) :
    ∃ B ≥ 0, ∃ p : ℕ, ∀ {ε R R₁ G : ℝ} {K : Set P} {k b : ℝ × P → ℝ²},
      0 < ε → 20 ≤ R → R ≤ R₁ → Real.log R₁ ≤ G → 1 ≤ G → UniqueDiffOn ℝ K →
      JetBound n (Domain K) k A → JetBound n (Domain K) b (A*G) →
      IsFieldSymbol w n (ε*(B*G^p)) (-1) (-1) (Domain K) R (correctionFromFrame hw ε R R₁ k b) := by
  obtain ⟨J,hJ,hCut⟩ := matching_envelope (Q := ℝ × P) n
  exact correction_mul_bounds hw n hA hJ hCut

theorem uncut_correction_from_frame_bounds (hw : IsVortexProfile w) (n : ℕ) {A : ℝ} (hA : 0 ≤ A) :
    ∃ B ≥ 0, ∃ p : ℕ, ∀ {ε R R₁ G : ℝ} {K : Set P} {k b : ℝ × P → ℝ²},
      0 < ε → 20 ≤ R → R ≤ R₁ → Real.log R₁ ≤ G → 1 ≤ G → UniqueDiffOn ℝ K →
      JetBound n (Domain K) k A → JetBound n (Domain K) b (A*G) →
      IsFieldSymbol w n (ε*(B*G^p)) (-1) (-1) (Domain K) R
        (fun v y ↦ (ε : ℂ) * firstCorrection hw R₁ (k v) (b v) y) := by
  obtain ⟨B,hB,p,h⟩ := correction_mul_bounds (P := P) hw n hA (χ := fun _ _ ↦ 1) zero_le_one
    (by intro R hR S D hS hD hSub; simpa using
      (Envelope.const (Q := ℝ × P) (m := n) (S := S) (D := D) (1:ℝ)))
  refine ⟨B,hB,p,?_⟩
  intro ε R R₁ G K k b hε hR hRR₁ hlog hG hK hk hb
  simpa only [Complex.ofReal_one,one_mul] using h hε hR hRR₁ hlog hG hK hk hb

theorem correction_bound (hw : IsVortexProfile w) (n : ℕ) {L m : ℝ} [Fact (0 < L)]
    (hm : 0 < m) (M : ℕ → ℝ) :
    ∃ B ≥ 0, ∃ p : ℕ, ∀ {ε R R₁ G : ℝ} {K : Set P} {lam : P → ℝ} {γ e₁ e₂ : ℝ → P → ℝ³},
      0 < ε → 20 ≤ R → R ≤ R₁ → ε*R₁ ≤ 1 → 1 ≤ G → |Real.log ε| ≤ G →
      Convex ℝ K → UniqueDiffOn ℝ K → IsTubeFamily L (n+4) M m K lam γ e₁ e₂ →
      IsFieldSymbol w n (ε*(B*G^p)) (-1) (-1) (Domain K) R
        (cutProfile R (innerCorrection hw L ε R₁ lam γ e₁ e₂)) := by
  obtain ⟨A,hA,hFrame⟩ := frame_bounds (P := P) (L := L) hm n M
  obtain ⟨B,hB,p,hC⟩ := correction_from_frame_bounds (P := P) hw n hA
  refine ⟨B,hB,p,?_⟩
  intro ε R R₁ G K lam γ e₁ e₂ hε hR hRR₁ hεR₁ hG hlog hK hKu hTube
  have hlogR : Real.log R₁ ≤ G := by
    have H := Real.log_nonpos (mul_nonneg hε.le (by linarith : 0 ≤ R₁)) hεR₁
    rw [Real.log_mul hε.ne' (by linarith : R₁ ≠ 0)] at H
    linarith [neg_le_abs (Real.log ε)]
  obtain ⟨hk,hb⟩ := hFrame hK hKu hTube hε hG hlog
  exact hC hε hR hRR₁ hlogR hG hKu hk hb

end GPFilament.InnerField
