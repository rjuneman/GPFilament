/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.StageResidualFamilyJets
public import GPFilament.Approximation.StageResidualNorm

/-! # Conversion of joint compressed bounds to mixed physical Sobolev norms -/

@[expose] public noncomputable section

open Set Function MeasureTheory ContinuousLinearMap
open scoped ContDiff

namespace GPFilament.StageResidualFamily

open StageResidual StageRegular PhaseKernel

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "slab" T => Set.prod (Set.univ : Set ℝ³) (Set.Icc (0 : ℝ) T)

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- The parameter remains fixed in the space-time dilation. -/
def compress (ε c : ℝ) (F : P → ℝ³ → ℝ → ℂ) (p : P) (x : ℝ³) (t : ℝ) : ℂ :=
  F p (ε • x) (c*t)

theorem smooth_compress {V : Set P} {ε c T : ℝ} (hc : 0 < c)
    {F : P → ℝ³ → ℝ → ℂ} (hF : Smooth V (c*T) F) : Smooth V T (compress ε c F) := by
  let A (x : P × ℝ³ × ℝ) := (x.1,ε • x.2.1,c*x.2.2)
  have hA : ContDiff ℝ ∞ A := by unfold A; fun_prop
  exact ContDiffOn.comp hF hA.contDiffOn
    (fun q hq ↦ ⟨hq.1,mem_univ _,FarResidual.mul_mem hc hq.2.2⟩)

theorem timeSlice_smooth {V : Set P} {T : ℝ} {F : P → ℝ³ → ℝ → ℂ}
    (hV : UniqueDiffOn ℝ V) (hT : 0 < T) (hF : Smooth V T F)
    {p : P} (hp : p ∈ V) {t : ℝ} (ht : t ∈ Icc 0 T) (j : ℕ) :
    ContDiff ℝ ∞ (fun x ↦ timeJet T j F p x t) := by
  apply contDiffOn_univ.mp
  have hs := (hF.timeJet hV hT j).slice hp
  exact hs.comp (f := fun x : ℝ³ ↦ (x,t))
    (contDiff_id.prodMk contDiff_const).contDiffOn (fun x _ ↦ ⟨mem_univ x,ht⟩)

/-- An integrable square majorant controls every mixed physical derivative in the requested
range. The volume gain from the spatial dilation is used in the Sobolev estimate. -/
theorem physical_family_residual {V : Set P} (hV : IsOpen V) {ε c T : ℝ}
    (hε : 0 < ε) (hε₁ : ε ≤ 1) (hc : 0 < c) (hT : 0 < T) (hεc : ε ≤ 2*c)
    {n : ℕ} {F : P → ℝ³ → ℝ → ℂ} (hF : Smooth V (c*T) F) {B : ℝ} (hB : 0 ≤ B)
    (hR : ∀ i ≤ n, ∀ p ∈ V, ∀ v : Fin i → P, (∀ l, ‖v l‖ ≤ 1) →
      ∀ τ ∈ Icc 0 T, ∃ a : ℝ³ → ℝ, Integrable (fun x ↦ a x ^ 2) ∧
      (∫ x, a x ^ 2) ≤ B^2 ∧
      ∀ k ≤ 2*n, ∀ x, ‖iteratedFDerivWithin ℝ k
        (uncurry (jet V (compress ε c F) i v p)) (slab T) (x,τ)‖ ≤ |a x|) :
    ∀ i ≤ n, ∀ p ∈ V, ∀ v : Fin i → P, (∀ l, ‖v l‖ ≤ 1) → ∀ t ∈ Icc 0 (c*T),
      ∀ j ≤ n, let R (x : ℝ³) := jet V (timeJet (c*T) j F) i v p x t
        ContDiff ℝ ∞ R ∧ (∀ l ≤ n, Integrable fun x ↦ ‖iteratedFDeriv ℝ l R x‖ ^ 2) ∧
        hNorm n R ≤ (n+1)*(2/ε)^(n+j)*B := by
  intro i hi p hp v hv t ht j hj R
  let K := jet V F i v
  have hKs : Smooth V (c*T) K := hF.jet hV.uniqueDiffOn (mul_pos hc hT) i v
  have hKcomp : Smooth V T (compress ε c K) := smooth_compress hc hKs
  have he : R = fun x ↦ iteratedDerivWithin j (K p x) (Icc 0 (c*T)) t := by
    funext x
    exact jet_timeJet hF hV (mul_pos hc hT) i j v hp x ht
  have hRs : ContDiff ℝ ∞ R := by
    rw [he]
    exact timeSlice_smooth hV.uniqueDiffOn (mul_pos hc hT) hKs hp ht j
  obtain ⟨a,ha,hIa,hmajor⟩ := hR i hi p hp v hv (t/c) (FarResidual.div_mem hc ht)
  let A₀ := uncurry (compress ε c K p)
  have hA₀ : ContDiffOn ℝ ∞ A₀ (slab T) := hKcomp.slice hp
  have hbound (k : ℕ) (hk : k ≤ n+j) (x : ℝ³) :
      ‖iteratedFDerivWithin ℝ k A₀ (slab T) (x,t/c)‖ ≤ |a x| :=
    hmajor k (by omega) x
  refine ⟨hRs,?_,?_⟩
  · intro l hl
    have hcomp' : A₀ ∘ physicalCoordinates ε c = uncurry (K p) := by
      funext x
      rcases x with ⟨x,s⟩
      rw [Function.comp_apply,physicalCoordinates_apply]
      change K p (ε • (ε⁻¹ • x)) (c*(s/c)) = K p x s
      rw [smul_smul,mul_inv_cancel₀ hε.ne',one_smul,mul_comm c,div_mul_cancel₀ _ hc.ne']
    let M := (2/ε)^(l+j)
    have hM : 0 ≤ M := by dsimp [M]; positivity
    have hb (x : ℝ³) : ‖iteratedFDeriv ℝ l R x‖ ≤ M*|a (ε⁻¹ • x)| := by
      rw [he]
      refine (mixed_jet_le (mul_pos hc hT) ht (hKs.slice hp) j l x).trans ?_
      have hs := physical_jet_le hε hc hT hεc hA₀ (p := (x,t)) ⟨mem_univ x,ht⟩ (l+j)
      rw [hcomp', physicalCoordinates_apply] at hs
      exact hs.trans (mul_le_mul_of_nonneg_left (hbound (l+j) (by omega) _) hM)
    have hia : Integrable (fun x ↦ (M * a (ε⁻¹ • x))^2) := by
      simpa only [mul_pow] using (ha.comp_smul (inv_ne_zero hε.ne')).const_mul (M^2)
    exact (Sobolev.square_integral_comparison
      (hRs.continuous_iteratedFDeriv (m := l) (by simp)).aestronglyMeasurable hia
      (fun x ↦ (pow_le_pow_left₀ (norm_nonneg _) (hb x) 2).trans_eq (by
        rw [mul_pow,mul_pow,sq_abs]))).1
  · rw [he]
    exact hNorm_of_compressed hε hε₁ hc hT hεc ht hA₀ hB ha hIa hbound

/-- A spatial physical jet of a parameter derivative only spends the spatial inverse scale. -/
theorem physical_family_field {V : Set P} (hV : IsOpen V) {ε c T : ℝ}
    (hε : 0 < ε) (hc : 0 < c) (hT : 0 < T) {n : ℕ}
    {F : P → ℝ³ → ℝ → ℂ} {B : ℝ}
    (hF : JetBound (2*n) (V ×ˢ slab T) (fun z : P × ℝ³ × ℝ ↦ compress ε c F z.1 z.2.1 z.2.2) B) :
    ∀ i ≤ n, ∀ p ∈ V, ∀ v : Fin i → P, (∀ l, ‖v l‖ ≤ 1) → ∀ t ∈ Icc 0 (c*T),
      ∀ l ≤ n, ∀ x, ‖iteratedFDeriv ℝ l (fun x ↦ jet V F i v p x t) x‖ ≤ B/ε^l := by
  intro i hi p hp v hv t ht l hl x
  let A : ℝ³ →ᴬ[ℝ] (ℝ³ × ℝ) :=
    (ε⁻¹ • ContinuousLinearMap.id ℝ ℝ³).toContinuousAffineMap.prod
      (ContinuousAffineMap.const ℝ ℝ³ (t/c))
  let K := uncurry (jet V (compress ε c F) i v p)
  have ht' := FarResidual.div_mem hc ht
  have hm : MapsTo A univ (slab T) := fun _ _ ↦ ⟨mem_univ _,ht'⟩
  have hA : ‖A.contLinear‖ ≤ ε⁻¹ := by
    refine opNorm_le_bound _ (inv_nonneg.mpr hε.le) fun y ↦ ?_
    change ‖(ε⁻¹ • y,(0:ℝ))‖ ≤ ε⁻¹*‖y‖
    simp [Prod.norm_def,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hε.le),
      mul_nonneg (inv_nonneg.mpr hε.le) (norm_nonneg y)]
  have hs : Smooth V T (compress ε c F) := hF.smooth
  have hK : ContDiffOn ℝ ∞ K (slab T) := (hs.jet hV.uniqueDiffOn hT i v).slice hp
  have he : K ∘ A = fun x ↦ jet V F i v p x t := by
    funext y
    change jet V F i v p (ε • (ε⁻¹ • y)) (c*(t/c)) = _
    rw [smul_smul,mul_inv_cancel₀ hε.ne',one_smul,mul_comm c,div_mul_cancel₀ _ hc.ne']
  have hu : UniqueDiffOn ℝ (slab T) := uniqueDiffOn_univ.prod (uniqueDiffOn_Icc hT)
  have h := affine_iterated_bound A hu uniqueDiffOn_univ hm (mem_univ x)
    (hK.of_le (show (l : ℕ∞ω) ≤ ∞ by simp))
  rw [he,iteratedFDerivWithin_univ] at h
  have hb : ‖iteratedFDerivWithin ℝ l K (slab T) (A x)‖ ≤ B :=
    (norm_mixed_jet_le hs hV.uniqueDiffOn hT hp (ε⁻¹ • x) ht' i l v hv).trans
      (hF.bound (i+l) (by omega) _ ⟨hp,mem_univ _,ht'⟩)
  exact h.trans ((mul_le_mul hb (pow_le_pow_left₀ (norm_nonneg _) hA l) (by positivity) hF.nonneg).trans_eq
    (by rw [inv_pow, div_eq_mul_inv]))

end GPFilament.StageResidualFamily

end
