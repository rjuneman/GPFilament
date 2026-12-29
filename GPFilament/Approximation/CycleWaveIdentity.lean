/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.CycleWaveExterior

/-! # The agreement of the next source with the far-field formula -/

@[expose] public noncomputable section

open Set Filter Function InnerProductSpace
open scoped ContDiff Topology InnerProductSpace Laplacian

namespace GPFilament.CycleWave

open FarResidual (scale mul_mem rescale carrier germs residual_congr space_slice)
open FarSource (slab Field Smooth)

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

abbrev velocity (L : ℝ) (γ : ℝ → ℝ → ℝ³) (x : ℝ³) (τ : ℝ) := loopBiotSavart L (γ · τ) x
abbrev increment (L : ℝ) (γ g : ℝ → ℝ → ℝ³) (x : ℝ³) (τ : ℝ) := phaseIncrement L (γ · τ) (g · τ) x

abbrev CloseCurves (ϱ c T : ℝ) (Γ γ g : ℝ → ℝ → ℝ³) : Prop :=
  ∀ s, ∀ τ ∈ Icc 0 T, ‖γ s τ - Γ s (c*τ)‖ ≤ ϱ/32 ∧ ‖g s τ‖ ≤ ϱ/32

theorem curve_separation {ϱ c T R r : ℝ} {Γ γ g : ℝ → ℝ → ℝ³}
    (hclose : CloseCurves ϱ c T Γ γ g) (hr : r ≤ R-ϱ/16)
    {x : ℝ³} {τ : ℝ} (hτ : τ ∈ Icc 0 T) (hExt : Exterior Γ c R x τ) :
    ∀ s, ∀ σ ∈ Icc (0:ℝ) 1, r ≤ ‖x - (γ s τ + σ • g s τ)‖ := by
  intro s σ hσ
  obtain ⟨hγ,hg⟩ := hclose s τ hτ
  have hσg : ‖σ • g s τ‖ ≤ ϱ/32 := by
    rw [norm_smul,Real.norm_of_nonneg hσ.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) hσ.2).trans hg
  have h := norm_add_le (x - (γ s τ + σ • g s τ)) ((γ s τ - Γ s (c*τ)) + σ • g s τ)
  rw [show (x - (γ s τ + σ • g s τ)) + ((γ s τ - Γ s (c*τ)) + σ • g s τ) =
    x - Γ s (c*τ) by abel] at h
  linarith [hExt s,norm_add_le (γ s τ - Γ s (c*τ)) (σ • g s τ)]

theorem exterior_cut_residual {L ε T ϱ : ℝ} (hL : 0 < L) (hε : 0 < ε) (hε₁ : ε < 1)
    (hT : 0 < T) (hϱ : 0 < ϱ) :
    let c := scale ε
    ∀ {Γ γ g : ℝ → ℝ → ℝ³} {α β a b χ H₁ H₂ : Field} {U : ℝ³ → ℝ → ℂ},
    ContDiffOn ℝ ∞ (uncurry Γ) (univ ×ˢ Icc 0 (c*T)) → (∀ t ∈ Icc 0 (c*T), Periodic (Γ · t) L) →
    ContDiffOn ℝ ∞ (uncurry γ) (univ ×ˢ Icc 0 T) → ContDiffOn ℝ ∞ (uncurry g) (univ ×ˢ Icc 0 T) →
    (∀ τ ∈ Icc 0 T, Periodic (γ · τ) L ∧ Periodic (g · τ) L) → CloseCurves ϱ c T Γ γ g →
    (∀ f ∈ ({α,β,a,H₂} : Set Field), Smooth T f) →
    (∀ x, ∀ τ ∈ Icc 0 T, b x τ = FarResidual.amplitude ε T H₂ a x τ) →
    IsExteriorWave L T ε (3/4*ϱ) Γ γ α β H₁ H₂ a →
    IsExteriorField L T c (2/3*ϱ) Γ (γ+g) (α+a) (β+b) χ U →
    ∀ x, ∀ τ ∈ Icc 0 T, Exterior Γ c (3/4*ϱ) x τ →
      cutResidual ε (c*T) χ U x (c*τ) =
        (farReal ε T (velocity L γ) α β a b (increment L γ g) x τ : ℂ) +
          Complex.I * (farImag ε T (velocity L γ) α β a b (increment L γ g) x τ : ℂ) := by
  intro c Γ γ g α β a b χ H₁ H₂ U hΓ hpΓ hγ hg hp hclose hsm hb hOld hE x τ hτ hExt
  have hc : 0 < c := FarResidual.scale_pos hε hε₁
  have hτ' := mul_mem hc hτ
  have hx : StrictExterior Γ c (2/3*ϱ) x τ := fun s ↦ (by linarith : 2/3*ϱ < 3/4*ϱ).trans_le (hExt s)
  have hsep := curve_separation hclose (by linarith : ϱ/2 ≤ 3/4*ϱ-ϱ/16) hτ hExt
  have hav (σ : ℝ) (hσ : σ ∈ Icc (0:ℝ) 1) (s : ℝ) : x ≠ γ s τ + σ • g s τ :=
    sub_ne_zero.mp (norm_pos_iff.mp ((half_pos hϱ).trans_le (hsep s σ hσ)))
  have he := exterior_field_germ hL hc hΓ hpΓ hE hτ hx
  let B := FarResidual.amplitude ε T H₂ a
  let U' := rescale c (carrier L (γ+g) (α+a) (β+B))
  have heB : uncurry (carrier L (γ+g) (α+a) (β+b)) =ᶠ[𝓝[slab T] (x,τ)]
      uncurry (carrier L (γ+g) (α+a) (β+B)) := by
    filter_upwards [self_mem_nhdsWithin] with q hq
    change carrier L (γ+g) (α+a) (β+b) q.1 q.2 = carrier L (γ+g) (α+a) (β+B) q.1 q.2
    simp only [carrier,Pi.add_apply,hb _ _ hq.2,B]
  have hU' := FarResidual.rescale_germ hc (he.trans heB)
  have hUeq : rescale c (pullTime c U) = U := by
    funext y s
    have H : c*(s/c) = s := by rw [mul_comm,div_mul_cancel₀ _ hc.ne']
    simp only [rescale,pullTime,H]
  rw [hUeq] at hU'
  have hVal := (germs hτ' hU').1.eq_of_nhds
  change U x (c*τ) = U' x (c*τ) at hVal
  have hCut : χ x (c*τ) = 0 := (hE x τ hτ (fun s ↦ (hx s).le)).1
  obtain ⟨hR,hW⟩ := hOld x τ hτ hExt
  have hr := far_residual hL hT hε hε₁ hγ hg hp hsm x τ hτ hav hR hW
  change gpResidual ε (c*T) U' x (c*τ) = Complex.I * U' x (c*τ) *
    ((farReal ε T (velocity L γ) α β a B (increment L γ g) x τ : ℂ) +
      Complex.I * (farImag ε T (velocity L γ) α β a B (increment L γ g) x τ : ℂ)) at hr
  have hBs : (B · τ) = (b · τ) := funext fun y ↦ (hb y τ hτ).symm
  have hBt : B x τ = b x τ := congrFun hBs x
  rw [← residual_congr hτ' hU',← hVal] at hr
  simp only [farReal,farImag,hBs,hBt] at hr ⊢
  have hU₀ : U x (c*τ) ≠ 0 := by
    have hxe : ∀ s, x ≠ (γ+g) s τ := fun s ↦ by
      simpa only [Pi.add_apply,one_smul] using hav 1 (right_mem_Icc.mpr zero_le_one) s
    have hNorm := FarResidual.carrier_norm_sq hL
      ((SolidAngle.smooth_slice hγ hτ).add (SolidAngle.smooth_slice hg hτ))
      ((hp τ hτ).1.add (hp τ hτ).2) hxe ((α+a) x τ) ((β+B) x τ)
    intro h
    change ‖carrier L (γ+g) (α+a) (β+B) x τ‖^2 = _ at hNorm
    have hval' : U' x (c*τ) = carrier L (γ+g) (α+a) (β+B) x τ := by
      simp only [U',rescale,mul_div_cancel_time hc]
    rw [← hval',← hVal,h,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0)] at hNorm
    exact (Real.exp_ne_zero _) hNorm.symm
  rw [cutResidual,hCut,sub_zero,Complex.ofReal_one,one_mul,hr,
    mul_div_cancel_left₀ _ (mul_ne_zero Complex.I_ne_zero hU₀)]

theorem far_tail_identity {L ε T ϱ : ℝ} (hL : 0 < L) (hc : 0 < scale ε) (hT : 0 < T) (hϱ : 0 < ϱ) :
    let c := scale ε
    ∀ {Γ γ g : ℝ → ℝ → ℝ³} {α β a b χ ζ : Field} {U : ℝ³ → ℝ → ℂ},
    ContDiffOn ℝ ∞ (uncurry Γ) (univ ×ˢ Icc 0 (c*T)) → (∀ t ∈ Icc 0 (c*T), Periodic (Γ · t) L) →
    ContDiffOn ℝ ∞ (uncurry γ) (univ ×ˢ Icc 0 T) → ContDiffOn ℝ ∞ (uncurry g) (univ ×ˢ Icc 0 T) →
    (∀ τ ∈ Icc 0 T, Periodic (γ · τ) L ∧ Periodic (g · τ) L) → CloseCurves ϱ c T Γ γ g →
    Smooth T α → Smooth T β → Smooth T a → Smooth T b →
    IsExteriorField L T c (2/3*ϱ) Γ (γ+g) (α+a) (β+b) χ U →
    ContDiffOn ℝ ∞ (uncurry (cutResidual ε (c*T) χ U)) (slab (c*T)) →
    (∀ x, ∀ τ ∈ Icc 0 T, Exterior Γ c (13/15*ϱ) x τ → ζ x τ = 1) →
    (∀ x, ∀ τ ∈ Icc 0 T, Exterior Γ c (3/4*ϱ) x τ →
      cutResidual ε (c*T) χ U x (c*τ) =
        (farReal ε T (velocity L γ) α β a b (increment L γ g) x τ : ℂ) +
          Complex.I * (farImag ε T (velocity L γ) α β a b (increment L γ g) x τ : ℂ)) →
    let V : ℝ³ → ℝ → ℝ³ := fun x τ ↦ ζ x τ • velocity L γ x τ
    let Φ : Field := fun x τ ↦ ζ x τ * increment L γ g x τ
    Smooth T Φ →
    ∀ x, ∀ τ ∈ Icc 0 T, StrictExterior Γ c (13/15*ϱ) x τ →
      source ε T c χ U x τ = farSource ε T V α β a b Φ x τ ∧
        imagResidual ε T c χ U x τ = farImag ε T V α β a b Φ x τ := by
  intro c Γ γ g α β a b χ ζ U hΓ hpΓ hγ hg hp hclose hα hβ ha hb hE hR hζ hraw V Φ hΦ x τ hτ hExt
  have hP (x : ℝ³) (τ : ℝ) (hτ : τ ∈ Icc 0 T) (hx : StrictExterior Γ c (13/15*ϱ) x τ) :
      V x τ = velocity L γ x τ ∧ uncurry Φ =ᶠ[𝓝[slab T] (x,τ)] uncurry (increment L γ g) := by
    have hζp := hζ x τ hτ (fun s ↦ (hx s).le)
    refine ⟨by simp only [V,hζp,one_smul],?_⟩
    filter_upwards [self_mem_nhdsWithin,strict_exterior_germ hL hc hΓ hpΓ hτ hx] with q hq hqE
    have H := hζ q.1 q.2 hq.2 (fun s ↦ (hqE s).le)
    change ζ q.1 q.2 * increment L γ g q.1 q.2 = increment L γ g q.1 q.2
    rw [H,one_mul]
  have hPoint (x : ℝ³) (τ : ℝ) (hτ : τ ∈ Icc 0 T) (hx : StrictExterior Γ c (13/15*ϱ) x τ) :
      cutResidual ε (c*T) χ U x (c*τ) = (farReal ε T V α β a b Φ x τ : ℂ) +
        Complex.I * (farImag ε T V α β a b Φ x τ : ℂ) := by
    obtain ⟨hV,he⟩ := hP x τ hτ hx
    obtain ⟨hes,het⟩ := germs hτ he
    have hgs : gradient (Φ · τ) x = gradient (increment L γ g · τ) x := by
      rw [gradient,gradient,hes.fderiv_eq]
    have hgt : slabRate T Φ x τ = slabRate T (increment L γ g) x τ := het.derivWithin_eq_of_mem hτ
    rw [hraw x τ hτ (fun s ↦ le_of_lt ((by linarith : 3/4*ϱ < 13/15*ϱ).trans (hx s)))]
    simp only [farReal,farImag,hV,hgs,hgt]
  have hImagEq : uncurry (imagResidual ε T c χ U) =ᶠ[𝓝[slab T] (x,τ)]
      uncurry (farImag ε T V α β a b Φ) := by
    filter_upwards [self_mem_nhdsWithin,strict_exterior_germ hL hc hΓ hpΓ hτ hExt] with q hq hqE
    change imagResidual ε T c χ U q.1 q.2 = farImag ε T V α β a b Φ q.1 q.2
    simpa [imagResidual,Complex.add_im,Complex.mul_im] using congrArg Complex.im (hPoint q.1 q.2 hq.2 hqE)
  have hRealEq : realResidual ε T c χ U x τ = farReal ε T V α β a b Φ x τ := by
    simpa [realResidual,Complex.add_re,Complex.mul_re] using congrArg Complex.re (hPoint x τ hτ hExt)
  obtain ⟨hIs,hIt⟩ := germs hτ hImagEq
  have hRate : slabRate T (imagResidual ε T c χ U) x τ = slabRate T (farImag ε T V α β a b Φ) x τ :=
    hIt.derivWithin_eq_of_mem hτ
  have hGrad : gradient (imagResidual ε T c χ U · τ) x = gradient (farImag ε T V α β a b Φ · τ) x := by
    rw [gradient,gradient,hIs.fderiv_eq]
  have hΓavoid (s : ℝ) (σ : ℝ) (hσ : σ ∈ Icc (0:ℝ) 1) : x ≠ γ s τ + σ • g s τ :=
    sub_ne_zero.mp (norm_pos_iff.mp ((half_pos hϱ).trans_le
      (curve_separation hclose (by linarith : ϱ/2 ≤ 13/15*ϱ-ϱ/16) hτ (fun s ↦ (hExt s).le) s σ hσ)))
  have havo : ∀ s, x ≠ (γ+g) s τ := fun s ↦ by
    simpa only [Pi.add_apply,one_smul] using hΓavoid s 1 (right_mem_Icc.mpr zero_le_one)
  have he := physical_field_germ hL hc hΓ hpΓ hE hτ
    (fun s ↦ (by linarith : 2/3*ϱ < 13/15*ϱ).trans (hExt s))
  obtain ⟨_,hgrad⟩ := exterior_gradient hL hc hτ
    ((SolidAngle.smooth_slice hγ hτ).add (SolidAngle.smooth_slice hg hτ))
    ((hp τ hτ).1.add (hp τ hτ).2) (α := α+a) (β := β+b) (hα.add ha) (hβ.add hb) havo he
  have hstrict := strict_exterior_germ hL hc hΓ hpΓ hτ hExt
  have hSlice : Tendsto (fun y : ℝ³ ↦ (y,τ)) (𝓝 x) (𝓝[slab T] (x,τ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨(continuous_id.prodMk continuous_const).continuousAt,
      Eventually.of_forall (fun _ ↦ ⟨mem_univ _,hτ⟩)⟩
  have hav : ∀ᶠ y in 𝓝 x, ∀ σ ∈ Icc (0:ℝ) 1, ∀ s, y ≠ γ s τ + σ • g s τ := by
    filter_upwards [hSlice.eventually hstrict] with y hy
    intro σ hσ s
    exact sub_ne_zero.mp (norm_pos_iff.mp ((half_pos hϱ).trans_le
      (curve_separation hclose (by linarith : ϱ/2 ≤ 13/15*ϱ-ϱ/16) hτ (fun s ↦ (hy s).le) s σ hσ)))
  obtain ⟨hV,hΦeq⟩ := hP x τ hτ hExt
  have hΦg := FarResidual.phase_inc_gradient hL (SolidAngle.smooth_slice hγ hτ)
    (SolidAngle.smooth_slice hg hτ) (hp τ hτ).1 (hp τ hτ).2
    ((space_slice hΦ hτ).differentiable (by simp) x) hav (germs hτ hΦeq).1
  have hgrad' : phaseGradient (U · (c*τ)) x =
      V x τ + gradient (α · τ) x + gradient (a · τ) x + gradient (Φ · τ) x := by
    rw [hgrad,hV,hΦg]
    have H := ((space_slice hα hτ).differentiable (by simp) x).hasFDerivAt.add
      ((space_slice ha hτ).differentiable (by simp) x).hasFDerivAt
    change _ + gradient ((α · τ) + (a · τ)) x = _
    rw [gradient,H.fderiv,map_add]
    change _ + (gradient (α · τ) x + gradient (a · τ) x) = _
    simp only [Pi.add_apply]
    abel
  refine ⟨?_,hImagEq.self_of_nhdsWithin ⟨mem_univ _,hτ⟩⟩
  rw [source_eq hc hT hR hτ,hRate,hGrad,hRealEq,hgrad']
  rfl

end GPFilament.CycleWave
