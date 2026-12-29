/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.StageResidualFamilyTransfer
import GPFilament.Approximation.MotionFamilyModel
public import GPFilament.Approximation.StageResidualExterior
import GPFilament.Approximation.InitialGraphFamilyCalculus

/-! # The exterior carrier on a family of separated closed curves -/

@[expose] public noncomputable section

open Set Metric Function Filter ContinuousLinearMap
open scoped ContDiff Topology InnerProductSpace

namespace GPFilament.StageResidualFamily

open PhaseKernel FarPhase

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

variable {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q]

theorem separated_phase_family {ρ L A : ℝ} (hρ : 0 < ρ) (hL : 0 < L) (hA : 0 ≤ A) (n : ℕ) :
    ∃ B ≥ 0, ∀ {K : Set Q} {γ : ℝ → Q → ℝ³}, Convex ℝ K → UniqueDiffOn ℝ K →
      JetBound (n+1) (univ ×ˢ K) (uncurry γ) A →
      (∀ q ∈ K, Periodic (γ · q) L) →
      ∀ {O : Set (ℝ³ × Q)}, IsOpen O →
      (∀ q ∈ ((univ : Set ℝ³) ×ˢ K) ∩ O, ∀ s, ρ ≤ ‖q.1-γ s q.2‖) →
      JetBound (n+1) (((univ : Set ℝ³) ×ˢ K) ∩ O) (fun q ↦ loopPhase L (γ · q.2) q.1) B := by
  obtain ⟨C,hC,hKer⟩ := StageResidual.regularKernel_jet hρ n
  let J := n.factorial*C*(1+A)^n
  let V := ‖Field.cross‖*(2:ℝ)^n*A*J
  let I : ℝ³ →L[ℝ] ℝ³ →L[ℝ] ℝ := innerSL ℝ
  let W := (1/2)*L*V
  let R := (1/2)*L*(‖I‖*(2:ℝ)^n*V*A)
  let Lc := Complex.I • Complex.ofRealCLM
  let D := ‖Lc‖*(‖I‖*(2:ℝ)^n*W*1+R)
  have hJ : 0 ≤ J := by dsimp [J]; positivity
  have hW : 0 ≤ W := by dsimp [W,V]; positivity
  have hR : 0 ≤ R := by dsimp [R,V]; positivity
  have hD : 0 ≤ D := by dsimp [D]; positivity
  obtain ⟨B,hB,hPhase⟩ := StageResidual.phase_jet_of_derivative (E := ℝ³ × Q) n hD
  refine ⟨B,hB,?_⟩
  intro K γ hKc hK hγ hper O hO hsep
  let S : Set (ℝ³ × Q) := univ ×ˢ K
  let S' := S ∩ O
  let f (z : ℝ³ × Q) := loopPhase L (γ · z.2) z.1
  have hs : UniqueDiffOn ℝ S := uniqueDiffOn_univ.prod hK
  have hs' : UniqueDiffOn ℝ S' := hs.inter hO
  have hγ' := hγ.of_le_order (by omega : n ≤ n+1)
  have hu : UniqueDiffOn ℝ ((univ : Set ℝ) ×ˢ K) := uniqueDiffOn_univ.prod hK
  let U₀ : (ℝ³ × Q) →L[ℝ] ℝ³ := fst ℝ ℝ³ Q
  let P₀ (s : ℝ) : (ℝ³ × Q) →ᴬ[ℝ] ℝ × Q :=
    (freezeLeft (J := Q) (H := ℝ) s).comp (snd ℝ ℝ³ Q).toContinuousAffineMap
  have hLift {g : ℝ → Q → ℝ³} {B : ℝ} (h : JetBound n (univ ×ˢ K) (uncurry g) B) (s : ℝ) :
      JetBound n S (fun z : ℝ³ × Q ↦ g s z.2) B := by
    have hm : MapsTo (P₀ s) S (univ ×ˢ K) := fun z hz ↦ ⟨mem_univ _,hz.2⟩
    have hP : ‖(P₀ s).contLinear‖ ≤ 1 := by
      apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
      intro z
      change ‖((0:ℝ),z.2)‖ ≤ 1*‖z‖
      simp only [one_mul,Prod.norm_def,norm_zero,max_eq_right (norm_nonneg z.2)]
      exact le_max_right _ _
    exact h.affine (P₀ s) hu hs hm hP
  have hk (s : ℝ) : JetBound n S (fun z : ℝ³ × Q ↦ regularKernel ρ (z.1-γ s z.2)) J := by
    let d (z : ℝ³ × Q) := z.1 - γ s z.2
    have hn := InitialGraphFamily.scale_bound (hLift hγ' s) hs (-1)
    have hneg : JetBound n S (fun z ↦ -γ s z.2) A := by simpa only [abs_neg,abs_one,one_mul,neg_one_smul] using hn
    have hd : ContDiffOn ℝ ∞ d S := contDiff_fst.contDiffOn.sub (hLift hγ' s).smooth
    have hD' : ∀ j ≤ n, 1 ≤ j → ∀ x ∈ S, ‖iteratedFDerivWithin ℝ j d S x‖ ≤ 1+A := by
      intro j hj hj' x hx
      have hh := InitialGraphFamily.positive_add_linear hs U₀ hneg hj hj' hx
      exact hh.trans (add_le_add (ContinuousLinearMap.norm_fst_le ℝ ℝ³ Q) le_rfl)
    exact InitialGraphFamily.comp_bound (g := regularKernel ρ) (f := d) hs uniqueDiffOn_univ hd hKer (mapsTo_univ ..)
      (by linarith) hD'
  have hg₁ := spatial_jetBound hK hγ
  let tangent' (s : ℝ) (q : Q) := deriv (γ · q) s
  let Bint (z : ℝ³ × Q) (s : ℝ) := Field.cross (tangent' s z.2) (regularKernel ρ (z.1-γ s z.2))
  let I₀ := Icc 0 L
  let T (z : (ℝ³ × Q) × ℝ) := (z.2,z.1.2)
  have hT : ContDiff ℝ ∞ T := contDiff_snd.prodMk (contDiff_snd.comp contDiff_fst)
  have hm : MapsTo T (S ×ˢ I₀) (univ ×ˢ K) := fun _ h ↦ ⟨mem_univ _,h.1.2⟩
  have hKern : ContDiffOn ℝ ∞ (fun w : (ℝ³ × Q) × ℝ ↦ regularKernel ρ (w.1.1 - γ w.2 w.1.2))
      (S ×ˢ I₀) :=
    hKer.smooth.comp (contDiff_fst.fst.contDiffOn.sub (hγ.smooth.comp hT.contDiffOn hm)) (mapsTo_univ ..)
  have hBint : ContDiffOn ℝ ∞ (uncurry Bint) (S ×ˢ I₀) :=
    (Field.cross.contDiff.comp_contDiffOn (hg₁.smooth.comp hT.contDiffOn hm)).clm_apply hKern
  have hBsInt (s : ℝ) : Bounds n S (Bint · s) (fun _ ↦ V) :=
    Bounds.ofJetBound ((hLift hg₁ s).bilinear Field.cross (hk s) hs)
  have hBs₀ := Bounds.integrate (U := univ) (convex_univ.prod hKc) isOpen_univ
    (by simpa only [inter_univ] using hs) hL (by simpa only [inter_univ] using hBint)
    (fun s _ ↦ by simpa only [inter_univ] using hBsInt s)
  have hBs : JetBound n S (fun z ↦ bsRegular ρ L (γ · z.2) z.1) W := by
    rw [inter_univ] at hBs₀
    have hh : JetBound n S (fun z ↦ ∫ s in (0:ℝ)..L, Bint z s) (L*V) := by
      refine ⟨by positivity, hBs₀.smooth, fun j hj z hz ↦ ?_⟩
      simpa only [sub_zero] using hBs₀.bound j hj z hz
    refine ((hh.clm ((1/2:ℝ) • ContinuousLinearMap.id ℝ ℝ³) hs).mono ?_).congr ?_
    · dsimp [W]
      rw [norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2),mul_assoc,mul_assoc (1/2:ℝ) L]
      exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (show 0 ≤ L*V by positivity [show 0 ≤ V by dsimp [V]; positivity]) (ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := ℝ³))) (by norm_num : (0:ℝ) ≤ 1/2)
    · intro z hz
      rfl
  have hRate (v : Q) (hv : ‖v‖ ≤ 1) :
      JetBound n S (fun z ↦ rateRegular ρ L (γ · z.2)
        (fun s ↦ fderivWithin ℝ (γ s) K z.2 v) z.1) R := by
    let r (s : ℝ) (q : Q) := fderivWithin ℝ (γ s) K q v
    have hr : JetBound n (univ ×ˢ K) (uncurry r) A :=
      (MotionFamily.JetBound.directional hγ hu (e := (0,v)) (by simpa [Prod.norm_def] using hv)).congr
        (fun z hz ↦ (ChartMotion.parameterRate_slice hK hγ.smooth v hz).symm)
    let g (z : ℝ³ × Q) (s : ℝ) := I (Field.cross (r s z.2) (regularKernel ρ (z.1-γ s z.2))) (tangent' s z.2)
    have hCross : ContDiffOn ℝ ∞ (fun w : (ℝ³ × Q) × ℝ ↦
        Field.cross (r w.2 w.1.2) (regularKernel ρ (w.1.1-γ w.2 w.1.2))) (S ×ˢ I₀) :=
      (Field.cross.contDiff.comp_contDiffOn (hr.smooth.comp hT.contDiffOn hm)).clm_apply hKern
    have hgs : ContDiffOn ℝ ∞ (uncurry g) (S ×ˢ I₀) :=
      (I.contDiff.comp_contDiffOn hCross).clm_apply (hg₁.smooth.comp hT.contDiffOn hm)
    have hG (s : ℝ) : Bounds n S (g · s) (fun _ ↦ ‖I‖*(2:ℝ)^n*V*A) :=
      Bounds.ofJetBound (((hLift hr s).bilinear Field.cross (hk s) hs).bilinear I (hLift hg₁ s) hs)
    have hi := Bounds.integrate (U := univ) (convex_univ.prod hKc) isOpen_univ
      (by simpa only [inter_univ] using hs) hL (by simpa only [inter_univ] using hgs)
      (fun s _ ↦ by simpa only [inter_univ] using hG s)
    rw [inter_univ] at hi
    have hh : JetBound n S (fun z ↦ ∫ s in (0:ℝ)..L, g z s) (L*(‖I‖*(2:ℝ)^n*V*A)) :=
      ⟨by dsimp [V]; positivity,hi.smooth,fun j hj z hz ↦ by simpa only [sub_zero] using hi.bound j hj z hz⟩
    refine ((hh.clm ((1/2:ℝ) • ContinuousLinearMap.id ℝ ℝ) hs).mono ?_).congr ?_
    · dsimp [R]
      rw [norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2),mul_assoc,mul_assoc (1/2:ℝ) L]
      exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (show 0 ≤ L*(‖I‖*(2:ℝ)^n*V*A) by dsimp [V]; positivity) (ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := ℝ))) (by norm_num : (0:ℝ) ≤ 1/2)
    · intro z hz
      rfl
  have hExt : S' ⊆ curveExterior K γ := fun z hz ↦
    ⟨hz.1.2,fun s he ↦ hρ.not_ge (by simpa [he] using hsep z hz s)⟩
  have hf := solid_angle_phase hL hKc hK hγ.smooth hper
  have hfs : ContDiffOn ℝ ∞ f S' := hf.1.mono hExt
  let G (z : ℝ³ × Q) : (ℝ³ × Q) →L[ℝ] ℂ := (f z)⁻¹ • fderivWithin ℝ f S' z
  have hG : ContDiffOn ℝ ∞ G S' :=
    (hfs.inv (fun z hz ↦ by
      exact norm_ne_zero_iff.mp (by rw [(hf.2 z (hExt hz)).1]; norm_num))).smul
      (hfs.fderivWithin hs' (by simp))
  have hGv (w : ℝ³ × Q) (hw : ‖w‖ ≤ 1) : JetBound n S' (fun z ↦ G z w) D := by
    have hx : ‖w.1‖ ≤ 1 := (norm_fst_le w).trans hw
    have hv : ‖w.2‖ ≤ 1 := (norm_snd_le w).trans hw
    have hInner := hBs.bilinear I ((JetBound.const (N := n) (S := S) w.1).mono hx) hs
    have hLog := ((hInner.add (hRate w.2 hv) hs).clm Lc hs)
    refine (MotionFamily.jet_restrict hLog hs' hs inter_subset_left).congr ?_
    intro z hz
    have hset : S' =ᶠ[𝓝 z] curveExterior K γ := by
      filter_upwards [hO.mem_nhds hz.2] with z hz
      exact ⟨fun h ↦ hExt h,fun h ↦ ⟨⟨mem_univ _,h.1⟩,hz⟩⟩
    have hz' := hExt hz
    have hne : f z ≠ 0 := norm_ne_zero_iff.mp (by exact (hf.2 z hz').1.symm ▸ one_ne_zero)
    change (f z)⁻¹ * fderivWithin ℝ f S' z w = _
    rw [fderivWithin_congr_set hset,(hf.2 z hz').2 w,
      ← bsRegular_eq hρ L _ _ (hsep z hz),← rateRegular_eq hρ L _ _ _ (hsep z hz)]
    change (f z)⁻¹ * (_ * f z) = _
    rw [mul_left_comm,inv_mul_cancel₀ hne,mul_one]
    rfl
  have hGD := operator_jet_of_unit hs' hD hG hGv
  refine hPhase hs' hfs (fun z hz ↦ (hf.2 z (hExt hz)).1.le) hGD ?_
  intro z hz
  have hne : f z ≠ 0 := norm_ne_zero_iff.mp (by rw [(hf.2 z (hExt hz)).1]; norm_num)
  change fderivWithin ℝ f S' z = f z • ((f z)⁻¹ • fderivWithin ℝ f S' z)
  rw [smul_smul,mul_inv_cancel₀ hne,one_smul]

end GPFilament.StageResidualFamily

end
