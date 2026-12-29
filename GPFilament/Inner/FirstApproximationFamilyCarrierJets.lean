/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Inner.FirstApproximationFamilyExterior
public import GPFilament.Inner.FirstApproximationFamilyTransfer
public import GPFilament.Inner.FirstApproximationFamilyProfile
public import GPFilament.Inner.FirstApproximationFamilyWave
public import GPFilament.Inner.FirstApproximationFamilyMixed
import GPFilament.Approximation.StageResidualFamilySmooth
import GPFilament.Approximation.MotionFamilyModel

/-! # Patching the core and exterior estimates for the family carrier -/

@[expose] public noncomputable section

open Set Metric Function Filter ContinuousLinearMap
open scoped ContDiff Topology

namespace GPFilament.FirstApproximationFamily

open PhaseKernel ProfileUpdate StageResidual FarSource SlowExterior CurveStep

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
local notation "Ambient" => ℝ³ × (ℝ × P)

theorem physicalScale_norm {ε : ℝ} (hε : 0 ≤ ε) (hε₁ : ε ≤ 1) :
    ‖(physicalScale ε : Ambient →L[ℝ] Ambient)‖ ≤ 1 := by
  refine opNorm_le_bound _ zero_le_one fun z ↦ ?_
  change ‖(ε • z.1,ε*z.2.1,z.2.2)‖ ≤ 1*‖z‖
  simp only [one_mul,Prod.norm_def,norm_smul,norm_mul,Real.norm_of_nonneg hε]
  exact max_le ((mul_le_of_le_one_left (norm_nonneg _) hε₁).trans (le_max_left _ _))
    (max_le ((mul_le_of_le_one_left (norm_nonneg _) hε₁).trans
      ((le_max_left _ _).trans (le_max_right _ _))) ((le_max_right _ _).trans (le_max_right _ _)))

set_option maxHeartbeats 1800000 in
theorem family_carrier_jets {w : ℝ → ℝ} (hw : IsVortexProfile w) {L m₀ : ℝ}
    (hL : 0 < L) (hm₀ : 0 < m₀) (M : ℕ → ℝ) :
    ∃ d > 0, ∀ {ϱ : ℝ}, 0 < ϱ → ∀ n : ℕ, ∃ C ≥ 1,
      ∀ {V : Set P} {ε T R G B : ℝ} {lam : ℝ × P → ℝ} {γ e₁ e₂ : ℝ → ℝ × P → ℝ³}
        {κ Ξ : Family (ℝ × P)} {u : P → ℝ³ → ℝ → ℂ},
        IsOpen V → Convex ℝ V → 0 < T → 0 < ε → ε ≤ 1 → 5 ≤ R → ε*R = 5*ϱ/4 → ε*R ≤ d →
        let K := Icc 0 T ×ˢ V
        1 ≤ G → |Real.log ε| ≤ G → ε*(C*B) ≤ 1 → 1 ≤ B →
        (∀ j, IsTubeFamily L j M m₀ K lam γ e₁ e₂) →
        (∀ a : P, ‖a‖ ≤ 1 → ∀ u ∈ ({γ,e₁,e₂} : Set (ℝ → ℝ × P → ℝ³)),
          IsBoundedFamily n M K (familyDirectionalRate K ε (0,a) u)) →
        (∀ p ∈ V, ∃ A, ∀ t ∈ Icc 0 T, vectorArea L (γ · (t,p)) = A) →
        IsFamilyCarrier w V ε T R ϱ L γ e₁ e₂ κ Ξ u → IsSmallBackground w n B ε K R κ Ξ →
        IsFieldSymbol w n (B*ε^2) (-2) 0 (univ ×ˢ K) R
          (fun v y ↦ gpResidual ε T (u v.2.2) (tubeLocation ε γ e₁ e₂ v y) v.2.1 /
            Complex.exp (κ v y+logPart w (Ξ v) y)) →
        PhysicalJet V ε T n (fun z : Ambient ↦ u z.2.2 z.1 z.2.1) (C*B^n) ∧
        PhysicalJet V ε T n (fun z : Ambient ↦ gpResidual ε T (u z.2.2) z.1 z.2.1)
          (C*(G+B^(n+1))*ε^2) := by
  obtain ⟨d,hd,hTrans⟩ := scaled_tube_transfer (P := P) (E := ℂ) hL hm₀ M
  refine ⟨d,hd,?_⟩
  intro ϱ hϱ n
  let ρ := 2/3*ϱ
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  obtain ⟨DB,hDB,hFam⟩ := boundedFamily_jetBound (H := ℝ × P) (E := ℝ³) (n+2) M
  let D := max 2 DB
  have hD : 2 ≤ D := le_max_left _ _
  obtain ⟨A,hA,hPhase⟩ := family_exterior_phase (Q := ℝ × P) hL hρ hD n
  obtain ⟨H,hH,hExterior⟩ := cubic_family_source (P := P) hL hρ hD zero_le_one n
  obtain ⟨B₀,hB₀,hProfile⟩ := family_background_profile (Q := ℝ × P) hw n
  obtain ⟨E,hE,hErr⟩ := FirstApproximation.residual_symbol (P := ℝ × P) hw n
  obtain ⟨J,hJ,hTr⟩ := hTrans n
  let Z := ‖ContinuousLinearMap.mul ℝ ℂ‖*(2:ℝ)^n
  let C := 1 + A + B₀ + J*B₀ + J*(Z*B₀*E) + Z*A*H
  have hJB₀ : 0 ≤ J*B₀ := by positivity
  have hJZ : 0 ≤ J*(Z*B₀*E) := by positivity
  have hZAH : 0 ≤ Z*A*H := by positivity
  have hC : 1 ≤ C := by dsimp [C]; linarith
  refine ⟨C,hC,?_⟩
  intro V ε T R G B lam γ e₁ e₂ κ Ξ u ho hv hT hε hε₁ hR heR hd' K hG hlog hgate hB hg hRate hArea hu hb herr
  have hBn : 0 ≤ B := zero_le_one.trans hB
  have hGn : 0 ≤ G := zero_le_one.trans hG
  let S := (univ : Set ℝ³) ×ˢ K
  let S' := scaledDomain V T ε
  let f (z : Ambient) := u z.2.2 z.1 z.2.1
  let r (z : Ambient) := gpResidual ε T (u z.2.2) z.1 z.2.1
  have hKu : UniqueDiffOn ℝ K := (uniqueDiffOn_Icc hT).prod ho.uniqueDiffOn
  have hKv : Convex ℝ K := (convex_Icc 0 T).prod hv
  have hS : UniqueDiffOn ℝ S := uniqueDiffOn_univ.prod hKu
  have hS' : UniqueDiffOn ℝ S' := uniqueDiffOn_univ.prod ((uniqueDiffOn_Icc (div_pos hT hε)).prod ho.uniqueDiffOn)
  let A₀ : Ambient →ᴬ[ℝ] Ambient := (physicalScale ε).toContinuousAffineMap
  have hMap : MapsTo A₀ S' S := physicalScale_maps hε
  have hA₀ : ‖A₀.contLinear‖ ≤ 1 := physicalScale_norm hε.le hε₁
  have perm {F : P → ℝ³ → ℝ → ℂ} (hF : StageResidualFamily.Smooth V T F) :
      ContDiffOn ℝ ∞ (fun z : Ambient ↦ F z.2.2 z.1 z.2.1) S :=
    hF.comp (show ContDiffOn ℝ ∞ (fun z : Ambient ↦ (z.2.2,z.1,z.2.1)) S by fun_prop)
      (fun _ hz ↦ ⟨hz.2.2,hz.1,hz.2.1⟩)
  have hf : ContDiffOn ℝ ∞ f S := perm hu.smooth
  have hr : ContDiffOn ℝ ∞ r S := perm (StageResidualFamily.residual_smooth ho.uniqueDiffOn hT hu.smooth)
  have hB₀C : B₀ ≤ C := by dsimp [C]; linarith
  have hGate := (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hB₀C (by linarith)) hε.le).trans hgate
  obtain ⟨hExp,hVal⟩ := hProfile hKu hε hε₁ hR hB hGate hb
  have hErr' := symbol_jet le_rfl (show 0 ≤ E*(B*ε^2) by positivity) (uniqueDiffOn_univ.prod hKu) isOpen_ball
    (hErr hKu hR (show 0 ≤ B*ε^2 by positivity) herr)
  have hProd := hExp.bilinear (ContinuousLinearMap.mul ℝ ℂ) hErr'
    ((uniqueDiffOn_univ.prod hKu).prod isOpen_ball.uniqueDiffOn)
  have hNearU := hTr (γ := γ) (e₁ := e₁) (e₂ := e₂) (f := fun x (v : ℝ × P) ↦ u v.2 x v.1)
    ho hv hT hε hε₁ hd' (hg (n+1+2)) hRate hf hVal hu.inner
  have hNearR := hTr (γ := γ) (e₁ := e₁) (e₂ := e₂)
    (f := fun x (v : ℝ × P) ↦ gpResidual ε T (u v.2) x v.1)
    ho hv hT hε hε₁ hd' (hg (n+1+2)) hRate hr hProd (fun v ht y hy ↦ by
    change r (tubeLocation ε γ e₁ e₂ v y,v.2) = Complex.exp (κ v y+logPart w (Ξ v) y) *
      (r (tubeLocation ε γ e₁ e₂ v y,v.2) / Complex.exp (κ v y+logPart w (Ξ v) y))
    rw [mul_comm,div_mul_cancel₀ _ (Complex.exp_ne_zero _)])
  have hγ : JetBound (n+2) (univ ×ˢ K) (uncurry γ) D := (hFam (hg _).curve).mono (le_max_right _ _)
  have hPer (v : ℝ × P) (hv : v ∈ K) := ((hg 0).periodic v hv).1
  let ζ : P → Field := fun _ _ _ ↦ 1
  have hOneJet : JetBound (n+1) S (uncurry (ambientPhase ζ)) 1 :=
    ((JetBound.const (N := n+1) (S := S) (1:ℝ)).mono (by rw [norm_one])).congr (fun _ _ ↦ rfl)
  have hOne : FarPhase.Bounds (n+1) S (uncurry (ambientPhase ζ)) (fun _ ↦ 1) :=
    FarPhase.Bounds.ofJetBound hOneJet
  have hAmp := (hExterior (V := V) (T := T) (ε := ε) (G := G) (γ := γ) (ζ := ζ)
    ho hv hT hG hlog hγ hPer hArea hOne).1
  let ψ := fun z : Ambient ↦ loopPhase L (γ · z.2) z.1
  let I := uncurry (ambientPhase (familyAmplitude ρ L T ε γ ζ))
  have hI : JetBound n S I (H*G*ε^2) := ⟨by positivity,hAmp.smooth,fun k hk z hz ↦
    (hAmp.bound k (by omega) z hz).trans (mul_le_of_le_one_right (by positivity) (weight_le_one z.1))⟩
  have Hloc (z : Ambient) (hz : z ∈ S') (j : ℕ) (hj : j ≤ n) :
      ‖iteratedFDerivWithin ℝ j (f ∘ A₀) S' z‖ ≤ C*B^n ∧
      ‖iteratedFDerivWithin ℝ j (r ∘ A₀) S' z‖ ≤ C*(G+B^(n+1))*ε^2 := by
    by_cases hn : ∃ s, ‖ε • z.1-γ s (scaleTime ε z.2)‖ < ε*R
    · constructor
      · exact (hNearU z hz hn j hj).trans (by
          rw [← mul_assoc]
          gcongr
          dsimp [C]; linarith)
      · refine (hNearR z hz hn j hj).trans ?_
        change J*(Z*(B₀*B^n)*(E*(B*ε^2))) ≤ _
        rw [show J*(Z*(B₀*B^n)*(E*(B*ε^2))) = (J*(Z*B₀*E))*B^(n+1)*ε^2 by rw [pow_succ]; ring]
        gcongr
        · dsimp [C]; linarith
        · linarith
    · let q := A₀ z
      have hq := hMap hz
      have hsep (s : ℝ) : ρ < ‖q.1-γ s q.2‖ := by
        have h := le_of_not_gt (fun he ↦ hn ⟨s,he⟩)
        rw [heR] at h
        change 2/3*ϱ < ‖ε • z.1-γ s (scaleTime ε z.2)‖
        linarith
      obtain ⟨O,hO,hqO,hsepO⟩ := TubeCutoff.separated_neighborhood hL hγ.smooth hPer (p := q) hq.2 hsep
      let S₀ := S ∩ O
      let S₁ := S' ∩ A₀ ⁻¹' O
      have hS₀ := hS.inter hO
      have hO' := hO.preimage A₀.continuous
      have hS₁ := hS'.inter hO'
      have hz₁ : z ∈ S₁ := ⟨hz,hqO⟩
      have hs : S₁ =ᶠ[𝓝 z] S' := by
        filter_upwards [hO'.mem_nhds hz₁.2] with y hy
        exact ⟨fun h ↦ h.1,fun h ↦ ⟨h,hy⟩⟩
      have hm : MapsTo A₀ S₁ S₀ := fun _ hx ↦ ⟨hMap hx.1,hx.2⟩
      have hψ := hPhase hKv hKu (hγ.of_le_order (by omega)) hPer hO (fun y hy s ↦ (hsepO y hy s).le)
      have hep : EqOn f ψ S₀ := fun y hy ↦ hu.outer _ hy.1.2.2 _ _ hy.1.2.1
        (fun s ↦ (hsepO y hy s).le)
      have heR : EqOn r (ψ * ((↑(-Complex.ofRealCLM) : ℝ → ℂ) ∘ I)) S₀ := by
        intro y hy
        have hOa : IsOpen ((fun v : ℝ³ × ℝ ↦ (v.1,v.2,y.2.2)) ⁻¹' O) :=
          hO.preimage (by fun_prop)
        have hGerm : uncurry (u y.2.2) =ᶠ[𝓝[(univ : Set ℝ³) ×ˢ Icc 0 T] (y.1,y.2.1)]
            uncurry (fun x t ↦ loopPhase L (γ · (t,y.2.2)) x) := by
          filter_upwards [nhdsWithin_le_nhds (hOa.mem_nhds hy.2),self_mem_nhdsWithin] with x hx hx'
          have hPt : (x.1,x.2,y.2.2) ∈ S₀ := ⟨⟨hx'.1,hx'.2,hy.1.2.2⟩,hx⟩
          exact hep hPt
        have hay (s : ℝ) : y.1 ≠ γ s y.2 :=
          sub_ne_zero.mp (norm_pos_iff.mp (hρ.trans (hsepO y hy s)))
        change gpResidual ε T (u y.2.2) y.1 y.2.1 = _
        rw [FarResidual.residual_congr hy.1.2.1 hGerm,slow_exterior_residual hL hT
          (family_slab_slice hγ.smooth hy.1.2.2) (fun t ht ↦ hPer (t,y.2.2) ⟨ht,hy.1.2.2⟩) hy.1.2.1 hay,
          regularImag_eq hρ (fun s t ↦ γ s (t,y.2.2)) (fun s ↦ (hsepO y hy s).le)]
        let W := ψ y
        let a := regularH |Real.log ε| (regularV ρ L (fun s t ↦ γ s (t,y.2.2)))
          (regularP ρ L (fun s t ↦ γ s (t,y.2.2)) (FarPhase.timeRate T (fun s t ↦ γ s (t,y.2.2)))) y.1 y.2.1
        change Complex.I*W*(Complex.I*((ε^2*a:ℝ):ℂ)) = W*(-((1*(ε^2*a):ℝ):ℂ))
        rw [one_mul,mul_comm Complex.I W,mul_assoc W,← mul_assoc Complex.I,Complex.I_mul_I]
        ring
      have hI' := (MotionFamily.jet_restrict hI hS₀ hS inter_subset_left).clm (-Complex.ofRealCLM) hS₀
      have hI'' : JetBound n S₀ ((↑(-Complex.ofRealCLM) : ℝ → ℂ) ∘ I) (H*G*ε^2) := by
        simpa only [norm_neg,Complex.ofRealCLM_norm,one_mul] using hI'
      have hR' := ((hψ.bilinear (ContinuousLinearMap.mul ℝ ℂ) hI'' hS₀).congr heR).affine A₀ hS₀ hS₁ hm hA₀
      rw [← iteratedFDerivWithin_congr_set (f := f ∘ A₀) hs,← iteratedFDerivWithin_congr_set (f := r ∘ A₀) hs]
      constructor
      · refine (((hψ.congr hep).affine A₀ hS₀ hS₁ hm hA₀).bound j hj z hz₁).trans ?_
        have hAC : A ≤ C := by dsimp [C]; linarith
        exact hAC.trans (le_mul_of_one_le_right (by linarith) (one_le_pow₀ hB))
      · refine (hR'.bound j hj z hz₁).trans ?_
        change Z*A*(H*G*ε^2) ≤ _
        rw [show Z*A*(H*G*ε^2) = (Z*A*H)*G*ε^2 by ring]
        gcongr
        · dsimp [C]; linarith
        · exact le_add_of_nonneg_right (by positivity)
  exact ⟨⟨by positivity,hf.comp A₀.contDiff.contDiffOn hMap,fun j hj z hz ↦ (Hloc z hz j hj).1⟩,
    ⟨by positivity,hr.comp A₀.contDiff.contDiffOn hMap,fun j hj z hz ↦ (Hloc z hz j hj).2⟩⟩

end GPFilament.FirstApproximationFamily

end
