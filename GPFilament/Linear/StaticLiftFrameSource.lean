/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.StaticLiftSourceNorms
import GPFilament.Linear.StaticLiftFrameRate
import GPFilament.Linear.StaticLiftLogSlope
import GPFilament.Linear.LiftStaticExteriorNormal
import GPFilament.Linear.LiftStaticAxialRates
import GPFilament.Linear.LiftEnergyCoreJets
import GPFilament.Linear.LiftStaticAxialPhase
import GPFilament.Linear.LiftTube
import GPFilament.Linear.LiftGramArea
import GPFilament.Linear.LiftStaticAngularBounds
import GPFilament.Linear.MovingCalculus

/-! # Core and exterior estimates for the frame source -/

@[expose] public noncomputable section

open Set Metric Function Filter
open scoped ContDiff InnerProductSpace Topology

namespace GPFilament.StaticLift

open LiftStatic LiftSize
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "Q" => ℝ × ℝ²

theorem normal_projection_le {w K B t} (H : IsStaticBackground w K B t) (s : ℝ) (v : ℝ³) :
    ‖(!₂[⟪v,B.e₁ s t⟫_ℝ,⟪v,B.e₂ s t⟫_ℝ] : ℝ²)‖ ≤ 2*‖v‖ := by
  let a := ⟪v,B.e₁ s t⟫_ℝ
  let b := ⟪v,B.e₂ s t⟫_ℝ
  have he₁ : ‖B.e₁ s t‖ = 1 := by
    simpa [EuclideanSpace.single] using H.tube.framed.normal_norm s (EuclideanSpace.single 0 (1:ℝ))
  have he₂ : ‖B.e₂ s t‖ = 1 := by
    simpa [EuclideanSpace.single] using H.tube.framed.normal_norm s (EuclideanSpace.single 1 (1:ℝ))
  have ha : |a| ≤ ‖v‖ := (abs_real_inner_le_norm _ _).trans_eq (by rw [he₁,mul_one])
  have hb : |b| ≤ ‖v‖ := (abs_real_inner_le_norm _ _).trans_eq (by rw [he₂,mul_one])
  have he : (!₂[a,b] : ℝ²) = EuclideanSpace.single 0 a + EuclideanSpace.single 1 b := by
    ext i
    fin_cases i <;> simp [EuclideanSpace.single]
  change ‖(!₂[a,b] : ℝ²)‖ ≤ _
  rw [he]
  refine (norm_add_le ..).trans ?_
  simpa only [PiLp.norm_single,Real.norm_eq_abs,two_mul] using add_le_add ha hb

theorem tangent_norm_from_chart {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {w K P B μ t} (H : IsLiftBackground w K P B μ t) {p : Q} (hp : ‖p.2‖ ≤ Regional.radius B)
    {f : Q → E} (hf : DifferentiableAt ℝ f p) {A D : ℝ} (_hA : 0 ≤ A) (_hD : 0 ≤ D)
    (hs : ‖deriv (fun s ↦ f (s,p.2)) p.1‖ ≤ A)
    (hn : ‖fderiv ℝ (fun y ↦ f (p.1,y)) p.2‖ ≤ D) :
    ‖along (tangentDirection B t) f p‖ ≤ 2*K*B.ε*(A+K*D*‖p.2‖) := by
  let g := inverseMetric B t p
  let α := frameConnection (B.e₁ · t) (B.e₂ · t) p.1
  have hK : 0 ≤ K := zero_le_one.trans (gram_background_K H)
  have hG := inverseMetric_bound H hp
  have hα : |α| ≤ K := H.connection p.1
  have hU : ‖along angularDirection f p‖ ≤ D*‖p.2‖ := by
    have hh := along_vertical_eq (g := fun s y ↦ f (s,y)) (p := p) (normalRotation p.2) hf
    change along angularDirection f p = _ at hh
    rw [hh]
    exact (((fderiv ℝ (fun y ↦ f (p.1,y)) p.2).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right hn (norm_nonneg _))).trans_eq (by rw [normalRotation_norm])
  have hX : ‖along (horizontal (B.e₁ · t) (B.e₂ · t)) f p‖ ≤ A+K*D*‖p.2‖ := by
    rw [horizontal_eq_axial_angular,along_sub_dir,along_smul_dir]
    refine (norm_sub_le ..).trans (add_le_add ?_ ?_)
    · have he := along_axialDirection_eq (f := f) (s := p.1) (y := p.2) hf
      rw [he]
      exact hs
    · rw [norm_smul,Real.norm_eq_abs]
      exact (mul_le_mul hα hU (norm_nonneg _) hK).trans_eq (by ring)
  change ‖along (fun q ↦ inverseMetric B t q • horizontal (B.e₁ · t) (B.e₂ · t) q) f p‖ ≤ _
  rw [along_smul_dir,norm_smul,Real.norm_of_nonneg hG.1.le]
  exact mul_le_mul hG.2.1 hX (norm_nonneg _) (by positivity [H.scales.2.2.2.1])

theorem spatial_norm_from_chart {w K P B μ t} (H : IsLiftBackground w K P B μ t) {p : Q}
    (hp : ‖p.2‖ ≤ Regional.radius B) {A D : ℝ} (hA : 0 ≤ A) (hD : 0 ≤ D)
    (hs : ‖deriv (fun s ↦ B.V (B.point t s p.2) t) p.1‖ ≤ A)
    (hn : ‖fderiv ℝ (fun y ↦ B.V (B.point t p.1 y) t) p.2‖ ≤ D) (v : ℝ³) :
    ‖fderiv ℝ (B.V · t) (B.point t p.1 p.2) v‖ ≤
      (2*K*B.ε*(A+K*D*‖p.2‖)+2*D)*‖v‖ := by
  let V := (B.V · t) ∘ uncurry (B.point t)
  let d := ⟪v,B.tangent t p.1⟫_ℝ
  let n : ℝ² := !₂[⟪v,B.e₁ p.1 t⟫_ℝ,⟪v,B.e₂ p.1 t⟫_ℝ]
  have Hs := H.toIsRateBackground.toIsStaticBackground
  have hf := (Regional.slice_smooth Hs).differentiable (by simp) (B.point t p.1 p.2)
  have hV : DifferentiableAt ℝ V p :=
    ((Regional.slice_smooth Hs).comp (Regional.point_smooth Hs)).differentiable (by simp) p
  have h := fderiv_pullbackDirection Hs hp hf v
  change fderiv ℝ V p (d • tangentDirection B t p + vertical n p) = _ at h
  rw [map_add,map_smul] at h
  rw [← h]
  refine (norm_add_le ..).trans ?_
  rw [norm_smul,Real.norm_eq_abs]
  have hd : |d| ≤ ‖v‖ :=
    (abs_real_inner_le_norm _ _).trans_eq (by rw [show ‖B.tangent t p.1‖ = 1 from H.tube.framed.norm_tangent _,mul_one])
  have hT := tangent_norm_from_chart H hp hV hA hD hs hn
  have hN := normal_projection_le Hs p.1 v
  have he := along_vertical_eq (g := fun s y ↦ V (s,y)) (p := p) n hV
  change fderiv ℝ V p (vertical n p) = _ at he
  rw [he]
  exact (add_le_add (mul_le_mul hd hT (norm_nonneg _) (norm_nonneg _))
    ((((fderiv ℝ (fun y ↦ V (p.1,y)) p.2).le_opNorm n).trans
      (mul_le_mul hn hN (norm_nonneg _) hD)))).trans_eq (by ring)

theorem core_field_jet {w : ℝ → ℝ} (hw : IsVortexProfile w) :
    ∃ C ≥ 0, ∀ {K P B μ t}, IsLiftBackground w K P B μ t →
      K*B.ε*|Real.log B.ε| ≤ 1 → ∀ s (y : ℝ²), ‖y‖ ≤ 2*B.r₁ →
        EnergyChartJet (fun s y ↦ B.V (B.point t s y) t) s y 2 C (1+2*max 0 K) := by
  obtain ⟨A,hA,hAB⟩ := lift_core_jet_bounds hw
  refine ⟨A+2,by positivity,?_⟩
  intro K P B μ t H hsmall s y hy
  let γ (s : ℝ) (y : ℝ²) := B.Θ s y t
  let f (s : ℝ) (y : ℝ²) := Complex.exp (Complex.I * (γ s y : ℂ)) * B.v s y t
  have Hs := H.toIsRateBackground.toIsStaticBackground
  have ht := Hs.scales.2.2.2.2.2.2.2.2
  have hyD : y ∈ ball (0:ℝ²) (Regional.radius B) := by
    rw [Regional.radius,LiftGeometry.radius_eq]
    exact mem_ball_zero_iff.mpr (by linarith [Hs.scales.2.2.2.2.2.1,Hs.scales.2.2.2.2.2.2.2.1])
  have hγN := (tube_slice_contDiffAt ht s isOpen_ball hyD H.tubeSmooth.1).differentiableAt (by simp)
  have hγA : DifferentiableAt ℝ (γ · y) s := by
    have hh : ContDiff ℝ ∞ (γ · y) := contDiffOn_univ.mp <|
      Hs.smooth.1.comp (contDiff_id.prodMk contDiff_const).contDiffOn (fun z hz ↦ ⟨hz,hyD⟩)
    exact hh.differentiable (by simp) s
  have hjet := H.coreJets 1 0 0 (by decide) (by decide) s y (mem_closedBall_zero_iff.mpr hy)
  have hgN : ‖fderiv ℝ (γ s) y‖ ≤ 1 := by
    have h := ((le_max_right _ _).trans hjet).trans hsmall
    simpa only [tubeJet,iteratedDerivWithin_zero,iteratedDeriv_zero,norm_iteratedFDeriv_one,
      Nat.one_ne_zero,ite_false,Nat.zero_le,ite_true] using h
  have hgA : ‖fderiv ℝ (γ · y) s‖ ≤ max 0 K := by
    rw [← norm_deriv_eq_norm_fderiv,Real.norm_eq_abs]
    exact (H.corePhase s y (mem_closedBall_zero_iff.mpr hy)).2.trans (le_max_right _ _)
  have hγ : EnergyChartJet γ s y ‖γ s y‖ 1 (max 0 K) :=
    ⟨⟨hγN,le_rfl,hgN⟩,⟨hγA,le_rfl,hgA⟩⟩
  have hP : ‖Complex.exp (Complex.I * (γ s y : ℂ))‖ ≤ 1 := by simp [Complex.norm_exp,Complex.mul_re]
  have h := ((hγ.ofReal.const_mul Complex.I).exp hP).mul (hAB H hsmall 0 s y hy).1
  have hf : EnergyChartJet f s y 2 (A+2) (1+2*max 0 K) := by
    simpa [f,Complex.norm_I,one_mul] using h
  have he (s : ℝ) (y : ℝ²) (hy : y ∈ ball (0:ℝ²) (Regional.radius B)) :
      f s y = B.V (B.point t s y) t := (Hs.field s y hy).symm
  exact ⟨hf.normal.congr (by filter_upwards [isOpen_ball.mem_nhds hyD] with z hz using he s z hz),
    hf.axial.congr (Filter.Eventually.of_forall (fun s ↦ he s y hyD))⟩

theorem frame_pairing_eq (z u : ℂ) (c : ℝ) :
    ⟪Complex.I*z, -(Complex.I*(c : ℂ)*u)⟫_ℝ = -c * Complex.normSq z * (u/z).re := by
  by_cases hz : z = 0
  · simp [hz]
  rw [Moving.real_inner_complex, Complex.div_re]
  simp only [Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im,
    Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
  field_simp [show Complex.normSq z ≠ 0 from fun h ↦ hz (Complex.normSq_eq_zero.mp h)]
  ring

theorem basis_frame_source_bound {w : ℝ → ℝ} (hw : IsVortexProfile w) (K : ℝ) (P : ℕ)
    (d : ℝ) (hd : 0 < d) (hd₁ : d ≤ 1/4) :
    ∃ C ≥ 0, ∀ {B μ t}, IsLiftBackground w K P B μ t → B.d = d → B.ε ≤ 1 →
      K*B.ε*|Real.log B.ε| ≤ 1 →
      (∀ i (p : Q), ‖p.2‖ ≤ 2*B.r₁ → ‖basisFrameSource B t i p‖ ≤ C*B.c) ∧
      (∀ i (p : Q), 2*B.r₁ ≤ ‖p.2‖ → p.2 ∈ ball 0 B.R →
        let V := B.V (B.point t p.1 p.2) t
        |⟪Complex.I*V,basisFrameSource B t i p⟫_ℝ| ≤ C*B.c/‖p.2‖^2 ∧
        |⟪V,basisFrameSource B t i p⟫_ℝ| ≤ C*B.c/‖p.2‖) := by
  obtain ⟨F,hF,hFB⟩ := frame_rate_bound K d hd (hd₁.trans (by norm_num))
  obtain ⟨G,hG,hGB⟩ := core_field_jet hw
  obtain ⟨A,hA,hAB⟩ := exterior_axial_first_bound hw K P
  obtain ⟨D,hD,hDB⟩ := exterior_normal_first_bound hw K P
  obtain ⟨E,hE,hEB⟩ := exterior_normal_log_bound hw K P
  let k := max 0 K
  let L := k*(4*(P.factorial : ℝ)*Real.exp 1)+4
  let U := Real.exp (k*(4*(P.factorial : ℝ)*Real.exp 1)+3)
  let C₀ := (2*k*(1+2*k+k*G*(2*k))+2*G)*F
  let C₁ := (2*k*(A+k*D)+2*D)*F
  let C₂ := (2*k*(L+k*E)+2*E)*F
  have hk : 0 ≤ k := le_max_left .. 
  have hL : 0 ≤ L := by dsimp only [L]; positivity
  have hU : 0 ≤ U := (Real.exp_pos _).le
  have hC₀ : 0 ≤ C₀ := by dsimp only [C₀]; positivity
  have hC₁ : 0 ≤ C₁ := by dsimp only [C₁]; positivity
  have hC₂ : 0 ≤ C₂ := by dsimp only [C₂]; positivity
  refine ⟨C₀ + U*C₁ + U^2*C₂, by positivity, ?_⟩
  intro B μ t H hBd he hsmall
  have hK : 0 ≤ K := zero_le_one.trans (gram_background_K H)
  have hk' : k = K := max_eq_right hK
  have hε := H.scales.2.2.2.1
  have hc : 0 ≤ B.c := by unfold FilamentData.c; positivity
  have hR : B.R < Regional.radius B := by
    have hR₀ := LiftGeometry.radius_pos H.toIsMovingTube
    rw [Regional.radius,LiftGeometry.radius_eq]
    linarith
  have hd' := hBd.trans_le hd₁
  have hd'' := hd'.trans (by norm_num : (1:ℝ)/4 ≤ 1)
  let v (i : Fin 2) (p : Q) :=
    derivWithin (fun τ ↦ B.normalField τ (fun _ ↦ EuclideanSpace.single i (1:ℝ))
      (B.point t p.1 p.2)) (Icc 0 B.T) t
  let W (p : Q) (z : ℝ³) := fderiv ℝ (B.V · t) (B.point t p.1 p.2) z
  have hSrc (i : Fin 2) (p : Q) : basisFrameSource B t i p = -(Complex.I*(B.c:ℂ)*W p (v i p)) := rfl
  have hNorm (i : Fin 2) (p : Q) : ‖basisFrameSource B t i p‖ = B.c*‖W p (v i p)‖ := by
    rw [hSrc,norm_neg,norm_mul,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hc]
  constructor
  · intro i p hp
    have hr : ‖p.2‖ ≤ 2*K := hp.trans (mul_le_mul_of_nonneg_left H.scales.2.2.2.2.2.2.1 (by norm_num))
    have hball : p.2 ∈ ball (0:ℝ²) B.R := mem_ball_zero_iff.mpr (hp.trans_lt (by
      linarith only [H.scales.2.2.2.2.2.1,H.scales.2.2.2.2.2.2.2.1]))
    have hJ := hGB H hsmall p.1 p.2 hp
    have hs : ‖deriv (fun s ↦ B.V (B.point t s p.2) t) p.1‖ ≤ 1+2*k := by
      rw [norm_deriv_eq_norm_fderiv]
      exact hJ.axial.gradient
    have hv : ‖v i p‖ ≤ F := hFB H hBd p.1 i p.2 hball
    have h := spatial_norm_from_chart H ((mem_ball_zero_iff.mp hball).le.trans hR.le)
      (by positivity : 0 ≤ 1+2*k) hG hs hJ.normal.gradient (v i p)
    have h₀ : ‖W p (v i p)‖ ≤ C₀ := by
      have hB : 2*K*B.ε*(1+2*k+K*G*‖p.2‖)+2*G ≤ 2*k*(1+2*k+k*G*(2*k))+2*G := by
        rw [hk']
        calc
          _ ≤ 2*K*1*(1+2*K+K*G*(2*K))+2*G := by gcongr
          _ = _ := by ring
      exact h.trans (mul_le_mul hB hv (norm_nonneg _) (by positivity))
    rw [hNorm]
    have h₁ : C₀ ≤ C₀ + U*C₁ + U^2*C₂ := by nlinarith only [mul_nonneg hU hC₁, mul_nonneg (sq_nonneg U) hC₂]
    exact (mul_le_mul_of_nonneg_left (h₀.trans h₁) hc).trans_eq (mul_comm _ _)
  · intro i p hp hy
    let r := ‖p.2‖
    let V := B.V (B.point t p.1 p.2) t
    have hr : B.r₁ ≤ r := by dsimp only [r]; linarith only [hp,H.scales.2.2.2.2.2.1]
    have hr₀ := zero_lt_one.trans_le (H.scales.2.2.2.2.2.1.trans hr)
    have hrR := (mem_ball_zero_iff.mp hy).le
    have hεr : B.ε ≤ 1/r := by
      apply (le_div_iff₀ hr₀).2
      -- The actual tube scale retains the factor d.
      have hRε : B.ε * B.R = 4*B.d := by rw [FilamentData.R]; field_simp [hε.ne']
      exact (mul_le_mul_of_nonneg_left hrR hε.le).trans (hRε.trans_le (by linarith))
    have hv : ‖v i p‖ ≤ F := hFB H hBd p.1 i p.2 hy
    have hhp := hrR.trans hR.le
    have hu : ‖V‖ ≤ U := by simpa only [U,hk'] using exterior_field_upper hw H hd'' he p.1 hr hrR
    have hs := hAB H hd' he p.1 p.2 hr hrR
    have hn := hDB H hd'' he p.1 p.2 hr hy
    have hW : ‖W p (v i p)‖ ≤ C₁/r := by
      refine (spatial_norm_from_chart H hhp hA (div_nonneg hD hr₀.le) hs hn (v i p)).trans ?_
      change _ ≤ C₁/r
      have hEq : D / r * r = D := div_mul_cancel₀ _ hr₀.ne'
      rw [mul_assoc K, hEq]
      have hmul := mul_le_mul_of_nonneg_left hεr (show 0 ≤ 2*K by positivity)
      calc
        _ ≤ (2*K*(1/r)*(A+K*D)+2*(D/r))*F :=
          mul_le_mul (add_le_add (mul_le_mul_of_nonneg_right hmul (by positivity)) le_rfl) hv
            (norm_nonneg _) (by positivity)
        _ = _ := by dsimp only [C₁]; rw [hk']; ring
    have hLog : |(W p (v i p)/V).re| ≤ C₂/r^2 := by
      have hAx : |(deriv (fun s ↦ B.V (B.point t s p.2) t) p.1/V).re| ≤ L/r := by
        simpa only [L,hk'] using exterior_axial_log_re hw H hd'' he p.1 hr hrR
      refine (real_log_slope_bound H hhp (div_nonneg hE (sq_nonneg r))
        (div_nonneg hL hr₀.le) (hEB H hd'' he p.1 p.2 hr hy).1 hAx (v i p)).trans ?_
      have hEq : E / r^2 * r = E/r := by field_simp [hr₀.ne']
      rw [mul_assoc K,hEq]
      have hmul := mul_le_mul_of_nonneg_left hεr (show 0 ≤ 2*K by positivity)
      calc
        _ ≤ (2*K*(1/r)*(L/r+K*(E/r))+2*(E/r^2))*F :=
          mul_le_mul (add_le_add (mul_le_mul_of_nonneg_right hmul (by positivity)) le_rfl) hv
            (norm_nonneg _) (by positivity)
        _ = _ := by dsimp only [C₂]; rw [hk']; ring
    constructor
    · rw [hSrc,frame_pairing_eq,abs_mul,abs_mul,abs_neg,abs_of_nonneg hc,
        abs_of_nonneg (Complex.normSq_nonneg _),Complex.normSq_eq_norm_sq]
      have hsq : ‖V‖^2 ≤ U^2 := pow_le_pow_left₀ (norm_nonneg _) hu 2
      calc
        _ ≤ (B.c * U^2) * (C₂/r^2) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hsq hc) hLog (abs_nonneg _) (by positivity)
        _ = (U^2*C₂)*B.c/r^2 := by ring
        _ ≤ _ := by gcongr; linarith only [hC₀,mul_nonneg hU hC₁]
    · refine (abs_real_inner_le_norm _ _).trans ?_
      rw [hNorm]
      calc
        _ ≤ U*(B.c*(C₁/r)) := mul_le_mul hu (mul_le_mul_of_nonneg_left hW hc) (by positivity) hU
        _ = (U*C₁)*B.c/r := by ring
        _ ≤ _ := by gcongr; linarith only [hC₀,mul_nonneg (sq_nonneg U) hC₂]

end GPFilament.StaticLift

end
