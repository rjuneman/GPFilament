/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Phase.SpatialKernel
public import GPFilament.Phase.Geometry

/-! # Uniform mixed derivative estimates for the subtracted Biot–Savart kernel -/

@[expose] public noncomputable section

open Set Filter MeasureTheory Function
open scoped Topology ContDiff InnerProductSpace Interval

namespace GPFilament.PhaseKernel

open NormalKernel (columns columns_apply)

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

theorem normalizedModel_lower (Z T : ℝ³) (h : ℝ) :
    (‖Z‖ + |h| * ‖T‖) / 2 ≤ normalizedModel h Z T := by
  unfold normalizedModel
  apply (sq_le_sq₀ (by positivity : 0 ≤ (‖Z‖ + |h| * ‖T‖) / 2) (Real.sqrt_nonneg _)).mp
  rw [Real.sq_sqrt (by positivity),← sq_abs h]
  nlinarith [sq_nonneg (‖Z‖ - |h| * ‖T‖)]

theorem spatial_average_jetBound {K : Set P} {f : ℝ → P → ℝ³} {N : ℕ} {C : ℝ}
    (hK : Convex ℝ K) (hu : UniqueDiffOn ℝ K)
    (hf : JetBound N (univ ×ˢ K) (uncurry f) C) (k : ℕ) (h : ℝ) :
    JetBound N (univ ×ˢ K) (fun p : ℝ × P ↦ weightedAverage (f · p.2) k p.1 h) C := by
  have H := weightedAverage_family_smooth hK hu hf.smooth k
  let A (p : ℝ × P) : (ℝ × P) × ℝ := (p,h)
  have hc : ContDiff ℝ ∞ A := contDiff_id.prodMk contDiff_const
  refine ⟨hf.nonneg,H.comp hc.contDiffOn (fun p hp ↦ ⟨hp,mem_univ _⟩),?_⟩
  intro i hi x hx
  exact weightedAverage_family_bound hK hu hf.smooth k i hf.nonneg (hf.bound i hi) h x hx

theorem lift_jetBound {K : Set P} {V : Set ℝ²} {f : ℝ × P → ℝ³} {N : ℕ} {C : ℝ}
    (hu : UniqueDiffOn ℝ K) (hV : IsOpen V) (hf : JetBound N (univ ×ˢ K) f C) :
    JetBound N ((univ ×ˢ K) ×ˢ V) (fun p : (ℝ × P) × ℝ² ↦ f p.1) C := by
  let A : ((ℝ × P) × ℝ²) →L[ℝ] (ℝ × P) := ContinuousLinearMap.fst ℝ (ℝ × P) ℝ²
  have hA : ‖A‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro w
    change ‖w.1‖ ≤ 1*‖w‖
    rw [one_mul,Prod.norm_def]
    exact le_max_left _ _
  exact hf.affine A.toContinuousAffineMap (uniqueDiffOn_univ.prod hu)
    ((uniqueDiffOn_univ.prod hu).prod hV.uniqueDiffOn) (fun _ hx ↦ hx.1) hA

private theorem normalized_coordinate_bound {K : Set P} {V : Set ℝ²} {N : ℕ}
    (hu : UniqueDiffOn ℝ K) (hV : IsOpen V) (hVb : ∀ w ∈ V, ‖w‖ ≤ 1)
    (z : ℝ²) (hz : ‖z‖ ≤ 1) (j : Fin 2) :
    JetBound N ((univ ×ˢ K) ×ˢ V) (fun p : (ℝ × P) × ℝ² ↦ (z+p.2) j) 2 := by
  let A : ((ℝ × P) × ℝ²) →L[ℝ] ℝ :=
    (EuclideanSpace.proj j : ℝ² →L[ℝ] ℝ).comp (ContinuousLinearMap.snd ℝ _ _)
  have hA : ‖A‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro w
    change ‖w.2 j‖ ≤ 1*‖w‖
    rw [one_mul,Prod.norm_def]
    exact (PiLp.norm_apply_le _ _).trans (le_max_right _ _)
  have hS : UniqueDiffOn ℝ (((univ : Set ℝ) ×ˢ K) ×ˢ V) := (uniqueDiffOn_univ.prod hu).prod hV.uniqueDiffOn
  have hx : ∀ p : (ℝ × P) × ℝ², p ∈ (univ ×ˢ K) ×ˢ V → ‖A p‖ ≤ 1 :=
    fun p hp ↦ (PiLp.norm_apply_le p.2 j).trans (hVb p.2 hp.2)
  have Hb := (JetBound.const (N := N) (S := (univ ×ˢ K) ×ˢ V) (z j)).add
    (JetBound.linear A hS hA hx) hS
  have H := Hb.mono (show ‖z j‖ + 1 ≤ 2 by
    linarith [(PiLp.norm_apply_le z j).trans hz])
  exact H.congr (fun _ _ ↦ rfl)

/-- Uniform jet bounds on the data entering the finite-dimensional kernel. -/
theorem localData_jetBound {M : ℕ → ℝ} {N : ℕ} (a : ℝ) (_ha : 0 ≤ a) :
    ∃ B ≥ 0, ∀ {K : Set P} {V : Set ℝ²} {γ e₁ e₂ : ℝ → P → ℝ³},
    Convex ℝ K → UniqueDiffOn ℝ K → IsOpen V → (∀ w ∈ V, ‖w‖ ≤ 1) →
    IsBoundedFamily (N+3) M K γ → IsBoundedFamily (N+3) M K e₁ → IsBoundedFamily (N+3) M K e₂ →
    ∀ (z : ℝ²) (h e : ℝ), ‖z‖ ≤ 1 → |h/e| ≤ 1 → |e| ≤ a →
      JetBound N ((univ ×ˢ K) ×ˢ V) (fun p : (ℝ × P) × ℝ² ↦
        (e,h/e, columns (e₁ p.1.1 p.1.2) (e₂ p.1.1 p.1.2) (z+p.2),
          deriv (γ · p.1.2) p.1.1,deriv (deriv (γ · p.1.2)) p.1.1,
          weightedAverage (deriv (deriv (deriv (γ · p.1.2)))) 1 p.1.1 h,
          -((1/2:ℝ) • weightedAverage (deriv (deriv (deriv (γ · p.1.2)))) 2 p.1.1 h))) B := by
  obtain ⟨C,hC,hb⟩ := boundedFamily_jetBound (H := P) (E := ℝ³) (N+3) M
  let B : ℝ →L[ℝ] ℝ³ →L[ℝ] ℝ³ := ContinuousLinearMap.lsmul ℝ ℝ
  let D := ‖B‖*(2:ℝ)^N*2*C
  refine ⟨max a (max 1 (max (D+D) C)),by positivity,?_⟩
  intro K V γ e₁ e₂ hK hu hV hVb hγ h₁ h₂ z h e hz hh he
  let S : Set ((ℝ × P) × ℝ²) := (univ ×ˢ K) ×ˢ V
  have hs : UniqueDiffOn ℝ S := (uniqueDiffOn_univ.prod hu).prod hV.uniqueDiffOn
  have hT := spatial_jetBound hu (hb hγ)
  have hQ := spatial_jetBound hu hT
  have hQ' := spatial_jetBound hu hQ
  have ha₁ := lift_jetBound hu hV ((hb h₁).of_le_order (by omega : N ≤ N+3))
  have ha₂ := lift_jetBound hu hV ((hb h₂).of_le_order (by omega : N ≤ N+3))
  have hZ₁ := (normalized_coordinate_bound (N := N) hu hV hVb z hz 0).bilinear B ha₁ hs
  have hZ₂ := (normalized_coordinate_bound (N := N) hu hV hVb z hz 1).bilinear B ha₂ hs
  have hZ := (hZ₁.add hZ₂ hs).congr
    (g := fun p : (ℝ × P) × ℝ² ↦ columns (e₁ p.1.1 p.1.2) (e₂ p.1.1 p.1.2) (z+p.2))
    (fun p _ ↦ columns_apply _ _ _)
  have hU := lift_jetBound hu hV (spatial_average_jetBound hK hu hQ' 1 h)
  have hW := lift_jetBound hu hV (spatial_average_jetBound hK hu hQ' 2 h)
  let A := (-(1/2:ℝ)) • ContinuousLinearMap.id ℝ ℝ³
  have hAnorm : ‖A‖ ≤ 1 := by
    dsimp only [A]
    rw [norm_smul]
    exact (mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le (norm_nonneg _)).trans (by norm_num)
  have hW' := (hW.clm A hs).mono (mul_le_of_le_one_left hC hAnorm)
  have hblock := (lift_jetBound hu hV (hT.of_le_order (by omega : N ≤ N+2))).pair
    ((lift_jetBound hu hV (hQ.of_le_order (by omega : N ≤ N+1))).pair (hU.pair hW' hs) hs) hs
  have hblock' := hblock.mono (show max C (max C (max C C)) ≤ C by simp)
  have hl := (JetBound.const (N := N) (S := S) e).mono (by simpa only [Real.norm_eq_abs] using he)
  have hh' := (JetBound.const (N := N) (S := S) (h/e)).mono (by simpa only [Real.norm_eq_abs] using hh)
  have hres := hl.pair (hh'.pair (hZ.pair hblock' hs) hs) hs
  refine hres.congr ?_
  intro p hp
  have hA (w : ℝ³) : A w = -((1/2:ℝ) • w) := by
    change (-(1/2:ℝ)) • w = _
    rw [neg_smul]
  dsimp only [uncurry,Function.comp_apply]
  rw [hA]

set_option maxHeartbeats 4000000 in
/-- The subtracted spatial kernel is an order-zero symbol. The axis is included when
the source point is distinct from the evaluation point. -/
theorem spatialRest_uniform {L m : ℝ} (hL : 0 < L) (hm : 0 < m) (M : ℕ → ℝ) :
    ∃ ρ > 0, ρ ≤ 1 ∧ ∀ N, ∃ B ≥ 0, ∀ {K : Set P} {lam : P → ℝ} {γ e₁ e₂ : ℝ → P → ℝ³},
    Convex ℝ K → UniqueDiffOn ℝ K → IsTubeFamily L (N+3) M m K lam γ e₁ e₂ →
    ∀ n k, n+k ≤ N → ∀ s v, v ∈ K → ∀ (z : ℝ²) (h : ℝ),
      ‖z‖ < ρ → |h| ≤ L/2 → 0 < ‖z‖+|h| →
      (‖z‖+|h|)^k *
        ‖iteratedFDerivWithin ℝ n
          (fun p : ℝ × P ↦ iteratedFDeriv ℝ k
            (fun w ↦ spatialRest (γ · p.2) (e₁ · p.2) (e₂ · p.2) p.1 w h) z)
          (univ ×ˢ K) (s,v)‖ ≤ B ∧
      (n+1 ≤ N → (‖z‖+|h|) *
        ‖fderiv ℝ (fun w : ℝ² ↦ iteratedFDerivWithin ℝ n
          (fun p : ℝ × P ↦ spatialRest (γ · p.2) (e₁ · p.2) (e₂ · p.2) p.1 w h)
          (univ ×ˢ K) (s,v)) z‖ ≤ B) := by
  obtain ⟨ρ₀,hρ₀,hsep⟩ := tube_distance (P := P) hL hm M
  let ρ := min ρ₀ 1
  let ε := min m 1 / 8
  have hε : 0 < ε := div_pos (lt_min hm zero_lt_one) (by norm_num)
  refine ⟨ρ,lt_min hρ₀ zero_lt_one,min_le_right _ _,?_⟩
  intro N
  obtain ⟨D,hD,hdata⟩ := localData_jetBound (P := P) (M := M) (N := N)
    (1+L/2) (by positivity)
  obtain ⟨B,hB,hout⟩ := normalized_local_bound (H := (ℝ × P) × ℝ²) N hD hε
  refine ⟨B,hB,?_⟩
  intro K lam γ e₁ e₂ hK hu hf n k hnk s v hv z h hz hh he
  let e := ‖z‖+|h|
  let V : Set ℝ² := {w | ‖w‖ < ρ} ∩ Metric.ball z (e/2)
  let A := dilateAt e z
  let U := A ⁻¹' V
  have hV : IsOpen V := (isOpen_lt continuous_norm continuous_const).inter Metric.isOpen_ball
  have hU : IsOpen U := hV.preimage A.continuous
  have hzV : z ∈ V := ⟨hz,Metric.mem_ball_self (half_pos he)⟩
  have h₀ : (0 : ℝ²) ∈ U := by change z+e • (0:ℝ²) ∈ V; simpa using hzV
  have hUb (w : ℝ²) (hw : w ∈ U) : ‖w‖ ≤ 1 := by
    have H := (show A w ∈ V from hw).2
    rw [Metric.mem_ball,dist_eq_norm] at H
    change ‖z+e • w-z‖ < e/2 at H
    rw [add_sub_cancel_left,norm_smul,Real.norm_of_nonneg he.le] at H
    have H' : e * ‖w‖ < e * (1/2) := by convert H using 1; ring
    exact ((mul_lt_mul_iff_right₀ he).mp H').le.trans (by norm_num)
  have he' : |e| ≤ 1+L/2 := by rw [abs_of_pos he]; exact add_le_add (hz.le.trans (min_le_right _ _)) hh
  have hh' : |h/e| ≤ 1 := by
    rw [abs_div,abs_of_pos he,div_le_one he]
    exact le_add_of_nonneg_left (norm_nonneg _)
  have hz' : ‖e⁻¹ • z‖ ≤ 1 := by
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr he.le),inv_mul_eq_div,div_le_one he]
    exact le_add_of_nonneg_right (abs_nonneg _)
  let f (p : (ℝ × P) × ℝ²) := localData (γ · p.1.2) (e₁ · p.1.2) (e₂ · p.1.2) p.1.1 (A p.2) h e
  have hb : JetBound N ((univ ×ˢ K) ×ˢ U) f D := by
    apply (hdata hK hu hU hUb hf.curve hf.fst hf.snd (e⁻¹ • z) h e hz' hh' he').congr
    intro p hp
    have H : e⁻¹ • A p.2 = e⁻¹ • z + p.2 := by
      change e⁻¹ • (z+e • p.2) = _
      rw [smul_add,smul_smul,inv_mul_cancel₀ he.ne',one_smul]
    simp only [f,localData,← map_smul,H]
  have hlower (p : (ℝ × P) × ℝ²) (hp : p ∈ (univ ×ˢ K) ×ˢ U) :
      ε ≤ radiusAt (f p) ∧ ε ≤ modelAt (f p) := by
    have hap : A p.2 ∈ V := hp.2
    have hhV : ‖A p.2-z‖ < e/2 := by simpa only [Metric.mem_ball,dist_eq_norm] using hap.2
    have hc : ‖z‖ ≤ ‖A p.2‖ + ‖A p.2-z‖ := by
      simpa only [show A p.2 + -(A p.2-z) = z by abel,norm_neg] using norm_add_le (A p.2) (-(A p.2-z))
    have hsum : e/2 ≤ ‖A p.2‖ + |h| := by
      change (‖z‖+|h|)/2 ≤ _
      linarith
    have hm' : min m 1 * (‖A p.2‖+|h|) ≤ ‖A p.2‖+m*|h| := by
      rw [mul_add]
      exact add_le_add (mul_le_of_le_one_left (norm_nonneg _) (min_le_right _ _))
        (mul_le_mul_of_nonneg_right (min_le_left _ _) (abs_nonneg _))
    have H : e*ε ≤ (‖A p.2‖+m*|h|)/4 := by
      have hh' := mul_le_mul_of_nonneg_left hsum (show 0 ≤ min m 1 by positivity)
      dsimp only [ε]
      nlinarith
    have hf' := hf.framed p.1.2 hp.1.2
    have hdist := hsep (show 2 ≤ N+3 by omega) hu hf p.1.1 p.1.2 hp.1.2 (A p.2)
      (hap.1.trans_le (min_le_left _ _)) h hh
    have hdist' := offset_eq hf' p.1.1 (A p.2) h he
    rw [hdist',norm_smul,Real.norm_of_nonneg he.le] at hdist
    refine ⟨(mul_le_mul_iff_right₀ he).mp (H.trans hdist),?_⟩
    have hspeed := chord_speed_lower hL hf hp.1.2 p.1.1
    have hnorm := normalizedModel_lower (columns (e₁ p.1.1 p.1.2) (e₂ p.1.1 p.1.2) (A p.2))
      (deriv (γ · p.1.2) p.1.1) h
    rw [columns_apply,hf'.normal_norm,hf'.speed,model_scale _ _ h he] at hnorm
    have H' : e*ε ≤ (‖A p.2‖ + |h| * lam p.1.2)/2 := by
      nlinarith [mul_le_mul_of_nonneg_right hspeed (abs_nonneg h),norm_nonneg (A p.2),
        mul_nonneg hm.le (abs_nonneg h)]
    exact (mul_le_mul_iff_right₀ he).mp (H'.trans hnorm)
  have hJ := hout ((uniqueDiffOn_univ.prod hu).prod hU.uniqueDiffOn) hb hlower
  let G (p : (ℝ × P) × ℝ²) := spatialRest (γ · p.1.2) (e₁ · p.1.2) (e₂ · p.1.2) p.1.1 p.2 h
  have hEq : EqOn (fun p : (ℝ × P) × ℝ² ↦ G (p.1,A p.2)) (localAt ∘ f)
      ((univ ×ˢ K) ×ˢ U) := by
    intro p hp
    have H := hlower p hp
    have hr : 0 < ‖tubePoint (γ · p.1.2) (e₁ · p.1.2) (e₂ · p.1.2) p.1.1 (A p.2) -
        γ (p.1.1+h) p.1.2‖ := by
      rw [offset_eq (hf.framed _ hp.1.2) _ _ _ he,norm_smul,Real.norm_of_nonneg he.le]
      exact mul_pos he (hε.trans_le H.1)
    have hd : 0 < normalizedModel h (columns (e₁ p.1.1 p.1.2) (e₂ p.1.1 p.1.2) (A p.2))
        (deriv (γ · p.1.2) p.1.1) := by
      rw [model_scale _ _ h he]
      exact mul_pos he (hε.trans_le H.2)
    exact spatialRest_eq (hf.framed _ hp.1.2) _ _ _ he hr hd
  -- Transfer smoothness through the invertible normal dilation.
  let inv (q : (ℝ × P) × ℝ²) := (q.1,e⁻¹ • (q.2-z))
  have hi : ContDiff ℝ ∞ inv := by unfold inv; fun_prop
  have hleft (w : ℝ²) : A (e⁻¹ • (w-z)) = w := by
    change z+e • (e⁻¹ • (w-z)) = _
    rw [smul_smul,mul_inv_cancel₀ he.ne',one_smul]
    abel
  have hmaps : MapsTo inv ((univ ×ˢ K) ×ˢ V) ((univ ×ˢ K) ×ˢ U) := by
    intro q hq
    refine ⟨hq.1,?_⟩
    change A (e⁻¹ • (q.2-z)) ∈ V
    rw [hleft]
    exact hq.2
  have hs : ContDiffOn ℝ ∞ G ((univ ×ˢ K) ×ˢ V) := by
    refine ((hJ.smooth.congr hEq).comp hi.contDiffOn hmaps).congr ?_
    intro p _
    change G p = G (p.1,A (e⁻¹ • (p.2-z)))
    rw [hleft]
  have hp : (s,v) ∈ (univ : Set ℝ) ×ˢ K := ⟨mem_univ _,hv⟩
  have H := scaled_mixed_bound (S := (univ : Set ℝ) ×ˢ K) (f := G) (p := (s,v))
    (uniqueDiffOn_univ.prod hu) hV hp hzV hs n k he
  have hp0 : ((s,v),(0:ℝ²)) ∈ (univ ×ˢ K) ×ˢ U := ⟨hp,h₀⟩
  have Hjet (i : ℕ) (hi : i ≤ N) :
      ‖iteratedFDerivWithin ℝ i (fun q : (ℝ × P) × ℝ² ↦ G (q.1,A q.2))
        ((univ ×ˢ K) ×ˢ U) ((s,v),0)‖ ≤ B := by
    rw [hEq.iteratedFDerivWithin i hp0]
    exact hJ.bound i hi _ hp0
  refine ⟨H.trans (Hjet _ hnk),fun hn ↦ ?_⟩
  have H' := scaled_reverse_bound (S := (univ : Set ℝ) ×ˢ K) (f := G) (p := (s,v))
    (uniqueDiffOn_univ.prod hu) hV hp hzV hs n he
  exact H'.trans (Hjet _ hn)

/-- Smooth local Taylor data in the observation variables and source offset. -/
theorem localData_smooth_domain {L m ρ : ℝ} {M : ℕ → ℝ} {N : ℕ}
    {K : Set P} {lam : P → ℝ} {γ e₁ e₂ : ℝ → P → ℝ³}
    (hK : Convex ℝ K) (hu : UniqueDiffOn ℝ K) (hf : IsTubeFamily L N M m K lam γ e₁ e₂)
    (hsep : ∀ s v, v ∈ K → ∀ (z : ℝ²), ‖z‖ < ρ → ∀ h, |h| ≤ L/2 →
      0 < ‖z‖+|h| → 0 < ‖tubePoint (γ · v) (e₁ · v) (e₂ · v) s z-γ (s+h) v‖) :
    ContDiffOn ℝ ∞ (fun p : ((ℝ × P) × ℝ²) × ℝ ↦ localData (γ · p.1.1.2) (e₁ · p.1.1.2) (e₂ · p.1.1.2) p.1.1.1 p.1.2 p.2 1)
      {p : ((ℝ × P) × ℝ²) × ℝ | p.1.1.2 ∈ K ∧ ‖p.1.2‖ < ρ ∧ |p.2| ≤ L/2 ∧ 0 < ‖p.1.2‖ + |p.2|} ∧
    MapsTo (fun p : ((ℝ × P) × ℝ²) × ℝ ↦ localData (γ · p.1.1.2) (e₁ · p.1.1.2) (e₂ · p.1.1.2) p.1.1.1 p.1.2 p.2 1)
      {p : ((ℝ × P) × ℝ²) × ℝ | p.1.1.2 ∈ K ∧ ‖p.1.2‖ < ρ ∧ |p.2| ≤ L/2 ∧ 0 < ‖p.1.2‖ + |p.2|} localDomain := by
  let H := ((ℝ × P) × ℝ²) × ℝ
  let S : Set H := {p | p.1.1.2 ∈ K ∧ ‖p.1.2‖ < ρ ∧ |p.2| ≤ L/2 ∧ 0 < ‖p.1.2‖ + |p.2|}
  let f (p : H) := localData (γ · p.1.1.2) (e₁ · p.1.1.2) (e₂ · p.1.1.2) p.1.1.1 p.1.2 p.2 1
  let T (s : ℝ) (v : P) := deriv (γ · v) s
  let Q (s : ℝ) (v : P) := deriv (T · v) s
  let W (s : ℝ) (v : P) := deriv (Q · v) s
  have Hq : ContDiffOn ℝ ∞ (uncurry T) (univ ×ˢ K) := spatial_deriv_smooth hu hf.curve.smooth
  have Hqq : ContDiffOn ℝ ∞ (uncurry Q) (univ ×ˢ K) := spatial_deriv_smooth hu Hq
  have Hqqq : ContDiffOn ℝ ∞ (uncurry W) (univ ×ˢ K) := spatial_deriv_smooth hu Hqq
  have ha (k : ℕ) := weightedAverage_family_smooth hK hu Hqqq k
  let base (p : H) := p.1.1
  let avg (p : H) := (p.1.1,p.2)
  have hc : ContDiff ℝ ∞ base := contDiff_fst.fst
  have hc' : ContDiff ℝ ∞ avg := contDiff_fst.fst.prodMk contDiff_snd
  have hc₀ : MapsTo base S (univ ×ˢ K) := fun _ h ↦ ⟨mem_univ _,h.1⟩
  have hc₁ : MapsTo avg S ((univ ×ˢ K) ×ˢ univ) := fun _ h ↦ ⟨⟨mem_univ _,h.1⟩,mem_univ _⟩
  have h₁ := hf.fst.smooth.comp hc.contDiffOn hc₀
  have h₂ := hf.snd.smooth.comp hc.contDiffOn hc₀
  have compCoord (i : Fin 2) : ContDiff ℝ ∞ (fun p : H ↦ p.1.2 i) :=
    (EuclideanSpace.proj i : ℝ² →L[ℝ] ℝ).contDiff.comp contDiff_fst.snd
  have hZ : ContDiffOn ℝ ∞ (fun p : H ↦ columns (e₁ p.1.1.1 p.1.1.2) (e₂ p.1.1.1 p.1.1.2) p.1.2) S := by
    simp only [columns_apply]
    exact ((compCoord 0).contDiffOn.smul h₁).add ((compCoord 1).contDiffOn.smul h₂)
  have hData : ContDiffOn ℝ ∞ f S := by
    have hT := Hq.comp hc.contDiffOn hc₀
    have hQ := Hqq.comp hc.contDiffOn hc₀
    have hU := (ha 1).comp hc'.contDiffOn hc₁
    have hW := ((ha 2).comp hc'.contDiffOn hc₁).const_smul (-(1/2:ℝ))
    have hE : ContDiffOn ℝ ∞ (fun _ : H ↦ (1:ℝ)) S := contDiffOn_const
    refine (hE.prodMk (contDiffOn_snd.prodMk (hZ.prodMk (hT.prodMk (hQ.prodMk (hU.prodMk hW)))))).congr ?_
    intro p hp
    simp [f,localData,base,avg,T,Q,W,neg_smul,uncurry]
  have hmain (p : H) (hp : p ∈ S) :
      0 < ‖tubePoint (γ · p.1.1.2) (e₁ · p.1.1.2) (e₂ · p.1.1.2) p.1.1.1 p.1.2-γ (p.1.1.1+p.2) p.1.1.2‖ :=
    hsep p.1.1.1 p.1.1.2 hp.1 p.1.2 hp.2.1 p.2 hp.2.2.1 hp.2.2.2
  have hdom : MapsTo f S localDomain := by
    intro p hp
    have H := hmain p hp
    rw [offset_eq (hf.framed _ hp.1) _ _ _ zero_lt_one,norm_smul,norm_one,one_mul] at H
    refine ⟨H,?_⟩
    change 0 < normalizedModel (p.2/1)
      ((1:ℝ)⁻¹ • columns (e₁ p.1.1.1 p.1.1.2) (e₂ p.1.1.1 p.1.1.2) p.1.2) (deriv (γ · p.1.1.2) p.1.1.1)
    rw [div_one,inv_one,one_smul,normalizedModel,columns_apply,(hf.framed _ hp.1).normal_norm,
      (hf.framed _ hp.1).speed]
    apply Real.sqrt_pos.mpr
    by_cases hz : 0 < ‖p.1.2‖
    · positivity
    · have hhh : 0 < |p.2| := by linarith [hp.2.2.2]
      exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos
        (sq_pos_of_ne_zero (abs_ne_zero.mp hhh.ne')) (sq_pos_of_ne_zero (hf.framed _ hp.1).pos.ne'))
  exact ⟨hData,hdom⟩

/-- Joint smoothness in the observation variables and source offset away from the pole,
including axial observations at nonzero offsets. -/
theorem spatialRest_smooth {L m ρ : ℝ} {M : ℕ → ℝ} {N : ℕ}
    {K : Set P} {lam : P → ℝ} {γ e₁ e₂ : ℝ → P → ℝ³}
    (hK : Convex ℝ K) (hu : UniqueDiffOn ℝ K) (hf : IsTubeFamily L N M m K lam γ e₁ e₂)
    (hsep : ∀ s v, v ∈ K → ∀ (z : ℝ²), ‖z‖ < ρ → ∀ h, |h| ≤ L/2 →
      0 < ‖z‖+|h| → 0 < ‖tubePoint (γ · v) (e₁ · v) (e₂ · v) s z-γ (s+h) v‖) :
    ContDiffOn ℝ ∞
      (fun p : ((ℝ × P) × ℝ²) × ℝ ↦
        spatialRest (γ · p.1.1.2) (e₁ · p.1.1.2) (e₂ · p.1.1.2) p.1.1.1 p.1.2 p.2)
      {p | p.1.1.2 ∈ K ∧ ‖p.1.2‖ < ρ ∧ |p.2| ≤ L/2 ∧ 0 < ‖p.1.2‖ + |p.2|} := by
  obtain ⟨hData,hdom⟩ := localData_smooth_domain hK hu hf hsep
  refine (localAt_smooth.comp hData hdom).congr ?_
  intro p hp
  exact spatialRest_eq (hf.framed _ hp.1) _ _ _ zero_lt_one
    (hsep p.1.1.1 p.1.1.2 hp.1 p.1.2 hp.2.1 p.2 hp.2.2.1 hp.2.2.2) (by
      have H := (hdom hp).2
      simpa only [modelAt,localData,div_one,inv_one,one_smul] using H)

theorem localData_lower {c e₁ e₂ : ℝ → ℝ³} {lam m : ℝ}
    (hf : IsFramedCurve lam c e₁ e₂) (hm : 0 < m) (hm' : m ≤ lam)
    (s : ℝ) (z : ℝ²) (h : ℝ) {e : ℝ} (he : 0 < e)
    (he' : e/2 ≤ ‖z‖+|h|)
    (hsep : (‖z‖+m*|h|)/4 ≤ ‖tubePoint c e₁ e₂ s z-c (s+h)‖) :
    min m 1 / 8 ≤ radiusAt (localData c e₁ e₂ s z h e) ∧
      min m 1 / 8 ≤ modelAt (localData c e₁ e₂ s z h e) := by
  let ε := min m 1 / 8
  have H : e*ε ≤ (‖z‖+m*|h|)/4 := by
    have H₁ : min m 1 * (‖z‖+|h|) ≤ ‖z‖+m*|h| := by
      rw [mul_add]
      exact add_le_add (mul_le_of_le_one_left (norm_nonneg _) (min_le_right _ _))
        (mul_le_mul_of_nonneg_right (min_le_left _ _) (abs_nonneg _))
    have H₂ := mul_le_mul_of_nonneg_left he' (show 0 ≤ min m 1 by positivity)
    dsimp only [ε]
    nlinarith
  have H' := H.trans hsep
  rw [offset_eq hf s z h he,norm_smul,Real.norm_of_nonneg he.le] at H'
  refine ⟨(mul_le_mul_iff_right₀ he).mp H',?_⟩
  let Z := columns (e₁ s) (e₂ s) z
  have hn : ‖Z‖ = ‖z‖ := hf.normal_norm s z
  have H₃ := normalizedModel_lower Z (deriv c s) h
  rw [hn,hf.speed,model_scale _ _ h he] at H₃
  have H₄ : (‖z‖+m*|h|)/4 ≤ (‖z‖+|h| * lam)/2 := by
    have H₅ := mul_le_mul_of_nonneg_right hm' (abs_nonneg h)
    have H₆ := mul_nonneg hm.le (abs_nonneg h)
    nlinarith only [H₅,H₆,norm_nonneg z]
  exact (mul_le_mul_iff_right₀ he).mp ((H.trans H₄).trans H₃)

end GPFilament.PhaseKernel

end
