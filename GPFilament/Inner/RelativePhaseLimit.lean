/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Inner.RelativePhaseAxis
public import GPFilament.Inner.RelativePhaseFamily
public import GPFilament.Inner.RelativePhaseLocal

/-! # The smooth axis value of a corrected phase in a tube family -/

@[expose] public noncomputable section

open Set Function Filter MeasureTheory
open scoped ContDiff InnerProductSpace Topology Interval

namespace GPFilament.RelativePhase

open PhaseKernel

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
variable {L m : ℝ} {M : ℕ → ℝ} {N : ℕ} {K : Set P}
variable {lam : P → ℝ} {γ e₁ e₂ : ℝ → P → ℝ³}

def familyError (L : ℝ) (lam : P → ℝ) (γ e₁ e₂ : ℝ → P → ℝ³) (p : (ℝ × P) × ℝ²) : ℝ² :=
  normalError L (lam p.1.2) (γ · p.1.2) (e₁ · p.1.2) (e₂ · p.1.2) p.1.1 p.2

def familyCorrected (L : ℝ) (lam : P → ℝ) (γ e₁ e₂ : ℝ → P → ℝ³) (p : (ℝ × P) × ℝ²) : ℂ :=
  correctedPhase L (lam p.1.2) (γ · p.1.2) (e₁ · p.1.2) (e₂ · p.1.2) p.1.1 p.2

def radialAnchor (ρ : ℝ) : ℝ² := (ρ/2) • EuclideanSpace.single (0 : Fin 2) (1:ℝ)

theorem radialAnchor_mem {ρ : ℝ} (hρ : 0 < ρ) : radialAnchor ρ ∈ puncturedDisc ρ := by
  have he : ‖radialAnchor ρ‖ = ρ/2 := by
    rw [radialAnchor,norm_smul,EuclideanSpace.single,PiLp.norm_single,norm_one,mul_one,
      Real.norm_of_nonneg (half_pos hρ).le]
  exact ⟨he.symm ▸ half_pos hρ,he.symm ▸ half_lt_self hρ⟩

def axisValue (U : (ℝ × P) × ℝ² → ℂ) (g : (ℝ × P) × ℝ² → ℝ²) (ρ : ℝ) (p : ℝ × P) : ℂ :=
  U (p,radialAnchor ρ) * unitExp (-radialRemainder g p (radialAnchor ρ))

theorem normal_expansion (hL : 0 < L) (hm : 0 < m) (M : ℕ → ℝ) :
    ∃ ρ > 0, ∀ N, ∃ C ≥ 0, ∀ {K : Set P} {lam : P → ℝ} {γ e₁ e₂ : ℝ → P → ℝ³},
      Convex ℝ K → UniqueDiffOn ℝ K → IsTubeFamily L (N+5) M m K lam γ e₁ e₂ →
      (∀ s, ∀ v ∈ K, ∀ z ∈ puncturedDisc ρ, ∀ t,
        tubePoint (γ · v) (e₁ · v) (e₂ · v) s z ≠ γ t v) ∧
      IsTubeSymbol N C ρ 1 1 K (fun s v z ↦ familyError L lam γ e₁ e₂ ((s,v),z)) := by
  obtain ⟨ρ,hρ,h⟩ := biot_savart_expansion (P := P) hL hm M
  refine ⟨ρ,hρ,fun N ↦ ?_⟩
  obtain ⟨C,hC⟩ := h N
  refine ⟨readBound N M C,by unfold readBound; positivity,?_⟩
  intro K lam γ e₁ e₂ hK hu hf
  obtain ⟨hsep,hB⟩ := hC hK hu hf
  have H := read_symbol hu ((IsTubeFamily.of_le hf (by omega : N ≤ N+5)).fst)
    ((IsTubeFamily.of_le hf (by omega : N ≤ N+5)).snd) hB
  exact ⟨fun s v hv z hz ↦ hsep s v hv z hz.1 hz.2,H⟩

theorem normal_base_bound {ρ B : ℝ} {N : ℕ} {f : ℝ → P → ℝ² → ℝ²}
    (hu : UniqueDiffOn ℝ K) (h : IsTubeSymbol N B ρ 1 1 K f) (j : ℕ) (hj : j ≤ N)
    (p : ℝ × P) (hp : p ∈ univ ×ˢ K) (z : ℝ²) (hz : z ∈ puncturedDisc ρ) :
    ‖iteratedFDerivWithin ℝ j (fun q : ℝ × P ↦ f q.1 q.2 z) (univ ×ˢ K) p‖ ≤
      B*‖z‖*logWeight ‖z‖ := by
  rw [← mixed_zero_norm (f := fun q : ℝ × P ↦ f q.1 q.2) (uniqueDiffOn_univ.prod hu) hp z j]
  simpa only [Nat.cast_zero,sub_zero,zpow_one,pow_one,logWeight] using
    h.bound j 0 (by simpa only [add_zero] using hj) p.1 p.2 hp.2 z hz.1 hz.2

theorem radialRemainder_family_base {ρ C : ℝ} {N : ℕ} {g : (ℝ × P) × ℝ² → ℝ²}
    (hK : Convex ℝ K) (hu : UniqueDiffOn ℝ K) (hC : 0 ≤ C)
    (hg : IsTubeSymbol N C ρ 1 1 K (fun s v z ↦ g ((s,v),z))) {z : ℝ²} (hz : z ∈ puncturedDisc ρ) :
    ContDiffOn ℝ N (fun p ↦ radialRemainder g p z) (univ ×ˢ K) ∧
      ∀ j ≤ N, ∀ p ∈ univ ×ˢ K,
        ‖iteratedFDerivWithin ℝ j (fun q ↦ radialRemainder g q z) (univ ×ˢ K) p‖ ≤
          2*C*‖z‖^2*logWeight ‖z‖ := by
  have ht (t : ℝ) (ht : t ∈ Ioc (0:ℝ) 1) : t • z ∈ puncturedDisc ρ := by
    change 0 < ‖t • z‖ ∧ ‖t • z‖ < ρ
    rw [norm_smul,Real.norm_of_nonneg ht.1.le]
    exact ⟨mul_pos ht.1 hz.1,(mul_le_of_le_one_left hz.1.le ht.2).trans_lt hz.2⟩
  apply radialRemainder_base (convex_univ.prod hK) (uniqueDiffOn_univ.prod hu)
    (puncturedDisc_open ρ) hg.smooth hz.1 ht hC
  intro j hj p hp t htp
  have h := normal_base_bound hu hg j hj p hp (t • z) (ht t htp)
  rwa [norm_smul,Real.norm_of_nonneg htp.1.le] at h

theorem axisValue_representation (hL : 0 < L) (hu : UniqueDiffOn ℝ K)
    (hf : IsTubeFamily L N M m K lam γ e₁ e₂) {ρ C : ℝ} (hρ : 0 < ρ) (hC : 0 ≤ C)
    (hsep : ∀ s, ∀ v ∈ K, ∀ z ∈ puncturedDisc ρ, ∀ t,
      tubePoint (γ · v) (e₁ · v) (e₂ · v) s z ≠ γ t v)
    (hg : IsTubeSymbol 0 C ρ 1 1 K (fun s v z ↦ familyError L lam γ e₁ e₂ ((s,v),z)))
    (p : ℝ × P) (hp : p ∈ univ ×ˢ K) :
    let U := familyCorrected L lam γ e₁ e₂
    let g := familyError L lam γ e₁ e₂
    let b := axisValue U g ρ p
    ‖b‖ = 1 ∧ ∀ z ∈ puncturedDisc ρ,
      U (p,z) = b * unitExp (radialRemainder g p z) ∧
      Tendsto (fun t : ℝ ↦ U (p,t • z)) (𝓝[>] 0) (𝓝 b) := by
  intro U g b
  let V := puncturedDisc ρ
  have hgc : ContinuousOn (fun z ↦ g (p,z)) V :=
    hg.smooth.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun z hz ↦ ⟨hp,hz⟩)
  have hgb (z : ℝ²) (hz : z ∈ V) : ‖g (p,z)‖ ≤ C*‖z‖*logWeight ‖z‖ := by
    simpa only [norm_iteratedFDerivWithin_zero] using normal_base_bound hu hg 0 le_rfl p hp z hz
  have hunit (z : ℝ²) (hz : z ∈ V) : ‖U (p,z)‖ = 1 :=
    correctedPhase_norm hL (hf.framed p.2 hp.2) (hf.periodic p.2 hp.2).1 p.1 hz.1
      (hsep p.1 p.2 hp.2 z hz)
  have hD (z : ℝ²) (hz : z ∈ V) : ∃ D : ℝ² →L[ℝ] ℂ, HasFDerivAt (fun z ↦ U (p,z)) D z ∧
      ∀ w, D w = Complex.I * (⟪g (p,z),w⟫_ℝ : ℂ) * U (p,z) :=
    correctedPhase_deriv hL (hf.framed p.2 hp.2) (hf.periodic p.2 hp.2).1 p.1 hz.1
      (hsep p.1 p.2 hp.2 z hz)
  have ha := radialAnchor_mem hρ
  refine ⟨?_,fun z hz ↦ ?_⟩
  · exact (norm_mul _ _).trans (by rw [hunit _ ha,unitExp_norm,mul_one])
  have he : U (p,z) * unitExp (-radialRemainder g p z) = b :=
    ray_limit_eq hC hgc hgb hunit hD hz ha
  have hne : unitExp (radialRemainder g p z) ≠ 0 :=
    norm_ne_zero_iff.mp (by rw [unitExp_norm]; norm_num)
  refine ⟨?_,by rw [← he]; exact ray_limit hC hgc hgb hD hz⟩
  rw [← he,unitExp_neg,mul_assoc,inv_mul_cancel₀ hne,mul_one]

theorem axisValue_smooth (hL : 0 < L) (hm : 0 < m) (hK : Convex ℝ K) (hu : UniqueDiffOn ℝ K)
    (hf : IsTubeFamily L N M m K lam γ e₁ e₂) {ρ : ℝ} (hρ : 0 < ρ)
    (hrep : ∀ p : ℝ × P, p ∈ univ ×ˢ K → ∀ z ∈ puncturedDisc ρ,
      familyCorrected L lam γ e₁ e₂ (p,z) = axisValue (familyCorrected L lam γ e₁ e₂)
        (familyError L lam γ e₁ e₂) ρ p * unitExp (radialRemainder (familyError L lam γ e₁ e₂) p z)) :
    ContDiffOn ℝ ∞ (axisValue (familyCorrected L lam γ e₁ e₂) (familyError L lam γ e₁ e₂) ρ)
      (univ ×ˢ K) := by
  let S : Set (ℝ × P) := univ ×ˢ K
  let U := familyCorrected L lam γ e₁ e₂
  let g := familyError L lam γ e₁ e₂
  apply contDiffOn_infty.mpr
  intro n p hp
  obtain ⟨δ,hδ,A,hA⟩ := local_tube_family hL hK hu hf (n+5) hp.2
  let K' := K ∩ Metric.ball p.2 δ
  let S' : Set (ℝ × P) := univ ×ˢ K'
  have hK' : Convex ℝ K' := hK.inter (convex_ball _ _)
  have hu' : UniqueDiffOn ℝ K' := hu.inter Metric.isOpen_ball
  obtain ⟨σ,hσ,hE⟩ := normal_expansion (P := P) hL hm A
  obtain ⟨C,hC,hEC⟩ := hE n
  obtain ⟨hsep,hg⟩ := hEC hK' hu' hA
  let z := radialAnchor (min ρ σ)
  have hz := radialAnchor_mem (lt_min hρ hσ)
  have hzρ : z ∈ puncturedDisc ρ := ⟨hz.1,hz.2.trans_le (min_le_left _ _)⟩
  have hzσ : z ∈ puncturedDisc σ := ⟨hz.1,hz.2.trans_le (min_le_right _ _)⟩
  have hU : ContDiffOn ℝ ∞ (fun q ↦ U (q,z)) S' :=
    (correctedPhase_family_smooth hL hm hK' hu' hA hsep).comp
      (contDiff_id.prodMk contDiff_const).contDiffOn (fun q hq ↦ ⟨hq,hzσ⟩)
  have hR := (radialRemainder_family_base hK' hu' hC hg hzσ).1
  have hExp : ContDiff ℝ ∞ unitExp :=
    ((contDiff_const (c := Complex.I)).mul Complex.ofRealCLM.contDiff).cexp
  have hh : ContDiffOn ℝ n (fun q ↦ U (q,z) * unitExp (-radialRemainder g q z)) S' :=
    (hU.of_le (by simp)).mul ((hExp.of_le (by simp)).comp_contDiffOn hR.neg)
  have he (q : ℝ × P) (hq : q ∈ S') :
      axisValue U g ρ q = U (q,z) * unitExp (-radialRemainder g q z) := by
    have H : U (q,z) = axisValue U g ρ q * unitExp (radialRemainder g q z) :=
      hrep q ⟨hq.1,hq.2.1⟩ z hzρ
    rw [H,unitExp_neg,mul_assoc,mul_inv_cancel₀,mul_one]
    exact norm_ne_zero_iff.mp (by rw [unitExp_norm]; norm_num)
  have hp' : p ∈ S' := ⟨hp.1,hp.2,Metric.mem_ball_self hδ⟩
  have hset : S' =ᶠ[𝓝 p] S := by
    filter_upwards [continuous_snd.continuousAt (x := p) (Metric.isOpen_ball.mem_nhds hp'.2.2)] with q hq
    exact ⟨fun h ↦ ⟨h.1,h.2.1⟩,fun h ↦ ⟨h.1,h.2,hq⟩⟩
  exact (hh.congr he p hp').congr_set hset

end GPFilament.RelativePhase

end
