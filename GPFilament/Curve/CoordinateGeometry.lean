/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Curve.CoordinateLoopFrame

/-! # The common chart and frame domain of small smooth graphs -/

@[expose] public noncomputable section

open Function Set
open scoped ContDiff InnerProductSpace Matrix

namespace GPFilament.Coordinate

open FieldChart FieldRecovery FieldPoint FieldMaps FieldResult

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

variable {L : ℝ} [Fact (0 < L)]
variable {r σ R K : ℝ} (S : Solver L r σ (R+1) K)

omit [Fact (0 < L)] in
theorem background_bound_one {a δ 𝔠 : ℝ} {b : Background} (hb : b.IsSmooth L a)
    (hB : b.IsBounded L R δ 𝔠) : 1 < R := by
  have h := background_coord_bound (hB.1 0) 0 0
  rwa [show (backgroundJet b δ 𝔠 0).1 0 0 = deriv b.c 0 by simp [backgroundJet],hb.loop.framed.speed] at h

omit [Fact (0 < L)] in
theorem graphReference_transverse {a δ 𝔠 lam : ℝ} {b : Background} (hb : b.IsSmooth L a)
    (hB : b.IsBounded L R δ 𝔠) (hl : 0 < lam) {Γ : ℝ → ℝ³}
    (hclose : ∀ s, ‖deriv Γ s - deriv b.c s‖ < R⁻¹ / 2) (s : ℝ) :
    Field.cross (framedTangent lam Γ s) (b.e₁ s) ≠ 0 := by
  let t := deriv b.c s
  have ht : ‖t‖ = 1 := hb.loop.framed.speed s
  have hdist : ‖deriv Γ s - t‖ < 1 / 2 := (hclose s).trans_le
    (div_le_div_of_nonneg_right (inv_le_one_of_one_le₀ (background_bound_one hb hB).le) (by positivity))
  have hc : ⟪deriv Γ s, t⟫_ℝ > 1 / 2 := by
    have h := norm_inner_le_norm (𝕜 := ℝ) (deriv Γ s - t) t
    rw [ht, mul_one, inner_sub_left, real_inner_self_eq_norm_sq, ht, one_pow, Real.norm_eq_abs] at h
    linarith [(neg_le_abs (⟪deriv Γ s, t⟫_ℝ - 1)).trans h]
  intro hcross
  have hcross' : Field.cross (deriv Γ s) (b.e₁ s) = 0 := by
    have h := congrArg (lam • ·) hcross
    change lam • (Field.cross (lam⁻¹ • deriv Γ s) (b.e₁ s)) = lam • (0 : ℝ³) at h
    simpa only [map_smul, smul_apply, smul_smul, mul_inv_cancel₀ hl.ne', one_smul, smul_zero] using h
  have he : Field.cross (b.e₁ s) (b.e₂ s) = t := by
    simpa [t,Field.cross_apply] using hb.loop.framed.cross_eq s
  have e (x y : ℝ³) : ⟪x,y⟫_ℝ = x.ofLp ⬝ᵥ y.ofLp := by
    simp [PiLp.inner_apply, dotProduct, mul_comm]
  have hm : ⟪deriv Γ s,t⟫_ℝ = ⟪b.e₂ s,Field.cross (deriv Γ s) (b.e₁ s)⟫_ℝ := by
    rw [← he,e,e,Field.cross_apply,Field.cross_apply]
    exact (triple_product_permutation (b.e₂ s).ofLp (deriv Γ s).ofLp (b.e₁ s).ofLp).symm
  rw [hcross',inner_zero_right] at hm
  linarith

/-- Data recovered on a small graph in the domain of both the reduced field and the loop frame. -/
structure RecoveredGraph (b : Background) (f : ℝ → ℝ²) (g : ℝ → ℝ) (β lam δ 𝔠 : ℝ) : Prop where
  near : ∀ s, ‖deriv (b.graph f g) s - deriv b.c s‖ < R⁻¹ / 2
  transverse : ∀ s, Field.cross (framedTangent lam (b.graph f g) s) (b.e₁ s) ≠ 0
  chord_lower : ∀ s h, h ∈ Icc (-(L/2)) (L/2) → R⁻¹ / 2 ≤ ‖dividedDiff (b.graph f g) s h‖
  ready : input L b f β δ 𝔠 ∈ ready S
  framed : let Γ := b.graph f g
    let e := b.loopFrame L lam f g
    IsFramedLoop L lam (frameConnection e.1 e.2 0) Γ e.1 e.2
  frameInput : frameInput S (input L b f β δ 𝔠) =
    toCircle L (frameJet (framedTangent lam (b.graph f g)) b.e₁)
  loopDomain : input L b f β δ 𝔠 ∈ loopFrameDomain S
  graph : ∀ s : ℝ, S.graph (read L (input L b f β δ 𝔠)) (s : AddCircle L) = g s
  speed : S.speed (read L (input L b f β δ 𝔠)) = lam
  speed_pos : 1/2 < lam
  graph_deriv : ∀ s, HasDerivAt g (rhs (actual 0 b f g lam s)) s
  point_domain : ∀ s, actual 0 b f g lam s ∈ FieldPoint.domain 0

theorem exists_recoveredGraph {ρ ρ₁ : ℝ} {U : Set (Path L InputJet)}
    {𝔾 : Path L InputJet → Path L (ℝ² × ℝ)} (h𝔾 : IsFieldMap L R ρ ρ₁ U 𝔾)
    (hR : 0 < R) (hσ : 0 < σ) :
    ∃ ε > 0, ε ≤ ρ ∧ ε < σ ∧
      ∀ {a δ 𝔠 β lam : ℝ} {b : Background}, b.IsSmooth L a → b.IsBounded L R δ 𝔠 →
        ∀ {f : ℝ → ℝ²} {g : ℝ → ℝ}, b.IsChart L ρ₁ f β g lam →
          (∀ s i, i ≤ 3 → ‖iteratedDeriv i f s‖ < ε) → |β| < ε → RecoveredGraph S b f g β lam δ 𝔠 := by
  obtain ⟨θ,hθ,hnear⟩ := FieldPoint.uniform_velocity_close hR
  let ε := min (σ/2) (min (ρ/2) (min ρ₁ θ / (2 * (1 + |K|))))
  have hε : 0 < ε := lt_min (half_pos hσ) (lt_min (half_pos h𝔾.pos.1) (by
    exact div_pos (lt_min h𝔾.pos.2 hθ) (by positivity)))
  have heσ : ε < σ := (min_le_left _ _).trans_lt (half_lt_self hσ)
  have heρ : ε ≤ ρ := ((min_le_right _ _).trans (min_le_left _ _)).trans (half_le_self h𝔾.pos.1.le)
  have hes : ε ≤ min ρ₁ θ / (2 * (1 + |K|)) := (min_le_right _ _).trans (min_le_right _ _)
  have hεθ : ε ≤ θ := by
    have h := (le_div_iff₀ (by positivity : 0 < 2 * (1 + |K|))).mp hes
    exact (by nlinarith [mul_nonneg hε.le (abs_nonneg K),min_le_right ρ₁ θ])
  have hK : K * ε < min ρ₁ θ := by
    have h := (le_div_iff₀ (by positivity : 0 < 2 * (1 + |K|))).mp hes
    nlinarith [mul_le_mul_of_nonneg_right (le_abs_self K) hε.le, mul_nonneg hε.le (abs_nonneg K)]
  refine ⟨ε,hε,heρ,heσ,?_⟩
  intro a δ 𝔠 β lam b hb hB f g hc hs hβ
  let u := input L b f β δ 𝔠
  obtain ⟨hf,hp⟩ := hc.graph_smooth
  obtain ⟨hsmall,hg,hl,hl',hgd,hdom⟩ :=
    recovered_small_graph S h𝔾 hb hB hc heσ heρ hs hβ (hK.trans_le (min_le_left _ _))
  have h₀ (s : ℝ) : ‖f s‖ < ε := by simpa only [iteratedDeriv_zero] using hs s 0 (by decide)
  have h₁ (s : ℝ) : ‖deriv f s‖ < ε := by simpa only [iteratedDeriv_one] using hs s 1 (by decide)
  have hgθ (s : ℝ) : |g s| < θ := by
    rw [← hg s, ← Real.norm_eq_abs]
    exact ((S.graph (read L u)).norm_coe_le_norm _).trans_lt
      (hsmall.1.trans_lt (hK.trans_le (min_le_right _ _)))
  have hnear' := hnear hb hB hf hgd hdom (fun s ↦ (h₀ s).trans_le hεθ) (fun s ↦ (h₁ s).trans_le hεθ)
    hgθ (hsmall.2.trans_lt (hK.trans_le (min_le_right _ _)))
  have hpos : 0 < lam := by linarith
  have hg' : g = fun s : ℝ ↦ S.graph (read L u) (s : AddCircle L) := (funext hg).symm
  have hJ := jets_eval S hb hf hp β δ 𝔠 (by rw [← hg',hl]; exact hgd) (by rw [← hg',hl]; exact hdom)
  have hJe : ∀ s : ℝ, jets S u (s : AddCircle L) = fieldJet (b.graph f g) s := by
    rw [hg']
    exact hJ
  have hready : u ∈ ready S :=
    FieldClosed.inside_ready hR S heσ (FieldClosed.input_inside S hb hB hf hp h₀ h₁ hβ hc.smooth hJe hnear')
  have hj := frameInput_actual S hb hf hp hc.smooth.smooth rfl hready.1 hg hl hgd hdom
  have hcross := graphReference_transverse hb hB hpos hnear'
  obtain ⟨hloop,hF⟩ : u ∈ loopFrameDomain S ∧ ∃ q, IsFramedLoop L lam q (b.graph f g)
      (b.loopFrame L lam f g).1 (b.loopFrame L lam f g).2 := by
    have F := Background.loopFrame_isFramedLoop hb hc hpos hcross
    have hT : IsSmoothPeriodic L (framedTangent lam (b.graph f g)) := by
      have hΓ : IsSmoothPeriodic L (b.graph f g) := ⟨F.framed.smooth,F.periodic⟩
      exact ⟨hΓ.deriv.smooth.const_smul _, fun s ↦ by
        change lam⁻¹ • deriv (b.graph f g) (s+L) = lam⁻¹ • deriv (b.graph f g) s
        rw [hΓ.deriv.periodic s]⟩
    exact ⟨(loopFrame_eval S hready.1 hT ⟨hb.loop.framed.smooth_fst,hb.loop.periodic_fst⟩
      F.framed.norm_tangent hcross hj).1,⟨_,F⟩⟩
  obtain ⟨q,F⟩ := hF
  refine ⟨hnear',hcross,graph_chord_lower hB hb.loop.framed.smooth
    (graph_smooth hb hf hc.smooth.smooth) hnear',hready,?_,hj,hloop,hg,hl,hl',hgd,hdom⟩
  dsimp only
  rw [F.connection 0]
  exact F

end GPFilament.Coordinate
