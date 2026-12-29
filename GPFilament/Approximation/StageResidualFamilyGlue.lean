/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.StageResidualFamilyLocal
public import GPFilament.Approximation.StageResidualFamilyFar
public import GPFilament.Approximation.StageResidualFamilySmooth
public import GPFilament.Approximation.StageResidualFamilyNorm
public import GPFilament.Approximation.StageResidualFamilyBackground

/-! # Gluing compressed family jets across the tube and the exterior -/

@[expose] public noncomputable section

open Set Metric Function ContinuousLinearMap
open scoped ContDiff

namespace GPFilament.StageResidualFamily

open PhaseKernel

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

variable {P F : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

def pointOrder : (ℝ³ × (ℝ × P)) ≃ₗᵢ[ℝ] P × (ℝ³ × ℝ) :=
  (LinearIsometryEquiv.prodAssoc ℝ ℝ³ ℝ P).symm.trans
    (LinearIsometryEquiv.prodComm ℝ (ℝ³ × ℝ) P)

theorem smooth_ambient {V : Set P} {T : ℝ} {f : P → ℝ³ → ℝ → F}
    (hf : Smooth V T f) :
    ContDiffOn ℝ ∞ (fun z : ℝ³ × (ℝ × P) ↦ f z.2.2 z.1 z.2.1)
      (univ ×ˢ (Icc 0 T ×ˢ V)) :=
  hf.comp (pointOrder (P := P)).toContinuousLinearEquiv.contDiff.contDiffOn
    (fun _ hz ↦ ⟨hz.2.2,hz.1,hz.2.1⟩)

theorem jet_of_ambient {V : Set P} {T B : ℝ} {n : ℕ} (hV : UniqueDiffOn ℝ V)
    (hT : 0 < T) {f : P → ℝ³ → ℝ → F}
    (hf : JetBound n (univ ×ˢ (Icc 0 T ×ˢ V))
      (fun z : ℝ³ × (ℝ × P) ↦ f z.2.2 z.1 z.2.1) B) :
    JetBound n (V ×ˢ (univ ×ˢ Icc 0 T)) (fun z : P × ℝ³ × ℝ ↦ f z.1 z.2.1 z.2.2) B := by
  let A := (pointOrder (P := P)).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hn : ‖A‖ ≤ 1 := A.opNorm_le_bound zero_le_one fun x ↦ by
    change ‖pointOrder.symm x‖ ≤ 1*‖x‖
    rw [one_mul,LinearIsometryEquiv.norm_map]
  exact hf.affine A.toContinuousAffineMap
    (uniqueDiffOn_univ.prod ((uniqueDiffOn_Icc hT).prod hV))
    (hV.prod (uniqueDiffOn_univ.prod (uniqueDiffOn_Icc hT)))
    (fun z hz ↦ ⟨hz.2.1,hz.2.2,hz.1⟩) hn

theorem glue_family_jets {L m₀ r B : ℝ} (hL : 0 < L) (_hm₀ : 0 < m₀)
    (hr : 0 < r) (hB : 0 ≤ B) (M : ℕ → ℝ) (n : ℕ) {d : ℝ}
    (hNear : ∃ J ≥ 0, ∀ {ε R G A : ℝ} {K : Set (ℝ × P)}
      {lam : ℝ × P → ℝ} {γ e₁ e₂ : ℝ → ℝ × P → ℝ³}
      {u : (ℝ × (ℝ × P)) × ℝ² → ℂ} {f : ℝ³ × (ℝ × P) → ℂ},
      0 < ε → ε ≤ 1 → 0 < R → ε*R ≤ d → 1 ≤ G → Convex ℝ K → UniqueDiffOn ℝ K →
      IsTubeFamily L (n+2) M m₀ K lam γ e₁ e₂ →
      (∀ v : ℝ × P, ‖v‖ ≤ 1 →
        IsBoundedFamily n M K (CurveStep.familyDirectionalRate K (ε*G) v γ) ∧
        IsBoundedFamily n M K (CurveStep.familyDirectionalRate K (ε*G) v e₁) ∧
        IsBoundedFamily n M K (CurveStep.familyDirectionalRate K (ε*G) v e₂)) →
      JetBound n ((univ ×ˢ K) ×ˢ ball 0 R) u A →
      ContDiffOn ℝ ∞ f (univ ×ˢ K) →
      (∀ s v, v ∈ K → ∀ y ∈ ball (0:ℝ²) R,
        f (ε⁻¹ • tubePoint (γ · v) (e₁ · v) (e₂ · v) s (ε • y),v) = u ((s,v),y)) →
      ∀ x v, v ∈ K → (∃ s, ‖ε • x - γ s v‖ < ε*R) → ∀ k ≤ n,
        ‖iteratedFDerivWithin ℝ k f (univ ×ˢ K) (x,v)‖ ≤ J*A*G^n) :
    ∃ J ≥ 0, ∃ E ≥ 0, ∀ {V : Set P} {T ε R G A₁ A₂ : ℝ}
      {lam : ℝ × P → ℝ} {γ e₁ e₂ : ℝ → ℝ × P → ℝ³}
      {u h : (ℝ × (ℝ × P)) × ℝ² → ℂ} {a : ℝ³ × (ℝ × P) → ℂ}
      {f g : P → ℝ³ → ℝ → ℂ},
      UniqueDiffOn ℝ V → Convex ℝ V → 0 < T → 0 < ε → ε ≤ 1 → 0 < R →
      ε*R ≤ d → r < ε*R → 1 ≤ G →
      let K := Icc 0 T ×ˢ V
      let S : Set (ℝ³ × (ℝ × P)) := univ ×ˢ K
      let D : Set ((ℝ × (ℝ × P)) × ℝ²) := (univ ×ˢ K) ×ˢ ball 0 R
      IsTubeFamily L (n+2) M m₀ K lam γ e₁ e₂ →
      (∀ v : ℝ × P, ‖v‖ ≤ 1 →
        IsBoundedFamily n M K (CurveStep.familyDirectionalRate K (ε*G) v γ) ∧
        IsBoundedFamily n M K (CurveStep.familyDirectionalRate K (ε*G) v e₁) ∧
        IsBoundedFamily n M K (CurveStep.familyDirectionalRate K (ε*G) v e₂)) →
      JetBound (n+1) (univ ×ˢ K) (uncurry γ) B →
      JetBound n D u A₁ → JetBound n D h A₂ →
      Smooth V T f → Smooth V T g →
      (∀ s v, v ∈ K → ∀ y ∈ ball (0:ℝ²) R,
        let x := ε⁻¹ • tubePoint (γ · v) (e₁ · v) (e₂ · v) s (ε • y)
        f v.2 x v.1 = u ((s,v),y) ∧ g v.2 x v.1 = h ((s,v),y)) →
      ContDiffOn ℝ ∞ a S →
      (∀ z ∈ S, |(a z).re| ≤ 1) →
      (∀ k, 1 ≤ k → k ≤ n → ∀ z ∈ S, ‖iteratedFDerivWithin ℝ k a S z‖ ≤ 2) →
      (∀ x v, v ∈ K → (∀ s, r < ‖ε • x - γ s v‖) →
        f v.2 x v.1 = loopPhase L (γ · v) (ε • x) * Complex.exp (a (ε • x,v)) ∧ g v.2 x v.1 = 0) →
      JetBound n (V ×ˢ (univ ×ˢ Icc 0 T))
        (fun z : P × ℝ³ × ℝ ↦ f z.1 z.2.1 z.2.2) (1+J*A₁*G^n+E) ∧
      JetBound n (V ×ˢ (univ ×ˢ Icc 0 T))
        (fun z : P × ℝ³ × ℝ ↦ g z.1 z.2.1 z.2.2) (J*A₂*G^n) := by
  obtain ⟨J,hJ,hNear⟩ := hNear
  obtain ⟨E,hE,hFar⟩ := far_family_jets (Q := ℝ × P) hL hr hB n
  refine ⟨J,hJ,E,hE,?_⟩
  intro V T ε R G A₁ A₂ lam γ e₁ e₂ u h a f g hV hVc hT he he₁ hR hd hrR hG K S D
    hTube hRate hγ hu hh hf hg hEq ha hRe hDer hExt
  let f' (z : ℝ³ × (ℝ × P)) := f z.2.2 z.1 z.2.1
  let g' (z : ℝ³ × (ℝ × P)) := g z.2.2 z.1 z.2.1
  have hK : UniqueDiffOn ℝ K := (uniqueDiffOn_Icc hT).prod hV
  have hKc : Convex ℝ K := (convex_Icc 0 T).prod hVc
  have h₁ : 0 ≤ J*A₁*G^n := by positivity [hu.nonneg,zero_le_one.trans hG]
  have h₂ : 0 ≤ J*A₂*G^n := by positivity [hh.nonneg,zero_le_one.trans hG]
  have h (z : ℝ³ × (ℝ × P)) (hz : z ∈ S) (k : ℕ) (hk : k ≤ n) :
      ‖iteratedFDerivWithin ℝ k f' S z‖ ≤ 1+J*A₁*G^n+E ∧
      ‖iteratedFDerivWithin ℝ k g' S z‖ ≤ J*A₂*G^n := by
    by_cases hFar' : ∀ s, r < ‖ε • z.1 - γ s z.2‖
    · obtain ⟨H₁,H₂⟩ := hFar (f := f') (E := g') he he₁ hKc hK hγ (fun v hv ↦ (hTube.periodic v hv).1)
        ha hRe hDer hExt z.1 z.2 hz.2 hFar' k hk
      refine ⟨H₁.trans (by linarith),?_⟩
      change ‖iteratedFDerivWithin ℝ k g' S (z.1,z.2)‖ ≤ _
      rw [H₂,norm_zero]
      exact h₂
    · push Not at hFar'
      obtain ⟨s,hs⟩ := hFar'
      have hn : ∃ s, ‖ε • z.1 - γ s z.2‖ < ε*R := ⟨s,hs.trans_lt hrR⟩
      exact ⟨(hNear (f := f') he he₁ hR hd hG hKc hK hTube hRate hu (smooth_ambient hf)
        (fun s v hv y hy ↦ (hEq s v hv y hy).1) z.1 z.2 hz.2 hn k hk).trans (by linarith),
        hNear (f := g') he he₁ hR hd hG hKc hK hTube hRate hh (smooth_ambient hg)
          (fun s v hv y hy ↦ (hEq s v hv y hy).2) z.1 z.2 hz.2 hn k hk⟩
  exact ⟨jet_of_ambient hV hT (f := f) ⟨by linarith, smooth_ambient hf,fun k hk z hz ↦ (h z hz k hk).1⟩,
    jet_of_ambient hV hT (f := g) ⟨h₂,smooth_ambient hg,fun k hk z hz ↦ (h z hz k hk).2⟩⟩

end GPFilament.StageResidualFamily

end
