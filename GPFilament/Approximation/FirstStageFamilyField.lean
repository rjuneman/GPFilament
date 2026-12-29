/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.FirstStageFamilyNear
public import GPFilament.Approximation.CurveStepFamilyGeometry
import GPFilament.Approximation.StageResidualFamilyGlue
import GPFilament.Approximation.CurveStepBounds
import GPFilament.Approximation.StageResidualFamilyLocal
import GPFilament.Approximation.StageResidualFamilyNorm

/-! # Fixed-point derivatives of the first-stage field -/

@[expose] public noncomputable section

open Set Metric Function
open scoped ContDiff

namespace GPFilament.FirstStageFamily

open PhaseKernel StageResidualFamily CurveStep

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- The tube formula and the separated exterior formula bound all the fixed-time mixed jets. -/
theorem first_field_jets {L m₀ : ℝ} (hL : 0 < L) (hm₀ : 0 < m₀) (M : ℕ → ℝ) :
    ∃ d > 0, ∀ {r : ℝ}, 0 < r → ∀ m : ℕ, ∃ J ≥ 0, ∃ E ≥ 0,
    ∀ {V : Set P} {T₀ c ε R G A : ℝ} {W : P → ℝ³ → ℝ → ℂ}
      {γ e₁ e₂ : ℝ → ℝ × P → ℝ³} {lam : ℝ × P → ℝ}
      {u : (ℝ × (ℝ × P)) × ℝ² → ℂ} {O : ℝ³ × (ℝ × P) → ℂ},
      IsOpen V → Convex ℝ V → 0 < T₀ → 0 < c → 0 < ε → ε ≤ 1 → 0 < R →
      ε*R ≤ d → r < ε*R → 1 ≤ G →
      let K := Icc 0 (T₀/c) ×ˢ V
      IsTubeFamily L (2*m+2) M m₀ K lam γ e₁ e₂ →
      (∀ v : ℝ × P, ‖v‖ ≤ 1 →
        IsBoundedFamily (2*m) M K (CurveStep.familyDirectionalRate K (ε*G) v γ) ∧
        IsBoundedFamily (2*m) M K (CurveStep.familyDirectionalRate K (ε*G) v e₁) ∧
        IsBoundedFamily (2*m) M K (CurveStep.familyDirectionalRate K (ε*G) v e₂)) →
      JetBound (2*m) ((univ ×ˢ K) ×ˢ ball 0 R) u A →
      JetBound (2*m) (univ ×ˢ K) O 1 →
      Smooth V T₀ W →
      (∀ s v, v ∈ K → ∀ y ∈ ball (0:ℝ²) R,
        W v.2 (tubePoint (γ · v) (e₁ · v) (e₂ · v) s (ε • y)) (c*v.1) = u ((s,v),y)) →
      (∀ x v, v ∈ K → (∀ s, r < ‖x - γ s v‖) →
        W v.2 x (c*v.1) = loopPhase L (γ · v) x * Complex.exp (O (x,v))) →
      HasPhysicalJets V T₀ m ε (1+J*A*G^(2*m)+E) W := by
  obtain ⟨d,hd,hNear⟩ := near_family_jet (Q := ℝ × P) (F := ℂ) hL hm₀ M
  refine ⟨d,hd,?_⟩
  intro r hr m
  let B := orderBound M (2*m+1)
  obtain ⟨J,hJ,E,hE,hGlue⟩ := glue_family_jets (P := P) hL hm₀ hr
    (orderBound_nonneg M (2*m+1)) M (2*m) (hNear (2*m))
  refine ⟨J,hJ,E,hE,?_⟩
  intro V T₀ c ε R G A W γ e₁ e₂ lam u O hV hVc hT₀ hc he he₁ hR hdR hrR hG K hTube hRate hu hO hW
    hInner hOuter
  let T := T₀/c
  have hT : 0 < T := div_pos hT₀ hc
  have hcT : c*T = T₀ := by dsimp [T]; field_simp
  have hγ : JetBound (2*m+1) (univ ×ˢ K) (uncurry γ) B :=
    ⟨orderBound_nonneg _ _,hTube.curve.smooth,fun k hk x hx ↦
      (hTube.curve.bound k (by omega) x hx).trans (le_orderBound M hk)⟩
  have hW' : Smooth V (c*T) W := hcT.symm ▸ hW
  have h₀ : JetBound (2*m) (((univ : Set ℝ) ×ˢ K) ×ˢ ball (0:ℝ²) R) (fun _ ↦ (0:ℂ)) 0 := by
    simpa only [norm_zero] using JetBound.const (N := 2*m) (S := ((univ : Set ℝ) ×ˢ K) ×ˢ ball (0:ℝ²) R) (0:ℂ)
  obtain ⟨H,_⟩ := hGlue (u := u) (g := fun _ _ _ ↦ 0) (a := O) (f := compress ε c W)
    hV.uniqueDiffOn hVc hT he he₁ hR hdR hrR hG hTube hRate hγ hu h₀
    (smooth_compress hc hW') contDiffOn_const
    (fun s v hv y hy ↦ ⟨by
      change W v.2 (ε • (ε⁻¹ • tubePoint (γ · v) (e₁ · v) (e₂ · v) s (ε • y))) (c*v.1) = _
      rw [smul_smul,mul_inv_cancel₀ he.ne',one_smul]
      exact hInner s v hv y hy,rfl⟩)
    hO.smooth
    (fun z hz ↦ (Complex.abs_re_le_norm _).trans (by simpa using hO.bound 0 (Nat.zero_le _) z hz))
    (fun k _ hk z hz ↦ (hO.bound k hk z hz).trans (by norm_num))
    (fun x v hv hx ↦ ⟨hOuter (ε • x) v hv hx,rfl⟩)
  have H' := physical_family_field hV he hc hT H
  rwa [hcT] at H'

end GPFilament.FirstStageFamily

end
