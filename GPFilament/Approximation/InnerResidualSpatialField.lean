/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.InnerFieldExteriorSymbol
public import GPFilament.Inner.PhaseRateAxis
public import GPFilament.Inner.PhaseRateNormal
public import GPFilament.Curve.Coefficients
public import GPFilament.Approximation.InnerResidualBiotSavart

/-! # The spatial Biot–Savart field with the polar term removed -/

@[expose] public noncomputable section

open Set Metric Function
open scoped ContDiff InnerProductSpace Matrix

namespace GPFilament.InnerField

open PhaseKernel PhaseRate NormalKernel SymbolCalculus WaveResidual

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

theorem spatial_regular_field {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {L m : ℝ} (hL : 0 < L) (hm : 0 < m) (M : ℕ → ℝ) :
    ∃ d > 0, d ≤ 1 ∧ ∀ N : ℕ, ∃ C, ∀ {K : Set P}
      {γ e₁ e₂ : ℝ → P → ℝ³} {lam : P → ℝ},
      Convex ℝ K → UniqueDiffOn ℝ K → IsTubeFamily L (N+5) M m K lam γ e₁ e₂ →
      IsTubeSymbol N C d 0 1 K (fun s v z ↦
        loopBiotSavart L (γ · v) (tubePoint (γ · v) (e₁ · v) (e₂ · v) s z) -
          columns (e₁ s v) (e₂ s v) (polarField z)) := by
  obtain ⟨ds,hds,hspace⟩ := biot_savart_expansion (P := P) hL hm M
  let d := min ds 1
  have hd : 0 < d := lt_min hds zero_lt_one
  have hd₁ : d ≤ 1 := min_le_right _ _
  refine ⟨d,hd,hd₁,?_⟩
  intro N
  obtain ⟨Bs,hspace⟩ := hspace N
  obtain ⟨B,_,hbase⟩ := boundedFamily_jetBound (H := P) (E := ℝ³) (N+5) M
  obtain ⟨Bl,hloop⟩ := loop_jet (Q := P) hL hm M N
  obtain ⟨Bk,hcoeff⟩ := coefficient_jet (Q := P) hL hm M N
  obtain ⟨Bz,hcoord⟩ := normal_coordinates (Q := P) N hd₁
  obtain ⟨Bp,hpolar⟩ := polar_symbol (Q := P) N hd₁
  obtain ⟨Bg,hlog⟩ := log_symbol (Q := P) N hd₁
  let J (x y n : ℝ) := n * (2:ℝ)^N * ((2:ℝ)^N * max x 0) * ((2:ℝ)^N * max y 0)
  let A (x n : ℝ) := n * ((2:ℝ)^N * max x 0)
  let pos := fun r : ℝ ↦ max r 0
  let S₃ := ContinuousLinearMap.lsmul ℝ ℝ (E := ℝ³)
  let S₂ := ContinuousLinearMap.lsmul ℝ ℝ (E := ℝ²)
  let I₂ := innerSL ℝ (E := ℝ²)
  let col (x y : ℝ) := J (A x ‖(EuclideanSpace.proj (0 : Fin 2) : ℝ² →L[ℝ] ℝ)‖) y ‖S₃‖ +
    J (A x ‖(EuclideanSpace.proj (1 : Fin 2) : ℝ² →L[ℝ] ℝ)‖) y ‖S₃‖
  let Kb := ‖ContinuousLinearMap.fst ℝ ℝ² ℝ‖ * Bk
  let Gb := ‖ContinuousLinearMap.snd ℝ ℝ² ℝ‖ * Bk
  let logHalf := |(1/2:ℝ)| *Bg
  let Kg := ‖rotR‖ * Kb
  let Curv := col (J (|(1/2:ℝ)| * J Kb Bz ‖I₂‖) Bp ‖S₂‖) B
  let Log := col (J (pos Gb + |(-1:ℝ)| *logHalf) Kg ‖S₂‖) B
  let Corr := (pos Curv + Log) + pos (|(1/2:ℝ)| *Bl)
  refine ⟨pos Bs+Corr,?_⟩
  intro Kt γ e₁ e₂ lam hKt hKu htube
  have hS : UniqueDiffOn ℝ ((univ : Set ℝ) ×ˢ Kt) := uniqueDiffOn_univ.prod hKu
  have hR := ((hspace hKt hKu htube).2).shrink (show d ≤ ds from min_le_left _ _)
  have base {f : ℝ → P → ℝ³} (hf : IsBoundedFamily (N+5) M Kt f) :
      IsTubeSymbol N B d 0 0 Kt (fun s v _ ↦ f s v) :=
    base_symbol hKu ((hbase hf).of_le_order (by omega))
  have colSymbol {D : ℝ} {a₀ : ℤ} {b₀ : ℕ} {u : ℝ → P → ℝ² → ℝ²}
      {f g : ℝ → P → ℝ³} (hu : IsTubeSymbol N D d a₀ b₀ Kt u)
      (hf : IsTubeSymbol N B d 0 0 Kt (fun s v _ ↦ f s v))
      (hg : IsTubeSymbol N B d 0 0 Kt (fun s v _ ↦ g s v)) :
      IsTubeSymbol N (col D B) d a₀ b₀ Kt
        (fun s v z ↦ u s v z 0 • f s v + u s v z 1 • g s v) := by
    have H₁ := symbol_bilinear hKu S₃ (symbol_clm hKu (EuclideanSpace.proj 0) hu) hf
    have H₂ := symbol_bilinear hKu S₃ (symbol_clm hKu (EuclideanSpace.proj 1) hu) hg
    have H : IsTubeSymbol N (col D B) d a₀ b₀ Kt
        (fun s v z ↦ S₃ ((EuclideanSpace.proj 0) (u s v z)) (f s v) +
          S₃ ((EuclideanSpace.proj 1) (u s v z)) (g s v)) := by
      simpa only [add_zero,col,J,A] using H₁.add hKu H₂
    exact H.congr (fun s v hv z hz hz' ↦ rfl)
  let P₀ (s : ℝ) (v : P) (z : ℝ²) := columns (e₁ s v) (e₂ s v) (polarField z)
  let k (s : ℝ) (v : P) := normalCurvature (lam v) (γ · v) (e₁ · v) (e₂ · v) s
  let g (v : P) := (Real.log (L*lam v)-1)/2
  have hcoeff' := hcoeff hKu htube
  have hk : IsTubeSymbol N Kb d 0 0 Kt (fun s v _ ↦ k s v) :=
    base_symbol hKu (hcoeff'.clm (ContinuousLinearMap.fst ℝ ℝ² ℝ) hS)
  have hg : IsTubeSymbol N Gb d 0 0 Kt (fun _ v _ ↦ g v) :=
    base_symbol hKu (hcoeff'.clm (ContinuousLinearMap.snd ℝ ℝ² ℝ) hS)
  have hrot := base_symbol (ρ := d) hKu ((hcoeff'.clm (ContinuousLinearMap.fst ℝ ℝ² ℝ) hS).clm rotR hS)
  have hL₂ := (hlog (K := Kt)).const_smul hKu (1/2:ℝ)
  have hdot := (symbol_bilinear hKu I₂ hk (hcoord (K := Kt))).const_smul hKu (1/2:ℝ)
  let cu (s : ℝ) (v : P) (z : ℝ²) := columns (e₁ s v) (e₂ s v) ((⟪k s v,z⟫_ℝ /2) • polarField z)
  have hcu : IsTubeSymbol N Curv d 0 0 Kt cu := by
    have H := colSymbol (symbol_bilinear hKu S₂ hdot (hpolar (K := Kt))) (base htube.fst) (base htube.snd)
    apply (show IsTubeSymbol N Curv d 0 0 Kt _ from H).congr
    intro s v hv z hz hz'
    rw [show cu s v z = ((⟪k s v,z⟫_ℝ / 2) • polarField z) 0 • e₁ s v +
        ((⟪k s v,z⟫_ℝ / 2) • polarField z) 1 • e₂ s v from columns_apply _ _ _]
    change _ = (((1/2:ℝ) * ⟪k s v,z⟫_ℝ) • polarField z) 0 • e₁ s v +
      (((1/2:ℝ) * ⟪k s v,z⟫_ℝ) • polarField z) 1 • e₂ s v
    rw [show ⟪k s v,z⟫_ℝ / 2 = (1/2:ℝ) * ⟪k s v,z⟫_ℝ by ring]
  let lg (s : ℝ) (v : P) (z : ℝ²) :=
    columns (e₁ s v) (e₂ s v) ((g v - Real.log ‖z‖/2) • rotR (k s v))
  have hlg : IsTubeSymbol N Log d 0 1 Kt lg := by
    have H := (symbol_weaken hd₁ le_rfl (by decide : 0 ≤ (1:ℕ)) hg).add hKu
      (hL₂.const_smul hKu (-1:ℝ))
    have J := colSymbol (symbol_bilinear hKu S₂ H hrot) (base htube.fst) (base htube.snd)
    apply (show IsTubeSymbol N Log d 0 1 Kt _ from J).congr
    intro s v hv z hz hz'
    rw [show lg s v z = ((g v - Real.log ‖z‖/2) • rotR (k s v)) 0 • e₁ s v +
        ((g v - Real.log ‖z‖/2) • rotR (k s v)) 1 • e₂ s v from columns_apply _ _ _]
    change _ = ((g v + (-1:ℝ) * ((1/2:ℝ)*Real.log ‖z‖)) • rotR (k s v)) 0 • e₁ s v +
      ((g v + (-1:ℝ) * ((1/2:ℝ)*Real.log ‖z‖)) • rotR (k s v)) 1 • e₂ s v
    rw [show g v - Real.log ‖z‖/2 = g v + (-1:ℝ)*((1/2:ℝ)*Real.log ‖z‖) by ring]
  let D (s : ℝ) (v : P) (z : ℝ²) := (cu s v z + lg s v z) + (1/2:ℝ) • loopField L (γ · v) s
  have hLoop := (base_symbol (ρ := d) hKu (hloop hKt hKu htube)).const_smul hKu (1/2:ℝ)
  have hD : IsTubeSymbol N Corr d 0 1 Kt D :=
    ((symbol_weaken hd₁ le_rfl (by decide : 0 ≤ (1:ℕ)) hcu).add hKu hlg).add hKu
      (symbol_weaken hd₁ le_rfl (by decide : 0 ≤ (1:ℕ)) hLoop)
  have H := (symbol_weaken hd₁ (by decide : (0:ℤ) ≤ 1) le_rfl hR).add hKu hD
  apply H.congr
  intro s v hv z hz hz'
  have hmain : biotSavartMain L (lam v) (γ · v) (e₁ · v) (e₂ · v) s z =
      P₀ s v z + D s v z := by
    change columns (e₁ s v) (e₂ s v)
      ((1 + ⟪k s v,z⟫_ℝ / 2) • polarField z +
        (((Real.log (L*lam v/‖z‖)-1)/2) • rotPlane (k s v))) +
        (1/2:ℝ) • loopField L (γ · v) s = _
    have hlog' : (Real.log (L*lam v/‖z‖)-1)/2 = g v-Real.log ‖z‖/2 := by
      rw [Real.log_div (mul_pos hL (htube.framed v hv).pos).ne' hz.ne']
      unfold g
      ring
    rw [hlog',add_smul,one_smul,map_add,map_add,show rotPlane (k s v) = rotR (k s v) from (rotR_apply _).symm]
    unfold P₀ D cu lg
    abel
  rw [hmain]
  unfold P₀
  abel

end GPFilament.InnerField
