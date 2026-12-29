/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Inner.RelativePhase
import GPFilament.Inner.PhaseRateIdentity
import GPFilament.Inner.PhaseRateNormal
import GPFilament.Inner.PhaseRateAxis
import GPFilament.Phase.IntegratedRest

/-! # The rate of the relative phase in the moving tube -/

@[expose] public noncomputable section

open Set Function ContinuousLinearMap
open scoped ContDiff InnerProductSpace Matrix

namespace GPFilament

open PhaseKernel PhaseRate NormalKernel

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

set_option maxHeartbeats 1500000 in
/-- A7, I8: the derivative of the relative phase in the time of the parameters, at a fixed point of the tube coordinates. It has the factor `a` of the velocity of the curve, and
it stays bounded at the axis up to a logarithm. -/
theorem phase_rate {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {L m : ℝ} (hL : 0 < L) (hm : 0 < m) (M : ℕ → ℝ) : ∃ d > 0, ∀ N : ℕ, ∃ C : ℝ,
    ∀ {a T ρ₀ : ℝ} {K : Set P} {lam : ℝ × P → ℝ} {γ e₁ e₂ : ℝ → ℝ × P → ℝ³} {Φ : ℝ → ℝ × P → ℝ² → ℝ} {β : ℝ → ℝ × P → ℝ}, 0 < a → 0 < T → 0 < ρ₀ → Convex ℝ K → UniqueDiffOn ℝ K →
      IsTubeFamily L (N + 6) M m (Icc 0 T ×ˢ K) lam γ e₁ e₂ →
      (∀ f ∈ ({γ, e₁, e₂} : Set (ℝ → ℝ × P → ℝ³)), IsBoundedFamily (N + 5) M (Icc 0 T ×ˢ K) fun s v ↦ a⁻¹ • fderivWithin ℝ (f s) (Icc 0 T ×ˢ K) v (1, 0)) →
      IsRelativePhase L ρ₀ (Icc 0 T ×ˢ K) γ e₁ e₂ Φ β → ContDiffOn ℝ ∞ (fun p : (ℝ × (ℝ × P)) × ℝ² ↦ Φ p.1.1 p.1.2 p.2) ((univ ×ˢ (Icc 0 T ×ˢ K)) ×ˢ {z | 0 < ‖z‖ ∧ ‖z‖ < ρ₀}) →
      IsTubeSymbol N C (min d ρ₀) 0 1 (Icc 0 T ×ˢ K) fun s v z ↦ a⁻¹ * fderivWithin ℝ (Φ s · z) (Icc 0 T ×ˢ K) v (1, 0) := by
  obtain ⟨ds,hds,hspace⟩ := biot_savart_expansion (P := ℝ × P) hL hm M
  obtain ⟨dt,hdt,htime⟩ := phase_time_expansion (P := ℝ × P) hL hm M
  let d := min ds (min dt 1)
  have hd : 0 < d := lt_min hds (lt_min hdt zero_lt_one)
  have hd₁ : d ≤ 1 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨d,hd,?_⟩
  intro N
  obtain ⟨Bs,hspace⟩ := hspace N
  obtain ⟨Bt,htime⟩ := htime N
  obtain ⟨B,_,hbase⟩ := boundedFamily_jetBound (H := ℝ × P) (E := ℝ³) (N+5) M
  obtain ⟨Bl,hloop⟩ := loop_jet (Q := ℝ × P) hL hm M N
  obtain ⟨Bk,hcoeff⟩ := coefficient_jet (Q := ℝ × P) hL hm M N
  obtain ⟨Bz,hcoord⟩ := normal_coordinates (Q := ℝ × P) N hd₁
  obtain ⟨Bp,hpolar⟩ := polar_symbol (Q := ℝ × P) N hd₁
  obtain ⟨Bg,hlog⟩ := log_symbol (Q := ℝ × P) N hd₁
  let J (x y n : ℝ) := n * (2:ℝ)^N * ((2:ℝ)^N * max x 0) * ((2:ℝ)^N * max y 0)
  let A (x n : ℝ) := n * ((2:ℝ)^N * max x 0)
  let pos := fun r : ℝ ↦ max r 0
  let μ := ContinuousLinearMap.mul ℝ ℝ
  let S₃ := ContinuousLinearMap.lsmul ℝ ℝ (E := ℝ³)
  let S₂ := ContinuousLinearMap.lsmul ℝ ℝ (E := ℝ²)
  let I₃ := innerSL ℝ (E := ℝ³)
  let I₂ := innerSL ℝ (E := ℝ²)
  let col (x y : ℝ) := J (A x ‖(EuclideanSpace.proj (0 : Fin 2) : ℝ² →L[ℝ] ℝ)‖) y ‖S₃‖ +
    J (A x ‖(EuclideanSpace.proj (1 : Fin 2) : ℝ² →L[ℝ] ℝ)‖) y ‖S₃‖
  let Kb := ‖ContinuousLinearMap.fst ℝ ℝ² ℝ‖ * Bk
  let Gb := ‖ContinuousLinearMap.snd ℝ ℝ² ℝ‖ * Bk
  let Zb := col Bz B
  let Vb := B + pos Zb
  let Pb := col Bp B
  let logHalf := |(1/2:ℝ)| *Bg
  let Kg := ‖rotR‖ * Kb
  let Curv := col (J (|(1/2:ℝ)| * J Kb Bz ‖I₂‖) Bp ‖S₂‖) B
  let Log := col (J (pos Gb + |(-1:ℝ)| *logHalf) Kg ‖S₂‖) B
  let Corr := (pos Curv + Log) + pos (|(1/2:ℝ)| *Bl)
  let Rot := col Kg B
  let C := (((pos Bt + pos (J Bs Vb ‖I₃‖)) + pos (J Pb Zb ‖I₃‖)) + J Corr Vb ‖I₃‖) +
    J logHalf (J B Rot ‖I₃‖) ‖μ‖
  refine ⟨C,?_⟩
  intro a T ρ₀ K lam γ e₁ e₂ Φ β ha hT hρ₀ hK hu hTube hVel hΦ hΦs
  let Kt := Icc 0 T ×ˢ K
  let hKt : Convex ℝ Kt := (convex_Icc _ _).prod hK
  let hKu : UniqueDiffOn ℝ Kt := (uniqueDiffOn_Icc hT).prod hu
  let S := (univ : Set ℝ) ×ˢ Kt
  have hS : UniqueDiffOn ℝ S := uniqueDiffOn_univ.prod hKu
  let V (f : ℝ → ℝ × P → ℝ³) (s : ℝ) (v : ℝ × P) :=
    a⁻¹ • fderivWithin ℝ (f s) Kt v (1,0)
  let X := V γ
  let E₁ := V e₁
  let E₂ := V e₂
  let Z (s : ℝ) (v : ℝ × P) (z : ℝ²) := z 0 • E₁ s v + z 1 • E₂ s v
  let Y (s : ℝ) (v : ℝ × P) (z : ℝ²) := X s v + Z s v z
  let x (s : ℝ) (v : ℝ × P) (z : ℝ²) := tubePoint (γ · v) (e₁ · v) (e₂ · v) s z
  have htube := PhaseKernel.IsTubeFamily.of_le hTube (show N+5 ≤ N+6 by omega)
  have hX : IsBoundedFamily (N+5) M Kt X := hVel γ (by simp)
  have hE₁ : IsBoundedFamily (N+5) M Kt E₁ := hVel e₁ (by simp)
  have hE₂ : IsBoundedFamily (N+5) M Kt E₂ := hVel e₂ (by simp)
  have hp (v : ℝ × P) (hv : v ∈ Kt) : Periodic (γ · v) L := (hTube.periodic v hv).1
  have hXp (v : ℝ × P) (hv : v ∈ Kt) : Periodic (X · v) L := scaled_periodic hp hv (1,0)
  obtain ⟨hsep,hR⟩ := hspace hKt hKu htube
  have hR := hR.shrink (show d ≤ ds from min_le_left _ _)
  have ht := (htime hKt hKu htube hX hXp).shrink (show d ≤ dt from
    (min_le_right _ _).trans (min_le_left _ _))
  have base {f : ℝ → ℝ × P → ℝ³} (hf : IsBoundedFamily (N+5) M Kt f) :
      IsTubeSymbol N B d 0 0 Kt (fun s v _ ↦ f s v) :=
    base_symbol hKu ((hbase hf).of_le_order (by omega))
  have colSymbol {D : ℝ} {a₀ : ℤ} {b₀ : ℕ} {u : ℝ → ℝ × P → ℝ² → ℝ²}
      {f g : ℝ → ℝ × P → ℝ³} (hu : IsTubeSymbol N D d a₀ b₀ Kt u)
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
  have hZ := colSymbol (hcoord (K := Kt)) (base hE₁) (base hE₂)
  have hY := (base hX).add hKu (symbol_weaken hd₁ (by decide : (0:ℤ) ≤ 1) le_rfl hZ)
  let P₀ (s : ℝ) (v : ℝ × P) (z : ℝ²) := columns (e₁ s v) (e₂ s v) (polarField z)
  have hP : IsTubeSymbol N Pb d (-1) 0 Kt P₀ :=
    colSymbol (hpolar (K := Kt)) (base htube.fst) (base htube.snd)
  let k (s : ℝ) (v : ℝ × P) := normalCurvature (lam v) (γ · v) (e₁ · v) (e₂ · v) s
  let g (v : ℝ × P) := (Real.log (L*lam v)-1)/2
  have hcoeff' := hcoeff hKu htube
  have hk : IsTubeSymbol N Kb d 0 0 Kt (fun s v _ ↦ k s v) :=
    base_symbol hKu (hcoeff'.clm (ContinuousLinearMap.fst ℝ ℝ² ℝ) hS)
  have hg : IsTubeSymbol N Gb d 0 0 Kt (fun _ v _ ↦ g v) :=
    base_symbol hKu (hcoeff'.clm (ContinuousLinearMap.snd ℝ ℝ² ℝ) hS)
  have hrot := base_symbol (ρ := d) hKu ((hcoeff'.clm (ContinuousLinearMap.fst ℝ ℝ² ℝ) hS).clm rotR hS)
  let R (s : ℝ) (v : ℝ × P) := columns (e₁ s v) (e₂ s v) (rotR (k s v))
  have hRot : IsTubeSymbol N Rot d 0 0 Kt (fun s v _ ↦ R s v) :=
    colSymbol hrot (base htube.fst) (base htube.snd)
  have hL₂ := (hlog (K := Kt)).const_smul hKu (1/2:ℝ)
  have hdot := (symbol_bilinear hKu I₂ hk (hcoord (K := Kt))).const_smul hKu (1/2:ℝ)
  let cu (s : ℝ) (v : ℝ × P) (z : ℝ²) := columns (e₁ s v) (e₂ s v) ((⟪k s v,z⟫_ℝ /2) • polarField z)
  have hcu : IsTubeSymbol N Curv d 0 0 Kt cu := by
    have H := colSymbol (symbol_bilinear hKu S₂ hdot (hpolar (K := Kt))) (base htube.fst) (base htube.snd)
    apply (show IsTubeSymbol N Curv d 0 0 Kt _ from H).congr
    intro s v hv z hz hz'
    rw [show cu s v z = ((⟪k s v,z⟫_ℝ / 2) • polarField z) 0 • e₁ s v +
        ((⟪k s v,z⟫_ℝ / 2) • polarField z) 1 • e₂ s v from columns_apply _ _ _]
    change _ = (((1/2:ℝ) * ⟪k s v,z⟫_ℝ) • polarField z) 0 • e₁ s v +
      (((1/2:ℝ) * ⟪k s v,z⟫_ℝ) • polarField z) 1 • e₂ s v
    rw [show ⟪k s v,z⟫_ℝ / 2 = (1/2:ℝ) * ⟪k s v,z⟫_ℝ by ring]
  let lg (s : ℝ) (v : ℝ × P) (z : ℝ²) :=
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
  let D (s : ℝ) (v : ℝ × P) (z : ℝ²) := (cu s v z + lg s v z) + (1/2:ℝ) • loopField L (γ · v) s
  have hLoop := (base_symbol (ρ := d) hKu (hloop hKt hKu htube)).const_smul hKu (1/2:ℝ)
  have hD : IsTubeSymbol N Corr d 0 1 Kt D :=
    ((symbol_weaken hd₁ le_rfl (by decide : 0 ≤ (1:ℕ)) hcu).add hKu hlg).add hKu
      (symbol_weaken hd₁ le_rfl (by decide : 0 ≤ (1:ℕ)) hLoop)
  have H₁ := symbol_weaken hd₁ le_rfl (by decide : 0 ≤ (1:ℕ)) ht
  have H₂ := symbol_weaken hd₁ (by decide : (0:ℤ) ≤ 1) le_rfl (symbol_bilinear hKu I₃ hR hY)
  have H₃ : IsTubeSymbol N (J Pb Zb ‖I₃‖) d 0 0 Kt
      (fun s v z ↦ ⟪P₀ s v z, Z s v z⟫_ℝ) := symbol_bilinear hKu I₃ hP hZ
  have H₄ := symbol_bilinear hKu I₃ hD hY
  have H₅ : IsTubeSymbol N (J logHalf (J B Rot ‖I₃‖) ‖μ‖) d 0 1 Kt
      (fun s v z ↦ ((1/2:ℝ)*Real.log ‖z‖) * ⟪X s v,R s v⟫_ℝ) :=
    symbol_bilinear hKu μ hL₂ (symbol_bilinear hKu I₃ (base hX) hRot)
  apply (((((H₁.add hKu H₂).add hKu
      (symbol_weaken hd₁ le_rfl (by decide : 0 ≤ (1:ℕ)) H₃)).add hKu H₄).add hKu H₅).shrink
    (min_le_left _ _)).congr
  intro s v hv z hz hz'
  have hzd := hz'.trans_le (min_le_left _ _)
  rw [rate_identity (a := a) hL hKt hKu hΦ hΦs hTube.curve.smooth hTube.fst.smooth hTube.snd.smooth
    hp s hv hz (hz'.trans_le (min_le_right _ _)) (hsep s v hv z hz (hzd.trans_le (min_le_left _ _))) (1,0)]
  have hmain : biotSavartMain L (lam v) (γ · v) (e₁ · v) (e₂ · v) s z =
      P₀ s v z + D s v z := by
    change columns (e₁ s v) (e₂ s v)
      ((1 + ⟪k s v,z⟫_ℝ / 2) • polarField z +
        ((Real.log (L*lam v / ‖z‖)-1)/2) • rotPlane (k s v)) +
      (1/2:ℝ) • loopField L (γ · v) s = _
    rw [Real.log_div (mul_pos hL (hTube.framed v hv).pos).ne' hz.ne']
    have hlogEq : (Real.log (L*lam v) - Real.log ‖z‖ - 1)/2 =
        g v - Real.log ‖z‖/2 := by dsimp [g]; ring
    rw [hlogEq,show rotPlane (k s v) = rotR (k s v) from (rotR_apply _).symm,add_smul,one_smul,map_add,map_add]
    dsimp only [P₀,D,cu,lg]
    abel
  have htem : phaseRateMain (lam v) (γ · v) (e₁ · v) (e₂ · v) (X · v) s z =
      ((1/2:ℝ)*Real.log ‖z‖) * ⟪X s v,R s v⟫_ℝ - ⟪P₀ s v z,X s v⟫_ℝ := by
    simp only [phaseRateMain,R,P₀,columns_apply,k,rotR_apply,rotPlane,inner_add_left,inner_add_right,
      real_inner_smul_left,real_inner_smul_right]
    simp only [PiLp.inner_apply,Fin.sum_univ_two,Fin.sum_univ_three,Real.inner_apply,
      Matrix.cons_val_zero,Matrix.cons_val_one]
    ring
  let Bv := loopBiotSavart L (γ · v) (x s v z)
  let Rt := loopPhaseRate L (γ · v) (X · v) (x s v z)
  change Rt + ⟪Bv,X s v + z 0 • E₁ s v + z 1 • E₂ s v⟫_ℝ =
    (((Rt - phaseRateMain (lam v) (γ · v) (e₁ · v) (e₂ · v) (X · v) s z +
      ⟪Bv - biotSavartMain L (lam v) (γ · v) (e₁ · v) (e₂ · v) s z,Y s v z⟫_ℝ) +
      ⟪P₀ s v z,Z s v z⟫_ℝ) + ⟪D s v z,Y s v z⟫_ℝ) +
      ((1/2:ℝ)*Real.log ‖z‖) * ⟪X s v,R s v⟫_ℝ
  simp only [hmain,htem,Y,Z,inner_add_left,inner_sub_left,inner_add_right]
  ring

end GPFilament

end
