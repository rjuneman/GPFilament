/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.UpdateVortex
public import GPFilament.Approximation.EllipticSplitSteps
public import GPFilament.Approximation.Elliptic

/-! # Composition of the higher radiative corrections -/

@[expose] public noncomputable section

open Set Metric Function
open scoped ContDiff

namespace GPFilament.EllipticBatch

open ProfileUpdate SymbolCalculus

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "Fields" => ProfileUpdate.Field

theorem radiative_chain_orders {w : ℝ → ℝ} (hw : IsVortexProfile w) (l m : ℕ) :
    ∀ n : ℕ, 2 ≤ n →
    ∃ N, m ≤ N ∧ ∀ {S : Input → Prop} {Ξ : Fields ℂ},
      (∀ d, S d → StageData w N 1 d) →
      PolyField w S N smallRate 0 (-1) radius Ξ → ready w S N n 1 Ξ →
      ∃ (g : Fields ℂ) (C : ℝ) (k : ℕ), 1 ≤ C ∧ 1 ≤ k ∧
        SmoothCentered (fun d ↦ S d ∧ Gate C k d) g ∧
        PeriodicFamily (fun d ↦ S d ∧ Gate C k d) Ξ g ∧
        PolyField w (fun d ↦ S d ∧ Gate C k d) m (epsPower 2 amp) 1 0 radius g ∧
        ready w (fun d ↦ S d ∧ Gate C k d) m (n+l) 1 (Ξ+cutCorrection g) := by
  induction l with
  | zero =>
    intro n hn
    refine ⟨m,le_rfl,?_⟩
    intro S Ξ hS hΞ hR
    refine ⟨0,1,1,le_rfl,le_rfl,fun _ _ ↦ ⟨contDiffOn_const,fun _ ↦ rfl⟩,
      fun _ _ _ _ _ _ ↦ rfl,poly_zero (fun d _ ↦ epsPower_nonneg d _ d.nonneg_B),?_⟩
    rw [cut_zero,add_zero Ξ]
    exact ready_narrow hR (fun d hd ↦ hd.1)
  | succ l ih =>
    intro n hn
    obtain ⟨N,hNm,H⟩ := ih (n+1) (by omega)
    obtain ⟨M,hMN,H'⟩ := higher_step_orders hw n 1 N hn (by decide) (by omega)
    refine ⟨M,hNm.trans hMN,?_⟩
    intro S Ξ hS hΞ hR
    obtain ⟨f,C₁,k₁,hC₁,hk₁,hfS,hfP,hf,hΞ',hR'⟩ := H' hS hΞ hR
    let S₁ (d : Input) := S d ∧ Gate C₁ k₁ d
    have hR₁ : ready w S₁ N (n+1) 1 (Ξ+cutCorrection f) := by
      unfold ready nextOrders
      push_cast
      exact hR'.reindex (fun _ _ ↦ rfl) (by ring) (by ring)
    have hData (d : Input) (hd : S₁ d) : StageData w N 1 d :=
      ⟨stageOK_mono (hS d hd.1).1 hMN,(hS d hd.1).2⟩
    obtain ⟨g,C₂,k₂,hC₂,hk₂,hgS,hgP,hg,hOut⟩ := H hData (hΞ'.narrow (fun d hd ↦ hd.1)) hR₁
    let S₂ (d : Input) := S d ∧ Gate (max C₁ C₂) (max k₁ k₂) d
    have H₁ (d : Input) (hd : S₂ d) : S₁ d :=
      ⟨hd.1,gate_mono (zero_le_one.trans hC₁) (le_max_left _ _) (le_max_left _ _) d hd.2⟩
    have H₂ (d : Input) (hd : S₂ d) : S₁ d ∧ Gate C₂ k₂ d :=
      ⟨H₁ d hd,gate_mono (zero_le_one.trans hC₂) (le_max_right _ _) (le_max_right _ _) d hd.2⟩
    have htrade := hf.trade_partial (j := n-2) (by omega) (fun d _ ↦ d.nonneg_B)
    have hcast : ((n-2:ℕ):ℝ) = (n:ℝ)-2 := Nat.cast_sub hn
    have hf' : PolyField w S₂ m (epsPower 2 amp) 1 0 radius f :=
      ((htrade.reindex (fun _ _ ↦ by rw [show n-(n-2)=2 by omega])
        (by rw [hcast,Nat.cast_one]; ring) (by rw [hcast]; ring)).mono
        hNm le_rfl le_rfl (fun d _ ↦ epsPower_nonneg d _ d.nonneg_B) (fun _ _ ↦ le_rfl)).narrow
          (fun d hd ↦ hd.1)
    refine ⟨f+g,max C₁ C₂,max k₁ k₂,hC₁.trans (le_max_left _ _),hk₁.trans (le_max_left _ _),
      (hfS.narrow (fun d hd ↦ hd.1)).add (hgS.narrow H₂),
      (hfP.narrow (fun d hd ↦ hd.1)).add (hgP.narrow H₂),
      hf'.add (hg.narrow H₂) (fun d _ ↦ epsPower_nonneg d _ d.nonneg_B),?_⟩
    rw [cut_add,← add_assoc Ξ (cutCorrection f) (cutCorrection g),show n+(l+1)=n+1+l by omega]
    exact ready_narrow hOut H₂

theorem radiative_split_data {w : ℝ → ℝ} (hw : IsVortexProfile w) {J : ℕ} (hJ : 2 ≤ J) (m : ℕ) :
    ∃ (M : ℕ) (f g : Fields ℂ) (C : ℝ) (k : ℕ),
      let S := fun d ↦ RadiativeData w M d ∧ Gate C k d
      1 ≤ C ∧ SmoothCentered S (f+g) ∧ PeriodicFamily S baseProfile (f+g) ∧
      PolyField w S m (epsPower 1 amp) (-2) (-2) radius f ∧
      PolyField w S m (epsPower 2 amp) 1 0 radius g ∧
      ready w S m (J+1) 1 (baseProfile+cutCorrection (f+g)) := by
  obtain ⟨N,hm,H⟩ := radiative_chain_orders hw (J-1) m 2 (by decide)
  obtain ⟨M,hNM,H₀⟩ := first_radiative_orders hw N
  let S := RadiativeData w M
  have hS (d : Input) (hd : S d) := hd.1
  have hc : Estimate S M (fun _ ↦ univ) (gPower 1 amp) 0 radCoefficient :=
    Estimate.of_symbol (fun d hd ↦ by simpa [gPower,amp,mul_comm] using hd.2.1)
  have he : FieldBound w S M (gPower 1 (epsPower 2 amp)) (-1) 0 radius
      (radiativeError w baseProfile radCoefficient) :=
    FieldBound.of_symbol (fun d hd ↦ by
      have h : gPower 1 (epsPower 2 amp) d = d.ε^2*d.B*d.G := by dsimp [gPower,epsPower,amp]; ring
      rw [h]; exact hd.2.2)
  obtain ⟨f,C₁,k₁,hC₁,_,hfS,hfP,hf,hΞ,hRf⟩ := H₀ hS hc he (fun _ _ _ ↦ rfl)
  let S₁ (d : Input) := S d ∧ Gate C₁ k₁ d
  have hData (d : Input) (hd : S₁ d) : StageData w N 1 d :=
    ⟨stageOK_mono (hS d hd.1).1 hNM,(hS d hd.1).2⟩
  obtain ⟨g,C₂,k₂,hC₂,_,hgS,hgP,hg,hR⟩ := H hData (hΞ.narrow (fun d hd ↦ hd.1)) hRf
  let S₂ (d : Input) := S d ∧ Gate (max C₁ C₂) (max k₁ k₂) d
  have H₂ (d : Input) (hd : S₂ d) : S₁ d ∧ Gate C₂ k₂ d :=
    ⟨⟨hd.1,gate_mono (zero_le_one.trans hC₁) (le_max_left _ _) (le_max_left _ _) d hd.2⟩,
      gate_mono (zero_le_one.trans hC₂) (le_max_right _ _) (le_max_right _ _) d hd.2⟩
  refine ⟨M,f,g,max C₁ C₂,max k₁ k₂,hC₁.trans (le_max_left _ _),
    (hfS.narrow (fun d hd ↦ hd.1)).add (hgS.narrow H₂),
    (hfP.narrow (fun d hd ↦ hd.1)).add (hgP.narrow H₂),
    (hf.mono hm le_rfl le_rfl (fun d _ ↦ epsPower_nonneg d _ d.nonneg_B) (fun _ _ ↦ le_rfl)).narrow
      (fun d hd ↦ hd.1),hg.narrow H₂,?_⟩
  rw [cut_add,← add_assoc baseProfile (cutCorrection f) (cutCorrection g),← show 2+(J-1)=J+1 by omega]
  exact ready_narrow hR H₂

end GPFilament.EllipticBatch
