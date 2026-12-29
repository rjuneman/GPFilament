/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.UpdateVortex
public import GPFilament.Approximation.EllipticStep

/-! # Finite composition of the elliptic corrections -/

@[expose] public noncomputable section

open Set Metric Function
open scoped ContDiff

namespace GPFilament.EllipticBatch

open ProfileUpdate SymbolCalculus

local notation "Fields" => ProfileUpdate.Field

theorem stageOK_mono {w : ℝ → ℝ} {M N : ℕ} {d : Input}
    (h : stageOK w N d) (hm : M ≤ N) : stageOK w M d :=
  ⟨smallOperator_large hm le_rfl h.1,smallBackground_large hm le_rfl h.2⟩

theorem poly_zero {w : ℝ → ℝ} {S : Input → Prop} {m : ℕ} {A : Rate} {a b : ℝ}
    (hA : ∀ d, S d → 0 ≤ A d) :
    PolyField w S m A a b radius (0 : Fields ℂ) := by
  apply FieldBound.poly
  refine FieldBound.of_symbol (fun d hd ↦ ⟨zero_symbol (hA d hd),?_,?_⟩)
  · exact symbol_congr (zero_symbol (hA d hd)) (fun _ _ ↦ by simp [uncurry,GLSolvability.psi])
  · exact symbol_congr (zero_symbol (hA d hd)) (fun _ _ ↦ by simp [uncurry,GLSolvability.psi])

theorem cut_add (f g : Fields ℂ) : cutCorrection (f+g) = cutCorrection f+cutCorrection g := by
  funext d v y
  exact mul_add _ _ _

theorem cut_zero : cutCorrection (0 : Fields ℂ) = 0 := by
  funext d v y
  exact mul_zero _

theorem SmoothCentered.narrow {S T : Input → Prop} {f : Fields ℂ}
    (h : SmoothCentered S f) (ht : ∀ d, T d → S d) : SmoothCentered T f :=
  fun d hd ↦ h d (ht d hd)

theorem PeriodicFamily.narrow {S T : Input → Prop} {Ξ f : Fields ℂ}
    (h : PeriodicFamily S Ξ f) (ht : ∀ d, T d → S d) : PeriodicFamily T Ξ f :=
  fun d hd ↦ h d (ht d hd)

def StageData (w : ℝ → ℝ) (N θ : ℕ) (d : Input) : Prop :=
  stageOK w N d ∧ d.B ≤ 1 ∧ (θ = 0 → d.T.σ = 0)

def nextOrders (n θ : ℕ) : ℝ × ℝ := ((n:ℝ)-4+θ,(n:ℝ)-2)

def ready (w : ℝ → ℝ) (S : Input → Prop) (m n θ : ℕ) (Ξ : Fields ℂ) : Prop :=
  PolyField w S m (epsPower n amp) (nextOrders n θ).1 (nextOrders n θ).2 radius (residual w Ξ)

def output (w : ℝ → ℝ) (S : Input → Prop) (m θ : ℕ) (Ξ g : Fields ℂ) : Prop :=
  SmoothCentered S g ∧ PeriodicFamily S Ξ g ∧ PolyField w S m (epsPower (2-θ) amp) 0 (-(θ:ℝ)) radius g

theorem output_add {w : ℝ → ℝ} {S : Input → Prop} {m θ : ℕ} {Ξ f g : Fields ℂ}
    (hf : output w S m θ Ξ f) (hg : output w S m θ (Ξ+cutCorrection f) g) :
    output w S m θ Ξ (f+g) :=
  ⟨hf.1.add hg.1,hf.2.1.add hg.2.1,hf.2.2.add hg.2.2 (fun d _ ↦ epsPower_nonneg d _ d.nonneg_B)⟩

theorem output_narrow {w : ℝ → ℝ} {S T : Input → Prop} {m θ : ℕ} {Ξ f : Fields ℂ}
    (h : output w S m θ Ξ f) (hST : ∀ d, T d → S d) : output w T m θ Ξ f :=
  ⟨h.1.narrow hST,h.2.1.narrow hST,h.2.2.narrow hST⟩

theorem ready_narrow {w : ℝ → ℝ} {S T : Input → Prop} {m n θ : ℕ} {Ξ : Fields ℂ}
    (h : ready w S m n θ Ξ) (hST : ∀ d, T d → S d) : ready w T m n θ Ξ :=
  PolyField.narrow h hST

theorem ready_mono {w : ℝ → ℝ} {S : Input → Prop} {M N n θ : ℕ} {Ξ : Fields ℂ}
    (h : ready w S N n θ Ξ) (hm : M ≤ N) : ready w S M n θ Ξ :=
  PolyField.mono h hm le_rfl le_rfl (fun d _ ↦ epsPower_nonneg d _ d.nonneg_B) (fun _ _ ↦ le_rfl)

theorem elliptic_chain {w : ℝ → ℝ} (hw : IsVortexProfile w) (θ l m : ℕ) (hθ : θ ≤ 1) :
    ∀ n : ℕ, 2 ≤ n → 1 ≤ n+θ-2 →
    ∃ N, m ≤ N ∧ ∀ {S : Input → Prop} {Ξ : Fields ℂ},
      (∀ d, S d → StageData w N θ d) →
      PolyField w S N smallRate 0 (-1) radius Ξ → ready w S N n θ Ξ →
      ∃ (g : Fields ℂ) (C : ℝ) (k : ℕ), 1 ≤ C ∧ 1 ≤ k ∧
        output w (fun d ↦ S d ∧ Gate C k d) m θ Ξ g ∧
        ready w (fun d ↦ S d ∧ Gate C k d) m (n+l) θ (Ξ+cutCorrection g) := by
  induction l with
  | zero =>
    intro n hn hp
    refine ⟨m,le_rfl,?_⟩
    intro S Ξ hS hΞ hR
    refine ⟨0,1,1,le_rfl,le_rfl,⟨?_,?_,poly_zero (fun d _ ↦ epsPower_nonneg d _ d.nonneg_B)⟩,?_⟩
    · exact fun d _ ↦ ⟨contDiffOn_const,fun _ ↦ rfl⟩
    · exact fun d _ _ _ _ _ ↦ rfl
    · rw [cut_zero,add_zero Ξ]
      exact ready_narrow hR (fun d hd ↦ hd.1)
  | succ l ih =>
    intro n hn hp
    obtain ⟨N,hNm,H⟩ := ih (n+1) (by omega) (by omega)
    obtain ⟨M,hMN,H'⟩ := higher_step hw n θ N hn hθ hp
    refine ⟨M,hNm.trans hMN,?_⟩
    intro S Ξ hS hΞ hR
    obtain ⟨f,C₁,k₁,hC₁,hk₁,hfS,hfP,hf,hΞ',hR'⟩ := H' hS hΞ hR
    let S₁ (d : Input) := S d ∧ Gate C₁ k₁ d
    have hR₁ : ready w S₁ N (n+1) θ (Ξ+cutCorrection f) := by
      unfold ready nextOrders
      push_cast
      exact hR'.reindex (fun _ _ ↦ rfl) (by ring) (by ring)
    have hData (d : Input) (hd : S₁ d) : StageData w N θ d :=
      ⟨stageOK_mono (hS d hd.1).1 hMN,(hS d hd.1).2⟩
    obtain ⟨g,C₂,k₂,hC₂,hk₂,hg,hOut⟩ := H hData (hΞ'.narrow (fun d hd ↦ hd.1)) hR₁
    let S₂ (d : Input) := S d ∧ Gate (max C₁ C₂) (max k₁ k₂) d
    have H₁ (d : Input) (hd : S₂ d) : S₁ d :=
      ⟨hd.1,gate_mono (zero_le_one.trans hC₁) (le_max_left _ _) (le_max_left _ _) d hd.2⟩
    have H₂ (d : Input) (hd : S₂ d) : S₁ d ∧ Gate C₂ k₂ d :=
      ⟨H₁ d hd,gate_mono (zero_le_one.trans hC₂) (le_max_right _ _) (le_max_right _ _) d hd.2⟩
    have hf' : output w S₂ m θ Ξ f :=
      ⟨hfS.narrow (fun d hd ↦ hd.1),hfP.narrow (fun d hd ↦ hd.1),
        (hf.mono hNm le_rfl le_rfl (fun d _ ↦ epsPower_nonneg d _ d.nonneg_B) (fun _ _ ↦ le_rfl)).narrow
          (fun d hd ↦ hd.1)⟩
    refine ⟨f+g,max C₁ C₂,max k₁ k₂,hC₁.trans (le_max_left _ _),hk₁.trans (le_max_left _ _),
      output_add hf' (output_narrow hg H₂),?_⟩
    rw [cut_add,← add_assoc Ξ (cutCorrection f) (cutCorrection g),show n+(l+1)=n+1+l by omega]
    exact ready_narrow hOut H₂

theorem join_first {w : ℝ → ℝ} {S : Input → Prop} {M m n θ : ℕ} {Ξ f : Fields ℂ}
    {l N : ℕ} {C₁ : ℝ} {k₁ : ℕ}
    (hC₁ : 1 ≤ C₁) (hk₁ : 1 ≤ k₁) (hm : m ≤ N) (hNM : N ≤ M)
    (H : ∀ {T : Input → Prop} {Ξ : Fields ℂ}, (∀ d, T d → StageData w N θ d) →
      PolyField w T N smallRate 0 (-1) radius Ξ → ready w T N n θ Ξ →
      ∃ (g : Fields ℂ) (C : ℝ) (k : ℕ), 1 ≤ C ∧ 1 ≤ k ∧
        output w (fun d ↦ T d ∧ Gate C k d) m θ Ξ g ∧
        ready w (fun d ↦ T d ∧ Gate C k d) m (n+l) θ (Ξ+cutCorrection g))
    (hS : ∀ d, S d → StageData w M θ d)
    (hf : output w S N θ Ξ f)
    (hΞ : PolyField w S N smallRate 0 (-1) radius (Ξ+cutCorrection f))
    (hR : ready w (fun d ↦ S d ∧ Gate C₁ k₁ d) N n θ (Ξ+cutCorrection f)) :
    ∃ (g : Fields ℂ) (C : ℝ) (k : ℕ), 1 ≤ C ∧ 1 ≤ k ∧
      output w (fun d ↦ S d ∧ Gate C k d) m θ Ξ g ∧
      ready w (fun d ↦ S d ∧ Gate C k d) m (n+l) θ (Ξ+cutCorrection g) := by
  let S₁ (d : Input) := S d ∧ Gate C₁ k₁ d
  have hData (d : Input) (hd : S₁ d) : StageData w N θ d :=
    ⟨stageOK_mono (hS d hd.1).1 hNM,(hS d hd.1).2⟩
  obtain ⟨g,C₂,k₂,hC₂,hk₂,hg,hOut⟩ := H hData (hΞ.narrow (fun d hd ↦ hd.1)) hR
  let S₂ (d : Input) := S d ∧ Gate (max C₁ C₂) (max k₁ k₂) d
  have H₂ (d : Input) (hd : S₂ d) : S₁ d ∧ Gate C₂ k₂ d :=
    ⟨⟨hd.1,gate_mono (zero_le_one.trans hC₁) (le_max_left _ _) (le_max_left _ _) d hd.2⟩,
      gate_mono (zero_le_one.trans hC₂) (le_max_right _ _) (le_max_right _ _) d hd.2⟩
  have hf' : output w S₂ m θ Ξ f :=
    ⟨hf.1.narrow (fun d hd ↦ hd.1),hf.2.1.narrow (fun d hd ↦ hd.1),
      (hf.2.2.mono hm le_rfl le_rfl (fun d _ ↦ epsPower_nonneg d _ d.nonneg_B) (fun _ _ ↦ le_rfl)).narrow
        (fun d hd ↦ hd.1)⟩
  refine ⟨f+g,max C₁ C₂,max k₁ k₂,hC₁.trans (le_max_left _ _),hk₁.trans (le_max_left _ _),
    output_add hf' (output_narrow hg H₂),?_⟩
  rw [cut_add,← add_assoc Ξ (cutCorrection f) (cutCorrection g)]
  exact ready_narrow hOut H₂

end GPFilament.EllipticBatch
