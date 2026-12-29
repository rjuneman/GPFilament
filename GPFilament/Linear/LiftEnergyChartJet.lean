/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.LiftEnergyJet
import GPFilament.Linear.LiftGramParameter

/-! # Separate normal and axial first derivatives on a tube section -/

@[expose] public noncomputable section

open Set Metric Function
open scoped ContDiff

namespace GPFilament.LiftSize

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-- The value and the two partial derivative bounds at a point in the tube. -/
structure EnergyChartJet {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : ℝ → ℝ² → F) (s : ℝ) (y : ℝ²) (A B C : ℝ) : Prop where
  normal : EnergyJet (f s) y A B
  axial : EnergyJet (fun u ↦ f u y) s A C

namespace EnergyChartJet

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {f g : ℝ → ℝ² → F} {s : ℝ} {y : ℝ²} {A B C D E G : ℝ}

theorem mono (hf : EnergyChartJet f s y A B C) (hA : A ≤ D) (hB : B ≤ E) (hC : C ≤ G) :
    EnergyChartJet f s y D E G := ⟨hf.normal.mono hA hB,hf.axial.mono hA hC⟩

theorem const (v : F) (s : ℝ) (y : ℝ²) : EnergyChartJet (fun _ _ ↦ v) s y ‖v‖ 0 0 :=
  ⟨EnergyJet.const v y,EnergyJet.const v s⟩

theorem add (hf : EnergyChartJet f s y A B C) (hg : EnergyChartJet g s y D E G) :
    EnergyChartJet (fun u z ↦ f u z + g u z) s y (A + D) (B + E) (C + G) :=
  ⟨hf.normal.add hg.normal,hf.axial.add hg.axial⟩

theorem sub (hf : EnergyChartJet f s y A B C) (hg : EnergyChartJet g s y D E G) :
    EnergyChartJet (fun u z ↦ f u z - g u z) s y (A + D) (B + E) (C + G) :=
  ⟨hf.normal.sub hg.normal,hf.axial.sub hg.axial⟩

theorem mul {f g : ℝ → ℝ² → ℂ} (hf : EnergyChartJet f s y A B C) (hg : EnergyChartJet g s y D E G) :
    EnergyChartJet (fun u z ↦ f u z * g u z) s y (A * D) (A * E + D * B) (A * G + D * C) :=
  ⟨hf.normal.mul hg.normal,hf.axial.mul hg.axial⟩

theorem const_mul {f : ℝ → ℝ² → ℂ} (q : ℂ) (hf : EnergyChartJet f s y A B C) :
    EnergyChartJet (fun u z ↦ q * f u z) s y (‖q‖ * A) (‖q‖ * B) (‖q‖ * C) :=
  ⟨hf.normal.const_mul q,hf.axial.const_mul q⟩

theorem ofReal {f : ℝ → ℝ² → ℝ} (hf : EnergyChartJet f s y A B C) :
    EnergyChartJet (fun u z ↦ (f u z : ℂ)) s y A B C :=
  ⟨hf.normal.ofReal,hf.axial.ofReal⟩

theorem exp {f : ℝ → ℝ² → ℂ} (hf : EnergyChartJet f s y A B C) {M : ℝ}
    (hM : ‖Complex.exp (f s y)‖ ≤ M) :
    EnergyChartJet (fun u z ↦ Complex.exp (f u z)) s y M (M * B) (M * C) :=
  ⟨hf.normal.exp hM,hf.axial.exp hM⟩

theorem inv {f : ℝ → ℝ² → ℂ} (hf : EnergyChartJet f s y A B C) {δ : ℝ}
    (hδ : 0 < δ) (hδf : δ ≤ ‖f s y‖) :
    EnergyChartJet (fun u z ↦ (f u z)⁻¹) s y δ⁻¹ (δ⁻¹ ^ 2 * B) (δ⁻¹ ^ 2 * C) :=
  ⟨hf.normal.inv hδ hδf,hf.axial.inv hδ hδf⟩

theorem normal_only {f : ℝ² → F} {A B : ℝ} (hf : EnergyJet f y A B) :
    EnergyChartJet (fun _ z ↦ f z) s y A B 0 :=
  ⟨hf,⟨differentiableAt_const _,hf.value,by simp⟩⟩

theorem axial_only {f : ℝ → F} {A C : ℝ} (hf : EnergyJet f s A C) :
    EnergyChartJet (fun u _ ↦ f u) s y A 0 C :=
  ⟨⟨differentiableAt_const _,hf.value,by simp⟩,hf⟩

theorem deriv_le (hf : EnergyChartJet f s y A B C) : ‖deriv (fun u ↦ f u y) s‖ ≤ C := by
  unfold deriv
  exact (((fderiv ℝ (fun u ↦ f u y) s).le_opNorm (1 : ℝ)).trans_eq (by simp)).trans hf.axial.gradient

end EnergyChartJet

section TubeJets

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {T : ℝ} {D : Set ℝ²} {f : ℝ → ℝ² → ℝ → F}

/-- Smoothness of the normal slice of a tube field. -/
theorem tube_slice_contDiffAt {t : ℝ} (ht : t ∈ Icc 0 T) (s : ℝ) {y : ℝ²} (hD : IsOpen D) (hy : y ∈ D)
    (hf : ContDiffOn ℝ ∞ (fun p : (ℝ × ℝ²) × ℝ ↦ f p.1.1 p.1.2 p.2)
      ((univ ×ˢ D) ×ˢ Icc 0 T)) :
    ContDiffAt ℝ ∞ (fun z ↦ f s z t) y := by
  let A (z : ℝ²) : (ℝ × ℝ²) × ℝ := ((s,z),t)
  have hA : ContDiff ℝ ∞ A := (contDiff_const.prodMk contDiff_id).prodMk contDiff_const
  have hm : MapsTo A D ((univ ×ˢ D) ×ˢ Icc 0 T) := fun z hz ↦ ⟨⟨mem_univ _,hz⟩,ht⟩
  exact (hf.comp hA.contDiffOn hm).contDiffAt (hD.mem_nhds hy)

/-- The zero-order tube field with its first normal and axial derivatives. -/
theorem tube_value_energyJet (hT : 0 < T) (hD : IsOpen D) {t : ℝ} (ht : t ∈ Icc 0 T)
    (s : ℝ) {y : ℝ²} (hy : y ∈ D)
    (hf : ContDiffOn ℝ ∞ (fun p : (ℝ × ℝ²) × ℝ ↦ f p.1.1 p.1.2 p.2)
      ((univ ×ˢ D) ×ˢ Icc 0 T)) {A B C : ℝ}
    (hA : ‖tubeJet T f 0 0 0 s y t‖ ≤ A)
    (hB : ‖tubeJet T f 1 0 0 s y t‖ ≤ B)
    (hC : ‖tubeJet T f 0 1 0 s y t‖ ≤ C) :
    EnergyChartJet (fun u z ↦ f u z t) s y A B C := by
  have hv : ‖f s y t‖ ≤ A := by
    simpa only [tubeJet,iteratedDerivWithin_zero,iteratedDeriv_zero,norm_iteratedFDeriv_zero] using hA
  refine ⟨⟨(tube_slice_contDiffAt ht s hD hy hf).differentiableAt (by simp),hv,?_⟩,?_⟩
  · simpa only [tubeJet,iteratedDerivWithin_zero,iteratedDeriv_zero,norm_iteratedFDeriv_one] using hB
  · let u : Fin 0 → ℝ² := Fin.elim0
    have hh := gram_hasDeriv_jet_s hT hD hy hf ht s 0 u
    rw [show (fun a ↦ gramJetValue f 0 u a y t) = fun a ↦ f a y t from
      funext (fun a ↦ gramJetValue_zero u a y t)] at hh
    refine ⟨hh.differentiableAt,hv,?_⟩
    rw [hh.hasFDerivAt.fderiv,ContinuousLinearMap.norm_toSpanSingleton]
    exact (gram_jet_eval_le u (fun i ↦ i.elim0) 1 0 s y t).trans hC

/-- A unit normal component with its first normal and axial derivatives. -/
theorem tube_normal_energyJet (hT : 0 < T) (hD : IsOpen D) {t : ℝ} (ht : t ∈ Icc 0 T)
    (s : ℝ) {y : ℝ²} (hy : y ∈ D)
    (hf : ContDiffOn ℝ ∞ (fun p : (ℝ × ℝ²) × ℝ ↦ f p.1.1 p.1.2 p.2)
      ((univ ×ˢ D) ×ˢ Icc 0 T)) {u : ℝ²} (hu : ‖u‖ ≤ 1) {A B C : ℝ}
    (hA : ‖tubeJet T f 1 0 0 s y t‖ ≤ A)
    (hB : ‖tubeJet T f 2 0 0 s y t‖ ≤ B)
    (hC : ‖tubeJet T f 1 1 0 s y t‖ ≤ C) :
    EnergyChartJet (fun a z ↦ fderiv ℝ (fun v ↦ f a v t) z u) s y A B C := by
  have hn := (normal_component_jet (tube_slice_contDiffAt ht s hD hy hf) hu).mono
    (by simpa only [tubeJet,iteratedDerivWithin_zero,iteratedDeriv_zero,norm_iteratedFDeriv_one] using hA)
    (by simpa only [tubeJet,iteratedDerivWithin_zero,iteratedDeriv_zero] using hB)
  refine ⟨hn,?_⟩
  have hh := gram_hasDeriv_jet_s hT hD hy hf ht s 1 (fun _ ↦ u)
  simp only [gramJetValue_one] at hh
  refine ⟨hh.differentiableAt,hn.value,?_⟩
  rw [hh.hasFDerivAt.fderiv,ContinuousLinearMap.norm_toSpanSingleton]
  exact (gram_jet_eval_le (fun _ ↦ u) (fun _ ↦ hu) 1 0 s y t).trans hC

end TubeJets

end GPFilament.LiftSize

end
