/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.FarPhaseIncrement
public import GPFilament.Approximation.FarPhaseKernel

@[expose] public noncomputable section

open Set Metric Function MeasureTheory
open scoped ContDiff InnerProductSpace

namespace GPFilament.FarPhase

open PhaseKernel

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

def bsRegular (ρ L : ℝ) (c : ℝ → ℝ³) (x : ℝ³) : ℝ³ :=
  (1/2:ℝ) • ∫ s in (0:ℝ)..L, Field.cross (deriv c s) (regularKernel ρ (x-c s))

def rateRegular (ρ L : ℝ) (c X : ℝ → ℝ³) (x : ℝ³) : ℝ :=
  (1/2:ℝ) * ∫ s in (0:ℝ)..L, ⟪Field.cross (X s) (regularKernel ρ (x-c s)),deriv c s⟫_ℝ

def incrementRegular (ρ L : ℝ) (c g : ℝ → ℝ³) (x : ℝ³) : ℝ :=
  ∫ σ in (0:ℝ)..1, rateRegular ρ L (fun s ↦ c s+σ • g s) g x

theorem bsRegular_eq {ρ : ℝ} (hρ : 0 < ρ) (L : ℝ) (c : ℝ → ℝ³) (x : ℝ³)
    (hx : ∀ s, ρ ≤ ‖x-c s‖) : bsRegular ρ L c x = loopBiotSavart L c x := by
  unfold bsRegular loopBiotSavart
  congr 1
  apply intervalIntegral.integral_congr
  intro s _
  dsimp only
  rw [regularKernel_eq hρ (hx s),inverseSquare,map_smul,Field.cross_apply]

theorem rateRegular_eq {ρ : ℝ} (hρ : 0 < ρ) (L : ℝ) (c X : ℝ → ℝ³) (x : ℝ³)
    (hx : ∀ s, ρ ≤ ‖x-c s‖) : rateRegular ρ L c X x = loopPhaseRate L c X x := by
  unfold rateRegular loopPhaseRate
  congr 1
  apply intervalIntegral.integral_congr
  intro s _
  dsimp only
  rw [regularKernel_eq hρ (hx s),inverseSquare,map_smul,Field.cross_apply,real_inner_smul_left]

theorem incrementRegular_eq {ρ : ℝ} (hρ : 0 < ρ) (L : ℝ) (c g : ℝ → ℝ³) (x : ℝ³)
    (hx : ∀ σ ∈ Icc (0:ℝ) 1, ∀ s, ρ ≤ ‖x-(c s+σ • g s)‖) :
    incrementRegular ρ L c g x = phaseIncrement L c g x := by
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le zero_le_one]
  exact fun σ hσ ↦ rateRegular_eq hρ L _ _ x (hx σ hσ)

theorem compactInterval_smooth {H E : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {S : Set H} (hS : Convex ℝ S) (hu : UniqueDiffOn ℝ S)
    {a b : ℝ} (hab : a < b) {F : H → ℝ → E}
    (hF : ContDiffOn ℝ ∞ (uncurry F) (S ×ˢ Icc a b)) :
    ContDiffOn ℝ ∞ (fun x ↦ ∫ t in a..b, F x t) S := by
  simpa only [inter_univ] using interval_integral_contDiffOn hS isOpen_univ
    (by simpa only [inter_univ] using hu) hab (F := F)
    (by simpa only [inter_univ] using hF)

theorem bsRegular_smooth {ρ L : ℝ} (hρ : 0 < ρ) (hL : 0 < L)
    {K : Set P} (hK : Convex ℝ K) (hu : UniqueDiffOn ℝ K) {γ : ℝ → P → ℝ³}
    (hγ : ContDiffOn ℝ ∞ (uncurry γ) (univ ×ˢ K)) :
    ContDiffOn ℝ ∞ (fun p : ℝ³ × P ↦ bsRegular ρ L (γ · p.2) p.1) (univ ×ˢ K) := by
  let S : Set ((ℝ³ × P) × ℝ) := (univ ×ˢ K) ×ˢ Icc 0 L
  let F (p : ℝ³ × P) (s : ℝ) := Field.cross (deriv (γ · p.2) s) (regularKernel ρ (p.1-γ s p.2))
  have hs : ContDiff ℝ ∞ (fun p : (ℝ³ × P) × ℝ ↦ (p.2,p.1.2)) :=
    contDiff_snd.prodMk contDiff_fst.snd
  have hm : MapsTo (fun p : (ℝ³ × P) × ℝ ↦ (p.2,p.1.2)) S (univ ×ˢ K) :=
    fun p hp ↦ ⟨mem_univ _,hp.1.2⟩
  have hD := (spatial_deriv_smooth hu hγ).comp hs.contDiffOn hm
  have hC := hγ.comp hs.contDiffOn hm
  have hG := (regularKernel_smooth hρ).comp_contDiffOn (contDiff_fst.fst.contDiffOn.sub hC)
  have hF : ContDiffOn ℝ ∞ (uncurry F) S :=
    (Field.cross.contDiff.comp_contDiffOn hD).clm_apply hG
  exact (compactInterval_smooth (convex_univ.prod hK) (uniqueDiffOn_univ.prod hu) hL hF).const_smul _

theorem rateRegular_smooth {ρ L : ℝ} (hρ : 0 < ρ) (hL : 0 < L)
    {K : Set P} (hK : Convex ℝ K) (hu : UniqueDiffOn ℝ K) {γ X : ℝ → P → ℝ³}
    (hγ : ContDiffOn ℝ ∞ (uncurry γ) (univ ×ˢ K))
    (hX : ContDiffOn ℝ ∞ (uncurry X) (univ ×ˢ K)) :
    ContDiffOn ℝ ∞ (fun p : ℝ³ × P ↦ rateRegular ρ L (γ · p.2) (X · p.2) p.1) (univ ×ˢ K) := by
  let S : Set ((ℝ³ × P) × ℝ) := (univ ×ˢ K) ×ˢ Icc 0 L
  let F (p : ℝ³ × P) (s : ℝ) :=
    ⟪Field.cross (X s p.2) (regularKernel ρ (p.1-γ s p.2)),deriv (γ · p.2) s⟫_ℝ
  have hs : ContDiff ℝ ∞ (fun p : (ℝ³ × P) × ℝ ↦ (p.2,p.1.2)) :=
    contDiff_snd.prodMk contDiff_fst.snd
  have hm : MapsTo (fun p : (ℝ³ × P) × ℝ ↦ (p.2,p.1.2)) S (univ ×ˢ K) :=
    fun p hp ↦ ⟨mem_univ _,hp.1.2⟩
  have hD := (spatial_deriv_smooth hu hγ).comp hs.contDiffOn hm
  have hC := hγ.comp hs.contDiffOn hm
  have hX' := hX.comp hs.contDiffOn hm
  have hG := (regularKernel_smooth hρ).comp_contDiffOn (contDiff_fst.fst.contDiffOn.sub hC)
  have hF : ContDiffOn ℝ ∞ (uncurry F) S :=
    ((Field.cross.contDiff.comp_contDiffOn hX').clm_apply hG).inner ℝ hD
  exact (contDiffOn_const (c := (1/2:ℝ))).mul
    (compactInterval_smooth (convex_univ.prod hK) (uniqueDiffOn_univ.prod hu) hL hF)

set_option maxHeartbeats 600000 in
theorem incrementRegular_smooth {ρ L : ℝ} (hρ : 0 < ρ) (hL : 0 < L)
    {K : Set P} (hK : Convex ℝ K) (hu : UniqueDiffOn ℝ K) {γ g : ℝ → P → ℝ³}
    (hγ : ContDiffOn ℝ ∞ (uncurry γ) (univ ×ˢ K))
    (hg : ContDiffOn ℝ ∞ (uncurry g) (univ ×ˢ K)) :
    ContDiffOn ℝ ∞ (fun p : ℝ³ × P ↦ incrementRegular ρ L (γ · p.2) (g · p.2) p.1) (univ ×ˢ K) := by
  let I := Icc (0:ℝ) 1
  let S := K ×ˢ I
  let F (s : ℝ) (p : P × ℝ) := γ s p.1+p.2 • g s p.1
  let G (s : ℝ) (p : P × ℝ) := g s p.1
  have ha : ContDiff ℝ ∞ (fun p : ℝ × (P × ℝ) ↦ (p.1,p.2.1)) :=
    contDiff_fst.prodMk contDiff_snd.fst
  have hm : MapsTo (fun p : ℝ × (P × ℝ) ↦ (p.1,p.2.1)) (univ ×ˢ S) (univ ×ˢ K) :=
    fun p hp ↦ ⟨mem_univ _,hp.2.1⟩
  have hG : ContDiffOn ℝ ∞ (uncurry G) (univ ×ˢ S) := (hg.comp ha.contDiffOn hm).congr (fun _ _ ↦ rfl)
  have hF : ContDiffOn ℝ ∞ (uncurry F) (univ ×ˢ S) :=
    (hγ.comp ha.contDiffOn hm).add (contDiff_snd.snd.contDiffOn.smul hG)
  have H := rateRegular_smooth (K := S) (γ := F) (X := G) hρ hL (hK.prod (convex_Icc 0 1)) (hu.prod (uniqueDiffOn_Icc zero_lt_one)) hF hG
  let A (p : (ℝ³ × P) × ℝ) : ℝ³ × (P × ℝ) := (p.1.1,(p.1.2,p.2))
  have hA : ContDiff ℝ ∞ A := contDiff_fst.fst.prodMk (contDiff_fst.snd.prodMk contDiff_snd)
  have hAm : MapsTo A ((univ ×ˢ K) ×ˢ I) (univ ×ˢ S) := fun _ h ↦ ⟨mem_univ _,h.1.2,h.2⟩
  have H' := compactInterval_smooth (S := (univ : Set ℝ³) ×ˢ K) (convex_univ.prod hK) (uniqueDiffOn_univ.prod hu) zero_lt_one
    (F := fun p σ ↦ rateRegular ρ L (fun s ↦ γ s p.2+σ • g s p.2) (g · p.2) p.1)
    ((H.comp hA.contDiffOn hAm).congr (fun _ _ ↦ rfl))
  exact H'.congr (fun _ _ ↦ rfl)

theorem cutoff_eq {ρ L T : ℝ} (hρ : 0 < ρ)
    {γ g : ℝ → ℝ → ℝ³} {ζ : ℝ³ → ℝ → ℝ}
    (hsep : ∀ x, ∀ t ∈ Icc 0 T, ζ x t ≠ 0 → ∀ s, ∀ σ ∈ Icc (0:ℝ) 1, ρ ≤ ‖x-(γ s t+σ • g s t)‖) :
    EqOn (uncurry fun x t ↦ ζ x t • loopBiotSavart L (γ · t) x)
      (uncurry fun x t ↦ ζ x t • bsRegular ρ L (γ · t) x) (univ ×ˢ Icc 0 T) ∧
    EqOn (uncurry fun x t ↦ ζ x t * phaseIncrement L (γ · t) (g · t) x)
      (uncurry fun x t ↦ ζ x t * incrementRegular ρ L (γ · t) (g · t) x)
      (univ ×ˢ Icc 0 T) := by
  constructor <;> intro p hp
  · change ζ p.1 p.2 • loopBiotSavart L (γ · p.2) p.1 = ζ p.1 p.2 • bsRegular ρ L (γ · p.2) p.1
    by_cases hz : ζ p.1 p.2 = 0
    · simp [hz]
    · rw [bsRegular_eq hρ L _ _ (fun s ↦ by
        simpa using hsep p.1 p.2 hp.2 hz s 0 ⟨le_rfl,zero_le_one⟩)]
  · change ζ p.1 p.2 * phaseIncrement L (γ · p.2) (g · p.2) p.1 =
      ζ p.1 p.2 * incrementRegular ρ L (γ · p.2) (g · p.2) p.1
    by_cases hz : ζ p.1 p.2 = 0
    · simp [hz]
    · rw [incrementRegular_eq hρ L _ _ _ (fun σ hσ s ↦ hsep p.1 p.2 hp.2 hz s σ hσ)]

theorem cutoff_smooth {ρ L T : ℝ} (hρ : 0 < ρ) (hL : 0 < L) (hT : 0 < T)
    {γ g : ℝ → ℝ → ℝ³} {ζ : ℝ³ → ℝ → ℝ}
    (hγ : ContDiffOn ℝ ∞ (uncurry γ) (univ ×ˢ Icc 0 T))
    (hg : ContDiffOn ℝ ∞ (uncurry g) (univ ×ˢ Icc 0 T))
    (hζ : ContDiffOn ℝ ∞ (uncurry ζ) (univ ×ˢ Icc 0 T))
    (hsep : ∀ x, ∀ t ∈ Icc 0 T, ζ x t ≠ 0 → ∀ s, ∀ σ ∈ Icc (0:ℝ) 1, ρ ≤ ‖x-(γ s t+σ • g s t)‖) :
    ContDiffOn ℝ ∞ (uncurry fun x t ↦ ζ x t • loopBiotSavart L (γ · t) x) (univ ×ˢ Icc 0 T) ∧
    ContDiffOn ℝ ∞ (uncurry fun x t ↦ ζ x t * phaseIncrement L (γ · t) (g · t) x) (univ ×ˢ Icc 0 T) := by
  have hb := bsRegular_smooth hρ hL (convex_Icc 0 T) (uniqueDiffOn_Icc hT) hγ
  have hi := incrementRegular_smooth hρ hL (convex_Icc 0 T) (uniqueDiffOn_Icc hT) hγ hg
  obtain ⟨hb',hi'⟩ := cutoff_eq (L := L) hρ hsep
  exact ⟨(hζ.smul hb).congr hb', (hζ.mul hi).congr hi'⟩

end GPFilament.FarPhase
