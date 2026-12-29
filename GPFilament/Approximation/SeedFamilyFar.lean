/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.SeedFamilyFarAlgebra
public import GPFilament.Approximation.SlowSourceTime

/-! # The initial exterior source and its parameter derivatives -/

@[expose] public noncomputable section

open Set Metric Function MeasureTheory
open scoped ContDiff

namespace GPFilament.SeedFamily

open PhaseKernel FarPhase FarSource
open SlowExterior (dipole regularH coreR regularImag_eq cutoff_source_eq normalized_split)

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
local notation "Y" => ℝ³ × (ℝ × P)

theorem weighted_param_jets {V : Set P} {T B : ℝ} {n q : ℕ} {w : ℝ³ → ℝ} {f : ℝ³ → ℝ × P → ℝ}
    (hu : UniqueDiffOn ℝ V) (hT : 0 < T) (hB : 0 ≤ B)
    (h : Bounds (n+q) (univ ×ˢ (Icc 0 T ×ˢ V)) (uncurry f) (fun z ↦ B*w z.1)) :
    OnJets V q (slabFamily f) (Weighted T n B w) := by
  intro j hj p hp a ha
  have sm := slabFamily_smooth h.smooth
  refine ⟨(sm.paramJet hu hT j a).slice hp,hB,fun k hk x t ht ↦ ?_⟩
  exact (CycleFamily.family_slab_jet_le sm hu hT hp x ht j k a ha).trans
    (h.bound (j+k) (by omega) (x,t,p) ⟨mem_univ _,ht,hp⟩)

theorem joint_fast_bounds {V : Set P} {T c a B : ℝ}
    {n : ℕ} {w : ℝ³ → ℝ} {f : ℝ³ → ℝ × P → ℝ}
    (hu : UniqueDiffOn ℝ V) (hT : 0 < T) (hc : 0 < c) (hc₁ : c ≤ 1) (ha : 0 ≤ a)
    (h : Bounds n (univ ×ˢ (Icc 0 (c*T) ×ˢ V)) (uncurry f) (fun z ↦ B*w z.1)) :
    Bounds n (univ ×ˢ (Icc 0 T ×ˢ V))
      (fun z : Y ↦ a*f z.1 (c*z.2.1,z.2.2)) (fun z ↦ (a*B)*w z.1) := by
  let A := (spatialTimeMap (P := P) c).toContinuousAffineMap
  have hD : UniqueDiffOn ℝ ((univ : Set ℝ³) ×ˢ (Icc 0 T ×ˢ V)) :=
    uniqueDiffOn_univ.prod ((uniqueDiffOn_Icc hT).prod hu)
  have hS : UniqueDiffOn ℝ ((univ : Set ℝ³) ×ˢ (Icc 0 (c*T) ×ˢ V)) :=
    uniqueDiffOn_univ.prod ((uniqueDiffOn_Icc (mul_pos hc hT)).prod hu)
  have hm : MapsTo A (univ ×ˢ (Icc 0 T ×ˢ V)) (univ ×ˢ (Icc 0 (c*T) ×ˢ V)) :=
    fun z hz ↦ ⟨hz.1,timeMap_maps hc rfl hz.2⟩
  refine (((h.affine A hS hD hm (spatialTimeMap_norm hc.le hc₁)).seedScale hD a).congr
    (fun _ _ ↦ rfl)).mono (fun z _ ↦ ?_)
  change |a| * (B*w z.1) ≤ a*B*w z.1
  rw [abs_of_nonneg ha,mul_assoc]

private theorem smooth_exterior_remainder_slice {V : Set P} {T ℓ : ℝ} {p : P} (hp : p ∈ V)
    {u : ℝ³ → ℝ × P → ℝ³} {r : ℝ³ → ℝ × P → ℝ}
    (hu : ContDiffOn ℝ ∞ (uncurry u) (univ ×ˢ (Icc 0 T ×ˢ V)))
    (hr : ContDiffOn ℝ ∞ (uncurry r) (univ ×ˢ (Icc 0 T ×ˢ V))) :
    Smooth T (regularH ℓ (fun x t ↦ u x (t,p)) (slabFamily r p)) := by
  let I (z : ℝ³ × ℝ) : Y := (z.1,z.2,p)
  have hm : MapsTo I (FarSource.slab T) (univ ×ˢ (Icc 0 T ×ˢ V)) := fun _ hz ↦ ⟨hz.1,hz.2,hp⟩
  have hs : ContDiff ℝ ∞ I := contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const)
  have hUs : ContDiffOn ℝ ∞ (uncurry u ∘ I) (FarSource.slab T) := hu.comp hs.contDiffOn hm
  have hRs : ContDiffOn ℝ ∞ (uncurry r ∘ I) (FarSource.slab T) := hr.comp hs.contDiffOn hm
  change ContDiffOn ℝ ∞ (fun z : ℝ³ × ℝ ↦ ℓ*(uncurry r ∘ I) z + ‖(uncurry u ∘ I) z‖^2) (FarSource.slab T)
  refine (contDiffOn_const.mul hRs).add ?_
  exact (((innerSL ℝ).contDiff.comp_contDiffOn hUs).clm_apply hUs).congr
    (fun _ _ ↦ (real_inner_self_eq_norm_sq _).symm)

set_option maxHeartbeats 1700000 in
theorem slow_family_exterior_source {L ϱ ϱ' : ℝ} (hL : 0 < L) (hϱ : 0 < ϱ) (hϱ' : 0 < ϱ')
    (M : ℕ → ℝ) (n q : ℕ) (Z : ℝ) (hZ : 0 ≤ Z) :
    ∃ C ≥ 0, ∀ {ε T G : ℝ} {V : Set P} {γ : ℝ → ℝ × P → ℝ³} {ζ : P → ℝ³ → ℝ → ℝ},
      IsOpen V → Convex ℝ V → 0 < ε → ε ≤ 1/2 → 0 < T → 1 ≤ G → |Real.log ε| ≤ G →
      let c := FarResidual.scale ε
      let T₀ := c*T
      let K := Icc 0 T₀ ×ˢ V
      (∀ v ∈ K, Periodic (γ · v) L) → IsBoundedFamily (n+q+2) M K γ →
      Bounds (n+q+1) (univ ×ˢ K) (uncurry fun x (v : ℝ × P) ↦ ζ v.2 x v.1) (fun _ ↦ Z) →
      (∀ p ∈ V, ∀ x, ∀ t ∈ Icc 0 T₀, ζ p x t ≠ 0 → ∀ s, ϱ ≤ ‖x - γ s (t,p)‖) →
      (∀ p ∈ V, ∀ x, ∀ t ∈ Icc 0 T₀, ϱ' ≤ ‖x‖ → ζ p x t = 1) →
      let H : P → ℝ³ → ℝ → ℝ := fun p x τ ↦ ζ p x (c*τ)*slowImag L T₀ ε (fun s t ↦ γ s (t,p)) x (c*τ)
      IsSmoothSlabFamily V T H ∧
      OnJets V q H (fun f ↦ HasSlabBound T n (C*G^2*ε^2) f ∧ HasSobolevBound T n (C*G^2*ε^2) f ∧
        HasSlabBound T n (C*G^2*ε^3) (slabRate T f) ∧ HasSobolevBound T n (C*G^2*ε^3) (slabRate T f)) ∧
      ∃ (d : Fin 3 → P → ℝ → ℝ) (F₁ : P → ℝ³ → ℝ → ℝ),
        (∀ j, ContDiffOn ℝ ∞ (uncurry (d j)) (V ×ˢ Icc 0 T)) ∧ IsSmoothSlabFamily V T F₁ ∧
        (∀ i, ∀ j ≤ q, ∀ p ∈ V, ∀ a : Fin j → P, (∀ l, ‖a l‖ ≤ 1) → ∀ k ≤ n, ∀ τ ∈ Icc 0 T,
          |iteratedDerivWithin k (fun t ↦ iteratedFDerivWithin ℝ j (d i · t) V p a) (Icc 0 T) τ| ≤ C*G^2*ε^2) ∧
        OnJets V q F₁ (HasCubicDecay T n (C*G^2*ε^2)) ∧
        ∀ p ∈ V, ∀ x, ∀ τ ∈ Icc 0 T, ζ p x (c*τ)*slowSource L T₀ ε (fun s t ↦ γ s (t,p)) x (c*τ) =
          (∑ i, d i p τ * dipole i x) + F₁ p x τ := by
  let m := n+q
  obtain ⟨K₀,hK₀,hK₀'⟩ := boundedFamily_jetBound (m+2) M (H := ℝ × P) (E := ℝ³)
  obtain ⟨a,ha,ha'⟩ := potential_gradient_exterior
  let B := max 2 K₀
  have hB : 2 ≤ B := le_max_left _ _
  obtain ⟨D,hD,hDR⟩ := regular_weighted (Q := ℝ × P) hϱ hL hB ha (m+1) ha'
  obtain ⟨E,hE,hEC⟩ := coefficient_bounds (Q := ℝ × P) hL ha (by linarith : 0 ≤ B) (m+1)
  obtain ⟨J,hJ,hJC⟩ := cutoffCorrection_cubic (Q := ℝ × P) hϱ' m
  let A := Z+D+E
  let N := A+‖innerSL ℝ (E := ℝ³)‖*(2:ℝ)^(m+1)*A*A
  let Lm := ContinuousLinearMap.mul ℝ ℝ
  let H₀ := ‖Lm‖*(2:ℝ)^(m+1)*A*N
  let R₀ := N+3*(‖Lm‖*(2:ℝ)^m*A*N)
  let F₀ := ‖Lm‖*(2:ℝ)^m*A*R₀ + J*(A+1)*A
  let W := √(∫ x, quadraticWeight x^2)
  have hW₂ : (∫ x, quadraticWeight x^2) ≤ W^2 :=
    (Real.sq_sqrt (integral_nonneg (fun _ ↦ sq_nonneg _))).symm.le
  have hW : 0 ≤ W := Real.sqrt_nonneg _
  let C := H₀+H₀*W+F₀+A
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hH₀ : 0 ≤ H₀ := by dsimp [H₀,N]; positivity
  have hF₀ : 0 ≤ F₀ := by dsimp [F₀,R₀,N]; positivity
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hHC : H₀ ≤ C := by unfold C; linarith [mul_nonneg hH₀ hW]
  have hHWC : H₀*W ≤ C := by unfold C; linarith
  have hFC : F₀ ≤ C := by unfold C; linarith [mul_nonneg hH₀ hW]
  have hAC : A ≤ C := by unfold C; linarith [mul_nonneg hH₀ hW]
  refine ⟨C,hC,?_⟩
  intro ε T G V γ ζ ho hv hε hε₂ hT hG hlog c T₀ K hp hγ hζ hsep hcut H
  have hε₁ : ε < 1 := by linarith
  have hc : 0 < c := FarResidual.scale_pos hε hε₁
  have hc₁ : c ≤ 1 := CycleWave.scale_le_one hε hε₁
  have hcG : c ≤ ε*G := CycleWave.scale_le hε hlog
  have hT₀ : 0 < T₀ := mul_pos hc hT
  have hG₀ : 0 ≤ G := zero_le_one.trans hG
  have hG₂ : G ≤ G^2 := by rw [pow_two]; exact le_mul_of_one_le_right hG₀ hG
  let ℓ := |Real.log ε|
  let vel (s : ℝ) (v : ℝ × P) := derivWithin (fun t ↦ γ s (t,v.2)) (Icc 0 T₀) v.1
  let u := regularV ϱ L γ
  let p := regularP ϱ L γ vel
  let r := regularR ϱ L a γ vel
  let ζ₀ (x : ℝ³) (v : ℝ × P) := ζ v.2 x v.1
  let Q := coefficient L a γ vel
  let dq (i : Fin 3) (v : ℝ × P) := (ℓ^2/2)*derivWithin (fun t ↦ Q i (t,v.2)) (Icc 0 T₀) v.1
  have hu : UniqueDiffOn ℝ V := ho.uniqueDiffOn
  have hKu : UniqueDiffOn ℝ K := (uniqueDiffOn_Icc hT₀).prod hu
  have hKv : Convex ℝ K := (convex_Icc 0 T₀).prod hv
  have hS : UniqueDiffOn ℝ (univ ×ˢ K : Set Y) := uniqueDiffOn_univ.prod hKu
  have hγJ := (hK₀' hγ).mono (le_max_right 2 K₀)
  have hvel : JetBound (m+1) (univ ×ˢ K) (uncurry vel) B := CurveStep.family_time_jet hT₀ hu hγJ
  obtain ⟨hU,hP,hR⟩ := hDR (S₀ := K) (γ := γ) (v := vel) hKv hKu hγJ hvel hp
  have hDA : D ≤ A := by unfold A; linarith
  have hEA : E ≤ A := by unfold A; linarith
  have hZA : Z ≤ A := by unfold A; linarith
  have hU₀ : Bounds (m+1) (univ ×ˢ K) (uncurry u) (fun z ↦ A*Wave.weight z.1) :=
    hU.mono (fun z _ ↦ mul_le_mul_of_nonneg_right hDA (Wave.weight_nonneg _))
  have hP₀ : Bounds (m+1) (univ ×ˢ K) (uncurry p) (fun z ↦ A*quadraticWeight z.1) :=
    hP.mono (fun z _ ↦ mul_le_mul_of_nonneg_right hDA (quadratic_pos _).le)
  have hR₀ : Bounds (m+1) (univ ×ˢ K) (uncurry r) (fun z ↦ A*Wave.weight z.1) :=
    hR.mono (fun z _ ↦ mul_le_mul_of_nonneg_right hDA (Wave.weight_nonneg _))
  have hζA : Bounds (m+1) (univ ×ˢ K) (uncurry ζ₀) (fun _ ↦ A) :=
    hζ.mono (fun _ _ ↦ hZA)
  have hQ (i : Fin 3) : Bounds (m+1) (univ ×ˢ K : Set Y) (fun z ↦ Q i z.2) (fun _ ↦ A) :=
    (hEC (S₀ := K) (γ := γ) (v := vel) hKv hKu hγJ hvel i).mono (fun _ _ ↦ hEA)
  have hDQ (i : Fin 3) : Bounds m (univ ×ˢ K : Set Y) (fun z ↦ dq i z.2) (fun _ ↦ A*G^2) := by
    have H := (joint_slab_rate (f := fun _ v ↦ Q i v) (n := m) hT₀ hu (hQ i)).seedScale hS (ℓ^2/2)
    refine (H.congr (g := fun z ↦ dq i z.2) (fun _ _ ↦ rfl)).mono (fun _ _ ↦ ?_)
    rw [abs_of_nonneg (by positivity : 0 ≤ ℓ^2/2),mul_comm]
    exact mul_le_mul_of_nonneg_left ((div_le_self (sq_nonneg ℓ) (by norm_num)).trans
      (pow_le_pow_left₀ (abs_nonneg _) hlog _)) hA
  obtain ⟨hHslow,hRslow⟩ := normalized_family_bounds (u := u) (p := p) (r := r) (ζ := ζ₀)
    hT₀ hu hA hG (abs_nonneg _) hlog hU₀ hP₀ hR₀ hζA
  let hSlow (x : ℝ³) (v : ℝ × P) :=
    ζ₀ x v * regularH ℓ (fun x t ↦ u x (t,v.2)) (slabFamily p v.2) x v.1
  let fSlow (x : ℝ³) (v : ℝ × P) :=
    ζ₀ x v * coreR T₀ ℓ (fun x t ↦ u x (t,v.2)) (slabFamily p v.2) (slabFamily r v.2) x v.1 +
      cutoffCorrection ζ₀ dq x v
  have hFB : Bounds m (univ ×ˢ K) (uncurry fSlow) (fun z ↦ F₀*G^2*Wave.weight z.1) := by
    have hcutB := hJC hKv hKu hA (by positivity : 0 ≤ A*G^2) (hζA.of_le_order (Nat.le_succ m)) hDQ
      (fun x v hv hx ↦ hcut v.2 hv.2 x v.1 hv.1 hx)
    refine ((((hζA.of_le_order (Nat.le_succ m)).bilinear Lm hRslow hS).add hcutB hS).congr
      (fun _ _ ↦ rfl)).mono (fun _ _ ↦ by dsimp only [F₀,R₀,N,Lm]; ring_nf; rfl)
  let d (i : Fin 3) (p : P) (τ : ℝ) := ε^2*dq i (c*τ,p)
  let F₁ (p : P) (x : ℝ³) (τ : ℝ) := ε^2*fSlow x (c*τ,p)
  let fFast (x : ℝ³) (v : ℝ × P) := ε^2*fSlow x (c*v.1,v.2)
  have hBF : 0 ≤ ε^2*(F₀*G^2) := mul_nonneg (sq_nonneg ε) (mul_nonneg hF₀ (sq_nonneg G))
  have hFB' : Bounds (n+q) (univ ×ˢ (Icc 0 T ×ˢ V)) (uncurry fFast)
      (fun z ↦ (ε^2*(F₀*G^2))*Wave.weight z.1) :=
    joint_fast_bounds (w := Wave.weight) (f := fSlow) hu hT hc hc₁ (sq_nonneg ε) hFB
  have hFjets : OnJets V q F₁ (Weighted T n (ε^2*(F₀*G^2)) Wave.weight) :=
    weighted_param_jets (f := fFast) (B := ε^2*(F₀*G^2)) (w := Wave.weight) hu hT hBF hFB'
  let dJoint (i : Fin 3) (_ : ℝ³) (v : ℝ × P) := d i v.2 v.1
  have hBD : 0 ≤ ε^2*(A*G^2) := mul_nonneg (sq_nonneg ε) (mul_nonneg hA (sq_nonneg G))
  have hDfast (i : Fin 3) : Bounds (n+q) (univ ×ˢ (Icc 0 T ×ˢ V)) (uncurry (dJoint i))
      (fun z ↦ (ε^2*(A*G^2))*(1:ℝ³ → ℝ) z.1) := by
    have H : Bounds m (univ ×ˢ K) (uncurry fun (_ : ℝ³) v ↦ dq i v)
        (fun z ↦ (A*G^2)*(1:ℝ³ → ℝ) z.1) :=
      (hDQ i).mono (fun _ _ ↦ by simp)
    exact joint_fast_bounds (w := 1) (f := fun _ v ↦ dq i v) hu hT hc hc₁ (sq_nonneg ε) H
  have hDjets (i : Fin 3) : OnJets V q (slabFamily (dJoint i)) (Weighted T n (ε^2*(A*G^2)) 1) :=
    weighted_param_jets (f := dJoint i) (w := 1) hu hT hBD (hDfast i)
  have hds (i : Fin 3) : ContDiffOn ℝ ∞ (uncurry (d i)) (V ×ˢ Icc 0 T) := by
    let J (z : P × ℝ) : Y := (0,z.2,z.1)
    have hJ : ContDiff ℝ ∞ J := contDiff_const.prodMk (contDiff_snd.prodMk contDiff_fst)
    have hm : MapsTo J (V ×ˢ Icc 0 T) (univ ×ˢ (Icc 0 T ×ˢ V)) :=
      fun z hz ↦ ⟨mem_univ _,hz.2,hz.1⟩
    change ContDiffOn ℝ ∞ (uncurry (dJoint i) ∘ J) (V ×ˢ Icc 0 T)
    exact (hDfast i).smooth.comp hJ.contDiffOn hm
  have heH (p₁ : P) (hp : p₁ ∈ V) (x : ℝ³) (τ : ℝ) (hτ : τ ∈ Icc 0 T) :
      H p₁ x τ = ε^2*hSlow x (c*τ,p₁) := by
    have ht := ModulationTime.mul_mem hc (rfl : c*T = T₀) hτ
    change ζ p₁ x (c*τ)*slowImag L T₀ ε (fun s t ↦ γ s (t,p₁)) x (c*τ) = _
    by_cases h : ζ p₁ x (c*τ) = 0
    · simp [h,hSlow,ζ₀]
    · have hI := regularImag_eq (L := L) (T := T₀) (ε := ε) (x := x) (t := c*τ)
        hϱ (fun s t ↦ γ s (t,p₁)) (hsep p₁ hp x (c*τ) ht h)
      change slowImag L T₀ ε (fun s t ↦ γ s (t,p₁)) x (c*τ) =
        ε^2 * regularH ℓ (fun x t ↦ u x (t,p₁)) (slabFamily p p₁) x (c*τ) at hI
      rw [hI]
      dsimp only [hSlow,ζ₀]
      ring
  have hHt : Bounds (m+1) (univ ×ˢ (Icc 0 T ×ˢ V)) (uncurry fun x (v : ℝ × P) ↦ H v.2 x v.1)
      (fun z ↦ (ε^2*(H₀*G))*quadraticWeight z.1) :=
    (joint_fast_bounds (f := hSlow) hu hT hc hc₁ (sq_nonneg ε) hHslow).congr
      (fun z hz ↦ heH z.2.2 hz.2.2 z.1 z.2.1 hz.2.1)
  have hHsm : IsSmoothSlabFamily V T H :=
    slabFamily_smooth (f := fun x v ↦ H v.2 x v.1) hHt.smooth
  have hm₁ : m+1 = n+1+q := by dsimp [m]; omega
  have hHjets : OnJets V q H (Weighted T (n+1) (ε^2*(H₀*G)) quadraticWeight) :=
    weighted_param_jets (f := fun x v ↦ H v.2 x v.1) hu hT (by positivity) (hm₁ ▸ hHt)
  have Hb : ε^2*(H₀*G) ≤ C*G^2*ε^2 := by
    calc
      _ = H₀*G*ε^2 := by ring
      _ ≤ _ := by gcongr
  have Hs : ε^2*(H₀*G)*W ≤ C*G^2*ε^2 := by
    calc
      _ = (H₀*W)*G*ε^2 := by ring
      _ ≤ _ := by gcongr
  have hHr : Bounds m (univ ×ˢ (Icc 0 T ×ˢ V)) (uncurry fun x (v : ℝ × P) ↦ slabRate T (H v.2) x v.1)
      (fun z ↦ (ε^2*c*(H₀*G))*quadraticWeight z.1) := by
    refine (joint_fast_bounds (f := fun x v ↦ slabRate T₀ (slabFamily hSlow v.2) x v.1)
      hu hT hc hc₁ (by positivity : 0 ≤ ε^2*c) (joint_slab_rate (f := hSlow) hT₀ hu hHslow)).congr ?_
    intro z hz
    have he : EqOn (H z.2.2 z.1) (fun τ ↦ ε^2*hSlow z.1 (c*τ,z.2.2)) (Icc 0 T) :=
      fun τ ht ↦ heH z.2.2 hz.2.2 z.1 τ ht
    have hJ : ContDiff ℝ ∞ (fun τ : ℝ ↦ (z.1,c*τ,z.2.2)) := by fun_prop
    have hS' : ContDiffOn ℝ ∞ (fun τ ↦ hSlow z.1 (c*τ,z.2.2)) (Icc 0 T) :=
      hHslow.smooth.comp hJ.contDiffOn
        (fun _ ht ↦ ⟨mem_univ _,ModulationTime.mul_mem hc rfl ht,hz.2.2⟩)
    change derivWithin (H z.2.2 z.1) (Icc 0 T) z.2.1 = _
    rw [derivWithin_congr he (he hz.2.1),derivWithin_const_mul _ (hS'.differentiableOn (by simp) _ hz.2.1)]
    have hr := fast_slab_rate_eq (f := hSlow) hT₀ hc (rfl : c*T = T₀) hu hHslow.smooth hz.2.2 z.1 hz.2.1
    change derivWithin (fun τ ↦ hSlow z.1 (c*τ,z.2.2)) (Icc 0 T) z.2.1 = _ at hr
    rw [hr]
    rw [← slab_time_deriv_eq (f := hSlow) hT₀ hu hHslow.smooth z.1
      (ModulationTime.mul_mem hc (rfl : c*T = T₀) hz.2.1) hz.2.2]
    change ε^2 * (c * derivWithin (fun τ ↦ hSlow z.1 (τ,z.2.2)) (Icc 0 T₀) (c*z.2.1)) =
      (ε^2*c) * derivWithin (fun τ ↦ hSlow z.1 (τ,z.2.2)) (Icc 0 T₀) (c*z.2.1)
    exact (mul_assoc _ _ _).symm
  have hHrj : OnJets V q (fun p ↦ slabRate T (H p)) (Weighted T n (ε^2*c*(H₀*G)) quadraticWeight) :=
    weighted_param_jets (f := fun x v ↦ slabRate T (H v.2) x v.1) hu hT (by positivity) hHr
  have hRateB : ε^2*c*(H₀*G) ≤ C*G^2*ε^3 := by
    calc
      _ ≤ ε^2*(ε*G)*(H₀*G) := by gcongr
      _ = H₀*G^2*ε^3 := by ring
      _ ≤ _ := by gcongr
  have hRateS : ε^2*c*(H₀*G)*W ≤ C*G^2*ε^3 := by
    calc
      _ ≤ ε^2*(ε*G)*(H₀*G)*W := by gcongr
      _ = (H₀*W)*G^2*ε^3 := by ring
      _ ≤ _ := by gcongr
  refine ⟨hHsm,?_,d,F₁,hds,slabFamily_smooth (f := fFast) hFB'.smooth,?_,?_,?_⟩
  · intro j hj p hp a ha
    have H₀' := hHjets j hj p hp a ha
    have H₁' := (hHrj j hj p hp a ha).congr
      (fun x τ ht ↦ (paramJet_slabRate hHsm ho hT j a hp x ht).symm)
    exact ⟨((H₀'.weight_mono quadratic_le_one).mono (Nat.le_succ _) Hb (fun _ ↦ zero_le_one)).slabBound,
      ((square_of_weighted quadratic_integrable (Real.sqrt_nonneg _) hW₂ H₀').mono (Nat.le_succ _) Hs).sobolevBound hT,
      ((H₁'.weight_mono quadratic_le_one).mono le_rfl hRateB (fun _ ↦ zero_le_one)).slabBound,
      ((square_of_weighted quadratic_integrable (Real.sqrt_nonneg _) hW₂ H₁').mono le_rfl hRateS).sobolevBound hT⟩
  · intro i j hj p hp a ha k hk τ hτ
    have H := hDjets i j hj p hp a ha
    have H' : Bounds n (univ ×ˢ Icc 0 T) (fun z : ℝ³ × ℝ ↦ iteratedFDerivWithin ℝ j (d i · z.2) V p a)
        (fun _ ↦ ε^2*(A*G^2)) := by
      refine ⟨H.1,?_⟩
      rintro l hl ⟨x,t⟩ hz
      change FarSource.jet T (paramJet V (slabFamily (dJoint i)) j a p) l x t ≤ _
      exact (H.2.2 l hl x t hz.2).trans_eq (mul_one _)
    refine ((time_jet_bounds hT H').2 k hk τ hτ).trans ?_
    calc
      _ = A*G^2*ε^2 := by ring
      _ ≤ _ := by gcongr
  · intro j hj p hp a ha
    refine ((hFjets j hj p hp a ha).mono le_rfl ?_ Wave.weight_nonneg).2.2
    calc
      _ = F₀*G^2*ε^2 := by ring
      _ ≤ _ := by gcongr
  · intro p₀ hp₀ x τ hτ
    have ht := ModulationTime.mul_mem hc (rfl : c*T = T₀) hτ
    have hζs : Smooth T₀ (ζ p₀) := (slabFamily_smooth hζ.smooth).slice hp₀
    rw [cutoff_source_eq (L := L) (γ := fun s t ↦ γ s (t,p₀)) (ζ := ζ p₀)
      hϱ hT₀ hε hζs (hsep p₀ hp₀) x (c*τ) ht]
    let J (t : ℝ) : Y := (0,t,p₀)
    have hJ : ContDiff ℝ ∞ J := contDiff_const.prodMk (contDiff_id.prodMk contDiff_const)
    have hmJ : MapsTo J (Icc 0 T₀) (univ ×ˢ K) := fun _ h ↦ ⟨mem_univ _,h,hp₀⟩
    have hqS (i : Fin 3) : ContDiffOn ℝ ∞ (fun t ↦ Q i (t,p₀)) (Icc 0 T₀) := by
      change ContDiffOn ℝ ∞ ((fun z : Y ↦ Q i z.2) ∘ J) (Icc 0 T₀)
      exact (hQ i).smooth.comp hJ.contDiffOn hmJ
    have hhr : Smooth T₀ (regularH ℓ (fun x t ↦ u x (t,p₀)) (slabFamily r p₀)) :=
      smooth_exterior_remainder_slice (u := u) (r := r) hp₀ hU.smooth hR.smooth
    have he : slabFamily p p₀ = slabFamily r p₀ + SlowExterior.dipoleSum (fun i t ↦ Q i (t,p₀)) := by
      funext x t
      change p x (t,p₀) = p x (t,p₀) - (∑ i, Q i (t,p₀)*dipole i x) + (∑ i, Q i (t,p₀)*dipole i x)
      exact (sub_add_cancel _ _).symm
    have H := normalized_split (ℓ := ℓ) (V := fun x t ↦ u x (t,p₀))
      (P := slabFamily p p₀) (R := slabFamily r p₀) (ζ := ζ p₀) (q := fun i t ↦ Q i (t,p₀))
      hT₀ hqS hhr he x ht
    change ε^2*(ζ p₀ x (c*τ)*SlowExterior.regularF T₀ ℓ (fun x t ↦ u x (t,p₀)) (slabFamily p p₀) x (c*τ)) = _
    rw [H,mul_add]
    simp only [SlowExterior.dipoleSum,Finset.mul_sum,mul_assoc,d,dq,F₁,fSlow,
      SlowExterior.cutoffCorrection,cutoffCorrection,dipoleSum,ζ₀,Pi.add_apply,Pi.mul_apply,Pi.sub_apply,Pi.one_apply]

end GPFilament.SeedFamily

end
