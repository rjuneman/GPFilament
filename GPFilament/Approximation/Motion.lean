/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.MotionTaylorGeometry
import GPFilament.Curve.CoordinateCompactness

/-! # The reduced velocity after a curve correction -/

@[expose] public noncomputable section

open Set Function
open scoped ContDiff NNReal

namespace GPFilament

open MotionTaylor PhaseKernel

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

set_option maxHeartbeats 850000 in
/-- A4, second part: the velocity of the curve `u + h + g` differs from that of `u + h` by the linear part at the fixed curve `u`, up to a quadratic term. The
curves depend on parameters in `K`, among them the time; all derivatives are counted without weights, and no equation is assumed. -/
theorem field_increment {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {L R ρ ρ₁ 𝔞 c₀ : ℝ} [Fact (0 < L)] {U : Set C(AddCircle L, StateJet × BackgroundJet)}
    {𝔾 : C(AddCircle L, StateJet × BackgroundJet) → C(AddCircle L, ℝ² × ℝ)} (h𝔾 : IsFieldMap L R ρ ρ₁ U 𝔾) (k : ℕ) (N : ℝ) : ∃ C : ℝ,
    ∀ {δ 𝔠 η η' : ℝ} {K : Set P} {b : P → Background} {u h g : ℝ → P → ℝ² × ℝ}, δ ∈ Icc (0 : ℝ) 1 → |𝔠| ≤ c₀ → Convex ℝ K → UniqueDiffOn ℝ K →
      (∀ v ∈ K, (b v).IsSmooth L 𝔞 ∧ (b v).IsBounded L R δ 𝔠) → IsBoundedFamily (k + 1) (fun _ ↦ N) K (fun s v ↦ backgroundJet (b v) δ 𝔠 s) →
      (∀ f ∈ ({u, h, g} : Set (ℝ → P → ℝ² × ℝ)), ∀ v ∈ K, Periodic (f · v) L ∧ ∀ s, (f s v).2 = (f 0 v).2) →
      (∀ f ∈ ({u, h, g} : Set (ℝ → P → ℝ² × ℝ)), ∀ v ∈ K, ∀ s, ∀ i ≤ 3, ‖iteratedDeriv i (f · v) s‖ < ρ / 3) →
      IsBoundedFamily (k + 9) (fun _ ↦ N) K u → IsBoundedFamily (k + 9) (fun _ ↦ η) K h → IsBoundedFamily (k + 9) (fun _ ↦ η') K g → η ≤ 1 → η' ≤ 1 →
      let J : (ℝ → P → ℝ² × ℝ) → P → C(AddCircle L, StateJet × BackgroundJet) := fun f v ↦
        toCircle L fun s ↦ (stateJet (fun s ↦ (f s v).1) (f 0 v).2 s, backgroundJet (b v) δ 𝔠 s)
      IsBoundedFamily k (fun _ ↦ C * (η + η') * η') K fun s v ↦ 𝔾 (J (u + h + g) v) (s : AddCircle L) - 𝔾 (J (u + h) v) (s : AddCircle L) -
        fderiv ℝ 𝔾 (J u v) (toCircle L fun s ↦ (stateJet (fun s ↦ (g s v).1) (g 0 v).2 s, 0)) (s : AddCircle L) := by
  -- Choose the compact set before introducing the parameter families.
  obtain ⟨F,hFU,hFc,hFt,hF⟩ := h𝔾.closed
  let B := max N 0
  have hB : 0 ≤ B := le_max_right _ _
  let M : NNReal := ⟨B+2,by positivity⟩
  let T : Set C(AddCircle L,StateJet × BackgroundJet) :=
    {u | (∀ x, ‖u x‖ ≤ M) ∧ LipschitzWith M u} ∩ F
  have hT : IsCompact T := (Coordinate.compact_lipschitz_circle M).inter_right hFc
  have hTU : T ⊆ U := inter_subset_right.trans hFU
  let A : C(AddCircle L,ℝ² × ℝ) →L[ℝ] (ℝ² × ℝ) := ContinuousMap.evalCLM ℝ (0 : AddCircle L)
  let H := A ∘ 𝔾
  have hH : ContDiffOn ℝ ∞ H U := A.contDiff.comp_contDiffOn h𝔾.smooth
  obtain ⟨C,_,hC⟩ := increment_bound (Z := ℝ × P) h𝔾.isOpen hH hT hTU k hB
  refine ⟨C,?_⟩
  intro δ 𝔠 η η' K b u h g _ _ hK hKu hbg hBG hper hsmall hu hh hg hη hη'
  dsimp only
  by_cases hKne : K.Nonempty
  swap
  · have he : K = ∅ := not_nonempty_iff_eq_empty.mp hKne
    rw [he]
    exact ⟨fun _ hp ↦ (show False from hp.2).elim,fun _ _ _ hp ↦ (show False from hp.2).elim⟩
  obtain ⟨v,hv⟩ := hKne
  let S := Domain K
  have hS : UniqueDiffOn ℝ S := (uniqueDiffOn_univ (𝕜 := ℝ) (E := ℝ)).prod hKu
  have hSc : Convex ℝ S := convex_univ.prod hK
  have hj {n : ℕ} {D : ℝ} {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f : ℝ → P → Y}
      (hf : IsBoundedFamily n (fun _ ↦ D) K f) : JetBound n S (uncurry f) D :=
    ⟨(norm_nonneg _).trans (hf.bound 0 (Nat.zero_le n) (0,v) ⟨mem_univ _,hv⟩),hf.smooth,hf.bound⟩
  let d (z : ℝ × P) := backgroundJet (b z.2) δ 𝔠 z.1
  let p₀ (z : ℝ × P) := (stateFamily u z,d z)
  let a₀ (z : ℝ × P) : StateJet × BackgroundJet := (stateFamily h z,0)
  let b₀ (z : ℝ × P) : StateJet × BackgroundJet := (stateFamily g z,0)
  have hp₀ : JetBound (k+1) S p₀ B :=
    ((stateFamily_bound hKu (hj hu)).pair (hj hBG) hS).mono (by simp [B])
  have hzero : JetBound (k+1) S (fun _ ↦ (0 : BackgroundJet)) 0 := by
    simpa only [norm_zero] using (JetBound.const (N := k+1) (S := S) (0 : BackgroundJet))
  have ha₀ : JetBound (k+1) S a₀ η :=
    ((stateFamily_bound hKu (hj hh)).pair hzero hS).mono (max_le le_rfl (hj hh).nonneg)
  have hb₀ : JetBound (k+1) S b₀ η' :=
    ((stateFamily_bound hKu (hj hg)).pair hzero hS).mono (max_le le_rfl (hj hg).nonneg)
  have hper' {f : ℝ → P → ℝ² × ℝ} (hf : f ∈ ({u,h,g} : Set (ℝ → P → ℝ² × ℝ))) :
      PeriodicFamily L K (stateFamily f) :=
    stateFamily_periodic (fun w hw ↦ (hper f hf w hw).1)
  have huM : u ∈ ({u,h,g} : Set (ℝ → P → ℝ² × ℝ)) := by simp
  have hhM : h ∈ ({u,h,g} : Set (ℝ → P → ℝ² × ℝ)) := by simp
  have hgM : g ∈ ({u,h,g} : Set (ℝ → P → ℝ² × ℝ)) := by simp
  have hP : PeriodicFamily L K p₀ := fun w hw s ↦ Prod.ext
    (hper' huM w hw s) (backgroundFamily_periodic (fun v hv ↦ (hbg v hv).1) w hw s)
  have hA : PeriodicFamily L K a₀ := fun w hw s ↦ Prod.ext (hper' hhM w hw s) rfl
  have hB' : PeriodicFamily L K b₀ := fun w hw s ↦ Prod.ext (hper' hgM w hw s) rfl
  let p := circleFamily L p₀
  let a := circleFamily L a₀
  let c := circleFamily L b₀
  have hp := circleFamily_bound hK hKu hp₀ hP
  have ha := circleFamily_bound hK hKu ha₀ hA
  have hc := circleFamily_bound hK hKu hb₀ hB'
  have hstep {r : ℝ} (hr : r ∈ MotionTaylor.unitInterval) : |r| ≤ 1 :=
    abs_le.mpr ⟨by linarith [hr.1],hr.2⟩
  have h1 : (1:ℝ) ∈ MotionTaylor.unitInterval := ⟨zero_le_one,le_rfl⟩
  have h0 : (0:ℝ) ∈ MotionTaylor.unitInterval := ⟨le_rfl,zero_le_one⟩
  have hSlice {f : ℝ → P → ℝ² × ℝ} {n : ℕ} {D : ℝ}
      (hf : IsBoundedFamily n (fun _ ↦ D) K f) {v : P} (hv : v ∈ K) :
      ContDiff ℝ ∞ (fun t ↦ (f t v).1) := contDiff_fst.comp (slice_smooth hf.smooth hv)
  have hOrbit (z : ℝ × P) (hz : z ∈ S) (r t : ℝ) :
      p z+r • (a z+t • c z) = translateCircle z.1 (suppliedJet d (u+r • (h+t • g)) z.2) := by
    let q (x : ℝ × P) := p₀ x+r • (a₀ x+t • b₀ x)
    have hq : ContDiffOn ℝ ∞ q S :=
      hp₀.smooth.add ((ha₀.smooth.add (hb₀.smooth.const_smul t)).const_smul r)
    have hqp : PeriodicFamily L K q := fun w hw s ↦ by
      change p₀ (s+L,w)+r • (a₀ (s+L,w)+t • b₀ (s+L,w)) = _
      rw [periodicFamily_eq hP hw s,periodicFamily_eq hA hw s,periodicFamily_eq hB' hw s]
    have hg' : ContDiffOn ℝ ∞ (uncurry (t • g)) S := hg.smooth.const_smul t
    have hh' : ContDiffOn ℝ ∞ (uncurry (h+t • g)) S := hh.smooth.add hg'
    have hh'' : ContDiffOn ℝ ∞ (uncurry (r • (h+t • g))) S := hh'.const_smul r
    have he : EqOn (fun x ↦ (stateFamily (u+r • (h+t • g)) x,d x)) q S := by
      intro x hx
      change (stateFamily (u+r • (h+t • g)) x,d x) = q x
      rw [stateFamily_add hu.smooth hh'' hx,stateFamily_smul hh' r hx,
        stateFamily_add hh.smooth hg' hx,stateFamily_smul hg.smooth t hx]
      simp [q,p₀,a₀,b₀]
    have hqp' : PeriodicFamily L K (fun x ↦ (stateFamily (u+r • (h+t • g)) x,d x)) :=
      fun w hw s ↦ (he (show (s+L,w) ∈ S from ⟨mem_univ _,hw⟩)).trans
        ((periodicFamily_eq hqp hw s).trans (he (show (s,w) ∈ S from ⟨mem_univ _,hw⟩)).symm)
    have hβ (w : P) (hw : w ∈ K) (s : ℝ) :
        ((u+r • (h+t • g)) s w).2 = ((u+r • (h+t • g)) 0 w).2 := by
      change (u s w).2+r*((h s w).2+t*(g s w).2) = (u 0 w).2+r*((h 0 w).2+t*(g 0 w).2)
      rw [(hper u huM w hw).2 s,(hper h hhM w hw).2 s,(hper g hgM w hw).2 s]
    rw [← circleFamily_segment hp₀.smooth.continuousOn ha₀.smooth.continuousOn
      hb₀.smooth.continuousOn hP hA hB' hz r t,
      ← circleFamily_state (hq.congr he) hqp' hβ hz]
    unfold circleFamily
    congr 1
    funext s
    exact (he (shift_mem s hz)).symm
  have hJetF (w : P) (hw : w ∈ K) (r : ℝ) (hr : r ∈ MotionTaylor.unitInterval) (t : ℝ) (ht : t ∈ MotionTaylor.unitInterval) :
      suppliedJet (L := L) d (u+r • (h+t • g)) w ∈ F := by
    have H {f : ℝ → P → ℝ² × ℝ} (hf : f ∈ ({u,h,g} : Set (ℝ → P → ℝ² × ℝ)))
        (hs : ContDiffOn ℝ ∞ (uncurry f) S) :=
      state_small hs (hsmall f hf) 1 (by simp) hw
    obtain ⟨hu₁,hu₂⟩ := H huM hu.smooth
    obtain ⟨hh₁,hh₂⟩ := H hhM hh.smooth
    obtain ⟨hg₁,hg₂⟩ := H hgM hg.smooth
    have hpf {f : ℝ → P → ℝ² × ℝ} (hf : f ∈ ({u,h,g} : Set (ℝ → P → ℝ² × ℝ))) :
        Periodic (fun s ↦ (f s w).1) L := fun s ↦ congrArg Prod.fst ((hper f hf w hw).1 s)
    exact hF (hbg w hw).1 (hbg w hw).2
      ((hSlice hu hw).add (((hSlice hh hw).add ((hSlice hg hw).const_smul t)).const_smul r))
      ((hpf huM).add (((hpf hhM).add ((hpf hgM).smul t)).smul r))
      (mixed_small (hSlice hu hw) (hSlice hh hw) (hSlice hg hw)
        (by simpa only [one_smul] using hu₁) (by simpa only [one_smul] using hh₁)
        (by simpa only [one_smul] using hg₁) (hstep hr) (hstep ht))
      (mixed_beta (by simpa only [one_mul] using hu₂) (by simpa only [one_mul] using hh₂)
        (by simpa only [one_mul] using hg₂) (hstep hr) (hstep ht))
  have hseg (z : ℝ × P) (hz : z ∈ S) (r : ℝ) (hr : r ∈ MotionTaylor.unitInterval)
      (t : ℝ) (ht : t ∈ MotionTaylor.unitInterval) : p z+r • (a z+t • c z) ∈ T := by
    have hq := (hp₀.add (jet_const_smul (ha₀.add (jet_const_smul hb₀ hS (hstep ht)) hS)
      hS (hstep hr)) hS).mono (show B+(η+η') ≤ B+2 by linarith)
    have hqp : PeriodicFamily L K (fun x ↦ p₀ x+r • (a₀ x+t • b₀ x)) :=
      fun w hw s ↦ by
        change p₀ (s+L,w)+r • (a₀ (s+L,w)+t • b₀ (s+L,w)) = _
        rw [periodicFamily_eq hP hw s,periodicFamily_eq hA hw s,periodicFamily_eq hB' hw s]
    refine ⟨?_,?_⟩
    · rw [← circleFamily_segment hp₀.smooth.continuousOn ha₀.smooth.continuousOn
        hb₀.smooth.continuousOn hP hA hB' hz r t]
      exact circleFamily_compact hKu (hq.of_le_order (by omega)) hqp hz
    · rw [hOrbit z hz]
      exact hFt z.1 _ (hJetF z.2 hz.2 r hr t ht)
  have hi := hC hSc hS hη hη' (hp.of_le_order (by omega)) (ha.of_le_order (by omega))
    (hc.of_le_order (by omega)) hseg
  have he : EqOn
      (fun z : ℝ × P ↦ 𝔾 (suppliedJet d (u+h+g) z.2) (z.1 : AddCircle L) -
        𝔾 (suppliedJet d (u+h) z.2) (z.1 : AddCircle L) -
        fderiv ℝ 𝔾 (suppliedJet d u z.2) (suppliedJet (fun _ ↦ 0) g z.2) (z.1 : AddCircle L))
      (fun z ↦ H (p z+a z+c z) - H (p z+a z) - fderiv ℝ H (p z) (c z)) S := by
    intro z hz
    have hW := circleFamily_state hb₀.smooth hB' (fun w hw ↦ (hper g hgM w hw).2) hz
    have hz₀ : suppliedJet (L := L) d u z.2 ∈ U := hFU (by simpa only [zero_smul,add_zero] using hJetF z.2 hz.2 0 h0 0 h0)
    have hz₁ : suppliedJet (L := L) d (u+h) z.2 ∈ U :=
      hFU (by simpa only [zero_smul,add_zero,one_smul] using hJetF z.2 hz.2 1 h1 0 h0)
    have hz₂ : suppliedJet (L := L) d (u+h+g) z.2 ∈ U :=
      hFU (by simpa only [one_smul,← add_assoc] using hJetF z.2 hz.2 1 h1 1 h1)
    have hpz : p z = translateCircle z.1 (suppliedJet d u z.2) := by
      simpa only [zero_smul,add_zero] using hOrbit z hz 0 0
    have haz : p z+a z = translateCircle z.1 (suppliedJet d (u+h) z.2) := by
      simpa only [zero_smul,add_zero,one_smul] using hOrbit z hz 1 0
    have hbz : p z+a z+c z = translateCircle z.1 (suppliedJet d (u+h+g) z.2) := by
      simpa only [one_smul,← add_assoc] using hOrbit z hz 1 1
    have hpU : p z ∈ U := hpz.symm ▸ (h𝔾.equivariant z.1 _ hz₀).1
    have hD := (A.hasFDerivAt.comp (p z)
      (((h𝔾.smooth.contDiffAt (h𝔾.isOpen.mem_nhds hpU)).differentiableAt (by simp)).hasFDerivAt)).fderiv
    change _ = H (p z+a z+c z) - H (p z+a z) - fderiv ℝ H (p z) (c z)
    rw [show fderiv ℝ H (p z) = A.comp (fderiv ℝ 𝔾 (p z)) from hD,hbz,haz,hpz]
    have hcz : c z = translateCircle z.1 (suppliedJet (fun _ ↦ 0) g z.2) := hW
    rw [hcz,ContinuousLinearMap.comp_apply,equivariant_fderiv h𝔾.isOpen h𝔾.smooth h𝔾.equivariant _ hz₀]
    change _ = 𝔾 (translateCircle z.1 (suppliedJet d (u+h+g) z.2)) 0 -
      𝔾 (translateCircle z.1 (suppliedJet d (u+h) z.2)) 0 -
      translateCircle z.1 (fderiv ℝ 𝔾 (suppliedJet d u z.2) (suppliedJet (fun _ ↦ 0) g z.2)) 0
    rw [(h𝔾.equivariant z.1 _ hz₂).2,(h𝔾.equivariant z.1 _ hz₁).2]
    simp only [translateCircle_apply,zero_add]
  exact ⟨(hi.congr he).smooth,(hi.congr he).bound⟩

end GPFilament
