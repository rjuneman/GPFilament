/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.NashMoser.SmoothFamilyDifferentiate
import Mathlib.Topology.MetricSpace.Pseudo.Defs

/-! # Multilinearity of the higher solution derivatives -/

@[expose] public noncomputable section

open Function Filter Set Asymptotics
open scoped Topology BigOperators

namespace GPFilament.NashMoser.SmoothFamily

variable {P X Y I : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
variable {N : ℕ → Seminorm ℝ X} {M : ℕ → Seminorm ℝ Y}
  {C : ℕ → ℝ} {K : ℕ → ℕ → ℝ → ℝ} {r : ℝ} {Φ : X → Y} {D : X → X → Y} {Q : X → X → X → Y}
  {A : JetSeq X Y} {Ψ : X → Y → X} {S : ℝ → X → X}
  {d : P → Y} {J : JetSeq P Y} {V : Set P} {a : P} {z : P → X}

omit [NormedSpace ℝ P] in
theorem eventually_add_mem (hV : IsOpen V) (ha : a ∈ V) :
    ∀ᶠ h in 𝓝 0, a+h ∈ V := by
  have h := (continuous_const_add a).tendsto (0 : P)
  rw [add_zero] at h
  exact h.eventually (hV.mem_nhds ha)

omit [NormedSpace ℝ P] in
theorem gradeDeriv_add {p : Seminorm ℝ X} {f df g dg : P → X}
    (hf : HasGradeDeriv p f df a) (hg : HasGradeDeriv p g dg a) :
    HasGradeDeriv p (fun b ↦ f b+g b) (fun h ↦ df h+dg h) a :=
  ((UniformDeriv.constArgs (I := Unit) hf).add (UniformDeriv.constArgs (I := Unit) hg)).point ()

omit [NormedSpace ℝ P] in
theorem gradeDeriv_smul {p : Seminorm ℝ X} {f df : P → X}
    (hf : HasGradeDeriv p f df a) (c : ℝ) :
    HasGradeDeriv p (fun b ↦ c • f b) (fun h ↦ c • df h) a := by
  constructor
  · simpa only [map_smul_eq_mul,Real.norm_eq_abs] using hf.bound.const_mul_left |c|
  · simpa only [← smul_sub,map_smul_eq_mul,Real.norm_eq_abs] using hf.error.const_mul_left |c|

private theorem linear_eq_of_littleO (hN : IsGraded N) (L : P →ₗ[ℝ] X)
    (h : (fun t ↦ N 0 (L t)) =o[𝓝 0] fun t ↦ ‖t‖) : L = 0 := by
  ext v
  apply hN.separated
  by_contra hv
  let u := N 0 (L v)
  have hu : 0 < u := lt_of_le_of_ne (apply_nonneg _ _) (Ne.symm hv)
  let c := u/(2*(1+‖v‖))
  have hc : 0 < c := by unfold c; positivity
  obtain ⟨ε,hε,hE⟩ := Metric.eventually_nhds_iff.mp (h.def hc)
  let t := ε/(2*(1+‖v‖))
  have ht : 0 < t := by unfold t; positivity
  have htv : t*‖v‖ < ε := by
    unfold t
    rw [div_mul_eq_mul_div]
    exact (div_lt_iff₀ (by positivity)).mpr (by nlinarith only [mul_nonneg hε.le (norm_nonneg v),hε])
  have hd : dist (t • v) 0 < ε := by
    rw [dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos ht]
    exact htv
  have hh := hE hd
  rw [Real.norm_of_nonneg (apply_nonneg _ _),Real.norm_of_nonneg (norm_nonneg _),
    (L.map_smul t v),map_smul_eq_mul,norm_smul,Real.norm_eq_abs,abs_of_pos ht] at hh
  change t*u ≤ c*(t*‖v‖) at hh
  have hcu : u ≤ c*‖v‖ := (mul_le_mul_iff_of_pos_left ht).mp (hh.trans_eq (by ring))
  unfold c at hcu
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)] at hcu
  nlinarith only [hcu, hu, mul_nonneg hu.le (norm_nonneg v)]

theorem gradeDeriv_unique_congr (hN : IsGraded N) {f g : P → X} {L R : P →ₗ[ℝ] X}
    (hf : HasGradeDeriv (N 0) f L a) (hg : HasGradeDeriv (N 0) g R a)
    (he : ∀ᶠ h in 𝓝 0, f (a+h) = g (a+h)) : L = R := by
  have he₀ := he.self_of_nhds
  rw [add_zero] at he₀
  have h := seminorm_isLittleO_sub hg.error hf.error
  have h' : (fun h ↦ N 0 ((L-R) h)) =o[𝓝 0] fun h ↦ ‖h‖ := by
    refine h.congr' ?_ EventuallyEq.rfl
    filter_upwards [he] with h hh
    rw [hh,he₀,LinearMap.sub_apply]
    congr 1
    abel
  exact sub_eq_zero.mp (linear_eq_of_littleO hN (L-R) h')

/-- Candidate derivatives before packaging their multilinearity. -/
def rawJet (z : P → X) (J : JetSeq P Y) (A : JetSeq X Y) (Ψ : X → Y → X)
    (a : P) : (j : ℕ) → (Fin j → P) → X
  | 0, _ => z a
  | j+1, v => ((Expr.solutionJet j).eval J A Ψ a (z a) v).down

theorem rawJet_one (z : P → X) (J : JetSeq P Y) (A : JetSeq X Y) (Ψ : X → Y → X) (a h : P) :
    rawJet z J A Ψ a 1 ![h] = Ψ (z a) (J 1 a ![h]) := by
  exact congrArg ULift.down (Expr.eval_first (n := 0) J A Ψ a (z a) h ![])

theorem rawJet_uniform (H : IsSmoothTameProblem C r N M Φ D Q Ψ S)
    (HA : HasHigherTameJets K r N M Φ D Q A) (hM : IsGraded M)
    (hJ : GradeJetOn M V d J) (hV : IsOpen V) (ha : a ∈ V)
    (hzr : ∀ b ∈ V, N 0 (z b) ≤ r)
    (hz : ∀ k, HasGradeDeriv (N k) z (fun h ↦ Ψ (z a) (J 1 a ![h])) a)
    {j : ℕ} (v : I → Fin j → P) {B : ℝ} (hB : 0 ≤ B) (hv : ∀ i j', ‖v i j'‖ ≤ B) (k : ℕ) :
    UniformDeriv (N k) a (fun b i ↦ rawJet z J A Ψ b j (v i))
      (fun h i ↦ rawJet z J A Ψ a (j+1) (Fin.cons h (v i))) := by
  cases j with
  | zero =>
    have h (u : Fin 1 → P) (h : P) (hu : u 0 = h) : u = ![h] := by
      funext i
      have hi : i = 0 := Subsingleton.elim _ _
      subst i
      exact hu
    have he (h' : P) (i : I) : Fin.cons h' (v i) = ![h'] := h _ _ rfl
    have he' (h' : P) (i : I) : rawJet z J A Ψ a 1 (Fin.cons h' (v i)) = Ψ (z a) (J 1 a ![h']) := by
      rw [he,rawJet_one]
    simp only [he']
    exact UniformDeriv.constArgs (I := I) (hz k)
  | succ j =>
    exact (uniform_ulift_iff (p := N k)).mp
      (Expr.uniform_eval H HA hM hJ hV ha ((eventually_add_mem hV ha).mono (fun b hb ↦ hzr _ hb))
        hz v hB hv (Expr.solutionJet j) k)

theorem rawJet_head_linear (H : IsSmoothTameProblem C r N M Φ D Q Ψ S)
    (HA : HasHigherTameJets K r N M Φ D Q A) (hu : N 0 (z a) ≤ r)
    {j : ℕ} (v : Fin j → P) :
    ∃ L : P →ₗ[ℝ] X, ∀ h, L h = rawJet z J A Ψ a (j+1) (Fin.cons h v) := by
  cases j with
  | zero =>
    let inv := (H.inv_linear hu).mk' (Ψ (z a))
    refine ⟨inv.comp ((J 1 a).toLinearMap (0 : Fin 1 → P) 0),fun h ↦ ?_⟩
    have h₁ : update (0 : Fin 1 → P) 0 h = ![h] := by
      funext i
      have hi : i = 0 := Subsingleton.elim (α := Fin 1) _ _
      subst i
      exact update_self _ _ _
    have h₂ : Fin.cons h v = ![h] := by
      funext i
      have hi : i = 0 := Subsingleton.elim (α := Fin 1) _ _
      subst i
      rfl
    rw [h₂,rawJet_one]
    change Ψ (z a) (J 1 a (update (0 : Fin 1 → P) 0 h)) = _
    rw [h₁]
  | succ j =>
    obtain ⟨L,hL⟩ := Expr.deriv_head_linear (J := J) H HA a hu v (Expr.solutionJet j)
    exact ⟨ULift.moduleEquiv.toLinearMap.comp L,fun h ↦ congrArg ULift.down (hL h)⟩

set_option maxHeartbeats 650000 in
theorem rawJet_multilinear (H : IsSmoothTameProblem C r N M Φ D Q Ψ S)
    (HA : HasHigherTameJets K r N M Φ D Q A) (hN : IsGraded N) (hM : IsGraded M)
    (hJ : GradeJetOn M V d J) (hV : IsOpen V) (hzr : ∀ b ∈ V, N 0 (z b) ≤ r)
    (hz : ∀ b ∈ V, ∀ k, HasGradeDeriv (N k) z (fun h ↦ Ψ (z b) (J 1 b ![h])) b) :
    ∀ j b, b ∈ V → ∃ L : MultilinearMap (RingHom.id ℝ) (fun _ : Fin j ↦ P) X,
      ∀ v, L v = rawJet z J A Ψ b j v := by
  intro j
  induction j with
  | zero => exact fun b _ ↦ ⟨MultilinearMap.constOfIsEmpty (RingHom.id ℝ) (fun _ : Fin 0 ↦ P) (z b),fun _ ↦ rfl⟩
  | succ j ih =>
    intro b hb
    have hNear := eventually_add_mem hV hb
    have hder (v : Fin j → P) :
        ∃ L : P →ₗ[ℝ] X, (∀ h, L h = rawJet z J A Ψ b (j+1) (Fin.cons h v)) ∧
          HasGradeDeriv (N 0) (fun c ↦ rawJet z J A Ψ c j v) L b := by
      obtain ⟨L,hL⟩ := rawJet_head_linear (J := J) H HA (hzr b hb) v
      let R := ∑ i, ‖v i‖
      have hR : 0 ≤ R := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
      have hv (i : Fin j) : ‖v i‖ ≤ R :=
        Finset.single_le_sum (f := fun i ↦ ‖v i‖) (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ _)
      have hh := (rawJet_uniform H HA hM hJ hV hb hzr (hz b hb) (fun _ : Unit ↦ v) hR
        (fun _ i ↦ hv i) 0).point ()
      exact ⟨L,hL,by simpa only [← hL] using hh⟩
    refine ⟨⟨rawJet z J A Ψ b (j+1),?_,?_⟩,fun _ ↦ rfl⟩
    · intro inst v i x y
      let inst' : DecidableEq (Fin (j+1)) := by clear inst; infer_instance
      have heq : inst = inst' := Subsingleton.elim _ _
      subst inst
      rw [← Fin.cons_self_tail v]
      refine Fin.cases ?_ (fun k ↦ ?_) i
      · simp only [Fin.update_cons_zero]
        obtain ⟨L,hL,-⟩ := hder (Fin.tail v)
        simp only [← hL,map_add]
      · rw [← Fin.cons_update,← Fin.cons_update,← Fin.cons_update]
        obtain ⟨L,hL,h₁⟩ := hder (update (Fin.tail v) k (x+y))
        obtain ⟨F,hF,h₂⟩ := hder (update (Fin.tail v) k x)
        obtain ⟨G,hG,h₃⟩ := hder (update (Fin.tail v) k y)
        have he : L = F+G := gradeDeriv_unique_congr hN h₁ (gradeDeriv_add h₂ h₃) (by
          filter_upwards [hNear] with h hh
          obtain ⟨Jx,hJx⟩ := ih (b+h) hh
          simp only [← hJx,Jx.map_update_add])
        simp only [← hL,← hF,← hG,he,LinearMap.add_apply]
    · intro inst v i c x
      let inst' : DecidableEq (Fin (j+1)) := by clear inst; infer_instance
      have heq : inst = inst' := Subsingleton.elim _ _
      subst inst
      rw [← Fin.cons_self_tail v]
      refine Fin.cases ?_ (fun k ↦ ?_) i
      · simp only [Fin.update_cons_zero]
        obtain ⟨L,hL,-⟩ := hder (Fin.tail v)
        simp only [← hL,map_smul,RingHom.id_apply]
      · rw [← Fin.cons_update,← Fin.cons_update]
        obtain ⟨L,hL,h₁⟩ := hder (update (Fin.tail v) k (c • x))
        obtain ⟨F,hF,h₂⟩ := hder (update (Fin.tail v) k x)
        have he : L = c • F := gradeDeriv_unique_congr hN h₁ (gradeDeriv_smul h₂ c) (by
          filter_upwards [hNear] with h hh
          obtain ⟨Jx,hJx⟩ := ih (b+h) hh
          simp only [← hJx,Jx.map_update_smul, RingHom.id_apply])
        simp only [← hL,← hF,he,LinearMap.smul_apply,RingHom.id_apply]

end GPFilament.NashMoser.SmoothFamily

end
