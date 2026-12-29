/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.InitialGraphFamilyCoordinates
public import GPFilament.Approximation.InitialGraphFamilyInverse
public import GPFilament.Approximation.InitialGraphFamilyNormalize
public import GPFilament.Approximation.InitialGraphFamilyLaw
import GPFilament.Approximation.FamilySolveBounds
import GPFilament.Approximation.CurveStepBounds

/-! # Initial curves in a neighbourhood of fixed size -/

@[expose] public noncomputable section

open Set Function MeasureTheory ContinuousLinearMap
open scoped ContDiff InnerProductSpace

namespace GPFilament.InitialGraphFamily

open PhaseKernel SeedCurve

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

private def initialSpeed (b : Background) (ε : ℝ) (h : ℝ → P → ℝ³) (s : ℝ) (p : P) :=
  ‖velocity b ε h s p‖

private def initialParameter (L : ℝ) (b : Background) (ε : ℝ) (h : ℝ → P → ℝ³)
    (s : ℝ) (p : P) : ℝ := invFun (arc L (initialSpeed b ε h · p)) s

private def physicalDisplacement (L : ℝ) (b : Background) (ε : ℝ) (h : ℝ → P → ℝ³)
    (s : ℝ) (p : P) : ℝ³ :=
  let ξ := initialParameter L b ε h s p
  b.c ξ + ε • h ξ p - b.c s

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
private theorem scale_coordinates {b : Background} (ε : ℝ) (d : ℝ → P → ℝ³) (s : ℝ) (p : P) :
    coordinates b (fun s p ↦ ε • d s p) s p = ε • coordinates b d s p := by
  simp only [coordinates, real_inner_smul_left, Prod.smul_mk, smul_eq_mul]
  congr 1
  apply PiLp.ext
  intro i
  fin_cases i <;> rfl

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
private theorem initialSpeed_congr {ε α : ℝ} {b : Background} {h h' : ℝ → P → ℝ³}
    {p : P} (he : ∀ s, ε • h s p = α • h' s p) :
    (initialSpeed b ε h · p) = (initialSpeed b α h' · p) := by
  funext s
  have he' : ε • (h · p) = α • (h' · p) := funext he
  have hd : deriv (ε • (h · p)) s = deriv (α • (h' · p)) s := congrArg (fun f ↦ deriv f s) he'
  rw [deriv_const_smul_field ε,deriv_const_smul_field α] at hd
  change ‖deriv b.c s + ε • deriv (h · p) s‖ = ‖deriv b.c s + α • deriv (h' · p) s‖
  rw [hd]

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
private theorem physical_coordinates_congr {L ε α : ℝ} {b : Background}
    {h h' : ℝ → P → ℝ³} {p : P} (he : ∀ s, ε • h s p = α • h' s p) :
    ∀ s, coordinates b (physicalDisplacement L b ε h) s p =
      coordinates b (physicalDisplacement L b α h') s p := by
  intro s
  have hσ : initialParameter L b ε h s p = initialParameter L b α h' s p := by
    unfold initialParameter
    rw [initialSpeed_congr (b := b) he]
  unfold coordinates physicalDisplacement
  simp only [hσ,he]

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
private theorem physical_meanCoordinates_congr {L ε α : ℝ} {b : Background}
    {h h' : ℝ → P → ℝ³} {p : P} (he : ∀ s, ε • h s p = α • h' s p) (s : ℝ) :
    meanCoordinates L b (physicalDisplacement L b ε h) s p =
      meanCoordinates L b (physicalDisplacement L b α h') s p := by
  unfold meanCoordinates
  simp only [physical_coordinates_congr he]

set_option maxHeartbeats 1500000 in
private theorem initial_graph_data {L 𝔞 : ℝ} (hL : 0 < L) {b : Background} (hb : b.IsSmooth L 𝔞)
    (n : ℕ) (Mh : ℕ → ℝ) :
    ∃ C ≥ 0, ∀ {ε : ℝ} {V : Set P} {h : ℝ → P → ℝ³}, ε ∈ Ioc (0 : ℝ) 1 →
      IsOpen V → Convex ℝ V → (∀ p ∈ V, Periodic (h · p) L) →
      IsBoundedFamily (n+2) Mh V h → (∀ s, ∀ p ∈ V, |initialSpeed b ε h s p-1| ≤ 1/2) →
      let d := physicalDisplacement L b ε h
      let g := meanCoordinates L b d
      let gt (s : ℝ) (p : P) := (coordinates b d s p).2
      let lam (p : P) := circleMean L (initialSpeed b ε h · p)
      IsBoundedFamily n (fun _ ↦ C*ε) V (coordinates b d) ∧
      IsBoundedFamily n (fun _ ↦ C*ε) V g ∧
      ∀ p ∈ V, (Periodic (g · p) L ∧ ∀ s, (g s p).2 = (g 0 p).2) ∧
        ∀ ρ₁ : ℝ, |lam p-1| ≤ ρ₁ → (∀ s, |gt s p| ≤ ρ₁) →
          b.IsChart L ρ₁ (fun s ↦ (g s p).1) (g 0 p).2 (gt · p) (lam p) ∧
          IsReparametrisation L (fun s ↦ b.c s + ε • h s p) (b.graph (fun s ↦ (g s p).1) (gt · p)) := by
  let : Fact (0 < L) := ⟨hL⟩
  obtain ⟨H,hHn,hHH⟩ := boundedFamily_jetBound (H := P) (E := ℝ³) n Mh
  obtain ⟨S,hSn,hS⟩ := speed_bound_of_order (P := P) hL hb Mh (n+1)
  obtain ⟨A,hAn,hA⟩ := normalized_bound (P := P) hL (n+1) hSn
  obtain ⟨I,hIn,hI⟩ := inverse_jets (P := P) n hAn
  let C₁ := n.factorial*A*I^n
  have hC₁ : 0 ≤ C₁ := by dsimp [C₁]; positivity [zero_lt_one.trans_le hIn]
  obtain ⟨D,hDn,hD⟩ := displacement_bound (P := P) hL hb n hHn hC₁
  obtain ⟨C,hCn,hM⟩ := coordinates_bound (P := P) hL hb n hDn
  refine ⟨C,hCn,?_⟩
  intro ε V h he hV hVc hp hh hclose dPhys gPhys gtPhys lamPhys
  have hh₀ : IsBoundedFamily n Mh V h := CurveStep.finite_family_mono hh (by omega) (fun _ _ ↦ le_rfl)
  let U : Set (ℝ × P) := univ ×ˢ V
  have hu : UniqueDiffOn ℝ U := (isOpen_univ.prod hV).uniqueDiffOn
  let v := initialSpeed b ε h
  let lam (p : P) := circleMean L (v · p)
  let r := speedIncrement b ε h
  have hlow (s : ℝ) (p : P) (hp : p ∈ V) : (1/2 : ℝ) ≤ v s p := by
    linarith only [(abs_le.mp (hclose s p hp)).1]
  have hs := hS hV he.1.le he.2 hh hlow
  have hr p (hp' : p ∈ V) := (slice_smooth hs.smooth hp').continuous
  have hw (s : ℝ) (p : P) : v s p = 1+ε*r s p := speed_eq_increment hb ε h s p
  have hv p (hp' : p ∈ V) : Continuous (v · p) := by
    rw [show (v · p) = (fun s ↦ 1+ε*r s p) from funext (fun s ↦ hw s p)]
    exact continuous_const.add ((hr p hp').const_mul ε)
  have hperv p (hp' : p ∈ V) : Periodic (v · p) L := by
    intro s
    change ‖deriv b.c (s+L) + ε • deriv (h · p) (s+L)‖ =
      ‖deriv b.c s + ε • deriv (h · p) s‖
    rw [FieldChart.periodic_deriv hb.loop.periodic s, FieldChart.periodic_deriv (hp p hp') s]
  have hperr p (hp' : p ∈ V) : Periodic (r · p) L := by
    intro s
    have heq := hperv p hp' s
    change v (s+L) p = v s p at heq
    rw [hw,hw] at heq
    exact (mul_left_cancel₀ he.1.ne') (add_left_cancel heq)
  have hlam p (hp' : p ∈ V) : lam p = 1+ε*circleMean L (r · p) :=
    mean_increment hL (hr p hp') (fun s ↦ hw s p)
  have hlamClose p (hp' : p ∈ V) : |lam p-1| ≤ 1/2 := by
    have hm := ChartPrimitive.mean_le (L := L) (g := fun s ↦ v s p-1)
      (fun s _ ↦ hclose s p hp')
    have heq : circleMean L (fun s ↦ v s p-1) = lam p-1 := by
      exact (ChartPrimitive.mean_sub (hv p hp') continuous_const).trans
        (congrArg (lam p - ·) (ChartPrimitive.mean_const (L := L) 1))
    rwa [heq] at hm
  have hlamMem p (hp' : p ∈ V) : lam p ∈ Icc (1/2 : ℝ) (3/2) := by
    have H := abs_le.mp (hlamClose p hp')
    constructor <;> linarith
  let a (s : ℝ) (p : P) := centeredPrimitive L r s p / (1 + ε*circleMean L (r · p))
  have ha : JetBound (n+1) U (uncurry a) A :=
    hA hV hVc he.1.le he.2 hperr hs (fun p hp' ↦ by rw [← hlam p hp']; exact hlamMem p hp')
  have hArc (p : P) (hp' : p ∈ V) (s : ℝ) : arc L (v · p) s = s+ε*a s p := by
    have hm : 0 < lam p := (by norm_num : (0:ℝ) < 1/2).trans_le (hlamMem p hp').1
    have heq := arc_increment hL (hr p hp') (fun s ↦ hw s p) hm.ne' s
    change _ = s + ε * (centeredPrimitive L r s p / lam p) at heq
    rwa [hlam p hp'] at heq
  have hbije (p : P) (hp' : p ∈ V) :=
    arc_bijective hL (hv p hp') (hperv p hp') (fun s ↦ (by norm_num : (0:ℝ) < 1/2).trans_le (hlow s p hp'))
      ((by norm_num : (0:ℝ) < 1/2).trans_le (hlamMem p hp').1)
  let σ (s : ℝ) (p : P) := invFun (arc L (v · p)) s
  have hright p (hp' : p ∈ V) s : arc L (v · p) (σ s p) = s :=
    Function.rightInverse_invFun (f := arc L (v · p)) (hbije p hp').2 s
  have hder (p : P) (hp' : p ∈ V) (s : ℝ) :
      HasDerivAt (fun s ↦ s+ε*a s p) (v s p / lam p) s := by
    rw [← funext (hArc p hp')]
    exact arc_hasDeriv (hv p hp') s
  have hmono p (hp' : p ∈ V) : StrictMono (fun s ↦ s+ε*a s p) := by
    rw [← funext (hArc p hp')]
    exact (hbije p hp').1
  have hPos p (hp' : p ∈ V) s : (1/3 : ℝ) ≤ deriv (fun s ↦ s+ε*a s p) s := by
    rw [(hder p hp' s).deriv,le_div_iff₀ ((by norm_num : (0:ℝ) < 1/2).trans_le (hlamMem p hp').1)]
    linarith [(hlamMem p hp').2,hlow s p hp']
  have hσ := hI hV hVc he.1.le he.2 ha hmono
    (fun p hp' s ↦ (hright p hp' s).symm.trans (hArc p hp' _)) hPos
  let R (s : ℝ) (p : P) := -a (σ s p) p
  have hR : JetBound n U (uncurry R) C₁ := by
    have hc := comp_bound hu hu hσ.1 (ha.of_le_order (by omega : n ≤ n+1))
      (fun x hx ↦ ⟨mem_univ _,hx.2⟩) hIn hσ.2
    exact ((scale_bound hc hu (-1)).mono (D := C₁) (by simp [C₁])).congr
      (fun _ _ ↦ by simp [Function.uncurry,R])
  let d := displacement b ε h R
  have hcoord := hM hV hVc (hD hV hVc he.1.le he.2 (hHH hh₀) hR)
  have hσp (p : P) (hp' : p ∈ V) (s : ℝ) : σ (s+L) p = σ s p + L := by
    apply (hbije p hp').1.injective
    rw [hright p hp',arc_period hL (hv p hp') (hperv p hp')
      ((by norm_num : (0:ℝ) < 1/2).trans_le (hlamMem p hp').1).ne',hright p hp']
  have hσid p (hp' : p ∈ V) s : s+ε*R s p = σ s p := by
    have heq := (hArc p hp' (σ s p)).symm.trans (hright p hp' s)
    unfold R
    linarith only [heq]
  have hdPhys (s : ℝ) (p : P) (hp' : p ∈ V) : dPhys s p = ε • d s p := by
    have H := displacement_eq hb ε h R s p
    rw [hσid p hp'] at H
    change b.c (σ s p) + ε • h (σ s p) p - b.c s = _
    rw [← H, add_sub_cancel_left]
  have hRawEq (s : ℝ) (p : P) (hp' : p ∈ V) :
      coordinates b dPhys s p = ε • coordinates b d s p := by
    unfold coordinates
    rw [hdPhys s p hp']
    exact scale_coordinates ε d s p
  have hMeanEq (s : ℝ) (p : P) (hp' : p ∈ V) :
      gPhys s p = ε • meanCoordinates L b d s p := by
    change ((coordinates b dPhys s p).1,circleMean L (fun t ↦ (coordinates b dPhys t p).2)) = _
    simp only [hRawEq _ _ hp',meanCoordinates]
    change (ε • (coordinates b d s p).1,circleMean L (fun t ↦ ε*(coordinates b d t p).2)) =
      (ε • (coordinates b d s p).1,ε*circleMean L (fun t ↦ (coordinates b d t p).2))
    rw [ChartPrimitive.mean_mul]
  have hgBound {f : ℝ → P → ℝ² × ℝ} (hf : JetBound n U (uncurry f) C) :
      IsBoundedFamily n (fun _ ↦ C*ε) V (fun s p ↦ ε • f s p) := by
    have H := scale_bound hf hu ε
    rw [abs_of_pos he.1,mul_comm ε] at H
    exact ⟨H.smooth,H.bound⟩
  have hRaw := familyBound_congr (hgBound hcoord.1) hRawEq
  have hMean := familyBound_congr (hgBound hcoord.2) hMeanEq
  refine ⟨hRaw,hMean,?_⟩
  intro p hp'
  have hRawPer : Periodic (coordinates b dPhys · p) L := by
    intro s
    have hdper : dPhys (s+L) p = dPhys s p := by
      change b.c (σ (s+L) p) + ε • h (σ (s+L) p) p - b.c (s+L) =
        b.c (σ s p) + ε • h (σ s p) p - b.c s
      rw [hσp p hp', hb.loop.periodic,
        show h (σ s p + L) p = h (σ s p) p from hp p hp' (σ s p), hb.loop.periodic]
    change coordinates b dPhys (s+L) p = coordinates b dPhys s p
    unfold coordinates
    rw [hdper,hb.loop.periodic_fst,hb.loop.periodic_snd,
      FieldChart.periodic_deriv hb.loop.periodic]
  refine ⟨⟨fun s ↦ ?_,fun _ ↦ rfl⟩,?_⟩
  · exact congrArg (fun z : ℝ² × ℝ ↦ (z.1,circleMean L (gtPhys · p))) (hRawPer s)
  intro ρ₁ hLamCap hGtCap
  have hraw := slice_smooth hRaw.smooth hp'
  have hgs : ContDiff ℝ ∞ (fun s ↦ (gPhys s p).1) := hraw.fst
  have hgts : ContDiff ℝ ∞ (gtPhys · p) := hraw.snd
  have hσs : ContDiff ℝ ∞ (σ · p) :=
    (slice_smooth (f := fun s p ↦ (σ s p,p)) hσ.1 hp').fst
  have hσm : StrictMono (σ · p) := fun x y hxy ↦
    (hbije p hp').1.lt_iff_lt.mp (by simpa only [hright p hp'] using hxy)
  have hCurve (s : ℝ) :
      b.graph (fun t ↦ (gPhys t p).1) (gtPhys · p) s = b.c (σ s p)+ ε • h (σ s p) p := by
    have H := graph_eq_coordinates hb dPhys 1 s p
    simp only [one_smul,one_mul] at H
    refine H.trans ?_
    change b.c s + (b.c (σ s p) + ε • h (σ s p) p - b.c s) = _
    abel
  refine ⟨⟨⟨hgs,fun s ↦ ?_⟩,⟨hgts,fun s ↦ congrArg Prod.snd (hRawPer s)⟩,
    rfl,⟨hGtCap,hLamCap⟩,?_⟩,
    (σ · p),hσm,hσs,hσp p hp',hCurve⟩
  · change (coordinates b dPhys (s+L) p).1 = (coordinates b dPhys s p).1
    exact congrArg Prod.fst (hRawPer s)
  intro s
  have hσd := (hσs.differentiable (by simp) s).hasDerivAt
  have hAder := arc_hasDeriv (L := L) (hv p hp') (σ s p)
  have harcD := HasDerivAt.scomp s hAder hσd
  change HasDerivAt (fun x ↦ arc L (v · p) (σ x p))
    (deriv (σ · p) s • (v (σ s p) p / lam p)) s at harcD
  rw [show (fun x ↦ arc L (v · p) (σ x p)) = id from funext (hright p hp')] at harcD
  have heq := harcD.deriv
  rw [deriv_id] at heq
  change 1 = deriv (σ · p) s * (v (σ s p) p / lam p) at heq
  have hpos : 0 < v (σ s p) p := (by norm_num : (0:ℝ) < 1/2).trans_le (hlow _ _ hp')
  have hlpos : 0 < lam p := (by norm_num : (0:ℝ) < 1/2).trans_le (hlamMem p hp').1
  have hσrate : deriv (σ · p) s = lam p / v (σ s p) p := by
    apply (eq_div_iff hpos.ne').mpr
    field_simp [hlpos.ne'] at heq
    linarith only [heq]
  have hvD := velocity_hasDeriv hb hp' (hh := hh.smooth) ε (σ s p)
  have hγ := HasDerivAt.scomp s hvD hσd
  change HasDerivAt (fun t ↦ b.c (σ t p)+ε • h (σ t p) p)
      (deriv (σ · p) s • velocity b ε h (σ s p) p) s at hγ
  rw [show b.graph (fun s ↦ (gPhys s p).1) (gtPhys · p) = fun s ↦ b.c (σ s p)+ε • h (σ s p) p
    from funext hCurve]
  rw [hγ.deriv,norm_smul,Real.norm_eq_abs,hσrate,abs_of_pos (div_pos hlpos hpos)]
  change lam p / v (σ s p) p * v (σ s p) p = lam p
  field_simp [hpos.ne']

private theorem speed_close_of_small {L 𝔞 ε a : ℝ} {b : Background} (hb : b.IsSmooth L 𝔞)
    {V : Set P} {h : ℝ → P → ℝ³} (hV : IsOpen V) (ha : 0 ≤ a)
    (hh : IsBoundedFamily 1 (fun _ ↦ a) V (fun s p ↦ ε • h s p)) :
    ∀ s, ∀ p ∈ V, |initialSpeed b ε h s p-1| ≤ a := by
  intro s p hp
  have H := (spatial_jetBound hV.uniqueDiffOn (familyBound_jet hh ha)).mapsTo_ball
    (x := (s,p)) ⟨mem_univ _,hp⟩
  rw [Metric.mem_closedBall,dist_zero_right] at H
  change ‖deriv (ε • (h · p)) s‖ ≤ a at H
  rw [deriv_const_smul_field] at H
  have hnorm := abs_norm_sub_norm_le (velocity b ε h s p) (deriv b.c s)
  rw [hb.loop.framed.speed] at hnorm
  exact hnorm.trans (by simpa only [velocity,add_sub_cancel_left] using H)

end GPFilament.InitialGraphFamily

namespace GPFilament

open InitialGraphFamily PhaseKernel SeedCurve

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

set_option maxHeartbeats 1300000 in
/-- A11: `initial_graph_family` for curves in a neighbourhood of fixed size. The curves `b.c + σ h(·, p)` are graphs over the reference curve. If `σ h` is small with `k₀` derivatives, the graphs are small with
`k_g` derivatives; both sizes are chosen before the bounds `Mh`. -/
theorem initial_graph_family_small {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {L 𝔞 ρ₁ : ℝ} (hL : 0 < L) (hρ₁ : 0 < ρ₁) {b : Background} (hb : b.IsSmooth L 𝔞)
    (k_g : ℕ) {a_g : ℝ} (ha_g : 0 < a_g) :
    ∃ (k₀ : ℕ) (a : ℝ), 0 < a ∧ ∀ Mh : ℕ → ℝ, ∃ Mg : ℕ → ℝ,
      ∀ σ ∈ Ioc (0 : ℝ) 1, ∀ {V : Set P} {h : ℝ → P → ℝ³},
        IsOpen V → Convex ℝ V → (∀ p ∈ V, Periodic (h · p) L) →
        IsBoundedFamily k₀ (fun _ ↦ a) V (fun s p ↦ σ • h s p) →
        (∀ n, IsBoundedFamily n Mh V h) →
        ∃ (g : ℝ → P → ℝ² × ℝ) (gₜ : ℝ → P → ℝ) (lam : P → ℝ),
          IsSmallInitialGraph L k_g a_g σ Mg V g ∧
          ∀ p ∈ V, b.IsChart L ρ₁ (fun s ↦ (g s p).1) (g 0 p).2 (gₜ · p) (lam p) ∧
            IsReparametrisation L (fun s ↦ b.c s + σ • h s p) (b.graph (fun s ↦ (g s p).1) (gₜ · p)) := by

  let : Fact (0 < L) := ⟨hL⟩
  let k₀ := k_g+2
  obtain ⟨C,hC,hLow⟩ := initial_graph_data (P := P) hL hb k_g (fun _ ↦ 1)
  let a := min (min (1/2) ρ₁) (min a_g ρ₁/(1+C))
  have ha : 0 < a := lt_min (lt_min (by norm_num) hρ₁)
    (div_pos (lt_min ha_g hρ₁) (by positivity))
  have ha₁ : a ≤ 1/2 := (min_le_left _ _).trans (min_le_left _ _)
  have haρ : a ≤ ρ₁ := (min_le_left _ _).trans (min_le_right _ _)
  have haC : C*a ≤ min a_g ρ₁ := by
    have H := (le_div_iff₀ (show 0 < 1+C by positivity)).mp
      (show a ≤ min a_g ρ₁/(1+C) from min_le_right _ _)
    linarith only [H,ha.le]
  refine ⟨k₀,a,ha,?_⟩
  intro Mh
  choose Mg hMg hHigh using fun n ↦ initial_graph_data (P := P) hL hb n Mh
  refine ⟨Mg,?_⟩
  intro σ hσ V h hV hVc hper hsmall hFull
  let h₀ (s : ℝ) (p : P) := a⁻¹ • (σ • h s p)
  have hEq (s : ℝ) (p : P) : a • h₀ s p = σ • h s p := by
    dsimp only [h₀]
    rw [smul_smul,mul_inv_cancel₀ ha.ne',one_smul]
  have h₀per (p : P) (hp : p ∈ V) : Periodic (h₀ · p) L := fun s ↦ by
    dsimp only [h₀]
    rw [show h (s+L) p = h s p from hper p hp s]
  have hh₀ : IsBoundedFamily k₀ (fun _ ↦ 1) V h₀ := by
    have H := scale_bound (familyBound_jet hsmall ha.le)
      (uniqueDiffOn_univ.prod hV.uniqueDiffOn) a⁻¹
    rw [abs_of_pos (inv_pos.mpr ha),inv_mul_cancel₀ ha.ne'] at H
    exact ⟨H.smooth,H.bound⟩
  have hsmall' : IsBoundedFamily 1 (fun _ ↦ a) V (fun s p ↦ σ • h s p) :=
    CurveStep.finite_family_mono hsmall (by dsimp [k₀]; omega) (fun _ _ ↦ le_rfl)
  have hclose := speed_close_of_small hb hV ha.le hsmall'
  have hSpeed (p : P) : (initialSpeed b a h₀ · p) = (initialSpeed b σ h · p) :=
    initialSpeed_congr (fun s ↦ hEq s p)
  have hData := hHigh 0 hσ hV hVc hper (hFull 2) (fun s p hp ↦ (hclose s p hp).trans ha₁)
  have hData₀ := hLow ⟨ha,ha₁.trans (by norm_num)⟩ hV hVc h₀per hh₀
    (fun s p hp ↦ by rw [show initialSpeed b a h₀ s p = _ from congrFun (hSpeed p) s]; exact (hclose s p hp).trans ha₁)
  let d := physicalDisplacement L b σ h
  let g := meanCoordinates L b d
  let gt (s : ℝ) (p : P) := (coordinates b d s p).2
  let lam (p : P) := circleMean L (initialSpeed b σ h · p)
  have hRawLow : IsBoundedFamily k_g (fun _ ↦ C*a) V (coordinates b d) :=
    familyBound_congr hData₀.1 (fun s p _ ↦ physical_coordinates_congr (fun s ↦ (hEq s p).symm) s)
  have hgLow : IsBoundedFamily k_g (fun _ ↦ C*a) V g :=
    familyBound_congr hData₀.2.1 (fun s p _ ↦ physical_meanCoordinates_congr (fun s ↦ (hEq s p).symm) s)
  refine ⟨g,gt,lam,⟨fun p hp ↦ (hData.2.2 p hp).1,
    familyBound_mono hgLow le_rfl (haC.trans (min_le_left _ _)),
    fun n ↦ (hHigh n hσ hV hVc hper (hFull (n+2)) (fun s p hp ↦ (hclose s p hp).trans ha₁)).2.1⟩,?_⟩
  intro p hp
  have hv : Continuous (initialSpeed b σ h · p) := by
    exact ((hb.loop.framed.smooth.deriv' (n := ∞)).continuous.add
      (((slice_smooth (hFull 0).smooth hp).deriv' (n := ∞)).continuous.const_smul σ)).norm
  have hlam : |lam p-1| ≤ ρ₁ := by
    have H := ChartPrimitive.mean_le (L := L) (g := fun s ↦ initialSpeed b σ h s p-1)
      (fun s _ ↦ (hclose s p hp).trans haρ)
    rw [ChartPrimitive.mean_sub hv continuous_const,ChartPrimitive.mean_const] at H
    exact H
  refine (hData.2.2 p hp).2 ρ₁ hlam (fun s ↦ ?_)
  have H := hRawLow.bound 0 (Nat.zero_le _) (s,p) ⟨mem_univ _,hp⟩
  rw [norm_iteratedFDerivWithin_zero] at H
  have hGt : |gt s p| ≤ ‖coordinates b d s p‖ := le_max_right _ _
  exact hGt.trans (H.trans (haC.trans (min_le_right _ _)))

end GPFilament

end
