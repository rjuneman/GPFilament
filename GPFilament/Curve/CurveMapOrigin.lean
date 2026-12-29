/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Curve.CurveMapField

/-! # The residual over a solution of binormal flow -/

@[expose] public noncomputable section

open Set Function MeasureTheory
open scoped ContDiff InnerProductSpace Matrix Interval

namespace GPFilament.CurveMap.Setup

variable {L T : ℝ} [Fact (0 < L)] {hT : 0 < T} (S : Setup (L := L) hT)

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation:74 v:74 " ×ₑ " w:75 => WithLp.toLp 2 (WithLp.ofLp v ⨯₃ WithLp.ofLp w)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

theorem basePath_delta (δ 𝔠 : ℝ) :
    S.basePath δ 𝔠 0 = S.basePath 0 𝔠 0 + δ • parameterPath 1 0 := by
  simp only [basePath,inputPath]
  rw [parameterPath_eq δ 𝔠,parameterPath_eq 0 𝔠,zero_smul,zero_add]
  abel

theorem encoded_origin_zero
    (hflow : ∀ t ∈ Icc 0 T, ∀ s, (S.b t).c' s = deriv (S.b t).c s ×ₑ deriv (deriv (S.b t).c) s)
    {𝔠 : ℝ} (h𝔠 : |𝔠| ≤ S.c₀) {t : ℝ} (ht : t ∈ Icc 0 T) :
    S.encoded (circleAt (S.basePath 0 𝔠 0) t) = 0 := by
  let b := S.b t
  have hb := (S.backgrounds 0 ⟨le_rfl,zero_le_one⟩ 𝔠 h𝔠).slice t ht
  have hgraph : b.graph (0 : ℝ → ℝ²) 0 = b.c := by
    funext s
    simp [Background.graph]
  have hc : b.IsChart L S.ρ₁ 0 0 0 1 :=
    ⟨⟨contDiff_const,fun _ ↦ rfl⟩,⟨contDiff_const,fun _ ↦ rfl⟩,
      ChartPrimitive.mean_const (L := L) 0,
      ⟨fun _ ↦ by simpa using S.field.pos.2.le, by simpa using S.field.pos.2.le⟩,
      fun s ↦ by rw [hgraph]; exact hb.1.loop.framed.speed s⟩
  have hvel : loopVelocity L 0 𝔠 1 b.c = b.c' := by
    funext s
    simpa [loopVelocity] using (hflow t ht s).symm
  have horth : ∀ s, ⟪deriv (deriv b.c) s, b.c' s⟫_ℝ = 0 := by
    intro s
    have H (x y : ℝ³) : ⟪x, y⟫_ℝ = x.ofLp ⬝ᵥ y.ofLp := by
      simp only [PiLp.inner_apply,Real.inner_apply,dotProduct]
    rw [show b.c' s = _ from hflow t ht s,H]
    change (deriv (deriv b.c) s).ofLp ⬝ᵥ
      ((deriv b.c s).ofLp ⨯₃ (deriv (deriv b.c) s).ofLp) = 0
    exact dot_cross_self _ _
  have hLift : liftComponent L 1 b.c b.c' = 0 := by
    funext s
    simp [liftComponent,horth,meanPrimitive,circleMean]
  have hRel : ∀ s, relativeVelocity L 0 𝔠 1 b 0 0 s = 0 := by
    intro s
    simp [relativeVelocity,hgraph,hvel,constantSpeedLift,hLift,Background.drift]
  have hRed : (fun s ↦ ((reducedField L 0 𝔠 1 b 0 0).1 s,
      (reducedField L 0 𝔠 1 b 0 0).2)) = (0 : ℝ → ℝ² × ℝ) := by
    funext s
    apply Prod.ext
    · ext i
      fin_cases i <;> simp [reducedField,hRel]
    · simp [reducedField,hRel,circleMean]
  have hg : graphOf (0 : graphSpace L T) t = 0 := by
    funext s
    ext i
    fin_cases i <;> rfl
  have hm : meanOf (0 : graphSpace L T) t = 0 := rfl
  have h0 : graphSeminorm Fact.out hT 0 (0 : graphSpace L T) ≤ 2*S.r := by
    have H : graphSeminorm Fact.out hT 0 (0 : graphSpace L T) = 0 :=
      (graphSeminorm (L := L) Fact.out hT 0).map_zero'
    rw [H]
    exact mul_nonneg (by norm_num) S.r_pos.le
  have hs := S.small 0 h0 t
  rw [hg,hm] at hs
  have hfield := S.field.eq hb.1 hb.2 hs.1 hs.2 hc
  change packState (S.G (decodeCircle (circleAt (S.basePath 0 𝔠 0) t))) = 0
  rw [S.decode_base 0 𝔠 0 ht]
  simp only [jetOf,hg,hm]
  rw [hfield,hRed]
  have hzero : toCircle L (0 : ℝ → ℝ² × ℝ) = 0 := by
    apply ContinuousMap.ext
    intro x
    induction x using QuotientAddGroup.induction_on with
    | H s => exact toCircle_apply continuous_const (fun _ ↦ rfl) s
  rw [hzero,map_zero]

theorem originField_bound
    (hflow : ∀ t ∈ Icc 0 T, ∀ s, (S.b t).c' s = deriv (S.b t).c s ×ₑ deriv (deriv (S.b t).c) s)
    (m : ℕ) (hm : Even m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ δ ∈ Icc (0:ℝ) 1, ∀ 𝔠, |𝔠| ≤ S.c₀ →
      ∃ y : pathSpace L T StateValue,
        (∀ t ∈ Icc 0 T, S.encoded (circleAt (S.basePath δ 𝔠 0) t) = δ • circleAt y t) ∧
        pathSeminorm Fact.out hT m y ≤ C := by
  let P (k : ℕ) := pathSeminorm (E := Input) (L := L) Fact.out hT k
  let d : pathSpace L T Input := parameterPath 1 0
  obtain ⟨A,hA,hlo⟩ := S.base_bound 2
  obtain ⟨D,hD,hhi⟩ := S.base_bound (m+2)
  have hlo' (δ : ℝ) (hδ : δ ∈ Icc (0:ℝ) 1) (𝔠 : ℝ) (h𝔠 : |𝔠| ≤ S.c₀) :
      P 2 (S.basePath δ 𝔠 0) ≤ A := by simpa using hlo δ hδ 𝔠 h𝔠 0
  have hhi' (δ : ℝ) (hδ : δ ∈ Icc (0:ℝ) 1) (𝔠 : ℝ) (h𝔠 : |𝔠| ≤ S.c₀) :
      P (m+2) (S.basePath δ 𝔠 0) ≤ D := by simpa using hhi δ hδ 𝔠 h𝔠 0
  obtain ⟨B,hB,H⟩ := segment_tame hT (q := 1) (m := m) hm S.domain_open S.closed_closed S.closed_subset
    S.closed_translate S.encoded_smooth S.encoded_equivariant
    (w := fun _ ↦ 1) contDiff_const (A+A+P 2 d) (by positivity)
  refine ⟨B * (1+(D+D+P (m+2) d)),by positivity,?_⟩
  intro δ hδ 𝔠 h𝔠
  have h0 : (0:ℝ) ∈ Icc 0 1 := ⟨le_rfl,zero_le_one⟩
  let f : Fin 3 → pathSpace L T Input := ![S.basePath 0 𝔠 0,S.basePath δ 𝔠 0,d]
  have fsum (k : ℕ) : ∑ i, P k (f i) = P k (S.basePath 0 𝔠 0) + P k (S.basePath δ 𝔠 0) + P k d := by
    rw [Fin.sum_univ_three]
    rfl
  have hpoint (t τ : ℝ) :
      segmentPoint (q := 1) (circleAt (packPath f) t) τ =
        circleAt (S.basePath 0 𝔠 0) t + τ • (δ • circleAt d t) := by
    rw [segmentPoint,circlePackCoord_pack,circlePackCoord_pack]
    change (1-τ) • circleAt (S.basePath 0 𝔠 0) t + τ • circleAt (S.basePath δ 𝔠 0) t = _
    rw [S.basePath_delta δ,circleAt_add,circleAt_smul]
    change _ = circleAt (S.basePath 0 𝔠 0) t + τ • (δ • circleAt (parameterPath 1 0) t)
    module
  have hz : graphSeminorm Fact.out hT 0 (0 : graphSpace L T) ≤ 2*S.r := by
    have H : graphSeminorm Fact.out hT 0 (0 : graphSpace L T) = 0 :=
      (graphSeminorm (L := L) Fact.out hT 0).map_zero'
    rw [H]
    exact mul_nonneg (by norm_num) S.r_pos.le
  have hdom (t : ℝ) (ht : t ∈ Icc 0 T) : circleAt (packPath f) t ∈ segmentDomain 1 S.closed := by
    intro τ hτ
    rw [hpoint,smul_smul,← circleAt_smul,← circleAt_add]
    change circleAt (S.basePath 0 𝔠 0 + (τ*δ) • parameterPath 1 0) t ∈ S.closed
    rw [← S.basePath_delta]
    exact S.base_closed ⟨mul_nonneg hτ.1 hδ.1,
      (mul_le_mul_of_nonneg_right hτ.2 hδ.1).trans (by simpa only [one_mul] using hδ.2)⟩ h𝔠 hz ht
  have hl : ∑ i, P 2 (f i) ≤ A+A+P 2 d := by
    rw [fsum]
    exact add_le_add (add_le_add (hlo' 0 h0 𝔠 h𝔠) (hlo' δ hδ 𝔠 h𝔠)) le_rfl
  obtain ⟨y,hy,hbound⟩ := H f hl hdom
  refine ⟨y,?_,hbound.trans (mul_le_mul_of_nonneg_left ?_ hB)⟩
  · intro t ht
    let x := circleAt (S.basePath 0 𝔠 0) t
    let v := δ • circleAt d t
    have hu : ∀ τ ∈ Icc (0:ℝ) 1, x+τ • v ∈ S.domain := fun τ hτ ↦
      S.closed_subset (by rw [← hpoint t τ]; exact hdom t ht τ hτ)
    have hFTC := along_first (w := Fin.elim0) S.domain_open S.encoded_smooth hu
    have hder (τ : ℝ) :
        along S.encoded x v (Fin.cons v (Fin.elim0 : Fin 0 → C(AddCircle L,Input))) τ =
          δ • iteratedFDeriv ℝ 1 S.encoded (segmentPoint (circleAt (packPath f) t) τ)
            (segmentDirections (circleAt (packPath f) t)) := by
      rw [hpoint]
      change iteratedFDeriv ℝ 1 S.encoded (x+τ • v)
        (Fin.cons v (Fin.elim0 : Fin 0 → C(AddCircle L,Input))) = _
      simp only [iteratedFDeriv_one_apply,Fin.cons_zero,v,map_smul,segmentDirections,circlePackCoord_pack]
      rfl
    have hi : (∫ τ in (0:ℝ)..1,
        along S.encoded x v (Fin.cons v (Fin.elim0 : Fin 0 → C(AddCircle L,Input))) τ) =
        δ • segmentMap 1 (fun _ ↦ 1) S.encoded (circleAt (packPath f) t) := by
      rw [segmentMap,← intervalIntegral.integral_smul]
      apply intervalIntegral.integral_congr
      intro τ _
      simpa only [one_smul] using hder τ
    rw [hi] at hFTC
    have hxv : x+v = circleAt (S.basePath δ 𝔠 0) t := by
      rw [S.basePath_delta,circleAt_add,circleAt_smul]
    have hx0 : S.encoded x = 0 := S.encoded_origin_zero hflow h𝔠 ht
    change S.encoded (x+(1:ℝ) • v) - S.encoded (x+(0:ℝ) • v) = _ at hFTC
    rw [one_smul,zero_smul,add_zero,hxv,hx0,sub_zero] at hFTC
    exact hFTC.trans (congrArg (δ • ·) (hy t ht).symm)
  · change 1 + ∑ i, P (m+2) (f i) ≤ _
    rw [fsum]
    exact add_le_add le_rfl (add_le_add (add_le_add (hhi' 0 h0 𝔠 h𝔠) (hhi' δ hδ 𝔠 h𝔠)) le_rfl)

theorem origin
    (hflow : ∀ t ∈ Icc 0 T, ∀ s, (S.b t).c' s = deriv (S.b t).c s ×ₑ deriv (deriv (S.b t).c) s) :
    ∃ C : ℕ → ℝ, ∀ δ ∈ Icc (0:ℝ) 1, ∀ 𝔠, |𝔠| ≤ S.c₀ →
      ∀ {r : ℝ} {M : ℕ → Seminorm ℝ (graphSpace L T × initialSpace L)}
        {Φ : graphSpace L T → graphSpace L T × initialSpace L}, 0 ≤ r →
        IsDataSeminorm Fact.out hT M → IsCurveMap hT S.G δ 𝔠 r S.b Φ → ∀ n, M n (Φ 0) ≤ C n * δ := by
  have he (n : ℕ) : Even (order n) := ⟨20+10*n,by unfold order; omega⟩
  choose C hC H using fun n ↦ S.originField_bound hflow (order n) (he n)
  refine ⟨C,?_⟩
  intro δ hδ 𝔠 h𝔠 r M Φ hr hM hΦ n
  obtain ⟨y,hy,hyC⟩ := H n δ hδ 𝔠 h𝔠
  have hzeroGrade : graphSeminorm Fact.out hT 0 (0 : graphSpace L T) ≤ r := by
    have H : graphSeminorm Fact.out hT 0 (0 : graphSpace L T) = 0 :=
      (graphSeminorm (L := L) Fact.out hT 0).map_zero'
    rw [H]
    exact hr
  obtain ⟨h0,h1⟩ := hΦ 0 hzeroGrade
  have htrace : (Φ 0).2 = 0 := Subtype.ext (funext h0)
  have hpath : (Φ 0).1.1 = -(δ • y) := by
    apply circleAt_ext
    intro t ht
    have heq := congrArg (packState (L := L)) (h1 t ht)
    rw [map_add,← S.decode_base δ 𝔠 0 ht,← unpackState_circleAt] at heq
    have hzero : toCircle L (rateOf (0 : graphSpace L T) t) = 0 := by
      rw [← unpackState_rate hT 0 ht]
      have hR : graphRate hT (0 : graphSpace L T) = 0 := by
        apply Subtype.ext
        apply Subtype.ext
        funext s τ
        by_cases hτ : τ ∈ Icc 0 T
        · change derivWithin (fun _ : ℝ ↦ (0 : StateValue)) (Icc 0 T) τ = 0
          exact congrFun (derivWithin_const (c := (0 : StateValue)) (s := Icc 0 T)) τ
        · exact pathSpace.zero_outside _ hτ s
      rw [hR]
      have hZ : circleAt (0 : pathSpace L T StateValue) t = 0 := by
        rw [← zero_smul ℝ (0 : pathSpace L T StateValue),circleAt_smul,zero_smul]
      change unpackState (circleAt (0 : pathSpace L T StateValue) t) = 0
      rw [hZ,map_zero]
    have hpack (x : C(AddCircle L,StateValue)) : packState (unpackState x) = x := by
      apply ContinuousMap.ext
      intro s
      exact split.symm_apply_apply _
    rw [hzero,map_zero,hpack] at heq
    change 0 = S.encoded (circleAt (S.basePath δ 𝔠 0) t) + _ at heq
    rw [hy t ht] at heq
    rw [← neg_one_smul ℝ (δ • y),circleAt_smul,neg_one_smul,circleAt_smul]
    calc
      _ = (δ • circleAt y t + circleAt (Φ 0).1.1 t) - δ • circleAt y t := by abel
      _ = 0 - δ • circleAt y t := by rw [← heq]
      _ = _ := zero_sub _
  rw [hM,htrace]
  change pathSeminorm Fact.out hT (order n) (Φ 0).1.1 + circleNorm L (order n) 0 ≤ _
  rw [hpath,circleNorm_zero,add_zero,map_neg_eq_map,map_smul_eq_mul,Real.norm_of_nonneg hδ.1,mul_comm (δ : ℝ)]
  exact mul_le_mul_of_nonneg_right hyC hδ.1

end GPFilament.CurveMap.Setup

end
