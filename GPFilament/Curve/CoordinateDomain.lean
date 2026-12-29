/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Curve.CoordinateReserve
public import GPFilament.Curve.CoordinatePathRates

/-! # The uniform domains for the linear change of coordinates -/

@[expose] public noncomputable section

open Function Set Metric
open scoped ContDiff

namespace GPFilament.Coordinate

open FieldChart FieldRecovery FieldMaps

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℂ³" => EuclideanSpace ℂ (Fin 3)
local notation "Mat" => OpMatrix ℂ³

variable {L : ℝ} [Fact (0 < L)]
variable {r σ R K : ℝ} (S : Solver L r σ (R+1) K)

theorem translateCircle_norm {E : Type*} [NormedAddCommGroup E] (a : ℝ) (u : Path L E) :
    ‖translateCircle a u‖ = ‖u‖ := by
  have h (b : ℝ) (v : Path L E) : ‖translateCircle b v‖ ≤ ‖v‖ :=
    (ContinuousMap.norm_le _ (norm_nonneg _)).2 fun x ↦ v.norm_coe_le_norm _
  refine le_antisymm (h a u) ?_
  have he : translateCircle (-a) (translateCircle a u) = u := by
    apply ContinuousMap.ext
    intro x
    simp [add_assoc]
  have hr := h (-a) (translateCircle a u)
  rw [he] at hr
  exact hr

theorem isometry_translateCircle {E : Type*} [NormedAddCommGroup E] (a : ℝ) :
    Isometry (translateCircle (L := L) (E := E) a) := by
  refine Isometry.of_dist_eq fun u v ↦ ?_
  rw [dist_eq_norm,dist_eq_norm,← translateCircle_norm a (u-v)]
  rfl

theorem isometry_translateCoordinateInput (a : ℝ) :
    Isometry (translateCoordinateInput (L := L) a) := by
  apply Isometry.of_dist_eq
  intro u v
  rw [Prod.dist_eq,Prod.dist_eq]
  exact congrArg₂ max ((isometry_translateCircle a).dist_eq u.1 v.1)
    ((isometry_translateCircle a).dist_eq u.2 v.2)

omit [Fact (0 < L)] in
private theorem translateCoordinateInput_add (a b : ℝ) (u : CoordinateInput L) :
    translateCoordinateInput a (translateCoordinateInput b u) = translateCoordinateInput (a+b) u := by
  refine Prod.ext (ContinuousMap.ext fun x ↦ ?_) (ContinuousMap.ext fun x ↦ ?_)
  · simp [translateCoordinateInput,add_assoc]
  · simp [translateCoordinateInput,add_assoc]

/-- Include all spatial origins of the zero graphs in the compact baseline. -/
def shiftedBaselineInputs (L R : ℝ) [Fact (0 < L)] : Set (CoordinateInput L) :=
  ⋃ a : ℝ, translateCoordinateInput a '' baselineInputs L R

theorem baseline_subset_shifted : baselineInputs L R ⊆ shiftedBaselineInputs L R := by
  intro u hu
  refine mem_iUnion.mpr ⟨0,u,hu,?_⟩
  refine Prod.ext (ContinuousMap.ext fun x ↦ ?_) (ContinuousMap.ext fun x ↦ ?_) <;>
    simp [translateCoordinateInput]

theorem shiftedBaselineInputs_translate (a : ℝ) :
    MapsTo (translateCoordinateInput a) (shiftedBaselineInputs L R) (shiftedBaselineInputs L R) := by
  intro u hu
  obtain ⟨b,v,hv,rfl⟩ := mem_iUnion.mp hu
  exact mem_iUnion.mpr ⟨a+b,v,hv,translateCoordinateInput_add a b v |>.symm⟩

theorem shiftedBaselineInputs_compact (hR : 0 ≤ R) : IsCompact (closure (shiftedBaselineInputs L R)) := by
  let B : NNReal := ⟨R,hR⟩
  let D : Set (Path L InputJet) := {u | (∀ x, ‖u x‖ ≤ B) ∧ LipschitzWith B u}
  have hD : IsCompact D := compact_lipschitz_circle _
  have he : baselineInputs L R ⊆ D ×ˢ D := baselineInputs_lipschitz hR
  have htrans (a : ℝ) {v : Path L InputJet} (hv : v ∈ D) : translateCircle a v ∈ D := by
    let τ (x : AddCircle L) := x + (a : AddCircle L)
    have hτ : LipschitzWith 1 τ := (Isometry.of_dist_eq (f := τ)
      (fun x y ↦ by simp [τ,dist_eq_norm])).lipschitzWith
    have heq : (⇑v ∘ τ) = ⇑(translateCircle a v) := funext fun _ ↦ rfl
    exact ⟨fun x ↦ hv.1 _,by simpa only [mul_one,heq] using hv.2.comp hτ⟩
  refine (hD.prod hD).of_isClosed_subset isClosed_closure (closure_minimal (fun u hu ↦ ?_) (hD.prod hD).isClosed)
  obtain ⟨a,v,hv,rfl⟩ := mem_iUnion.mp hu
  exact ⟨htrans a (he hv).1,htrans a (he hv).2⟩

theorem shiftedBaselineInputs_closure_domain (hσ : 0 < σ)
    (hzero : ∀ {a δ 𝔠 : ℝ} {b : Background}, b.IsSmooth L a → b.IsBounded L R δ 𝔠 →
      RecoveredGraph S b 0 0 0 1 δ 𝔠) :
    closure (shiftedBaselineInputs L R) ⊆ coordinateDomain S ∩ {p | correction S p = 0} := by
  let D : Set (CoordinateInput L) := Prod.fst ⁻¹' frameReserve S 0
  have hD : IsClosed D := (frameReserve_closed S hσ).preimage continuous_fst
  have hbase : shiftedBaselineInputs L R ⊆ D ∩ {p | correction S p = 0} := by
    intro p hp
    change p ∈ ⋃ a : ℝ, translateCoordinateInput a '' baselineInputs L R at hp
    obtain ⟨a,ha⟩ := mem_iUnion.mp hp
    change ∃ v ∈ baselineInputs L R, translateCoordinateInput a v = p at ha
    obtain ⟨v,hv,rfl⟩ := ha
    obtain ⟨b,a₀,δ,𝔠,hb,hb',rfl⟩ := hv
    have h₀ := hzero hb hb'
    have hh := coordinateZero_actual S hb h₀
    refine ⟨frameReserve_translate S hσ a (baseline_mem_frameReserve S hb hb' h₀),?_⟩
    change correction S (translateCoordinateInput a _) = 0
    rw [OpMatrix.eq_translate (correction_translate S a hh.1.1),hh.2]
    exact (OpMatrix.translateCLM L a).map_zero
  have hmap : D ⊆ Prod.fst ⁻¹' loopFrameDomain S := fun _ h ↦ frameReserve_domain S hσ h
  have hc : ContinuousOn (correction S) D := (buildCoordinateCorrection_smooth S).continuousOn.mono hmap
  have hC : IsClosed (D ∩ {p | correction S p = 0}) :=
    hc.preimage_isClosed_of_isClosed hD isClosed_singleton
  intro p hp
  obtain ⟨hpD,hp0⟩ := closure_minimal hbase hC hp
  have he : correction S p = 0 := hp0
  exact ⟨⟨hmap hpD,by change ‖correction S p‖ < 1; simp [he]⟩,he⟩

theorem coordinateReserve_translate (hR : 0 ≤ R) {d : ℝ} (hd : 0 ≤ d) (a : ℝ) :
    MapsTo (translateCoordinateInput a) (cthickening d (closure (shiftedBaselineInputs L R)))
      (cthickening d (closure (shiftedBaselineInputs L R))) := by
  let A := closure (shiftedBaselineInputs L R)
  have hA : IsCompact A := shiftedBaselineInputs_compact hR
  have hm : MapsTo (translateCoordinateInput a) A A :=
    (shiftedBaselineInputs_translate a).closure (isometry_translateCoordinateInput a).continuous
  intro u hu
  rw [hA.cthickening_eq_biUnion_closedBall hd] at hu ⊢
  obtain ⟨v,hv,hu⟩ := mem_iUnion₂.mp hu
  exact mem_iUnion₂.mpr ⟨translateCoordinateInput a v,hm hv, by
    simpa only [mem_closedBall,(isometry_translateCoordinateInput (L := L) a).dist_eq] using hu⟩

theorem exists_coordinateReserve {ρ ρ₁ : ℝ} {U : Set (Path L InputJet)}
    {𝔾 : Path L InputJet → Path L (ℝ² × ℝ)} (h𝔾 : IsFieldMap L R ρ ρ₁ U 𝔾)
    (hR : 0 < R) (hσ : 0 < σ) :
    ∃ ε > 0, ε ≤ ρ ∧ ε < σ ∧ ∃ C : Set (CoordinateInput L), IsClosed C ∧ C ⊆ coordinateDomain S ∧
      (∀ a, MapsTo (translateCoordinateInput a) C C) ∧
      ∀ {a δ 𝔠 β lam : ℝ} {b : Background}, b.IsSmooth L a → b.IsBounded L R δ 𝔠 →
        ∀ {f : ℝ → ℝ²} {g : ℝ → ℝ}, b.IsChart L ρ₁ f β g lam →
          (∀ s i, i ≤ 3 → ‖iteratedDeriv i f s‖ < ε) → |β| < ε →
            coordinateInput (input L b f β δ 𝔠) ∈ C ∧ RecoveredGraph S b f g β lam δ 𝔠 := by
  obtain ⟨ε,hε,heρ,heσ,hgeom⟩ := exists_recoveredGraph S h𝔾 hR hσ
  have hbase := shiftedBaselineInputs_closure_domain S hσ (fun hb hB ↦ hgeom hb hB
    (zeroGraph_chart hb h𝔾.pos.2.le) (fun _ _ _ ↦ by simpa using hε) (by simpa using hε))
  have hK := shiftedBaselineInputs_compact (L := L) hR.le
  obtain ⟨d,hd,hC⟩ := hK.exists_cthickening_subset_open (coordinateDomain_open S) (hbase.trans inter_subset_left)
  refine ⟨min ε d,lt_min hε hd,(min_le_left _ _).trans heρ,(min_le_left _ _).trans_lt heσ,_,
    isClosed_cthickening,hC,fun a ↦ coordinateReserve_translate hR.le hd.le a,?_⟩
  intro a δ 𝔠 β lam b hb hB f g hc hs hβ
  have h₀ : coordinateInput (input L b 0 0 δ 𝔠) ∈ baselineInputs L R := ⟨b,a,δ,𝔠,hb,hB,rfl⟩
  have h₀' : coordinateInput (input L b 0 0 δ 𝔠) ∈ closure (shiftedBaselineInputs L R) :=
    subset_closure (baseline_subset_shifted h₀)
  refine ⟨mem_cthickening_of_dist_le _ _ _ _ h₀' ?_,
    hgeom hb hB hc (fun s i hi ↦ (hs s i hi).trans_le (min_le_left _ _)) (hβ.trans_le (min_le_left _ _))⟩
  exact (coordinateInput_near_zero hb hc.graph_smooth.1 hc.graph_smooth.2 (lt_min hε hd).le
    (fun s i hi ↦ (hs s i hi).le) hβ.le).trans (min_le_right _ _)

/-- On a closed reserve of small chart inputs the loop-coordinate matrices are smooth and equivariant. -/
theorem linear_chart_coordinates {ρ ρ₁ : ℝ} {U : Set (Path L InputJet)}
    {𝔾 : Path L InputJet → Path L (ℝ² × ℝ)} (h𝔾 : IsFieldMap L R ρ ρ₁ U 𝔾) :
    ∃ ε > 0, ε ≤ ρ ∧ ∃ (W F : Set (Path L LinearJet)) (M N : Path L LinearJet → Mat),
      IsOpen W ∧ F ⊆ W ∧ IsClosed F ∧ (∀ a, MapsTo (translateCircle a) F F) ∧
      ContDiffOn ℝ ∞ M W ∧ ContDiffOn ℝ ∞ N W ∧
      (∀ a u, u ∈ W → translateCircle a u ∈ W ∧ OpMatrix.IsTranslate L a (M u) (M (translateCircle a u)) ∧
        OpMatrix.IsTranslate L a (N u) (N (translateCircle a u))) ∧
      (∀ u ∈ W, ∀ V, IsRapid V → HasMeanMode V →
        HasMeanMode ((M u).apply V) ∧ HasMeanMode ((N u).apply V) ∧
          (M u).apply ((N u).apply V) = V ∧ (N u).apply ((M u).apply V) = V) ∧
      ∀ {T a δ 𝔠 : ℝ} {b : ℝ → Background} {f : ℝ → ℝ → ℝ²} {β lam : ℝ → ℝ} {g : ℝ → ℝ → ℝ},
        0 < T → IsBackgroundPath L T R a δ 𝔠 b → IsGraphPath L T ε ρ₁ b f β g lam →
          ∀ t ∈ Icc 0 T, let u := toCircle L (linearJet T δ 𝔠 b f β t)
          u ∈ F ∧ ∀ {y : ℝ → ℝ²} {βy : ℝ} {η : ℝ → ℝ},
            IsSmoothPeriodic L y → (b t).IsChartVariation L (f · t) (g · t) y βy η →
              (b t).loopCoeff L (lam t) (f · t) (g · t) y η = (M u).apply (directionCoeff L y βy) := by
  by_cases hR : 0 < R
  · obtain ⟨r,_,σ,hσ,K,⟨S⟩⟩ := exists_solver (L := L) (show 0 < R+1 by linarith)
    obtain ⟨ε,hε,heρ,_,C,hC,hCW,hC',hgraph⟩ := exists_coordinateReserve S h𝔾 hR hσ
    let W := coordinatePathInput (L := L) ⁻¹' coordinateDomain S
    let F := coordinatePathInput (L := L) ⁻¹' C
    let M := toLoop S ∘ coordinatePathInput (L := L)
    let N := toBackground S ∘ coordinatePathInput (L := L)
    have hmap : MapsTo (coordinatePathInput (L := L)) W (coordinateDomain S) := fun _ h ↦ h
    refine ⟨ε,hε,heρ,W,F,M,N,(coordinateDomain_open S).preimage coordinatePathInput_smooth.continuous,
      fun _ hu ↦ hCW hu,hC.preimage coordinatePathInput_smooth.continuous,?_ ,
      (toLoop_smooth S).comp coordinatePathInput_smooth.contDiffOn hmap,
      (toBackground_smooth S).comp coordinatePathInput_smooth.contDiffOn hmap,?_ ,?_ ,?_⟩
    · intro a u hu
      show coordinatePathInput (translateCircle a u) ∈ C
      rw [coordinatePathInput_translate]
      exact hC' a hu
    · intro a u hu
      have h := hmap hu
      have he := coordinatePathInput_translate a u
      exact ⟨show coordinatePathInput (translateCircle a u) ∈ coordinateDomain S from
        he ▸ coordinateDomain_translate S a h,
        show OpMatrix.IsTranslate L a (toLoop S (coordinatePathInput u))
          (toLoop S (coordinatePathInput (translateCircle a u))) from he ▸ toLoop_translate S a h,
        show OpMatrix.IsTranslate L a (toBackground S (coordinatePathInput u))
          (toBackground S (coordinatePathInput (translateCircle a u))) from he ▸ toBackground_translate S a h⟩
    · intro u hu V hV hmean
      exact coordinates_inverse S (hmap hu) hmean hV
    · intro T a δ 𝔠 b f β lam g hT hb hg t ht u
      have hpath : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ (f p.1 p.2,β p.2)) (univ ×ˢ Icc 0 T) :=
        hg.smooth.fst.prodMk hg.smooth.snd.fst
      have he : coordinatePathInput u = coordinateInput (input L (b t) (f · t) (β t) δ 𝔠) :=
        congrArg coordinateInput (stateBackground_linearJet hT hb hpath
          (fun τ hτ ↦ (hg.chart τ hτ).graph_smooth.2) ht)
      have hf : IsSmoothPeriodic L (f · t) := ⟨(hg.chart t ht).graph_smooth.1,(hg.chart t ht).graph_smooth.2⟩
      obtain ⟨hc,hr⟩ := hgraph (hb.slice t ht).1 (hb.slice t ht).2 (hg.chart t ht) (hg.small t ht).1 (hg.small t ht).2
      refine ⟨show coordinatePathInput u ∈ C from he ▸ hc,fun hy hη ↦ ?_⟩
      change _ = (toLoop S (coordinatePathInput u)).apply _
      rw [he]
      exact toLoop_chartVariation S (hb.slice t ht).1 hf hy hr hη (hCW hc)
  · refine ⟨ρ,h𝔾.pos.1,le_rfl,∅,∅,fun _ ↦ 0,fun _ ↦ 0,isOpen_empty,Subset.rfl,isClosed_empty,
      (fun _ _ h ↦ False.elim h),contDiffOn_empty,contDiffOn_empty,
      (fun _ _ h ↦ False.elim h),(fun _ h ↦ False.elim h),?_⟩
    intro T a δ 𝔠 b f β lam g hT hb _ _
    have hb' := hb.slice 0 ⟨le_rfl,hT.le⟩
    exact False.elim (hR ((zero_lt_one : (0 : ℝ) < 1).trans (background_bound_one hb'.1 hb'.2)))

end GPFilament.Coordinate
