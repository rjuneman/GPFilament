/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.FarPhaseFamilyMixed
public import GPFilament.Approximation.ParamJetCalculus
public import GPFilament.Approximation.FarPhaseDecay

/-! # Conversion between joint and separated slab derivatives -/

@[expose] public noncomputable section

open Set Metric Function Filter ContinuousLinearMap
open scoped ContDiff Topology

namespace GPFilament.FarPhaseFamily

open PhaseKernel FarPhase

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "Q" => ℝ³ × ℝ
local notation "K" T:arg V:arg => Set.prod (Icc (0:ℝ) T) V
local notation "S" W:arg T:arg => Set.prod W (Icc (0:ℝ) T)

variable {P E : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {V : Set P} {T : ℝ} {W : Set ℝ³}

def regroup : (Q × P) →L[ℝ] (ℝ³ × ℝ × P) :=
  let Z := fst ℝ Q P
  ((fst ℝ ℝ³ ℝ).comp Z).prod (((snd ℝ ℝ³ ℝ).comp Z).prod (snd ℝ Q P))

theorem regroup_norm : ‖(regroup : (Q × P) →L[ℝ] (ℝ³ × ℝ × P))‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦ ?_
  change ‖(z.1.1,z.1.2,z.2)‖ ≤ 1 * ‖z‖
  simp only [one_mul,Prod.norm_def]
  exact le_of_eq (by ac_rfl)

set_option maxHeartbeats 600000 in
theorem Bounds.toMixed {f : ℝ³ × ℝ × P → E} {k q : ℕ} {B : ℝ}
    (hW : IsOpen W) (hV : IsOpen V) (hT : 0 < T) (hB : 0 ≤ B)
    (hf : FarPhase.Bounds (k+q) (W ×ˢ K T V) f (fun _ ↦ B)) :
    Mixed k q (S W T) V (f ∘ regroup) B := by
  have ht := uniqueDiffOn_Icc hT
  have hu := hW.uniqueDiffOn.prod ht
  have hv : UniqueDiffOn ℝ V := hV.uniqueDiffOn
  exact Mixed.ofJoint hu hv ((show JetBound (k+q) (W ×ˢ K T V) f B from
    ⟨hB,hf.smooth,hf.bound⟩).affine (regroup (P := P)).toContinuousAffineMap
    (hW.uniqueDiffOn.prod (ht.prod hv)) (hu.prod hv) (fun _ h ↦ ⟨h.1.1,h.1.2,h.2⟩) (regroup_norm (P := P)))

theorem fieldSmooth {f : P → ℝ³ → ℝ → ℝ} (hf : IsSmoothSlabFamily V T f) :
    ContDiffOn ℝ ∞ (fun z : Q × P ↦ f z.2 z.1.1 z.1.2) (S univ T ×ˢ V) :=
  hf.comp (contDiff_snd.prodMk contDiff_fst).contDiffOn (fun _ h ↦ ⟨h.2,h.1⟩)

theorem slabFamilySmooth {f : P → ℝ³ → ℝ → ℝ}
    (hf : ContDiffOn ℝ ∞ (fun z : Q × P ↦ f z.2 z.1.1 z.1.2) (S univ T ×ˢ V)) :
    IsSmoothSlabFamily V T f :=
  hf.comp (contDiff_snd.prodMk contDiff_fst).contDiffOn (fun _ h ↦ ⟨h.2,h.1⟩)

theorem local_slab_nhds {x : ℝ³} {t : ℝ} (hW : IsOpen W) (hx : x ∈ W) :
    S W T =ᶠ[𝓝 (x,t)] S univ T := by
  filter_upwards [continuous_fst.continuousAt (hW.mem_nhds hx)] with p hp
  exact ⟨fun h ↦ ⟨mem_univ _,h.2⟩,fun h ↦ ⟨hp,h.2⟩⟩

theorem Mixed.localBound {f : P → ℝ³ → ℝ → ℝ} {B : ℝ} {k q : ℕ} (hW : IsOpen W)
    (h : Mixed k q (S W T) V (fun z ↦ f z.2 z.1.1 z.1.2) B)
    {p : P} (hp : p ∈ V) {j : ℕ} (hj : j ≤ q) (v : Fin j → P) (hv : ∀ i, ‖v i‖ ≤ 1)
    {i : ℕ} (hi : i ≤ k) {x : ℝ³} (hx : x ∈ W) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖iteratedFDerivWithin ℝ i (uncurry (paramJet V f j v p)) (S univ T) (x,t)‖ ≤ B := by
  rw [← iteratedFDerivWithin_congr_set (local_slab_nhds (T := T) (t := t) hW hx)]
  exact (h.bound j hj p hp v hv).bound i hi (x,t) ⟨hx,ht⟩

theorem Mixed.restrict {f : Q × P → E} {B : ℝ} {k q : ℕ} (hW : IsOpen W)
    (h : Mixed k q (S univ T) V f B) : Mixed k q (S W T) V f B := by
  refine ⟨h.smooth.mono (fun _ hz ↦ ⟨⟨mem_univ _,hz.1.2⟩,hz.2⟩),fun j hj p hp v hv ↦ ?_⟩
  have H := h.bound j hj p hp v hv
  refine ⟨H.nonneg,H.smooth.mono (fun _ hz ↦ ⟨mem_univ _,hz.2⟩),fun i hi z hz ↦ ?_⟩
  rw [iteratedFDerivWithin_congr_set (local_slab_nhds (t := z.2) hW hz.1)]
  exact H.bound i hi z ⟨mem_univ _,hz.2⟩

theorem mixedCutoff {f : P → ℝ³ → ℝ → ℝ} {B : ℝ} {k q : ℕ}
    (hV : IsOpen V) (hT : 0 < T) (hf : IsSmoothSlabFamily V T f)
    (hb : OnJets V q f (HasSlabBound T k B)) :
    Mixed k q (S univ T) V (fun z ↦ f z.2 z.1.1 z.1.2) B := by
  refine ⟨fieldSmooth hf,fun j hj p hp v hv ↦ ?_⟩
  have H := hb j hj p hp v hv
  exact ⟨H.1,(hf.paramJet hV.uniqueDiffOn hT j v).slice hp,fun i hi x hx ↦ H.2 i hi x.1 x.2 hx.2⟩

omit [NormedSpace ℝ P] in
theorem slab_interior (hW : IsOpen W) (hV : IsOpen V) (hT : 0 < T) :
    S W T ×ˢ V ⊆ closure (interior (S W T ×ˢ V)) := by
  change (W ×ˢ Icc 0 T) ×ˢ V ⊆ closure (interior ((W ×ˢ Icc 0 T) ×ˢ V))
  rw [interior_prod_eq,interior_prod_eq,hW.interior_eq,hV.interior_eq,closure_prod_eq,closure_prod_eq,
    closure_interior_Icc hT.ne'.symm]
  exact fun _ h ↦ ⟨⟨subset_closure h.1.1,h.1.2⟩,subset_closure h.2⟩

omit [NormedSpace ℝ P] in
theorem parameter_interior (hV : IsOpen V) (hT : 0 < T) :
    K T V ⊆ closure (interior (K T V)) := by
  change Icc 0 T ×ˢ V ⊆ closure (interior (Icc 0 T ×ˢ V))
  rw [interior_prod_eq,hV.interior_eq,closure_prod_eq,closure_interior_Icc hT.ne'.symm]
  exact fun _ h ↦ ⟨h.1,subset_closure h.2⟩

theorem rate_direction {f : P → ℝ³ → ℝ → ℝ}
    (hW : IsOpen W) (hV : IsOpen V) (hT : 0 < T)
    (hf : ContDiffOn ℝ ∞ (fun z : Q × P ↦ f z.2 z.1.1 z.1.2) (S W T ×ˢ V)) :
    EqOn (fun z : Q × P ↦ slabRate T (f z.2) z.1.1 z.1.2)
      (directionWithin (S W T ×ˢ V) ((0,1),0) (fun z ↦ f z.2 z.1.1 z.1.2)) (S W T ×ˢ V) := by
  intro z hz
  have hS := hW.uniqueDiffOn.prod (uniqueDiffOn_Icc hT)
  have hfs : ContDiffOn ℝ ∞ (uncurry (f z.2)) (S W T) :=
    hf.comp (freezeRight (H := Q) z.2).contDiff.contDiffOn (fun _ h ↦ ⟨h,hz.2⟩)
  exact (time_slice_open hT hW hfs hz.1.1 hz.1.2).trans
    (baseDirection_slice hS hV.uniqueDiffOn hf hz.1 hz.2 (0,1)).symm

theorem spatial_direction {f : P → ℝ³ → ℝ → ℝ}
    (hW : IsOpen W) (hV : IsOpen V) (hT : 0 < T)
    (hf : ContDiffOn ℝ ∞ (fun z : Q × P ↦ f z.2 z.1.1 z.1.2) (S W T ×ˢ V)) (i : Fin 3) :
    EqOn (fun z : Q × P ↦ slabDeriv (f z.2) i z.1.1 z.1.2)
      (directionWithin (S W T ×ˢ V) ((EuclideanSpace.single i 1,0),0) (fun z ↦ f z.2 z.1.1 z.1.2))
      (S W T ×ˢ V) := by
  intro z hz
  have hS := hW.uniqueDiffOn.prod (uniqueDiffOn_Icc hT)
  have hfs : ContDiffOn ℝ ∞ (uncurry (f z.2)) (S W T) :=
    hf.comp (freezeRight (H := Q) z.2).contDiff.contDiffOn (fun _ h ↦ ⟨h,hz.2⟩)
  exact (space_slice hT hW hfs hz.1.1 hz.1.2 _).trans
    (baseDirection_slice hS hV.uniqueDiffOn hf hz.1 hz.2 (EuclideanSpace.single i 1,0)).symm

theorem Mixed.rate {f : P → ℝ³ → ℝ → ℝ} {k q : ℕ} {B : ℝ}
    (hW : IsOpen W) (hV : IsOpen V) (hT : 0 < T)
    (hf : Mixed (k+1) q (S W T) V (fun z ↦ f z.2 z.1.1 z.1.2) B) :
    Mixed k q (S W T) V (fun z ↦ slabRate T (f z.2) z.1.1 z.1.2) B := by
  have H := hf.baseDir (hW.uniqueDiffOn.prod (uniqueDiffOn_Icc hT)) hV.uniqueDiffOn
    (slab_interior hW hV hT) (0,1)
  have h : ‖((0,1):Q)‖ = 1 := by simp [Prod.norm_def]
  rw [h,one_mul] at H
  exact H.congr (rate_direction hW hV hT hf.smooth)

theorem Mixed.spatial {f : P → ℝ³ → ℝ → ℝ} {k q : ℕ} {B : ℝ}
    (hW : IsOpen W) (hV : IsOpen V) (hT : 0 < T)
    (hf : Mixed (k+1) q (S W T) V (fun z ↦ f z.2 z.1.1 z.1.2) B) (i : Fin 3) :
    Mixed k q (S W T) V (fun z ↦ slabDeriv (f z.2) i z.1.1 z.1.2) B := by
  have H := hf.baseDir (hW.uniqueDiffOn.prod (uniqueDiffOn_Icc hT)) hV.uniqueDiffOn
    (slab_interior hW hV hT) (EuclideanSpace.single i 1,0)
  have h : ‖((EuclideanSpace.single i 1,0):Q)‖ = 1 := by
    simp [Prod.norm_def,EuclideanSpace.orthonormal_single.1 i]
  rw [h,one_mul] at H
  exact H.congr (spatial_direction hW hV hT hf.smooth i)

theorem direction_regroup {f : ℝ³ × ℝ × P → E} (hW : IsOpen W) (hV : IsOpen V) (hT : 0 < T)
    (hf : ContDiffOn ℝ ∞ f (W ×ˢ K T V)) (d : Q × P) :
    EqOn (directionWithin (S W T ×ˢ V) d (f ∘ regroup))
      ((directionWithin (W ×ˢ K T V) (regroup d) f) ∘ regroup) (S W T ×ˢ V) := by
  intro z hz
  have ht := uniqueDiffOn_Icc hT
  have hs := (hW.uniqueDiffOn.prod ht).prod hV.uniqueDiffOn
  have hmap : MapsTo regroup (S W T ×ˢ V) (W ×ˢ K T V) := fun _ h ↦ ⟨h.1.1,h.1.2,h.2⟩
  have hd := (hf.differentiableOn (by simp) _ (hmap hz)).hasFDerivWithinAt
  have H := (hd.comp z (regroup (P := P)).hasFDerivAt.hasFDerivWithinAt hmap).fderivWithin (hs z hz)
  exact DFunLike.congr_fun H d

theorem toMixedRate {f : ℝ³ × ℝ × P → ℝ} {k q : ℕ} {D : ℝ}
    (hW : IsOpen W) (hV : IsOpen V) (hT : 0 < T) (hD : 0 ≤ D)
    (hf : ContDiffOn ℝ ∞ f (W ×ˢ K T V))
    (h : FarPhase.Bounds (k+q) (W ×ˢ K T V)
      (directionWithin (W ×ˢ K T V) (0,1,0) f) (fun _ ↦ D)) :
    Mixed k q (S W T) V (fun z ↦ slabRate T (fun x t ↦ f (x,t,z.2)) z.1.1 z.1.2) D := by
  have hs : ContDiffOn ℝ ∞ (fun z : Q × P ↦ f (z.1.1,z.1.2,z.2)) (S W T ×ˢ V) :=
    hf.comp (regroup (P := P)).contDiff.contDiffOn (fun _ hz ↦ ⟨hz.1.1,hz.1.2,hz.2⟩)
  exact (Bounds.toMixed hW hV hT hD h).congr
    ((rate_direction (f := fun p x t ↦ f (x,t,p)) hW hV hT hs).trans (direction_regroup hW hV hT hf ((0,1),0)))

theorem toMixedSpatial {f : ℝ³ × ℝ × P → ℝ} {k q : ℕ} {B : ℝ}
    (hW : IsOpen W) (hV : IsOpen V) (hT : 0 < T) (hB : 0 ≤ B)
    (hf : ContDiffOn ℝ ∞ f (W ×ˢ K T V)) (i : Fin 3)
    (h : FarPhase.Bounds (k+q) (W ×ˢ K T V)
      (directionWithin (W ×ˢ K T V) (EuclideanSpace.single i 1,0,0) f) (fun _ ↦ B)) :
    Mixed k q (S W T) V (fun z ↦ slabDeriv (fun x t ↦ f (x,t,z.2)) i z.1.1 z.1.2) B := by
  have hs : ContDiffOn ℝ ∞ (fun z : Q × P ↦ f (z.1.1,z.1.2,z.2)) (S W T ×ˢ V) :=
    hf.comp (regroup (P := P)).contDiff.contDiffOn (fun _ hz ↦ ⟨hz.1.1,hz.1.2,hz.2⟩)
  exact (Bounds.toMixed hW hV hT hB h).congr
    ((spatial_direction (f := fun p x t ↦ f (x,t,p)) hW hV hT hs i).trans
      (direction_regroup hW hV hT hf ((EuclideanSpace.single i 1,0),0)))

theorem Mixed.mulRate {f g : P → ℝ³ → ℝ → ℝ} {k q : ℕ} {B D B' D' : ℝ}
    (hW : IsOpen W) (hV : IsOpen V) (hT : 0 < T)
    (hf : Mixed k q (S W T) V (fun z ↦ f z.2 z.1.1 z.1.2) B)
    (hg : Mixed k q (S W T) V (fun z ↦ g z.2 z.1.1 z.1.2) D)
    (hfr : Mixed k q (S W T) V (fun z ↦ slabRate T (f z.2) z.1.1 z.1.2) B')
    (hgr : Mixed k q (S W T) V (fun z ↦ slabRate T (g z.2) z.1.1 z.1.2) D') :
    let L := ContinuousLinearMap.mul ℝ ℝ
    Mixed k q (S W T) V (fun z ↦ slabRate T (fun x t ↦ f z.2 x t * g z.2 x t) z.1.1 z.1.2)
      (‖L‖*(2:ℝ)^(k+q)*B'*D + ‖L‖*(2:ℝ)^(k+q)*B*D') := by
  intro L
  have hs := hW.uniqueDiffOn.prod (uniqueDiffOn_Icc hT)
  have hv : UniqueDiffOn ℝ V := hV.uniqueDiffOn
  refine ((hfr.bilinear L hs hv hg).add hs hv (hf.bilinear L hs hv hgr)).congr (fun z hz ↦ ?_)
  have hF := rate_direction (f := fun p x t ↦ f p x t * g p x t) hW hV hT (hf.smooth.mul hg.smooth) hz
  have heF : slabRate T (f z.2) z.1.1 z.1.2 =
      directionWithin (S W T ×ˢ V) ((0,1),0) (fun z ↦ f z.2 z.1.1 z.1.2) z :=
    rate_direction (f := f) hW hV hT hf.smooth hz
  have heG : slabRate T (g z.2) z.1.1 z.1.2 =
      directionWithin (S W T ×ˢ V) ((0,1),0) (fun z ↦ g z.2 z.1.1 z.1.2) z :=
    rate_direction (f := g) hW hV hT hg.smooth hz
  exact hF.trans ((direction_bilinear L (hs.prod hv) hf.smooth hg.smooth hz ((0,1),0)).trans
    (congrArg₂ (fun a b ↦ L a (g z.2 z.1.1 z.1.2) + L (f z.2 z.1.1 z.1.2) b) heF.symm heG.symm))

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
theorem rate_congr_on {f g : P → ℝ³ → ℝ → ℝ}
    (hf : EqOn (fun z : Q × P ↦ f z.2 z.1.1 z.1.2) (fun z ↦ g z.2 z.1.1 z.1.2) (S W T ×ˢ V)) :
    EqOn (fun z : Q × P ↦ slabRate T (f z.2) z.1.1 z.1.2)
      (fun z ↦ slabRate T (g z.2) z.1.1 z.1.2) (S W T ×ˢ V) := by
  intro z hz
  exact time_jet_congr (fun t ht ↦ hf (x := ((z.1.1,t),z.2)) ⟨⟨hz.1.1,ht⟩,hz.2⟩) hz.1.2

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
theorem spatial_congr_on {f g : P → ℝ³ → ℝ → ℝ} (hW : IsOpen W)
    (hf : EqOn (fun z : Q × P ↦ f z.2 z.1.1 z.1.2) (fun z ↦ g z.2 z.1.1 z.1.2) (S W T ×ˢ V)) (i : Fin 3) :
    EqOn (fun z : Q × P ↦ slabDeriv (f z.2) i z.1.1 z.1.2)
      (fun z ↦ slabDeriv (g z.2) i z.1.1 z.1.2) (S W T ×ˢ V) := by
  intro z hz
  have he : (fun x ↦ f z.2 x z.1.2) =ᶠ[𝓝 z.1.1] (fun x ↦ g z.2 x z.1.2) := by
    filter_upwards [hW.mem_nhds hz.1.1] with x hx
    exact hf (x := ((x,z.1.2),z.2)) ⟨⟨hx,hz.1.2⟩,hz.2⟩
  exact congrArg (fun D : ℝ³ →L[ℝ] ℝ ↦ D (EuclideanSpace.single i 1)) he.fderiv_eq

theorem smoothOn_of_slab_cover {f : Q × P → E}
    (h : ∀ x : ℝ³, ∃ W : Set ℝ³, IsOpen W ∧ x ∈ W ∧ ContDiffOn ℝ ∞ f (S W T ×ˢ V)) :
    ContDiffOn ℝ ∞ f (S univ T ×ˢ V) := by
  intro z hz
  obtain ⟨W,hW,hx,hf⟩ := h z.1.1
  apply (hf z ⟨⟨hx,hz.1.2⟩,hz.2⟩).congr_set
  filter_upwards [(continuous_fst.comp continuous_fst).continuousAt (hW.mem_nhds hx)] with y hy
  exact ⟨fun h ↦ ⟨⟨mem_univ _,h.1.2⟩,h.2⟩,fun h ↦ ⟨⟨hy,h.1.2⟩,h.2⟩⟩

theorem parameterJet_spatial {f : P → ℝ³ → ℝ → ℝ} (hV : IsOpen V) (hT : 0 < T)
    (hf : IsSmoothSlabFamily V T f) (j : ℕ) (v : Fin j → P) {p : P} (hp : p ∈ V)
    (i : Fin 3) (x : ℝ³) {t : ℝ} (ht : t ∈ Icc 0 T) :
    paramJet V (fun p x t ↦ slabDeriv (f p) i x t) j v p x t =
      slabDeriv (paramJet V f j v p) i x t := by
  let U := S (univ : Set ℝ³) T
  let w : Q := (EuclideanSpace.single i 1,0)
  have hU : UniqueDiffOn ℝ U := uniqueDiffOn_univ.prod (uniqueDiffOn_Icc hT)
  have hP : UniqueDiffOn ℝ V := hV.uniqueDiffOn
  have hx : (x,t) ∈ U := ⟨mem_univ _,ht⟩
  have he := spatial_direction isOpen_univ hV hT (fieldSmooth hf) i
  have H := parameterJet_baseDir_joint hU hP (slab_interior isOpen_univ hV hT) (fieldSmooth hf) w j v
  have hjet := parameterJet_smooth hU hP (fieldSmooth hf) j v
  exact (congrArg (fun D : P [×j]→L[ℝ] ℝ ↦ D v)
    ((show EqOn (fun p ↦ slabDeriv (f p) i x t)
      (fun p ↦ directionWithin (U ×ˢ V) (w,0) (fun z : Q × P ↦ f z.2 z.1.1 z.1.2) ((x,t),p))
      V from fun p' hp' ↦ he (x := ((x,t),p')) ⟨hx,hp'⟩).iteratedFDerivWithin j hp)).trans
    ((H (x := ((x,t),p)) ⟨hx,hp⟩).trans
      (spatial_direction (f := paramJet V f j v) isOpen_univ hV hT hjet i (x := ((x,t),p)) ⟨hx,hp⟩).symm)

end GPFilament.FarPhaseFamily
