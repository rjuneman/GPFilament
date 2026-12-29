/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.FarPhaseFamilyCurve

/-! # Bounds for separate orders of differentiation in two factors -/

@[expose] public noncomputable section

open Set Function ContinuousLinearMap
open scoped ContDiff

namespace GPFilament.FarPhaseFamily

open PhaseKernel FarPhase

variable {X P E F G : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {S : Set X} {V : Set P} {f : X × P → E} {g : X × P → F}

def parameterJet (V : Set P) (f : X × P → E) (j : ℕ) (v : Fin j → P) (x : X) (p : P) : E :=
  iteratedFDerivWithin ℝ j (fun q ↦ f (x,q)) V p v

structure Mixed (k q : ℕ) (S : Set X) (V : Set P) (f : X × P → E) (B : ℝ) : Prop where
  smooth : ContDiffOn ℝ ∞ f (S ×ˢ V)
  bound : ∀ j ≤ q, ∀ p ∈ V, ∀ v : Fin j → P, (∀ i, ‖v i‖ ≤ 1) →
    JetBound k S (fun x ↦ parameterJet V f j v x p) B

theorem parameterJet_joint (hS : UniqueDiffOn ℝ S) (hV : UniqueDiffOn ℝ V)
    (hf : ContDiffOn ℝ ∞ f (S ×ˢ V)) {x : X} (hx : x ∈ S) {p : P} (hp : p ∈ V)
    (j : ℕ) (v : Fin j → P) :
    parameterJet V f j v x p =
      iteratedFDerivWithin ℝ j f (S ×ˢ V) (x,p) (fun i ↦ (0,v i)) := by
  let A := freezeLeft (J := P) x
  have H := affine_iterated A (hS.prod hV) hV (fun q hq ↦ ⟨hx,hq⟩) hp
    (hf.of_le (by simp : (j : ℕ∞ω) ≤ ∞))
  exact congrArg (fun D : P [×j]→L[ℝ] E ↦ D v) H

theorem parameterJet_smooth (hS : UniqueDiffOn ℝ S) (hV : UniqueDiffOn ℝ V)
    (hf : ContDiffOn ℝ ∞ f (S ×ˢ V)) (j : ℕ) (v : Fin j → P) :
    ContDiffOn ℝ ∞ (fun z : X × P ↦ parameterJet V f j v z.1 z.2) (S ×ˢ V) :=
  ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin j ↦ X × P) E (fun i ↦ (0,v i))).contDiff.comp_contDiffOn
    (iterated_smooth (hS.prod hV) hf j)).congr (fun _ hz ↦ parameterJet_joint hS hV hf hz.1 hz.2 j v)

theorem Mixed.ofJoint {k q : ℕ} {B : ℝ} (hS : UniqueDiffOn ℝ S) (hV : UniqueDiffOn ℝ V)
    (hf : JetBound (k+q) (S ×ˢ V) f B) : Mixed k q S V f B := by
  refine ⟨hf.smooth,fun j hj p hp v hv ↦ ?_⟩
  let U := S ×ˢ V
  let D := iteratedFDerivWithin ℝ j f U
  let A := freezeRight (H := X) p
  let w (i : Fin j) : X × P := (0,v i)
  let L : ((X × P) [×j]→L[ℝ] E) →L[ℝ] E := ContinuousMultilinearMap.apply ℝ _ E w
  have hU := hS.prod hV
  have hA : MapsTo A S U := fun _ hx ↦ ⟨hx,hp⟩
  have hAn : ‖A.contLinear‖ ≤ 1 := norm_inl_le_one ℝ X P
  have hLn : ‖L‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun B ↦ ?_
    have hw : ∀ i, ‖w i‖ ≤ 1 := fun i ↦ by simpa [w,Prod.norm_def] using hv i
    exact (B.le_opNorm w).trans (by
      rw [one_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _) (fun i _ ↦ hw i)))
  have he : EqOn (fun x ↦ parameterJet V f j v x p) (L ∘ D ∘ A) S :=
    fun x hx ↦ parameterJet_joint hS hV hf.smooth hx hp j v
  have hd := iterated_smooth hU hf.smooth j
  have hda := hd.comp A.contDiff.contDiffOn hA
  refine ⟨hf.nonneg,(L.contDiff.comp_contDiffOn hda).congr he,fun i hi x hx ↦ ?_⟩
  rw [he.iteratedFDerivWithin i hx]
  calc
    _ ≤ ‖iteratedFDerivWithin ℝ i (D ∘ A) S x‖ :=
      (L.norm_iteratedFDerivWithin_comp_left (hda x hx) hS hx (by simp : (i : ℕ∞ω) ≤ ∞)).trans
        (mul_le_of_le_one_left (norm_nonneg _) hLn)
    _ ≤ ‖iteratedFDerivWithin ℝ i D U (x,p)‖ :=
      (affine_iterated_bound A hU hS hA hx (hd.of_le (by simp))).trans
        (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hAn))
    _ = _ := norm_iterated_iterated hU ⟨hx,hp⟩ hf.smooth i j
    _ ≤ _ := hf.bound (j+i) (by omega) _ ⟨hx,hp⟩

theorem Mixed.congr {k q : ℕ} {B : ℝ} (h : Mixed k q S V f B) {f' : X × P → E}
    (he : EqOn f' f (S ×ˢ V)) : Mixed k q S V f' B :=
  ⟨h.smooth.congr he,fun j hj p hp v hv ↦ (h.bound j hj p hp v hv).congr (fun x hx ↦
    congrArg (fun D : P [×j]→L[ℝ] E ↦ D v)
      ((show EqOn (fun p ↦ f' (x,p)) (fun p ↦ f (x,p)) V from fun _ hp ↦ he ⟨hx,hp⟩).iteratedFDerivWithin j hp))⟩

theorem Mixed.mono {k k' q q' : ℕ} {B B' : ℝ} (h : Mixed k q S V f B)
    (hk : k' ≤ k) (hq : q' ≤ q) (hB : B ≤ B') : Mixed k' q' S V f B' :=
  ⟨h.smooth,fun j hj p hp v hv ↦ ((h.bound j (hj.trans hq) p hp v hv).of_le_order hk).mono hB⟩

theorem Mixed.add {k q : ℕ} {B D : ℝ} {g : X × P → E} (hS : UniqueDiffOn ℝ S)
    (hV : UniqueDiffOn ℝ V) (hf : Mixed k q S V f B) (hg : Mixed k q S V g D) :
    Mixed k q S V (fun z ↦ f z + g z) (B+D) := by
  refine ⟨hf.smooth.add hg.smooth,fun j hj p hp v hv ↦
    ((hf.bound j hj p hp v hv).add (hg.bound j hj p hp v hv) hS).congr (fun x hx ↦ ?_)⟩
  have hfs := (hf.smooth.comp (freezeLeft (J := P) x).contDiff.contDiffOn
    (show MapsTo (freezeLeft x) V (S ×ˢ V) from fun _ hz ↦ ⟨hx,hz⟩)) p hp
  have hgs := (hg.smooth.comp (freezeLeft (J := P) x).contDiff.contDiffOn
    (show MapsTo (freezeLeft x) V (S ×ˢ V) from fun _ hz ↦ ⟨hx,hz⟩)) p hp
  exact congrArg (fun D : P [×j]→L[ℝ] E ↦ D v)
    (fun_iteratedFDerivWithin_add_apply (hfs.of_le (by simp)) (hgs.of_le (by simp)) hV hp)

private theorem paramDirection_slice (hS : UniqueDiffOn ℝ S) (hV : UniqueDiffOn ℝ V)
    (hf : ContDiffOn ℝ ∞ f (S ×ˢ V)) {x : X} (hx : x ∈ S) {p : P} (hp : p ∈ V) (u : P) :
    directionWithin (S ×ˢ V) (0,u) f (x,p) = fderivWithin ℝ (fun q ↦ f (x,q)) V p u := by
  let A := freezeLeft (J := P) x
  have H := affine_iterated (f := f) (n := 1) A (hS.prod hV) hV
    (fun q hq ↦ ⟨hx,hq⟩) hp (hf.of_le (by simp))
  have he := congrArg (fun D : P [×1]→L[ℝ] E ↦ D (fun _ ↦ u)) H
  rw [ContinuousMultilinearMap.compContinuousLinearMap_apply,iteratedFDerivWithin_one_apply (hV p hp)] at he
  change _ = iteratedFDerivWithin ℝ 1 f (S ×ˢ V) (x,p) (fun _ ↦ (0,u)) at he
  rw [iteratedFDerivWithin_one_apply ((hS.prod hV) (x,p) ⟨hx,hp⟩)] at he
  exact he.symm

private theorem parameterJet_snoc (hS : UniqueDiffOn ℝ S) (hV : UniqueDiffOn ℝ V)
    (hf : ContDiffOn ℝ ∞ f (S ×ˢ V)) {x : X} (hx : x ∈ S) {p : P} (hp : p ∈ V)
    (j : ℕ) (v : Fin (j+1) → P) :
    parameterJet V (directionWithin (S ×ˢ V) (0,v (Fin.last j)) f) j (Fin.init v) x p =
      parameterJet V f (j+1) v x p := by
  let L := ContinuousLinearMap.apply ℝ E (v (Fin.last j))
  let a (q : P) := f (x,q)
  have he : EqOn (fun q ↦ directionWithin (S ×ˢ V) (0,v (Fin.last j)) f (x,q))
      (L ∘ fderivWithin ℝ a V) V := fun q hq ↦ paramDirection_slice hS hV hf hx hq _
  have ha : ContDiffOn ℝ ∞ a V := hf.comp (freezeLeft (J := P) x).contDiff.contDiffOn
    (fun _ hz ↦ ⟨hx,hz⟩)
  have hd := ha.fderivWithin hV (by simp : (∞:ℕ∞ω)+1 ≤ ∞)
  unfold parameterJet
  rw [he.iteratedFDerivWithin j hp,L.iteratedFDerivWithin_comp_left (hd p hp) hV hp (by simp)]
  rw [iteratedFDerivWithin_succ_apply_right hV hp]
  rfl

private theorem direction_smooth (hS : UniqueDiffOn ℝ S) (hV : UniqueDiffOn ℝ V)
    (hf : ContDiffOn ℝ ∞ f (S ×ˢ V)) (w : X × P) :
    ContDiffOn ℝ ∞ (directionWithin (S ×ˢ V) w f) (S ×ˢ V) :=
  (hf.fderivWithin (hS.prod hV) (by simp : (∞:ℕ∞ω)+1 ≤ ∞)).clm_apply contDiffOn_const

private theorem Mixed.paramDir {k q : ℕ} {B : ℝ} (hS : UniqueDiffOn ℝ S)
    (hV : UniqueDiffOn ℝ V) (hf : Mixed k (q+1) S V f B) (v : P) (hv : ‖v‖ ≤ 1) :
    Mixed k q S V (directionWithin (S ×ˢ V) (0,v) f) B := by
  refine ⟨direction_smooth hS hV hf.smooth _,fun j hj p hp w hw ↦ ?_⟩
  have hn : ∀ i, ‖Fin.snoc (α := fun _ ↦ P) w v i‖ ≤ 1 := by
    intro i
    refine Fin.lastCases ?_ (fun i ↦ ?_) i
    · simpa using hv
    · simpa using hw i
  refine (hf.bound (j+1) (by omega) p hp (Fin.snoc (α := fun _ ↦ P) w v) hn).congr (fun x hx ↦ ?_)
  simpa only [Fin.snoc_last,Fin.init_snoc] using parameterJet_snoc hS hV hf.smooth hx hp j (Fin.snoc (α := fun _ ↦ P) w v)

theorem Mixed.bilinear {k q : ℕ} {B D : ℝ} (L : E →L[ℝ] F →L[ℝ] G)
    (hS : UniqueDiffOn ℝ S) (hV : UniqueDiffOn ℝ V)
    (hf : Mixed k q S V f B) (hg : Mixed k q S V g D) :
    Mixed k q S V (fun z ↦ L (f z) (g z)) (‖L‖*(2:ℝ)^(k+q)*B*D) := by
  induction q generalizing f g with
  | zero =>
    refine ⟨(L.contDiff.comp_contDiffOn hf.smooth).clm_apply hg.smooth,fun j hj p hp v hv ↦ ?_⟩
    have e : j = 0 := by omega
    subst j
    simpa only [parameterJet,iteratedFDerivWithin_zero_apply,Nat.add_zero] using
      (hf.bound 0 le_rfl p hp v hv).bilinear L (hg.bound 0 le_rfl p hp v hv) hS
  | succ q ih =>
    let F₀ := fun z ↦ L (f z) (g z)
    have hF : ContDiffOn ℝ ∞ F₀ (S ×ˢ V) := (L.contDiff.comp_contDiffOn hf.smooth).clm_apply hg.smooth
    have hf' := hf.mono le_rfl (Nat.le_succ q) le_rfl
    have hg' := hg.mono le_rfl (Nat.le_succ q) le_rfl
    have prev := ih hf' hg'
    refine ⟨hF,fun j hj p hp v hv ↦ ?_⟩
    by_cases hjq : j ≤ q
    · refine (prev.bound j hjq p hp v hv).mono ?_
      have hB := ((hf.bound 0 (Nat.zero_le _) p hp Fin.elim0 (fun i ↦ i.elim0))).nonneg
      have hD := ((hg.bound 0 (Nat.zero_le _) p hp Fin.elim0 (fun i ↦ i.elim0))).nonneg
      apply mul_le_mul_of_nonneg_right _ hD
      apply mul_le_mul_of_nonneg_right _ hB
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (by omega)) (norm_nonneg L)
    · obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
      have hl : l ≤ q := by omega
      let w : P := v (Fin.last l)
      have hDf := hf.paramDir hS hV w (hv _)
      have hDg := hg.paramDir hS hV w (hv _)
      have H := (ih hDf hg').add hS hV (ih hf' hDg)
      have he : EqOn (directionWithin (S ×ˢ V) (0,w) F₀)
          (fun z ↦ L (directionWithin (S ×ˢ V) (0,w) f z) (g z) +
            L (f z) (directionWithin (S ×ˢ V) (0,w) g z)) (S ×ˢ V) :=
        fun z hz ↦ direction_bilinear L (hS.prod hV) hf.smooth hg.smooth hz _
      have H' := ((H.congr he).bound l hl p hp (Fin.init v) (fun i ↦ hv i.castSucc)).congr
        (fun x hx ↦ (parameterJet_snoc hS hV hF hx hp l v).symm)
      exact H'.mono (by rw [Nat.add_succ,pow_succ]; ring_nf; rfl)


theorem baseDirection_slice (hS : UniqueDiffOn ℝ S) (hV : UniqueDiffOn ℝ V)
    (hf : ContDiffOn ℝ ∞ f (S ×ˢ V)) {x : X} (hx : x ∈ S) {p : P} (hp : p ∈ V) (w : X) :
    directionWithin (S ×ˢ V) (w,0) f (x,p) = directionWithin S w (fun x ↦ f (x,p)) x := by
  let A := freezeRight (H := X) p
  have H := affine_iterated (f := f) (n := 1) A (hS.prod hV) hS
    (fun q hq ↦ ⟨hq,hp⟩) hx (hf.of_le (by simp))
  have he := congrArg (fun D : X [×1]→L[ℝ] E ↦ D (fun _ ↦ w)) H
  rw [ContinuousMultilinearMap.compContinuousLinearMap_apply,iteratedFDerivWithin_one_apply (hS x hx)] at he
  change _ = iteratedFDerivWithin ℝ 1 f (S ×ˢ V) (x,p) (fun _ ↦ (w,0)) at he
  rw [iteratedFDerivWithin_one_apply ((hS.prod hV) (x,p) ⟨hx,hp⟩)] at he
  exact he.symm

theorem parameterJet_baseDir_joint (hS : UniqueDiffOn ℝ S) (hV : UniqueDiffOn ℝ V)
    (hI : S ×ˢ V ⊆ closure (interior (S ×ˢ V))) (hf : ContDiffOn ℝ ∞ f (S ×ˢ V))
    (w : X) (j : ℕ) (v : Fin j → P) :
    EqOn (fun z : X × P ↦ parameterJet V (directionWithin (S ×ˢ V) (w,0) f) j v z.1 z.2)
      (directionWithin (S ×ˢ V) (w,0) (fun z ↦ parameterJet V f j v z.1 z.2)) (S ×ˢ V) := by
  let U := S ×ˢ V
  let b : X × P := (w,0)
  induction j generalizing f with
  | zero =>
    intro z hz
    rfl
  | succ j ih =>
    let a : X × P := (0,v (Fin.last j))
    have hb := direction_smooth hS hV hf b
    have ha := direction_smooth hS hV hf a
    have he : EqOn (directionWithin U a (directionWithin U b f))
        (directionWithin U b (directionWithin U a f)) U :=
      fun z hz ↦ direction_commute (hS.prod hV) hf hz (hI hz) a b
    have he' : EqOn (fun z : X × P ↦ parameterJet V f (j+1) v z.1 z.2)
        (fun z ↦ parameterJet V (directionWithin U a f) j (Fin.init v) z.1 z.2) U :=
      fun z hz ↦ (parameterJet_snoc hS hV hf hz.1 hz.2 j v).symm
    intro z hz
    change parameterJet V (directionWithin U b f) (j+1) v z.1 z.2 = _
    rw [← parameterJet_snoc hS hV hb hz.1 hz.2 j v]
    change parameterJet V (directionWithin U a (directionWithin U b f)) j (Fin.init v) z.1 z.2 = _
    have hj : parameterJet V (directionWithin U a (directionWithin U b f)) j (Fin.init v) z.1 z.2 =
        parameterJet V (directionWithin U b (directionWithin U a f)) j (Fin.init v) z.1 z.2 :=
      congrArg (fun D : P [×j]→L[ℝ] E ↦ D (Fin.init v))
        ((show EqOn (fun p ↦ directionWithin U a (directionWithin U b f) (z.1,p))
          (fun p ↦ directionWithin U b (directionWithin U a f) (z.1,p)) V from
          fun _ hp ↦ he ⟨hz.1,hp⟩).iteratedFDerivWithin j hz.2)
    refine hj.trans ((ih ha (Fin.init v) hz).trans ?_)
    exact congrArg (fun D : (X × P) →L[ℝ] E ↦ D b) (fderivWithin_congr he' (he' hz)).symm

theorem Mixed.baseDir {k q : ℕ} {B : ℝ} (hS : UniqueDiffOn ℝ S) (hV : UniqueDiffOn ℝ V)
    (hI : S ×ˢ V ⊆ closure (interior (S ×ˢ V))) (hf : Mixed (k+1) q S V f B) (w : X) :
    Mixed k q S V (directionWithin (S ×ˢ V) (w,0) f) (‖w‖*B) := by
  refine ⟨direction_smooth hS hV hf.smooth _,fun j hj p hp v hv ↦ ?_⟩
  have H := hf.bound j hj p hp v hv
  have HD := (Bounds.ofJetBound H).dir hS w
  refine (show JetBound k S (directionWithin S w (fun x ↦ parameterJet V f j v x p)) (‖w‖*B)
    from ⟨mul_nonneg (norm_nonneg _) H.nonneg,HD.smooth,HD.bound⟩).congr (fun x hx ↦ ?_)
  exact (parameterJet_baseDir_joint hS hV hI hf.smooth w j v ⟨hx,hp⟩).trans
    (baseDirection_slice hS hV (parameterJet_smooth hS hV hf.smooth j v) hx hp w)

end GPFilament.FarPhaseFamily
