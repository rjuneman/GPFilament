/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.FarSourceFamilyAnalytic
import GPFilament.Approximation.FarSourceSplit

/-! # The budgets and pointwise terms of a far-source family -/

@[expose] public noncomputable section

open Set Function MeasureTheory Real
open scoped ContDiff Laplacian InnerProductSpace

namespace GPFilament.FarSourceFamily

open FarSource (Field Smooth dx rate Weighted Bounded Cubic Square weighted_of_slab weighted_of_cubic
  square_of_sobolev quadraticWeight quadratic_pos quadratic_le_one quadratic_integrable cubic_integrable)

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

structure Input (P : Type) [NormedAddCommGroup P] [NormedSpace ℝ P] (m q : ℕ) where
  (ε T G A B β₀ : ℝ)
  U : Set P
  openU : IsOpen U
  nonemptyU : U.Nonempty
  convexU : Convex ℝ U
  V : P → ℝ³ → ℝ → ℝ³
  (α β a b Φ D R : P → Field)
  ep : 0 < ε
  e₁ : ε ≤ 1
  tp : 0 < T
  g₁ : 1 ≤ G
  eg : ε*G ≤ 1
  an : 0 ≤ A
  ae : A ≤ ε
  be : B ≤ ε^2*G
  ba : B ≤ A*G
  βe : β₀ ≤ ε^2*G
  βb : β₀*B ≤ ε^3*A*G
  sv : ∀ j, IsSmoothSlabFamily U T (fun p x t ↦ V p x t j)
  sf : ∀ f ∈ ({α, β, a, b, Φ, R} : Set (P → Field)), IsSmoothSlabFamily U T f
  vj : ∀ j, OnJets U q (fun p x t ↦ V p x t j) (HasCubicDecay T (m+4) G)
  αj : OnJets U q α (fun f ↦ ∀ j, HasSlabBound T (m+4) (ε*G) (dx j f))
  βj : OnJets U q β (HasSlabBound T (m+4) β₀)
  aj : OnJets U q a (fun f ↦ (∀ j, HasSlabBound T (m+4) A (dx j f) ∧ HasSobolevBound T (m+4) A (dx j f)) ∧
    HasSlabBound T (m+4) A (rate T f) ∧ HasSobolevBound T (m+4) A (rate T f))
  bj : OnJets U q b (fun f ↦ HasSlabBound T (m+4) B f ∧ HasSobolevBound T (m+4) B f ∧
    HasSlabBound T (m+4) (ε*A*G) (rate T f) ∧ HasSobolevBound T (m+4) (ε*A*G) (rate T f))
  Φj : OnJets U q Φ (fun f ↦ (∀ j, HasCubicDecay T (m+4) (A*G) (dx j f)) ∧
    ∀ k ≤ m+4, ∀ x t, t ∈ Icc 0 T → FarSource.jet T (rate T f) k x t ≤ ε*A*G*quadraticWeight x)
  Φtt : ∀ p ∈ U, ∀ x t, t ∈ Icc 0 T → rate T (rate T (Φ p)) x t = D p x t + R p x t
  Rj : OnJets U q R (HasCubicDecay T m (ε*A*G))

variable {m q : ℕ}
local notation "I" => Input P m q

instance : Domain I P where
  set := Input.U
  isOpen := Input.openU
  nonempty := Input.nonemptyU
  order := q

theorem onJets_value {U : Set P} {f : P → Field} {Q : Field → Prop} (h : OnJets U q f Q)
    {p : P} (hp : p ∈ U) : Q (f p) := by
  let v : Fin 0 → P := Fin.elim0
  have hh := h 0 (Nat.zero_le _) p hp v (fun j ↦ Fin.elim0 j)
  have he : paramJet U f 0 v p = f p := by
    funext x t
    simp only [paramJet,iteratedFDerivWithin_zero_apply]
  rw [he] at hh
  exact hh

def Input.at (i : I) (p : P) (hp : p ∈ i.U) : FarSource.Input m where
  ε := i.ε
  T := i.T
  G := i.G
  A := i.A
  B := i.B
  β₀ := i.β₀
  V := i.V p
  α := i.α p
  β := i.β p
  a := i.a p
  b := i.b p
  Φ := i.Φ p
  D := i.D p
  R := i.R p
  ep := i.ep
  e₁ := i.e₁
  tp := i.tp
  g₁ := i.g₁
  eg := i.eg
  an := i.an
  ae := i.ae
  be := i.be
  ba := i.ba
  βe := i.βe
  βb := i.βb
  sv := by
    apply contDiffOn_euclidean.mpr
    intro j
    exact (i.sv j).slice hp
  sf := by
    intro f hf
    simp only [mem_insert_iff,mem_singleton_iff] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact (i.sf _ (by simp)).slice hp
  vj j := onJets_value (i.vj j) hp
  αj := onJets_value i.αj hp
  βj := onJets_value i.βj hp
  aj := (onJets_value i.aj hp).1
  atB := (onJets_value i.aj hp).2.1
  atS := (onJets_value i.aj hp).2.2
  bJ := (onJets_value i.bj hp).1
  bS := (onJets_value i.bj hp).2.1
  btB := (onJets_value i.bj hp).2.2.1
  btS := (onJets_value i.bj hp).2.2.2
  Φj := (onJets_value i.Φj hp).1
  Φt := (onJets_value i.Φj hp).2
  Φtt := i.Φtt p hp
  Rj := onJets_value i.Rj hp

abbrev ε (i : I) := i.ε
abbrev A (i : I) := i.A
abbrev B (i : I) := i.B
abbrev G (i : I) := i.G
abbrev β₀ (i : I) := i.β₀
abbrev T (i : I) := i.T

abbrev E (i : I) := i.ε ^ 2*i.A*i.G^2
abbrev Etime (i : I) := i.ε ^ 3*i.A*i.G^2
abbrev Ysize (i : I) := i.ε*i.A*i.G^2
abbrev Final (i : I) := i.ε ^ 2*i.A*i.G^3

abbrev derivs (f : I → P → Field) : VectorFamily I P := fun j i p ↦ dx j (f i p)
abbrev timed (f : I → P → Field) (i : I) : P → Field := fun p ↦ rate i.T (f i p)
abbrev aTime (i : I) := fun p ↦ rate i.T (i.a p)
abbrev bt (i : I) := fun p ↦ rate i.T (i.b p)
abbrev Φt (i : I) := fun p ↦ rate i.T (i.Φ p)

abbrev V (j : Fin 3) (i : I) : P → Field := fun p x t ↦ i.V p x t j
abbrev dα := derivs (Input.α : I → P → Field)
abbrev dβ := derivs (Input.β : I → P → Field)
abbrev da := derivs (Input.a : I → P → Field)
abbrev db := derivs (Input.b : I → P → Field)
abbrev dΦ := derivs (Input.Φ : I → P → Field)
abbrev dat := derivs (aTime : I → P → Field)
abbrev W : VectorFamily I P := fun j ↦ V j + dα j + da j + dΦ j

theorem ep (i : I) : 0 ≤ i.ε := i.ep.le
theorem gp (i : I) : 0 ≤ i.G := zero_le_one.trans i.g₁
theorem bp (i : I) : 0 ≤ i.B := by
  obtain ⟨p,hp⟩ := i.nonemptyU
  exact (onJets_value i.bj hp).1.1
theorem βp (i : I) : 0 ≤ i.β₀ := by
  obtain ⟨p,hp⟩ := i.nonemptyU
  exact (onJets_value i.βj hp).1
theorem b₁ (i : I) : i.B ≤ 1 := i.be.trans ((mul_le_mul_of_nonneg_right
  (show i.ε^2 ≤ i.ε by nlinarith [i.ep.le,i.e₁]) (gp i)).trans i.eg)
theorem β₁ (i : I) : i.β₀ ≤ 1 := i.βe.trans ((mul_le_mul_of_nonneg_right
  (show i.ε^2 ≤ i.ε by nlinarith [i.ep.le,i.e₁]) (gp i)).trans i.eg)
theorem an (i : I) : 0 ≤ i.A := i.an
theorem a₁ (i : I) : i.A ≤ 1 := i.ae.trans i.e₁
theorem g_le_sq (i : I) : i.G ≤ i.G^2 := by
  simpa only [pow_one] using pow_le_pow_right₀ i.g₁ (by norm_num : 1 ≤ 2)

theorem g_le_cube (i : I) : i.G ≤ i.G^3 := by
  simpa only [pow_one] using pow_le_pow_right₀ i.g₁ (by norm_num : 1 ≤ 3)

theorem e3le2 (i : I) : i.ε^3 ≤ i.ε^2 :=
  pow_le_pow_of_le_one (ep i) i.e₁ (by norm_num)

theorem beta_b_E (i : I) : i.β₀*i.B ≤ E i :=
  i.βb.trans (mul_le_mul (mul_le_mul_of_nonneg_right (e3le2 i) i.an) (g_le_sq i)
    (gp i) (mul_nonneg (sq_nonneg _) i.an))

theorem b_squared_E (i : I) : i.B*i.B ≤ E i :=
  (mul_le_mul i.be i.ba (bp i) (by positivity [gp i])).trans_eq (by unfold E; ring)

theorem e2_b_E (i : I) : i.ε^2*i.B ≤ E i := by
  calc
    _ ≤ i.ε^2*(i.A*i.G) := mul_le_mul_of_nonneg_left i.ba (sq_nonneg _)
    _ = i.ε^2*i.A*i.G := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (g_le_sq i) (by positivity [an i])

theorem tp (i : I) : 0 < T i := i.tp
theorem sb (i : I) : IsSmoothSlabFamily i.U i.T i.b := i.sf _ (by simp)
theorem sβ (i : I) : IsSmoothSlabFamily i.U i.T i.β := i.sf _ (by simp)


private theorem weighted_dx_input (i : I) {f : P → Field} (hf : IsSmoothSlabFamily i.U i.T f)
    {A : ℝ} {w : ℝ³ → ℝ} (j : Fin 3)
    (h : OnJets i.U q f (fun F ↦ Weighted i.T (m+4) A w (dx j F))) :
    JetBound i.U i.T q (Weighted i.T (m+4) A w) (fun p ↦ dx j (f p)) :=
  ⟨smooth_slabDeriv hf i.openU.uniqueDiffOn i.tp j,
    fun k hk p hp v hv ↦ (h k hk p hp v hv).congr
      (fun x _ ht ↦ paramJet_slabDeriv hf i.openU i.tp j k v hp x ht)⟩

private theorem square_dx_input (i : I) {f : P → Field} (hf : IsSmoothSlabFamily i.U i.T f)
    {A : ℝ} (j : Fin 3) (h : OnJets i.U q f (fun F ↦ HasSobolevBound i.T (m+4) A (dx j F))) :
    JetBound i.U i.T q (Square i.T (m+4) ((((m+4:ℕ):ℝ)+1)*A)) (fun p ↦ dx j (f p)) := by
  refine ⟨smooth_slabDeriv hf i.openU.uniqueDiffOn i.tp j,?_⟩
  intro k hk p hp v hv
  have hs := (hf.paramJet i.openU.uniqueDiffOn i.tp k v).slice hp
  exact (square_of_sobolev i.tp (FarSource.smooth_dx i.tp hs j) (h k hk p hp v hv)).congr
    (fun x _ ht ↦ paramJet_slabDeriv hf i.openU i.tp j k v hp x ht)

private theorem square_rate_input (i : I) {f : P → Field} (hf : IsSmoothSlabFamily i.U i.T f)
    {A : ℝ} (h : OnJets i.U q f (fun F ↦ HasSobolevBound i.T (m+4) A (rate i.T F))) :
    JetBound i.U i.T q (Square i.T (m+4) ((((m+4:ℕ):ℝ)+1)*A)) (fun p ↦ rate i.T (f p)) := by
  refine ⟨hf.slabRate i.openU.uniqueDiffOn i.tp,?_⟩
  intro k hk p hp v hv
  have hs := (hf.paramJet i.openU.uniqueDiffOn i.tp k v).slice hp
  exact (square_of_sobolev i.tp (FarSource.smooth_rate i.tp hs) (h k hk p hp v hv)).congr
    (fun x _ ht ↦ paramJet_slabRate hf i.openU i.tp k v hp x ht)

theorem ub_β : UB (T : I → ℝ) (m+4) β₀ Input.β :=
  ⟨1,zero_le_one,fun i ↦ ⟨sβ i,fun k hk p hp v hv ↦ by
    rw [one_mul]
    exact weighted_of_slab ((sβ i).paramJet i.openU.uniqueDiffOn i.tp k v |>.slice hp)
      (i.βj k hk p hp v hv)⟩⟩

theorem ub_b : UB (T : I → ℝ) (m+4) B Input.b :=
  ⟨1,zero_le_one,fun i ↦ ⟨sb i,fun k hk p hp v hv ↦ by
    rw [one_mul]
    exact weighted_of_slab ((sb i).paramJet i.openU.uniqueDiffOn i.tp k v |>.slice hp)
      (i.bj k hk p hp v hv).1⟩⟩

theorem us_b : US (T : I → ℝ) (m+4) B Input.b :=
  ⟨((m+4:ℕ):ℝ)+1,by positivity,fun i ↦ ⟨sb i,fun k hk p hp v hv ↦
    square_of_sobolev i.tp ((sb i).paramJet i.openU.uniqueDiffOn i.tp k v |>.slice hp)
      (i.bj k hk p hp v hv).2.1⟩⟩

theorem us_bt : US (T : I → ℝ) (m+4) (ε*A*G) bt :=
  ⟨((m+4:ℕ):ℝ)+1,by positivity,fun i ↦ square_rate_input i (sb i)
    (fun k hk p hp v hv ↦ (i.bj k hk p hp v hv).2.2.2)⟩

theorem ub_da (j : Fin 3) : UB (T : I → ℝ) (m+4) A (da j) := by
  refine ⟨1,zero_le_one,fun i ↦ ?_⟩
  have hf := i.sf i.a (by simp)
  have hh := weighted_dx_input i hf (A := i.A) (w := 1) j (fun k hk p hp v hv ↦
    weighted_of_slab (FarSource.smooth_dx i.tp ((hf.paramJet i.openU.uniqueDiffOn i.tp k v).slice hp) j)
      ((i.aj k hk p hp v hv).1 j).1)
  rw [one_mul]
  exact hh

theorem us_da (j : Fin 3) : US (T : I → ℝ) (m+4) A (da j) :=
  ⟨((m+4:ℕ):ℝ)+1,by positivity,fun i ↦ square_dx_input i (i.sf i.a (by simp)) j
    (fun k hk p hp v hv ↦ ((i.aj k hk p hp v hv).1 j).2)⟩

theorem us_aTime : US (T : I → ℝ) (m+4) A aTime :=
  ⟨((m+4:ℕ):ℝ)+1,by positivity,fun i ↦ square_rate_input i (i.sf i.a (by simp))
    (fun k hk p hp v hv ↦ (i.aj k hk p hp v hv).2.2)⟩

theorem ub_aTime : UB (T : I → ℝ) (m+4) A aTime := by
  refine ⟨1,zero_le_one,fun i ↦ ?_⟩
  have hf := i.sf i.a (by simp)
  refine ⟨hf.slabRate i.openU.uniqueDiffOn i.tp,fun k hk p hp v hv ↦ ?_⟩
  rw [one_mul]
  exact (weighted_of_slab (FarSource.smooth_rate i.tp ((hf.paramJet i.openU.uniqueDiffOn i.tp k v).slice hp))
    (i.aj k hk p hp v hv).2.1).congr (fun x _ ht ↦ paramJet_slabRate hf i.openU i.tp k v hp x ht)

theorem us_dat (j : Fin 3) : US (T : I → ℝ) (m+3) A (dat j) :=
  us_aTime.dx tp j

theorem ub_dα (j : Fin 3) : UB (T : I → ℝ) (m+4) (ε*G) (dα j) := by
  refine ⟨1,zero_le_one,fun i ↦ ?_⟩
  have hf := i.sf i.α (by simp)
  have hh := weighted_dx_input i hf (A := i.ε*i.G) (w := 1) j (fun k hk p hp v hv ↦
    weighted_of_slab (FarSource.smooth_dx i.tp ((hf.paramJet i.openU.uniqueDiffOn i.tp k v).slice hp) j)
      (i.αj k hk p hp v hv j))
  rw [one_mul]
  exact hh

theorem uy_V (j : Fin 3) : UY (T : I → ℝ) (m+4) G (V j) :=
  ⟨1,zero_le_one,fun i ↦ ⟨i.sv j,fun k hk p hp v hv ↦ by
    rw [one_mul]
    exact weighted_of_cubic i.tp
      (((i.sv j).paramJet i.openU.uniqueDiffOn i.tp k v).slice hp) (i.vj j k hk p hp v hv)⟩⟩

theorem uy_dΦ (j : Fin 3) : UY (T : I → ℝ) (m+4) (A*G) (dΦ j) := by
  refine ⟨1,zero_le_one,fun i ↦ ?_⟩
  have hf := i.sf i.Φ (by simp)
  have hh := weighted_dx_input i hf (A := i.A*i.G) (w := Wave.weight) j (fun k hk p hp v hv ↦
    weighted_of_cubic i.tp (FarSource.smooth_dx i.tp ((hf.paramJet i.openU.uniqueDiffOn i.tp k v).slice hp) j)
      ((i.Φj k hk p hp v hv).1 j))
  rw [one_mul]
  exact hh

theorem uw_Φt : UW (T : I → ℝ) (m+4) (ε*A*G) quadraticWeight Φt := by
  refine ⟨1,zero_le_one,fun i ↦ ?_⟩
  have hf := i.sf i.Φ (by simp)
  refine ⟨hf.slabRate i.openU.uniqueDiffOn i.tp,fun k hk p hp v hv ↦ ?_⟩
  rw [one_mul]
  have hb : Weighted i.T (m+4) (i.ε*i.A*i.G) quadraticWeight (rate i.T (paramJet i.U i.Φ k v p)) :=
    ⟨FarSource.smooth_rate i.tp ((hf.paramJet i.openU.uniqueDiffOn i.tp k v).slice hp),
      mul_nonneg (mul_nonneg i.ep.le i.an) (gp i),(i.Φj k hk p hp v hv).2⟩
  exact hb.congr (fun x _ ht ↦ paramJet_slabRate hf i.openU i.tp k v hp x ht)

theorem uy_R : UY (T : I → ℝ) m (ε*A*G) Input.R :=
  ⟨1,zero_le_one,fun i ↦
    ⟨i.sf i.R (by simp),fun k hk p hp v hv ↦ by
      rw [one_mul]
      exact weighted_of_cubic i.tp
        (((i.sf i.R (by simp)).paramJet i.openU.uniqueDiffOn i.tp k v).slice hp) (i.Rj k hk p hp v hv)⟩⟩

theorem ub_W (j : Fin 3) : UB (T : I → ℝ) (m+4) G (W j) := by
  have hα := (ub_dα (P := P) (m := m) (q := q) j).le (fun _ ↦ zero_le_one)
    (fun i ↦ by exact mul_le_of_le_one_left (gp i) i.e₁)
  have ha := (ub_da (P := P) (m := m) (q := q) j).le (fun _ ↦ zero_le_one)
    (fun i ↦ (a₁ i).trans i.g₁)
  have hΦ := (uy_dΦ (P := P) (m := m) (q := q) j).bounded.le (fun _ ↦ zero_le_one)
    (fun i ↦ by exact mul_le_of_le_one_left (gp i) (a₁ i))
  exact (((uy_V j).bounded.add_same tp (fun _ ↦ zero_le_one) hα).add_same tp (fun _ ↦ zero_le_one) ha).add_same
    tp (fun _ ↦ zero_le_one) hΦ

end GPFilament.FarSourceFamily

end
