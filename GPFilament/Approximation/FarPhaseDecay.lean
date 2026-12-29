/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.FarPhaseCurveJets
public import GPFilament.Wave.Pointwise

@[expose] public noncomputable section

open Set Metric Function Filter
open scoped ContDiff Topology

namespace GPFilament.FarPhase

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

def rescale (μ : ℝ) : (ℝ³ × ℝ) →L[ℝ] (ℝ³ × ℝ) :=
  (μ • ContinuousLinearMap.fst ℝ ℝ³ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ³ ℝ)

theorem rescale_norm_le {μ : ℝ} (hμ : |μ| ≤ 1) : ‖rescale μ‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro z
  change ‖(μ • z.1,z.2)‖ ≤ 1*‖z‖
  simp only [Prod.norm_def,norm_smul,Real.norm_eq_abs,one_mul]
  exact max_le ((mul_le_of_le_one_left (norm_nonneg _) hμ).trans (le_max_left _ _)) (le_max_right _ _)

theorem Bounds.rescale {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T μ : ℝ} (hT : 0 < T) (hμ : |μ| ≤ 1) {n : ℕ} {W : Set ℝ³}
    (hW : IsOpen W) {f : ℝ³ × ℝ → E} {B : ℝ}
    (h : Bounds n (W ×ˢ Icc 0 T) f (fun _ ↦ B)) :
    Bounds n (((fun x : ℝ³ ↦ μ • x) ⁻¹' W) ×ˢ Icc 0 T)
      (fun z ↦ f (μ • z.1,z.2)) (fun _ ↦ B) := by
  have hK := uniqueDiffOn_Icc hT
  exact h.affine (FarPhase.rescale μ).toContinuousAffineMap (hW.uniqueDiffOn.prod hK)
    ((hW.preimage ((continuous_const (y := μ)).smul continuous_id)).uniqueDiffOn.prod hK)
    (fun _ h ↦ ⟨h.1,h.2⟩) (rescale_norm_le hμ)

theorem direction_rescale {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T μ : ℝ} (hT : 0 < T) {W : Set ℝ³} (hW : IsOpen W) {f : ℝ³ × ℝ → E}
    (hf : ContDiffOn ℝ ∞ f (W ×ˢ Icc 0 T)) {z : ℝ³ × ℝ}
    (hz : z ∈ ((fun x : ℝ³ ↦ μ • x) ⁻¹' W) ×ˢ Icc 0 T) (u : ℝ³ × ℝ) :
    directionWithin (((fun x : ℝ³ ↦ μ • x) ⁻¹' W) ×ˢ Icc 0 T) u
      (fun z ↦ f (μ • z.1,z.2)) z =
      directionWithin (W ×ˢ Icc 0 T) (μ • u.1,u.2) f (μ • z.1,z.2) := by
  let A := rescale μ
  have hW' := hW.preimage ((continuous_const (y := μ)).smul (continuous_id : Continuous (@id ℝ³)))
  have hd := (hf.differentiableOn (by simp) (μ • z.1,z.2) ⟨hz.1,hz.2⟩).hasFDerivWithinAt
  have hm : MapsTo A (((fun x : ℝ³ ↦ μ • x) ⁻¹' W) ×ˢ Icc 0 T) (W ×ˢ Icc 0 T) :=
    fun _ h ↦ ⟨h.1,h.2⟩
  have he := (hd.comp z A.hasFDerivWithinAt hm).fderivWithin ((hW'.uniqueDiffOn.prod (uniqueDiffOn_Icc hT)) z hz)
  exact DFunLike.congr_fun he u

theorem Bounds.const_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set (ℝ³ × ℝ)} {f : ℝ³ × ℝ → E} {B : ℝ} {n : ℕ}
    (h : Bounds n S f (fun _ ↦ B)) (hS : UniqueDiffOn ℝ S) (a : ℝ) :
    Bounds n S (fun z ↦ a • f z) (fun _ ↦ |a| * B) := by
  let L : E →L[ℝ] E := a • ContinuousLinearMap.id ℝ E
  have hn : ‖L‖ ≤ |a| := by
    change ‖a • ContinuousLinearMap.id ℝ E‖ ≤ _
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) ContinuousLinearMap.norm_id_le
  exact (h.clm L hS).mono (fun z hz ↦
    mul_le_mul_of_nonneg_right hn ((norm_nonneg _).trans (h.bound 0 (Nat.zero_le _) z hz)))

theorem DirectionalBounds.rescale_time {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T μ : ℝ} (hT : 0 < T) (hμ : |μ| ≤ 1) {n : ℕ} {W : Set ℝ³}
    (hW : IsOpen W) {f : ℝ³ × ℝ → E} {B D : ℝ}
    (h : DirectionalBounds n (W ×ˢ Icc 0 T) (0,1) f (fun _ ↦ B) (fun _ ↦ D)) :
    DirectionalBounds n (((fun x : ℝ³ ↦ μ • x) ⁻¹' W) ×ˢ Icc 0 T) (0,1)
      (fun z ↦ f (μ • z.1,z.2)) (fun _ ↦ B) (fun _ ↦ D) :=
  ⟨h.value.rescale hT hμ hW,(h.directional.rescale hT hμ hW).congr
    (fun z hz ↦ by simpa only [smul_zero] using direction_rescale hT hW h.value.smooth hz (0,1))⟩

theorem DirectionalBounds.rescale_space {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T μ : ℝ} (hT : 0 < T) (hμ : |μ| ≤ 1) {n : ℕ} {W : Set ℝ³}
    (hW : IsOpen W) {f : ℝ³ × ℝ → E} {B : ℝ}
    (h : Bounds (n+1) (W ×ˢ Icc 0 T) f (fun _ ↦ B)) (v : ℝ³) :
    Bounds n (((fun x : ℝ³ ↦ μ • x) ⁻¹' W) ×ˢ Icc 0 T)
      (directionWithin (((fun x : ℝ³ ↦ μ • x) ⁻¹' W) ×ˢ Icc 0 T) (v,0)
        (fun z ↦ f (μ • z.1,z.2))) (fun _ ↦ |μ| * ‖v‖*B) := by
  have H := h.dir (hW.uniqueDiffOn.prod (uniqueDiffOn_Icc hT)) (μ • v,0)
  simpa only [Prod.norm_def,norm_zero,max_eq_left (norm_nonneg _),norm_smul,Real.norm_eq_abs,max_eq_left (mul_nonneg (abs_nonneg μ) (norm_nonneg v))] using
    (H.rescale hT hμ hW).congr (fun z hz ↦ by
      simpa only [smul_zero] using direction_rescale hT hW h.smooth hz (v,0))

theorem Bounds.restrict_open {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : ℝ} {n : ℕ} {W : Set ℝ³} (hW : IsOpen W)
    {f : ℝ³ × ℝ → E} {B : ℝ} (h : Bounds n (slab T) f (fun _ ↦ B)) :
    Bounds n (W ×ˢ Icc 0 T) f (fun _ ↦ B) := by
  refine ⟨h.smooth.mono (fun _ hz ↦ ⟨mem_univ _,hz.2⟩),fun k hk z hz ↦ ?_⟩
  have E₀ : W ×ˢ Icc 0 T =ᶠ[𝓝 z] slab T := by
    filter_upwards [continuous_fst.continuousAt (hW.mem_nhds hz.1)] with p hp
    exact ⟨fun h ↦ ⟨mem_univ _,h.2⟩,fun h ↦ ⟨hp,h.2⟩⟩
  rw [iteratedFDerivWithin_congr_set E₀ k]
  exact h.bound k hk _ ⟨mem_univ _,hz.2⟩

theorem localBound {T : ℝ} {n : ℕ} {W : Set ℝ³} (hW : IsOpen W)
    {f : ℝ³ × ℝ → ℝ} {B : ℝ} (h : Bounds n (W ×ˢ Icc 0 T) f (fun _ ↦ B))
    {x : ℝ³} (hx : x ∈ W) {t : ℝ} (ht : t ∈ Icc 0 T) {k : ℕ} (hk : k ≤ n) :
    ‖iteratedFDerivWithin ℝ k f (slab T) (x,t)‖ ≤ B := by
  have E : W ×ˢ Icc 0 T =ᶠ[𝓝 (x,t)] slab T := by
    filter_upwards [continuous_fst.continuousAt (hW.mem_nhds hx)] with p hp
    exact ⟨fun h ↦ ⟨mem_univ _,h.2⟩,fun h ↦ ⟨hp,h.2⟩⟩
  rw [← iteratedFDerivWithin_congr_set E k]
  exact h.bound k hk _ ⟨hx,ht⟩

theorem local_time_bounds {T : ℝ} (hT : 0 < T) {n : ℕ} {W : Set ℝ³}
    (hW : IsOpen W) {f : ℝ³ → ℝ → ℝ} {D : ℝ}
    (hf : ContDiffOn ℝ ∞ (uncurry f) (W ×ˢ Icc 0 T))
    (h : Bounds (n+1) (W ×ˢ Icc 0 T) (directionWithin (W ×ˢ Icc 0 T) (0,1) (uncurry f))
      (fun _ ↦ D)) :
    Bounds (n+1) (W ×ˢ Icc 0 T) (uncurry fun x ↦ derivWithin (f x) (Icc 0 T)) (fun _ ↦ D) ∧
    Bounds n (W ×ˢ Icc 0 T)
      (uncurry fun x ↦ derivWithin (derivWithin (f x) (Icc 0 T)) (Icc 0 T)) (fun _ ↦ D) := by
  let f₁ (x : ℝ³) := derivWithin (f x) (Icc 0 T)
  have h₁ : Bounds (n+1) (W ×ˢ Icc 0 T) (uncurry f₁) (fun _ ↦ D) :=
    h.congr (fun z hz ↦ time_slice_open hT hW hf hz.1 hz.2)
  have h₂ := h₁.dir (hW.uniqueDiffOn.prod (uniqueDiffOn_Icc hT)) (0,1)
  refine ⟨h₁, (h₂.congr (fun z hz ↦ ?_)).mono (fun _ _ ↦ by simp)⟩
  exact time_slice_open hT hW h₁.smooth hz.1 hz.2

theorem local_space_bounds {T : ℝ} (hT : 0 < T) {n : ℕ} {W : Set ℝ³}
    (hW : IsOpen W) {f : ℝ³ → ℝ → ℝ} {B : ℝ}
    (h : Bounds (n+1) (W ×ˢ Icc 0 T) (uncurry f) (fun _ ↦ B)) (v : ℝ³) :
    Bounds n (W ×ˢ Icc 0 T) (uncurry fun x t ↦ fderiv ℝ (f · t) x v) (fun _ ↦ ‖v‖*B) := by
  have H := h.dir (hW.uniqueDiffOn.prod (uniqueDiffOn_Icc hT)) (v,0)
  refine (H.congr (fun z hz ↦ ?_)).mono (fun _ _ ↦ by simp)
  exact space_slice hT hW h.smooth hz.1 hz.2 v

theorem local_rescaled_time_bounds {T μ a : ℝ} (hT : 0 < T) (hμ : |μ| ≤ 1) {n : ℕ}
    {W : Set ℝ³} (hW : IsOpen W) {f F : ℝ³ → ℝ → ℝ} {B D : ℝ}
    (h : DirectionalBounds (n+1) (W ×ˢ Icc 0 T) (0,1) (uncurry f) (fun _ ↦ B) (fun _ ↦ D))
    (he : EqOn (uncurry F) (fun z : ℝ³ × ℝ ↦ a * f (μ • z.1) z.2)
      (((fun x : ℝ³ ↦ μ • x) ⁻¹' W) ×ˢ Icc 0 T)) :
    Bounds (n+1) (((fun x : ℝ³ ↦ μ • x) ⁻¹' W) ×ˢ Icc 0 T)
      (uncurry fun x ↦ derivWithin (F x) (Icc 0 T)) (fun _ ↦ |a| * D) ∧
    Bounds n (((fun x : ℝ³ ↦ μ • x) ⁻¹' W) ×ˢ Icc 0 T)
      (uncurry fun x ↦ derivWithin (derivWithin (F x) (Icc 0 T)) (Icc 0 T)) (fun _ ↦ |a| * D) := by
  let W' := (fun x : ℝ³ ↦ μ • x) ⁻¹' W
  let S := W' ×ˢ Icc 0 T
  have hW' : IsOpen W' := hW.preimage ((continuous_const (y := μ)).smul continuous_id)
  have hS : UniqueDiffOn ℝ S := hW'.uniqueDiffOn.prod (uniqueDiffOn_Icc hT)
  have H := (h.rescale_time hT hμ hW).smul a hS
  have hF := H.value.congr he
  apply local_time_bounds hT hW' hF.smooth
  have he' : EqOn (uncurry F) (fun z : ℝ³ × ℝ ↦ a • uncurry f (μ • z.1,z.2)) S := he
  exact H.directional.congr (fun z hz ↦
    DFunLike.congr_fun (fderivWithin_congr he' (he' hz)) (0,1))

theorem local_rescaled_space_bounds {T μ a : ℝ} (hT : 0 < T) (hμ : |μ| ≤ 1) {n : ℕ}
    {W : Set ℝ³} (hW : IsOpen W) {f F : ℝ³ → ℝ → ℝ} {B : ℝ}
    (h : Bounds (n+1) (W ×ˢ Icc 0 T) (uncurry f) (fun _ ↦ B))
    (he : EqOn (uncurry F) (fun z : ℝ³ × ℝ ↦ a * f (μ • z.1) z.2)
      (((fun x : ℝ³ ↦ μ • x) ⁻¹' W) ×ˢ Icc 0 T)) (v : ℝ³) :
    Bounds n (((fun x : ℝ³ ↦ μ • x) ⁻¹' W) ×ˢ Icc 0 T)
      (uncurry fun x t ↦ fderiv ℝ (F · t) x v) (fun _ ↦ |a| *(|μ| * ‖v‖*B)) := by
  let W' := (fun x : ℝ³ ↦ μ • x) ⁻¹' W
  let S := W' ×ˢ Icc 0 T
  have hW' : IsOpen W' := hW.preimage ((continuous_const (y := μ)).smul continuous_id)
  have hS : UniqueDiffOn ℝ S := hW'.uniqueDiffOn.prod (uniqueDiffOn_Icc hT)
  have hF := ((h.rescale hT hμ hW).const_smul hS a).congr he
  have H := (DirectionalBounds.rescale_space hT hμ hW h v).const_smul hS a
  refine H.congr (fun z hz ↦ ?_)
  change fderiv ℝ (F · z.2) z.1 v = _
  rw [space_slice hT hW' hF.smooth hz.1 hz.2 v]
  unfold directionWithin
  rw [fderivWithin_congr he (he hz)]
  let Q : ℝ →L[ℝ] ℝ := a • ContinuousLinearMap.id ℝ ℝ
  exact DFunLike.congr_fun ((Q.hasFDerivAt.comp_hasFDerivWithinAt z
    ((h.rescale hT hμ hW).smooth.differentiableOn (by simp) z hz).hasFDerivWithinAt).fderivWithin
    (hS z hz)) _

theorem time_jet_bounds {T : ℝ} (hT : 0 < T) {n : ℕ} {f : ℝ → ℝ} {D : ℝ}
    (h : Bounds n (slab T) (fun z ↦ f z.2) (fun _ ↦ D)) :
    ContDiffOn ℝ ∞ f (Icc 0 T) ∧
      ∀ k ≤ n, ∀ t ∈ Icc 0 T, |iteratedDerivWithin k f (Icc 0 T) t| ≤ D := by
  let A : ℝ →ᴬ[ℝ] ℝ³ × ℝ := PhaseKernel.freezeLeft 0
  have hm : MapsTo A (Icc 0 T) (slab T) := fun _ hz ↦ ⟨mem_univ _,hz⟩
  have hK := uniqueDiffOn_Icc hT
  have hn : ‖A.contLinear‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro x
    change ‖((0:ℝ³),x)‖ ≤ 1*‖x‖
    simp
  have H := h.affine A (uniqueDiffOn_univ.prod hK) hK hm hn
  refine ⟨H.smooth,fun k hk t ht ↦ ?_⟩
  have hh := H.bound k hk t ht
  rw [norm_iteratedFDerivWithin_eq_norm_iteratedDerivWithin,Real.norm_eq_abs] at hh
  exact hh

theorem time_jet_congr {T : ℝ} {f g : ℝ → ℝ} (he : EqOn f g (Icc 0 T)) :
    EqOn (derivWithin f (Icc 0 T)) (derivWithin g (Icc 0 T)) (Icc 0 T) :=
  fun _x hx ↦ derivWithin_congr he (he hx)

theorem second_time_sum {T : ℝ} (hT : 0 < T) {ι : Type*} (I : Finset ι)
    {f : ι → ℝ → ℝ} (hf : ∀ i ∈ I, ContDiffOn ℝ ∞ (f i) (Icc 0 T))
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    derivWithin (derivWithin (fun t ↦ ∑ i ∈ I, f i t) (Icc 0 T)) (Icc 0 T) t =
      ∑ i ∈ I, derivWithin (derivWithin (f i) (Icc 0 T)) (Icc 0 T) t := by
  have hK := uniqueDiffOn_Icc hT
  have h₁ : ∀ i ∈ I, ContDiffOn ℝ ∞ (derivWithin (f i) (Icc 0 T)) (Icc 0 T) :=
    fun i hi ↦ (hf i hi).derivWithin hK (by simp : (∞:WithTop ℕ∞)+1 ≤ ∞)
  have he : EqOn (derivWithin (fun t ↦ ∑ i ∈ I, f i t) (Icc 0 T))
      (fun t ↦ ∑ i ∈ I, derivWithin (f i) (Icc 0 T) t) (Icc 0 T) := by
    intro x hx
    exact derivWithin_fun_sum
      (fun i hi ↦ (hf i hi).differentiableOn (by simp) x hx)
  rw [time_jet_congr he ht]
  exact derivWithin_fun_sum
    (fun i hi ↦ (h₁ i hi).differentiableOn (by simp) t ht)

theorem weighted_bound {T : ℝ} {n d : ℕ} {f : ℝ³ × ℝ → ℝ} {B R : ℝ}
    (hB : 0 ≤ B) (hR : 1 ≤ R)
    (hnear : ∀ k ≤ n, ∀ x : ℝ³, ‖x‖ ≤ R → ∀ t ∈ Icc 0 T,
      ‖iteratedFDerivWithin ℝ k f (slab T) (x,t)‖ ≤ B)
    (hfar : ∀ k ≤ n, ∀ x : ℝ³, R < ‖x‖ → ∀ t ∈ Icc 0 T,
      ‖iteratedFDerivWithin ℝ k f (slab T) (x,t)‖ ≤ B*(‖x‖^d)⁻¹) :
    ∀ k ≤ n, ∀ x : ℝ³, ∀ t ∈ Icc 0 T,
      ‖iteratedFDerivWithin ℝ k f (slab T) (x,t)‖ ≤ (2*R)^d*B*(√(1+‖x‖^2)^d)⁻¹ := by
  intro k hk x t ht
  have hs : 0 < √(1+‖x‖^2) := Real.sqrt_pos.2 (by positivity)
  have he : (√(1+‖x‖^2))^2 = 1+‖x‖^2 := Real.sq_sqrt (by positivity)
  rw [← div_eq_mul_inv,le_div_iff₀ (pow_pos hs _)]
  by_cases hx : ‖x‖ ≤ R
  · have H : √(1+‖x‖^2) ≤ 2*R := by
      nlinarith [sq_nonneg ‖x‖,sq_nonneg (R-1),mul_nonneg (sub_nonneg.mpr hx) (show 0 ≤ R+‖x‖ by positivity)]
    exact (mul_le_mul (hnear k hk x hx t ht) (pow_le_pow_left₀ hs.le H d)
      (by positivity) hB).trans_eq (mul_comm _ _)
  · have hx' : R < ‖x‖ := lt_of_not_ge hx
    have hr : 1 ≤ ‖x‖ := hR.trans hx'.le
    have H : √(1+‖x‖^2) ≤ 2*‖x‖ := by nlinarith [sq_nonneg (‖x‖-1)]
    calc
      _ ≤ (B*(‖x‖^d)⁻¹)*(2*‖x‖)^d :=
        mul_le_mul (hfar k hk x hx' t ht) (pow_le_pow_left₀ hs.le H d) (by positivity) (by positivity)
      _ = 2^d*B := by
        rw [mul_pow]
        have hn : ‖x‖ ≠ 0 := by linarith
        field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) (by linarith) _) hB

end GPFilament.FarPhase
