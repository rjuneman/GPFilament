/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.Filament
public import GPFilament.Linear.Exterior

/-! # Tube coordinates and the normal-disc field for the regional estimates -/

@[expose] public noncomputable section

open MeasureTheory Set Function Metric Filter
open scoped ContDiff InnerProductSpace Matrix Topology

namespace GPFilament.Regional

open Exterior Moving DiscPhase

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

variable {w : ℝ → ℝ} {K : ℝ} {B : FilamentData} {t : ℝ}

abbrev radius (B : FilamentData) : ℝ := 8 * B.d / B.ε
abbrev U (B : FilamentData) : Set (ℝ × ℝ²) := univ ×ˢ ball 0 (radius B)
abbrev lam (B : FilamentData) (t : ℝ) : ℝ := speed B.γ t / B.ε
abbrev V (B : FilamentData) (t : ℝ) := (B.V · t)
abbrev ψ (B : FilamentData) (t : ℝ) (h : ℝ³ → ℂ) := quotient (V B t) h

theorem scales (H : IsStaticBackground w K B t) :
    0 < K ∧ 0 < B.ε ∧ 0 < B.r₁ ∧ 0 < B.R ∧ radius B = 2*B.R ∧ 8*B.r₁ ≤ B.R := by
  obtain ⟨hL,hLK,_,hε,hd,hr₁,_,hR,_⟩ := H.scales
  exact ⟨hL.trans_le hLK,hε,zero_lt_one.trans_le hr₁,by unfold FilamentData.R; positivity,
    by unfold radius FilamentData.R; ring, hR⟩

theorem speed_pos (H : IsStaticBackground w K B t) : 0 < speed B.γ t :=
  (inv_pos.mpr (scales H).1).trans_le H.speed_mem.1

theorem time_mem (H : IsStaticBackground w K B t) : t ∈ Icc 0 B.T :=
  H.scales.2.2.2.2.2.2.2.2

theorem slice_smooth (H : IsStaticBackground w K B t) : ContDiff ℝ ∞ (V B t) :=
  contDiffOn_univ.mp (H.data.field.1.comp (contDiff_id.prodMk contDiff_const).contDiffOn
    (fun x _ ↦ ⟨mem_univ x,time_mem H⟩))

theorem cut_mem (B : FilamentData) (r : ℝ) : B.cut r ∈ Icc 0 1 :=
  ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩

theorem cut_zero (H : IsStaticBackground w K B t) {r : ℝ} (hr : 0 ≤ r) (hle : r ≤ B.r₁) :
    B.cut r = 0 := by
  have hr₁ := (scales H).2.2.1
  apply Real.smoothTransition.zero_of_nonpos
  have hq : r^2 / B.r₁^2 ≤ 1 :=
    (div_le_iff₀ (sq_pos_of_pos hr₁)).mpr (by simpa only [one_mul] using pow_le_pow_left₀ hr hle 2)
  exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hq) (by norm_num)

theorem cut_one (H : IsStaticBackground w K B t) {r : ℝ} (hr : 2*B.r₁ ≤ r) :
    B.cut r = 1 := by
  have hr₁ := (scales H).2.2.1
  have hq := pow_le_pow_left₀ (show 0 ≤ 2*B.r₁ by positivity) hr 2
  have Hq : 4 ≤ r^2 / B.r₁^2 := (le_div_iff₀ (sq_pos_of_pos hr₁)).2 (by nlinarith only [hq])
  exact Real.smoothTransition.one_of_one_le (by apply (le_div_iff₀ (by norm_num : (0:ℝ) < 3)).2; linarith)

theorem cut_smooth (B : FilamentData) : ContDiff ℝ ∞ B.cut :=
  Real.smoothTransition.contDiff.comp (((contDiff_id.pow 2).div_const _).sub contDiff_const |>.div_const _)

theorem cut_norm_smooth {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (B : FilamentData) :
    ContDiff ℝ ∞ (fun x : E ↦ B.cut ‖x‖) := by
  have hnorm : ContDiff ℝ ∞ (fun x : E ↦ ‖x‖ ^ 2) := contDiff_norm_sq ℝ
  have H := Real.smoothTransition.contDiff.comp
    ((hnorm.div_const (B.r₁^2)).sub (contDiff_const (c := (1:ℝ))) |>.div_const (3:ℝ))
  exact H

theorem dist_point (H : IsStaticBackground w K B t) (s : ℝ) {y : ℝ²} (hy : ‖y‖ < radius B) :
    B.dist t (B.point t s y) = ‖y‖ := axisDist_tubePoint H.tube s hy

theorem point_smooth (H : IsStaticBackground w K B t) :
    ContDiff ℝ ∞ (uncurry (B.point t)) := tubePoint_smooth H.tube.framed

theorem exists_coords (H : IsStaticBackground w K B t) {x : ℝ³} (hx : B.dist t x < radius B) :
    ∃ s ∈ Ico 0 B.L, ∃ y : ℝ², ‖y‖ < radius B ∧ B.point t s y = x := by
  obtain ⟨⟨s,y⟩,hp,he⟩ := (tubePoint_bijOn H.tube.framed H.tube.period H.tube.periodic.1 H.tube.radius).surjOn hx
  exact ⟨s,hp.1,y,mem_ball_zero_iff.mp hp.2,he⟩

theorem norm_V_point (H : IsStaticBackground w K B t) (s : ℝ) {y : ℝ²} (hy : ‖y‖ < radius B) :
    ‖B.V (B.point t s y) t‖ = ‖B.v s y t‖ := by
  rw [H.field s y (mem_ball_zero_iff.mpr hy),norm_mul,Complex.norm_exp]
  simp

theorem modulus_bounds (H : IsStaticBackground w K B t) (hw : IsVortexProfile w)
    (hε : B.ε ^ (3/4:ℝ) ≤ 1/2) (s : ℝ) {y : ℝ²} (hy : ‖y‖ < radius B) (hr : B.r₁ ≤ ‖y‖) :
    w ‖y‖ / 2 ≤ ‖B.v s y t‖ ∧ ‖B.v s y t‖ ≤ (3/2)*w ‖y‖ := by
  have hw₀ := hw.pos ((scales H).2.2.1.trans_le hr)
  have he := abs_le.mp ((H.modulus s y (mem_ball_zero_iff.mpr hy) hr).trans hε)
  have hlo := (le_div_iff₀ hw₀).mp (show (1/2:ℝ) ≤ ‖B.v s y t‖ / w ‖y‖ by linarith [he.1])
  exact ⟨by simpa only [div_eq_mul_inv,one_mul,mul_comm] using hlo,
    (div_le_iff₀ hw₀).mp (by linarith [he.2])⟩

theorem lower_V_off_core (hw : IsVortexProfile w) :
    ∃ a > 0, ∀ {K : ℝ} {B : FilamentData} {t : ℝ}, IsStaticBackground w K B t →
      B.ε ^ (3/4:ℝ) ≤ 1/2 → ∀ x, B.r₁ ≤ B.dist t x → a ≤ ‖B.V x t‖ := by
  obtain ⟨a,ha,ha₁,_⟩ := profile_lower hw
  refine ⟨min (a/2) (1/2),lt_min (half_pos ha) (by norm_num),?_⟩
  intro K B t H hε x hx
  by_cases hR : B.R ≤ B.dist t x
  · exact (min_le_right _ _).trans (H.outside x hR).1.1
  have hb : B.dist t x < radius B := by rw [(scales H).2.2.2.2.1]; linarith [(scales H).2.2.2.1]
  obtain ⟨s,_,y,hy,rfl⟩ := exists_coords H hb
  rw [dist_point H s hy] at hx
  rw [norm_V_point H s hy]
  exact ((min_le_left _ _).trans (div_le_div_of_nonneg_right (ha₁ _ (H.scales.2.2.2.2.2.1.trans hx))
    (by norm_num))).trans (modulus_bounds H hw hε s hy hx).1

theorem ψ_smooth_off_core (H : IsStaticBackground w K B t) {h : ℝ³ → ℂ} (hh : ContDiff ℝ ∞ h)
    {a : ℝ} (ha : 0 < a) (hV : ∀ x, B.r₁ ≤ B.dist t x → a ≤ ‖B.V x t‖) :
    ContDiffOn ℝ ∞ (ψ B t h) {x | B.r₁ ≤ B.dist t x} := by
  change ContDiffOn ℝ ∞ (fun x ↦ h x / (Complex.I * V B t x)) {x | B.r₁ ≤ B.dist t x}
  have hv : ContDiff ℝ ∞ (fun x ↦ Complex.I * V B t x) := contDiff_const.mul (slice_smooth H)
  simp only [div_eq_mul_inv]
  exact hh.contDiffOn.mul (hv.contDiffOn.fun_inv (fun x hx ↦
    mul_ne_zero Complex.I_ne_zero (norm_ne_zero_iff.mp (ha.trans_le (hV x hx)).ne')))

theorem reduced_smooth (H : IsStaticBackground w K B t) (hw : IsVortexProfile w)
    (hε : B.ε ^ (3/4:ℝ) ≤ 1/2) {h : ℝ³ → ℂ} (hh : ContDiff ℝ ∞ h) :
    ContDiffOn ℝ ∞ (fun p : ℝ × ℝ² ↦ B.reduced t w h p.1 p.2) (U B) := by
  intro p hp
  have hU : IsOpen (U B) := isOpen_univ.prod isOpen_ball
  let c (p : ℝ × ℝ²) : ℂ := Complex.exp (-Complex.I * B.Θ p.1 p.2 t)
  let u := fun p : ℝ × ℝ² ↦ c p * h (B.point t p.1 p.2)
  have hexp₀ : ContDiff ℂ ∞ Complex.exp := Complex.contDiff_exp
  have hexp : ContDiff ℝ ∞ Complex.exp := hexp₀.restrict_scalars ℝ
  have hc : ContDiffAt ℝ ∞ c p := hexp.comp_contDiffAt p (contDiffAt_const.mul
    (Complex.ofRealCLM.contDiff.comp_contDiffAt p (H.smooth.1.contDiffAt (hU.mem_nhds hp))))
  have hu : ContDiffAt ℝ ∞ u p := hc.mul ((hh.comp (point_smooth H)).contDiffAt)
  by_cases hr : ‖p.2‖ < B.r₁
  · apply (hu.congr_of_eventuallyEq _).contDiffWithinAt
    filter_upwards [(isOpen_lt continuous_snd.norm continuous_const).mem_nhds hr] with q hq
    have hzero := cut_zero H (norm_nonneg q.2) (le_of_lt hq)
    simp [FilamentData.reduced,hzero,u,c]
  have hr' := le_of_not_gt hr
  have hn := (modulus_bounds H hw hε p.1 (mem_ball_zero_iff.mp hp.2) hr').1
  have hv : B.v p.1 p.2 t ≠ 0 :=
    norm_ne_zero_iff.mp ((half_pos (hw.pos ((scales H).2.2.1.trans_le hr'))).trans_le hn).ne'
  let a (q : ℝ × ℝ²) : ℂ := B.cut ‖q.2‖
  have ha : ContDiffAt ℝ ∞ a p :=
    (Complex.ofRealCLM.contDiff.comp ((cut_norm_smooth B).comp contDiff_snd)).contDiffAt
  have hsnd : ContDiff ℝ ∞ (Prod.snd : ℝ × ℝ² → ℝ²) := contDiff_snd
  have hd : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ² ↦ GLSolvability.vortex w q.2 / B.v q.1 q.2 t) p := by
    simp only [div_eq_mul_inv]
    exact ((hw.toGL.contDiff_vortex.comp hsnd).contDiffAt (x := p)).mul
      ((H.smooth.2.contDiffAt (hU.mem_nhds hp)).fun_inv hv)
  simp only [FilamentData.reduced,Complex.ofReal_sub,Complex.ofReal_one]
  exact ((((contDiffAt_const (c := (1:ℂ))).sub ha).add (ha.mul hd)).mul hc |>.mul
    ((hh.comp (point_smooth H)).contDiffAt)).contDiffWithinAt

theorem planarQuotient_eq (H : IsStaticBackground w K B t) (hw : IsVortexProfile w)
    (hε : B.ε ^ (3/4:ℝ) ≤ 1/2) {h : ℝ³ → ℂ} (s : ℝ) {y : ℝ²}
    (hy : ‖y‖ < radius B) (hr : 2*B.r₁ ≤ ‖y‖) :
    planarQuotient w (B.reduced t w h s) y = ψ B t h (B.point t s y) := by
  have hz : 0 < ‖y‖ := ((scales H).2.2.1.trans (by linarith [(scales H).2.2.1] : B.r₁ < 2*B.r₁)).trans_le hr
  have hW := hw.toGL.vortex_ne_zero (norm_ne_zero_iff.mp hz.ne')
  have hvr : B.r₁ ≤ ‖y‖ := by linarith [(scales H).2.2.1]
  have hv := norm_ne_zero_iff.mp ((half_pos (hw.pos hz)).trans_le (modulus_bounds H hw hε s hy hvr).1).ne'
  rw [planarQuotient,FilamentData.reduced,cut_one H hr]
  simp only [sub_self,Complex.ofReal_zero,Complex.ofReal_one,zero_add,one_mul,quotient]
  dsimp only [V]
  rw [H.field s y (mem_ball_zero_iff.mpr hy),neg_mul,Complex.exp_neg]
  field_simp [hW,hv,Complex.exp_ne_zero]

end GPFilament.Regional

end
