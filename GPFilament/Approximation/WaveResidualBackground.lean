/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.UpdateTime
public import GPFilament.Approximation.WaveResidualEnvelope
public import GPFilament.Approximation.WaveResidualDifferential

@[expose] public noncomputable section

open Set Metric Function Filter
open scoped ContDiff Topology InnerProductSpace

namespace GPFilament.WaveResidual

open ProfileUpdate SymbolCalculus

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

theorem stageScale_of_le {G G' ε R : ℝ} {K : Set P}
    (h : IsStageScale G ε R K) (hG : G ≤ G') (hεG : ε*G' ≤ 1) :
    IsStageScale G' ε R K := by
  obtain ⟨h₁,hε,_,hR,hεR,hR₀,hlog⟩ := h.scales
  refine ⟨h.convex,h.unique,h₁.trans hG,hε,hεG,hR,hεR.trans hG,?_,hlog.trans hG⟩
  exact hR₀.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hG hε.le)
    ((by norm_num : (0:ℝ) ≤ 20).trans hR))

theorem smallBackground_of_le {w : ℝ → ℝ} {k : ℕ} {G G' ε R : ℝ} {K : Set P}
    {κ Ξ : Family P} (h : IsSmallBackground w k G ε K R κ Ξ) (hε : 0 ≤ ε) (hG : G ≤ G') :
    IsSmallBackground w k G' ε K R κ Ξ := by
  have H := mul_le_mul_of_nonneg_left hG hε
  refine ⟨h.smooth,h.modulus.mono le_rfl H,fun j ↦ (h.normal j).mono le_rfl H,
    h.along.mono le_rfl hG,fun u hu ↦ (h.param u hu).mono le_rfl hG,?_⟩
  exact ⟨h.correction.core.mono le_rfl H,h.correction.phase.mono le_rfl H,h.correction.amplitude.mono le_rfl H⟩

theorem field_zero_symbol (w : ℝ → ℝ) {k : ℕ} {B p q R : ℝ} (hB : 0 ≤ B)
    (K : Set (ℝ × P)) : IsFieldSymbol w k B p q K R (0 : Family P) := by
  have H {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (D : Set ℝ²) (s : ℝ) :
      IsSymbol k B s K D (fun _ _ ↦ (0:E)) := by
    refine Envelope.toSymbol ((Envelope.const (Q := ℝ × P) (m := k) (S := K) (D := D) (0:E)).mono ?_)
    exact fun y hy ↦ by
      rw [norm_zero]
      exact mul_nonneg hB (Real.rpow_nonneg (scale_pos y).le _)
  let D := {y : ℝ² | 1 < ‖y‖ ∧ ‖y‖ < R}
  refine ⟨H (ball 0 5) _,?_,?_⟩
  · have He : (fun v : ℝ × P ↦ fun y ↦ (GLSolvability.psi w ((0:Family P) v) y).re) = fun _ _ ↦ 0 := by
      funext v y
      simp [GLSolvability.psi]
    rw [He]
    exact H D p
  · have He : (fun v : ℝ × P ↦ fun y ↦ (GLSolvability.psi w ((0:Family P) v) y).im) = fun _ _ ↦ 0 := by
      funext v y
      simp [GLSolvability.psi]
    rw [He]
    exact H D q

theorem local_union_smooth {K : Set P} {U V : Set ℝ²} {f : Family P}
    (hU : IsOpen U) (hV : IsOpen V) (hf : Smooth K U f) (hg : Smooth K V f) :
    Smooth K (U ∪ V) f := by
  intro z hz
  have h₀ : ∀ᶠ p in 𝓝[uSet K ×ˢ (U ∪ V)] z, p ∈ uSet K ×ˢ (U ∪ V) := self_mem_nhdsWithin
  rcases hz.2 with hz' | hz'
  · have H := h₀.and (mem_nhdsWithin_of_mem_nhds ((hU.preimage continuous_snd).mem_nhds hz'))
    exact (hf z ⟨hz.1,hz'⟩).mono_of_mem_nhdsWithin (H.mono fun p hp ↦ ⟨hp.1.1,hp.2⟩)
  · have H := h₀.and (mem_nhdsWithin_of_mem_nhds ((hV.preimage continuous_snd).mem_nhds hz'))
    exact (hg z ⟨hz.1,hz'⟩).mono_of_mem_nhdsWithin (H.mono fun p hp ↦ ⟨hp.1.1,hp.2⟩)

theorem background_smooth {w : ℝ → ℝ} (hw : IsVortexProfile w) {k : ℕ} {G ε R : ℝ} {K : Set P}
    {κ Ξ : Family P} (hbg : IsSmallBackground w k G ε K R κ Ξ) :
    Smooth K (ball 0 R) Ξ := by
  let V := {y : ℝ² | 1 < ‖y‖ ∧ ‖y‖ < R}
  have hV : IsOpen V := (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hp := hbg.correction.phase.smooth
  have hq := hbg.correction.amplitude.smooth
  have hW : Smooth K V (fun _ y ↦ Complex.I*GLSolvability.vortex w y) :=
    (contDiff_const.mul (hw.toGL.contDiff_vortex.comp contDiff_snd)).contDiffOn
  have hψ : Smooth K V (psiFamily w Ξ) := by
    have H := (Complex.ofRealCLM.contDiff.comp_contDiffOn hp).add
      ((Complex.ofRealCLM.contDiff.comp_contDiffOn hq).const_smul Complex.I)
    refine H.congr (fun z hz ↦ ?_)
    change psiFamily w Ξ z.1 z.2 = ((psiFamily w Ξ z.1 z.2).re : ℂ) + Complex.I*((psiFamily w Ξ z.1 z.2).im : ℂ)
    simpa [mul_comm] using (Complex.re_add_im (psiFamily w Ξ z.1 z.2)).symm
  have hΞ : Smooth K V Ξ := by
    refine (hW.mul hψ).congr (fun z hz ↦ ?_)
    change Ξ z.1 z.2 = Complex.I*GLSolvability.vortex w z.2*(Ξ z.1 z.2/(Complex.I*GLSolvability.vortex w z.2))
    have hn : z.2 ≠ 0 := by intro e; have H := hz.2.1; norm_num [e] at H
    exact (mul_div_cancel₀ _ (mul_ne_zero Complex.I_ne_zero (hw.toGL.vortex_ne_zero hn))).symm
  refine (local_union_smooth isOpen_ball hV hbg.correction.core.smooth hΞ).mono (prod_mono_right ?_)
  intro y hy
  by_cases h : ‖y‖ < 5
  · exact Or.inl (mem_ball_zero_iff.mpr h)
  · exact Or.inr ⟨(by norm_num : (1:ℝ) < 5).trans_le (le_of_not_gt h),mem_ball_zero_iff.mp hy⟩

theorem background_jet_bounds {w : ℝ → ℝ} (hw : IsVortexProfile w) (k : ℕ) :
    ∃ B ≥ 0, ∀ {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
      {K : Set P} {G ε R : ℝ} {T : TubeCoefficients P} {κ Ξ : Family P},
      IsStageScale G ε R K → IsSmallOperator (k+1) G ε K R T →
      IsSmallBackground w (k+1) G ε K R κ Ξ →
      let μ := κ+logFamily w Ξ
      let U := uSet K
      let V := {y : ℝ² | 3 < ‖y‖ ∧ ‖y‖ < R}
      IsSymbol k (B*ε*G) 0 U (ball 0 5) (fun v y ↦ (μ v y).re) ∧
        IsSymbol k (B*ε*G) (-1) U V (fun v y ↦ (μ v y).re) ∧
      (∀ j, IsSymbol k (B*ε*G) 0 U (ball 0 5) (normalDeriv j μ)) := by
  obtain ⟨C,hC,H⟩ := exponent_re_core (a := 0) (b := -1) hw (show k ≤ k+1 by omega)
  obtain ⟨C',hC',H'⟩ := exponent_re_outer (w := w) (a := 0) (b := -1) (show k ≤ k+1 by omega)
  have hn (j : Fin 2) := exponent_normal_core (a := 0) (b := -1) hw (show k+1 ≤ k+1 by rfl) j
  choose L hL hN using hn
  let B := C+C'+L 0+L 1
  have hB : 0 ≤ B := by dsimp [B]; linarith only [hC,hC',hL 0,hL 1]
  refine ⟨B,hB,?_⟩
  intro P _ _ K G ε R T κ Ξ hScale hT hBg
  let d : Input := ⟨P,K,G,ε,R,0,T,κ,Ξ,0,hScale,le_rfl⟩
  have hGood : Good w (k+1) 0 (-1) d :=
    ⟨hT,hBg,field_zero_symbol w (mul_nonneg hScale.scales.2.1.le
      (zero_le_one.trans hScale.scales.1)) _,field_zero_symbol w le_rfl _⟩
  have hSmall : 0 ≤ small d := okSmall d
  have hC₀ : C ≤ B := by dsimp [B]; linarith [hL 0,hL 1]
  have hC₁ : C' ≤ B := by dsimp [B]; linarith [hL 0,hL 1]
  have hC₂ (j : Fin 2) : L j ≤ B := by
    fin_cases j
    · change L 0 ≤ B; dsimp [B]; linarith only [hC,hC',hL 1]
    · change L 1 ≤ B; dsimp [B]; linarith only [hC,hC',hL 0]
  have hm (x : ℝ) (hx : x ≤ B) : x*small d ≤ B*ε*G := by
    have H := mul_le_mul_of_nonneg_right hx hSmall
    change x*(ε*G) ≤ B*(ε*G) at H
    rwa [← mul_assoc B] at H
  exact ⟨(H d hGood).mono le_rfl (hm C hC₀),(H' d hGood).mono le_rfl (hm C' hC₁),
    fun j ↦ (hN j d hGood).mono le_rfl (hm (L j) (hC₂ j))⟩

def mass (w : ℝ → ℝ) (d : Input) (v : ℝ × d.P) (y : ℝ²) : ℝ :=
  Real.exp (2*(exponent w d v y).re)*‖vortexFamily w v y+cutPart d.Ξ v y‖^2

theorem vortex_norm {w : ℝ → ℝ} (hw : IsVortexProfile w) (y : ℝ²) :
    ‖GLSolvability.vortex w y‖ = w ‖y‖ := by
  by_cases hy : y = 0
  · subst y
    simp [GLSolvability.vortex,hw.toGL.apply_zero]
  · exact hw.toGL.norm_vortex_eq hy

theorem outer_mass_bounds {w : ℝ → ℝ} (hw : IsVortexProfile w) {k N : ℕ} (hk : k ≤ N) :
    Estimate (Good w N 0 (-1)) k outer uniform 0 (mass w) ∧
      Estimate (Good w N 0 (-1)) k outer small (-1) (fun d v y ↦ mass w d v y-w ‖y‖^2) := by
  let S := Good w N 0 (-1)
  have hW := outerW_bound (S := S) (m := k) hw
  have hQ : Estimate S k outer uniform 0 (fun _ _ y ↦ w ‖y‖^2) := by
    have H := Estimate.bilinear outer_open (innerSL ℝ (E := ℂ)) hW hW
    refine (H.reindex (fun _ _ ↦ by simp [uniform]) (by norm_num)).congr (fun d hd z hz ↦ ?_)
    change innerSL ℝ (GLSolvability.vortex w z.2) (GLSolvability.vortex w z.2) = w ‖z.2‖^2
    rw [innerSL_apply_apply,real_inner_self_eq_norm_sq,vortex_norm hw]
  have hμ := exponent_re_outer (w := w) (a := 0) (b := -1) hk
  have hPos (d : Input) (_ : S d) : 0 ≤ small d := okSmall d
  have hSmall (d : Input) (_ : S d) : small d ≤ 1 := d.scale.scales.2.2.1
  have hE := (hμ.mono (B := uniform) le_rfl (by norm_num) hPos hSmall).smoothMap outer_open
    (fun x : ℝ ↦ Real.exp (2*x)) (by fun_prop)
  have hE₁ := hμ.real_factor outer_open (r := 2) (by norm_num) hPos hSmall
  have he (d : Input) {v : ℝ × d.P} {y : ℝ²} (hv : v ∈ uSet d.K) (hy : y ∈ outer d) :
      mass w d v y = Real.exp (2*(exponent w d v y).re)*w ‖y‖^2 := by
    have hcut : cutPart d.Ξ v y = 0 :=
      cutPart_outer (V := outer d) (fun z hz ↦ (by norm_num : (2:ℝ) ≤ 3).trans hz.1.le) d.K d.Ξ (x := (v,y)) ⟨hv,hy⟩
    simp only [mass,hcut,add_zero,vortexFamily,vortex_norm hw]
  refine ⟨?_,?_⟩
  · exact ((Estimate.mul_real outer_open hE hQ).reindex (fun _ _ ↦ by simp [uniform]) (by norm_num)).congr
      (fun d _ z hz ↦ (he d hz.1 hz.2).symm)
  · refine ((Estimate.mul_real outer_open hE₁ hQ).reindex
      (fun _ _ ↦ by simp [uniform]) (by norm_num)).congr (fun d _ z hz ↦ ?_)
    change _ = mass w d z.1 z.2-w ‖z.2‖^2
    rw [he d hz.1 hz.2]
    change (Real.exp (2*(exponent w d z.1 z.2).re)-1)*w ‖z.2‖^2 = _
    ring

theorem core_mass_bounds {w : ℝ → ℝ} (hw : IsVortexProfile w) {k N : ℕ} (hk : k ≤ N) :
    Estimate (Good w N 0 (-1)) k core uniform 0 (mass w) ∧
      Estimate (Good w N 0 (-1)) k core small 0 (fun d v y ↦ mass w d v y-w ‖y‖^2) := by
  let S := Good w N 0 (-1)
  have hW := coreW_bound (S := S) (m := k) hw
  have hc := cutPart_bound (core_hyp_Ξ (w := w) (a := 0) (b := -1) hk)
  have hPos (d : Input) (_ : S d) : 0 ≤ small d := okSmall d
  have hSmall (d : Input) (_ : S d) : small d ≤ 1 := d.scale.scales.2.2.1
  have hu := hc.mono (B := uniform) le_rfl le_rfl hPos hSmall
  have hh := hW.add core_open hu
  have hQ : Estimate S k core uniform 0
      (fun d v y ↦ ‖vortexFamily w v y+cutPart d.Ξ v y‖^2) := by
    have H := Estimate.bilinear core_open (innerSL ℝ (E := ℂ)) hh hh
    refine (H.reindex (fun _ _ ↦ by simp [uniform]) (by norm_num)).congr (fun d hd z hz ↦ ?_)
    exact real_inner_self_eq_norm_sq (vortexFamily w z.1 z.2+cutPart d.Ξ z.1 z.2)
  have hQ₁ : Estimate S k core small 0
      (fun d v y ↦ ‖vortexFamily w v y+cutPart d.Ξ v y‖^2-w ‖y‖^2) := by
    have H := Estimate.bilinear core_open (innerSL ℝ (E := ℂ)) hc (hh.add core_open hW)
    refine (H.reindex (fun _ _ ↦ by simp [uniform]) (by norm_num)).congr (fun d hd z hz ↦ ?_)
    let W := GLSolvability.vortex w z.2
    let C := cutPart d.Ξ z.1 z.2
    change innerSL ℝ C (W+C+W) = ‖W+C‖^2 - w ‖z.2‖^2
    rw [← vortex_norm hw z.2]
    change innerSL ℝ C (W+C+W) = ‖W+C‖^2-‖W‖^2
    simp only [innerSL_apply_apply,← real_inner_self_eq_norm_sq,inner_add_left,inner_add_right,
      real_inner_comm W C]
    ring
  have hμ := exponent_re_core (a := 0) (b := -1) hw hk
  have hE := (hμ.mono (B := uniform) le_rfl le_rfl hPos hSmall).smoothMap core_open
    (fun x : ℝ ↦ Real.exp (2*x)) (by fun_prop)
  have hE₁ := hμ.real_factor core_open (r := 2) le_rfl hPos hSmall
  have hP := (Estimate.mul_real core_open hE₁ hQ).reindex (B := small)
    (fun _ _ ↦ by simp [uniform]) (by norm_num : (0:ℝ)+0=0)
  refine ⟨?_,?_⟩
  · exact (Estimate.mul_real core_open hE hQ).reindex
      (fun _ _ ↦ by simp [uniform]) (by norm_num)
  · refine (hP.add core_open hQ₁).congr (fun d hd z hz ↦ ?_)
    change (Real.exp (2*(exponent w d z.1 z.2).re)-1)*‖vortexFamily w z.1 z.2+cutPart d.Ξ z.1 z.2‖^2 +
      (‖vortexFamily w z.1 z.2+cutPart d.Ξ z.1 z.2‖^2-w ‖z.2‖^2) = _
    simp only [mass,uncurry]
    ring

theorem core_cut_jets {w : ℝ → ℝ} {k N : ℕ} (hk : k+1 ≤ N) (j : Direction) :
    Estimate (Good w N 0 (-1)) k core small 0 (J j (fun d ↦ cutPart d.Ξ)) := by
  have H := Estimate.derivative core_open
    (cutPart_bound (core_hyp_Ξ (w := w) (a := 0) (b := -1) hk)) (fun d _ ↦ okSmall d)
    good_tau j
  exact H.order (sub_nonpos.mpr (by positivity)) (fun d _ ↦ okSmall d)

theorem exponent_along_core {w : ℝ → ℝ} (hw : IsVortexProfile w) {k N : ℕ} (hk : k+1 ≤ N) :
    Estimate (Good w N 0 (-1)) k core (fun d ↦ d.G) 0 (J .along (exponent w)) := by
  let S := Good w N 0 (-1)
  have h₁ : Estimate S k core (fun d ↦ d.G) 0 (J .along (fun d ↦ d.κ)) := by
    refine ((Estimate.of_symbol (fun d (hd : S d) ↦ hd.2.1.along.mono
      ((Nat.le_succ k).trans hk) le_rfl)).restrict core_open core_full).congr (fun _ _ _ _ ↦ rfl)
  have hLog := logPart_bound hw (core_hyp_Ξ (w := w) (a := 0) (b := -1) hk)
  have h₂ := Estimate.derivative core_open hLog (fun d _ ↦ okSmall d) good_tau .along
  have h₂' := h₂.mono (q := 0) (B := fun d ↦ d.G) le_rfl (by simp [Direction.normalCount])
    (fun d _ ↦ okSmall d) (fun d _ ↦ d.scale.scales.2.2.1.trans d.scale.scales.1)
  refine (h₁.add core_open h₂').congr (fun d hd z hz ↦ ?_)
  obtain ⟨C,hC,H⟩ := hLog
  exact (D_add d.scale.unique (core_open d) (kappa_smooth core_full d hd) (H d hd).smooth hz.1 hz.2 d.T.τ _).symm

theorem exponent_outer_jets {w : ℝ → ℝ} {k N : ℕ} (hk : k+1 ≤ N) (j : Direction) :
    Estimate (Good w N 0 (-1)) k outer
      (fun d ↦ if j.normalCount = 0 then d.G else small d) 0 (J j (exponent w)) := by
  let S := Good w N 0 (-1)
  have hP := outer_Ξ_phase (w := w) (a := 0) (b := -1) hk
  have hQ := outer_Ξ_amp (w := w) (a := 0) (b := -1) hk
  have hQ' := hQ.order (q := 0) (by norm_num) (fun d _ ↦ okSmall d)
  let L : ℝ →L[ℝ] ℂ := Complex.I • Complex.ofRealCLM
  have hΨ : Estimate S (k+1) outer small 0 (fun d ↦ psiFamily w d.Ξ) := by
    refine ((hP.linear outer_open Complex.ofRealCLM).add outer_open (hQ'.linear outer_open L)).congr
      (fun d _ z _ ↦ ?_)
    change ((psiFamily w d.Ξ z.1 z.2).re : ℂ) + Complex.I*((psiFamily w d.Ξ z.1 z.2).im : ℂ) = _
    simp only [uncurry]
    simpa [mul_comm] using Complex.re_add_im (psiFamily w d.Ξ z.1 z.2)
  have hLog := log_outer w hΨ
  have h₁ : Estimate S k outer (fun d ↦ if j.normalCount = 0 then d.G else small d) 0
      (J j (fun d ↦ d.κ)) := by
    cases j with
    | along =>
      have H := Estimate.of_symbol (fun d (hd : S d) ↦ hd.2.1.along.mono ((Nat.le_succ k).trans hk) le_rfl)
      simp only [Direction.normalCount,ite_true]
      exact (H.restrict outer_open outer_full).congr (fun _ _ _ _ ↦ rfl)
    | time =>
      have H := Estimate.of_symbol (fun d (hd : S d) ↦ (hd.2.1.param d.T.τ (good_tau d hd)).mono
        ((Nat.le_succ k).trans hk) le_rfl)
      simp only [Direction.normalCount,ite_true]
      exact (H.restrict outer_open outer_full).congr (fun _ _ _ _ ↦ rfl)
    | normal i =>
      simpa only [Direction.normalCount,Nat.one_ne_zero,ite_false] using
        kappa_normal (w := w) (a := 0) (b := -1) outer_open outer_full ((Nat.le_succ k).trans hk) i
  have h₂ := Estimate.derivative outer_open hLog (fun d _ ↦ okSmall d) good_tau j
  have h₂' := h₂.mono (q := 0) (B := fun d ↦ if j.normalCount = 0 then d.G else small d) le_rfl
    (sub_nonpos.mpr (by positivity)) (fun d _ ↦ okSmall d)
    (fun d _ ↦ by split <;> first | exact d.scale.scales.2.2.1.trans d.scale.scales.1 | rfl)
  refine (h₁.add outer_open h₂').congr (fun d hd z hz ↦ ?_)
  obtain ⟨C,hC,H⟩ := hLog
  exact (D_add d.scale.unique (outer_open d) (kappa_smooth outer_full d hd) (H d hd).smooth hz.1 hz.2 d.T.τ _).symm

theorem exponent_real_outer_jets {w : ℝ → ℝ} (hw : IsVortexProfile w) {k N : ℕ} (hk : k+1 ≤ N) (j : Direction) :
    Estimate (Good w N 0 (-1)) k outer small (-1)
      (fun d v y ↦ ((J j (exponent w) d v y).re : ℂ)) := by
  let L : ℂ →L[ℝ] ℂ := Complex.ofRealCLM.comp Complex.reCLM
  have H := exponent_re_outer (w := w) (a := 0) (b := -1) hk
  have h := H.linear outer_open Complex.ofRealCLM
  have H' := Estimate.derivative outer_open h (fun d _ ↦ okSmall d) good_tau j
  refine (H'.order (sub_le_self _ (by positivity)) (fun d _ ↦ okSmall d)).congr (fun d hd z hz ↦ ?_)
  have hf : Smooth d.K (outer d) (exponent w d) :=
    (kappa_smooth outer_full d hd).add (logFamily_smooth hw (outer_open d)
      ((background_smooth hw hd.2.1).mono (prod_mono_right (outer_full d))))
  exact D_linear L d.scale.unique (outer_open d) hf hz.1 hz.2 d.T.τ j

end GPFilament.WaveResidual
