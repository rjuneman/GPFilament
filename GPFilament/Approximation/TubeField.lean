/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.TubeCutoff
public import GPFilament.Approximation.TransferSymbolInverse

/-! # Gluing fields across the overlap of a moving tube and its exterior -/

@[expose] public noncomputable section

open Set Metric Function Filter
open scoped ContDiff Topology

namespace GPFilament

open TubeCutoff TransferSymbol

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "Fiber" => ℝ × ℝ²

private theorem eq_period_rep {E : Type*} {L : ℝ} (hL : 0 < L) {f : ℝ → E}
    (hf : Periodic f L) (s : ℝ) : f (toIcoMod hL 0 s) = f s :=
  ((hf.zsmul (toIcoDiv hL 0 s)) (toIcoMod hL 0 s)).symm.trans
    (congrArg f (toIcoMod_add_toIcoDiv_zsmul hL 0 s))

private theorem unscale_normal {ε : ℝ} (hε : 0 < ε) (z : ℝ²) :
    ε • (ε⁻¹ • z) = z ∧ ε * ‖ε⁻¹ • z‖ = ‖z‖ := by
  have he : ε • (ε⁻¹ • z) = z := by rw [smul_smul,mul_inv_cancel₀ hε.ne',one_smul]
  exact ⟨he,by simpa only [norm_smul,Real.norm_of_nonneg hε.le] using congrArg norm he⟩

set_option maxHeartbeats 850000 in
/-- A7: a field on the whole space from a field `u` in the tube and a field `V` outside, which agree where both are defined. The field `u` is written in the variables of the core. -/
theorem tube_field {P E : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup E] [NormedSpace ℝ E] {L m : ℝ} (hL : 0 < L) (hm : 0 < m) (M : ℕ → ℝ) :
    ∃ d > 0, ∀ {ε r R : ℝ} {K : Set P} {lam : P → ℝ} {γ e₁ e₂ : ℝ → P → ℝ³} {u : ℝ × P → ℝ² → E} {V : ℝ³ → P → E}, 0 < ε → 0 ≤ r → r < R → ε * R ≤ d → Convex ℝ K → UniqueDiffOn ℝ K →
      IsTubeFamily L 3 M m K lam γ e₁ e₂ → ContDiffOn ℝ ∞ (uncurry u) ((univ ×ˢ K) ×ˢ Metric.ball 0 R) → (∀ s, ∀ v ∈ K, ∀ y ∈ Metric.ball 0 R, u (s + L, v) y = u (s, v) y) →
      ContDiffOn ℝ ∞ (uncurry V) {p | p.2 ∈ K ∧ ∀ s, ε * r < ‖p.1 - γ s p.2‖} →
      (∀ s, ∀ v ∈ K, ∀ y : ℝ², r < ‖y‖ → ‖y‖ < R → V (tubePoint (γ · v) (e₁ · v) (e₂ · v) s (ε • y)) v = u (s, v) y) →
      ∃ U : ℝ³ → P → E, ContDiffOn ℝ ∞ (uncurry U) (univ ×ˢ K) ∧ (∀ s, ∀ v ∈ K, ∀ y ∈ Metric.ball 0 R, U (tubePoint (γ · v) (e₁ · v) (e₂ · v) s (ε • y)) v = u (s, v) y) ∧
        ∀ v ∈ K, ∀ x, (∀ s, ε * r < ‖x - γ s v‖) → U x v = V x v := by
  obtain ⟨d₀,hd₀,hRadius⟩ := uniform_radius (P := P) hL hm M
  obtain ⟨d₁,hd₁,hd₁',B,hInv⟩ := tube_deriv_invertible (P := P) hL hm M
  let d := min d₀ d₁
  refine ⟨d,lt_min hd₀ hd₁,?_⟩
  intro ε r R K lam γ e₁ e₂ u V hε hr hR hd hK hKu hF hu hper hV hoverlap
  classical
  let a := ε*R
  have ha₀ : 0 < a := mul_pos hε (hr.trans_lt hR)
  have ha₀' : a ≤ d₀ := hd.trans (min_le_left _ _)
  have ha₁ : a ≤ d₁ := hd.trans (min_le_right _ _)
  let S : Set (ℝ³ × P) := univ ×ˢ K
  let A : Set Fiber := Ico 0 L ×ˢ ball 0 a
  let distAxis (x : ℝ³) (v : P) := infDist x (range (γ · v))
  let X (v : P) := uncurry (tubePoint (γ · v) (e₁ · v) (e₂ · v))
  have hrad (v : P) (hv : v ∈ K) : IsTubeRadius L (γ · v) a :=
    hRadius (by norm_num) hKu hF v hv a ⟨ha₀,ha₀'⟩
  have hbij (v : P) (hv : v ∈ K) : BijOn (X v) A {x | distAxis x v < a} :=
    tubePoint_bijOn (hF.framed v hv) hL (hF.periodic v hv).1 (hrad v hv)
  have hrep (x : ℝ³) (v : P) (hv : v ∈ K) (hx : distAxis x v < a) :
      ∃ q ∈ A, X v q = x := (hbij v hv).surjOn hx
  let U (x : ℝ³) (v : P) : E := if hv : v ∈ K then
      if hx : distAxis x v < a then
        let q := (hrep x v hv hx).choose
        u (q.1,v) (ε⁻¹ • q.2)
      else V x v
    else V x v
  have hU (x : ℝ³) (v : P) (hv : v ∈ K) (hx : distAxis x v < a) :
      U x v = u ((hrep x v hv hx).choose.1,v) (ε⁻¹ • (hrep x v hv hx).choose.2) := by
    simp only [U,dite_eq_left hv,dite_eq_left hx]
  have hchart (s : ℝ) (v : P) (hv : v ∈ K) (y : ℝ²) (hy : y ∈ ball 0 R) :
      U (tubePoint (γ · v) (e₁ · v) (e₂ · v) s (ε • y)) v = u (s,v) y := by
    let x := X v (s,ε • y)
    let s₀ := toIcoMod hL 0 s
    have hz : ε • y ∈ ball (0:ℝ²) a := by
      rw [mem_ball_zero_iff,norm_smul,Real.norm_of_nonneg hε.le]
      exact mul_lt_mul_of_pos_left (mem_ball_zero_iff.mp hy) hε
    have hXper : Periodic (fun w : ℝ ↦ X v (w,ε • y)) L := fun w ↦ by
      change tubePoint (γ · v) (e₁ · v) (e₂ · v) (w+L) (ε • y) =
        tubePoint (γ · v) (e₁ · v) (e₂ · v) w (ε • y)
      have ⟨hγ,h₁,h₂⟩ := hF.periodic v hv
      simp only [tubePoint,hγ w,h₁ w,h₂ w]
    have hX : X v (s₀,ε • y) = x := eq_period_rep hL hXper s
    have hs₀ : (s₀,ε • y) ∈ A := ⟨toIcoMod_mem_Ico' hL s,hz⟩
    have hx : distAxis x v < a := hX ▸ (hbij v hv).mapsTo hs₀
    have hq := (hrep x v hv hx).choose_spec
    have hqE : (hrep x v hv hx).choose = (s₀,ε • y) :=
      (hbij v hv).injOn hq.1 hs₀ (hq.2.trans hX.symm)
    change U x v = _
    rw [hU x v hv hx,hqE]
    change u (s₀,v) (ε⁻¹ • (ε • y)) = u (s,v) y
    rw [smul_smul,inv_mul_cancel₀ hε.ne',one_smul]
    exact eq_period_rep hL (f := fun t ↦ u (t,v) y) (fun t ↦ hper t v hv y hy) s
  have hext (v : P) (hv : v ∈ K) (x : ℝ³) (he : ∀ s, ε*r < ‖x - γ s v‖) : U x v = V x v := by
    by_cases hx : distAxis x v < a
    · let q := (hrep x v hv hx).choose
      obtain ⟨hq,hX⟩ := (hrep x v hv hx).choose_spec
      change q ∈ A at hq
      change X v q = x at hX
      let y : ℝ² := ε⁻¹ • q.2
      obtain ⟨hez,hen⟩ := unscale_normal hε q.2
      have hy : ‖y‖ < R := by
        apply (mul_lt_mul_iff_right₀ hε).mp
        change ε * ‖ε⁻¹ • q.2‖ < a
        rw [hen]
        exact mem_ball_zero_iff.mp hq.2
      have hN : ‖x - γ q.1 v‖ = ‖q.2‖ := by
        rw [← hX]
        change ‖tubePoint (γ · v) (e₁ · v) (e₂ · v) q.1 q.2 - γ q.1 v‖ = _
        rw [tubePoint,show γ q.1 v + q.2 0 • e₁ q.1 v + q.2 1 • e₂ q.1 v - γ q.1 v =
          q.2 0 • e₁ q.1 v + q.2 1 • e₂ q.1 v by abel]
        exact (hF.framed v hv).normal_norm q.1 q.2
      have hry : r < ‖y‖ := (mul_lt_mul_iff_right₀ hε).mp (hen.symm.subst ((he q.1).trans_eq hN))
      rw [hU x v hv hx]
      have h := (hoverlap q.1 v hv y hry hy).symm
      change u (q.1,v) y = V (X v (q.1,ε • y)) v at h
      rw [show ε • y = q.2 from hez] at h
      exact h.trans (congrArg (V · v) hX)
    · simp only [U,dite_eq_left hv,dite_eq_right hx]
  refine ⟨U,?_,hchart,hext⟩
  let G := tubeMap γ e₁ e₂
  let D := tubeDomain a
  obtain ⟨C,hC,hForward⟩ := tubeMap_jet (P := P) 3 M (ha₁.trans hd₁')
  obtain ⟨_,_,hLocal⟩ := local_inverse_jet (P := P) (H := Fiber) (X := ℝ³) 2 (D := B) hC
  have hOpen : IsOpen D := isOpen_univ.prod isOpen_ball
  have hConvex : Convex ℝ D := convex_univ.prod (convex_ball _ _)
  have hInv' := shrink_inverse ha₁ (hInv (by norm_num) hKu hF)
  have hG := hForward hKu hF
  intro p hp
  by_cases hx : distAxis p.1 p.2 < a
  · obtain ⟨q,hq,hX⟩ := hrep p.1 p.2 hp.2 hx
    have hFwd : forward G (q,p.2) = p := Prod.ext hX rfl
    obtain ⟨O,hO,hpO,I,_,hIM,hI,hIE,_⟩ := hLocal hOpen hConvex hK hKu
      (show q ∈ D from ⟨mem_univ _,hq.2⟩) hp.2 hG hInv'
    rw [hFwd] at hpO
    let S' := O ∩ S
    have hp' : p ∈ S' := ⟨hpO,hp⟩
    let J (w : Fiber × P) : (ℝ × P) × ℝ² := ((w.1.1,w.2),ε⁻¹ • w.1.2)
    have hJ : ContDiff ℝ ∞ J := (contDiff_fst.fst.prodMk contDiff_snd).prodMk
      (contDiff_fst.snd.const_smul ε⁻¹)
    have hJM : MapsTo J (D ×ˢ K) ((univ ×ˢ K) ×ˢ ball 0 R) := by
      intro w hw
      refine ⟨⟨mem_univ _,hw.2⟩,mem_ball_zero_iff.mpr ((mul_lt_mul_iff_right₀ hε).mp ?_)⟩
      change ε * ‖ε⁻¹ • w.1.2‖ < a
      rw [(unscale_normal hε w.1.2).2]
      exact mem_ball_zero_iff.mp hw.1.2
    have hSmooth : ContDiffOn ℝ ∞ (uncurry u ∘ J ∘ I) S' :=
      (hu.comp hJ.contDiffOn hJM).comp hI hIM
    have hEq : EqOn (uncurry U) (uncurry u ∘ J ∘ I) S' := by
      intro w hw
      have hI' := hIM hw
      have hY := (hJM hI').2
      have hv : (I w).2 = w.2 := congrArg Prod.snd (hIE w hw)
      have hx' : X (I w).2 (I w).1 = w.1 := congrArg Prod.fst (hIE w hw)
      have H := hchart (I w).1.1 (I w).2 hI'.2 (ε⁻¹ • (I w).1.2) hY
      change U (X (I w).2 ((I w).1.1, ε • (ε⁻¹ • (I w).1.2))) (I w).2 = _ at H
      rw [(unscale_normal hε (I w).1.2).1] at H
      rw [hx',hv] at H
      change U w.1 w.2 = u ((I w).1.1,(I w).2) (ε⁻¹ • (I w).1.2)
      rw [hv]
      exact H
    exact ((hSmooth.congr hEq) p hp').congr_set (by
      filter_upwards [hO.mem_nhds hpO] with w hw
      exact ⟨fun h ↦ h.2,fun h ↦ ⟨hw,h⟩⟩)
  · have hfar (s : ℝ) : ε*r < ‖p.1 - γ s p.2‖ := by
      refine (mul_lt_mul_of_pos_left hR hε).trans_le ((le_of_not_gt hx).trans ?_)
      exact (infDist_le_dist_of_mem (mem_range_self s)).trans_eq (dist_eq_norm _ _)
    obtain ⟨O,hO,hpO,hO'⟩ := separated_neighborhood hL hF.curve.smooth
      (fun v hv ↦ (hF.periodic v hv).1) (p := p) hp.2 hfar
    have hEq : EqOn (uncurry U) (uncurry V) (S ∩ O) :=
      fun w hw ↦ hext w.2 hw.1.2 w.1 (hO' w hw)
    have hLocalV := hV.mono (show S ∩ O ⊆ {p | p.2 ∈ K ∧ ∀ s, ε*r < ‖p.1 - γ s p.2‖} from
      fun w hw ↦ ⟨hw.1.2,hO' w hw⟩)
    exact ((hLocalV.congr hEq) p ⟨hp,hpO⟩).congr_set (by
      filter_upwards [hO.mem_nhds hpO] with w hw
      exact ⟨fun h ↦ h.1,fun h ↦ ⟨h,hw⟩⟩)

set_option maxHeartbeats 600000 in
/-- A7: the cutoff at the core. It depends only on the distance from the curve, is `matchingCutoff 8` in the variables of the core, and is 1 near every zero of a field that does not
vanish at the distance `6ε` or more from the curve. -/
theorem core_cutoff {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {L m : ℝ} (hL : 0 < L) (hm : 0 < m) (M : ℕ → ℝ) :
    ∃ d > 0, ∀ {ε R : ℝ} {K : Set P} {lam : P → ℝ} {γ e₁ e₂ : ℝ → P → ℝ³}, 0 < ε → 8 ≤ R → ε * R ≤ d → Convex ℝ K → UniqueDiffOn ℝ K → IsTubeFamily L 3 M m K lam γ e₁ e₂ →
      ∃ χ : ℝ³ → P → ℝ, ContDiffOn ℝ ∞ (uncurry χ) (univ ×ˢ K) ∧ (∀ s, ∀ v ∈ K, ∀ y ∈ Metric.ball 0 R, χ (tubePoint (γ · v) (e₁ · v) (e₂ · v) s (ε • y)) v = matchingCutoff 8 y) ∧
        (∀ v ∈ K, ∀ x, (∀ s, 8 * ε ≤ ‖x - γ s v‖) → χ x v = 0) ∧
        ∀ U : ℝ³ → P → ℂ, (∀ v ∈ K, ∀ x, (∀ s, 6 * ε ≤ ‖x - γ s v‖) → U x v ≠ 0) → ∀ x, ∀ v ∈ K, U x v = 0 → ∀ᶠ p in 𝓝[univ ×ˢ K] (x, v), uncurry χ p = 1 := by
  obtain ⟨d₀,hd₀,hTube⟩ := tube_field (P := P) (E := ℝ) hL hm M
  obtain ⟨d₁,hd₁,hRadius⟩ := uniform_radius (P := P) hL hm M
  refine ⟨min d₀ d₁,lt_min hd₀ hd₁,?_⟩
  intro ε R K lam γ e₁ e₂ hε hR hd hK hKu hF
  let u (_ : ℝ × P) := matchingCutoff 8
  have hu : ContDiffOn ℝ ∞ (uncurry u) ((univ ×ˢ K) ×ˢ ball 0 R) :=
    ((Matching.cutoff_smooth 8).comp contDiff_snd).contDiffOn
  obtain ⟨χ,hχ,hχtube,hχext⟩ := hTube (r := 15/2) (V := (0 : ℝ³ → P → ℝ)) hε (by norm_num)
    (by linarith) (hd.trans (min_le_left _ _)) hK hKu hF hu (fun _ _ _ _ _ ↦ rfl)
    contDiffOn_const (fun _ _ _ y hy _ ↦ (Matching.cutoff_zero (by norm_num)
      (by linarith : 15/16 * (8:ℝ) ≤ ‖y‖)).symm)
  refine ⟨χ,hχ,hχtube,fun v hv x hx ↦ hχext v hv x (fun s ↦ ?_),?_⟩
  · exact (show ε*(15/2) < 8*ε by linarith).trans_le (hx s)
  · intro U hn x v hv hz
    obtain ⟨s,hs⟩ : ∃ s, ‖x - γ s v‖ < 6*ε := by
      by_contra! h
      exact hn v hv x h hz
    have hNear (q : ℝ³ × P) (hq : q.2 ∈ K) (hdist : ‖q.1 - γ s q.2‖ < 7*ε) : χ q.1 q.2 = 1 := by
      have hr := hRadius (by norm_num) hKu hF q.2 hq (ε*R)
        ⟨mul_pos hε (by linarith),hd.trans (min_le_right _ _)⟩
      have h7 : 7*ε < ε*R := by nlinarith
      have hx : infDist q.1 (range (γ · q.2)) < ε*R :=
        (infDist_le_dist_of_mem (mem_range_self s)).trans_lt (by rw [dist_eq_norm]; exact hdist.trans h7)
      have hFr := hF.framed q.2 hq
      have hp := hF.periodic q.2 hq
      obtain ⟨w,hw,he⟩ := (tubePoint_bijOn hFr hL hp.1 hr).surjOn hx
      change tubePoint (γ · q.2) (e₁ · q.2) (e₂ · q.2) w.1 w.2 = q.1 at he
      let y : ℝ² := ε⁻¹ • w.2
      obtain ⟨hz',hN⟩ := unscale_normal hε w.2
      have hy : y ∈ ball 0 R := by
        apply mem_ball_zero_iff.mpr
        apply (mul_lt_mul_iff_right₀ hε).mp
        change ε * ‖ε⁻¹ • w.2‖ < ε*R
        rw [hN]
        exact mem_ball_zero_iff.mp hw.2
      have H := hχtube w.1 q.2 hq y hy
      rw [show ε • y = w.2 from hz',he] at H
      rw [H]
      apply Matching.cutoff_one (by norm_num)
      have hD := chart_distance hL hFr hp hr w.1 (mem_ball_zero_iff.mp hw.2)
      rw [he] at hD
      have hle : ‖w.2‖ < 7*ε := hD.symm ▸ ((infDist_le_dist_of_mem (mem_range_self s)).trans_lt
        (by rwa [dist_eq_norm]))
      apply le_of_lt
      apply (mul_lt_mul_iff_right₀ hε).mp
      change ε*‖ε⁻¹ • w.2‖ < ε*(7/8*8)
      rw [hN]
      linarith
    let S : Set (ℝ³ × P) := univ ×ˢ K
    have hLift : ContinuousOn (fun q : ℝ³ × P ↦ γ s q.2) S :=
      hF.curve.smooth.continuousOn.comp (continuous_const.prodMk continuous_snd).continuousOn
        (fun q hq ↦ ⟨mem_univ _,hq.2⟩)
    have hc : ContinuousOn (fun q : ℝ³ × P ↦ ‖q.1 - γ s q.2‖) S :=
      (continuous_fst.continuousOn.sub hLift).norm
    have hloc : ∀ᶠ q in 𝓝[S] (x,v), ‖q.1 - γ s q.2‖ < 7*ε :=
      (hc (x,v) ⟨mem_univ _,hv⟩).tendsto (Iio_mem_nhds (by linarith [hs] : ‖x-γ s v‖ < 7*ε))
    filter_upwards [self_mem_nhdsWithin,hloc] with q hq hq'
    exact hNear q hq.2 hq'

end GPFilament

end
