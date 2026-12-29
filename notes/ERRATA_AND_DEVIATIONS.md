# Errata and deviations

This file compares the formalisation with del Pino, Juneman, Musso, Wei, *On the vortex filament
conjecture for the Gross–Pitaevskii equation*,
[arXiv:2609.13078v1](https://arxiv.org/abs/2609.13078v1). It has four parts.

1. **Errata** (E-1 to E-3): places where the paper is wrong as printed.
2. **Five expository points**: places where the paper's argument is sound but a detail is left open.
3. **Statements**: where the statements in `GPChallenge.lean` differ from the paper's.
4. **Proofs**: where the Lean proofs take a different route from the paper.

Parts 3 and 4 describe choices made for the formalisation, not corrections. Theorem, lemma and
equation numbers are those of version 1. Line numbers refer to `filament_dynamics_final.tex` in its
[source](https://arxiv.org/src/2609.13078v1). `BLUEPRINT.md` gives the details node by node.

**State on 28 December 2026.** Both main theorems are proved (`vortex_filament`,
`vortex_filament_refined`, in `GPSolution.lean`), and all 105 nodes of the blueprint. The variations of the
initial curve in Theorem 3 (nodes A10 and A11) are proved for families of initial curves, each with its own
construction (item 48); the main theorems do not use them. In Part 4, *proved* means that the Lean proof exists.

---

## Part 1: Errata

**None of them affects Theorems 1–4, the refined motion law or the frozen statements in
`GPChallenge.lean`.** One display in a numbered statement, (5.60), is false without the range of
`x` that is intended. The others concern proofs.

| Id | Location | Printed | Corrected | Node |
|---|---|---|---|---|
| E-1 | Proof of Lemma 3.1, lines 909–914 | `∫_{∂Σ} K × dℓ = −∫_Σ (∇K + (div K) I) n dΣ` | `∫_{∂Σ} K × dℓ = ∫_Σ ((div K) I − (DK)ᵀ) n dΣ` | P1 |
| E-2 | Proof of Lemma 5.3, (5.22), lines 4725–4728; used again in lines 4818–4825 | `ψ₂⁰ = z₁,₀ ∫_r^R w²s 𝔤₂⁰ z₂,₀ + z₂,₀ ∫₀^r w²s 𝔤₂⁰ z₁,₀` | `ψ₂⁰ = −z₁,₀ ∫_r^R w²s 𝔤₂⁰ z₂,₀ − z₂,₀ ∫₀^r w²s 𝔤₂⁰ z₁,₀` | I3 |
| E-3 | Lemma 5.4, (5.60), lines 5629–5634 | `\|∇φ\| ≤ C⟨x⟩⁻³` and `\|∂_tφ\| ≤ C⟨x⟩⁻³`, no range of `x` | the same for `\|x\| ≥ R₀`, with `R₀` fixed | I6 |

### E-1: the surface Stokes identity in Lemma 3.1

**Printed:** `∫_{∂Σ} K × dℓ = −∫_Σ (∇_y K + (div_y K) I) n dΣ`.

**Corrected:** `∫_{∂Σ} K × dℓ = ∫_Σ ((div K) I − (DK)ᵀ) n dΣ`, where `(DK)_{ij} = ∂_j K_i`.

**Check.** Take `K(y) = y` on the unit disc with normal `e₃`. On the boundary `y × dℓ = e₃ dθ`, so
the left side is `2π e₃`. Here `∇K = I` and `div K = 3`. The printed right side is `−4π e₃`; the
corrected one is `(3 − 1)π e₃ = 2π e₃`.

**Impact.** None. The identity is applied only to `K_x(y) = (x − y)/|x − y|³`, for which
`div_y K_x = 0` and `DK_x` is symmetric. Both forms then give `−∫_Σ ∇_y K_x n dΣ`, so (3.7) and its
orientation are right.

### E-2: the sign of the amplitude in mode zero, (5.22)

**Derivation.** Put `p = w²r` and `L u = p⁻¹(p u')' − 2w²u`, so that the equation is
`L ψ₂⁰ = 𝔤₂⁰`. The solutions `z₁,₀`, `z₂,₀` of the cited Lemma 2.2 are normalised by
`p(z₁,₀' z₂,₀ − z₁,₀ z₂,₀') = 1`. Write the printed formula as `u = z₁,₀ A + z₂,₀ B`, with
`A' = −p 𝔤₂⁰ z₂,₀` and `B' = p 𝔤₂⁰ z₁,₀`.

1. `z₁,₀ A' + z₂,₀ B' = 0`, so `u' = z₁,₀' A + z₂,₀' B`.
2. `L u = z₁,₀' A' + z₂,₀' B' = p 𝔤₂⁰ (z₁,₀ z₂,₀' − z₁,₀' z₂,₀) = −𝔤₂⁰`.

So the printed formula solves the equation with `−𝔤₂⁰`. A numerical test with the computed profile
and a Gaussian source gives `L u / 𝔤₂⁰ = −1.0000` at three radii.

**Impact.** None on Lemma 5.3, because its bound (5.20) does not see the sign of the source. The
later sentence that (5.22) solves the mode equation exactly (lines 4818–4825) needs the corrected
sign. The same sign error occurs in the paper cited there (E-3 in the
[errata of GLSolvability](https://github.com/rjuneman/GLSolvability/blob/main/notes/ERRATA_AND_DEVIATIONS.md)).
GLSolvability uses the corrected formula. The Lean proof of node M1 does not need it: it bounds the
amplitude with a barrier.

### E-3: the range of `x` in Lemma 5.4, (5.60)

**Printed.** The expansion of `φ` as `|x| → ∞` is followed by "Consequently,
`|∇_xφ(x, t)| ≤ C⟨x⟩⁻³`, `|∂_tφ(x, t)| ≤ C⟨x⟩⁻³`", without a range of `x`.

**Why it fails for all `x`.** Near `Γ_t` the phase gradient grows like the inverse of the distance
to `Γ_t` ((3.13)), and `∂_tφ` has a pole there as well where the normal velocity is not zero
((3.16)). The left sides are therefore unbounded on bounded sets.

**Corrected.** Fix `R₀` such that every `Γ_t`, `0 ≤ t ≤ T`, lies in the ball of radius `R₀/2`. Both
bounds hold for `|x| ≥ R₀`. They also hold outside any fixed tube around `Γ_t`, with a constant that
depends on the tube.

**Impact.** None. The display is cited once, in the proof of Lemma 5.4 itself and for large `|x|`.
The estimate (5.61), which follows it, is stated outside the fixed tube.

**In Lean.** *Proved* in the corrected form, for `|x| ≥ 2ϱ`, where the curves lie in the ball of radius
`ϱ`, with all derivatives and uniformly for bounded families: `far_field`, and
`far_field_constant_area` for the derivatives in time (node I6).

---

## Part 2: Five expository points

### §6.7, Lemma 6.4: the size of the old modulation defect

The increment `g_k` of the curve solves (6.42), so it removes the whole defect `D_k`: the trace of the
newest wave and the older part `D_k⁻`. The inner corrections of the stage `k` have already
compensated `D_k⁻` in the tube. After the curve has moved, `D_k⁻` therefore appears in the residual
with the size `ε D_k⁻`, up to logarithms. The proof (lines 6933–6935) gives `D_k⁻ = O(εA_{k−1}Λ_ε^C)`.
This leaves `ε²A_{k−1}`, and with `A_{k−1} ≤ ε^{−1/4}A_k` that can be larger by the factor `ε^{−1/4}`
than the error `O_m(ε²A_k)` which is stated for the velocity source (lines 6973–6975).

The exact formula (6.46) gives more than (6.47). Both of its integrals contain, besides `g_k`, a factor
of the size `ε^{5/4}` up to logarithms, namely `z_k − z_*`, `g_k` or a derivative of `A^{(k)}`. Hence
`D_{k+1}⁻ = O(ε^{5/4}A_kΛ_ε^C)`, so `D_k⁻ = O(εA_kΛ_ε^C)`, and the stated error is right. The lemma is not
affected. *Proved* with this bound: it is a property of every stage (`IsStageBase.rest`, node A7).

### §8.6, (8.52): the bound `|N_t| ≤ C`

For the time derivative of the Gram matrix `N` the paper (lines 9022–9024) refers to the identity in
Lemma 8.8, which is stated and proved later. It adds that one can also differentiate the
determinant.

The reference is not circular: the proof of Lemma 8.8 uses (8.31), (8.35) and (8.50), but not
(8.52). Up to 27 December 2026 the blueprint called it circular; that was too strong. To keep the
order of the proofs linear, the formalisation takes the second way. With
`τ_i = √j₀ ρ e^{i(θ+α)}(f_i + i p_i)` the common phase drops out, and
`N₁₂ = ∫ j₀ρ²(p₂f₁ − f₂p₁) dy` is differentiated directly. *Proved* (node L8, `lift_gram`).

### §8.8, Lemma 8.8: a term in the sum of the radial integrals

With the envelopes of the proof (lines 9833–9843) the term `α_t p_b²` of (8.80) contributes
`Λ_ε^P ε ∫₁^R r⁻² r dr = Λ_ε^P ε log R`. The sum in lines 9856–9859 lists `ε` and `ε² log R`, but not
`ε log R`. Since `log R ≤ CΛ_ε`, a larger power `P` absorbs the term, and the sum is still `o(1)`. The
lemma is not affected. *Proved* (node L11, `material_connection`): the value is bounded with the
weight `r⁻³`, the derivative with `r⁻³ + ε^{1/8} r⁻² + ε^{9/8} r⁻¹`, and both integrals are bounded.

### §8.8, Lemma 8.9: the drift along the filament in (8.81)

The bound (8.81) allows the loss `C c_ε ‖β‖²`, without a further factor `Λ_ε`. For `h = 𝒯β` the form
contains the term `D_∥ ∫ β'·𝕁β`, where `D_∥ = 2∇_∥Θ − c_ε Y_∥` is the drift along the filament. By (8.55)
and Young's inequality it costs `C D_∥² ‖β‖²`. The proof (lines 9900–9908) speaks only of longitudinal
derivatives of the background. For the drift itself the paper states `|D^σ| ≤ CεΛ_ε` (line 10130), and
with this the loss would be `C c_ε Λ_ε ‖β‖²`.

The better bound `D_∥ = O(ε)` holds near the filament, so (8.81) is not affected. By (4.5) the tangential velocity has mean
zero, and by (4.4) its derivative contains only `K·V_ε`. The leading part of `V_ε` is `𝐭 × K`, which is
orthogonal to `K`, so the tangential velocity is `O(1/Λ_ε)`. At distance `r` the rotation of the
frame adds `O(ε²Λ_ε r)`, which the decay of the translation amplitude absorbs. *Proved*:
the bound `|D_∥| ≤ K(ε + c_ε r)` is a property of the background (`alongDrift` in `IsLiftBackground`), the
last stage has it (`terminal_background`, node L6), and (8.81) follows (`static_diagonal_lower`, node
L15). Lemma 8.6 (node L7) needs only `O(ε^{7/8})`.

### §9, Corollary 9.1: "by density"

The proof (lines 10773–10774) reduces to smooth `F` and `Φ`: "the general result then follows by
density". It does not say in which topology. The norm in (9.1) is that of `L^∞_t H^m_X`, and smooth
forcings are not dense in it. For example, let `F` be `0` before some time and a fixed unit vector of
`H^m` after it; every forcing that is continuous in time has distance at least `1/2` from `F`.

The argument works with a weaker topology. Approximate `F` in `L¹_t H^m_X` by smooth forcings whose
supremum norms stay bounded by that of `F`. At fixed `ε` the solutions converge in `C_t H^m_X`, by
Duhamel's formula, and the bound passes to the limit. The end of the proof of Theorem 4 (lines
10530–10539) argues in this way for `m = 1`.

In Lean the case `m = 1` is *proved* (nodes S6 and L18). Corollary 9.1 is
formalised for smooth forcings only (node F1), because its use in Proposition 9.2 needs no others.

---

## Part 3: How the statements differ from the paper

1. **The flow.** The assumptions of Theorem 1 are collected in `IsAdmissibleFlow`: `L > 0`, `T > 0`,
   a map that is smooth on `𝕋_L × [0, T]` up to the end points, embedded and parametrised by
   arclength for each `t`, with `γ_t = γ_s × γ_ss`. Time derivatives at `0` and `T` are one-sided.
2. **The tube radius.** The paper fixes one radius `ρ₀` for which the normal coordinates exist
   uniformly in time. Here `ρ₀` is any number with the following property: for each `x` at distance
   less than `ρ₀` from the curve there is exactly one `s ∈ [0, L)` such that `|x − γ(s, t)| < ρ₀` and
   `x − γ(s, t)` is orthogonal to `γ_s(s, t)`. The theorem holds for each such `ρ₀`. Node G2 proves
   that one exists.
3. **The profile.** The paper takes `w` from the literature. Here `w` is any function that
   satisfies `IsVortexProfile`: the equation for `r > 0`, where `w` is `C²`, continuity at `0`,
   `w(0) = 0` and `w → 1`.
   GLSolvability proves that there is exactly one, and that it is positive.
4. **Theorem 1.**
   - The threshold also satisfies `ε₀ < e⁻²`, as in Theorem 2.
   - "Degree one" is stated on the normal plane of the zero curve: `y = 0` is an isolated zero, and
     the argument increases by `2π` on every small circle around it.
   - The remainder in the core is `u_ε − e^{iβ_ε}W` instead of `r_ε = e^{−iβ_ε}u_ε − W`. The two have
     the same `C¹` norm.
   - The real phase `β_ε(·, t)` is `L`-periodic. The paper asks for a real-valued phase and a periodic
     frame, and does not say that the phase itself is periodic.
   - "Locally uniformly away from the filament" is stated for compact sets `D ⊂ ℝ³ × [0, T]` that do
     not meet it. The statement contains that `u_ε ≠ 0` on `D` for small `ε`.
5. **The refined motion law.** In the paper this is part of the introduction and of the last
   paragraph of §9, not a numbered theorem. Here it is a theorem of its own.
   - For each integer `q ≥ 0` there is one family of solutions with both the conclusions of Theorem 1
     and the bound in `H^q`. As in §9, the construction may depend on `q`. The two curves are compared
     at equal parameters, on the fixed period `L`.
   - The centre curve solves (4.2), (4.4) and (4.5) with the initial curve `γ⁰(·, 0)`, for the core
     constant with `R_ε = δ/ε` and some `0 < δ < ρ₀/2`.
   - The power of `|log ε|` is a constant `b_q ≥ 0`, separate from the factor `C_q`.
6. **The finite part (1.4).** The paper integrates over arclength `σ' ∈ [0, ℓ]`, with the periodic
   distance in the counterterm. Here the variable is the offset `h ∈ [−L/2, L/2]` in the fixed
   parameter `s`, with the counterterm `𝐭 × K / (2|h|)`. For constant speed `λ` the substitution
   `σ' = σ + λh` gives `d_ℓ = λ|h|` and `dσ' = λ dh`, and so turns each of the two terms into the
   other form. *Proved* as a separate theorem (node F11).
7. **Existence of the integrals.** In Lean an integral that does not exist has the value `0`, and so
   has a quotient by `0`. `SolvesRefinedLaw` therefore states that the integrals in the law exist and
   that `w(δ/ε) > 0`.
8. **Theorem 2** (node C12). `corrected_curve` gives existence, uniqueness and the bounds
   for `γ − γ⁰` in every Sobolev norm, with all time derivatives. It does not mention the coefficients
   `f₁`, `f₂`, `f₃` of the paper. Their equations, initial values and bounds are a second theorem,
   `corrected_graph` (*proved*), which also gives the uniqueness of the tangential velocity. The profile and `δ` are given, and the
   threshold may depend on them.
9. **Proposition 4.8 and Corollary 4.9** (nodes C10, C13; *proved*).
   - The norms are those of order `40 + 20n`, and the finite loss is a number of steps of `20`. In
     Corollary 4.9 the loss is explicit: `12` steps.
   - The paper states that the solution depends smoothly on the data, with a finite loss for every
     number of variations. Here the derivatives in a parameter are proved for every finite order, in every
     norm (`forced_family_smooth`), first for two (C13) and then for all, which node A11 uses. Sections 5
     to 8 use no more than two.

---

## Part 4: How the proofs differ

### Changes of the argument

1. **A smooth cutoff in Lemmas 5.2 and 5.3** (nodes I2 and I3; *proved*).
   - *Paper:* the moments (5.9) are integrals over `B_{R_ε}`, and the inverse extends the source by
     zero outside `B_R`. The extended source jumps at `r = R`.
   - *Here:* the source is multiplied by a radial function that is `1` for `r ≤ 7R/8` and `0` for
     `r ≥ 15R/16`, before the moments are removed.
   - *Reason:* the solution on the plane comes from Theorem A of GLSolvability, which needs a locally
     Hölder continuous source.
   - *Effect:* the equation holds for `r ≤ 7R_ε/8`, the only range in which it is used later. The
     moments change by `O(ε²Λ^C)`, and (5.11) allows `O(εΛ^C)`. The inverse is that of Lemma 6.1
     with `p = 0`, which is proved (node I4). It is linear and unique among solutions with
     logarithmic growth. Its bound of order `m` uses `4m + 20` derivatives of the source instead of
     `m + 3`, and a higher power of the logarithm. The paper applies the lemma to smooth sources
     with bounds of every order, so both are harmless.
2. **An explicit proof of Lemmas 8.1 and 8.2** (nodes L1, L2; *proved*).
   - *Paper:* a compactness argument by contradiction, with the kernel of `B_W` taken from del
     Pino–Felmer–Kowalczyk.
   - *Here:* an exact identity for each angular mode. With `a = w/r` and `b = w'`, the form on the
     block of mode `k ≥ 1` with radial coefficients `α`, `β` on a disc of radius `R` is
     `∫ {(α' − (a'/a)α)² + (β' − (b'/b)β)²} r + 2(bα − aβ)²/(ww') dr`
     `+ ∫ {(k² − 1)(α² + β²) − 4(k − 1)αβ}/r dr + R{(a'/a)(R) α(R)² + (b'/b)(R) β(R)²}`,
     up to a constant factor. The second integrand is at least `(k − 1)²(α² + β²)/r`.
   - *Then:* for fields that vanish at the boundary the squares control the quotients by the
     translation field. Outside a fixed disc the form is positive in phase and amplitude. A
     logarithmic cutoff joins the two estimates. No limit is taken, and the kernel is not cited.
   - *State:* all steps are *proved*: the identity and the kernel (node M5), the coercivity of each
     angular mode, uniform in the mode and the radius (node L1), and the sum over the modes by
     Parseval's formula (node L2).
3. **Repairs of E-1 and E-3, and the direct bound of `N_t`** (nodes P1, I6 and L8, *proved*), as
   described in Parts 1 and 2. With the proof in item 4 the identity of E-1 is no longer needed.

### Section 3

4. **The phase** (Lemma 3.1; node P1, *proved*). The paper defines the phase as a solid angle over a
   Seifert surface. Here it is the integral of the Biot–Savart field along a ray from infinity, which
   has a closed form. For two rays the values differ by a multiple of `2π`, because the difference is
   the change of argument of an explicit function without zeros along the closed curve. So `e^{iφ}`
   is well defined without a surface that depends on time. The Stokes identity of E-1 is not used.
5. **Lemmas 3.2 and 3.3** (nodes P2, P3; *proved*) are stated for the two integrals over the curve.
   They do not use that these are derivatives of the phase, so they do not depend on Lemma 3.1.
6. **The exact identity in Lemma 3.4** (first part of node P4; *proved*). The first line of the
   identity in the paper is `iεΛ e^{iθ} w' e_r · 𝔷` with `𝔷 = ∂_t z + γ_t^⊥`. It is zero, because at a
   fixed point of space `𝔷` is a multiple of `Jz`. The Lean identity leaves it out. The moment bound of
   the lemma is left out, see item 38.

### Section 4

7. **Tame estimates** (node S5; *proved*). The paper proves the tame bounds of Lemmas 4.2, 4.4, 4.7
   and Proposition 4.6 one by one. Here they follow from one theorem on smooth maps between spaces of
   continuous functions that commute with translations. Its proof uses the chain rule and
   interpolation.
8. **Lemma 4.1** (node C2; *proved*). The integrand of the flat remainder is an exact derivative in
   the offset. This gives a closed form for every smooth function, in place of the computation with
   Fourier multipliers.
9. **Lemma 4.2** (node C3; *proved*). The frame is not found by parallel transport from one point. A
   reference frame is projected to the normal plane and then rotated by the mean-zero primitive of
   its connection. This construction commutes with translations, as item 7 requires. The gauge
   differs from the paper's.
10. **Lemma 4.3** (node C4; *proved*). With divided differences the integrand of the finite part is
   `(G(h) − G(0))/|h|` with `G` smooth. It converges absolutely, so no symmetric truncation is
   needed. The derivative of the normal projection is treated separately.
11. **Lemma 4.4, Proposition 4.5 and Lemma 4.7** (nodes C5, C6, C8; *proved*). Operators are
    matrices in Fourier space that are bounded by a summable sequence in `n − k`. A normal field is
    treated through its two components `y₁ ± i y₂`. In Lemma 4.7 the change of coordinates and the
    bounded part are smooth maps of the jets of the path into these matrices, on an open set that
    contains the jets of all paths in question in a closed subset. The tame bounds of the lemma
    then follow from item 7 and node C18.
12. **Proposition 4.6** (node C7; *proved*). The logarithmic quadratic estimate (4.57) is not stated
    separately. The energy estimate of item 13 contains it, with a constant that does not depend on
    `m` in place of `K_* = ¼ sup|k|²`.
13. **Proposition 4.8, estimate in space** (node C9; *proved*). The energy and its exponent
    `m + 1 − λ_*t/Λ` are those of the paper. The solutions with finitely many frequencies are shown to
    converge directly, without the viscosity term and without a compactness argument.
14. **Proposition 4.8, estimate in time** (nodes C10, C17, C18; *proved*). The paper expands products of operators and interpolates at the end. Here all norms
    are first bounded by powers of one number, and an induction on the time derivatives keeps the
    powers.
15. **Nash–Moser** (nodes N1–N3, S3, C11, C13; *proved*). The paper
    refers to Hamilton's theorem. Here the iteration is carried out for a scale of norms with finite
    loss, and only the base point is smoothed. The smoothing in time averages forwards near `0` and
    backwards near `T`, so nothing has to be extended beyond `[0, T]`.
16. **Uniqueness in Theorem 2** (nodes C12, C16; *proved*).
    The paper restarts the inverse on a short interval at the last time of equality. The constants of
    the inverse are only known for a fixed interval and might grow on short ones. The formalisation
    keeps the idea of restarting, but uses the estimate in space alone, in which short intervals are
    harmless.
17. **Lemma 4.10** (node C14; *proved*). The boundary term in the offset is smooth up to offset zero.
    Both integrals over it vanish exactly, so no limit `δ ↓ 0` is taken.

### Sections 5, 6 and 7

18. **Lemma 5.5** (node W3; *proved*) follows from Lemma 7.3, and without the loss of one derivative.
    All derivatives of the source have the same cubic bound; the paper assumes one more power of
    decay for each derivative in space.
19. **Lemma 6.1** (nodes M1–M4, I5, I4; *proved*). Existence is not proved again from the mode
    formulas. The starting point is the solution that GLSolvability provides, and the mode formulas
    and barriers give bounds for its Fourier modes. The amplitude in mode zero is bounded by a
    barrier, not by (5.22).
20. **Lemma 7.1** (node W1; *proved*) has a second form that is also valid at the zeros of `U`.
21. **Lemma 7.7** (node W8; *proved*). The paper uses the Fourier transform and Plancherel's theorem.
    Here the energy of the three dipole solutions together is computed in physical space. Its
    derivative is an integral over the support of `η` with the time derivative of the wave whose
    source is `c(t)V`, and this is bounded there. The factor `√(1 + T)` is the same.

### Sections 8 and 9

22. **Smooth solutions** (nodes S1, S2, S4, S6, L18; *proved*). The energy estimate is proved for smooth
    solutions and forcings with every derivative in `L²`, uniformly in time. General forcings enter only
    at fixed `ε`, by approximation in `L¹_t H¹`, as at the end of the paper's proof of Theorem 4. The
    extension is proved for smooth coefficients with bounded derivatives (S6, `rough_forcing`) and then
    applied to the constructed approximation over a given initial curve (L18, `linear_estimate_mild`).
    This is Theorem 4 as stated in the paper. The main theorems use only the estimate for smooth forcings.
23. **Corollary 9.1 and Proposition 9.2** (nodes F1–F5, F10; *proved*, with the application to
    the constructed approximation). They are proved at fixed `ε` for a general bounded coefficient, with
    the linear estimate as a hypothesis, and then for every approximation as in item 32. Corollary 9.1 is stated for smooth forcings.
24. **Smoothness in Proposition 9.2** (node F3; *proved*). The paper solves the equation locally in
    `H^s` and continues the solution. Here the iterates of the contraction are bounded in every
    `H^s`, by the same tame estimate, and converge there.
25. **Order of the main theorems** (nodes F9, F10; *proved*). The paper proves Theorem 1 and then
    refines it. Here the refined law is proved first, and Theorem 1 is its first part.
26. **The moving frame in §8** (nodes L4, L9; *proved*). The paper transports the perturbation by a global
    flow and a gauge to a fixed domain, and then writes the quadratic form and its coefficient
    derivative in the original variables, (8.22) and (8.58). Here these two expressions are the
    definitions. The energy functional is the same, but the flow and the comparison (8.20) are not
    needed. A smooth cutoff at the core replaces the split at an interface, so the boundary terms
    in (8.40) do not occur.

### Section 5, later items

27. **Lemma 5.1** (node I1; *proved*). The paper finds the integer `n` from the winding numbers of the
    relative phase along the two generators of the fundamental group of the punctured tube. Here the
    relative phase is first integrated along normal rays from the curve. What remains is a unit
    function of `(s, t)` alone, and it is lifted over a convex set. The integer is the increment of
    this lift over one period. The turn of the frame is the same as in the paper. The bounds of `Φ`
    are uniform for bounded families of curves, and one choice of `n` and `Φ` serves all orders.

### Section 6

28. **Lemma 6.2** (nodes A1–A3; *proved*). The correction `Ξ` is inserted as
    `(W + η₀Ξ) exp((1 − η₀)Ξ/W)` instead of `η₀(W + Ξ) + (1 − η₀)W exp(Ξ/W)`. The two agree for
    `|y| ≤ 1` and `|y| ≥ 2` and have the same linear part. With this form the residual, divided by the
    exponential factors, is one expression on the whole disc. The two parts of the lemma are proved by
    one induction. The orders of differentiation are not given explicitly: for each order of the
    result there is an order of the hypotheses. Theorem 3 asserts no more than that. In part (b) the
    first correction uses the radial coefficient of the residual at one fixed point instead of the
    given function `c`. The difference is of the next order, and the correction is then periodic
    whenever the data are. The statements bound the sum of the corrections; the bounds (6.22) and
    (6.25) of the single levels are steps of the proof.
29. **The slow reference curve in §6.5** (node A6; *proved*). The paper corrects the first curve with
    the linear equation (6.32), up to a quadratic remainder. Here the corrected curve solves the
    curve equation with the same slow forcing, by Corollary 4.9. Its velocity defect is then the
    forcing exactly. The later increments use the linear equation, as in the paper.

### Section 8, later items

30. **Lemma 8.6** (node L7; *proved*). The background is any field with the list of properties
    `IsStaticBackground`; the last stage of the iteration has them (`terminal_background`, node L6, *proved*). The
    energy along the filament is that of the covariant derivative `∂_∥h`, not of `∂_s η`; the last
    sentence of the lemma in the paper allows this. The two components of the phase are estimated in
    `L⁶` outside the core by an extension that keeps constants, not by a trace on an interface.
31. **Lemmas 8.7, 8.10 and 8.11** (nodes L10–L14; *proved*). The paper measures the phase sources of
    the lifts in a dual norm with a primitive, (8.69), and for this needs integrations by parts in the
    angle. Here a phase source with the bound `p(r)` is paired with the phase directly. The mean of the
    phase at the radius `r` is at most `√(1 + log(R/r))` times the square root of the energy, and all
    sources have enough decay for this. The bounds of (8.71) without a derivative in time are stated for
    the form itself, together with the terms that contain the derivative of the coefficient
    (`lift_static`).

### Section 9, later items

32. **The conclusion in §9** (nodes F4–F8, F12 and the assembly of both
    theorems, F9 and F10; *proved*). The steps after the construction are stated for any family of approximations with an explicit list of properties
    (`IsConstruction`) and with the linear estimate of Theorem 4 for smooth forcings as a hypothesis. Theorems 3 and 4
    supply both (`arbitrary_approximation`, `linear_estimate_of_growth`). The orders are existential: for each accuracy there are orders of the construction that
    suffice, instead of the explicit choice (9.4). The profile in the frame of the zero curve is
    compared with the approximation directly in space.

### Section 8.10

33. **The norm comparisons and the mass term, (8.96) and (8.99)** (nodes L15 and L16; *proved*). The paper states them for the energy `Q_t`, which contains the projection to the
    translations. Here they are first proved for the auxiliary norm of Lemma 8.6, where the projection is
    not needed. The comparisons for `Q_t` itself follow in `positive_form`, where one constant serves for
    `C_tr` and `γ` of (8.94).

### Section 8.7

34. **The coefficient derivative of the form, (8.65)** (node L9; *proved*). The paper states the bound for
    the complement of the translations. Here it holds for every field, because its proof does not use
    the orthogonality. The table of the coefficients, (8.62)–(8.64), is the list of
    hypotheses `IsRateBackground`; the last stage of the iteration has them (`terminal_background`, node
    L6, *proved*).

### Section 8.3

35. **The radius of the cutoff of `Y`** (node L6; *proved*). The paper cuts the velocity field off
    between `6d` and `7d` and compares with the planar form up to `4d/ε`, with the same `d`, which is made
    small in the proof of Lemma 8.6. Here the bound of the strain is one of the constants that are chosen
    before `d`. So the cutoff has its own fixed radius, and only the comparison radius becomes small
    (`gauge_field`, `lift_background`).

### Further changes of the argument

36. **The first correction in Lemma 5.2** (nodes I2, I8 and I7; *proved*).
    - *Paper:* the first inner correction inverts the whole solvable part of the source after core
      regularisation, (5.9), (5.12) and (5.34). The source includes the term `ε 𝓡^c` of (5.12) and the
      corresponding terms outside the core.
    - *Here:* the correction inverts the leading part of the source only. This part depends on the
      curvature `k`, on the vector `b = log(ℓ/ε) Jk + 𝒩^⊥` and on `R_ε`, and it is linear in `(k, b)`.
      The terms smaller by a factor `ε` stay in the residual.
    - *Reason:* one planar profile for each direction of the curvature then gives the correction for
      every curve, and all derivatives in `s`, `t` and the parameters fall on `k` and `b`. In the paper
      the correction for a curve of the iteration depends on time derivatives of the corrected
      evolution that starts from that curve.
    - *Effect:* the terms left over have, in the residual, the size `O(ε² r⁻²)` in the phase component
      and `O(ε²)` in the amplitude component, up to logarithms. The paper has the same bounds for the
      residual after the first correction, (5.46) and (6.30), and the later steps remove it. The
      correction itself changes by `O(ε|log ε|^C)` before the factor `ε` in front of it. Lemma 5.2 holds for the leading
      source, and the coefficients in (5.11) are then `O((ε/δ)²|log ε|^C)`.
37. **The adjustment `a_a` of the translation fields in §8.6** (nodes L8, L10 and L12–L15; *proved*).
    - *Paper:* `T_a = χ_R N_a V − a_a V` with the radial function `a_a` of (8.47), so that the symplectic
      measurement of every zero phase vanishes exactly, (8.48).
    - *Here:* `T_a = χ_R N_a V`.
    - *Effect:* the measurement of a zero phase `iVf` is no longer zero. In the norm (8.69) it has the
      size `O(ε^{7/8})`. The estimate (8.56), where it enters, allows `C√Λ_ε`. The derived measurement
      in (8.89) is `O(ε^{15/8})`, where `Cε√Λ_ε` is allowed. In (8.67), and so in the table of Lemma 8.7,
      the four terms with `a_a` do not occur. The statements of the lemmas stay the same. The
      comparison of the two projections, which contains (8.56), is proved in Lean without `a_a`
      (`compare_projections`). The bound of the derivative of the symplectic coefficients, which
      contains the derived measurement, is proved without `a_a` too, in the form of item 46.
38. **The moment bound in Lemma 3.4** (node P4; the identity is *proved*). The bounds (3.26) and
    (3.27) of the remainder in the translation moments are left out. No later proof in the paper uses
    them. The exact identity (3.29) for the residual is kept, in the form of item 6, together with the
    general formula for the residual in the tube.

### Section 6.7

39. **Lemma 6.4** (node A7 for one initial curve, node A11 for families of initial curves; both
    *proved*).
    - *Paper:* the residuals before and after the move of the curve are compared term by term in the
      same material variables.
    - *Here:* the old and the new curve are joined by a segment with a parameter `σ ∈ [0, A_k]`. The
      change of the residual is the integral of its derivative in `σ`, and the expansion of the inner
      residual for families of curves gives the size of this derivative at once (`tube_comparison`).
    - *Form of the result:* a stage consists of a field, its curve and the next wave, which is computed
      but not yet inserted. One step inserts the wave, moves the curve, corrects the tube and computes
      the wave after that. The stages are counted from the second approximation, so `A_k = ε^{(k+5)/4}` for
      `k ≥ 0`. The bounds of the source and the decomposition (6.44) are steps of the proof. As in
      item 28, the orders of differentiation are not explicit.

### Section 6.8

40. **The orders of the stages, (6.51) and (6.52)** (node A8; *proved*).
    - *Paper:* the number of stages and the orders are explicit: `K = 4(M + N + 20) + 2` and
      `m_{k−1} = 8^{J_k+6}(m_k + 40)`.
    - *Here:* the loss of derivatives in one step is a number that exists (items 28 and 39). The orders are
      chosen backwards from the last stage with these losses (`stage_orders`), for every number of
      stages; that number is chosen in node A10. The conclusion is the same: finitely many stages, one
      threshold for `ε`, and one power of `|log ε|` for the constants of all stages (`stage_induction`).
41. **The residual in the physical norm, (6.55)** (node A9 for one initial curve, node A11 for families;
    both *proved*).
    - *Paper:* the bound is `ε^{−N−2}A_K + ε^{J_K−N−2}A_{K−1}` up to logarithms. The second term is the
      core remainder that the last elliptic batch leaves.
    - *Here:* the core remainder of a stage is kept at the size of its own wave, as a property of every
      stage, so the first term covers both. Derivatives in the time are included, each with the loss
      `ε^{−1}`, because Lemma 8.4 needs two of them (`stage_residual`).

### Section 8.4

42. **The reserve in the residual, Lemma 8.4** (node L5 for one initial curve, node A11 for families;
    both *proved*).
    - *Paper:* any fixed number of derivatives along the velocity field, and up to two differentials in
      the initial curve.
    - *Here:* at most two derivatives along the field, which is what §8 uses (`residual_reserve`). The
      field is any smooth velocity field that is bounded, with its first derivative in the time, in finitely
      many derivatives in the point, not only the one of the construction; the zero field gives the derivatives in time at fixed points. The version for
      families of initial curves is `stage_variations_neighbourhood` (item 48).

### Section 8.3, later items

43. **The gauge `ϑ`** (node L6; *proved*).
    - *Paper:* `ϑ` is the rate along `Y` of the phase of the leading field, together with the outer phase
      `A_ε`, relative to the initial time.
    - *Here:* near the filament `ϑ` is the rate of the regular phase `Θ`, as in the paper. From the
      distance `19d/(4ε)` on it is the rate of the phase of the complete field `V`. The two agree where
      both are defined. So the phase part of the defect vanishes exactly away from the filament, and no
      bound of it is needed there (`gauge_field`).

### Section 6.8, later items

44. **The depth of the iteration in Theorem 3** (node A10; `arbitrary_approximation` and
    `approximation_sequence` for one initial curve; node A11, `stage_variations_neighbourhood`, for families;
    all *proved*).
    - *Paper:* `K = 4(M + N + 20) + 2`.
    - *Here:* for one initial curve the index `j` of the last stage with a wave satisfies
      `(j + 5)/4 ≥ M + N + 4`, and in `arbitrary_approximation` also `j ≥ 87` for the residual in §8. There
      the constants and the radius of the background in §8 are fixed before `M`, `N` and `j`; this order is
      part of the statement, because the linear estimate needs a growth constant that does not depend on the
      accuracy. For families the sequence is indexed from 0 to `K = max(1, ⌈4(M + N + 8)⌉)`, and the radius is
      chosen after `M` and `N`.

### Section 5.6

45. **The first global approximation, Proposition 5.6** (node I7 for one initial curve, node A11 for
    families; both *proved*).
    - *Paper:* the residual is cut off for the wave in a region where the inner field and the outer phase
      are still joined, so the wave source contains the phase residual there, divided by `ε²`.
    - *Here:* the inner field equals the phase of the curve from a distance smaller than `2ϱ/3` on, and
      the cutoff of the source changes between `7ϱ/8` and `ϱ`. There the phase residual is zero, and the
      estimate on the matching annulus is not needed.
    - *Form of the result:* one approximation has the bounds of all orders, and the coefficient of the
      expansion near the curve is bounded with all derivatives; the paper asserts two. The version for
      families of initial curves is `first_improvement_family` (item 48).

### Section 8.8, later items

46. **The form of Lemmas 8.10 and 8.11** (nodes L13 and L14; *proved*).
    - *Paper:* in (8.89) the energy `E_*(w_*)` and the squares of `β` and `b` have the factor `ε² Λ_ε`.
      In (8.93) the auxiliary norm of `w_*` has no logarithm.
    - *Here:* `‖b'‖² ≤ C Λ_ε (K(q) + E(w_*) + c_ε (‖β‖² + ‖b‖²))`, and in the estimate of `d‖b‖²/dt` the
      transverse energy has the factor `Λ_ε` too (`symplectic_deriv`, `symplectic_energy`).
    - *Reason:* the energy argument multiplies `d‖b‖²/dt` by `c_ε`, and `c_ε Λ_ε` times the energy is
      allowed there. The weaker form needs no separate treatment of the small terms.
    - *Added:* the equation may have a forcing `F`, which gives the term `√Λ_ε ‖b‖ ‖F‖`. The lemma is
      proved for the complete derivative, not only as an upper bound. The bounds of the flux, (8.87),
      (8.88) and (8.90), are not stated separately; the flux occurs inside `lift_static` and `lift_rate`.
47. **The coefficient derivative on the lifts** (Lemmas 8.7–8.9; nodes L11 and L12; *proved*).
    - *Paper:* the differentiated bounds of (8.71) are stated for each position on the filament, in the
      dual norm and for each pair of translations, with (8.78) for `ζ`. The flux (8.87) and its
      coefficient derivative (8.88) are bounded as separate functions.
    - *Here:* only the integrated pairings that Lemma 8.9 needs are proved; the results are (8.82) and
      (8.83) with the paper's powers of `ε` and `Λ_ε` (`lift_rate`). The differentiated commutator is
      split into three parts, with `a`, `a'` and `a''`. The part with `a''` is integrated by parts along
      the filament once, as in the paper, and is then controlled by the energy along the filament.
    - *Weaker input:* the second time derivatives of the phase and of the modulus are only assumed to be
      `O(ε^{1/8})` where the paper has `ε^{1/4}Λ_ε^P`. This suffices, because these terms appear with the
      factor `c_ε` and at most two powers of `R`.
    - *Reason:* the energy argument uses only the two integrated estimates.

### Sections 5.6, 6.7, 6.8 and 8.4: the initial curve as a variable

48. **The variations of the initial curve** (Proposition 5.6, Lemma 6.4, Theorem 3, Lemma 8.4; nodes A10 and
    A11, `stage_variations_neighbourhood`; *proved* for families of initial curves).
    - *Paper:* there is one construction on a neighbourhood of the initial curve. The size of this
      neighbourhood does not depend on `ε`, and it is bounded in one Sobolev space `H^{s_*}`. The first two
      differentials in the initial curve are bounded, a differential of order `q` with the weight `ε^q` in
      Proposition 5.6 and Lemma 6.4, and without a weight in the final estimates of Theorem 3 and Lemma 8.4.
    - *Proved:* the initial curves are a family `γ₀(·, 0) + h(·, ε p)`, with `ε p` in an open convex set of a
      normed space. The variation `h` is small with `k₀` derivatives; `k₀` and this size do not depend on `ε`,
      `N` and `M`. The approximations are smooth in `p`. The bounds of the fields, the centred profiles,
      the differences of the curves from the first one and the first residual hold with the derivatives in `p` up to
      any given finite order. So do the bounds of the last residual, with up to two derivatives along a smooth
      velocity field `Y` that satisfies the given bounds `κ`; for `κ ≥ 0` this includes `Y = 0`. The
      constants use bounds of finitely many derivatives of `h`. The higher derivatives of each family must be
      bounded too, but these bounds do not enter the constants.
    - *The weight:* a derivative of order `q` in `p` is `ε^q` times the derivative in the parameter `ε p` of
      `h`. For a family that is affine in a chart of initial curves this is the weighted differential of the
      paper, in the directions of the family.
    - *Difference:* each family has its own construction, with constants that are the same for all families with
      the same parameter space and the same bounds. The paper has one construction for all initial curves nearby,
      and in Theorem 3 it measures the differentials without a weight, on unit directions of `H^{s_*}`. The Lean
      statement does not say that two families give the same approximation for the same curve. The radius `δ` is
      chosen after the orders.
    - *The bounds of Theorem 3 for a family:* take a bound `κ ≥ 0` for the velocity field, the accuracy `M + 2`
      and an order of at least `max(N, 3)`. Then `Y = 0` gives (6.3) without a weight, in the
      parameter `ε p` of `h`: a derivative of order `q ≤ 2` in `ε p` is `ε^{-q}` times the one in `p`, which the two
      extra orders of accuracy absorb. The same approximations satisfy (6.4)–(6.8), with a
      threshold for `ε` that depends on the ball `B_R`.
    - *Reason:* one construction on a ball of `H^{s_*}` needs all choices of the iteration, and their stability, on
      this ball. In §8 the paper also bounds the coefficients (lines 8519–8521) and the residual (Lemma 8.4) with
      two differentials in the initial curve. The linear estimate of Theorem 4 and the argument of §9 use one
      fixed initial curve and none of these differentials.
    - *In other theorems:* `first_improvement_family` bounds the outer factors of the first approximation and its
      residual, with derivatives in the fast time and in the parameter; the decay of this residual far from the
      curve is a bound of its values. For Lemma 6.4, `far_source_family` bounds the source far from the curve for a
      model with a given dipole term, `tube_step_family` the change of the curve, `improve_stage_family` gives the
      new stage, and `cycle_family_wave` the rates of the new wave. As for one curve (item 39), the decomposition
      (6.44) is a step of the proof. The reserve of Lemma 8.4 has at most two derivatives in the time or along the
      field (item 42); the paper has any finite number.
