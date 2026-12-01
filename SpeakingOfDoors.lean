import Mathlib

/-!
# Speaking of Doors: Suppression, Awareness, and the Timing of Questions

Standalone Lean 4 + Mathlib formalization of the results in
`Speaking of Doors` (A. Limen):

- `lem_brw_bound` / `lem_brw_tendsto` : Lemma 1 (inside and outside options, δ → 1⁻)
- `prop_suppression` / `prop_suppression_nonempty` : Proposition 1 (Suppression)
- `prop_late` : Proposition 2 (Joint arrival: late announcement)
- `prop_early` : Proposition 3 (Early awareness: early announcement)
- `cor_timing_wedge` : Corollary (Timing wedge pK ≤ c₂ < K)
- `prop_pooling_accept` / `prop_pooling_interior` : Proposition 4 (Pooling)
- `remark_natural_clause` : Remark 1 (Natural clause s̄ = u₁)
- `example_numerical` : Numerical example (u₁=6, u₂=2, β=0.5, V=10, q=0.9, p=0.2)

Paste into https://live.lean-lang.org/ or compile in any Lean 4 + Mathlib project.
-/

namespace SpeakingOfDoors

noncomputable section

open Filter Topology

/-- Median of three real numbers. -/
def med (a b c : ℝ) : ℝ := min (max a b) (max (min a b) c)

/-- When `a ≤ c`, the median of `(a, b, c)` is `b` clamped to `[a, c]`. -/
lemma med_eq_clamp {a b c : ℝ} (hac : a ≤ c) : med a b c = max a (min b c) := by
  unfold med
  rcases le_total a b with hab | hba
  · rcases le_total b c with hbc | hcb
    · rw [max_eq_right hab, min_eq_left hab, max_eq_right hac, min_eq_left hbc, max_eq_right hab]
    · rw [max_eq_right hab, min_eq_left hab, max_eq_right hac, min_eq_right hcb, max_eq_right hac]
  · have hbc : b ≤ c := le_trans hba hac
    rw [max_eq_left hba, min_eq_right hba, max_eq_right hbc, min_eq_left hac, min_eq_left hbc,
        max_eq_left hba]

/-- Limiting bargaining payoff `w₁(V)` from Lemma 1. -/
def w1 (V u1 u2 α β : ℝ) : ℝ :=
  med (α * V) (u1 + (V - (u1 + u2)) / 2) ((1 - β) * V)

/-- Threshold `K = q(βV - u₂) - (V - S₀)`. -/
def Kval (V u1 u2 β q : ℝ) : ℝ :=
  q * (β * V - u2) - (V - (u1 + u2))

lemma Kval_alt (V u1 u2 β q : ℝ) :
    Kval V u1 u2 β q = u1 + (1 - q) * u2 - (1 - q * β) * V := by
  unfold Kval; ring

/-! ## Section 2: Lemma 1 (Inside and outside options) -/

/-- Quantitative error bound for the stationary SPE of the alternating-offers game
with inside options `(u1, u2)` and outside options `(αV, βV)`. -/
theorem lem_brw_bound
    {V u1 u2 α β δ x y : ℝ}
    (hu1 : 0 < u1) (hu2 : 0 < u2) (hV : u1 + u2 < V)
    (hα : 0 ≤ α) (hβ0 : 0 ≤ β) (hαβ : α + β ≤ 1)
    (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hx : x = V - max (β * V) ((1 - δ) * u2 + δ * (V - y)))
    (hy : y = max (α * V) ((1 - δ) * u1 + δ * x)) :
    |x - w1 V u1 u2 α β| ≤ 2 * (1 - δ) * V := by
  have hV0 : 0 < V := by linarith
  have h1δ : 0 < 1 - δ := by linarith
  have h1pδ : 0 < 1 + δ := by linarith
  have h1pδ' : (1 + δ) ≠ 0 := ne_of_gt h1pδ
  have hord : α * V ≤ (1 - β) * V := by nlinarith
  have hx' : x = min ((1 - β) * V) ((1 - δ) * (V - u2) + δ * y) := by
    rw [hx]
    rcases le_total (β * V) ((1 - δ) * u2 + δ * (V - y)) with h | h
    · rw [max_eq_right h, min_eq_right (by linarith)]; ring
    · rw [max_eq_left h, min_eq_left (by linarith)]; ring
  have hy_ge : α * V ≤ y := by rw [hy]; exact le_max_left _ _
  have hy_cont : (1 - δ) * u1 + δ * x ≤ y := by rw [hy]; exact le_max_right _ _
  have hx_le : x ≤ (1 - β) * V := by rw [hx']; exact min_le_left _ _
  have hx_cont : x ≤ (1 - δ) * (V - u2) + δ * y := by rw [hx']; exact min_le_right _ _
  have hS0 : u1 + u2 < V := hV
  set z : ℝ := u1 + (V - (u1 + u2)) / 2
  set M : ℝ := w1 V u1 u2 α β
  have hM : M = max (α * V) (min z ((1 - β) * V)) := by
    change w1 V u1 u2 α β = _
    unfold w1
    exact med_eq_clamp hord
  have hM_lo : α * V ≤ M := by rw [hM]; exact le_max_left _ _
  have hM_hi : M ≤ (1 - β) * V := by rw [hM]; exact max_le hord (min_le_right _ _)
  set ε : ℝ := (1 - δ) * (V - (u1 + u2)) / (2 * (1 + δ))
  have hε_pos : 0 < ε := by
    dsimp only [ε]; exact div_pos (mul_pos h1δ (by linarith)) (by linarith)
  have hε_le : ε ≤ (1 - δ) * V := by
    have h1 : (1 - δ) * (V - (u1 + u2)) ≤ (1 - δ) * V := by nlinarith
    have h2 : 1 ≤ 2 * (1 + δ) := by linarith
    calc ε = (1 - δ) * (V - (u1 + u2)) / (2 * (1 + δ)) := rfl
      _ ≤ (1 - δ) * V / 1 := by
        exact div_le_div₀ (mul_pos h1δ hV0).le h1 (by norm_num) h2
      _ = (1 - δ) * V := div_one _
  -- Four cases depending on which branches attain the min/max in hx' and hy.
  rcases min_cases ((1 - β) * V) ((1 - δ) * (V - u2) + δ * y) with ⟨hx_eq, hx_cmp⟩ | ⟨hx_eq, hx_cmp⟩ <;>
  rcases max_cases (α * V) ((1 - δ) * u1 + δ * x) with ⟨hy_eq, hy_cmp⟩ | ⟨hy_eq, hy_cmp⟩
  · -- Case D: both outside options bind: x = (1-β)V, y = αV.
    have hx_val : x = (1 - β) * V := hx'.trans hx_eq
    have hy_val : y = α * V := hy.trans hy_eq
    have hxy : x - y ≤ (1 - δ) * V := by
      have h1 : x - y ≤ (1 - δ) * (x - u1) := by linarith
      have hxV : x - u1 ≤ V := by rw [hx_val]; nlinarith [mul_nonneg hβ0 hV0.le]
      have h2 := mul_le_mul_of_nonneg_left hxV h1δ.le
      linarith
    rw [abs_le]
    constructor <;> linarith
  · -- Case B: P2 outside option binds (x = (1-β)V), P1 continuation binds.
    have hx_val : x = (1 - β) * V := hx'.trans hx_eq
    have hy_val : y = (1 - δ) * u1 + δ * x := hy.trans hy_eq
    have hbound : (1 - β) * V ≤ z + ε := by
      have hsub : (1 - β) * V ≤ (1 - δ) * (V - u2) + δ * ((1 - δ) * u1 + δ * ((1 - β) * V)) := by
        simpa only [hy_val, hx_val] using hx_cmp
      have hfac : (1 - δ) * ((1 + δ) * ((1 - β) * V) - (V - u2 + δ * u1)) ≤ 0 := by
        calc (1 - δ) * ((1 + δ) * ((1 - β) * V) - (V - u2 + δ * u1))
            = (1 - β) * V - ((1 - δ) * (V - u2) + δ * ((1 - δ) * u1 + δ * ((1 - β) * V))) := by ring
          _ ≤ 0 := by linarith
      have hdiv : (1 + δ) * ((1 - β) * V) ≤ V - u2 + δ * u1 := by nlinarith
      have hkey : (1 + δ) * (z + ε) = V - u2 + δ * u1 := by
        dsimp only [z, ε]; field_simp; ring
      exact le_of_mul_le_mul_left (hdiv.trans_eq hkey.symm) h1pδ
    have hM_ge : min z ((1 - β) * V) ≤ M := by rw [hM]; exact le_max_right _ _
    rw [abs_le]
    constructor
    · linarith
    · rcases le_total z ((1 - β) * V) with hz | hz
      · have : z ≤ M := by simpa [min_eq_left hz] using hM_ge
        linarith
      · have : (1 - β) * V ≤ M := by simpa [min_eq_right hz] using hM_ge
        linarith
  · -- Case C: P1 outside option binds (y = αV), P2 continuation binds.
    have hx_val : x = (1 - δ) * (V - u2) + δ * y := hx'.trans hx_eq
    have hy_val : y = α * V := hy.trans hy_eq
    have hxa : |x - α * V| ≤ (1 - δ) * V := by
      have hd : x - α * V = (1 - δ) * (V - u2 - α * V) := by
        rw [hx_val, hy_val]; ring
      have hα1 : α ≤ 1 := by linarith
      rw [hd, abs_le]
      constructor <;>
        nlinarith [mul_pos h1δ hu2, mul_nonneg h1δ.le (mul_nonneg hα hV0.le),
          mul_pos h1δ (show (0 : ℝ) < V - u2 by linarith),
          mul_nonneg h1δ.le (mul_nonneg (sub_nonneg.mpr hα1) hV0.le)]
    have hbound : z - ε ≤ α * V := by
      have hsub : (1 - δ) * u1 + δ * ((1 - δ) * (V - u2) + δ * (α * V)) ≤ α * V := by
        simpa only [hx_val, hy_val] using hy_cmp
      have hfac : (1 - δ) * ((u1 + δ * (V - u2)) - (1 + δ) * (α * V)) ≤ 0 := by
        calc (1 - δ) * ((u1 + δ * (V - u2)) - (1 + δ) * (α * V))
            = ((1 - δ) * u1 + δ * ((1 - δ) * (V - u2) + δ * (α * V))) - α * V := by ring
          _ ≤ 0 := by linarith
      have hdiv : u1 + δ * (V - u2) ≤ (1 + δ) * (α * V) := by nlinarith
      have hkey : (1 + δ) * (z - ε) = u1 + δ * (V - u2) := by
        dsimp only [z, ε]; field_simp; ring
      exact le_of_mul_le_mul_left (hkey.trans_le hdiv) h1pδ
    have hMa : M - α * V ≤ ε := by
      rw [hM]
      rcases le_total z (α * V) with hz | hz
      · have hmin : min z ((1 - β) * V) ≤ α * V := le_trans (min_le_left _ _) hz
        rw [max_eq_left hmin]; linarith
      · have hmin : min z ((1 - β) * V) ≤ z := min_le_left _ _
        have : max (α * V) (min z ((1 - β) * V)) ≤ z := max_le hz hmin
        linarith
    have h1 := (abs_le.mp hxa).1
    have h2 := (abs_le.mp hxa).2
    rw [abs_le]
    constructor <;> linarith
  · -- Case A: both continuation terms bind.
    have hx_val : x = (1 - δ) * (V - u2) + δ * y := hx'.trans hx_eq
    have hy_val : y = (1 - δ) * u1 + δ * x := hy.trans hy_eq
    have hx_closed : x = z + ε := by
      have hsub : x = (1 - δ) * (V - u2) + δ * ((1 - δ) * u1 + δ * x) := by
        simpa only [hy_val] using hx_val
      have h1 : (1 - δ) * ((1 + δ) * x - (V - u2 + δ * u1)) = 0 := by
        calc (1 - δ) * ((1 + δ) * x - (V - u2 + δ * u1))
            = x - ((1 - δ) * (V - u2) + δ * ((1 - δ) * u1 + δ * x)) := by ring
          _ = 0 := by linarith
      have h1' : (1 + δ) * x = V - u2 + δ * u1 := by
        rcases mul_eq_zero.mp h1 with h0 | h0 <;> linarith
      have h2 : (1 + δ) * (z + ε) = V - u2 + δ * u1 := by
        dsimp only [z, ε]; field_simp; ring
      exact mul_left_cancel₀ h1pδ' (h1'.trans h2.symm)
    have hy_closed : y = z - ε := by
      have hsub : y = (1 - δ) * u1 + δ * ((1 - δ) * (V - u2) + δ * y) := by
        simpa only [hx_val] using hy_val
      have h1 : (1 - δ) * ((1 + δ) * y - (u1 + δ * (V - u2))) = 0 := by
        calc (1 - δ) * ((1 + δ) * y - (u1 + δ * (V - u2)))
            = y - ((1 - δ) * u1 + δ * ((1 - δ) * (V - u2) + δ * y)) := by ring
          _ = 0 := by linarith
      have h1' : (1 + δ) * y = u1 + δ * (V - u2) := by
        rcases mul_eq_zero.mp h1 with h0 | h0 <;> linarith
      have h2 : (1 + δ) * (z - ε) = u1 + δ * (V - u2) := by
        dsimp only [z, ε]; field_simp; ring
      exact mul_left_cancel₀ h1pδ' (h1'.trans h2.symm)
    have hMz : M = z := by
      rw [hM, min_eq_left (by linarith), max_eq_right (by linarith)]
    rw [hx_closed, hMz, abs_le]
    constructor <;> linarith

/-- Lemma 1: As `δ → 1⁻`, the stationary SPE payoff converges to `w₁(V)`. -/
theorem lem_brw_tendsto
    {V u1 u2 α β : ℝ} {x y : ℝ → ℝ}
    (hu1 : 0 < u1) (hu2 : 0 < u2) (hV : u1 + u2 < V)
    (hα : 0 ≤ α) (hβ0 : 0 ≤ β) (hαβ : α + β ≤ 1)
    (hx : ∀ δ ∈ Set.Ioo (0 : ℝ) 1, x δ = V - max (β * V) ((1 - δ) * u2 + δ * (V - y δ)))
    (hy : ∀ δ ∈ Set.Ioo (0 : ℝ) 1, y δ = max (α * V) ((1 - δ) * u1 + δ * x δ)) :
    Tendsto x (𝓝[<] 1) (𝓝 (w1 V u1 u2 α β)) := by
  rw [Metric.tendsto_nhds]
  intro η hη
  have hV0 : 0 < V := by linarith
  have hmem : Set.Ioo (max 0 (1 - η / (2 * V))) 1 ∈ 𝓝[<] (1 : ℝ) := by
    apply Ioo_mem_nhdsLT
    exact max_lt (by norm_num) (by linarith [div_pos hη (by linarith : (0 : ℝ) < 2 * V)])
  filter_upwards [hmem] with δ hδ
  have hδ0 : 0 < δ := lt_of_le_of_lt (le_max_left _ _) hδ.1
  have hδ1 : δ < 1 := hδ.2
  have hbd := lem_brw_bound hu1 hu2 hV hα hβ0 hαβ hδ0 hδ1 (hx δ ⟨hδ0, hδ1⟩) (hy δ ⟨hδ0, hδ1⟩)
  have hδlo : 1 - η / (2 * V) < δ := lt_of_le_of_lt (le_max_right _ _) hδ.1
  have h2 : 2 * (1 - δ) * V < η := by
    have : 1 - δ < η / (2 * V) := by linarith
    have hmul := (lt_div_iff₀ (by linarith : (0 : ℝ) < 2 * V)).mp this
    linarith
  rw [Real.dist_eq]
  exact lt_of_le_of_lt hbd h2

/-! ## Section 3: Proposition 1 (Suppression) -/

/-- Proposition 1 (part 1): Player 1 strictly prefers to suppress `F` iff `(1 - β)V < u₁`. -/
theorem prop_suppression
    {V u1 u2 α β : ℝ}
    (hV : u1 + u2 < V) (hαβ : α + β ≤ 1) (hV0 : 0 < V) :
    w1 V u1 u2 α β < u1 ↔ (1 - β) * V < u1 := by
  have hord : α * V ≤ (1 - β) * V := by nlinarith
  have hw : w1 V u1 u2 α β = max (α * V) (min (u1 + (V - (u1 + u2)) / 2) ((1 - β) * V)) :=
    med_eq_clamp hord
  rw [hw]
  constructor
  · intro h
    have hmin : min (u1 + (V - (u1 + u2)) / 2) ((1 - β) * V) < u1 :=
      lt_of_le_of_lt (le_max_right _ _) h
    rcases min_lt_iff.mp hmin with h1 | h2
    · exfalso; linarith
    · linarith
  · intro h
    have h1 : min (u1 + (V - (u1 + u2)) / 2) ((1 - β) * V) < u1 :=
      lt_of_le_of_lt (min_le_right _ _) h
    exact max_lt (lt_of_le_of_lt hord h) h1

/-- Proposition 1 (part 2): The suppression region `S₀ < V < u₁/(1 - β)` is nonempty
iff `β > u₂ / S₀`. -/
theorem prop_suppression_nonempty
    {u1 u2 β : ℝ}
    (hu1 : 0 < u1) (hu2 : 0 < u2) (hβ1 : β < 1) :
    (∃ V : ℝ, u1 + u2 < V ∧ (1 - β) * V < u1) ↔ u2 / (u1 + u2) < β := by
  have hS0 : 0 < u1 + u2 := by linarith
  have h1β : 0 < 1 - β := by linarith
  constructor
  · rintro ⟨V, hV, hsup⟩
    have : (1 - β) * (u1 + u2) < u1 := lt_trans (by nlinarith) hsup
    rw [div_lt_iff₀ hS0]; nlinarith
  · intro hβ
    have h1 : u2 < β * (u1 + u2) := (div_lt_iff₀ hS0).mp hβ
    have h2 : u1 + u2 < u1 / (1 - β) := by
      rw [lt_div_iff₀ h1β]; nlinarith
    refine ⟨((u1 + u2) + u1 / (1 - β)) / 2, by linarith, ?_⟩
    have hmid : ((u1 + u2) + u1 / (1 - β)) / 2 < u1 / (1 - β) := by linarith
    have h3 := (lt_div_iff₀ h1β).mp hmid
    linarith

/-! ## Section 4: Propositions 2 & 3 and Corollary (Announcements) -/

/-- Proposition 2 (Joint arrival: late announcement). In the suppression region,
player 1 obtains `s ≥ u₁` iff `c₂ ≥ K`. -/
theorem prop_late
    {V u1 u2 β q c2 : ℝ}
    (hV : u1 + u2 < V) (_hsup : (1 - β) * V < u1) :
    let D2 := u2 + max 0 (q * (β * V - u2) - c2)
    min (u1 + (V - (u1 + u2)) / 2) (V - D2) ≥ u1 ↔ c2 ≥ Kval V u1 u2 β q := by
  dsimp only
  unfold Kval
  have hsplit : u1 ≤ u1 + (V - (u1 + u2)) / 2 := by linarith
  rw [ge_iff_le, ge_iff_le, le_min_iff, and_iff_right hsplit]
  rcases le_total 0 (q * (β * V - u2) - c2) with h | h
  · rw [max_eq_right h]; constructor <;> intro h' <;> linarith
  · rw [max_eq_left h]; constructor <;> intro h' <;> linarith

/-- Proposition 3 (Early awareness: early announcement). Under early awareness,
player 1's expected payoff is at least `u₁` iff `c₂ ≥ pK`. -/
theorem prop_early
    {V u1 u2 β q c2 p : ℝ}
    (hV : u1 + u2 < V) (hp : 0 < p) :
    let T := p * V + (1 - p) * (u1 + u2)
    let D2 := u2 + max 0 (p * q * (β * V - u2) - c2)
    min (u1 + p * (V - (u1 + u2)) / 2) (T - D2) ≥ u1 ↔ c2 ≥ p * Kval V u1 u2 β q := by
  dsimp only
  unfold Kval
  have hsplit : u1 ≤ u1 + p * (V - (u1 + u2)) / 2 := by nlinarith
  rw [ge_iff_le, ge_iff_le, le_min_iff, and_iff_right hsplit]
  rcases le_total 0 (p * q * (β * V - u2) - c2) with h | h
  · rw [max_eq_right h]; constructor <;> intro h' <;> nlinarith
  · rw [max_eq_left h]; constructor <;> intro h' <;> nlinarith

/-- Corollary: For `pK ≤ c₂ < K`, `F` is used under early awareness and buried under joint arrival. -/
theorem cor_timing_wedge
    {V u1 u2 β q c2 p : ℝ}
    (hV : u1 + u2 < V) (hsup : (1 - β) * V < u1) (hp : 0 < p)
    (hc_lo : p * Kval V u1 u2 β q ≤ c2) (hc_hi : c2 < Kval V u1 u2 β q) :
    (let T := p * V + (1 - p) * (u1 + u2)
     let D2_early := u2 + max 0 (p * q * (β * V - u2) - c2)
     min (u1 + p * (V - (u1 + u2)) / 2) (T - D2_early) ≥ u1) ∧
    (let D2_late := u2 + max 0 (q * (β * V - u2) - c2)
     min (u1 + (V - (u1 + u2)) / 2) (V - D2_late) < u1) := by
  refine ⟨(prop_early (q := q) hV hp).mpr hc_lo, ?_⟩
  show min (u1 + (V - (u1 + u2)) / 2) (V - (u2 + max 0 (q * (β * V - u2) - c2))) < u1
  refine not_le.mp fun h => ?_
  have := (prop_late (q := q) (c2 := c2) hV hsup).mp h
  linarith

/-! ## Section 5: Proposition 4 (Pooling) and Remark 1 -/

/-- Shifted threshold `K(s̄) = K + s̄ - u₁`. -/
def Kbar (V u1 u2 β q s_bar : ℝ) : ℝ :=
  Kval V u1 u2 β q + s_bar - u1

/-- Proposition 4 (part 1): After an announcement with posterior `μ ∈ (0, 1]`,
player 2 accepts the fixed clause `s̄ < V - u₂` iff `c₂ ≥ μ K(s̄)`. -/
theorem prop_pooling_accept
    {V u1 u2 β q c2 s_bar μ : ℝ}
    (hs_hi : s_bar < V - u2) (hμ : 0 < μ) :
    μ * (V - s_bar) + (1 - μ) * u2 ≥ u2 + max 0 (μ * q * (β * V - u2) - c2) ↔
    c2 ≥ μ * Kbar V u1 u2 β q s_bar := by
  unfold Kbar Kval
  rcases le_total 0 (μ * q * (β * V - u2) - c2) with h | h
  · rw [max_eq_right h]; constructor <;> intro h' <;> nlinarith
  · rw [max_eq_left h]; constructor <;> intro h' <;> nlinarith

/-- Proposition 4 (part 2): Interior semi-separating equilibrium when `0 < c₂ < h K(s̄)/(h + l)`.
Shows `τ* ∈ (0, 1)`, `μ* = c₂/K(s̄)`, `a* ∈ (0, 1)`, player 2 strictly prefers searching on refusal,
and both protected disclosures `a* h τ*` and total public disclosures `(a* + (1 - a*)q) h τ*`
are independent of `h`. -/
theorem prop_pooling_interior
    {V u1 u2 β q c2 s_bar h l : ℝ}
    (hsup : (1 - β) * V < u1) (hs_lo : u1 < s_bar) (hs_hi : s_bar < V - u2)
    (hq : 0 < q) (hK : 0 < Kval V u1 u2 β q)
    (hh : 0 < h) (hl : 0 < l)
    (hc0 : 0 < c2) (hchi : c2 < h * Kbar V u1 u2 β q s_bar / (h + l)) :
    let Kb := Kbar V u1 u2 β q s_bar
    let Λ := q * ((1 - β) * V) + (1 - q) * u1
    let τ := l * c2 / (h * (Kb - c2))
    let μ := h * τ / (h * τ + l)
    let a := (u1 - Λ) / (s_bar - Λ)
    0 < τ ∧ τ < 1 ∧
    μ = c2 / Kb ∧
    0 < a ∧ a < 1 ∧
    a * s_bar + (1 - a) * Λ = u1 ∧
    0 < μ * q * (β * V - u2) - c2 ∧
    a * h * τ = a * (l * c2 / (Kb - c2)) ∧
    (a + (1 - a) * q) * h * τ = (a + (1 - a) * q) * (l * c2 / (Kb - c2)) := by
  intro Kb Λ τ μ a
  have hchi' : c2 < h * Kb / (h + l) := hchi
  have hKb_pos : 0 < Kb := by dsimp only [Kb, Kbar]; linarith
  have hhl : 0 < h + l := by linarith
  have hKb_gt_c2 : c2 < Kb := by
    have h1 : h * Kb / (h + l) < Kb := by
      rw [div_lt_iff₀ hhl]; nlinarith
    linarith [hchi']
  have hdenom : 0 < Kb - c2 := by linarith
  have hτ_pos : 0 < τ := by
    dsimp only [τ]; exact div_pos (mul_pos hl hc0) (mul_pos hh hdenom)
  have hτ_lt1 : τ < 1 := by
    dsimp only [τ]
    rw [div_lt_one (mul_pos hh hdenom)]
    have h1 : c2 * (h + l) < h * Kb := (lt_div_iff₀ hhl).mp hchi'
    nlinarith
  have hμ_eq : μ = c2 / Kb := by
    dsimp only [μ, τ]
    have hh0 : h ≠ 0 := ne_of_gt hh
    have hd0 : Kb - c2 ≠ 0 := ne_of_gt hdenom
    have hKb0 : Kb ≠ 0 := ne_of_gt hKb_pos
    have hden_pos : 0 < h * (l * c2 / (h * (Kb - c2))) + l :=
      add_pos (mul_pos hh (div_pos (mul_pos hl hc0) (mul_pos hh hdenom))) hl
    have hden0 : h * (l * c2 / (h * (Kb - c2))) + l ≠ 0 := ne_of_gt hden_pos
    field_simp
    ring
  have hΛ_lt : Λ < u1 := by
    dsimp only [Λ]; nlinarith [mul_pos hq (sub_pos.mpr hsup)]
  have hsΛ_pos : 0 < s_bar - Λ := by linarith
  have ha_pos : 0 < a := by dsimp only [a]; exact div_pos (by linarith) hsΛ_pos
  have ha_lt1 : a < 1 := by
    dsimp only [a]
    rw [div_lt_one hsΛ_pos]; linarith
  have hindiff : a * s_bar + (1 - a) * Λ = u1 := by
    dsimp only [a]
    have hne : s_bar - Λ ≠ 0 := ne_of_gt hsΛ_pos
    field_simp; ring
  have hsearch : 0 < μ * q * (β * V - u2) - c2 := by
    rw [hμ_eq]
    have hKb0 : Kb ≠ 0 := ne_of_gt hKb_pos
    have hKdef : Kb = q * (β * V - u2) - (V - (u1 + u2)) + s_bar - u1 := rfl
    have hsplit : q * (β * V - u2) = Kb + (V - s_bar - u2) := by rw [hKdef]; ring
    have hident : c2 / Kb * q * (β * V - u2) - c2 = c2 / Kb * (V - s_bar - u2) := by
      rw [mul_assoc, hsplit, mul_add, div_mul_cancel₀ c2 hKb0]; ring
    rw [hident]
    exact mul_pos (div_pos hc0 hKb_pos) (by linarith)
  have hhτ : h * τ = l * c2 / (Kb - c2) := by
    dsimp only [τ]
    have hh0 : h ≠ 0 := ne_of_gt hh
    rw [mul_div_assoc', mul_div_mul_left _ _ hh0]
  refine ⟨hτ_pos, hτ_lt1, hμ_eq, ha_pos, ha_lt1, hindiff, hsearch, ?_, ?_⟩
  · calc a * h * τ = a * (h * τ) := by ring
      _ = a * (l * c2 / (Kb - c2)) := by rw [hhτ]
  · rw [mul_assoc, hhτ]

/-- Remark 1: At the natural clause `s̄ = u₁`, `K(u₁) = K`, `a* = 1`, and player 2 accepts
for every `τ ≤ τ*`. -/
theorem remark_natural_clause
    {V u1 u2 β q c2 h l τ : ℝ}
    (_hV : u1 + u2 < V) (_hsup : (1 - β) * V < u1)
    (_hq : 0 < q) (_hK : 0 < Kval V u1 u2 β q)
    (hh : 0 < h) (hl : 0 < l) (_hc0 : 0 < c2) (hcK : c2 < Kval V u1 u2 β q)
    (hτ0 : 0 < τ) (hτle : τ ≤ l * c2 / (h * (Kval V u1 u2 β q - c2))) :
    Kbar V u1 u2 β q u1 = Kval V u1 u2 β q ∧
    c2 ≥ (h * τ / (h * τ + l)) * Kval V u1 u2 β q := by
  refine ⟨by unfold Kbar; ring, ?_⟩
  have hdenom : 0 < Kval V u1 u2 β q - c2 := by linarith
  have h1 : τ * (h * (Kval V u1 u2 β q - c2)) ≤ l * c2 :=
    (le_div_iff₀ (mul_pos hh hdenom)).mp hτle
  have hden2 : 0 < h * τ + l := add_pos (mul_pos hh hτ0) hl
  rw [ge_iff_le, div_mul_eq_mul_div, div_le_iff₀ hden2]
  nlinarith

/-! ## Numerical Example -/

/-- Numerical example from the note: `u₁ = 6, u₂ = 2, β = 0.5, V = 10, q = 0.9, p = 0.2`
lies in the suppression region `8 < V < 12`, with `K = 0.70` and `pK = 0.14`. -/
theorem example_numerical :
    (6 : ℝ) + 2 < 10 ∧
    (1 - (0.5 : ℝ)) * 10 < 6 ∧
    Kval 10 6 2 0.5 0.9 = 0.7 ∧
    (0.2 : ℝ) * Kval 10 6 2 0.5 0.9 = 0.14 := by
  unfold Kval
  norm_num

end

end SpeakingOfDoors
