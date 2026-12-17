import Target

private theorem remainder_bounds {x : ℝ} (hx : 2 ≤ x) :
    x + 1 / (3 * x) ≤ (x + 1) * (x ^ 2 - 1) /
      (x ^ 2 + x - Real.sqrt (2 * x + 2)) := by
  let s := Real.sqrt (2 * x + 2)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s ^ 2 = 2 * x + 2 := Real.sq_sqrt (by linarith)
  have hs : 2 ≤ s := by nlinarith
  have hsx : s ≤ x + 1 := by
    nlinarith [sq_nonneg (x - 2), mul_nonneg (sub_nonneg.mpr hx) (show 0 ≤ x + 2 by linarith)]
  let den := x ^ 2 + x - s
  have hd : 0 < den := by dsimp [den]; nlinarith
  have he : (x + 1) * (x ^ 2 - 1) - x * den = x * s - (x + 1) := by
    dsimp [den]
    ring
  have hr : x - 1 ≤ (x + 1) * (x ^ 2 - 1) - x * den := by
    rw [he]
    nlinarith [mul_nonneg (show 0 ≤ x by linarith) (sub_nonneg.mpr hs)]
  have hd' : den ≤ 3 * x * (x - 1) := by
    dsimp [den]
    nlinarith [mul_nonneg (show 0 ≤ x by linarith) (sub_nonneg.mpr hx)]
  apply (le_div_iff₀ hd).mpr
  rw [add_mul]
  have hr' : 1 / (3 * x) * den ≤ x - 1 := by
    rw [one_div, inv_mul_eq_div]
    exact (div_le_iff₀ (by linarith : 0 < 3 * x)).mpr (by simpa [mul_comm] using hd')
  linarith

private theorem remainder_upper {x : ℝ} (hx : 3 ≤ x) :
    (x + 1) * (x ^ 2 - 1) / (x ^ 2 + x - Real.sqrt (2 * x + 2)) < x + 1 / 2 := by
  let s := Real.sqrt (2 * x + 2)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s ^ 2 = 2 * x + 2 := Real.sq_sqrt (by linarith)
  have hsx : s ≤ x + 1 := by nlinarith [sq_nonneg (x - 1)]
  have hd : 0 < x ^ 2 + x - s := by nlinarith
  have hsq : ((x + 1) * (x + 2)) ^ 2 - ((2 * x + 1) * s) ^ 2 =
      (x + 1) * (x ^ 2 * (x - 3) + 2) := by
    simp only [mul_pow, hs2]
    ring
  have hp : 0 < (x + 1) * (x ^ 2 * (x - 3) + 2) := by
    exact mul_pos (by linarith) (by nlinarith [mul_nonneg (sq_nonneg x) (sub_nonneg.mpr hx)])
  have hlt : (2 * x + 1) * s < (x + 1) * (x + 2) := by
    have h1 : 0 ≤ (2 * x + 1) * s := mul_nonneg (by linarith) hs0
    have h2 : 0 ≤ (x + 1) * (x + 2) := by positivity
    nlinarith
  apply (div_lt_iff₀ hd).mpr
  nlinarith only [hlt]


private theorem cost_at_top {n : ℕ} (hn : 5 ≤ n) :
    printedCost37327 n (n - 2) = n ^ 2 + 2 := by
  let k := n - 2
  have hk : 3 ≤ k := by dsimp [k]; omega
  have hnk : n - k = 2 := by dsimp [k]; omega
  have hn' : n = k + 2 := by dsimp [k]; omega
  have hkr : 3 ≤ (k : ℝ) := by exact_mod_cast hk
  have hlo := remainder_bounds (show 2 ≤ (k : ℝ) by linarith)
  have hup := remainder_upper hkr
  have hp : 0 < 1 / (3 * (k : ℝ)) := by positivity
  have hfloor : ⌊stripRatio37327 k * (2 : ℝ)⌋₊ = 2 * k := by
    have hnon : 0 ≤ stripRatio37327 k * (2 : ℝ) := by
      unfold stripRatio37327
      linarith
    apply (Nat.floor_eq_iff hnon).mpr
    simp only [Nat.cast_mul, Nat.cast_ofNat]
    unfold stripRatio37327
    constructor <;> linarith
  change printedCost37327 n k = _
  rw [printedCost37327, hnk, Nat.cast_ofNat, hfloor, hn']
  ring

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  have hcost : optimizedCost37327 11 ≤ printedCost37327 11 9 := by
    exact Nat.sInf_le (s := {u : ℕ | ∃ k : ℕ,
      2 ≤ k ∧ k ≤ 11 - 2 ∧ printedCost37327 11 k = u})
      ⟨9, by decide, by decide, rfl⟩
  have hc := cost_at_top (n := 11) (by decide)
  norm_num at hc
  rw [hc] at hcost
  have hv : optimizedCost37327 11 < 11 ^ 2 + 11 + 1 :=
    lt_of_le_of_lt hcost (by decide)
  exact (by decide : ¬ ((11 : ℕ) = 46 ∨ 11 = 48 ∨ 50 ≤ 11)) ((h 11 (by decide)).mp hv)
