import Mathlib

open Filter Topology

noncomputable def stripRatio37327 (k : ℕ) : ℝ :=
  ((k : ℝ) + 1) * ((k : ℝ)^2 - 1) / ((k : ℝ)^2 + k - Real.sqrt (2 * (k : ℝ) + 2))

noncomputable def printedCost37327 (n k : ℕ) : ℕ :=
  (n - k)^2 + k^2 + 2 * (⌊stripRatio37327 k * (n - k : ℕ)⌋₊ + 1)

noncomputable def optimizedCost37327 (n : ℕ) : ℕ :=
  sInf {u : ℕ | ∃ k : ℕ, 2 ≤ k ∧ k ≤ n - 2 ∧ printedCost37327 n k = u}

def wishpool_target_prop : Prop :=
  ∀ n : ℕ, 4 ≤ n → (optimizedCost37327 n < n^2 + n + 1 ↔ n = 46 ∨ n = 48 ∨ 50 ≤ n)
