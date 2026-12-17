import Mathlib

noncomputable def unitDistancePairs {d : ℕ} (points : Finset (EuclideanSpace ℝ (Fin d))) : ℕ := by
  classical
  exact ((points.powersetCard 2).filter fun pair =>
    ∃ x ∈ pair, ∃ y ∈ pair, dist x y = 1).card

noncomputable def maxUnitDistances (d n : ℕ) : ℕ :=
  sSup {k : ℕ | ∃ points : Finset (EuclideanSpace ℝ (Fin d)),
    points.card = n ∧ unitDistancePairs points = k}

def turanNumber (p n : ℕ) : ℕ :=
  let q := n / p
  let r := n % p
  (n ^ 2 - ((p - r) * q ^ 2 + r * (q + 1) ^ 2)) / 2

def wishpool_target_prop : Prop :=
  ∀ d : ℕ, 6 ≤ d → Even d → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    let p := d / 2
    let r := n % (4 * p)
    let t := turanNumber p n
    maxUnitDistances d n =
      if r < p then t + n - r
      else if r < 3 * p then t + n - p
      else t + n + r - 2 * d
