import Mathlib.Data.Nat.Basic

def yangAdmissible (d x : ℕ) : Prop :=
  10 ^ (d - 1) ≤ x ∧ x < 10 ^ d ∧
    ∀ i : ℕ, 10 ^ i ≤ x ^ 2 → 5 < (x ^ 2 / 10 ^ i) % 10

def yangMaximum (d x : ℕ) : Prop :=
  yangAdmissible d x ∧ ∀ y : ℕ, yangAdmissible d y → y ≤ x

def yangEven (n : ℕ) : ℕ :=
  100 ^ n - (5 * 10 ^ n + 1) / 3

def wishpool_target_prop : Prop :=
  ∀ n : ℕ, 5 ≤ n →
    yangMaximum (2 * n) (yangEven n) ∧
    yangMaximum (2 * n + 1) (10 * yangEven n + 6)
