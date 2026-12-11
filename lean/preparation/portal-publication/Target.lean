import Mathlib

def a339669Lucas : ℕ → ℕ
  | 0 => 2
  | 1 => 1
  | n + 2 => a339669Lucas (n + 1) + a339669Lucas n

noncomputable def a339669Count (n : ℕ) : ℕ :=
  Set.ncard {d : ℕ | 0 < d ∧ d ∣ (a339669Lucas n ^ 2 + 1) ∧
    ∃ k : ℕ, Nat.fib k = d}

def wishpool_target_prop : Prop :=
  ∀ n : ℕ, a339669Count (6 * n + 3) = 1
