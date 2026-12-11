import Target

open Nat

private theorem lucas_fib (n : ℕ) :
    (a339669Lucas n : ℤ) = 2 * (fib (n + 1) : ℤ) - (fib n : ℤ) := by
  induction n using Nat.twoStepInduction with
  | zero => decide
  | one => decide
  | more n h₀ h₁ =>
    rw [a339669Lucas, Nat.cast_add, h₀, h₁,
      fib_add_two (n := n + 1), fib_add_two (n := n), Nat.cast_add, Nat.cast_add]
    push_cast
    ring

private theorem cassini (n : ℕ) :
    (fib (n + 1) : ℤ) ^ 2 - (fib n : ℤ) * (fib (n + 1) : ℤ) -
      (fib n : ℤ) ^ 2 = (-1 : ℤ) ^ n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [pow_succ, fib_add_two (n := n), Nat.cast_add]
    linear_combination -ih

private theorem norm_odd (n : ℕ) (hn : Odd n) :
    (a339669Lucas n : ℤ) ^ 2 + 1 = 5 * (fib n : ℤ) ^ 2 - 3 := by
  have h := cassini n
  rw [hn.neg_pow, one_pow] at h
  rw [lucas_fib]
  linear_combination 4 * h

private theorem fib_triple_odd (n : ℕ) (hn : Odd n) :
    fib (3 * n) = fib n * (a339669Lucas n ^ 2 + 1) := by
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by obtain ⟨r, hr⟩ := hn; omega⟩
  have h₀ := fib_add (2 * (j + 1) - 1) (j + 1)
  have ht : 2 * (j + 1) - 1 + (j + 1) + 1 = 3 * (j + 1) := by omega
  have h₂ : 2 * (j + 1) - 1 = 2 * j + 1 := by omega
  have h₃ : 2 * (j + 1) - 1 + 1 = 2 * (j + 1) := by omega
  rw [ht, h₃, h₂, fib_two_mul_add_one, fib_two_mul] at h₀
  have hge : fib (j + 1) ≤ 2 * fib (j + 1 + 1) := by
    have := fib_le_fib_succ (n := j + 1)
    omega
  have hZ := congrArg (fun x : ℕ => (x : ℤ)) h₀
  push_cast [Nat.cast_sub hge] at hZ
  have hb : (fib j : ℤ) = (fib (j + 1 + 1) : ℤ) - (fib (j + 1) : ℤ) := by
    rw [fib_add_two (n := j), Nat.cast_add]
    ring
  rw [hb] at hZ
  have hc := cassini (j + 1)
  rw [hn.neg_pow, one_pow] at hc
  zify
  rw [lucas_fib]
  linear_combination hZ - (fib (j + 1) : ℤ) * hc

private theorem lucas_even_three (n : ℕ) : 2 ∣ a339669Lucas (3 * n) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [show 3 * (n + 1) = (3 * n + 1) + 2 by omega, a339669Lucas]
    rw [show 3 * n + 1 + 1 = 3 * n + 2 by omega, a339669Lucas]
    convert dvd_add ih (dvd_mul_right 2 (a339669Lucas (3 * n + 1))) using 1
    ring

private theorem fib_dvd_index {k n : ℕ} (hk : 3 ≤ k) (h : fib k ∣ fib n) : k ∣ n := by
  have hg : fib (Nat.gcd k n) = fib k := by
    rw [fib_gcd, Nat.gcd_eq_left h]
  have hle := Nat.gcd_le_left n (by omega : 0 < k)
  have hge : k ≤ Nat.gcd k n := by
    by_contra hlt
    have hlt' := (fib_lt_fib (m := 2) (by decide)).2 (show 2 < k by omega)
    have hge' : 2 ≤ Nat.gcd k n := by
      by_contra hs
      have hl := fib_mono (show Nat.gcd k n ≤ 2 by omega)
      omega
    exact ((fib_lt_fib hge').2 (by omega)).ne hg
  have he : Nat.gcd k n = k := le_antisymm hle hge
  exact he ▸ Nat.gcd_dvd_right k n

theorem wishpool_solution : wishpool_target_prop := by
  intro n
  let m := 6 * n + 3
  let S : Set ℕ := {d | 0 < d ∧ d ∣ (a339669Lucas m ^ 2 + 1) ∧ ∃ k, fib k = d}
  change S.ncard = 1
  have hm : Odd m := ⟨3 * n + 1, by dsimp [m]; omega⟩
  have hEven : 2 ∣ a339669Lucas m := by
    rw [show m = 3 * (2 * n + 1) by dsimp [m]; omega]
    exact lucas_even_three _
  have hoddValue : ¬ 2 ∣ a339669Lucas m ^ 2 + 1 := by
    obtain ⟨v, hv⟩ := hEven
    rw [hv, mul_pow, show (2 : ℕ) ^ 2 = 2 * 2 by decide, mul_assoc]
    omega
  have hS : S = {1} := by
    ext d
    change (0 < d ∧ d ∣ (a339669Lucas m ^ 2 + 1) ∧ ∃ k : ℕ, fib k = d) ↔ d = 1
    constructor
    · rintro ⟨hd, hdvd, k, rfl⟩
      by_contra hne
      have hk : 3 ≤ k := by
        by_contra hsmall
        have hcases : k = 0 ∨ k = 1 ∨ k = 2 := by omega
        rcases hcases with rfl | rfl | rfl
        · exact (by simpa using hd : False)
        · exact hne (by decide)
        · exact hne (by decide)
      have hidx : k ∣ 3 * m := by
        apply fib_dvd_index hk
        rw [fib_triple_odd m hm]
        exact dvd_mul_of_dvd_right hdvd _
      have hnotthree : ¬ 3 ∣ k := by
        intro h
        have hz : 2 ∣ fib k := by
          have h' := fib_dvd 3 k h
          rwa [show fib 3 = 2 by decide] at h'
        exact hoddValue (dvd_trans hz hdvd)
      have hcop : Nat.Coprime 3 k := (Nat.prime_three.coprime_iff_not_dvd).2 hnotthree
      have hk_m : k ∣ m := hcop.symm.dvd_of_dvd_mul_left hidx
      have hdivfib : fib k ∣ fib m := fib_dvd k m hk_m
      have hA : (fib k : ℤ) ∣ (a339669Lucas m : ℤ) ^ 2 + 1 := by exact_mod_cast hdvd
      have hB : (fib k : ℤ) ∣ 5 * (fib m : ℤ) ^ 2 := by
        exact dvd_mul_of_dvd_right (dvd_pow (by exact_mod_cast hdivfib : (fib k : ℤ) ∣ (fib m : ℤ))
          (by decide : 2 ≠ 0)) _
      have hC : (fib k : ℤ) ∣ 3 := by
        have h := dvd_sub hB hA
        rw [norm_odd m hm] at h
        convert h using 1
        ring
      have hnat : fib k ∣ 3 := by exact_mod_cast hC
      have hbound : k ≤ 4 := by
        by_contra h
        have hf := fib_mono (show 5 ≤ k by omega)
        have := Nat.le_of_dvd (by decide : 0 < 3) hnat
        norm_num [show fib 5 = 5 by decide] at hf
        omega
      interval_cases k
      · exact hnotthree (by decide)
      · have hh : 2 ∣ m := dvd_trans (by decide : 2 ∣ 4) hk_m
        obtain ⟨v, hv⟩ := hh
        obtain ⟨w, hw⟩ := hm
        omega
    · rintro rfl
      exact ⟨by decide, one_dvd _, ⟨1, by decide⟩⟩
  rw [hS, Set.ncard_singleton]
