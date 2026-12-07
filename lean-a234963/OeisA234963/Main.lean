import OeisA234963.Generated.TableSpec
import OeisA234963.Generated.Cover
import OeisA234963.Generated.FactorsAll
import OeisA234963.Generated.FermatAll

/-!
# Sun's conjecture in OEIS A234963 is false

[OEIS A234963](https://oeis.org/A234963) (Zhi-Wei Sun, January 2014), with `σ` the sum of divisors
and `φ` Euler's totient: `a(n)` is the number of ways to write `n = k + m` with `k > 0` and `m > 2`
such that `C(2σ(k) + φ(m), σ(k) + φ(m)/2) - 1` is prime, and the conjecture says `a(n) > 0` for all
`n ≥ 180`.

It fails at `n = 28113`: the number is composite for every `k` from `1` to `28110`.
-/

namespace OeisA234963

/-- For `n = 28113` no way of writing `n = k + m` with `k > 0`, `m > 2` gives a prime. -/
theorem no_prime_at_28113 (k m : ℕ) (hk : 0 < k) (hm : 2 < m) (hkm : k + m = 28113) :
    ¬ (Nat.choose (2 * (∑ d ∈ k.divisors, d) + Nat.totient m)
      ((∑ d ∈ k.divisors, d) + Nat.totient m / 2) - 1).Prime := by
  rw [choose_eq_Bn hm]
  have hm' : m = 28113 - k := by omega
  have hN : nOf k = sigma k + m.totient / 2 := by
    rw [nOf, (tables_eq k (by omega)).2, ← hm', (tables_eq m (by omega)).1]
  rw [← hN]
  exact comp_of_isCertIn facAll ferAll (cover k (by omega) (by omega))

/-- The conjecture is false. -/
theorem conjecture_false :
    ¬ ∀ n : ℕ, 180 ≤ n → ∃ k m : ℕ, 0 < k ∧ 2 < m ∧ k + m = n ∧
      (Nat.choose (2 * (∑ d ∈ k.divisors, d) + Nat.totient m)
        ((∑ d ∈ k.divisors, d) + Nat.totient m / 2) - 1).Prime := by
  intro h
  obtain ⟨k, m, hk, hm, hkm, hp⟩ := h 28113 (by norm_num)
  exact no_prime_at_28113 k m hk hm hkm hp

/-! ## The same statement in the form used by Left to Solve

The two definitions below are copied from `statements/oeis-a234963.lean` of
lefttosolve2/open-math-agents, where the conjecture is `∀ n, 180 ≤ n → 0 < a n`. -/

/-- The condition in the name of A234963 on a tuple, for a given n. -/
def P (n : ℕ) (k m : ℕ) : Prop :=
  0 < k ∧ 2 < m ∧ k + m = n ∧
  (Nat.choose (2 * (∑ d ∈ k.divisors, d) + Nat.totient m)
    ((∑ d ∈ k.divisors, d) + Nat.totient m / 2) - 1).Prime

/-- A234963: the number of representations of n described in the OEIS name. -/
noncomputable def a (n : ℕ) : ℕ :=
  Set.ncard {t : ℕ × ℕ | P n t.1 t.2}

theorem a_28113 : a 28113 = 0 := by
  have h : {t : ℕ × ℕ | P 28113 t.1 t.2} = ∅ := by
    ext t
    simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨hk, hm, hkm, hp⟩
    exact no_prime_at_28113 t.1 t.2 hk hm hkm hp
  rw [a, h, Set.ncard_empty]

/-- The Left to Solve statement is false. -/
theorem not_main : ¬ ∀ n : ℕ, 180 ≤ n → 0 < a n := by
  intro h
  have := h 28113 (by norm_num)
  rw [a_28113] at this
  exact lt_irrefl 0 this

end OeisA234963

#print axioms OeisA234963.conjecture_false
#print axioms OeisA234963.not_main
