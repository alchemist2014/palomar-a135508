module

public import Mathlib

@[expose] public section

/-!
# Unconditional results on OEIS A135508 (McEachen's conjecture)

x(1) = 1, x(n) = 2 x(n-1) + lcm(x(n-1), n), a(n) = x(n+1)/x(n) - 2 (OEIS A135508).
McEachen's conjecture (Sep 2025): for every prime p with p - 2 not prime, a(p-1) = p.
The statements below are unconditional subcases of the conjecture.
-/

namespace OeisA135508

/-- Auxiliary sequence $x(n)$ with $x(1)=1$ and $x(n) = 2 x(n-1) + \operatorname{lcm}(x(n-1),n)$. -/
def x : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | n + 1 => 2 * x n + Nat.lcm (x n) (n + 1)

/-- $a(n) = x(n+1)/x(n) - 2$ for $n \ge 1$, and $a(0) = 0$. -/
def a (n : ℕ) : ℕ :=
  if n = 0 then 0 else (x (n + 1) / x n) - 2

end OeisA135508

namespace A135508Research
open OeisA135508

/-- McEachen's conjecture for primes `p ≡ 2 (mod 3)`. -/
theorem case_mod_three {p : ℕ} (hp : p.Prime) (h3 : p % 3 = 2) (h5 : p ≠ 5) : a (p - 1) = p := by
  sorry

/-- For twin primes `(p, p + 2)` with `p > 5`: `a(p - 1) = p` and `a(p + 1) = 1`. -/
theorem twin {p : ℕ} (hp : p.Prime) (hq : (p + 2).Prime) (h5 : 5 < p) :
    a (p - 1) = p ∧ a (p + 1) = 1 := by
  sorry

/-- Every prime divides `x N` for some `N`. -/
theorem prime_enters {l : ℕ} (hl : l.Prime) : ∃ N, 1 ≤ N ∧ l ∣ x N := by
  sorry

/-- For each prime `l`, McEachen's conclusion holds for all large primes `p ≡ 2 (mod l)`. -/
theorem eventually_mod {l : ℕ} (hl : l.Prime) :
    ∃ M, ∀ p, p.Prime → l ∣ p - 2 → M < p → a (p - 1) = p := by
  sorry

end A135508Research
