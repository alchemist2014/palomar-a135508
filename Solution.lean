module

public import Mathlib

@[expose] public section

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


/-!
# Unconditional results on OEIS A135508 (McEachen's conjecture)

Research file, 2026-11-28. Author of this file: Claude Opus 5.5 (claude-opus-5-5), directed by
GitHub user alchemist2014. The p ≡ 2 (mod 3) case (`case_mod_three`) was independently formalized earlier on
Left to Solve by @harshshah1618 (reduction R1, 2026-11-26); it is reproved here only as a building block.

New relative to Cloitre, arXiv:2510.18891 v3 (where these are proved only under hypothesis C1):
* `twin` : for twin primes (p, p+2), p > 5:  a(p-1) = p  and  a(p+1) = 1   (cf. Prop 6.3, Cor 6.4).
* `prime_enters` : every prime l divides x(N) for some N  (via Dirichlet's theorem).
* `eventually_mod` : for each prime l, a(p-1) = p for all sufficiently large primes p ≡ 2 (mod l).
-/

namespace A135508Research
open OeisA135508

/-- c(k) := k / gcd(x(k-1), k), the multiplicative increment. -/
abbrev c (k : ℕ) : ℕ := k / Nat.gcd (x (k - 1)) k

lemma x_pos : ∀ n, 1 ≤ n → 0 < x n
  | 0, h => by omega
  | 1, _ => by decide
  | n + 2, _ => by
    have := x_pos (n + 1) (by omega)
    change 0 < 2 * x (n + 1) + Nat.lcm (x (n + 1)) (n + 2)
    omega

lemma x_succ (n : ℕ) (hn : 1 ≤ n) : x (n + 1) = x n * (2 + c (n + 1)) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  change 2 * x (k + 1) + Nat.lcm (x (k + 1)) (k + 2) = x (k + 1) * (2 + (k + 2) / Nat.gcd (x (k + 1)) (k + 2))
  rw [Nat.lcm_eq_mul_div, Nat.mul_div_assoc _ (Nat.gcd_dvd_right _ _)]
  ring

lemma c_le (k : ℕ) : c k ≤ k := Nat.div_le_self _ _

lemma c_dvd (k : ℕ) : c k ∣ k := Nat.div_dvd_of_dvd (Nat.gcd_dvd_right _ _)

lemma x_dvd_of_le {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) : x m ∣ x n := by
  induction n, hmn using Nat.le_induction with
  | base => exact dvd_rfl
  | succ k hk ih => rw [x_succ k (by omega)]; exact ih.trans (Nat.dvd_mul_right _ _)

lemma a_eq (n : ℕ) (hn : 1 ≤ n) : a n = c (n + 1) := by
  rw [a, if_neg (by omega), x_succ n hn, Nat.mul_div_cancel_left _ (x_pos n hn)]
  simp

lemma x_four : x 4 = 60 := by decide

/-- If a prime `p` divides `x n` then it divides some factor `2 + c k`, `2 ≤ k ≤ n`. -/
lemma factor_of_dvd {p : ℕ} (hp : p.Prime) :
    ∀ n, 1 ≤ n → p ∣ x n → ∃ k, 2 ≤ k ∧ k ≤ n ∧ p ∣ 2 + c k := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => intro h; exact absurd (Nat.le_of_dvd one_pos (by simpa [x] using h)) (by have := hp.two_le; omega)
  | succ n hn ih =>
    intro h
    rw [x_succ n hn] at h
    rcases hp.dvd_mul.mp h with h1 | h2
    · obtain ⟨k, hk2, hkn, hk⟩ := ih h1
      exact ⟨k, hk2, by omega, hk⟩
    · exact ⟨n + 1, by omega, le_rfl, h2⟩

/-- Entry lemma: if `p ≥ 5` is prime and `p ∣ x (p - 1)`, then `x (p - 3)` and `p - 2` are coprime. -/
lemma entry {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) (h : p ∣ x (p - 1)) :
    Nat.Coprime (x (p - 3)) (p - 2) := by
  obtain ⟨k, hk2, hkp, hdk⟩ := factor_of_dvd hp (p - 1) (by omega) h
  have hck : c k ≤ k := c_le k
  have hpos : 0 < 2 + c k := by omega
  have hle : p ≤ 2 + c k := Nat.le_of_dvd hpos hdk
  have hc : c k = p - 2 := by
    obtain ⟨t, ht⟩ := hdk
    rcases t with _ | _ | t
    · omega
    · omega
    · have : p * 2 ≤ p * (t + 1 + 1) := Nat.mul_le_mul_left _ (by omega)
      omega
  -- (p - 2) ∣ k and k ≤ p - 1 force k = p - 2
  have hdvd : p - 2 ∣ k := hc ▸ c_dvd k
  have hk : k = p - 2 := by
    obtain ⟨t, ht⟩ := hdvd
    rcases t with _ | _ | t
    · omega
    · omega
    · have : (p - 2) * 2 ≤ (p - 2) * (t + 1 + 1) := Nat.mul_le_mul_left _ (by omega)
      omega
  subst hk
  -- c (p - 2) = p - 2 means the gcd is 1
  have hg : Nat.gcd (x (p - 2 - 1)) (p - 2) ∣ p - 2 := Nat.gcd_dvd_right _ _
  have hgpos : 0 < Nat.gcd (x (p - 2 - 1)) (p - 2) := Nat.gcd_pos_of_pos_right _ (by omega)
  have h1 : Nat.gcd (x (p - 2 - 1)) (p - 2) = 1 := by
    have := Nat.div_mul_cancel hg
    unfold c at hc
    rw [hc] at this
    have h' : (p - 2) * Nat.gcd (x (p - 2 - 1)) (p - 2) = (p - 2) * 1 := by linarith
    exact Nat.eq_of_mul_eq_mul_left (by omega) h'
  have e : p - 2 - 1 = p - 3 := by omega
  rw [e] at h1
  exact h1

/-- `a (p - 1) = p` exactly when the prime `p` does not divide `x (p - 1)`. -/
lemma a_prime_of_not_dvd {p : ℕ} (hp : p.Prime) (h : ¬ p ∣ x (p - 1)) : a (p - 1) = p := by
  have h2 := hp.two_le
  rw [a_eq _ (by omega), Nat.sub_add_cancel (by omega)]
  have hc : Nat.Coprime (x (p - 1)) p := (hp.coprime_iff_not_dvd.mpr h).symm
  unfold c
  rw [show p - 1 = p - 1 from rfl, hc.gcd_eq_one, Nat.div_one]

/-- Transfer: if a prime `l` divides `x N`, then `a (p - 1) = p` for every prime `p ≥ N + 4`
with `l ∣ p - 2`. -/
theorem transfer {l N p : ℕ} (hl : l.Prime) (hN : 1 ≤ N) (hlN : l ∣ x N)
    (hp : p.Prime) (hpN : N + 4 ≤ p) (hlp : l ∣ p - 2) : a (p - 1) = p := by
  apply a_prime_of_not_dvd hp
  intro h
  have hcop := entry hp (by omega) h
  have h1 : l ∣ x (p - 3) := hlN.trans (x_dvd_of_le hN (by omega))
  have := Nat.dvd_gcd h1 hlp
  rw [hcop.gcd_eq_one] at this
  exact hl.one_lt.ne' (Nat.dvd_one.mp this)

lemma c_eq_of_a {p : ℕ} (hp : 2 ≤ p) (ha : a (p - 1) = p) : c p = p := by
  have := a_eq (p - 1) (by omega)
  rw [Nat.sub_add_cancel (by omega)] at this
  rw [← this, ha]

lemma x_at_fresh {p : ℕ} (hp : 2 ≤ p) (ha : a (p - 1) = p) : x p = x (p - 1) * (2 + p) := by
  have := x_succ (p - 1) (by omega)
  rw [Nat.sub_add_cancel (by omega), c_eq_of_a hp ha] at this
  exact this

/-- McEachen's conjecture for primes `p ≡ 2 (mod 3)` (also on Left to Solve, @harshshah1618). -/
theorem case_mod_three {p : ℕ} (hp : p.Prime) (h3 : p % 3 = 2) (h5 : p ≠ 5) : a (p - 1) = p := by
  by_cases h2 : p = 2
  · subst h2; decide
  have hp2 := hp.two_le
  have h8 : p ≠ 8 := by rintro rfl; exact absurd hp (by decide)
  have h11 : 11 ≤ p := by omega
  exact transfer Nat.prime_three (N := 4) (by norm_num) (by rw [x_four]; norm_num) hp (by omega)
    (by omega)

/-- Twin primes, unconditionally (Cloitre's Prop 6.3 / Cor 6.4 assume hypothesis C1). -/
theorem twin {p : ℕ} (hp : p.Prime) (hq : (p + 2).Prime) (h5 : 5 < p) :
    a (p - 1) = p ∧ a (p + 1) = 1 := by
  have h3 : p % 3 = 2 := by
    have hp3 : ¬ 3 ∣ p := fun h => by
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h; omega
    have hq3 : ¬ 3 ∣ p + 2 := fun h => by
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp h; omega
    omega
  have ha := case_mod_three hp h3 (by omega)
  refine ⟨ha, ?_⟩
  -- x p = x (p-1) * (2 + p), so (p+2) ∣ x p ∣ x (p+1)
  have hxp : x p = x (p - 1) * (2 + p) := x_at_fresh (by omega) ha
  have hd : p + 2 ∣ x (p + 1) :=
    (show p + 2 ∣ x p by rw [hxp]; exact ⟨x (p - 1), by ring⟩).trans (x_dvd_of_le (by omega) (by omega))
  rw [a_eq _ (by omega)]
  unfold c
  rw [show p + 1 + 1 - 1 = p + 1 by omega, show p + 1 + 1 = p + 2 by omega,
    Nat.gcd_eq_right hd, Nat.div_self (by omega)]

/-- Every prime eventually divides `x`. Uses Dirichlet's theorem (Mathlib). -/
theorem prime_enters {l : ℕ} (hl : l.Prime) : ∃ N, 1 ≤ N ∧ l ∣ x N := by
  by_cases h2 : l = 2
  · exact ⟨4, by norm_num, by rw [h2, x_four]; norm_num⟩
  by_cases h3 : l = 3
  · exact ⟨4, by norm_num, by rw [h3, x_four]; norm_num⟩
  have hl5 : 5 ≤ l := by
    have := hl.two_le
    have h4 : l ≠ 4 := by rintro rfl; exact absurd hl (by decide)
    omega
  have hl3 : ¬ 3 ∣ l := fun h => h3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hl).mp h).symm
  -- residue r0 with r0 ≡ -2 (mod l) and r0 ≡ 2 (mod 3)
  set r0 := if l % 3 = 1 then l - 2 else 2 * l - 2 with hr0
  have hr03 : r0 % 3 = 2 := by rw [hr0]; split_ifs <;> omega
  have hr0l : l ∣ r0 + 2 := by
    rw [hr0]; split_ifs
    · exact ⟨1, by omega⟩
    · exact ⟨2, by omega⟩
  have hcop : Nat.Coprime r0 (3 * l) := by
    apply Nat.Coprime.mul_right
    · rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Nat.prime_three]; omega
    · rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd hl]
      intro hd
      have h22 : l ∣ 2 := (Nat.dvd_add_right hd).mp hr0l
      have := Nat.le_of_dvd (by norm_num) h22; omega
  have : NeZero (3 * l) := ⟨by omega⟩
  obtain ⟨r, hr5, hr, hrmod⟩ :=
    Nat.forall_exists_prime_gt_and_eq_mod ((ZMod.isUnit_iff_coprime r0 (3 * l)).mpr hcop) 5
  rw [ZMod.natCast_eq_natCast_iff'] at hrmod
  have hr3 : r % 3 = 2 := by
    have h := congrArg (· % 3) hrmod
    rw [Nat.mod_mod_of_dvd _ (Dvd.intro l rfl), Nat.mod_mod_of_dvd _ (Dvd.intro l rfl)] at h
    omega
  have hrl : l ∣ r + 2 := by
    have h := congrArg (· % l) hrmod
    rw [Nat.mod_mod_of_dvd _ (Dvd.intro_left 3 rfl), Nat.mod_mod_of_dvd _ (Dvd.intro_left 3 rfl)] at h
    apply Nat.dvd_of_mod_eq_zero
    rw [Nat.add_mod, h, ← Nat.add_mod]
    exact Nat.mod_eq_zero_of_dvd hr0l
  have ha := case_mod_three hr hr3 (by omega)
  refine ⟨r, by omega, ?_⟩
  rw [x_at_fresh (by omega) ha]
  exact (show l ∣ 2 + r by rwa [add_comm]).trans (Dvd.intro_left (x (r - 1)) rfl)

/-- For each prime `l`, McEachen's conclusion holds for all large primes `p ≡ 2 (mod l)`. -/
theorem eventually_mod {l : ℕ} (hl : l.Prime) :
    ∃ M, ∀ p, p.Prime → l ∣ p - 2 → M < p → a (p - 1) = p := by
  obtain ⟨N, hN, hlN⟩ := prime_enters hl
  exact ⟨N + 3, fun p hp hlp hM => transfer hl hN hlN hp (by omega) hlp⟩

end A135508Research

#print axioms A135508Research.twin
#print axioms A135508Research.eventually_mod
