/-
Formalization by Colin Snyder (Star Fleet Math), hosted and audited by Will Blair.
Source revision 4f915a323443bfb1709a6805a013812016dca88a of williamjblair/lean-proofs.
Adapted to this topic’s pinned Lean and Mathlib versions.

MIT License

Copyright (c) 2026 Will Blair

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.

---

NOTICE — third-party files

ErdosProblems/Erdos154.lean is a third-party formalization included as a build
dependency for the 154 sumset proof. It is the Lean formalization of Lindström's
residue-distribution theorem for Sidon sets (formal authors Aristotle and Wouter
van Doorn), hosted via plby/lean-proofs, and is used under its original license
as stated in its file header. Mathlib is licensed under Apache-2.0.
-/

import Research.Defs

open Nat Finset

namespace Research

/-- If the block is nonempty, its starting value divides its product. -/
theorem start_dvd_consecutiveProduct {k m : ℕ} (hk : 0 < k) :
    m ∣ consecutiveProduct k m := by
  unfold consecutiveProduct
  simpa using
    (Finset.dvd_prod_of_mem (fun i : ℕ ↦ m + i)
      (show 0 ∈ Finset.range k by simp [hk]))

/-- For positive parameters, the set whose infimum defines `t` is nonempty. -/
theorem admissibleSet_nonempty {k n : ℕ} (hk : 0 < k) (hn : 0 < n) :
    {m : ℕ | 0 < m ∧ n ∣ consecutiveProduct k m}.Nonempty := by
  exact ⟨n, hn, start_dvd_consecutiveProduct hk⟩

/-- The minimum `t k n` itself is an admissible starting value. -/
theorem t_mem {k n : ℕ} (hk : 0 < k) (hn : 0 < n) :
    0 < t k n ∧ n ∣ consecutiveProduct k (t k n) := by
  exact Nat.sInf_mem (admissibleSet_nonempty hk hn)

/-- `t k n` is positive for positive parameters. -/
theorem t_pos {k n : ℕ} (hk : 0 < k) (hn : 0 < n) : 0 < t k n :=
  (t_mem hk hn).1

/-- The defining divisibility condition holds at `t k n`. -/
theorem t_dvd {k n : ℕ} (hk : 0 < k) (hn : 0 < n) :
    n ∣ consecutiveProduct k (t k n) :=
  (t_mem hk hn).2

/-- Every admissible start is at least `t k n`. -/
theorem t_min {k n m : ℕ} (hm : 0 < m)
    (hdiv : n ∣ consecutiveProduct k m) : t k n ≤ m := by
  exact Nat.sInf_le ⟨hm, hdiv⟩

/-- The elementary universal upper bound `t k n ≤ n`. -/
theorem t_le_self {k n : ℕ} (hk : 0 < k) (hn : 0 < n) : t k n ≤ n := by
  exact t_min (m := n) hn (start_dvd_consecutiveProduct hk)

/-- Appending one term multiplies the consecutive product by that term. -/
theorem consecutiveProduct_succ (k m : ℕ) :
    consecutiveProduct (k + 1) m = consecutiveProduct k m * (m + k) := by
  simp [consecutiveProduct, Finset.prod_range_succ]

/-- Increasing the block length by one cannot increase the least start. -/
theorem t_succ_le {k n : ℕ} (hk : 0 < k) (hn : 0 < n) :
    t (k + 1) n ≤ t k n := by
  apply t_min (t_pos hk hn)
  rw [consecutiveProduct_succ]
  exact dvd_mul_of_dvd_left (t_dvd hk hn) _

/-- Starting at one works exactly for the divisors of `k!`. -/
theorem t_eq_one_iff {k n : ℕ} (hk : 0 < k) (hn : 0 < n) :
    t k n = 1 ↔ n ∣ k ! := by
  have hprod : consecutiveProduct k 1 = k ! := by
    simpa [consecutiveProduct, add_comm] using
      (Finset.prod_range_add_one_eq_factorial k)
  constructor
  · intro ht
    simpa [ht, hprod] using t_dvd hk hn
  · intro hdiv
    apply Nat.le_antisymm
    · apply t_min (by simp)
      simpa [hprod] using hdiv
    · exact t_pos hk hn

end Research
