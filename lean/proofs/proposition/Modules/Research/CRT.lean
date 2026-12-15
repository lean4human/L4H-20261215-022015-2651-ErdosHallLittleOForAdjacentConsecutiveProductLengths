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

import Research.Structural

open Nat Finset

namespace Research

/-- The two-term consecutive product in expanded form. -/
theorem consecutiveProduct_two (m : ℕ) :
    consecutiveProduct 2 m = m * (m + 1) := by
  simp [consecutiveProduct, Finset.prod_range_succ]

/--
A modulus divides `m(m+1)` exactly when it splits into coprime factors assigned
to the two consecutive integers.
-/
theorem dvd_consecutiveProduct_two_iff {n m : ℕ} :
    n ∣ consecutiveProduct 2 m ↔
      ∃ a d : ℕ, a.Coprime d ∧ n = a * d ∧ a ∣ m ∧ d ∣ m + 1 := by
  rw [consecutiveProduct_two]
  constructor
  · intro h
    obtain ⟨a, d, ha, hd, hn⟩ := exists_dvd_and_dvd_of_dvd_mul h
    refine ⟨a, d, ?_, hn, ha, hd⟩
    apply Nat.Coprime.of_dvd ha hd
    simpa using (Nat.coprime_self_add_right : (m.Coprime (m + 1) ↔ m.Coprime 1))
  · rintro ⟨a, d, _, rfl, ha, hd⟩
    exact mul_dvd_mul ha hd

/-- Every two-term solution determines a unitary (coprime-factor) split. -/
theorem t_two_has_coprime_split {n : ℕ} (hn : 0 < n) :
    ∃ a d : ℕ, a.Coprime d ∧ n = a * d ∧ a ∣ t 2 n ∧ d ∣ t 2 n + 1 := by
  exact (dvd_consecutiveProduct_two_iff.mp (t_dvd (by omega) hn))

/-- The split may equivalently be written as a positive Bézout relation. -/
theorem t_two_has_bezout_coordinates {n : ℕ} (hn : 0 < n) :
    ∃ a d r s : ℕ, a.Coprime d ∧ n = a * d ∧
      t 2 n = a * r ∧ t 2 n + 1 = d * s := by
  obtain ⟨a, d, had, hn', ha, hd⟩ := t_two_has_coprime_split hn
  obtain ⟨r, hr⟩ := ha
  obtain ⟨s, hs⟩ := hd
  exact ⟨a, d, r, s, had, hn', hr, hs⟩

/-- Conversely, every coprime split with the displayed Bézout relation gives
an upper bound for `t₂`. -/
theorem t_two_le_of_bezout {n a d r s : ℕ} (hn : n = a * d)
    (hm : a * r + 1 = d * s) (har : 0 < a * r) :
    t 2 n ≤ a * r := by
  apply t_min har
  apply dvd_consecutiveProduct_two_iff.mpr
  refine ⟨a, d, ?_, hn, dvd_mul_right a r, ?_⟩
  · apply Nat.Coprime.of_dvd (dvd_mul_right a r) (hm ▸ dvd_mul_right d s)
    simpa using
      (Nat.coprime_self_add_right : ((a * r).Coprime (a * r + 1) ↔ (a * r).Coprime 1))
  · exact hm ▸ dvd_mul_right d s

end Research
