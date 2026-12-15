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

/-- For a prime modulus, divisibility of the block product comes from one factor. -/
theorem prime_dvd_consecutiveProduct_iff {p k m : ℕ} (hp : p.Prime) :
    p ∣ consecutiveProduct k m ↔ ∃ i < k, p ∣ m + i := by
  rw [consecutiveProduct]
  simpa only [Finset.mem_range] using
    (Prime.dvd_finsetProd_iff (S := Finset.range k)
      (Nat.prime_iff.mp hp) (fun i : ℕ ↦ m + i))

/-- Exact value at primes longer than the block: `t_k(p)=p+1-k`. -/
theorem t_prime {p k : ℕ} (hp : p.Prime) (hk : 0 < k) (hkp : k ≤ p) :
    t k p = p + 1 - k := by
  have hcand_pos : 0 < p + 1 - k := by omega
  have hi_mem : k - 1 ∈ Finset.range k := by simp [hk]
  have hfactor : (p + 1 - k) + (k - 1) = p := by omega
  have hcand_div : p ∣ consecutiveProduct k (p + 1 - k) := by
    unfold consecutiveProduct
    simpa [hfactor] using
      (Finset.dvd_prod_of_mem (fun i : ℕ ↦ (p + 1 - k) + i) hi_mem)
  apply Nat.le_antisymm
  · exact t_min hcand_pos hcand_div
  · have htpos : 0 < t k p := t_pos hk hp.pos
    have hpdiv : p ∣ consecutiveProduct k (t k p) := t_dvd hk hp.pos
    obtain ⟨i, hi, hpi⟩ := (prime_dvd_consecutiveProduct_iff hp).mp hpdiv
    have hsum_pos : 0 < t k p + i := by omega
    have hple : p ≤ t k p + i := Nat.le_of_dvd hsum_pos hpi
    omega

/-- In particular, the familiar two-term value is `t₂(p)=p-1`. -/
theorem t_two_prime {p : ℕ} (hp : p.Prime) : t 2 p = p - 1 := by
  have h2p : 2 ≤ p := hp.two_le
  rw [t_prime hp (by omega) h2p]
  omega

end Research
