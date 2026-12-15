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

import Research.GeneralEulerInterval

/-!
# A polynomial lower bound for the Euler density at a geometric endpoint
-/

open Nat Finset Filter

namespace Research

lemma primeEulerProduct_pos (N : ℕ) :
    0 < localEulerProduct N.primesLE (fun p : ℕ ↦ 1 / (p : ℝ)) := by
  unfold localEulerProduct
  apply Finset.prod_pos
  intro p hp
  have hpprime := (Nat.mem_primesLE.mp hp).2
  have hpR : (1 : ℝ) < p := by exact_mod_cast hpprime.one_lt
  exact sub_pos.mpr ((div_lt_one (show (0 : ℝ) < p by positivity)).2 hpR)

/-- From one fixed geometric endpoint onward, the full prime Euler density has
a fixed positive fixed quantity times `exp(-24(1+log J))` as a lower bound. -/
theorem exists_geometric_endpoint_primeEuler_lower :
    ∃ J0 : ℕ, ∃ c : ℝ, 0 < J0 ∧ 0 < c ∧
      ∀ J : ℕ, J0 ≤ J →
        c * Real.exp (-24 * (1 + Real.log J)) ≤
          localEulerProduct (16 ^ J).primesLE (fun p : ℕ ↦ 1 / (p : ℝ)) := by
  obtain ⟨J0, hJ0, hinterval⟩ := exists_geometric_localEulerProduct_lower
  let c := localEulerProduct (16 ^ J0).primesLE (fun p : ℕ ↦ 1 / (p : ℝ))
  refine ⟨J0, c, hJ0, ?_, ?_⟩
  · dsimp [c]
    exact primeEulerProduct_pos (16 ^ J0)
  · intro J hJ
    have hpow : 16 ^ J0 ≤ 16 ^ J := Nat.pow_le_pow_right (by omega) hJ
    have hsplit := localEulerProduct_mul_sdiff
      (16 ^ J).primesLE (16 ^ J0).primesLE (Nat.primesLE_mono hpow)
      (fun p : ℕ ↦ 1 / (p : ℝ))
    have hlow := hinterval J hJ
    have hc0 : 0 ≤ c := (primeEulerProduct_pos (16 ^ J0)).le
    have hmul := mul_le_mul_of_nonneg_left hlow hc0
    dsimp [c] at hmul ⊢
    rw [← hsplit]
    exact hmul

/-- The exponential expression in the preceding endpoint bound is exactly a
fixed quantity times the reciprocal twenty-fourth power. -/
theorem exp_neg_twentyfour_one_add_log_eq (x : ℝ) (hx : 0 < x) :
    Real.exp (-24 * (1 + Real.log x)) =
      Real.exp (-24) / x ^ (24 : ℕ) := by
  have hden : Real.exp ((24 : ℝ) * Real.log x) = x ^ (24 : ℕ) := by
    calc
      Real.exp ((24 : ℝ) * Real.log x) =
          (Real.exp (Real.log x)) ^ (24 : ℕ) := by
        simpa using Real.exp_nat_mul (Real.log x) 24
      _ = x ^ (24 : ℕ) := by rw [Real.exp_log hx]
  rw [show -24 * (1 + Real.log x) =
      (-24 : ℝ) - (24 : ℝ) * Real.log x by ring,
    Real.exp_sub, hden]

end Research
