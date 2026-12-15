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

import Research.CRT

/-!
# The square-root-of-one coordinate for the two-term problem

This file begins the formalization of the coset-gap argument.  It proves the
algebraic change of variables and the resulting admissible-start construction.
The finite coset-gap summation identity will be added separately.
-/

namespace Research

/-- In any commutative ring where `2` and `h` are units, the roots of
`j(hj+1)=0` are carried bijectively to square roots of one by
`u=2hj+1`. -/
theorem affine_square_eq_one_iff {R : Type*} [CommRing R]
    (h j : R) (h2 : IsUnit (2 : R)) (hh : IsUnit h) :
    (2 * h * j + 1) ^ 2 = 1 ↔ j * (h * j + 1) = 0 := by
  have h4 : IsUnit (4 : R) := by
    convert h2.mul h2 using 1 <;> norm_num
  have hunit : IsUnit (4 * h : R) := h4.mul hh
  constructor
  · intro hs
    have hz : (4 * h) * (j * (h * j + 1)) = 0 := by
      calc
        (4 * h) * (j * (h * j + 1)) = (2 * h * j + 1) ^ 2 - 1 := by ring
        _ = 0 := by rw [hs]; ring
    apply hunit.mul_left_cancel
    simpa using hz
  · intro hz
    calc
      (2 * h * j + 1) ^ 2 = (4 * h) * (j * (h * j + 1)) + 1 := by ring
      _ = 1 := by rw [hz, mul_zero, zero_add]

/-- A restricted CRT root `j` for the medium-prime part `q` gives the actual
start `m*j` for modulus `m*q`. -/
theorem t_two_mul_le_of_restricted_root {m q j : ℕ} (hm : 0 < m) (hj : 0 < j)
    (hroot : q ∣ j * (m * j + 1)) :
    t 2 (m * q) ≤ m * j := by
  apply t_min (mul_pos hm hj)
  rw [consecutiveProduct_two]
  obtain ⟨w, hw⟩ := hroot
  refine ⟨w, ?_⟩
  calc
    m * j * (m * j + 1) = m * (j * (m * j + 1)) := by ring
    _ = m * (q * w) := by rw [hw]
    _ = m * q * w := by ring

end Research
