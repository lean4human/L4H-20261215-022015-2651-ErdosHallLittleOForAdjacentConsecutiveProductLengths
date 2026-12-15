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

import Mathlib

/-!
# Centered integer remainder by nearest-integer rounding
-/

namespace Research

/-- Any integer can be reduced modulo a nonzero integer to absolute value at
most half the modulus. -/
theorem exists_int_shear_natAbs_le_half (x a : ℤ) (ha : a ≠ 0) :
    ∃ n : ℤ, 2 * (x - n * a).natAbs ≤ a.natAbs := by
  let n : ℤ := round ((x : ℝ) / (a : ℝ))
  refine ⟨n, ?_⟩
  have haR : (a : ℝ) ≠ 0 := by exact_mod_cast ha
  have hr := abs_sub_round ((x : ℝ) / (a : ℝ))
  have hin : ((x - n * a : ℤ) : ℝ) =
      (a : ℝ) * ((x : ℝ) / (a : ℝ) - (n : ℝ)) := by
    rw [Int.cast_sub, Int.cast_mul]
    field_simp [haR]
  have hid : |((x - n * a : ℤ) : ℝ)| =
      |(a : ℝ)| * |(x : ℝ) / (a : ℝ) - (n : ℝ)| := by
    rw [hin, abs_mul]
  have hreal : 2 * |((x - n * a : ℤ) : ℝ)| ≤ |(a : ℝ)| := by
    rw [hid]
    have haabs : 0 ≤ |(a : ℝ)| := abs_nonneg _
    nlinarith [mul_le_mul_of_nonneg_left hr haabs]
  have hcast : (2 * (x - n * a).natAbs : ℝ) ≤ (a.natAbs : ℝ) := by
    push_cast
    simpa [Int.natCast_natAbs, Int.cast_abs] using hreal
  exact_mod_cast hcast

end Research
