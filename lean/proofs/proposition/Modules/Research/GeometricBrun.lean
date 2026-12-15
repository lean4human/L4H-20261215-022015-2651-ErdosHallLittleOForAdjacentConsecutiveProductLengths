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

import Research.FactorialTail
import Research.PrimeEuler

/-!
# Verifying the Brun factorial-tail hypothesis on moving prime intervals
-/

open Nat Finset

namespace Research

/-- On every sufficiently late geometric prime interval, the explicit even
Brun order makes the factorial tail no larger than the local Euler density. -/
theorem exists_geometric_primeInterval_brun_tail :
    ∃ Jmin : ℕ, 2 ≤ Jmin ∧ ∀ Jz Jy : ℕ, Jmin ≤ Jz → Jz ≤ Jy →
      (∑ p ∈ primeInterval (16 ^ Jz) (16 ^ Jy), (1 / (p : ℝ))) ^
            (geometricBrunOrder Jy + 1) /
          ((geometricBrunOrder Jy + 1).factorial : ℝ) ≤
        localEulerProduct (primeInterval (16 ^ Jz) (16 ^ Jy))
          (fun p ↦ 1 / (p : ℝ)) := by
  obtain ⟨Jr, hJr, hrecip⟩ :=
    exists_geometric_interval_primeReciprocal_bounds
  obtain ⟨Je, hJe, heuler⟩ := exists_geometric_interval_euler_bounds
  let Jmin := max Jr Je
  refine ⟨Jmin, (hJr.trans (le_max_left Jr Je)), ?_⟩
  intro Jz Jy hmin hzY
  have hrmin : Jr ≤ Jz := (le_max_left Jr Je).trans (by simpa [Jmin] using hmin)
  have hemin : Je ≤ Jz := (le_max_right Jr Je).trans (by simpa [Jmin] using hmin)
  have hpow : 16 ^ Jz ≤ 16 ^ Jy := Nat.pow_le_pow_right (by omega) hzY
  have hsum := sum_primeInterval_one_div hpow
  obtain ⟨_, hΛupper⟩ := hrecip Jz Jy hrmin hzY
  obtain ⟨_, hVlower⟩ := heuler Jz Jy hemin hzY
  have hJy : 1 ≤ Jy := by omega
  have hΛ0 : 0 ≤ ∑ p ∈ primeInterval (16 ^ Jz) (16 ^ Jy),
      (1 / (p : ℝ)) := by
    apply Finset.sum_nonneg
    intro p hp
    positivity
  apply geometricBrun_tail_le_of_bounds hJy hΛ0
  · rwa [hsum]
  · exact hVlower

end Research
