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

import Research.ForcedPairResidueKernel
import Research.IntegralLatticeCount
import Research.TrackedIntegralLatticeCount

/-!
# Explicit count for actual pair/Möbius lattices
-/

open Nat Finset Module Submodule

namespace Research

/-- Every finite set of points of the forced pair lattice in `[0,Y]²` obeys
the sharp-leading reduced-basis count with determinant `(∏P)(∏F)`. -/
theorem forced_pair_lattice_square_count
    (P F : Finset ℕ) (a b : ℕ → ℕ) {K Y : ℕ}
    (hFP : F ⊆ P)
    (hzeroF : bothZeroLabelPrimes P a b ⊆ F)
    (hprime : ∀ p ∈ P, p.Prime)
    (ha : ∀ p ∈ P, a p < K) (hb : ∀ p ∈ P, b p < K)
    (hKp : ∀ p ∈ P, K < p)
    (S : Finset (globalForcedPairLattice P F a b hFP))
    (hpoint : ∀ x ∈ S, ∀ i,
      0 ≤ (x : Fin 2 → ℤ) i ∧ (x : Fin 2 → ℤ) i ≤ (Y : ℤ)) :
    ∃ L : ℕ, 0 < L ∧
      (S.card : ℝ) ≤ (Y : ℝ) ^ 2 /
          ((primeProduct P * primeProduct F : ℕ) : ℝ) +
        40 * ((Y : ℝ) / (L : ℝ)) + 4 := by
  have hprodP : 0 < primeProduct P := by
    unfold primeProduct
    apply Finset.prod_pos
    intro p hp
    exact (hprime p hp).pos
  have hprodF : 0 < primeProduct F := by
    unfold primeProduct
    apply Finset.prod_pos
    intro p hp
    exact (hprime p (hFP hp)).pos
  apply integral_lattice_square_count
    (globalForcedPairLattice P F a b hFP)
    (globalForcedPairLatticeBasis P F a b hFP hzeroF hprime ha hb hKp)
    S (by positivity)
    (globalForcedPairLattice_index P F a b hFP hzeroF hprime ha hb hKp)
    hpoint

/-- Tracked version retaining the selected reduced pair-lattice basis vector. -/
theorem forced_pair_lattice_square_count_tracked
    (P F : Finset ℕ) (a b : ℕ → ℕ) {K Y : ℕ}
    (hFP : F ⊆ P)
    (hzeroF : bothZeroLabelPrimes P a b ⊆ F)
    (hprime : ∀ p ∈ P, p.Prime)
    (ha : ∀ p ∈ P, a p < K) (hb : ∀ p ∈ P, b p < K)
    (hKp : ∀ p ∈ P, K < p)
    (S : Finset (globalForcedPairLattice P F a b hFP))
    (hpoint : ∀ x ∈ S, ∀ i,
      0 ≤ (x : Fin 2 → ℤ) i ∧ (x : Fin 2 → ℤ) i ≤ (Y : ℤ)) :
    ∃ c : Basis (Fin 2) ℤ (globalForcedPairLattice P F a b hFP), ∃ L : ℕ,
      L = intSupHeight2 (c 0 : Fin 2 → ℤ) ∧ 0 < L ∧
      L ≤ intSupHeight2 (c 1 : Fin 2 → ℤ) ∧
      (((((c 0 : Fin 2 → ℤ) 1).natAbs ≤ ((c 0 : Fin 2 → ℤ) 0).natAbs ∧
          2 * ((c 1 : Fin 2 → ℤ) 0).natAbs ≤ L) ∨
       (((c 0 : Fin 2 → ℤ) 0).natAbs ≤ ((c 0 : Fin 2 → ℤ) 1).natAbs ∧
          2 * ((c 1 : Fin 2 → ℤ) 1).natAbs ≤ L)) ∧
      (S.card : ℝ) ≤ (Y : ℝ) ^ 2 /
          ((primeProduct P * primeProduct F : ℕ) : ℝ) +
        40 * ((Y : ℝ) / (L : ℝ)) + 4) := by
  have hprodP : 0 < primeProduct P := by
    unfold primeProduct
    exact Finset.prod_pos fun p hp ↦ (hprime p hp).pos
  have hprodF : 0 < primeProduct F := by
    unfold primeProduct
    exact Finset.prod_pos fun p hp ↦ (hprime p (hFP hp)).pos
  exact integral_lattice_square_count_tracked
    (globalForcedPairLattice P F a b hFP)
    (globalForcedPairLatticeBasis P F a b hFP hzeroF hprime ha hb hKp)
    S (by positivity)
    (globalForcedPairLattice_index P F a b hFP hzeroF hprime ha hb hKp)
    hpoint

end Research
