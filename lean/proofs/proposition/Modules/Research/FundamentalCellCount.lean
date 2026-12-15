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

import Mathlib.Algebra.Module.ZLattice.Basic

/-!
# Finite packing by translates of a fundamental domain
-/

open Set MeasureTheory
open scoped ENNReal Pointwise

namespace Research

/-- A finite collection of lattice translates of a fundamental domain has
measure `|A| μ(F)`.  Consequently, if all those cells lie in `E`, their total
measure is at most `μ(E)`. -/
theorem fundamentalDomain_finset_card_mul_measure_le
    {G α : Type*} [AddGroup G] [AddAction G α]
    [MeasurableSpace α] [MeasurableConstVAdd G α]
    {F E : Set α} {μ : Measure α} [VAddInvariantMeasure G α μ]
    (hF : IsAddFundamentalDomain G F μ) (A : Finset G)
    (hsub : (⋃ g ∈ A, g +ᵥ F) ⊆ E) :
    (A.card : ℝ≥0∞) * μ F ≤ μ E := by
  have hdisj : Set.Pairwise (↑A)
      (fun g h : G ↦ AEDisjoint μ (g +ᵥ F) (h +ᵥ F)) := by
    intro g hg h hA hne
    exact hF.aedisjoint hne
  have hmeasure : μ (⋃ g ∈ A, g +ᵥ F) =
      ∑ g ∈ A, μ (g +ᵥ F) :=
    measure_biUnion_finset₀ hdisj fun g _ ↦ hF.nullMeasurableSet_vadd g
  calc
    (A.card : ℝ≥0∞) * μ F = ∑ g ∈ A, μ (g +ᵥ F) := by
      simp [measure_vadd, nsmul_eq_mul]
    _ = μ (⋃ g ∈ A, g +ᵥ F) := hmeasure.symm
    _ ≤ μ E := measure_mono hsub

/-- Real-valued form when the containing set has finite measure. -/
theorem fundamentalDomain_finset_card_mul_measureReal_le
    {G α : Type*} [AddGroup G] [AddAction G α]
    [MeasurableSpace α] [MeasurableConstVAdd G α]
    {F E : Set α} {μ : Measure α} [VAddInvariantMeasure G α μ]
    (hF : IsAddFundamentalDomain G F μ) (A : Finset G)
    (hsub : (⋃ g ∈ A, g +ᵥ F) ⊆ E) (hE : μ E ≠ ∞) :
    (A.card : ℝ) * μ.real F ≤ μ.real E := by
  have h := fundamentalDomain_finset_card_mul_measure_le hF A hsub
  have ht := ENNReal.toReal_mono hE h
  rw [ENNReal.toReal_mul] at ht
  norm_num at ht
  exact ht

end Research
