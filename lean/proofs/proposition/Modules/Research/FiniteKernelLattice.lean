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

import Research.FiniteIndexBasis
import Mathlib.LinearAlgebra.Isomorphisms

/-!
# Finite-index kernel lattices from surjective residue maps
-/

open Module Submodule

namespace Research

/-- A surjective integer-linear map to a finite module identifies the quotient
by its kernel with the target, hence their natural cardinalities agree. -/
theorem kernel_quotient_natCard_eq
    {M : Type*} [AddCommGroup M] [Module ℤ M] [Finite M]
    (f : (Fin 2 → ℤ) →ₗ[ℤ] M) (hf : Function.Surjective f) :
    Nat.card ((Fin 2 → ℤ) ⧸ LinearMap.ker f) = Nat.card M := by
  exact Nat.card_congr (f.quotKerEquivOfSurjective hf).toEquiv

/-- The quotient by such a kernel is finite. -/
theorem finite_quotient_kernel_of_finite_surjective
    {M : Type*} [AddCommGroup M] [Module ℤ M] [Finite M]
    (f : (Fin 2 → ℤ) →ₗ[ℤ] M) (hf : Function.Surjective f) :
    Finite ((Fin 2 → ℤ) ⧸ LinearMap.ker f) := by
  exact Finite.of_equiv M (f.quotKerEquivOfSurjective hf).toEquiv.symm

/-- Consequently every surjective finite residue map supplies a two-element
integer basis of its kernel lattice. -/
noncomputable def kernelFinTwoBasis
    {M : Type*} [AddCommGroup M] [Module ℤ M] [Finite M]
    (f : (Fin 2 → ℤ) →ₗ[ℤ] M) (hf : Function.Surjective f) :
    Basis (Fin 2) ℤ (LinearMap.ker f) := by
  letI : Finite ((Fin 2 → ℤ) ⧸ LinearMap.ker f) :=
    finite_quotient_kernel_of_finite_surjective f hf
  exact finiteIndexBasis (LinearMap.ker f)

end Research
