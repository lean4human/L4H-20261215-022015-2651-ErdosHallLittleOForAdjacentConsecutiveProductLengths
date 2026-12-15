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

import Mathlib.LinearAlgebra.FreeModule.Finite.Quotient
import Mathlib.LinearAlgebra.StdBasis

/-!
# A canonical two-element basis for a finite-index submodule of `ℤ²`
-/

open Module Submodule

namespace Research

/-- A finite-index submodule of `ℤ²` has a two-element integer basis. -/
noncomputable def finiteIndexBasis (Λ : Submodule ℤ (Fin 2 → ℤ))
    [Finite ((Fin 2 → ℤ) ⧸ Λ)] : Basis (Fin 2) ℤ Λ := by
  have hrank : Module.finrank ℤ Λ = Module.finrank ℤ (Fin 2 → ℤ) :=
    (Submodule.finiteQuotient_iff Λ).mp inferInstance
  let b := Module.Free.chooseBasis ℤ Λ
  let e : Module.Free.ChooseBasisIndex ℤ Λ ≃ Fin 2 := Fintype.equivOfCardEq (by
    rw [← finrank_eq_card_chooseBasisIndex, hrank,
      finrank_fintype_fun_eq_card])
  exact b.reindex e

/-- Explicit existence form, convenient when the finite quotient instance is
available only locally. -/
theorem exists_fin_two_basis_of_finite_quotient
    (Λ : Submodule ℤ (Fin 2 → ℤ)) (hfin : Finite ((Fin 2 → ℤ) ⧸ Λ)) :
    Nonempty (Basis (Fin 2) ℤ Λ) := by
  letI := hfin
  exact ⟨finiteIndexBasis Λ⟩

end Research
