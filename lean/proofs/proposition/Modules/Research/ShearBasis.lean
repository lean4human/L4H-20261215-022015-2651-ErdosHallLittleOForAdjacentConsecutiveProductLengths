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
# Elementary swaps and integer shears of a two-element basis
-/

open Module
open scoped Matrix

namespace Research

noncomputable def shearLinearEquiv {R M : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] (b : Basis (Fin 2) R M) (n : R) : M ≃ₗ[R] M := by
  let f : M →ₗ[R] M := (b.constr R) ![b 0, b 1 - n • b 0]
  let g : M →ₗ[R] M := (b.constr R) ![b 0, b 1 + n • b 0]
  apply LinearEquiv.ofLinear f g
  · apply b.ext
    intro i
    fin_cases i
    · simp [f, g, LinearMap.comp_apply, Basis.constr_basis]
    · simp [f, g, LinearMap.comp_apply, Basis.constr_basis]
  · apply b.ext
    intro i
    fin_cases i
    · simp [f, g, LinearMap.comp_apply, Basis.constr_basis]
    · simp [f, g, LinearMap.comp_apply, Basis.constr_basis]

/-- Replace the second basis vector by `v - n u`. -/
noncomputable def shearSecondBasis {R M : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] (b : Basis (Fin 2) R M) (n : R) :
    Basis (Fin 2) R M := b.map (shearLinearEquiv b n)

@[simp] theorem shearSecondBasis_zero {R M : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] (b : Basis (Fin 2) R M) (n : R) :
    shearSecondBasis b n 0 = b 0 := by
  simp [shearSecondBasis, shearLinearEquiv, Basis.constr_basis]

@[simp] theorem shearSecondBasis_one {R M : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] (b : Basis (Fin 2) R M) (n : R) :
    shearSecondBasis b n 1 = b 1 - n • b 0 := by
  simp [shearSecondBasis, shearLinearEquiv, Basis.constr_basis]

/-- Swap the two vectors of a two-element basis. -/
noncomputable def swapBasis {R M : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] (b : Basis (Fin 2) R M) : Basis (Fin 2) R M :=
  b.reindex (Equiv.swap 0 1)

@[simp] theorem swapBasis_zero {R M : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] (b : Basis (Fin 2) R M) :
    swapBasis b 0 = b 1 := by
  simp [swapBasis, Basis.reindex_apply]

@[simp] theorem swapBasis_one {R M : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] (b : Basis (Fin 2) R M) :
    swapBasis b 1 = b 0 := by
  simp [swapBasis, Basis.reindex_apply]

end Research
