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
# Surjectivity of simultaneous reduction at a finite prime set
-/

open Nat Finset

namespace Research

/-- Simultaneous integer reduction into a finite product of `ZMod p`. -/
def zmodPiLinear (P : Finset ℕ) :
    ℤ →ₗ[ℤ] (∀ p : {p // p ∈ P}, ZMod p.val) where
  toFun := fun z p ↦ (z : ZMod p.val)
  map_add' x y := by ext p; simp
  map_smul' n x := by ext p; simp [smul_eq_mul]

@[simp] theorem zmodPiLinear_apply (P : Finset ℕ) (z : ℤ)
    (p : {p // p ∈ P}) : zmodPiLinear P z p = (z : ZMod p.val) := rfl

/-- CRT: simultaneous reduction at distinct primes is surjective. -/
theorem zmodPiLinear_surjective (P : Finset ℕ)
    (hprime : ∀ p ∈ P, p.Prime) : Function.Surjective (zmodPiLinear P) := by
  classical
  intro y
  let I := {p // p ∈ P}
  let a : I → ℕ := fun p ↦ (y p).val
  let s : I → ℕ := fun p ↦ p.1
  have hs : ∀ p ∈ (Finset.univ : Finset I), s p ≠ 0 := by
    intro p hp
    exact (hprime p.1 p.2).ne_zero
  have hpair : Set.Pairwise (↑(Finset.univ : Finset I))
      (Function.onFun Nat.Coprime s) := by
    intro p hp q hq hpq
    apply (Nat.coprime_primes (hprime p.1 p.2) (hprime q.1 q.2)).mpr
    intro heq
    apply hpq
    exact Subtype.ext heq
  let k := Nat.chineseRemainderOfFinset a s Finset.univ hs hpair
  refine ⟨(k : ℤ), ?_⟩
  funext p
  letI : NeZero p.val := ⟨(hprime p.val p.property).ne_zero⟩
  change ((k : ℤ) : ZMod p.val) = y p
  rw [show ((k : ℤ) : ZMod p.val) = ((k : ℕ) : ZMod p.val) by norm_num,
    ← ZMod.natCast_zmod_val (y p)]
  exact (ZMod.natCast_eq_natCast_iff k (y p).val p.1).mpr (k.prop p (Finset.mem_univ p))

end Research
