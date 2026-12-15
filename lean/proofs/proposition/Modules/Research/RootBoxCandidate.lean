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

import Research.RootBoxLeastMean
import Research.Structural

/-!
# Converting a finite root-box hit into an admissible consecutive-product start
-/

open Nat Finset

namespace Research

/-- A simultaneous local block hit for the residue tuple of `m` makes `m*j`
an admissible start modulo `m∏P`. -/
theorem t_le_mul_of_rootBoxGlobalHit
    (P : Finset ℕ) (K m j : ℕ) (hK : 0 < K) (hm : 0 < m)
    (hj : 0 < j) (hprime : ∀ p ∈ P, p.Prime)
    (hcop : m.Coprime (primeProduct P))
    (h : RootBoxMultiplierTuple P)
    (hmh : ∀ p : ↥P, (h p : ZMod p.val) = (m : ZMod p.val))
    (hhit : rootBoxGlobalHit P K j h) :
    t K (m * primeProduct P) ≤ m * j := by
  have hqdiv : primeProduct P ∣ consecutiveProduct K (m * j) := by
    apply (primeProduct_dvd_iff_all_dvd P hprime
      (consecutiveProduct K (m * j))).mpr
    intro p hp
    let pp : ↥P := ⟨p, hp⟩
    obtain ⟨i, hiK, hieq⟩ := hhit pp
    have hz : ((m * j + i : ℕ) : ZMod p) = 0 := by
      calc
        ((m * j + i : ℕ) : ZMod p) =
            (m : ZMod p) * (j : ZMod p) + (i : ZMod p) := by push_cast; rfl
        _ = (h pp : ZMod p) * (j : ZMod p) + (i : ZMod p) := by
          rw [hmh pp]
        _ = 0 := hieq
    have hpd : p ∣ m * j + i :=
      (ZMod.natCast_eq_zero_iff (m * j + i) p).mp hz
    unfold consecutiveProduct
    exact dvd_trans hpd
      (Finset.dvd_prod_of_mem (fun a : ℕ ↦ m * j + a) hiK)
  have hmdiv : m ∣ consecutiveProduct K (m * j) := by
    exact dvd_trans (dvd_mul_right m j) (start_dvd_consecutiveProduct hK)
  have hmqdiv : m * primeProduct P ∣ consecutiveProduct K (m * j) :=
    hcop.mul_dvd_of_dvd_of_dvd hmdiv hqdiv
  exact t_min (Nat.mul_pos hm hj) hmqdiv

/-- Specialization to the least root-box hit time. -/
theorem t_le_mul_rootBoxTupleLeastHit
    (P : Finset ℕ) (K m : ℕ) (hK : 0 < K) (hm : 0 < m)
    (hprime : ∀ p ∈ P, p.Prime)
    (hcop : m.Coprime (primeProduct P))
    (h : RootBoxMultiplierTuple P)
    (hmh : ∀ p : ↥P, (h p : ZMod p.val) = (m : ZMod p.val)) :
    t K (m * primeProduct P) ≤
      m * rootBoxTupleLeastHit P K hK hprime h := by
  let j := rootBoxTupleLeastHit P K hK hprime h
  have hjpos : 0 < j := (rootBoxTupleLeastHit_bounds P K hK hprime h).1
  have hjmem := rootBoxTupleLeastHit_mem P K hK hprime h
  have hjhitSet := (Finset.mem_filter.mp hjmem).2
  have hjhit := (mem_rootBoxGlobalHitSet_iff P K j hprime h).mp hjhitSet
  exact t_le_mul_of_rootBoxGlobalHit P K m j hK hm hjpos hprime
    hcop h hmh hjhit

end Research
