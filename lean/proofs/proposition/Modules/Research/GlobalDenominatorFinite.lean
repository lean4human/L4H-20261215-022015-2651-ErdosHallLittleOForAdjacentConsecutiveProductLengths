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

import Research.SimplifiedFixedQDenominator
import Research.PrimeWeightedBlockLower
import Research.ParameterFloor
import Research.WeightedSubsetTruncation

/-!
# Finite global denominator lower bound
-/

open Nat Finset

namespace Research

/-- Canonical shifted-root horizon for a selected subset. -/
def selectedHorizon (K C0 : ℕ) (T : Finset ℕ) : ℕ :=
  primeProduct T / (C0 * K ^ (T.card + 1))

/-- Canonical base of the large-prime block attached to a selected subset. -/
def selectedPrimeBase (X : ℕ) (T : Finset ℕ) : ℕ :=
  X / (32 * primeProduct T)

/-- F-085 specialized to the canonical horizon and prime block. -/
theorem canonical_fixedQ_shiftedGood_lower
    (P T : Finset ℕ) (K C0 X R : ℕ)
    (hK : 0 < K) (hC0 : 0 < C0)
    (hTP : T ⊆ P) (hprime : ∀ p ∈ P, p.Prime)
    (hlarge : ∀ p ∈ T, K < p)
    (hPupper : ∀ p ∈ P, p ≤ selectedPrimeBase X T)
    (hheight : 2 * K ≤ selectedHorizon K C0 T * selectedPrimeBase X T)
    (hR : Even R)
    (htail :
      (∑ p ∈ P, (1 / (p : ℝ))) ^ (R + 1) /
          ((R + 1).factorial : ℝ) ≤
        localEulerProduct P (fun p ↦ 1 / (p : ℝ)))
    {L : ℝ}
    (htotal : L ≤ primeIntervalWeightedMass (selectedPrimeBase X T)
      (16 * selectedPrimeBase X T)) :
    ((selectedHorizon K C0 T : ℕ) : ℝ) / 2 *
      (L - (((16 * selectedPrimeBase X T : ℕ) : ℝ) ^ 2 /
          (C0 : ℝ)) * localEulerProduct P (fun p ↦ 1 / (p : ℝ)) -
        ((primeProduct T : ℝ) / (C0 : ℝ)) *
          ((truncatedSubsets (P \ T) R).card : ℝ) *
            (2 * ((16 * selectedPrimeBase X T : ℕ) : ℝ))) ≤
      shiftedGoodPrimeTMass T K (selectedHorizon K C0 T)
        (selectedPrimeBase X T) (16 * selectedPrimeBase X T)
        (fun p hp ↦ hprime p (hTP hp)) := by
  have hY : C0 * K ^ (T.card + 1) * selectedHorizon K C0 T ≤
      primeProduct T := by
    unfold selectedHorizon
    exact Nat.mul_div_le (primeProduct T) (C0 * K ^ (T.card + 1))
  have h := fixedQ_shiftedGoodPrimeTMass_lower_simplified
    P T K (selectedHorizon K C0 T) (selectedPrimeBase X T)
      (16 * selectedPrimeBase X T) R C0 hK hC0 hTP hprime hlarge
      hPupper hheight hR htail hY htotal
  convert h using 1 <;> ring

/-- If the two bad terms consume at most half the Chebyshev main term, the
canonical fixed-q contribution retains `Y L/4`. -/
theorem quarter_horizon_primeMain_le_canonical_mass
    (P T : Finset ℕ) (K C0 X R : ℕ)
    (hK : 0 < K) (hC0 : 0 < C0)
    (hTP : T ⊆ P) (hprime : ∀ p ∈ P, p.Prime)
    (hlarge : ∀ p ∈ T, K < p)
    (hPupper : ∀ p ∈ P, p ≤ selectedPrimeBase X T)
    (hheight : 2 * K ≤ selectedHorizon K C0 T * selectedPrimeBase X T)
    (hR : Even R)
    (htail :
      (∑ p ∈ P, (1 / (p : ℝ))) ^ (R + 1) /
          ((R + 1).factorial : ℝ) ≤
        localEulerProduct P (fun p ↦ 1 / (p : ℝ)))
    (hbasepos : 0 < selectedPrimeBase X T)
    (hrecip : Real.log 2 /
        (16 * Real.log (selectedPrimeBase X T)) ≤
      primeReciprocalSum (16 * selectedPrimeBase X T) -
        primeReciprocalSum (selectedPrimeBase X T))
    (hbad : 2 *
      ((((16 * selectedPrimeBase X T : ℕ) : ℝ) ^ 2 /
          (C0 : ℝ)) * localEulerProduct P (fun p ↦ 1 / (p : ℝ)) +
        ((primeProduct T : ℝ) / (C0 : ℝ)) *
          ((truncatedSubsets (P \ T) R).card : ℝ) *
            (2 * ((16 * selectedPrimeBase X T : ℕ) : ℝ))) ≤
      Real.log 2 * (selectedPrimeBase X T : ℝ) ^ 2 /
        (16 * Real.log (selectedPrimeBase X T))) :
    ((selectedHorizon K C0 T : ℕ) : ℝ) / 4 *
        (Real.log 2 * (selectedPrimeBase X T : ℝ) ^ 2 /
          (16 * Real.log (selectedPrimeBase X T))) ≤
      shiftedGoodPrimeTMass T K (selectedHorizon K C0 T)
        (selectedPrimeBase X T) (16 * selectedPrimeBase X T)
        (fun p hp ↦ hprime p (hTP hp)) := by
  let L : ℝ := Real.log 2 * (selectedPrimeBase X T : ℝ) ^ 2 /
    (16 * Real.log (selectedPrimeBase X T))
  let E : ℝ := (((16 * selectedPrimeBase X T : ℕ) : ℝ) ^ 2 /
      (C0 : ℝ)) * localEulerProduct P (fun p ↦ 1 / (p : ℝ)) +
    ((primeProduct T : ℝ) / (C0 : ℝ)) *
      ((truncatedSubsets (P \ T) R).card : ℝ) *
        (2 * ((16 * selectedPrimeBase X T : ℕ) : ℝ))
  have htotal : L ≤ primeIntervalWeightedMass (selectedPrimeBase X T)
      (16 * selectedPrimeBase X T) :=
    log_two_mul_sq_div_le_primeIntervalWeightedMass hbasepos hrecip
  have hfixed := canonical_fixedQ_shiftedGood_lower P T K C0 X R
    hK hC0 hTP hprime hlarge hPupper hheight hR htail htotal
  have hLE : L / 2 ≤ L - E := by
    dsimp [L, E] at hbad ⊢
    linarith
  have hY0 : 0 ≤ ((selectedHorizon K C0 T : ℕ) : ℝ) / 2 := by positivity
  have hscaled := mul_le_mul_of_nonneg_left hLE hY0
  dsimp [E] at hscaled
  have hmid : ((selectedHorizon K C0 T : ℕ) : ℝ) / 2 * (L / 2) ≤
      shiftedGoodPrimeTMass T K (selectedHorizon K C0 T)
        (selectedPrimeBase X T) (16 * selectedPrimeBase X T)
        (fun p hp ↦ hprime p (hTP hp)) := by
    exact hscaled.trans (by
      simpa only [sub_add_eq_sub_sub] using hfixed)
  dsimp [L] at hmid
  convert hmid using 1 <;> ring

end Research
