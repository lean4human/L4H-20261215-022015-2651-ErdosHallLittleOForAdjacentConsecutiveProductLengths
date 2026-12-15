import Mathlib

open Nat Filter Finset
open scoped Asymptotics Topology Nat

noncomputable def erdos394LeastStart (k n : ℕ) : ℕ :=
  sInf {m : ℕ | 0 < m ∧ n ∣ ∏ j ∈ range k, (m + j)}

noncomputable def erdos394Sum (k : ℕ) (x : ℝ) : ℝ :=
  ∑ n ∈ Icc 1 ⌊x⌋₊, (erdos394LeastStart k n : ℝ)

def wishpool_target_prop : Prop :=
  ∀ k : ℕ, 2 ≤ k →
    erdos394Sum (k + 1) =o[atTop] erdos394Sum k
