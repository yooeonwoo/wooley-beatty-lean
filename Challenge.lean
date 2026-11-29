/-
Copyright 2026 Eonwoo Yoo.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Mathlib.Algebra.Order.Round
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.NumberTheory.Real.Irrational

@[expose] public section
noncomputable section

/-!
# A Counterexample to Wooley's L¹ Question for Beatty Sequences

Formalizes Dijia Chen, *A Counterexample to Wooley's $L^1$ Question for Beatty Sequences*
(arXiv:2611.01494, 2026):

* `WooleyBeatty.rational_repeat_lower_bound` (Proposition 3.3): for coprime positive integers
  `p, q` with `q` odd and `η ≤ p / q ≤ 1 - η`, the $L^1$ norm of the $q$-period repetition of
  the rational mechanical word `w_n(p/q)` is `≫_η (log q)²`;
* `WooleyBeatty.counterexample_main` (Theorem 1.1): there exist `α > 1` with `1 / α` of finite
  Diophantine type 2 and a strictly increasing sequence `N_j → ∞` such that the $L^1$ norm of the
  exponential sum over `ℬ(α, -α/2) ∩ [1, N_j]` is `≫ (log N_j)²`;
* `WooleyBeatty.disproof_wooley_L1_question`: direct negation of Wooley's Oberwolfach 2025 $L^1$
  bound `O_{α,β}(log N)` for Beatty sequences.
-/

open scoped BigOperators Classical

namespace WooleyBeatty

/-- The additive character `e(x) = exp(2πix)`. -/
def eChar (x : ℝ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * x)

/-- Distance from a real number `x` to the nearest integer, `‖x‖ = |x - round x|`. -/
def distToInt (x : ℝ) : ℝ := |x - round x|

/-- The Beatty sequence `ℬ(α, β) = {⌊α m + β⌋ : m ∈ ℕ, m ≥ 1}`. -/
def beattySet (α β : ℝ) : Set ℕ :=
  {n | ∃ m : ℕ, 1 ≤ m ∧ (n : ℤ) = ⌊α * (m : ℝ) + β⌋}

/-- Exponential sum over `ℬ(α, β) ∩ [1, N]`. -/
def beattyExpSum (α β : ℝ) (N : ℕ) (θ : ℝ) : ℂ :=
  ∑ n ∈ (Finset.Icc 1 N).filter (fun n => n ∈ beattySet α β), eChar ((n : ℝ) * θ)

/-- The $L^1$ norm of the Beatty exponential sum over `[0, 1]`. -/
def beattyL1Norm (α β : ℝ) (N : ℕ) : ℝ :=
  ∫ θ in (0 : ℝ)..1, ‖beattyExpSum α β N θ‖

/-- The mechanical word `w_n(ρ) = ⌊(n + 1)ρ + 1/2⌋ - ⌊nρ + 1/2⌋`. -/
def mechanicalWord (ρ : ℝ) (n : ℕ) : ℤ :=
  ⌊((n : ℝ) + 1) * ρ + 1 / 2⌋ - ⌊(n : ℝ) * ρ + 1 / 2⌋

/-- An irrational number `γ` has finite Diophantine type `k` if `inf_{Q ≥ 1} Q^k ‖Q γ‖ > 0`. -/
def HasFiniteDiophantineType (k : ℕ) (γ : ℝ) : Prop :=
  Irrational γ ∧ ∃ c : ℝ, 0 < c ∧ ∀ Q : ℕ, 1 ≤ Q →
    c ≤ (Q : ℝ) ^ k * distToInt ((Q : ℝ) * γ)

/-- **Proposition 3.3.** Repetition of a rational mechanical word `w_n(p/q)` over `1 ≤ n ≤ q²` has
$L^1$ norm `≫_η (log q)²`. -/
theorem rational_repeat_lower_bound (η : ℝ) (hη : 0 < η) (hη' : η ≤ 1 / 2) :
    ∃ c : ℝ, 0 < c ∧ ∃ Q₀ : ℕ, ∀ p q : ℕ, 0 < p → 0 < q → p.Coprime q → Odd q →
      Q₀ ≤ q → η ≤ (p : ℝ) / q → (p : ℝ) / q ≤ 1 - η →
      c * (Real.log (q : ℝ)) ^ 2 ≤ ∫ θ in (0 : ℝ)..1,
        ‖∑ n ∈ Finset.Icc 1 (q ^ 2), (mechanicalWord ((p : ℝ) / q) n : ℂ) * eChar ((n : ℝ) * θ)‖ := by
  sorry

/-- **Theorem 1.1.** There exist `α > 1` with `1 / α` of Diophantine type 2 and a sequence
`N_j → ∞` such that the Beatty exponential sum for `ℬ(α, -α/2)` has $L^1$ norm `≫ (log N_j)²`. -/
theorem counterexample_main :
    ∃ (α c₀ : ℝ) (N : ℕ → ℕ), 1 < α ∧ HasFiniteDiophantineType 2 (1 / α) ∧
      0 < c₀ ∧ StrictMono N ∧ (∀ j, 2 ≤ N j) ∧ Filter.Tendsto N Filter.atTop Filter.atTop ∧
      ∀ j, c₀ * (Real.log (N j : ℝ)) ^ 2 ≤ beattyL1Norm α (-α / 2) (N j) := by
  sorry

/-- **Disproof of Wooley's $L^1$ question.** The bound `O_{α,β}(log N)` fails for a Beatty
sequence whose inverse slope has finite Diophantine type 2. -/
theorem disproof_wooley_L1_question :
    ∃ α β : ℝ, 1 < α ∧ HasFiniteDiophantineType 2 (1 / α) ∧
      ¬ (∃ C : ℝ, ∀ N : ℕ, 2 ≤ N → beattyL1Norm α β N ≤ C * Real.log (N : ℝ)) := by
  sorry

end WooleyBeatty
