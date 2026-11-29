module

public import Mathlib.Algebra.Order.Round
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.NumberTheory.Real.Irrational

@[expose] public section
noncomputable section
open scoped BigOperators Classical

namespace WooleyBeatty

def eChar (x : ℝ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * x)

def distToInt (x : ℝ) : ℝ := |x - round x|

def beattySet (α β : ℝ) : Set ℕ :=
  {n | ∃ m : ℕ, 1 ≤ m ∧ (n : ℤ) = ⌊α * (m : ℝ) + β⌋}

def beattyExpSum (α β : ℝ) (N : ℕ) (θ : ℝ) : ℂ :=
  ∑ n ∈ (Finset.Icc 1 N).filter (fun n => n ∈ beattySet α β), eChar ((n : ℝ) * θ)

def beattyL1Norm (α β : ℝ) (N : ℕ) : ℝ :=
  ∫ θ in (0 : ℝ)..1, ‖beattyExpSum α β N θ‖

def mechanicalWord (ρ : ℝ) (n : ℕ) : ℤ :=
  ⌊((n : ℝ) + 1) * ρ + 1 / 2⌋ - ⌊(n : ℝ) * ρ + 1 / 2⌋

def HasFiniteDiophantineType (k : ℕ) (γ : ℝ) : Prop :=
  Irrational γ ∧ ∃ c : ℝ, 0 < c ∧ ∀ Q : ℕ, 1 ≤ Q →
    c ≤ (Q : ℝ) ^ k * distToInt ((Q : ℝ) * γ)

end WooleyBeatty
