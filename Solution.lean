module
public import WooleyBeatty

public section
namespace WooleyBeatty

theorem rational_repeat_lower_bound (η : ℝ) (hη : 0 < η) (hη' : η ≤ 1 / 2) :
    ∃ c : ℝ, 0 < c ∧ ∃ Q₀ : ℕ, ∀ p q : ℕ, 0 < p → 0 < q → p.Coprime q → Odd q →
      Q₀ ≤ q → η ≤ (p : ℝ) / q → (p : ℝ) / q ≤ 1 - η →
      c * (Real.log (q : ℝ)) ^ 2 ≤ ∫ θ in (0 : ℝ)..1,
        ‖∑ n ∈ Finset.Icc 1 (q ^ 2), (mechanicalWord ((p : ℝ) / q) n : ℂ) * eChar ((n : ℝ) * θ)‖ :=
  rational_repeat η hη hη'

theorem counterexample_main :
    ∃ (α c₀ : ℝ) (N : ℕ → ℕ), 1 < α ∧ HasFiniteDiophantineType 2 (1 / α) ∧
      0 < c₀ ∧ StrictMono N ∧ (∀ j, 2 ≤ N j) ∧ Filter.Tendsto N Filter.atTop Filter.atTop ∧
      ∀ j, c₀ * (Real.log (N j : ℝ)) ^ 2 ≤ beattyL1Norm α (-α / 2) (N j) :=
  main_of_rational rational_repeat_lower_bound

theorem disproof_wooley_L1_question :
    ∃ α β : ℝ, 1 < α ∧ HasFiniteDiophantineType 2 (1 / α) ∧
      ¬ (∃ C : ℝ, ∀ N : ℕ, 2 ≤ N → beattyL1Norm α β N ≤ C * Real.log (N : ℝ)) :=
  disproof_of_main counterexample_main

end WooleyBeatty
