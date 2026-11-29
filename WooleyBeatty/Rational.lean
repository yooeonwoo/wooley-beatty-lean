module
public import WooleyBeatty.Samples
import Mathlib.Tactic

public section
open scoped BigOperators Classical
open Real Filter MeasureTheory intervalIntegral

namespace WooleyBeatty

theorem rational_repeat (η : ℝ) (hη : 0 < η) (hη' : η ≤ 1 / 2) :
    ∃ c : ℝ, 0 < c ∧ ∃ Q₀ : ℕ, ∀ p q : ℕ, 0 < p → 0 < q → p.Coprime q → Odd q →
      Q₀ ≤ q → η ≤ (p : ℝ) / q → (p : ℝ) / q ≤ 1 - η →
      c * (Real.log (q : ℝ)) ^ 2 ≤ ∫ θ in (0 : ℝ)..1,
        ‖∑ n ∈ Finset.Icc 1 (q ^ 2), (mechanicalWord ((p : ℝ) / q) n : ℂ) * eChar ((n : ℝ) * θ)‖ := by
  let A := sin (π*η)/(4*π)
  have hs : 0 < sin (π*η) := sin_pos_of_pos_of_lt_pi (by positivity)
    (by nlinarith [mul_le_mul_of_nonneg_left hη' pi_pos.le,pi_pos])
  have hA : 0 < A := div_pos hs (by positivity)
  have threshold := (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop (4*π/A)
  obtain ⟨q₀,hq₀⟩ := eventually_atTop.1 threshold
  refine ⟨A/(2*π^2),by positivity, max q₀ 4, ?_⟩
  intro p q _ hq hc hodd hcut hp₁ hp₂
  have hq₄ := (le_max_right q₀ 4).trans hcut
  have hqpos : (0:ℝ) < q := by exact_mod_cast hq
  have hpq : p ≤ q := by exact_mod_cast (div_le_one hqpos).mp (hp₂.trans (by linarith))
  let : NeZero q := ⟨hq.ne'⟩
  have hab := hq₀ q ((le_max_left q₀ 4).trans hcut)
  change 4*π/A ≤ log q at hab
  have hlog : 0 ≤ log q := log_nonneg (by exact_mod_cast (show 1 ≤ q by omega))
  let U := 1 / sqrt q
  have hsqrt := sqrt_pos.mpr hqpos
  have hu : 0 ≤ U := by dsimp [U]; positivity
  have hu₁ : U ≤ 1 := by
    apply (div_le_iff₀ hsqrt).mpr
    rw [one_mul]
    exact (one_le_sqrt).mpr (by exact_mod_cast (show 1 ≤ q by omega))
  have hU : U*sqrt q = 1 := by dsimp [U]; field_simp
  have hqU : (q:ℝ)*U = sqrt q := by
    dsimp [U]
    field_simp
    nlinarith [sq_sqrt hqpos.le]
  have first (u : ℝ) (h : u ∈ Set.Icc 0 U) : A/2 * log q ≤ grid p q u := by
    have hh := grid_shift p hpq h.1
    have hg := grid_lower hη hη' hc hodd hq₄ hp₁ hp₂
    change A*log q ≤ _ at hg
    have ht := mul_le_mul_of_nonneg_right h.2 hsqrt.le
    rw [hU] at ht
    nlinarith [(div_le_iff₀ hA).mp hab, mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ 2*π)]
  let B := A/2*log (q:ℝ)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have second := short_dirichlet hq hu
  rw [hqU, log_sqrt hqpos.le] at second
  rw [repeat_integral p q hq]
  calc
    _ = B*((2/π^2)*(log q/2)) := by dsimp [B]; ring
    _ ≤ B* ∫ u in (0:ℝ)..U, ‖dirichlet q u‖ := mul_le_mul_of_nonneg_left second hB
    _ = ∫ u in (0:ℝ)..U, B*‖dirichlet q u‖ := (intervalIntegral.integral_const_mul ..).symm
    _ ≤ ∫ u in (0:ℝ)..U, ‖dirichlet q u‖ * grid p q u := by
      apply integral_mono_on hu <;> try (apply Continuous.intervalIntegrable; fun_prop)
      intro u h
      rw [mul_comm B]
      exact mul_le_mul_of_nonneg_left (first u h) (norm_nonneg _)
    _ ≤ _ := by
      apply integral_mono_interval le_rfl hu hu₁
      · apply Filter.Eventually.of_forall
        intro u
        dsimp [grid]
        positivity
      · apply Continuous.intervalIntegrable
        fun_prop

end WooleyBeatty
