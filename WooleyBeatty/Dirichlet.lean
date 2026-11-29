module
public import WooleyBeatty.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Tactic

@[expose] public section
noncomputable section
open scoped BigOperators
open Finset Real MeasureTheory intervalIntegral

namespace WooleyBeatty

@[fun_prop] theorem continuous_eChar : Continuous eChar := by unfold eChar; fun_prop

theorem eChar_add (x y : ℝ) : eChar (x+y) = eChar x * eChar y := by
  simp [eChar, mul_add, Complex.exp_add]

theorem eChar_nat_mul (m : ℕ) (x : ℝ) : eChar (m*x) = eChar x ^ m := by
  induction m with
  | zero => simp [eChar]
  | succ m h => rw [Nat.cast_succ, add_mul, one_mul, eChar_add, h, pow_succ]

theorem eChar_nat (m : ℕ) : eChar m = 1 := by
  simpa [eChar, Complex.exp_two_pi_mul_I] using eChar_nat_mul m 1

private theorem eChar_arg (x : ℝ) : eChar x = Complex.exp (Complex.I * ((2*π*x : ℝ):ℂ)) := by
  unfold eChar
  congr 1
  push_cast
  ring

@[simp] theorem norm_eChar (x : ℝ) : ‖eChar x‖ = 1 := by
  rw [eChar_arg, Complex.norm_exp_I_mul_ofReal]

theorem norm_eChar_sub (x : ℝ) : ‖eChar x - 1‖ = 2 * |sin (π*x)| := by
  rw [eChar_arg, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul]
  rw [show 2*π*x/2 = π*x by ring, abs_of_pos (by norm_num : (0:ℝ)<2)]

theorem eChar_lipschitz (x : ℝ) : ‖eChar x - 1‖ ≤ 2*π*|x| := by
  rw [norm_eChar_sub]
  have h : |sin (π*x)| ≤ π*|x| := by simpa [abs_mul,abs_of_pos Real.pi_pos] using
                                         (abs_sin_le_abs (x := π*x))
  linarith

def dirichlet (m : ℕ) (x : ℝ) : ℂ := ∑ i ∈ range m, eChar (i*x)

@[fun_prop] theorem continuous_dirichlet (m : ℕ) : Continuous (dirichlet m) := by
  unfold dirichlet
  fun_prop

theorem dirichlet_period (m k : ℕ) (x : ℝ) : dirichlet m (k+x) = dirichlet m x := by
  unfold dirichlet
  apply sum_congr rfl
  intro i _
  rw [mul_add, eChar_add, ← Nat.cast_mul, eChar_nat, one_mul]

/-- Cross-multiplied geometric-series identity, valid also at integral arguments. -/
theorem dirichlet_sine (m : ℕ) (x : ℝ) :
    ‖dirichlet m x‖ * |sin (π*x)| = |sin (π*((m:ℝ)*x))| := by
  have h : dirichlet m x * (eChar x-1) = eChar (m*x)-1 := by
    simp only [dirichlet,eChar_nat_mul]
    exact geom_sum_mul _ _
  have hn := congrArg norm h
  simp only [norm_mul,norm_eChar_sub] at hn
  linarith

theorem sine_le_dirichlet (m : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    |sin (π*(m*x))| ≤ ‖dirichlet m x‖ * (π*x) := by
  rw [← dirichlet_sine]
  gcongr
  simpa [abs_of_nonneg (mul_nonneg Real.pi_pos.le hx)] using (abs_sin_le_abs (x := π*x))

private theorem sine_cell (k : ℕ) :
    (∫ t in (k:ℝ)..(k+1), |sin (π*t)|) = 2/π := by
  have eq : (fun t : ℝ => |sin (π*(t+k))|) = fun t => |sin (π*t)| := by
    ext t
    rw [show π*(t+k) = π*t+k*π by ring, sin_add_nat_mul_pi, abs_mul, abs_pow]
    simp
  have shift := intervalIntegral.integral_comp_add_right (a := 0) (b := 1)
    (fun t => |sin (π*t)|) (k:ℝ)
  rw [show (fun x : ℝ => (fun t => |sin (π*t)|) (x+k)) = _ from eq] at shift
  rw [zero_add, add_comm (1:ℝ) (k:ℝ)] at shift
  rw [← shift]
  calc
    _ = ∫ t in (0:ℝ)..1, sin (π*t) := by
      apply integral_congr
      intro t ht
      rw [Set.uIcc_of_le (by norm_num)] at ht
      apply abs_of_nonneg (sin_nonneg_of_nonneg_of_le_pi (by nlinarith [ht.1,pi_pos])
        (by nlinarith [ht.2,pi_pos]))
    _ = _ := by
      rw [integral_comp_mul_left sin pi_ne_zero, integral_sin]
      simp
      ring

/-- Integrate first over complete oscillations, then extend to the given endpoint. -/
theorem short_dirichlet {m : ℕ} (hm : 0 < m) {U : ℝ} (hU : 0 ≤ U) :
    (2/π^2) * log (m*U) ≤ ∫ x in (0:ℝ)..U, ‖dirichlet m x‖ := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  let K := ⌊(m:ℝ)*U⌋₊
  have cell (k : ℕ) :
      2/π^2 * (((k:ℝ)+1)⁻¹) ≤ ∫ x in (k:ℝ)/m..((k:ℝ)+1)/m, ‖dirichlet m x‖ := by
    let F (t : ℝ) := ‖dirichlet m (t/m)‖
    have hF : Continuous F := by dsimp [F]; fun_prop
    have cc : 0 < π*((k:ℝ)+1)/(m:ℝ) := by positivity
    have h := integral_mono_on (μ := volume) (a := (k:ℝ)) (b := (k:ℝ)+1) (by linarith)
      (f := fun t => |sin (π*t)|) (g := fun t => (π*((k:ℝ)+1)/m)*F t)
      (by apply Continuous.intervalIntegrable; fun_prop) (by apply Continuous.intervalIntegrable; fun_prop)
      (by
        intro t ht
        have h := sine_le_dirichlet m (x := t/m) (div_nonneg ((Nat.cast_nonneg k).trans ht.1) hm'.le)
        rw [show (m:ℝ)*(t/m) = t by field_simp] at h
        calc
          _ ≤ _ := h
          _ ≤ _ := by dsimp [F]; rw [mul_comm (π*_/_) _, mul_div_assoc]; gcongr; exact ht.2)
    rw [sine_cell, intervalIntegral.integral_const_mul] at h
    change _ ≤ _ * ∫ t in (k:ℝ)..(k:ℝ)+1, (fun x => ‖dirichlet m x‖) (t / m) at h
    rw [integral_comp_div (fun x => ‖dirichlet m x‖) hm'.ne', smul_eq_mul] at h
    field_simp at h ⊢
    nlinarith [pi_pos]
  have logarithm := log_le_harmonic_floor ((m:ℝ)*U) (by positivity)
  calc
    _ ≤ (2/π^2) * (harmonic K : ℝ) := by gcongr
    _ = ∑ k ∈ range K, (2/π^2)*(((k:ℝ)+1)⁻¹) := by simp [harmonic, mul_sum]
    _ ≤ ∑ k ∈ range K, ∫ x in (k:ℝ)/m..((k:ℝ)+1)/m, ‖dirichlet m x‖ :=
      sum_le_sum fun k _ => cell k
    _ = ∫ x in (0:ℝ)..(K:ℝ)/m, ‖dirichlet m x‖ := by
      simpa using (sum_integral_adjacent_intervals (a := fun k : ℕ => (k:ℝ)/m) (n := K)
        fun _ _ => (continuous_dirichlet m).norm.intervalIntegrable ..)
    _ ≤ _ := by
      apply integral_mono_interval le_rfl (by positivity) ((div_le_iff₀ hm').2 ?_)
        (Filter.Eventually.of_forall fun x => norm_nonneg _) ((continuous_dirichlet m).norm.intervalIntegrable ..)
      simpa [K,mul_comm] using (Nat.floor_le (show 0 ≤ (m:ℝ)*U by positivity))

end WooleyBeatty
