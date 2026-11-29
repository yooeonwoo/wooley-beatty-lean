module
public import WooleyBeatty.Dirichlet
public import WooleyBeatty.Mechanical
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Tactic

@[expose] public section
noncomputable section
open scoped BigOperators Classical
open Finset Real MeasureTheory intervalIntegral

namespace WooleyBeatty

def block (p q : ℕ) (x : ℝ) : ℂ :=
  ∑ i ∈ range q, (mechanicalWord ((p:ℝ)/q) (i+1):ℂ)*eChar (i*x)

def grid (p q : ℕ) (u : ℝ) : ℝ :=
  (∑ k ∈ range q, ‖block p q ((k+u)/q)‖) / q

@[fun_prop] theorem continuous_block (p q : ℕ) : Continuous (block p q) := by
  unfold block
  fun_prop

@[fun_prop] theorem continuous_grid (p q : ℕ) : Continuous (grid p q) := by
  unfold grid
  fun_prop

theorem range_chunks {A : Type*} [AddCommMonoid A] (f : ℕ → A) (q r : ℕ) :
    (∑ i ∈ range (r*q), f i) = ∑ k ∈ range r, ∑ j ∈ range q, f (k*q+j) := by
  induction r with
  | zero => simp
  | succ n h => rw [Nat.succ_mul, sum_range_add, h, sum_range_succ]

private theorem period_multiple (p q i r : ℕ) (hq : 0 < q) :
    mechanicalWord ((p:ℝ)/q) (r*q+i) = mechanicalWord ((p:ℝ)/q) i := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [show (r+1)*q+i = (r*q+i)+q by ring, mechanicalWord_periodic p q _ hq, ih]

theorem repeat_norm (p q : ℕ) (hq : 0 < q) (x : ℝ) :
    ‖∑ n ∈ Icc 1 (q^2), (mechanicalWord ((p:ℝ)/q) n:ℂ)*eChar (n*x)‖ =
      ‖dirichlet q (q*x)‖ * ‖block p q x‖ := by
  let f (n : ℕ) := (mechanicalWord ((p:ℝ)/q) n:ℂ)*eChar (n*x)
  have shift := sum_Ico_add' f 0 (q^2) 1
  simp only [Nat.Ico_zero_eq_range, zero_add, Ico_add_one_right_eq_Icc] at shift
  change ‖∑ n ∈ Icc 1 (q^2), f n‖ = _
  rw [← shift,pow_two,range_chunks]
  have he : (∑ k ∈ range q, ∑ j ∈ range q, f (k*q+j+1)) =
      (dirichlet q (q*x) * block p q x) * eChar x := by
    rw [dirichlet, sum_mul, sum_mul]
    apply sum_congr rfl
    intro k _
    simp only [block,mul_sum,sum_mul]
    apply sum_congr rfl
    intro j _
    dsimp [f]
    rw [Nat.add_assoc,period_multiple p q _ _ hq]
    push_cast
    rw [show ((k:ℝ)*q+(j+1))*x=k*(q*x)+(j*x+x) by ring, eChar_add,eChar_add]
    ring
  rw [he,norm_mul,norm_mul,norm_eChar,mul_one]

theorem repeat_integral (p q : ℕ) (hq : 0 < q) :
    (∫ x in (0:ℝ)..1, ‖∑ n ∈ Icc 1 (q^2), (mechanicalWord ((p:ℝ)/q) n:ℂ)*eChar (n*x)‖) =
    ∫ u in (0:ℝ)..1, ‖dirichlet q u‖ * grid p q u := by
  have hq' : (q:ℝ) ≠ 0 := by positivity
  let F (x : ℝ) := ‖dirichlet q (q*x)‖ * ‖block p q x‖
  have hF : Continuous F := by dsimp [F]; fun_prop
  have hs := sum_integral_adjacent_intervals (n := q) (a := fun k : ℕ => (k:ℝ)/q)
    fun _ _ => hF.intervalIntegrable (μ := volume) ..
  simp only [Nat.cast_zero,zero_div,div_self hq',Nat.cast_succ] at hs
  simp_rw [repeat_norm p q hq]
  change (∫ x in (0:ℝ)..1, F x) = _
  rw [← hs]
  have cell (k : ℕ) :
      (∫ x in (k:ℝ)/q..((k:ℝ)+1)/q, F x) =
        ∫ u in (0:ℝ)..1, ‖dirichlet q u‖ * ‖block p q ((k+u)/q)‖ / q := by
    have h := integral_comp_add_mul (a := 0) (b := 1) F (inv_ne_zero hq') ((k:ℝ)/q)
    simp only [mul_zero,add_zero,mul_one,inv_inv,smul_eq_mul] at h
    rw [show (k:ℝ)/q + (q:ℝ)⁻¹ = (k+1)/q by ring] at h
    rw [intervalIntegral.integral_div]
    apply (eq_div_iff hq').mpr
    rw [mul_comm _ (q:ℝ), ← h]
    apply integral_congr
    intro u _
    dsimp only
    rw [show (k:ℝ)/q + (q:ℝ)⁻¹*u = (k+u)/q by ring]
    dsimp [F]
    rw [show (q:ℝ)*((k+u)/q) = k+u by field_simp, dirichlet_period]
  simp_rw [cell]
  rw [← intervalIntegral.integral_finsetSum]
  · apply integral_congr
    intro u _
    simp [grid, ← sum_div, ← mul_sum, mul_div_assoc]
  · intro k _
    apply Continuous.intervalIntegrable
    fun_prop

end WooleyBeatty
