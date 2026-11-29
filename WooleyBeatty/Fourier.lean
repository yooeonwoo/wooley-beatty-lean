module
public import WooleyBeatty.Blocks
public import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic

@[expose] public section
noncomputable section
open scoped BigOperators ComplexConjugate Classical
open Finset

namespace WooleyBeatty

section Character
variable {q : ℕ} [NeZero q]

theorem sum_residues {A : Type*} [AddCommMonoid A] (f : ℕ → A) :
    ∑ i : ZMod q, f i.val = ∑ i ∈ range q, f i := by
  cases q with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ q => exact Fin.sum_univ_eq_sum_range f _

def transform (f : ZMod q → ℂ) (k : ZMod q) : ℂ :=
  ∑ i, f i * ZMod.stdAddChar (i*k)

theorem sample_char (i k : ℕ) :
    ZMod.stdAddChar ((i:ZMod q) * (k:ZMod q)) = eChar ((i:ℝ)*(k/q)) := by
  rw [← Nat.cast_mul]
  simpa [ZMod.stdAddChar_apply, ZMod.toCircle_natCast,eChar, mul_div_assoc,mul_assoc] using
    (ZMod.toCircle_natCast (N := q) (i*k))

theorem block_sample (p : ℕ) (k : ZMod q) (u : ℝ) :
    block p q ((k.val+u)/q) =
    transform (fun i : ZMod q => (mechanicalWord ((p:ℝ)/q) (i.val+1):ℂ)*eChar (i.val*(u/q))) k := by
  unfold block transform
  rw [← sum_residues]
  apply sum_congr rfl
  intro i _
  have h := sample_char (q := q) i.val k.val
  rw [ZMod.natCast_zmod_val,ZMod.natCast_zmod_val] at h
  rw [h, show (i.val:ℝ)*((k.val+u)/q) = i.val*(u/q) + i.val*(k.val/q) by ring, eChar_add]
  ring

theorem orthogonality (a : ZMod q) :
    ∑ k : ZMod q, ZMod.stdAddChar (a*k) = if a=0 then (q:ℂ) else 0 := by
  split_ifs with h
  · simp [h,ZMod.card]
  · exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar q h)

private theorem conj_char (a : ZMod q) : conj (ZMod.stdAddChar a) = ZMod.stdAddChar (-a) := by
  simp [ZMod.stdAddChar_apply, ← Circle.coe_inv_eq_conj, AddChar.map_neg_eq_inv]

theorem parseval (f : ZMod q → ℂ) :
    ∑ k, ‖transform f k‖^2 = (q:ℝ) * ∑ i, ‖f i‖^2 := by
  apply Complex.ofReal_injective
  push_cast
  simp_rw [← Complex.mul_conj']
  have expand (k : ZMod q) : transform f k * conj (transform f k) =
      ∑ i, ∑ j, (f i * conj (f j))*ZMod.stdAddChar ((i-j)*k) := by
    unfold transform
    simp only [map_sum, map_mul, sum_mul, mul_sum, conj_char]
    conv_lhs => rw [sum_comm]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    rw [sub_mul,sub_eq_add_neg,AddChar.map_add_eq_mul]
    ring
  simp_rw [expand]
  rw [sum_comm]
  simp_rw [show ∀ i : ZMod q, (∑ k : ZMod q, ∑ j : ZMod q, f i*conj (f j)*ZMod.stdAddChar ((i-j)*k)) =
      ∑ j : ZMod q, ∑ k : ZMod q, f i*conj (f j)*ZMod.stdAddChar ((i-j)*k) from fun _ => sum_comm]
  simp_rw [← mul_sum,orthogonality,sub_eq_zero,mul_ite,mul_zero]
  simp [sum_mul, mul_comm (q:ℂ)]

theorem transform_sum_bound (f : ZMod q → ℂ) {B : ℝ} (hB : 0 ≤ B) (hf : ∀ i, ‖f i‖ ≤ B) :
    ∑ k, ‖transform f k‖ ≤ q*Real.sqrt q*B := by
  have h := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (ZMod q))) (f := fun k => ‖transform f k‖)
  rw [card_univ,ZMod.card,parseval] at h
  have h' : ∑ i : ZMod q, ‖f i‖^2 ≤ (q:ℝ)*B^2 := by
    calc
      _ ≤ ∑ _i : ZMod q, B^2 := sum_le_sum fun i _ => by gcongr; exact hf i
      _ = _ := by simp [ZMod.card]
  have h'' := mul_le_mul_of_nonneg_left h' (sq_nonneg (q:ℝ))
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  calc
    _ ≤ _ := h
    _ ≤ (q:ℝ)^2*((q:ℝ)*B^2) := by linarith only [h'']
    _ = _ := by rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity)]; ring

theorem grid_shift (p : ℕ) (hp : p ≤ q) {u : ℝ} (hu : 0 ≤ u) :
    grid p q 0 - grid p q u ≤ 2*Real.pi*u*Real.sqrt q := by
  have hq : (0:ℝ) < q := Nat.cast_pos.mpr (NeZero.pos _)
  let w (i : ZMod q) : ℂ := mechanicalWord ((p:ℝ)/q) (i.val+1)
  let f (i : ZMod q) := w i * (1-eChar (i.val*(u/q)))
  have hf (i : ZMod q) : ‖f i‖ ≤ 2*Real.pi*u := by
    have harg : (i.val:ℝ)*(u/q) ≤ u := by
      rw [← mul_div_assoc,div_le_iff₀ hq, mul_comm u]; gcongr; exact_mod_cast i.val_lt.le
    have h := eChar_lipschitz ((i.val:ℝ)*(u/q))
    rw [abs_of_nonneg (by positivity)] at h
    rcases mechanicalWord_binary (ρ := (p:ℝ)/q) (by positivity)
      ((div_le_one hq).2 (by exact_mod_cast hp)) (i.val+1) with hz|hz
    · simp [f,w,hz]; positivity
    · simp only [f,w,hz,Int.cast_one,one_mul,norm_sub_rev (1:ℂ)]
      nlinarith [Real.pi_pos, mul_le_mul_of_nonneg_left harg (by positivity : 0 ≤ 2*Real.pi)]
  have hb := transform_sum_bound f (by positivity) hf
  have he (k : ZMod q) :
      block p q ((k.val+0)/q) - block p q ((k.val+u)/q) = transform f k := by
    rw [block_sample,block_sample]
    simp only [zero_div,mul_zero,eChar,Complex.ofReal_zero,mul_zero,Complex.exp_zero,mul_one,
      transform, ← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    dsimp [f,w,eChar]
    ring
  unfold grid
  rw [← sub_div, div_le_iff₀ hq, ← sum_sub_distrib, ← sum_residues]
  calc
    _ ≤ ∑ k : ZMod q, ‖transform f k‖ := by
      apply sum_le_sum
      intro k _
      rw [← he]
      exact norm_sub_norm_le .. 
    _ ≤ _ := hb.trans (le_of_eq (by ring))

end Character
end WooleyBeatty
