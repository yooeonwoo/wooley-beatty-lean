module
public import WooleyBeatty.Fourier
import Mathlib.Tactic

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Finset Real

namespace WooleyBeatty

private theorem shifted_floor {q : ℕ} (hq : Odd q) (m p : ℕ) :
    ⌊(m:ℝ)*(p/q)+1/2⌋ = (((m*p+q/2)/q:ℕ):ℤ) := by
  have hq' : 0 < q := by obtain ⟨k,h⟩ := hq; omega
  let t := (m*p+q/2)/q
  have h₁ : t*q ≤ m*p+q/2 := Nat.div_mul_le_self _ _
  have h₂ : m*p+q/2+1 ≤ (t+1)*q := by
    rw [mul_comm (t+1) q]
    have hh : m*p+q/2 < q*(t+1) := Nat.lt_mul_div_succ _ hq'
    omega
  have hh : 2*(q/2)+1 = q := by obtain ⟨k,h⟩ := hq; omega
  have a : (t:ℝ)*q ≤ (m:ℝ)*p+(q/2:ℕ) := by exact_mod_cast h₁
  have b : (m:ℝ)*p+(q/2:ℕ)+1 ≤ ((t:ℝ)+1)*q := by exact_mod_cast h₂
  have c : 2*((q/2:ℕ):ℝ)+1=q := by exact_mod_cast hh
  have hqr : (0:ℝ)<q := by exact_mod_cast hq'
  change ⌊(m:ℝ)*(p/q)+1/2⌋ = (t:ℤ)
  apply Int.floor_eq_iff.mpr
  push_cast
  constructor <;> field_simp <;> linarith

theorem word_residue {p q : ℕ} (hq : Odd q) (hp : p < q) (n : ℕ) :
    mechanicalWord ((p:ℝ)/q) n =
      if ((n+1)*p+q/2)%q < p then 1 else 0 := by
  have hq' : 0 < q := by omega
  let a := n*p+q/2
  have he : (n+1)*p + q/2 = a+p := by dsimp [a]; ring
  unfold mechanicalWord
  rw [← Nat.cast_succ,shifted_floor hq,shifted_floor hq,he]
  change (((a+p)/q : ℕ):ℤ) - ((a/q:ℕ):ℤ) = if (a+p)%q < p then 1 else 0
  have h₁ := Nat.mod_add_div a q
  have h₂ := Nat.mod_add_div (a+p) q
  have hr := Nat.mod_lt a hq'
  have hr' := Nat.mod_lt (a+p) hq'
  rw [Nat.add_div hq',Nat.mod_eq_of_lt hp,Nat.div_eq_of_lt hp,add_zero]
  split_ifs with h h' h'
  · simp
  · exfalso
    have he : (a+p)/q = a/q+1 := by simp [Nat.add_div hq',Nat.mod_eq_of_lt hp,Nat.div_eq_of_lt hp,h]
    rw [he,Nat.mul_succ] at h₂
    omega
  · exfalso
    have he : (a+p)/q = a/q := by simp [Nat.add_div hq',Nat.mod_eq_of_lt hp,Nat.div_eq_of_lt hp,h]
    rw [he] at h₂
    omega
  · simp

section Samples
variable {p q : ℕ} [NeZero q]

private theorem block_grid_frequency (hc : p.Coprime q) (hq : Odd q) (hp : p < q)
    (j : ZMod q) :
    ‖block p q (((((p:ZMod q)*j).val):ℝ)/q)‖ = ‖dirichlet p (j.val/q)‖ := by
  let b : ZMod q := 2*(p:ZMod q)+(q/2:ℕ)
  let E : ZMod q ≃ ZMod q := (ZMod.unitOfCoprime p hc).mulLeft.trans (Equiv.addRight b)
  have hE (i : ZMod q) : E i = (p:ZMod q)*i+b := rfl
  have hval (i : ZMod q) : (E i).val = ((i.val+1+1)*p+q/2)%q := by
    rw [← ZMod.val_natCast]
    congr 1
    push_cast
    rw [ZMod.natCast_zmod_val,hE]
    dsimp [b]
    ring
  let k := (p:ZMod q)*j
  have samp := block_sample p k 0
  simp only [add_zero,zero_div,mul_zero,eChar,Complex.ofReal_zero,mul_zero,Complex.exp_zero,mul_one] at samp
  change ‖block p q ((k.val:ℝ)/q)‖ = _
  rw [samp]
  have he : transform (fun i : ZMod q => (mechanicalWord ((p:ℝ)/q) (i.val+1):ℂ)) k *
      ZMod.stdAddChar (b*j) =
      ∑ i : ZMod q, if i.val<p then ZMod.stdAddChar (i*j) else 0 := by
    rw [transform,sum_mul]
    apply Fintype.sum_equiv E
    intro i
    rw [word_residue hq hp,hval]
    split_ifs <;> simp only [Int.cast_one,Int.cast_zero,one_mul,zero_mul]
    rw [← AddChar.map_add_eq_mul,hE]
    congr 1
    dsimp [k]; ring
  have he' := congrArg norm he
  rw [norm_mul, ZMod.stdAddChar_apply, Circle.norm_coe, mul_one] at he'
  rw [he']
  congr 1
  have ch (i : ZMod q) : ZMod.stdAddChar (i*j) = eChar (i.val*(j.val/q)) := by
    simpa only [ZMod.natCast_zmod_val] using sample_char (q := q) i.val j.val
  simp_rw [ch]
  rw [sum_residues (fun i => if i<p then eChar ((i:ℝ)*(j.val/q)) else 0),dirichlet,← sum_filter]
  congr 1
  ext i
  simp only [mem_filter,mem_range]
  omega

theorem grid_zero_eq (hc : p.Coprime q) (hq : Odd q) (hp : p < q) :
    grid p q 0 = (∑ j ∈ range q, ‖dirichlet p (j/q)‖)/q := by
  unfold grid
  simp only [add_zero]
  congr 1
  rw [← sum_residues, ← sum_residues]
  symm
  apply Fintype.sum_equiv (ZMod.unitOfCoprime p hc).mulLeft
  intro j
  exact (block_grid_frequency hc hq hp j).symm

end Samples

private theorem sin_pair (a b : ℝ) : |sin (b-a)| ≤ |sin a| + |sin b| := by
  rw [sin_sub]
  calc
    _ ≤ |sin b*cos a| + |cos b*sin a| := abs_sub .. 
    _ ≤ |sin b| * 1 + 1 * |sin a| := by simp only [abs_mul]; gcongr <;> apply abs_cos_le_one
    _ = _ := by ring

theorem grid_lower {η : ℝ} (hη : 0 < η) (hη₂ : η ≤ 1/2) {p q : ℕ}
    (hc : p.Coprime q) (hq : Odd q) (hq₄ : 4 ≤ q)
    (hp₁ : η ≤ (p:ℝ)/q) (hp₂ : (p:ℝ)/q ≤ 1-η) :
    (sin (π*η)/(4*π)) * log q ≤ grid p q 0 := by
  have hq' : (0:ℝ)<q := by exact_mod_cast (show 0 < q by omega)
  have hpq : p < q := by exact_mod_cast (div_lt_one hq').mp (lt_of_le_of_lt hp₂ (by linarith))
  let : NeZero q := ⟨by omega⟩
  let R : ℝ := π*((p:ℝ)/q)
  have hηs : sin (π*η) ≤ sin R := by
    have h₁ : π*η ≤ R := mul_le_mul_of_nonneg_left hp₁ pi_pos.le
    have h₂ : π*η ≤ π-R := by dsimp [R]; nlinarith [mul_le_mul_of_nonneg_left hp₂ pi_pos.le]
    by_cases h : R ≤ π/2
    · exact sin_le_sin_of_le_of_le_pi_div_two (by nlinarith [pi_pos,mul_pos pi_pos hη]) h h₁
    · rw [← sin_pi_sub R]
      exact sin_le_sin_of_le_of_le_pi_div_two (by nlinarith [pi_pos,mul_pos pi_pos hη]) (by linarith) h₂
  let D (i : ℕ) := ‖dirichlet p ((i:ℝ)/q)‖
  have point (i : ℕ) : |sin (R*i)| ≤ D i * (π*i/q) := by
    have h := sine_le_dirichlet p (x := (i:ℝ)/q) (by positivity)
    dsimp [R,D]
    convert h using 2 <;> congr 1 <;> ring
  have pair (k : ℕ) :
      ((q:ℝ)*sin (π*η)/(2*π))*(((k:ℝ)+1)⁻¹) ≤ D (k*2) + D (k*2+1) := by
    let a := k*2
    have h := sin_pair (R*(a:ℝ)) (R*((a:ℝ)+1))
    rw [show R*((a:ℝ)+1)-R*a = R by ring] at h
    have h' := (hηs.trans (le_abs_self _)).trans h
    have h₁ := point a
    have h₂ := point (a+1)
    push_cast at h₂
    have hd₁ : 0 ≤ D a := norm_nonneg _
    have hd₂ : 0 ≤ D (a+1) := norm_nonneg _
    have ha : (a:ℝ) = 2*k := by dsimp [a]; push_cast; ring
    have hbound : sin (π*η) ≤ (D a+D (a+1))*(2*π*((k:ℝ)+1)/q) := by
      calc
        _ ≤ D a*(π*a/q)+D (a+1)*(π*(a+1)/q) := by linarith
        _ ≤ _ := by
          rw [add_mul]
          apply add_le_add <;> apply mul_le_mul_of_nonneg_left _ (norm_nonneg _) <;>
            apply div_le_div_of_nonneg_right _ hq'.le <;> rw [ha] <;> nlinarith [pi_pos]
    change _ ≤ D a + D (a+1)
    field_simp at hbound ⊢
    linarith
  let K := q/2
  have hK : K*2 ≤ q := Nat.div_mul_le_self _ _
  have hsub : ∑ j ∈ range (K*2), D j ≤ ∑ j ∈ range q, D j :=
    sum_le_sum_of_subset_of_nonneg (range_mono hK) (fun i _ _ => norm_nonneg _)
  rw [range_chunks D 2 K] at hsub
  simp only [sum_range_succ, sum_range_zero, zero_add, add_zero] at hsub
  have hh : (q*sin (π*η)/(2*π))*(harmonic K:ℝ) ≤ ∑ j ∈ range q, D j := by
    apply le_trans _ hsub
    rw [harmonic]
    push_cast
    rw [mul_sum]
    apply sum_le_sum
    intro k _
    simpa using pair k
  have hsize : (q:ℝ) ≤ ((K:ℝ)+1)^2 := by
    have h₁ : q ≤ 2*K+1 := by dsimp [K]; omega
    have h₂ : (q:ℝ) ≤ 2*(K:ℝ)+1 := by exact_mod_cast h₁
    nlinarith [sq_nonneg (K:ℝ)]
  have hlog := Real.log_le_log hq' hsize
  rw [Real.log_pow] at hlog
  have hhar := log_add_one_le_harmonic K
  push_cast at hhar hlog
  have hsin : 0 < sin (π*η) := sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [pi_pos,mul_le_mul_of_nonneg_left hη₂ pi_pos.le])
  rw [grid_zero_eq hc hq hpq, le_div_iff₀ hq']
  change _ ≤ ∑ j ∈ range q, D j
  apply le_trans _ hh
  have := mul_le_mul_of_nonneg_left (show log (q:ℝ) ≤ 2*(harmonic K:ℝ) by linarith)
    (mul_nonneg hq'.le hsin.le)
  field_simp
  nlinarith

end WooleyBeatty
