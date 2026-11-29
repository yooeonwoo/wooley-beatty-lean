module
public import WooleyBeatty.Defs
import Mathlib.Tactic

public section
open scoped BigOperators Classical

namespace WooleyBeatty

theorem distToInt_le (x : ℝ) (m : ℤ) : distToInt x ≤ |x - m| := round_le x m

theorem distToInt_isLeast (x : ℝ) :
    IsLeast (Set.range fun m : ℤ => |x - m|) (distToInt x) :=
  ⟨⟨round x, rfl⟩, fun _ ⟨m, hm⟩ => hm ▸ distToInt_le x m⟩

theorem mechanicalWord_binary {ρ : ℝ} (h₀ : 0 ≤ ρ) (h₁ : ρ ≤ 1) (n : ℕ) :
    mechanicalWord ρ n = 0 ∨ mechanicalWord ρ n = 1 := by
  have h := Int.floor_mono (show (n : ℝ)*ρ + 1/2 ≤ (n+1)*ρ + 1/2 by linarith)
  have h' := Int.floor_mono (show ((n : ℝ)+1)*ρ + 1/2 ≤ ((n*ρ + 1/2) + 1) by linarith)
  rw [Int.floor_add_one] at h'
  unfold mechanicalWord
  omega

private theorem endpoint_ne {γ : ℝ} (hi : Irrational γ) {n : ℕ} (hn : n ≠ 0) (z : ℤ) :
    n * γ + 1/2 ≠ (z : ℝ) := by
  have h := (hi.natCast_mul hn).add_ratCast (q := (1/2 : ℚ))
  norm_num at h
  exact h.ne_int z

theorem beatty_mechanical {γ : ℝ} (hi : Irrational γ) (hγ : 0 < γ) (hγ' : γ < 1)
    {n : ℕ} (hn : 1 ≤ n) :
    n ∈ beattySet (1/γ) (-(1/γ)/2) ↔ mechanicalWord γ n = 1 := by
  let x := (n : ℝ)*γ + 1/2
  let y := ((n : ℝ)+1)*γ + 1/2
  have hx (z : ℤ) : x ≠ (z : ℝ) := endpoint_ne hi (by omega : n ≠ 0) z
  have hy (z : ℤ) : y ≠ (z : ℝ) := by
    simpa [y, Nat.cast_add] using endpoint_ne hi (Nat.succ_ne_zero n) z
  have bounds (m : ℕ) :
      (n : ℤ) = ⌊1/γ * (m : ℝ) + -(1/γ)/2⌋ ↔ x ≤ m ∧ (m : ℝ) < y := by
    rw [eq_comm, Int.floor_eq_iff]
    have eqn : 1/γ * (m : ℝ) + -(1/γ)/2 = (m-1/2)/γ := by ring
    rw [eqn, le_div_iff₀ hγ, div_lt_iff₀ hγ]
    dsimp [x,y]
    push_cast
    constructor <;> rintro ⟨a,b⟩ <;> constructor <;> linarith
  change (∃ m : ℕ, 1 ≤ m ∧ _) ↔ ⌊y⌋ - ⌊x⌋ = 1
  constructor
  · rintro ⟨m, -, hm⟩
    obtain ⟨hm₁,hm₂⟩ := (bounds m).mp hm
    have hl : ⌊x⌋ < (m : ℤ) := Int.floor_lt.mpr (lt_of_le_of_ne hm₁ (hx m))
    have hr : (m : ℤ) ≤ ⌊y⌋ := Int.le_floor.mpr hm₂.le
    rcases mechanicalWord_binary hγ.le hγ'.le n with h|h <;>
      change ⌊y⌋ - ⌊x⌋ = _ at h <;> omega
  · intro h
    have hx₀ : 0 ≤ x := by dsimp [x]; positivity
    have hxz := Int.floor_nonneg.mpr hx₀
    have hm : 1 ≤ ⌊y⌋ := by omega
    have hm' : ((⌊y⌋.toNat : ℕ) : ℤ) = ⌊y⌋ := Int.toNat_of_nonneg (by omega)
    refine ⟨⌊y⌋.toNat, by omega, (bounds _).mpr ?_⟩
    have he : (⌊y⌋.toNat : ℝ) = (⌊y⌋ : ℝ) := by exact_mod_cast hm'
    rw [he]
    have hxy : (⌊y⌋ : ℝ) = (⌊x⌋ : ℝ) + 1 := by exact_mod_cast (show ⌊y⌋ = ⌊x⌋ + 1 by omega)
    exact ⟨by linarith [Int.lt_floor_add_one x],
      lt_of_le_of_ne (Int.floor_le y) (Ne.symm (hy _))⟩

theorem mechanicalWord_periodic (p q n : ℕ) (hq : 0 < q) :
    mechanicalWord ((p : ℝ)/q) (n + q) = mechanicalWord ((p : ℝ)/q) n := by
  have hq' : (q : ℝ) ≠ 0 := by positivity
  unfold mechanicalWord
  push_cast
  have h (x : ℝ) : (x+q)*((p:ℝ)/q)+1/2 = (x*(p/q)+1/2)+p := by field_simp; ring
  rw [show (n : ℝ)+q+1 = (n+1)+q by ring, h, h, Int.floor_add_natCast, Int.floor_add_natCast]
  omega

/-- Odd denominators keep the shifted grid at least half a mesh from every integer. -/
theorem half_grid_separation {q : ℕ} (hq : Odd q) (m p : ℕ) (z : ℤ) :
    1 / (2 * (q : ℝ)) ≤ |m * ((p : ℝ)/q) + 1/2 - z| := by
  obtain ⟨k,hk⟩ := hq
  have hpos : 0 < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  let a : ℤ := 2 * m * p + q - 2 * q * z
  have hn : a ≠ 0 := by
    dsimp [a]
    rw [hk]
    push_cast
    intro h
    have : 2 * ((m : ℤ)*p + k - (2*k+1)*z) + 1 = 0 := by linarith
    omega
  have ha : 1 ≤ |a| := by have := abs_pos.mpr hn; omega
  have he : m * ((p : ℝ)/q) + 1/2 - z = (a : ℝ)/(2*q) := by
    dsimp [a]
    push_cast
    field_simp
  rw [he, abs_div, abs_of_pos (by positivity : 0 < 2*(q:ℝ))]
  gcongr
  exact_mod_cast ha

theorem exact_shadow {γ : ℝ} {p q n : ℕ} (hq : Odd q) (hn : n ≤ q^2)
    (happrox : |γ - (p : ℝ)/q| < 1 / (8*(q : ℝ)^3)) :
    mechanicalWord γ n = mechanicalWord ((p : ℝ)/q) n := by
  have hq₁ : 1 ≤ q := by obtain ⟨k,hk⟩ := hq; omega
  have hqr : (1 : ℝ) ≤ q := by exact_mod_cast hq₁
  have hpos : (0 : ℝ) < q := by linarith
  have hf (m : ℕ) (hm : m ≤ q^2+1) :
      ⌊(m : ℝ)*γ+1/2⌋ = ⌊m*((p : ℝ)/q)+1/2⌋ := by
    have hm' : (m : ℝ) ≤ (q : ℝ)^2 + 1 := by exact_mod_cast hm
    have small : |(m : ℝ)*γ+1/2 - (m*(p/q)+1/2)| < 1/(2*q) := by
      rw [show (m : ℝ)*γ+1/2 - (m*(p/q)+1/2) = m*(γ-p/q) by ring, abs_mul,
        abs_of_nonneg (Nat.cast_nonneg _)]
      calc
        _ ≤ ((q : ℝ)^2 + 1) * |γ - p/q| := by gcongr
        _ < ((q : ℝ)^2 + 1) * (1/(8*(q:ℝ)^3)) := by gcongr
        _ < _ := by field_simp; nlinarith [sq_nonneg ((q : ℝ)-1)]
    apply Int.floor_congr
    intro z
    have hp := half_grid_separation hq m p z
    rcases le_total (z : ℝ) (m*((p : ℝ)/q)+1/2) with h|h
    · rw [abs_of_nonneg (by linarith)] at hp
      exact iff_of_true (by linarith [(abs_lt.mp small).1]) h
    · rw [abs_of_nonpos (by linarith)] at hp
      have hp' : 0 < 1/(2*(q:ℝ)) := by positivity
      exact iff_of_false (by linarith [(abs_lt.mp small).2]) (by linarith)
  unfold mechanicalWord
  rw [← Nat.cast_succ, hf (n+1) (by omega), hf n (by omega)]

end WooleyBeatty
