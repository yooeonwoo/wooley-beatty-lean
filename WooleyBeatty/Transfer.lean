module
public import WooleyBeatty.Convergents
public import WooleyBeatty.Mechanical
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

public section
open scoped Classical BigOperators
open Filter

namespace WooleyBeatty
open Convergents

theorem beatty_shadow_sum {γ : ℝ} (hi : Irrational γ) (hγ : 0 < γ) (hγ' : γ < 1)
    {p q : ℕ} (hq : Odd q) (happrox : |γ - (p : ℝ)/q| < 1/(8*(q:ℝ)^3)) (θ : ℝ) :
    beattyExpSum (1/γ) (-(1/γ)/2) (q^2) θ =
      ∑ n ∈ Finset.Icc 1 (q^2), (mechanicalWord ((p:ℝ)/q) n : ℂ)*eChar (n*θ) := by
  unfold beattyExpSum
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro n hn
  obtain ⟨h₁,h₂⟩ := Finset.mem_Icc.mp hn
  rw [← exact_shadow hq h₂ happrox]
  rw [beatty_mechanical hi hγ hγ' h₁]
  rcases mechanicalWord_binary hγ.le hγ'.le n with h|h <;> simp [h]

theorem main_of_rational (hR :
    ∀ (η : ℝ), 0 < η → η ≤ 1/2 → ∃ c : ℝ, 0 < c ∧ ∃ Q₀ : ℕ, ∀ p q : ℕ, 0 < p → 0 < q → p.Coprime q → Odd q →
      Q₀ ≤ q → η ≤ (p : ℝ) / q → (p : ℝ) / q ≤ 1 - η →
      c * (Real.log (q : ℝ)) ^ 2 ≤ ∫ θ in (0 : ℝ)..1,
        ‖∑ n ∈ Finset.Icc 1 (q ^ 2), (mechanicalWord ((p : ℝ) / q) n : ℂ) * eChar ((n : ℝ) * θ)‖) :
    ∃ (α c₀ : ℝ) (N : ℕ → ℕ), 1 < α ∧ HasFiniteDiophantineType 2 (1 / α) ∧
      0 < c₀ ∧ StrictMono N ∧ (∀ j, 2 ≤ N j) ∧ Filter.Tendsto N Filter.atTop Filter.atTop ∧
      ∀ j, c₀ * (Real.log (N j : ℝ)) ^ 2 ≤ beattyL1Norm α (-α / 2) (N j) := by
  obtain ⟨c,hc,Q₀,hQ₀⟩ := hR (1/10) (by norm_num) (by norm_num)
  have hlo : (1/10 : ℝ) ≤ (pairs 0).lo := by norm_num [pairs,lo]
  have hup : (pairs 0).hi ≤ 1-1/10 := by norm_num [pairs,hi]
  have hg₁ : 0 < gamma := lt_of_lt_of_le (by norm_num : (0:ℝ)<1/10) (hlo.trans (lower 0))
  have hg₂ : gamma < 1 := (upper 0).trans_lt (by norm_num [pairs,hi])
  let f (j : ℕ) := (pairs (j+Q₀)).q
  have hf : StrictMono f := fun _ _ h => strictQ (Nat.add_lt_add_right h _)
  have hmin (j : ℕ) : 17 ≤ f j := strictQ.monotone (Nat.zero_le _)
  have hNs : StrictMono (fun j => (f j)^2) := fun _ _ h => by
    have := hf h
    exact Nat.pow_lt_pow_left this (by decide)
  refine ⟨1/gamma,c/4,fun j => (f j)^2, (lt_div_iff₀ hg₁).mpr (by linarith), ?_,
    by positivity, hNs, fun j => by nlinarith [hmin j], hNs.tendsto_atTop, ?_⟩
  · simpa using gamma_type
  · intro j
    let s := pairs (j+Q₀)
    have hs := good (j+Q₀)
    have hl : (1/10:ℝ) ≤ s.lo := hlo.trans (lo_mono.monotone (Nat.zero_le _))
    have hu : s.lo ≤ 1-1/10 := (lo_le_hi _ 0).trans hup
    have hp : 0 < s.p := by
      by_contra! H
      have hz : s.p = 0 := by omega
      simp [lo,hz] at hl
      norm_num at hl
    have hq : 0 < s.q := hs.den.trans hs.lt_den
    have hcut : Q₀ ≤ s.q := by
      have hx := strictQ.id_le (j+Q₀)
      change j+Q₀ ≤ s.q at hx
      omega
    have h := hQ₀ s.p s.q hp hq hs.coprime hs.odd hcut hl hu
    change c/4 * Real.log (((s.q^2:ℕ):ℝ)) ^ 2 ≤ beattyL1Norm _ _ (s.q^2)
    rw [Nat.cast_pow, Real.log_pow]
    unfold beattyL1Norm
    have eqn := beatty_shadow_sum (p := s.p) (q := s.q) gamma_type.1 hg₁ hg₂ hs.odd (approx (j+Q₀))
    simp_rw [eqn]
    convert h using 1; ring

theorem disproof_of_main (hM :
    ∃ (α c₀ : ℝ) (N : ℕ → ℕ), 1 < α ∧ HasFiniteDiophantineType 2 (1 / α) ∧
      0 < c₀ ∧ StrictMono N ∧ (∀ j, 2 ≤ N j) ∧ Filter.Tendsto N Filter.atTop Filter.atTop ∧
      ∀ j, c₀ * (Real.log (N j : ℝ)) ^ 2 ≤ beattyL1Norm α (-α / 2) (N j)) :
    ∃ α β : ℝ, 1 < α ∧ HasFiniteDiophantineType 2 (1 / α) ∧
      ¬ (∃ C : ℝ, ∀ N : ℕ, 2 ≤ N → beattyL1Norm α β N ≤ C * Real.log (N : ℝ)) := by
  obtain ⟨α,c,N,hα,ht,hc,-,h₂,hN,hb⟩ := hM
  refine ⟨α,-α/2,hα,ht,?_⟩
  rintro ⟨C,hC⟩
  have hx := (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hN)).eventually_gt_atTop (C/c)
  obtain ⟨j,hj⟩ := hx.exists
  change C/c < Real.log (N j : ℝ) at hj
  have hpos := Real.log_pos (show (1:ℝ) < (N j : ℝ) by exact_mod_cast (h₂ j))
  have hlt := (div_lt_iff₀ hc).mp hj
  nlinarith [hb j, hC (N j) (h₂ j), mul_pos (sub_pos.mpr hlt) hpos]

end WooleyBeatty
