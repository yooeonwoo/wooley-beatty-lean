module
public import WooleyBeatty.Defs
import Mathlib.Tactic

@[expose] public section
noncomputable section
open Filter

namespace WooleyBeatty

/-- Two adjacent convergents, with the even-indexed (lower) fraction first. -/
structure Convergents where
  p : ℕ
  q : ℕ
  a : ℕ
  b : ℕ

namespace Convergents

def step (s : Convergents) : Convergents :=
  let a := 8*s.q*s.p + s.a
  let b := 8*s.q*s.q + s.b
  ⟨2*a+s.p, 2*b+s.q, a, b⟩

def pairs : ℕ → Convergents
  | 0 => ⟨2,17,1,8⟩
  | n+1 => (pairs n).step

structure Good (s : Convergents) : Prop where
  det : s.a*s.q = s.p*s.b+1
  den : 0 < s.b
  lt_den : s.b < s.q
  odd : Odd s.q
  even : Even s.b

theorem Good.step {s : Convergents} (h : Good s) : Good s.step := by
  rcases h with ⟨hd,hb,hq,⟨k,hk⟩,⟨j,hj⟩⟩
  refine ⟨?_,?_,?_,?_,?_⟩ <;> simp only [Convergents.step]
  · nlinarith only [hd]
  · omega
  · omega
  · exact ⟨8*s.q*s.q + s.b + k, by omega⟩
  · exact ⟨4*s.q*s.q+j, by rw [hj]; ring⟩

theorem good (n : ℕ) : Good (pairs n) := by
  induction n with
  | zero => exact ⟨by decide, by decide, by decide, ⟨8,rfl⟩, ⟨4,rfl⟩⟩
  | succ n h => exact h.step

theorem Good.coprime {s : Convergents} (h : Good s) : s.p.Coprime s.q := by
  let g := s.p.gcd s.q
  have h₁ : g ∣ s.a*s.q := dvd_mul_of_dvd_right (Nat.gcd_dvd_right ..) _
  have h₂ : g ∣ s.p*s.b := dvd_mul_of_dvd_left (Nat.gcd_dvd_left ..) _
  rw [h.det] at h₁
  exact Nat.dvd_one.mp ((Nat.dvd_add_iff_right h₂).mpr h₁)

def lo (s : Convergents) : ℝ := s.p / (s.q : ℝ)
def hi (s : Convergents) : ℝ := s.a / (s.b : ℝ)

private theorem bounds {s : Convergents} (h : Good s) :
    s.lo < s.step.lo ∧ s.step.lo < s.step.hi ∧ s.step.hi < s.hi ∧
      s.step.hi - s.lo < 1/(8*(s.q : ℝ)^3) := by
  have hb : (0:ℝ) < s.b := by exact_mod_cast h.den
  have hq : (0:ℝ) < s.q := by exact_mod_cast (h.den.trans h.lt_den)
  have hd : (s.a : ℝ)*s.q = s.p*s.b+1 := by exact_mod_cast h.det
  have hb' : 0 < 8*(s.q : ℝ)*s.q + s.b := by positivity
  have hq' : 0 < 2*(8*(s.q : ℝ)*s.q + s.b) + s.q := by positivity
  simp only [lo,hi,step,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  refine ⟨(div_lt_div_iff₀ hq hq').2 ?_, (div_lt_div_iff₀ hq' hb').2 ?_,
    (div_lt_div_iff₀ hb' hb).2 ?_, ?_⟩
  · linarith only [hd]
  · linarith only [hd]
  · nlinarith only [congrArg (· * (8*(s.q:ℝ))) hd, hq]
  · have he : ((8*(s.q:ℝ)*s.p+s.a)/(8*s.q*s.q+s.b) - s.p/s.q) =
        1/((8*s.q*s.q+s.b)*s.q) := by
      field_simp
      linarith only [hd]
    rw [he]
    apply one_div_lt_one_div_of_lt (by positivity)
    nlinarith only [mul_pos hb hq]

theorem strictQ : StrictMono (fun n => (pairs n).q) := by
  apply strictMono_nat_of_lt_succ
  intro n
  have := (good n).den
  change (pairs n).q < 2*(8*(pairs n).q*(pairs n).q+(pairs n).b)+(pairs n).q
  omega

theorem q_growth (n : ℕ) : (pairs (n+1)).q ≤ 19*(pairs n).q^2 := by
  generalize hs : pairs n = s at *
  have h := good n
  rw [hs] at h
  change 2*(8*(pairs n).q*(pairs n).q+(pairs n).b)+(pairs n).q ≤ _
  rw [hs]
  have h₁ := h.lt_den
  have hs' : 1 ≤ s.q := by omega
  nlinarith [Nat.mul_le_mul_left s.q hs']

theorem lo_mono : StrictMono (fun n => (pairs n).lo) :=
  strictMono_nat_of_lt_succ fun n => (bounds (good n)).1

theorem hi_anti : StrictAnti (fun n => (pairs n).hi) :=
  strictAnti_nat_of_succ_lt fun n => (bounds (good n)).2.2.1

theorem lo_le_hi (m n : ℕ) : (pairs m).lo ≤ (pairs n).hi := by
  have h (k : ℕ) : (pairs k).lo < (pairs k).hi := by
    obtain ⟨a,b,c,-⟩ := bounds (good k)
    exact a.trans (b.trans c)
  rcases le_total m n with hmn|hnm
  · exact (lo_mono.monotone hmn).trans (h n).le
  · exact (h m).le.trans (hi_anti.antitone hnm)

def gamma : ℝ := sSup (Set.range fun n => (pairs n).lo)

theorem lower (n : ℕ) : (pairs n).lo ≤ gamma :=
  le_csSup ⟨(pairs 0).hi, fun _ ⟨m,hm⟩ => hm ▸ lo_le_hi m 0⟩ ⟨n,rfl⟩

theorem upper (n : ℕ) : gamma ≤ (pairs n).hi :=
  csSup_le (Set.range_nonempty _) fun _ ⟨m,hm⟩ => hm ▸ lo_le_hi m n

theorem gamma_location : 1/9 < gamma ∧ gamma < 1/8 := by
  exact ⟨lt_of_lt_of_le (by norm_num [pairs,lo] : 1/9 < (pairs 0).lo) (lower 0),
    (upper 1).trans_lt (by norm_num [pairs,step,hi])⟩

theorem tendsto_lo : Tendsto (fun n => (pairs n).lo) atTop (nhds gamma) :=
  tendsto_atTop_ciSup lo_mono.monotone ⟨(pairs 0).hi, fun _ ⟨n,hn⟩ => hn ▸ lo_le_hi n 0⟩

theorem gap_eq (n : ℕ) :
    (pairs n).hi - (pairs n).lo = 1/(((pairs n).q:ℝ)*(pairs n).b) := by
  let s := pairs n
  have h : Good s := good n
  have hb : (s.b:ℝ) ≠ 0 := by exact_mod_cast h.den.ne'
  have hq : (s.q:ℝ) ≠ 0 := by exact_mod_cast (h.den.trans h.lt_den).ne'
  have hd : (s.a:ℝ)*s.q=s.p*s.b+1 := by exact_mod_cast h.det
  change s.hi - s.lo = 1/((s.q:ℝ)*s.b)
  unfold hi lo
  field_simp
  linarith only [hd]

theorem tendsto_gap : Tendsto (fun n => (pairs n).hi - (pairs n).lo) atTop (nhds 0) := by
  have bound (n : ℕ) : (pairs n).hi - (pairs n).lo ≤ 1/((pairs n).q:ℝ) := by
    rw [gap_eq]
    apply one_div_le_one_div_of_le (by exact_mod_cast ((good n).den.trans (good n).lt_den))
    exact le_mul_of_one_le_right (Nat.cast_nonneg _) (by exact_mod_cast (good n).den)
  exact squeeze_zero (fun n => sub_nonneg.mpr (lo_le_hi n n)) bound
    ((tendsto_const_div_atTop_nhds_zero_nat (1:ℝ)).comp strictQ.tendsto_atTop)

theorem tendsto_hi : Tendsto (fun n => (pairs n).hi) atTop (nhds gamma) := by
  simpa using tendsto_gap.add tendsto_lo

theorem approx (n : ℕ) : |gamma - (pairs n).lo| < 1/(8*((pairs n).q:ℝ)^3) := by
  rw [abs_of_nonneg (sub_nonneg.mpr (lower n))]
  exact (sub_le_sub_right (upper (n+1)) _).trans_lt (bounds (good n)).2.2.2

private theorem next_den {Q : ℕ} (hQ : 1 ≤ Q) :
    ∃ n, Q < (pairs n).q ∧ (pairs n).q ≤ 19*Q^2 := by
  have ex : ∃ n, Q < (pairs n).q := ⟨Q+1, by have := strictQ.id_le (Q+1); simp at this; omega⟩
  let n := Nat.find ex
  refine ⟨n, Nat.find_spec ex, ?_⟩
  match he : n with
  | 0 =>
    change 17 ≤ 19*Q^2
    nlinarith [Nat.mul_le_mul_left Q hQ]
  | i+1 =>
    have hx : ¬ Q < (pairs i).q := Nat.find_min ex (show i < n by omega)
    exact (q_growth i).trans (by gcongr; omega)

private theorem diophantine_bound {Q : ℕ} (hQ : 1 ≤ Q) (z : ℤ) :
    (1/38:ℝ) ≤ (Q : ℝ)^2 * |(Q:ℝ)*gamma-z| := by
  obtain ⟨n,hqQ,hgrowth⟩ := next_den hQ
  let s := pairs n
  have h : Good s := good n
  have hq : 0 < (s.q:ℝ) := by exact_mod_cast (h.den.trans h.lt_den)
  have hQ' : (1:ℝ) ≤ Q := by exact_mod_cast hQ
  have hlt : (Q:ℝ) < s.q := by exact_mod_cast hqQ
  have hgr : (s.q:ℝ) ≤ 19*(Q:ℝ)^2 := by exact_mod_cast hgrowth
  have ht : (Q:ℤ)*s.p - z*s.q ≠ 0 := by
    intro hz
    have hd : (s.q:ℤ) ∣ (Q:ℤ)*s.p := ⟨z, by linarith⟩
    have hd' : s.q ∣ Q*s.p := by exact_mod_cast hd
    have := h.coprime.symm.dvd_of_dvd_mul_right hd'
    exact (Nat.not_le.mpr hqQ) (Nat.le_of_dvd (by omega) this)
  have hsep : (1:ℝ) ≤ |(Q:ℝ)*s.p - z*s.q| := by
    have : 1 ≤ |(Q:ℤ)*s.p - z*s.q| := by have := abs_pos.mpr ht; omega
    exact_mod_cast this
  have err : |(Q:ℝ)*s.q*(gamma-s.lo)| ≤ 1/2 := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (Q:ℝ)*s.q)]
    calc
      _ ≤ (s.q:ℝ)*s.q*(1/(8*(s.q:ℝ)^3)) := by
        gcongr
        exact (approx n).le
      _ ≤ _ := by field_simp; nlinarith [show 1 ≤ (s.q:ℝ) by linarith, sq_nonneg ((s.q:ℝ)-1)]
  have he : (Q:ℝ)*s.p-z*s.q = (Q*gamma-z)*s.q - Q*s.q*(gamma-s.lo) := by
    unfold lo
    field_simp
    ring
  rw [he] at hsep
  have tr := abs_sub_le ((Q*gamma-z)*(s.q:ℝ)) 0 (Q*s.q*(gamma-s.lo))
  rw [sub_zero, zero_sub, abs_neg, abs_mul, abs_of_pos hq] at tr
  nlinarith [mul_le_mul_of_nonneg_left hgr (abs_nonneg ((Q:ℝ)*gamma-z))]

theorem gamma_type : HasFiniteDiophantineType 2 gamma := by
  constructor
  · intro ⟨r,hr⟩
    have h := diophantine_bound (Q := r.den) r.den_pos r.num
    rw [← hr, Rat.cast_def] at h
    have hden : (r.den:ℝ) ≠ 0 := by exact_mod_cast r.den_ne_zero
    field_simp [hden] at h
    norm_num at h
  · exact ⟨1/38, by norm_num, fun Q hQ => diophantine_bound hQ _⟩

end Convergents
end WooleyBeatty
