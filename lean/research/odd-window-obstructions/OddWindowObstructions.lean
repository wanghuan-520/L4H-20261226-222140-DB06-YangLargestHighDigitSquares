import Target
import Mathlib

namespace YangOddTail

private theorem digit_below_mod {x k i : ℕ} (hik : i < k) :
    ((x%10^k)/10^i)%10 = (x/10^i)%10 := by
  have hd := Nat.pow_dvd_pow (10:ℕ) (show i+1 ≤ k from hik)
  rw [pow_succ] at hd
  rw [← Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ hd, Nat.mod_mul_right_div_self]

private theorem digit_add_block {x h k i : ℕ} (hik : i < k) :
    ((x + h*10^k)/10^i)%10 = (x/10^i)%10 := by
  rw [← digit_below_mod hik, Nat.add_mul_mod_self_right, digit_below_mod hik]

private theorem square_residue {a x M : ℕ} (hx : x+a = 10*M) :
    a^2 % M = x^2 % M := by
  have h : a^2 + (20*x)*M = x^2 + (100*M)*M := by
    calc
      a^2 + (20*x)*M = a^2 + (2*x)*(10*M) := by ring
      _ = a^2 + (2*x)*(x+a) := by rw [hx]
      _ = x^2 + (x+a)^2 := by ring
      _ = x^2 + (100*M)*M := by rw [hx]; ring
  have hm := congrArg (fun z => z%M) h
  simpa only [Nat.add_mul_mod_self_right] using hm

/-- The natural number written with exactly k copies of the digit 1. -/
def ones : ℕ → ℕ
  | 0 => 0
  | k+1 => 10*ones k+1

lemma radix (k : ℕ) : 10^k = 9*ones k+1 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ, ih, ones]; ring

lemma digit_repeated (d k i : ℕ) (hd : d < 10) (hi : i < k) :
    ((d*ones k)/10^i)%10 = d := by
  induction k generalizing i with
  | zero => omega
  | succ k ih =>
    rw [ones, show d*(10*ones k+1) = d+(d*ones k)*10 by ring]
    cases i with
    | zero =>
      rw [pow_zero, Nat.div_one, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hd]
    | succ i =>
      rw [pow_succ', ← Nat.div_div_eq_div_mul,
          Nat.add_mul_div_right _ _ (by decide : 0 < 10), Nat.div_eq_of_lt hd, zero_add]
      exact ih i (by omega)

lemma digit_concat (d k z i : ℕ) (hz : z < 1000) (hd : d < 10)
    (h₀ : 3 ≤ i) (hi : i < k+3) : ((z+(d*ones k)*1000)/10^i)%10 = d := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h₀
  rw [pow_add, ← Nat.div_div_eq_div_mul, show (10:ℕ)^3 = 1000 by decide,
    Nat.add_mul_div_right _ _ (by decide : 0 < 1000), Nat.div_eq_of_lt hz, zero_add]
  exact digit_repeated d k j hd (by omega)

-- The established seven-block restriction gives these two groups.
def groupA : List ℕ := [26,36,37,226,229]
def groupB : List ℕ := [257,259]

theorem finiteTailA {m : ℕ} (hm : m ∈ groupA) (k : ℕ) :
    let a := 6000*ones k+667
    a < 10^(k+3) ∧ (∀ i < k+3, 6 ≤ (a^2/10^i)%10) ∧
      ∀ i < k+3, ((20*a-m-1)/10^i)%10 ≤ 3 := by
  dsimp only
  let a := 6000*ones k+667
  let R := 10^(k+3)
  have hR : R = 9000*ones k+1000 := by dsimp [R]; rw [pow_add, radix k]; ring
  have hm' : m ≤ 229 := by simp [groupA] at hm; omega
  have hs : a^2 = (889+(8*ones k)*1000)+(4000*ones k+444)*10^(k+3) := by
    change _ = _ + _ * R
    rw [hR]
    dsimp [a]
    ring
  have hc : 20*a-m-1 = ((339-m)+(3*ones k)*1000)+13*10^(k+3) := by
    change _ = _ + _ * R
    rw [hR]
    dsimp [a]
    omega
  refine ⟨by exact (show 6000*ones k+667 < R by omega), ?_, ?_⟩
  · intro i hi
    rw [hs, digit_add_block hi]
    by_cases h : 3 ≤ i
    · rw [digit_concat 8 k 889 i (by decide) (by decide) h hi]
      decide
    · have hlt : i < 3 := by omega
      rw [show 1000 = (10:ℕ)^3 by decide, digit_add_block hlt]
      have he : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      rcases he with rfl | rfl | rfl <;> decide
  · intro i hi
    rw [hc, digit_add_block hi]
    by_cases h : 3 ≤ i
    · rw [digit_concat 3 k (339-m) i (by omega) (by decide) h hi]
    · have hlt : i < 3 := by omega
      rw [show 1000 = (10:ℕ)^3 by decide, digit_add_block hlt]
      have he : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      simp only [groupA, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl <;>
        rcases he with rfl | rfl | rfl <;> decide

theorem finiteTailB {m : ℕ} (hm : m ∈ groupB) (k : ℕ) :
    let a := 6000*ones k+664
    a < 10^(k+3) ∧ (∀ i < k+3, 6 ≤ (a^2/10^i)%10) ∧
      ∀ i < k+3, ((20*a-m-1)/10^i)%10 ≤ 3 := by
  dsimp only
  let a := 6000*ones k+664
  let R := 10^(k+3)
  have hR : R = 9000*ones k+1000 := by dsimp [R]; rw [pow_add, radix k]; ring
  have hm' : m ≤ 259 := by simp [groupB] at hm; omega
  have hs : a^2 = (896+(8*ones k)*1000)+(4000*ones k+440)*10^(k+3) := by
    change _ = _ + _ * R
    rw [hR]
    dsimp [a]
    ring
  have hc : 20*a-m-1 = ((279-m)+(3*ones k)*1000)+13*10^(k+3) := by
    change _ = _ + _ * R
    rw [hR]
    dsimp [a]
    omega
  refine ⟨by exact (show 6000*ones k+664 < R by omega), ?_, ?_⟩
  · intro i hi
    rw [hs, digit_add_block hi]
    by_cases h : 3 ≤ i
    · rw [digit_concat 8 k 896 i (by decide) (by decide) h hi]
      decide
    · have hlt : i < 3 := by omega
      rw [show 1000 = (10:ℕ)^3 by decide, digit_add_block hlt]
      have he : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      rcases he with rfl | rfl | rfl <;> decide
  · intro i hi
    rw [hc, digit_add_block hi]
    by_cases h : 3 ≤ i
    · rw [digit_concat 3 k (279-m) i (by omega) (by decide) h hi]
    · have hlt : i < 3 := by omega
      rw [show 1000 = (10:ℕ)^3 by decide, digit_add_block hlt]
      have he : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      simp only [groupB, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl <;> rcases he with rfl | rfl | rfl <;> decide

theorem tailLift (k z : ℕ) (hz : z < 1000) :
    (6000*ones (k+1)+z) % 10^(k+3) = 6000*ones k+z := by
  have hR : 10^(k+3) = 9000*ones k+1000 := by rw [pow_add, radix k]; ring
  have hlt : 6000*ones k+z < 10^(k+3) := by omega
  rw [show 6000*ones (k+1)+z = (6000*ones k+z)+6*10^(k+3) by rw [ones, hR]; ring,
    Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]

#print axioms tailLift

#print axioms finiteTailA
#print axioms finiteTailB

def jointQ : ℕ := 516505555505155015655
def jointTop : ℕ := 26677798886768876869970
def jointHigh : ℕ := 10330111110103100313113

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
/-- The specified family passes every high-complement digit, the first twenty
low-block digits and the last k+3 low-block digits. Its next low-block digit
from the top is zero. Here n=k+23 and t=10^n. -/
theorem jointFamily (k : ℕ) :
    let R := 10^(k+3)
    let t := 10^(k+23)
    let a := jointQ*R + (6000*ones k+667)
    let B := 20*a-26-1
    let J := 2*(k+23)-21
    0 < a ∧ a < 6*t ∧ a^2/t^2 = 26 ∧
    (∀ i, (B/10^i)%10 ≤ 3) ∧
    (∀ i < k+3, 6 ≤ (a^2/10^i)%10) ∧
    (∀ j < 20, 6 ≤ (a^2/10^(J+1+j))%10) ∧
    (a^2/10^J)%10 = 0 := by
  dsimp only
  let R := 10^(k+3)
  let t := 10^(k+23)
  let a₀ := 6000*ones k+667
  let a := jointQ*R + a₀
  let B := 20*a-26-1
  let J := 2*(k+23)-21
  change 0 < a ∧ a < 6*t ∧ a^2/t^2 = 26 ∧
    (∀ i, (B/10^i)%10 ≤ 3) ∧
    (∀ i < k+3, 6 ≤ (a^2/10^i)%10) ∧
    (∀ j < 20, 6 ≤ (a^2/10^(J+1+j))%10) ∧
    (a^2/10^J)%10 = 0
  have hR : R = 9000*ones k+1000 := by dsimp [R]; rw [pow_add, radix k]; ring
  have ht : t = 10^20*R := by
    change (10:ℕ)^(k+23) = 10^20*10^(k+3)
    rw [← pow_add]
    apply congrArg (fun j : ℕ => (10:ℕ)^j)
    omega
  have hJ : 10^J = 10^19*R^2 := by
    change (10:ℕ)^(2*(k+23)-21) = 10^19*(10^(k+3))^2
    rw [← pow_mul, ← pow_add]
    apply congrArg (fun j : ℕ => (10:ℕ)^j)
    omega
  have hJt : t^2 = 10^J*10^21 := by
    change ((10:ℕ)^(k+23))^2 = 10^(2*(k+23)-21)*10^21
    rw [← pow_mul, ← pow_add]
    apply congrArg (fun j : ℕ => (10:ℕ)^j)
    omega
  have hpos : 0 < a := by dsimp [a,a₀]; omega
  have hbound : a < 6*t := by
    rw [ht, hR]
    dsimp [a,a₀,jointQ]
    rw [hR]
    omega
  have htop : a^2/10^J = jointTop := by
    apply Nat.div_eq_of_lt_le
    · rw [hJ, hR]
      dsimp [a,a₀,jointQ,jointTop]
      rw [hR]
      nlinarith only [Nat.zero_le (ones k), Nat.zero_le ((ones k)^2)]
    · rw [hJ, hR]
      dsimp [a,a₀,jointQ,jointTop]
      rw [hR]
      nlinarith only [Nat.zero_le (ones k), Nat.zero_le ((ones k)^2)]
  have hB : B = (313+(3*ones k)*1000)+jointHigh*R := by
    unfold B a a₀ jointQ jointHigh
    rw [hR]
    omega
  have hBsmall : 313+(3*ones k)*1000 < R := by omega
  have hs : a^2 = a₀^2+(jointQ^2*R+2*jointQ*a₀)*10^(k+3) := by
    change _ = _ + _ * R
    dsimp only [a]
    ring
  have ⟨_,htail,hbTail⟩ := finiteTailA (m := 26) (by decide) k
  refine ⟨hpos,hbound,?_,?_,?_,?_,?_⟩
  · rw [hJt, ← Nat.div_div_eq_div_mul, htop]
    decide
  · intro i
    by_cases hi : i < k+3
    · rw [hB]
      change (((313+(3*ones k)*1000)+jointHigh*10^(k+3))/10^i)%10 ≤ 3
      rw [digit_add_block hi]
      have e : 20*a₀-26-1 = (313+(3*ones k)*1000)+13*10^(k+3) := by
        change _ = _ + _ * R
        rw [hR]
        change 20*(6000*ones k+667)-26-1 =
          313+3*ones k*1000+13*(9000*ones k+1000)
        omega
      have h := hbTail i hi
      change ((20*a₀-26-1)/10^i)%10 ≤ 3 at h
      rw [e, digit_add_block hi] at h
      exact h
    · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (by omega : k+3 ≤ i)
      have e : B / 10^(k+3) = jointHigh := by
        change B / R = jointHigh
        rw [hB, Nat.add_mul_div_right _ _ (by dsimp [R]; positivity),
          Nat.div_eq_of_lt hBsmall, zero_add]
      rw [pow_add, ← Nat.div_div_eq_div_mul, e]
      by_cases hj : j < 23
      · interval_cases j <;> decide
      · have bound : jointHigh < 10^j :=
          lt_of_lt_of_le (by decide : jointHigh < 10^23)
            (Nat.pow_le_pow_right (by decide) (by omega))
        simp [Nat.div_eq_of_lt bound]
  · intro i hi
    rw [hs, digit_add_block hi]
    exact htail _ hi
  · intro j hj
    rw [show J+1+j = J+(1+j) by omega, pow_add, ← Nat.div_div_eq_div_mul, htop]
    interval_cases j <;> decide
  · rw [htop]
    decide

#print axioms jointFamily

/-- The offset family exceeds the proposed root and has the requested length.
The zero in the twenty-first digit of the low square block excludes it. -/
theorem jointCandidate (k : ℕ) :
    let n := k+23
    let R := 10^(k+3)
    let t := 10^n
    let a := jointQ*R + (6000*ones k+667)
    let x := 10*t^2-a
    let J := 2*n-21
    10*yangEven n+6 < x ∧ 10^(2*n) ≤ x ∧ x < 10^(2*n+1) ∧
      10^J ≤ x^2 ∧ (x^2/10^J)%10 = 0 ∧ ¬ yangAdmissible (2*n+1) x := by
  dsimp only
  let n := k+23
  let t := 10^n
  let a := jointQ*10^(k+3) + (6000*ones k+667)
  let x := 10*t^2-a
  let J := 2*n-21
  change 10*yangEven n+6 < x ∧ 10^(2*n) ≤ x ∧ x < 10^(2*n+1) ∧
    10^J ≤ x^2 ∧ (x^2/10^J)%10 = 0 ∧ ¬ yangAdmissible (2*n+1) x
  obtain ⟨ha0, ha, _, _, _, _, hzero⟩ := jointFamily k
  change 0 < a at ha0
  change a < 6*t at ha
  change (a^2/10^J)%10 = 0 at hzero
  have ht : 10 ≤ t := Nat.pow_le_pow_right (i := 1) (j := n) (by decide : 0 < (10:ℕ)) (by omega)
  have ht2 : t^2 = 10^(2*n) := by dsimp only [t]; rw [← pow_mul, Nat.mul_comm]
  have hfull : 10^(2*n+1) = 10*t^2 := by rw [pow_succ, ← ht2, Nat.mul_comm]
  have hbig : 6*t ≤ t^2 := by
    rw [sq]
    exact Nat.mul_le_mul_right t (by omega)
  have h1 : t^2 ≤ 10*t^2-a := by omega
  have hx : x+a = 10*t^2 := by
    change 10*t^2-a+a = 10*t^2
    omega
  have hxlo : 10^(2*n) ≤ x := ht2 ▸ h1
  have hxhi : x < 10^(2*n+1) := by omega
  let q := (5*t+1)/3
  have hq := Nat.mod_add_div (5*t+1) 3
  have hmod := Nat.mod_lt (5*t+1) (by decide : 0 < 3)
  have hq' : 5*t-1 ≤ 3*q ∧ 3*q ≤ 5*t+1 := by
    change (5*t+1)%3 + 3*q = 5*t+1 at hq
    omega
  have hEven : yangEven n = t^2-q := by
    unfold yangEven
    have hE : 100^n = t^2 := by
      dsimp only [t]
      rw [← pow_mul, Nat.mul_comm, pow_mul]
      rfl
    rw [hE]
  have hxC : 10*yangEven n+6 < x := by
    rw [hEven]
    have hqle : q ≤ t^2 := by omega
    have hdiff := Nat.sub_add_cancel hqle
    omega
  have hJ : J < 2*n := by dsimp only [J,n]; omega
  have hpow : 10^J ≤ x^2 := by
    apply (Nat.pow_le_pow_right (by decide : 0 < (10:ℕ)) hJ.le).trans
    rw [← ht2]
    exact h1.trans (by nlinarith : x ≤ x^2)
  have hDigit : (x^2/10^J)%10 = 0 := by
    have hm := square_residue hx
    rw [ht2] at hm
    rw [← digit_below_mod hJ, ← hm, digit_below_mod hJ]
    exact hzero
  refine ⟨hxC, hxlo, hxhi, hpow, hDigit, ?_⟩
  intro had
  have hD := had.2.2 J hpow
  omega

#print axioms jointCandidate

end YangOddTail
