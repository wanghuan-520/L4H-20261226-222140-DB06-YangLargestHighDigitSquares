import Target
import Mathlib

namespace YangOddZero

theorem digit_below_mod {x k i : ℕ} (hik : i < k) :
    ((x%10^k)/10^i)%10 = (x/10^i)%10 := by
  have hd := Nat.pow_dvd_pow (10:ℕ) (show i+1 ≤ k from hik)
  rw [pow_succ] at hd
  rw [← Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ hd, Nat.mod_mul_right_div_self]

theorem digit_add_block {x h k i : ℕ} (hik : i < k) :
    ((x + h*10^k)/10^i)%10 = (x/10^i)%10 := by
  rw [← digit_below_mod hik, Nat.add_mul_mod_self_right, digit_below_mod hik]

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

lemma digit_concat (d k z i : ℕ) (hz : z < 100) (hd : d < 10)
    (h₀ : 2 ≤ i) (hi : i < k+2) : ((z+(d*ones k)*100)/10^i)%10 = d := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h₀
  rw [pow_add, ← Nat.div_div_eq_div_mul, show (10:ℕ)^2 = 100 by decide,
    Nat.add_mul_div_right _ _ (by decide : 0 < 100), Nat.div_eq_of_lt hz, zero_add]
  exact digit_repeated d k j hd (by omega)

theorem square_split {t a x : ℕ} (ha : a < 17*t)
    (hx : x + a = 10*t^2) (htlarge : 4 ≤ t) :
    x^2 = (100*t^2-20*a+a^2/(t^2))*t^2 + a^2%(t^2) := by
  have hg : 20*a ≤ 100*t^2 := by
    nlinarith [Nat.mul_le_mul_left t htlarge]
  have h := Nat.div_add_mod (a^2) (t^2)
  rw [Nat.add_mul, Nat.sub_mul]
  have hf : 20*a*t^2 ≤ 100*t^2*(t^2) := Nat.mul_le_mul_right _ hg
  have he : (x : ℤ)^2 + 20*(a : ℤ)*t^2 = 100*(t : ℤ)^2*t^2+(a : ℤ)^2 := by
    have hx' : (x : ℤ) + a = 10*(t : ℤ)^2 := by exact_mod_cast hx
    nlinarith [congrArg (fun z : ℤ => z*(x+a+10*t^2)) hx']
  have he' : x^2 + 20*a*t^2 = 100*t^2*t^2+a^2 := by exact_mod_cast he
  have hm : a^2/(t^2)*t^2 + a^2%(t^2) = a^2 := by simpa [Nat.mul_comm] using h
  omega

private theorem add_div_rem (x y k : ℕ) (hk : 0 < k) (he : x+y+1 = 10^k) :
    x%10+y%10 = 9 ∧ x/10+y/10+1 = 10^(k-1) := by
  have hx := Nat.mod_add_div x 10
  have hy := Nat.mod_add_div y 10
  have hlx := Nat.mod_lt x (by decide : 0 < 10)
  have hly := Nat.mod_lt y (by decide : 0 < 10)
  have hp : 10^k = 10*10^(k-1) := by
    conv_lhs => rw [show k = (k-1)+1 by omega, pow_succ, Nat.mul_comm]
  rw [hp] at he
  omega

theorem nine_complement {x y k i : ℕ} (hi : i < k) (he : x+y+1 = 10^k) :
    (x/10^i)%10 + (y/10^i)%10 = 9 := by
  induction i generalizing x y k with
  | zero => simpa using (add_div_rem x y k (by omega) he).1
  | succ i ih =>
    have hc := (add_div_rem x y k (by omega) he).2
    have hd := ih (x:=x/10) (y:=y/10) (k:=k-1) (by omega) hc
    rwa [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, mul_comm 10, ← pow_succ] at hd

def lower (b : Bool) : ℚ := if b then 78/1000 else 68/1000
def upper (b : Bool) : ℚ := if b then 468/1000 else 467/1000
def slopeMin (b : Bool) : ℚ := if b then 615/1000 else 605/1000
def slopeMax (b : Bool) : ℚ := if b then 617/1000 else 607/1000
def start (b : Bool) : ℕ := if b then 123 else 121
def top (b : Bool) : ℕ := if b then 38 else 37

/-- The order is that of the interval shifts, from smallest to largest. -/
def pairs : List (ℕ × ℕ) :=
  [(1,0),(0,1),(2,0),(1,1),(3,0),(0,2),(2,1),
   (1,2),(3,1),(0,3),(2,2),(1,3),(3,2),(2,3)]

private def lastShift (a : ℚ) : List ℚ → ℚ
  | [] => a
  | b :: bs => lastShift b bs

private lemma chain_covers {l h y : ℚ} (a : ℚ) (as : List ℚ)
    (chain : (a :: as).IsChain fun x z => z+l ≤ x+h)
    (lo : a+l ≤ y) (hi : y ≤ lastShift a as+h) :
    ∃ x ∈ a :: as, x+l ≤ y ∧ y ≤ x+h := by
  induction as generalizing a with
  | nil => exact ⟨a, by simp, lo, by simpa [lastShift] using hi⟩
  | cons b bs ih =>
    rcases le_or_gt y (a+h) with hya | hya
    · exact ⟨a, by simp, lo, hya⟩
    · obtain ⟨hab, hbs⟩ := List.isChain_cons_cons.mp chain
      have hlo : b+l ≤ y := hab.trans hya.le
      obtain ⟨x, hx, hx1, hx2⟩ := ih b hbs hlo hi
      exact ⟨x, List.mem_cons_of_mem _ hx, hx1, hx2⟩

/-- Every admissible error value admits a pair of next digits. -/
theorem cover (b : Bool) (A : ℕ → ℚ) (c : ℚ) (hzero : A 0 = 0)
    (hgap : ∀ j < 3, slopeMin b ≤ A (j+1)-A j ∧ A (j+1)-A j ≤ slopeMax b)
    (hc1 : lower b ≤ c) (hc2 : c ≤ upper b) :
    ∃ d e : ℕ, (d,e) ∈ pairs ∧ lower b ≤ 10*c-A d-e ∧ 10*c-A d-e ≤ upper b := by
  obtain ⟨h1l,h1u⟩ := hgap 0 (by decide)
  obtain ⟨h2l,h2u⟩ := hgap 1 (by decide)
  obtain ⟨h3l,h3u⟩ := hgap 2 (by decide)
  let s := pairs.map (fun (d,e) => A d+(e:ℚ))
  have hs : s = [A 1+0, A 0+1, A 2+0, A 1+1, A 3+0, A 0+2, A 2+1,
      A 1+2, A 3+1, A 0+3, A 2+2, A 1+3, A 3+2, A 2+3] := rfl
  have hsC : s.IsChain (fun x z => z+lower b ≤ x+upper b) := by
    cases b <;>
      rw [hs] <;>
      simp only [List.isChain_cons_cons, List.IsChain.singleton, and_true] <;>
      norm_num [lower,upper,slopeMin,slopeMax] at * <;>
      repeat' first | apply And.intro | linarith
  have hs1 : (A 1+0)+lower b ≤ 10*c := by
    cases b <;> norm_num [lower,slopeMax] at * <;> linarith
  have hs2 : 10*c ≤ lastShift (A 1+0) [A 0+1, A 2+0, A 1+1, A 3+0, A 0+2, A 2+1,
      A 1+2, A 3+1, A 0+3, A 2+2, A 1+3, A 3+2, A 2+3]+upper b := by
    simp only [lastShift]
    cases b <;> norm_num [upper,slopeMin] at * <;> linarith
  rw [hs] at hsC
  obtain ⟨v,hv,hv1,hv2⟩ := chain_covers (A 1+0)
    [A 0+1, A 2+0, A 1+1, A 3+0, A 0+2, A 2+1, A 1+2, A 3+1, A 0+3,
     A 2+2, A 1+3, A 3+2, A 2+3] hsC hs1 hs2
  rw [← hs] at hv
  obtain ⟨⟨d,e⟩,hde,rfl⟩ := List.mem_map.mp hv
  exact ⟨d,e,hde,by linarith,by linarith⟩


def residual (M r p z : ℕ) : ℚ :=
  (M:ℚ)*(r:ℚ)-(p:ℚ)^2/(400*(r:ℚ))-(z:ℚ)

def shift (r p d : ℕ) : ℚ :=
  (20*(p:ℚ)*(d:ℚ)+(d:ℚ)^2)/(4000*(r:ℚ))

private lemma shift_gaps (b : Bool) {r p : ℕ} (hr : 0 < r) (hp : start b*r ≤ p)
    (hb : 3*p+1 ≤ (3*start b+1)*r) (d : ℕ) (hd : d < 3) :
    slopeMin b ≤ shift r p (d+1)-shift r p d ∧
      shift r p (d+1)-shift r p d ≤ slopeMax b := by
  have hrq : (0:ℚ) < (r:ℚ) := by exact_mod_cast hr
  have hn : (1:ℚ) ≤ (r:ℚ) := by exact_mod_cast (show 1 ≤ r by omega)
  have hpq : (start b:ℚ)*(r:ℚ) ≤ (p:ℚ) := by exact_mod_cast hp
  have hbq : 3*(p:ℚ)+1 ≤ (3*(start b:ℚ)+1)*(r:ℚ) := by exact_mod_cast hb
  have hdq : (d:ℚ) ≤ 2 := by exact_mod_cast (show d ≤ 2 by omega)
  have hdx : (0:ℚ) ≤ (d:ℚ) := by positivity
  have he : shift r p (d+1)-shift r p d = (20*(p:ℚ)+2*(d:ℚ)+1)/(4000*(r:ℚ)) := by
    simp only [shift, Nat.cast_add, Nat.cast_one]
    ring
  rw [he]
  constructor
  · apply (le_div_iff₀ (by positivity)).mpr
    cases b <;> norm_num [start,slopeMin] at hpq ⊢ <;> linarith
  · apply (div_le_iff₀ (by positivity)).mpr
    cases b <;> norm_num [start,slopeMax] at hbq ⊢ <;> linarith

private lemma residual_append {M r p z : ℕ} (hr : 0 < r) (d e : ℕ) :
    residual M (10*r) (10*p+d) (10*z+e) = 10*residual M r p z-shift r p d-e := by
  have hrq : (r:ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt hr)
  push_cast [residual, shift]
  field_simp
  ring

def onlySmallDigits (x : ℕ) : Prop :=
  ∀ i : ℕ, (x/10^i)%10 ≤ 3

lemma onlySmallDigits_append {x d : ℕ} (hx : onlySmallDigits x) (hd : d ≤ 3) :
    onlySmallDigits (10*x+d) := by
  intro i
  cases i with
  | zero =>
    rw [pow_zero, Nat.div_one, add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    exact hd
  | succ i =>
    rw [pow_succ', ← Nat.div_div_eq_div_mul, add_comm, Nat.add_mul_div_left _ _ (by decide),
      Nat.div_eq_of_lt (by omega : d < 10), zero_add]
    exact hx i

private lemma mem_pairs {d e : ℕ} (hp : (d,e) ∈ pairs) : d ≤ 3 ∧ e ≤ 3 ∧ (0 < d ∨ 0 < e) := by
  simp only [pairs, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hp
  omega

private theorem seed_digits (b : Bool) : onlySmallDigits (start b) := by
  intro i
  by_cases hi : i < 3
  · cases b <;> interval_cases i <;> decide
  · have hb : start b < (10:ℕ)^i := lt_of_lt_of_le (by cases b <;> decide)
      (Nat.pow_le_pow_right (n:=10) (i:=3) (by decide) (by omega))
    simp [Nat.div_eq_of_lt hb]

theorem prefix_exists (b : Bool) (k : ℕ) :
    ∃ p z : ℕ, onlySmallDigits p ∧ onlySmallDigits z ∧ z < 10^k ∧
      start b*10^k ≤ p ∧ 3*p+1 ≤ (3*start b+1)*10^k ∧
      lower b ≤ residual (top b) (10^k) p z ∧ residual (top b) (10^k) p z ≤ upper b := by
  induction k with
  | zero =>
    refine ⟨start b, 0, seed_digits b, ?_, by decide, by simp, by simp, ?_, ?_⟩
    · intro i
      simp
    · cases b <;> norm_num [start,top,lower,residual]
    · cases b <;> norm_num [start,top,upper,residual]
  | succ k ih =>
    obtain ⟨p,z,hp,hz,hzr,hpl,hpu,hcl,hcu⟩ := ih
    have hr : 0 < (10:ℕ)^k := by positivity
    obtain ⟨d,e,hpair,hl,hu⟩ := cover b (shift (10^k) p) (residual (top b) (10^k) p z)
      (by simp [shift]) (fun j hj => shift_gaps b hr hpl hpu j hj) hcl hcu
    obtain ⟨hd,he,_⟩ := mem_pairs hpair
    refine ⟨10*p+d,10*z+e,onlySmallDigits_append hp hd,onlySmallDigits_append hz he,
      ?_, ?_, ?_, ?_, ?_⟩
    · rw [pow_succ']; omega
    · rw [pow_succ']; cases b <;> simp [start] at * <;> omega
    · rw [pow_succ']; cases b <;> simp [start] at * <;> omega
    · rw [pow_succ', residual_append hr]; exact hl
    · rw [pow_succ', residual_append hr]; exact hu

/-- Four unit intervals cover all possible choices of a final digit. -/
private lemma terminal_digit {x : ℚ} (hx : 0 < x) (hb : x ≤ 4) :
    ∃ e : ℕ, e ≤ 3 ∧ 0 < x-e ∧ x-e ≤ 1 := by
  by_cases h1 : x ≤ 1
  · exact ⟨0,by decide,by simpa,by simpa⟩
  by_cases h2 : x ≤ 2
  · exact ⟨1,by decide,by norm_num; linarith,by norm_num; linarith⟩
  by_cases h3 : x ≤ 3
  · exact ⟨2,by decide,by norm_num; linarith,by norm_num; linarith⟩
  · exact ⟨3,by decide,by norm_num; linarith,by norm_num; linarith⟩

def terminalShift (r p : ℕ) (v : ℚ) : ℚ :=
  (20*(p:ℚ)*v+v^2)/(4000*(r:ℚ))

private lemma terminalShift_bounds (b : Bool) {r p : ℕ} {v : ℚ}
    (hr : 0 < r) (hp : start b*r ≤ p) (hb : 3*p+1 ≤ (3*start b+1)*r)
    (hv : 0 ≤ v) (hv' : v ≤ 17/5) :
    (start b:ℚ)*v/200 ≤ terminalShift r p v ∧
      terminalShift r p v ≤ (3*(start b:ℚ)+1)*v/600 := by
  have hrp : 0 < (r:ℚ) := by exact_mod_cast hr
  have hpq : (start b:ℚ)*(r:ℚ) ≤ (p:ℚ) := by exact_mod_cast hp
  have hbq : 3*(p:ℚ)+1 ≤ (3*(start b:ℚ)+1)*(r:ℚ) := by exact_mod_cast hb
  unfold terminalShift
  constructor
  · apply (le_div_iff₀ (by positivity)).mpr
    nlinarith only [mul_le_mul_of_nonneg_right hpq hv, sq_nonneg v]
  · apply (div_le_iff₀ (by positivity)).mpr
    nlinarith only [mul_le_mul_of_nonneg_right hbq hv, mul_le_mul_of_nonneg_right hv' hv]

lemma terminal_choice (b : Bool) {r p : ℕ} {v₁ v₂ c : ℚ}
    (hr : 0 < r) (hp : start b*r ≤ p) (hb : 3*p+1 ≤ (3*start b+1)*r)
    (hc : lower b ≤ c) (hcu : c ≤ upper b)
    (h₁ : (if b then (126:ℚ)/100 else 1/3) ≤ v₁)
    (h₁' : v₁ ≤ (if b then (126:ℚ)/100 else 334/1000))
    (h₂ : (if b then (334:ℚ)/100 else 10/3) ≤ v₂)
    (h₂' : v₂ ≤ 334/100) :
    ∃ e : ℕ, e ≤ 3 ∧
      ((0 < 10*c-terminalShift r p v₁-e ∧ 10*c-terminalShift r p v₁-e ≤ 1) ∨
       (0 < 10*c-terminalShift r p v₂-e ∧ 10*c-terminalShift r p v₂-e ≤ 1)) := by
  have hv1 : 0 ≤ v₁ := by cases b <;> norm_num at h₁ <;> linarith
  have hv1' : v₁ ≤ 17/5 := by cases b <;> norm_num at h₁' <;> linarith
  have hv2 : 0 ≤ v₂ := by cases b <;> norm_num at h₂ <;> linarith
  have hv2' : v₂ ≤ 17/5 := by linarith
  have ⟨hA,hA'⟩ := terminalShift_bounds b hr hp hb hv1 hv1'
  have ⟨hB,hB'⟩ := terminalShift_bounds b hr hp hb hv2 hv2'
  have hlo : terminalShift r p v₁ < 10*c := by
    cases b <;> norm_num [start,lower] at * <;> linarith
  have hhi : 10*c ≤ terminalShift r p v₂+4 := by
    cases b <;> norm_num [start,upper] at * <;> linarith
  have hjoin : terminalShift r p v₂ < terminalShift r p v₁+4 := by
    cases b <;> norm_num [start] at * <;> linarith
  by_cases h : 10*c ≤ terminalShift r p v₁+4
  · obtain ⟨e,he,hl,hu⟩ := terminal_digit (by linarith : 0 < 10*c-terminalShift r p v₁)
      (by linarith : 10*c-terminalShift r p v₁ ≤ 4)
    exact ⟨e,he,Or.inl ⟨hl,hu⟩⟩
  · obtain ⟨e,he,hl,hu⟩ := terminal_digit (by linarith : 0 < 10*c-terminalShift r p v₂)
      (by linarith : 10*c-terminalShift r p v₂ ≤ 4)
    exact ⟨e,he,Or.inr ⟨hl,hu⟩⟩

def base (b : Bool) : ℕ := if b then 37 else 36

def tailOK (L q m : ℕ) : Prop :=
  0 < q ∧ 20*q ≥ m+1 ∧
  onlySmallDigits (20*q-m-1) ∧ ∀ i < L, 6 ≤ (q^2/10^i)%10

private lemma small3 {x : ℕ} (hx : x < 1000)
    (d0 : x%10 ≤ 3) (d1 : (x/10)%10 ≤ 3) (d2 : (x/100)%10 ≤ 3) :
    onlySmallDigits x := by
  intro i
  by_cases hi : i < 3
  · interval_cases i
    · simpa using d0
    · exact d1
    · exact d2
  · have hpow : 1000 ≤ (10:ℕ)^i := Nat.pow_le_pow_right (n:=10) (i:=3) (by decide) (by omega)
    simp [Nat.div_eq_of_lt (hx.trans_le hpow)]

lemma threeShort (q : ℕ) (hq : q = 63 ∨ q = 167) : tailOK 3 q 37 := by
  rcases hq with rfl | rfl <;>
    refine ⟨by decide,by decide,?_,?_⟩
  · have h : 20*63-37-1 = 10*122+2 := by decide
    rw [h]
    exact onlySmallDigits_append (small3 (by decide) (by decide) (by decide) (by decide)) (by decide)
  · intro i hi; interval_cases i <;> decide
  · have h : 20*167-37-1 = 10*330+2 := by decide
    rw [h]
    exact onlySmallDigits_append (small3 (by decide) (by decide) (by decide) (by decide)) (by decide)
  · intro i hi; interval_cases i <;> decide

lemma longPair (u : ℕ) :
    let R := 10^(u+4)
    let q := 1500*ones u+167
    let Q := 15000*ones u+1667
    1/3 ≤ 20*(q:ℚ)/((10:ℚ)^(u+4)) ∧ 20*(q:ℚ)/(R:ℚ) ≤ 334/1000 ∧
    10/3 ≤ 20*(Q:ℚ)/((10:ℚ)^(u+4)) ∧ 20*(Q:ℚ)/(R:ℚ) ≤ 334/100 ∧
    tailOK (u+4) q 36 ∧ tailOK (u+4) Q 36 := by
  dsimp only
  let R := 10^(u+4)
  let q := 1500*ones u+167
  let Q := 15000*ones u+1667
  have hr : R = 90000*ones u+10000 := by dsimp [R]; rw [pow_add,radix u]; ring
  have hq : 60*q = R+20 := by rw [hr]; dsimp [q]; ring
  have hQ : 6*Q = R+2 := by rw [hr]; dsimp [Q]; ring
  have hrq : 10000 ≤ (R:ℚ) := by exact_mod_cast (show 10000 ≤ R by omega)
  have hq1 : 60*(q:ℚ) = (R:ℚ)+20 := by exact_mod_cast hq
  have hQ1 : 6*(Q:ℚ) = (R:ℚ)+2 := by exact_mod_cast hQ
  have hrp : 0 < (R:ℚ) := by linarith
  have Rcast : (R:ℚ) = (10:ℚ)^(u+4) := by dsimp [R]; push_cast; rfl
  rw [← Rcast]
  rw [le_div_iff₀ hrp,div_le_iff₀ hrp,le_div_iff₀ hrp,div_le_iff₀ hrp]
  refine ⟨by linarith,by linarith,by linarith,by linarith,?_,?_⟩
  · refine ⟨by omega, by omega, ?_, ?_⟩
    · have hB : 20*q-36-1 = 3303+3*ones u*10000 := by
        dsimp [q]; omega
      intro i
      rw [hB]
      by_cases hi : i < 4
      · rw [show (10000:ℕ) = 10^4 by decide, digit_add_block hi]
        interval_cases i <;> decide
      obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le (by omega : 4 ≤ i)
      rw [hj,pow_add, ← Nat.div_div_eq_div_mul,show (10:ℕ)^4 = 10000 by decide,
          Nat.add_mul_div_right _ _ (by decide),Nat.div_eq_of_lt (by decide : 3303 < 10000),zero_add]
      by_cases hju : j < u
      · rw [digit_repeated 3 u j (by decide) hju]
      · have hle : 3*ones u < 10^j := by
          apply lt_of_lt_of_le _ (Nat.pow_le_pow_right (n:=10) (i:=u) (by decide) (by omega))
          rw [radix]; omega
        simp [Nat.div_eq_of_lt hle]
    · intro i hi
      have hq2 : q^2 = (7889+71*ones u*1000)+(25*ones u+2)*10^(u+4) := by
        change _ = _ + _ * R
        rw [hr]
        dsimp [q]
        ring
      rw [hq2,digit_add_block hi]
      by_cases hh : i < u+3
      · have heq : 7889+71*ones u*1000 = (889+8*ones u*1000)+7*10^(u+3) := by
          rw [pow_add,radix u]; ring
        rw [heq,digit_add_block hh]
        by_cases hi3 : i < 3
        · rw [show (1000:ℕ) = 10^3 by decide,digit_add_block hi3]
          interval_cases i <;> decide
        obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le (by omega : 3 ≤ i)
        rw [hj,pow_add,← Nat.div_div_eq_div_mul,show (10:ℕ)^3 = 1000 by decide,
          Nat.add_mul_div_right _ _ (by decide),Nat.div_eq_of_lt (by decide : 889 < 1000),zero_add,
          digit_repeated 8 u j (by decide) (by omega)]
        decide
      · have heq : 7889+71*ones u*1000 = (889+8*ones u*1000)+7*10^(u+3) := by
          rw [pow_add,radix u]; ring
        have hlo : 889+8*ones u*1000 < 10^(u+3) := by
          rw [pow_add,radix u]; norm_num; omega
        rw [heq,show i = u+3 by omega,Nat.add_mul_div_right _ _ (by positivity),
          Nat.div_eq_of_lt hlo]
        decide
  · refine ⟨by omega, by omega, ?_, ?_⟩
    · have hB : 20*Q-36-1 = 3*10^(u+4)+(3303+3*ones u*10000) := by
        change _ = 3*R+_
        rw [hr]; dsimp [Q]; omega
      intro i
      rw [hB,add_comm]
      by_cases hi : i < u+4
      · rw [digit_add_block hi]
        by_cases h4 : i < 4
        · rw [show (10000:ℕ) = 10^4 by decide,digit_add_block h4]
          interval_cases i <;> decide
        obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le (by omega : 4 ≤ i)
        rw [hj,pow_add,← Nat.div_div_eq_div_mul,show (10:ℕ)^4 = 10000 by decide,
          Nat.add_mul_div_right _ _ (by decide),Nat.div_eq_of_lt (by decide : 3303 < 10000),zero_add,
          digit_repeated 3 u j (by decide) (by omega)]
      · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (by omega : u+4 ≤ i)
        have hlt : 3303+3*ones u*10000 < 10^(u+4) := by change _ < R; omega
        rw [pow_add _ (u+4) j, ← Nat.div_div_eq_div_mul,Nat.add_mul_div_right _ _ (by positivity),
          Nat.div_eq_of_lt hlt,zero_add]
        exact small3 (x:=3) (by decide) (by decide) (by decide) (by decide) j
    · intro i hi
      have hQ2 : Q^2 = (8889+8*ones u*10000)+(2500*ones u+277)*10^(u+4) := by
        change _ = _ + _ * R
        rw [hr]
        dsimp [Q]
        ring
      rw [hQ2,digit_add_block hi]
      by_cases h4 : i < 4
      · rw [show (10000:ℕ) = 10^4 by decide,digit_add_block h4]
        interval_cases i <;> decide
      obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le (by omega : 4 ≤ i)
      rw [hj,pow_add,← Nat.div_div_eq_div_mul,show (10:ℕ)^4 = 10000 by decide,
        Nat.add_mul_div_right _ _ (by decide),Nat.div_eq_of_lt (by decide : 8889 < 10000),zero_add,
        digit_repeated 8 u j (by decide) (by omega)]
      decide

lemma realize (b : Bool) {r p z L q e H : ℕ}
    (hr : 0 < r) (he : e ≤ 3) (hz : z < r)
    (hH : 4*H = 10^L)
    (hlo : 0 < 10*residual (top b) r p z-terminalShift r p (20*(q:ℚ)/(10:ℚ)^L)-e)
    (hhi : 10*residual (top b) r p z-terminalShift r p (20*(q:ℚ)/(10:ℚ)^L)-e ≤ 1)
    (hq : tailOK L q (base b)) (hqb : 20*q < 4*10^L) (hp : onlySmallDigits p) :
    let a := 2*p*H+q
    let R := 10^L
    let t := (10*r)*R
    let Z := 10*z+e
    let m := base b
    0 < a ∧ a < 7*t ∧ a^2/t^2 = m ∧ a^2/((10*r)*R^2) = (m+1)*(10*r)-1-Z ∧
      onlySmallDigits (20*a-m-1) ∧ (∀ i < L, 6 ≤ (a^2/10^i)%10) := by
  dsimp only
  let a := 2*p*H+q
  let R := 10^L
  let t := (10*r)*R
  let Z := 10*z+e
  let m := base b
  have hqpos : 0 < q := hq.1
  have hqge : 20*q ≥ m+1 := hq.2.1
  change 0 < a ∧ a < 7*t ∧ a^2/t^2 = m ∧ a^2/((10*r)*R^2) = (m+1)*(10*r)-1-Z ∧
    onlySmallDigits (20*a-m-1) ∧ (∀ i < L, 6 ≤ (a^2/10^i)%10)
  let D := (10*r)*R^2
  let J := (m+1)*(10*r)-1-Z
  have hm37 : m ≤ 37 := by cases b <;> decide
  have hm1 : m+1 = top b := by cases b <;> decide
  have ht : 0 < t := by dsimp [t,R]; positivity
  have hD : 0 < D := by dsimp [D,R]; positivity
  have hR : 0 < R := by dsimp [R]; positivity
  have hcast : (R:ℚ) = (10:ℚ)^L := by simp [R]
  have hRq : 0 < (R:ℚ) := by exact_mod_cast hR
  have hrq : 0 < (r:ℚ) := by exact_mod_cast hr
  have hHq : 4*(H:ℚ) = (R:ℚ) := by exact_mod_cast hH
  have haq : (a:ℚ) = 2*(p:ℚ)*(H:ℚ)+(q:ℚ) := by simp [a]
  have hDq : (D:ℚ) = 10*(r:ℚ)*(R:ℚ)^2 := by simp [D]
  have e1 : (a:ℚ)^2/(D:ℚ) =
      10*((p:ℚ)^2/(400*(r:ℚ)))+terminalShift r p (20*(q:ℚ)/(10:ℚ)^L) := by
    have ar : (a:ℚ)/(R:ℚ) = (p:ℚ)/2+(q:ℚ)/(R:ℚ) := by
      rw [haq]
      field_simp
      linear_combination (p:ℚ)*hHq
    have e : (a:ℚ)^2/(D:ℚ) = ((a:ℚ)/(R:ℚ))^2/(10*(r:ℚ)) := by
      rw [hDq]
      field_simp
    rw [e,ar,← hcast]
    unfold terminalShift
    field_simp
    ring
  have hZ : Z < 10*r := by dsimp [Z]; omega
  have hJ : J+1+Z = (m+1)*(10*r) := by
    dsimp [J]
    have hm := Nat.le_mul_of_pos_left (10*r) (show 0 < m+1 by omega)
    omega
  have hJq : (J:ℚ)+1+(Z:ℚ) = (top b:ℚ)*(10*(r:ℚ)) := by
    rw [← hm1]
    exact_mod_cast hJ
  have hZq : (Z:ℚ) = 10*(z:ℚ)+(e:ℚ) := by simp [Z]
  rw [hZq] at hJq
  unfold residual at hlo hhi
  have jqLo : (J:ℚ) ≤ (a:ℚ)^2/(D:ℚ) := by rw [e1]; linarith
  have jqHi : (a:ℚ)^2/(D:ℚ) < (J:ℚ)+1 := by rw [e1]; linarith
  have hDpos : 0 < (D:ℚ) := by exact_mod_cast hD
  have eqJ : a^2/D = J := by
    apply Nat.div_eq_of_lt_le
    · exact_mod_cast (le_div_iff₀ hDpos).mp jqLo
    · exact_mod_cast (div_lt_iff₀ hDpos).mp jqHi
  have htD : t^2 = D*(10*r) := by dsimp [t,D]; ring
  have eqm : a^2/t^2 = m := by
    rw [htD, ← Nat.div_div_eq_div_mul, eqJ]
    apply Nat.div_eq_of_lt_le <;> rw [Nat.add_mul] at hJ <;> omega
  have hsmall : a < 7*t := by
    by_contra! hh
    have hh2 := Nat.pow_le_pow_left hh 2
    have hu := (Nat.div_lt_iff_lt_mul (by positivity : 0 < t^2)).mp
      (show a^2/t^2 < 38 by omega)
    nlinarith only [hh2,hu,show 0 < t^2 by positivity]
  have hB : 20*a-m-1 = (20*q-m-1)+(10*p)*R := by
    have heq : 20*a = 20*q+(10*p)*R := by change 20*a = 20*q+(10*p)*10^L; rw [← hH]; dsimp [a]; ring
    rw [heq]
    omega
  refine ⟨by dsimp [a]; omega,hsmall,eqm,eqJ,?_,?_⟩
  · intro i
    rw [hB]
    by_cases hi : i < L
    · rw [digit_add_block hi]
      exact hq.2.2.1 i
    · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (by omega : L ≤ i)
      rw [pow_add, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_right _ _ hR, add_comm]
      apply onlySmallDigits_append hp _ j
      apply Nat.le_of_lt_succ
      apply (Nat.div_lt_iff_lt_mul hR).mpr
      omega
  · intro i hi
    have heq : a^2 = q^2+(p^2*H+p*q)*10^L := by rw [← hH]; dsimp [a]; ring
    rw [heq,digit_add_block hi]
    exact hq.2.2.2 i hi

private lemma select_pair (L : ℕ) (hL : 3 ≤ L) :
    ∃ b : Bool, ∃ q Q : ℕ,
    let v := 20*(q:ℚ)/(10:ℚ)^L
    let V := 20*(Q:ℚ)/(10:ℚ)^L
    (if b then (126:ℚ)/100 else 1/3) ≤ v ∧
    v ≤ (if b then (126:ℚ)/100 else 334/1000) ∧
    (if b then (334:ℚ)/100 else 10/3) ≤ V ∧ V ≤ 334/100 ∧
    tailOK L q (base b) ∧ tailOK L Q (base b) := by
  by_cases h : L = 3
  · subst L
    exact ⟨true,63,167,by norm_num,by norm_num,by norm_num,by norm_num,
      threeShort 63 (by decide),threeShort 167 (by decide)⟩
  · obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le (by omega : 4 ≤ L)
    refine ⟨false,1500*ones u+167,15000*ones u+1667,?_⟩
    rw [add_comm 4 u]
    exact longPair u

theorem positive_prefix_offset (k L : ℕ) (hL : 3 ≤ L) :
    ∃ a Z m : ℕ, let K := k+1; let n := K+L; let t := 10^n
      0 < a ∧ a < 7*t ∧ a^2/t^2 = m ∧ Z < 10^K ∧ onlySmallDigits Z ∧
      a^2/10^(K+2*L) = (m+1)*10^K-1-Z ∧
      onlySmallDigits (20*a-m-1) ∧ (∀ i < L, 6 ≤ (a^2/10^i)%10) := by
  obtain ⟨b,q,Q,hv,hv',hV,hV',hq,hQ⟩ := select_pair L hL
  obtain ⟨p,z,hp,hz,hzr,hpl,hpu,hcl,hcu⟩ := prefix_exists b k
  have hr : 0 < (10:ℕ)^k := by positivity
  obtain ⟨e,he,ht⟩ := terminal_choice b hr hpl hpu hcl hcu hv hv' hV hV'
  have hdvd : 4 ∣ (10:ℕ)^L := dvd_trans (by decide : 4 ∣ (10:ℕ)^2)
    (Nat.pow_dvd_pow _ (by omega))
  obtain ⟨H,hH⟩ := hdvd
  rw [eq_comm] at hH
  let Z := 10*z+e
  have hZ : Z < 10^(k+1) := by dsimp [Z]; rw [pow_succ']; omega
  have hZs : onlySmallDigits Z := onlySmallDigits_append hz he
  have hT : 10*10^k*10^L = (10:ℕ)^(k+1+L) := by rw [← pow_succ', ← pow_add]
  have hD : (10*10^k)*(10^L)^2 = (10:ℕ)^(k+1+2*L) := by
    rw [← pow_succ', ← pow_mul, ← pow_add, Nat.mul_comm L 2]
  have hbnd {q : ℕ} (hh : 20*(q:ℚ)/(10:ℚ)^L ≤ 334/100) : 20*q < 4*10^L := by
    have hqpos : 0 < (10:ℚ)^L := by positivity
    have h := (div_le_iff₀ hqpos).mp hh
    exact_mod_cast (show 20*(q:ℚ) < 4*(10:ℚ)^L by linarith)
  rcases ht with ⟨hl,hu⟩ | ⟨hl,hu⟩
  · have hqB := hbnd (show (20*(q:ℚ)/(10:ℚ)^L) ≤ 334/100 by
        cases b <;> norm_num at hv' ⊢ <;> linarith)
    obtain ⟨ha0,ha,hm,hJ,hB,hs⟩ := realize b hr he hzr hH hl hu hq hqB hp
    rw [hT] at ha hm
    rw [hD,← pow_succ'] at hJ
    exact ⟨_,Z,_,ha0,ha,hm,hZ,hZs,hJ,hB,hs⟩
  · obtain ⟨ha0,ha,hm,hJ,hB,hs⟩ := realize b hr he hzr hH hl hu hQ (hbnd hV') hp
    rw [hT] at ha hm
    rw [hD,← pow_succ'] at hJ
    exact ⟨_,Z,_,ha0,ha,hm,hZ,hZs,hJ,hB,hs⟩

def passesWindows (K L n x : ℕ) : Prop :=
  10^(2*n) ≤ x ∧ x < 10^(2*n+1) ∧ 10*yangEven n+6 < x ∧
  (∀ i < 2*n+2, 6 ≤ (x^2/10^(2*n+i))%10) ∧
  (∀ i < K, 6 ≤ (x^2/10^(2*n-K+i))%10) ∧
  (∀ i < L, 6 ≤ (x^2/10^i)%10)

private theorem of_offset {K L n a z m : ℕ} (hn : 1 ≤ n) (hK : K ≤ n) (hL : L ≤ n)
    (ha0 : 0 < a) (haBound : a < 7*10^n) (hm : a^2/(10^n)^2 = m)
    (hzr : z < 10^K) (hz : onlySmallDigits z)
    (hJ : a^2/10^(2*n-K) = (m+1)*10^K-1-z)
    (hB : onlySmallDigits (20*a-m-1)) (hTail : ∀ i < L, 6 ≤ (a^2/10^i)%10) :
    ∃ x, passesWindows K L n x := by
  let t := 10^n
  let x := 10*t^2-a
  let B := 20*a-m-1
  have ht : 10 ≤ t := Nat.pow_le_pow_right (n:=10) (i:=1) (by decide) hn
  have ht2 : t^2 = 10^(2*n) := by dsimp only [t]; rw [← pow_mul, Nat.mul_comm]
  have ht3 : 10*t^2 = 10^(2*n+1) := by rw [ht2, pow_succ', Nat.mul_comm]
  have hfull : 7*t ≤ 9*t^2 := by nlinarith
  have hxlo : t^2 ≤ x := by dsimp [x]; omega
  have hsplit : x+a = 10*t^2 := by dsimp [x]; omega
  have hxhi : x < 10*t^2 := by omega
  have hq := Nat.mod_add_div (5*t+1) 3
  have hmod := Nat.mod_lt (5*t+1) (by decide : 0 < 3)
  let q := (5*t+1)/3
  have hq' : 5*t-1 ≤ 3*q ∧ 3*q ≤ 5*t+1 := by
    change (5*t+1)%3+3*q = 5*t+1 at hq
    omega
  have hqle : q ≤ t^2 := by nlinarith only [ht,hq'.2]
  have hEven : yangEven n = t^2-q := by
    unfold yangEven
    have hE : 100^n = t^2 := by
      dsimp only [t]
      rw [← pow_mul, Nat.mul_comm, pow_mul]
      rfl
    rw [hE]
  have hxC : 10*yangEven n+6 < x := by
    rw [hEven]
    have := Nat.sub_add_cancel hqle
    omega
  change a < 7*t at haBound
  change a^2/t^2 = m at hm
  have hM : 100*t^2-20*a+m+B+1 = 100*t^2 := by
    have h1 : 20*a ≤ 100*t^2 := by nlinarith
    have h2 : m+1 ≤ 20*a := by
      have m40 : m < 49 := by
        rw [← hm]
        apply (Nat.div_lt_iff_lt_mul (by positivity : 0 < t^2)).mpr
        have h := Nat.pow_lt_pow_left haBound (by decide : (2:ℕ) ≠ 0)
        nlinarith
      by_cases hlarge : 3 ≤ a
      · omega
      · have hsmall : a^2 < t^2 := by nlinarith
        rw [Nat.div_eq_of_lt hsmall] at hm
        omega
    dsimp [B]
    omega
  have hs := square_split (lt_of_lt_of_le haBound (by omega)) hsplit (by omega)
  rw [hm] at hs
  have hA : 100*t^2 = 10^(2*n+2) := by rw [ht2, pow_add]; ring
  rw [ht2] at hs
  refine ⟨x, by rw [← ht2]; exact hxlo, by rw [← ht3]; exact hxhi, hxC, ?_, ?_, ?_⟩
  · intro i hi
    rw [hs,pow_add, ← Nat.div_div_eq_div_mul, add_comm,
      Nat.add_mul_div_right _ _ (by positivity : 0 < 10^(2*n)), Nat.div_eq_of_lt (Nat.mod_lt _ (by positivity)), zero_add]
    have hco := nine_complement (x:=100*t^2-20*a+m) (y:=B) hi (by rw [← hA]; exact hM)
    rw [ht2] at hco
    have hb := hB i
    change ((B/10^i)%10) ≤ 3 at hb
    omega
  · intro i hi
    have hKi : 2*n-K+i < 2*n := by omega
    rw [hs,add_comm,digit_add_block hKi,digit_below_mod hKi,pow_add, ← Nat.div_div_eq_div_mul, hJ]
    have hc := nine_complement (x:=10^K-1-z) (y:=z) hi (by omega)
    have hJsplit : (m+1)*10^K-1-z = (10^K-1-z)+m*10^K := by rw [Nat.add_mul]; omega
    rw [hJsplit,digit_add_block hi]
    have hzi := hz i
    omega
  · intro i hi
    have hilt : i < 2*n := by omega
    rw [hs,add_comm,digit_add_block hilt,digit_below_mod hilt]
    exact hTail i hi

private theorem empty_prefix (u : ℕ) : ∃ x, passesWindows 0 (u+4) (u+4) x := by
  let R := 10^(u+4)
  let q := 1500*ones u+167
  let a := 6*R+q
  have ⟨_,hqhi,_,_,hq,_⟩ := longPair u
  change tailOK (u+4) q 36 at hq
  have hp : 0 < R := by dsimp [R]; positivity
  have hqlt : 50*q < R := by
    have h := (div_le_iff₀ (show 0 < (10:ℚ)^(u+4) by positivity)).mp hqhi
    have he : 50*(q:ℚ) < (10:ℚ)^(u+4) := by
      change 20*(q:ℚ) ≤ (334/1000)*(10:ℚ)^(u+4) at h
      linarith [show 0 < (10:ℚ)^(u+4) by positivity]
    exact_mod_cast he
  have acol : a < 7*R := by dsimp [a]; omega
  have hm : a^2/R^2 = 36 := by
    apply Nat.div_eq_of_lt_le
    · dsimp [a]; nlinarith
    · have h1 : q*R*50 ≤ R^2 := by nlinarith only [Nat.mul_le_mul_right R hqlt.le]
      have h2 : q^2 ≤ q*R := by nlinarith only [Nat.mul_le_mul_left q (show q ≤ R by omega)]
      dsimp [a]
      nlinarith only [h1,h2,show 0 < R^2 by positivity]
  have hq0 := hq.1
  have hqm := hq.2.1
  have hB : 20*a-36-1 = (20*q-36-1)+120*R := by dsimp [a]; omega
  have hBlt : 20*q-36-1 < R := by omega
  have hs : onlySmallDigits (20*a-36-1) := by
    intro i
    rw [hB]
    by_cases hi : i < u+4
    · change ((20*q-36-1+120*10^(u+4))/10^i)%10 ≤ 3
      rw [digit_add_block hi]
      exact hq.2.2.1 i
    · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (by omega : u+4 ≤ i)
      rw [pow_add _ (u+4) j, ← Nat.div_div_eq_div_mul]
      change (((20*q-36-1+120*R)/R)/10^j)%10 ≤ 3
      rw [Nat.add_mul_div_right _ _ hp, Nat.div_eq_of_lt hBlt,zero_add]
      exact onlySmallDigits_append (onlySmallDigits_append
        (onlySmallDigits_append (by intro i; simp : onlySmallDigits 0) (d:=1) (by decide))
        (d:=2) (by decide)) (d:=0) (by decide) j
  have hTail : ∀ i < u+4, 6 ≤ (a^2/10^i)%10 := by
    intro i hi
    have hEq : a^2 = q^2+(36*R+12*q)*10^(u+4) := by change _ = _ + _ * R; dsimp [a]; ring
    rw [hEq,digit_add_block hi]
    exact hq.2.2.2 i hi
  apply of_offset (a:=a) (z:=0) (m:=36) (by omega) (by omega) (by omega)
    (by dsimp [a]; omega) acol hm (by decide) (by intro i; simp) _ hs hTail
  rw [Nat.sub_zero, Nat.mul_comm 2, pow_mul]
  exact hm

theorem separated_windows_gap_zero (K L : ℕ) (hL : 3 ≤ L) (hn : 5 ≤ K+L) :
    ∃ x, passesWindows K L (K+L) x := by
  cases K with
  | zero =>
    obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le (by omega : 4 ≤ L)
    rw [Nat.zero_add,add_comm 4 u]
    exact empty_prefix u
  | succ k =>
    obtain ⟨a,z,m,ha0,ha,hm,hzr,hz,hJ,hB,hTail⟩ := positive_prefix_offset k L hL
    have he : 2*(k+1+L)-(k+1) = k+1+2*L := by omega
    exact of_offset (by omega) (by omega) (by omega) ha0 ha hm hzr hz (by rw [he]; exact hJ) hB hTail

/-- Independent controls for the short tail and both long-tail branches. -/
example :
    passesWindows 2 3 5 99999384437 ∧
    passesWindows 1 4 5 99999394833 ∧
    passesWindows 1 4 5 99999393333 := by
  have verify (K L x : ℕ)
      (h : 10^10 ≤ x ∧ x < 10^11 ∧ 10*yangEven 5+6 < x)
      (hu : ∀ i : Fin 12, 6 ≤ (x^2/10^(10+i.val))%10)
      (hh : ∀ i : Fin K, 6 ≤ (x^2/10^(10-K+i.val))%10)
      (hl : ∀ i : Fin L, 6 ≤ (x^2/10^i.val)%10) :
      passesWindows K L 5 x :=
    ⟨h.1,h.2.1,h.2.2,fun i hi => hu ⟨i,hi⟩,fun i hi => hh ⟨i,hi⟩,fun i hi => hl ⟨i,hi⟩⟩
  exact ⟨verify _ _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel),
    verify _ _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel),
    verify _ _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

#print axioms separated_windows_gap_zero

private def chainRows : List (ℕ × ℕ) :=
  [(63,0),(67,0),(63,1),(67,1),(63,2),(67,2),(63,3),(13,10),
   (17,10),(13,11),(17,11),(113,0),(13,13),(117,1),(113,2),(117,2),
   (113,3),(63,10),(67,10),(63,11),(67,11),(163,0),(63,13),(13,20),
   (17,20),(13,21),(17,21),(113,10),(13,23),(117,11),(113,12),(117,12),
   (113,13),(63,20),(67,20),(63,21),(67,21),(163,10),(63,23),(13,30),
   (17,30),(13,31),(17,31),(113,20),(13,33),(117,21),(113,22),(117,22),
   (113,23),(63,30),(67,30),(63,31),(67,31),(163,20),(63,33),(167,21),
   (163,22),(167,22),(163,23),(113,30),(117,30),(113,31),(117,31),(113,32)]

def lo (q e : ℕ) : ℚ := (370:ℚ)*q/3000+(q:ℚ)^2/1000000+e
def hi (q e : ℕ) : ℚ := (123:ℚ)*q/1000+e+1

def validRow (row : ℕ × ℕ) : Prop :=
    0 < row.1 ∧ 20*row.1 ≥ 38 ∧ 20*row.1-38 < 10000 ∧
    (∀ i : Fin 4, ((20*row.1-38)/10^i.val)%10 ≤ 3) ∧
    (∀ i : Fin 2, 6 ≤ ((row.1^2)/10^i.val)%10) ∧
    row.2 < 100 ∧ (∀ i : Fin 2, (row.2/10^i.val)%10 ≤ 3)

private theorem row_valid : ∀ i : Fin chainRows.length,
    validRow (chainRows.get i) := by
  unfold validRow
  decide +kernel

private theorem row_chain : chainRows.IsChain (fun a b => lo b.1 b.2 ≤ hi a.1 a.2) := by
  decide +kernel

private theorem chain_ends : lo 63 0 < (39:ℚ)/5 ∧ (234:ℚ)/5 ≤ hi 113 32 := by
  norm_num [lo,hi]

private def lastRow (a : ℕ × ℕ) : List (ℕ × ℕ) → ℕ × ℕ
  | [] => a
  | b :: bs => lastRow b bs

private theorem cover_pairs {x : ℚ} (a : ℕ × ℕ) (as : List (ℕ × ℕ))
    (hc : (a::as).IsChain (fun a b => lo b.1 b.2 ≤ hi a.1 a.2))
    (hl : lo a.1 a.2 < x) (hu : x ≤ hi (lastRow a as).1 (lastRow a as).2) :
    ∃ row ∈ a::as, lo row.1 row.2 < x ∧ x ≤ hi row.1 row.2 := by
  induction as generalizing a with
  | nil => exact ⟨a,by simp,hl,by simpa [lastRow] using hu⟩
  | cons b bs ih =>
    by_cases h : x ≤ hi a.1 a.2
    · exact ⟨a,by simp,hl,h⟩
    · have hnext := (List.isChain_cons_cons.mp hc).1
      have hrest := (List.isChain_cons_cons.mp hc).2
      have hnext' := lt_of_le_of_lt hnext (lt_of_not_ge h)
      have hu' : x ≤ hi (lastRow b bs).1 (lastRow b bs).2 := hu
      obtain ⟨row,mem,lb,ub⟩ := ih b hrest hnext' hu'
      exact ⟨row,by simp [mem],lb,ub⟩

/-- A fixed finite rational cover supplies both final digits at once. -/
theorem two_terminal (c : ℚ) (hlo : (78:ℚ)/1000 ≤ c) (hhi : c ≤ 468/1000) :
    ∃ q E : ℕ, validRow (q,E) ∧ lo q E < 100*c ∧ 100*c ≤ hi q E := by
  have hc0 : lo 63 0 < 100*c := by linarith [chain_ends.1]
  have hc1 : 100*c ≤ hi 113 32 := by linarith [chain_ends.2]
  obtain ⟨⟨q,E⟩,hm,hl,hu⟩ := cover_pairs (63,0) chainRows.tail row_chain hc0 hc1
  change (q,E) ∈ chainRows at hm
  obtain ⟨i,hi⟩ := List.mem_iff_get.mp hm
  exact ⟨q,E,hi ▸ row_valid i,hl,hu⟩

#print axioms two_terminal
private lemma upper_pad (v E i : ℕ) (hE : E < 100) (hi : 2 ≤ i) :
    ((100*v+E)/10^i)%10 = (v/10^(i-2))%10 := by
  have hh : i = 2+(i-2) := by omega
  conv_lhs => rw [hh,pow_add, ← Nat.div_div_eq_div_mul]
  change (((100*v+E)/100)/10^(i-2))%10 = _
  rw [Nat.add_comm, Nat.add_mul_div_left _ _ (by decide),
    Nat.div_eq_of_lt hE, zero_add]

private theorem two_offset (k : ℕ) :
    ∃ a Z : ℕ, let t := 10^(k+4); let K := k+2
    0 < a ∧ a < 7*t ∧ a^2/t^2 = 37 ∧ Z < 10^K ∧ onlySmallDigits Z ∧
      a^2/10^(k+6) = 38*10^K-1-Z ∧
      onlySmallDigits (20*a-37-1) ∧ (∀ i < 2, 6 ≤ (a^2/10^i)%10) := by
  obtain ⟨p,z,hp,hz,hzr,hpl,hpu,hcl,hcu⟩ := prefix_exists true k
  let r := 10^k
  let S := 10^(k+2)
  let t := 10^(k+4)
  let D := 10^(k+6)
  let c := residual 38 r p z
  change 123*r ≤ p at hpl
  change 3*p+1 ≤ 370*r at hpu
  change (78:ℚ)/1000 ≤ c at hcl
  change c ≤ (468:ℚ)/1000 at hcu
  obtain ⟨q,E,hrow,hl,hu⟩ := two_terminal c hcl hcu
  obtain ⟨hq0,hqm,hqu,hqDigits,hqSquare,hE,hEDigits⟩ := hrow
  dsimp at hq0 hqm hqu hqDigits hqSquare hE hEDigits
  let a := 500*p+q
  let Z := 100*z+E
  let J := 38*S-1-Z
  have hr : 0 < r := by dsimp [r]; positivity
  have hS : S = 100*r := by
    dsimp only [S,r]
    rw [pow_add, Nat.mul_comm]
    rfl
  have hD : D = 1000000*r := by
    dsimp only [D,r]
    rw [pow_add, Nat.mul_comm]
    rfl
  have htD : t^2 = D*S := by
    dsimp only [t,D,S]
    rw [← pow_mul,← pow_add]
    congr 1
    omega
  have hZ : Z < S := by dsimp only [Z]; rw [hS]; omega
  have hJ : J+1+Z = 38*S := by dsimp only [J]; omega
  have hJq : (J:ℚ)+1+(Z:ℚ) = 3800*(r:ℚ) := by
    have he : J+1+Z = 3800*r := by rw [hJ,hS]; ring
    exact_mod_cast he
  have hZq : (Z:ℚ) = 100*(z:ℚ)+(E:ℚ) := by simp [Z]
  have hrq : 0 < (r:ℚ) := by exact_mod_cast hr
  have hr1 : 1 ≤ (r:ℚ) := by exact_mod_cast (show 1 ≤ r by omega)
  have hplq : 123*(r:ℚ) ≤ (p:ℚ) := by exact_mod_cast hpl
  have hpuq : 3*(p:ℚ)+1 ≤ 370*(r:ℚ) := by exact_mod_cast hpu
  have hqpos : 0 ≤ (q:ℚ) := by positivity
  let d := (1000*(p:ℚ)*(q:ℚ)+(q:ℚ)^2)/(1000000*(r:ℚ))
  have dl : (123:ℚ)*q/1000 ≤ d := by
    dsimp only [d]
    apply (le_div_iff₀ (by positivity)).mpr
    nlinarith only [mul_le_mul_of_nonneg_right hplq hqpos, sq_nonneg (q:ℚ)]
  have du : d ≤ (370:ℚ)*q/3000+(q:ℚ)^2/1000000 := by
    dsimp only [d]
    apply (div_le_iff₀ (by positivity)).mpr
    have hh := mul_le_mul_of_nonneg_right hr1 (sq_nonneg (q:ℚ))
    nlinarith only [hh,mul_le_mul_of_nonneg_right hpuq hqpos]
  have eq : (a:ℚ)^2/(D:ℚ) = 100*((p:ℚ)^2/(400*(r:ℚ)))+d := by
    rw [hD]
    push_cast [a,d]
    ring
  unfold lo at hl
  unfold hi at hu
  have eL : 0 < 100*c-d-(E:ℚ) := by linarith
  have eU : 100*c-d-(E:ℚ) ≤ 1 := by linarith
  unfold c residual at eL eU
  rw [hZq] at hJq
  have jqLo : (J:ℚ) ≤ (a:ℚ)^2/(D:ℚ) := by rw [eq]; norm_num at eU; linarith
  have jqHi : (a:ℚ)^2/(D:ℚ) < (J:ℚ)+1 := by rw [eq]; norm_num at eL; linarith
  have hDpos : 0 < (D:ℚ) := by dsimp [D]; positivity
  have eqJ : a^2/D = J := by
    exact Nat.div_eq_of_lt_le (by exact_mod_cast (le_div_iff₀ hDpos).mp jqLo)
      (by exact_mod_cast (div_lt_iff₀ hDpos).mp jqHi)
  have eqm : a^2/t^2 = 37 := by
    rw [htD, ← Nat.div_div_eq_div_mul, eqJ]
    exact Nat.div_eq_of_lt_le (by omega) (by omega)
  have hsmall : a < 7*t := by
    by_contra! h
    have h1 := Nat.pow_le_pow_left h 2
    have h2 := (Nat.div_lt_iff_lt_mul (by positivity : 0 < t^2)).mp
      (show a^2/t^2 < 38 by omega)
    nlinarith only [h1,h2,show 0 < t^2 by positivity]
  have hB : 20*a-37-1 = (20*q-38)+p*10^4 := by
    dsimp only [a]
    norm_num
    omega
  refine ⟨a,Z,by dsimp only [a]; omega,hsmall,eqm,hZ,?_,eqJ,?_,?_⟩
  · intro i
    by_cases hh : i < 2
    · change ((100*z+E)/10^i)%10 ≤ 3
      rw [add_comm, Nat.mul_comm 100]
      change ((E+z*10^2)/10^i)%10 ≤ 3
      rw [digit_add_block hh]
      exact hEDigits ⟨i,hh⟩
    · exact (upper_pad z E i hE (by omega)).trans_le (hz _)
  · intro i
    rw [hB]
    by_cases hh : i < 4
    · rw [digit_add_block hh]
      exact hqDigits ⟨i,hh⟩
    · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (by omega : 4 ≤ i)
      rw [pow_add _ 4 j, ← Nat.div_div_eq_div_mul]
      change (((20*q-38+p*10000)/10000)/10^j)%10 ≤ 3
      rw [Nat.add_mul_div_right _ _ (by decide),Nat.div_eq_of_lt hqu,zero_add]
      exact hp j
  · intro i hi
    have hSq : a^2 = q^2+(2500*p^2+10*p*q)*10^2 := by dsimp only [a]; ring
    rw [hSq,digit_add_block hi]
    exact hqSquare ⟨i,hi⟩

theorem separated_windows_tail_two (n : ℕ) (hn : 4 ≤ n) :
    ∃ x, passesWindows (n-2) 2 n x := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [add_comm 4 k, show k+4-2 = k+2 by omega]
  obtain ⟨a,Z,ha0,ha,hm,hzr,hz,hJ,hB,hTail⟩ := two_offset k
  have he : 2*(k+4)-(k+2) = k+6 := by omega
  exact of_offset (by omega) (by omega) (by omega) ha0 ha hm hzr hz (by rw [he]; exact hJ) hB hTail

theorem separated_windows_tail_two_frozen (n : ℕ) (hn : 5 ≤ n) :
    ∃ x, passesWindows (n-2) 2 n x :=
  separated_windows_tail_two n (by omega)

example : passesWindows 3 2 5 99999384383 := by
  refine ⟨by decide,by decide,by decide,?_,?_,?_⟩
  · intro i hi; interval_cases i <;> decide
  · intro i hi; interval_cases i <;> decide
  · intro i hi; interval_cases i <;> decide

#print axioms separated_windows_tail_two
#print axioms separated_windows_tail_two_frozen

/-- The split-window obstruction at zero gap for every tail length at least two. -/
theorem separated_windows_gap_zero_all (K L : ℕ) (hL : 2 ≤ L) (hn : 5 ≤ K+L) :
    ∃ x, passesWindows K L (K+L) x := by
  by_cases h : L = 2
  · subst L
    have result := separated_windows_tail_two_frozen (K+2) hn
    simpa using result
  · exact separated_windows_gap_zero K L (by omega) hn

#print axioms separated_windows_gap_zero_all

end YangOddZero
