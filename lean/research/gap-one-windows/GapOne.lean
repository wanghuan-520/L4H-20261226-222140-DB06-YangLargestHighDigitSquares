import Target
import Mathlib

namespace YangOddWindow

private theorem digit_below_mod {x k i : ℕ} (hik : i < k) :
    ((x%10^k)/10^i)%10 = (x/10^i)%10 := by
  have hd := Nat.pow_dvd_pow (10:ℕ) (show i+1 ≤ k from hik)
  rw [pow_succ] at hd
  rw [← Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ hd, Nat.mod_mul_right_div_self]

private theorem digit_add_block {x h k i : ℕ} (hik : i < k) :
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

private theorem square_split {t a x : ℕ} (ha : a < 17*t)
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

private theorem nine_complement {x y k i : ℕ} (hi : i < k) (he : x+y+1 = 10^k) :
    (x/10^i)%10 + (y/10^i)%10 = 9 := by
  induction i generalizing x y k with
  | zero => simpa using (add_div_rem x y k (by omega) he).1
  | succ i ih =>
    have hc := (add_div_rem x y k (by omega) he).2
    have hd := ih (x:=x/10) (y:=y/10) (k:=k-1) (by omega) hc
    rwa [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, mul_comm 10, ← pow_succ] at hd

def lower : ℚ := 68/1000
def upper : ℚ := 467/1000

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
theorem cover (A : ℕ → ℚ) (c : ℚ) (hzero : A 0 = 0)
    (hgap : ∀ j < 3, (605:ℚ)/1000 ≤ A (j+1)-A j ∧ A (j+1)-A j ≤ 607/1000)
    (hc1 : lower ≤ c) (hc2 : c ≤ upper) :
    ∃ d e : ℕ, (d,e) ∈ pairs ∧ lower ≤ 10*c-A d-e ∧ 10*c-A d-e ≤ upper := by
  obtain ⟨h1l,h1u⟩ := hgap 0 (by decide)
  obtain ⟨h2l,h2u⟩ := hgap 1 (by decide)
  obtain ⟨h3l,h3u⟩ := hgap 2 (by decide)
  let s := pairs.map (fun (d,e) => A d+(e:ℚ))
  have hs : s = [A 1+0, A 0+1, A 2+0, A 1+1, A 3+0, A 0+2, A 2+1,
      A 1+2, A 3+1, A 0+3, A 2+2, A 1+3, A 3+2, A 2+3] := rfl
  have steps : s.IsChain (fun x z => (179:ℚ)/1000 ≤ z-x ∧ z-x ≤ 395/1000) := by
    rw [hs]
    simp only [List.isChain_cons_cons, List.IsChain.singleton, and_true]
    norm_num at *
    repeat' first | apply And.intro | linarith
  have hsC : s.IsChain (fun x z => z+lower ≤ x+upper) :=
    steps.imp (fun _ _ h => by
      have hmax := h.2
      norm_num [lower,upper] at *
      linarith)
  have hs1 : (A 1+0)+lower ≤ 10*c := by
    norm_num [lower] at *
    linarith
  have hs2 : 10*c ≤ lastShift (A 1+0) [A 0+1, A 2+0, A 1+1, A 3+0, A 0+2, A 2+1,
      A 1+2, A 3+1, A 0+3, A 2+2, A 1+3, A 3+2, A 2+3]+upper := by
    simp only [lastShift]
    norm_num [upper] at *
    linarith
  rw [hs] at hsC
  obtain ⟨v,hv,hv1,hv2⟩ := chain_covers (A 1+0)
    [A 0+1, A 2+0, A 1+1, A 3+0, A 0+2, A 2+1, A 1+2, A 3+1, A 0+3,
     A 2+2, A 1+3, A 3+2, A 2+3] hsC hs1 hs2
  rw [← hs] at hv
  obtain ⟨⟨d,e⟩,hde,rfl⟩ := List.mem_map.mp hv
  exact ⟨d,e,hde,by linarith,by linarith⟩


def residual (r p z : ℕ) : ℚ :=
  37*(r:ℚ)-(p:ℚ)^2/(400*(r:ℚ))-(z:ℚ)

def shift (r p d : ℕ) : ℚ :=
  (20*(p:ℚ)*(d:ℚ)+(d:ℚ)^2)/(4000*(r:ℚ))

private lemma shift_gaps {r p : ℕ} (hr : 0 < r) (hp : 121*r ≤ p)
    (hb : 3*p+1 ≤ 364*r) (d : ℕ) (hd : d < 3) :
    (605:ℚ)/1000 ≤ shift r p (d+1)-shift r p d ∧
      shift r p (d+1)-shift r p d ≤ 607/1000 := by
  have hrq : (0:ℚ) < (r:ℚ) := by exact_mod_cast hr
  have hn : (1:ℚ) ≤ (r:ℚ) := by exact_mod_cast (show 1 ≤ r by omega)
  have hpq : 121*(r:ℚ) ≤ (p:ℚ) := by exact_mod_cast hp
  have hbq : 3*(p:ℚ)+1 ≤ 364*(r:ℚ) := by exact_mod_cast hb
  have hdq : (d:ℚ) ≤ 2 := by exact_mod_cast (show d ≤ 2 by omega)
  have hdx : (0:ℚ) ≤ (d:ℚ) := by positivity
  have he : shift r p (d+1)-shift r p d = (20*(p:ℚ)+2*(d:ℚ)+1)/(4000*(r:ℚ)) := by
    simp only [shift, Nat.cast_add, Nat.cast_one]
    ring
  rw [he]
  constructor
  · apply (le_div_iff₀ (by positivity)).mpr
    linarith
  · apply (div_le_iff₀ (by positivity)).mpr
    linarith

private lemma residual_append {r p z : ℕ} (hr : 0 < r) (d e : ℕ) :
    residual (10*r) (10*p+d) (10*z+e) = 10*residual r p z-shift r p d-e := by
  have hrq : (r:ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt hr)
  push_cast [residual, shift]
  field_simp
  ring

def onlySmallDigits (x : ℕ) : Prop :=
  ∀ i : ℕ, (x/10^i)%10 ≤ 3

private lemma onlySmallDigits_append {x d : ℕ} (hx : onlySmallDigits x) (hd : d ≤ 3) :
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

/-- A prefix exists at every depth. Both integers contain only digits 0–3.
The second integer is padded to k digits when read as a prefix. -/
theorem prefix_exists (k : ℕ) :
    ∃ p z : ℕ, onlySmallDigits p ∧ onlySmallDigits z ∧ z < 10^k ∧
      121*10^k ≤ p ∧ 3*p+1 ≤ 364*10^k ∧
      lower ≤ residual (10^k) p z ∧ residual (10^k) p z ≤ upper ∧
      (0 < p%10 ∨ 0 < z%10) := by
  induction k with
  | zero =>
    refine ⟨121, 0, ?_, ?_, by decide, by decide, by decide, by norm_num [lower, residual], by norm_num [upper, residual], by decide⟩
    · intro i
      by_cases hi : i < 3
      · interval_cases i <;> decide
      · have hb : 121 < (10:ℕ)^i := lt_of_lt_of_le (by decide : 121 < 10^3)
          (Nat.pow_le_pow_right (by decide) (by omega))
        simp [Nat.div_eq_of_lt hb]
    · intro i
      simp
  | succ k ih =>
    obtain ⟨p,z,hp,hz,hzr,hpl,hpu,hcl,hcu,_⟩ := ih
    have hr : 0 < (10:ℕ)^k := by positivity
    obtain ⟨d,e,hpair,hl,hu⟩ := cover (shift (10^k) p) (residual (10^k) p z)
      (by simp [shift]) (fun j hj => shift_gaps hr hpl hpu j hj) hcl hcu
    obtain ⟨hd,he,hdOr⟩ := mem_pairs hpair
    refine ⟨10*p+d,10*z+e,onlySmallDigits_append hp hd,onlySmallDigits_append hz he,
      ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [pow_succ']; omega
    · rw [pow_succ']; omega
    · rw [pow_succ']; omega
    · rw [pow_succ', residual_append hr]; exact hl
    · rw [pow_succ', residual_append hr]; exact hu
    · omega

#print axioms cover
#print axioms prefix_exists


private lemma onlySmallDigits_pred {p : ℕ} (hp : onlySmallDigits p) (hd : 0 < p%10) :
    onlySmallDigits (p-1) := by
  have hs : p-1 = 10*(p/10)+(p%10-1) := by omega
  rw [hs]
  apply onlySmallDigits_append
  · intro i
    rw [Nat.div_div_eq_div_mul, ← pow_succ']
    exact hp (i+1)
  · have := hp 0
    simp only [pow_zero, Nat.div_one] at this
    omega

def perturbed (r p z : ℕ) (v : ℚ) : ℚ :=
  37*(r:ℚ)-((p:ℚ)+v)^2/(400*(r:ℚ))-(z:ℚ)

private theorem adjustment (K : ℕ) {v : ℚ} (hvp : 0 < v) (hvb : v ≤ 34/100) :
    ∃ p z : ℕ, onlySmallDigits p ∧ onlySmallDigits z ∧ z < 10^K ∧
      0 < perturbed (10^K) p z v ∧ perturbed (10^K) p z v ≤ 1 := by
  obtain ⟨p,z,hp,hz,hzr,hpl,hpu,hcl,hcu,hnz⟩ := prefix_exists K
  let r := 10^K
  have hr : 0 < (r:ℚ) := by dsimp [r]; positivity
  have hr1 : 1 ≤ (r:ℚ) := by exact_mod_cast (show 1 ≤ r from Nat.succ_le_of_lt (by dsimp [r]; positivity))
  have hplq : 121*(r:ℚ) ≤ (p:ℚ) := by exact_mod_cast hpl
  have hpuq : 3*(p:ℚ)+1 ≤ 364*(r:ℚ) := by exact_mod_cast hpu
  change lower ≤ residual r p z at hcl
  change residual r p z ≤ upper at hcu
  norm_num [lower, upper] at hcl hcu
  let F := (2*(p:ℚ)+v)/(400*(r:ℚ))
  have fp : 0 < F := by dsimp [F]; positivity
  have fb : F < 607/1000 := by
    dsimp [F]
    apply (div_lt_iff₀ (by positivity)).mpr
    linarith
  have hc : 0 < F*v ∧ F*v < (607/1000)*(34/100) :=
    ⟨mul_pos fp hvp, mul_lt_mul_of_pos_right fb hvp |>.trans_le
      (mul_le_mul_of_nonneg_left hvb (by norm_num))⟩
  have e0 : perturbed r p z v = residual r p z-F*v := by
    dsimp [perturbed,residual,F]
    field_simp
    ring
  by_cases hb : 0 < perturbed r p z v
  · refine ⟨p,z,hp,hz,hzr,hb,?_⟩
    rw [e0]
    linarith [hc.1,hcu]
  · rcases hnz with hd | he
    · let G := (2*(p:ℚ)+v-1)/(400*(r:ℚ))
      have gp : 0 ≤ G := by
        dsimp [G]
        exact div_nonneg (by linarith) (by positivity)
      have gb : G ≤ 607/1000 := by
        dsimp [G]
        apply (div_le_iff₀ (by positivity)).mpr
        linarith
      have hg : 0 ≤ G*(1-v) ∧ G*(1-v) ≤ 607/1000 := by
        constructor
        · exact mul_nonneg gp (by linarith)
        · exact (mul_le_mul_of_nonneg_left (show 1-v ≤ 1 by linarith) gp).trans (by simpa using gb)
      have hq : ((p-1:ℕ):ℚ) = (p:ℚ)-1 := by exact_mod_cast Nat.cast_sub (show 1 ≤ p by omega)
      have e : perturbed r (p-1) z v = residual r p z+G*(1-v) := by
        dsimp [perturbed,residual,G]
        rw [hq]
        field_simp
        ring
      refine ⟨p-1,z,onlySmallDigits_pred hp hd,hz,hzr,?_,?_⟩
      · rw [e]
        linarith [hg.1]
      ·
        -- When the unchanged state fails, its error is already at most F*v.
        have hsum : F*v+G*(1-v) ≤ 607/1000 := by
          have h₀ := mul_le_mul_of_nonneg_right fb.le hvp.le
          have h₁ := mul_le_mul_of_nonneg_right gb (show 0 ≤ 1-v by linarith)
          nlinarith only [h₀,h₁]
        rw [e]
        rw [e0] at hb
        linarith
    · have hq : ((z-1:ℕ):ℚ) = (z:ℚ)-1 := by exact_mod_cast Nat.cast_sub (show 1 ≤ z by omega)
      have e : perturbed r p (z-1) v = perturbed r p z v+1 := by
        dsimp [perturbed]
        rw [hq]
        ring
      refine ⟨p,z-1,hp,onlySmallDigits_pred hz he,by omega,?_,?_⟩
      · rw [e,e0]
        norm_num at hc
        linarith [hc.2,hcl]
      · rw [e]
        linarith [le_of_not_gt hb]

private theorem realize_quotient {r p z R G t a : ℕ}
    (hr : 0 < r) (hR : 100 ≤ R) (hG : 10 ≤ G)
    (ht : t = r*R*G)
    (ha : 60*a = 3*p*R*G+10*R+20)
    (hz : z < r)
    (h₀ : 0 < perturbed r p z ((10*(R:ℚ)+20)/(3*(R:ℚ)*(G:ℚ))))
    (h₁ : perturbed r p z ((10*(R:ℚ)+20)/(3*(R:ℚ)*(G:ℚ))) ≤ 1) :
    let J := 37*r-1-z
    J*t^2 ≤ r*a^2 ∧ r*a^2 < (J+1)*t^2 := by
  dsimp only
  have hrq : 0 < (r:ℚ) := by exact_mod_cast hr
  have hRq : 0 < (R:ℚ) := by exact_mod_cast (show 0 < R by omega)
  have hGq : 0 < (G:ℚ) := by exact_mod_cast (show 0 < G by omega)
  have htq : (t:ℚ) = (r:ℚ)*(R:ℚ)*(G:ℚ) := by exact_mod_cast ht
  have htp : 0 < (t:ℚ) := by rw [htq]; positivity
  have heq : 20*(r:ℚ)*(a:ℚ)/(t:ℚ) =
      (p:ℚ)+(10*(R:ℚ)+20)/(3*(R:ℚ)*(G:ℚ)) := by
    have haq : 60*(a:ℚ) = 3*(p:ℚ)*(R:ℚ)*(G:ℚ)+10*(R:ℚ)+20 := by exact_mod_cast ha
    rw [htq]
    field_simp
    linear_combination haq
  unfold perturbed at h₀ h₁
  rw [← heq] at h₀ h₁
  have he : (20*(r:ℚ)*(a:ℚ)/(t:ℚ))^2/(400*(r:ℚ)) = (r:ℚ)*(a:ℚ)^2/(t:ℚ)^2 := by
    field_simp
    ring
  rw [he] at h₀ h₁
  have hJ : 37*r-1-z+1+z = 37*r := by omega
  have hJq : ((37*r-1-z:ℕ):ℚ)+1+(z:ℚ) = 37*(r:ℚ) := by exact_mod_cast hJ
  have lowq : ((37*r-1-z:ℕ):ℚ) ≤ (r:ℚ)*(a:ℚ)^2/(t:ℚ)^2 := by linarith
  have hiq : (r:ℚ)*(a:ℚ)^2/(t:ℚ)^2 < (((37*r-1-z:ℕ):ℚ)+1) := by linarith
  have low := (le_div_iff₀ (sq_pos_of_pos htp)).mp lowq
  have hi := (div_lt_iff₀ (sq_pos_of_pos htp)).mp hiq
  constructor
  · exact_mod_cast low
  · exact_mod_cast hi

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
/-- An offset whose square has integer part 36 at the normalized scale.
The other fields retain the high complement and the leading lower prefix. -/
theorem offset_exists (K L g : ℕ) (hL : 2 ≤ L) (hg : 1 ≤ g) :
    ∃ a z : ℕ, let t := 10^(K+L+g)
      0 < a ∧ a < 7*t ∧ a^2/t^2 = 36 ∧
      z < 10^K ∧ onlySmallDigits z ∧
      a^2/10^(K+2*L+2*g) = 37*10^K-1-z ∧
      onlySmallDigits (20*a-37) ∧ (∀ i < L, 6 ≤ (a^2/10^i)%10) := by
  let r := 10^K
  let R := 10^L
  let G := 10^g
  let t := 10^(K+L+g)
  let u := L-2
  let H := 450*ones u+50
  let Q := 225*ones u+25
  let a₀ := 150*ones u+17
  have eL : L = u+2 := by dsimp [u]; omega
  have eg : g = (g-1)+1 := by omega
  have hR100 : 100 ≤ R := Nat.pow_le_pow_right (n:=10) (i:=2) (by decide) hL
  have hG10 : 10 ≤ G := Nat.pow_le_pow_right (n:=10) (i:=1) (by decide) hg
  have hr : 0 < r := by dsimp [r]; positivity
  have ht : t = r*R*G := by dsimp only [t,r,R,G]; rw [← pow_add, ← pow_add]
  have htp : 0 < t := by dsimp [t]; positivity
  have hR : R = 900*ones u+100 := by
    dsimp only [R]
    rw [eL, pow_add, radix u]
    ring
  have hH : 2*H = R := by rw [hR]; dsimp [H]; ring
  have hHQ : H = 2*Q := by dsimp [H,Q]; ring
  have hRQ : R = 4*Q := by rw [← hH,hHQ]; ring
  have hRpos : (0:ℚ) < (R:ℚ) := by exact_mod_cast (show 0 < R by omega)
  have hGpos : (0:ℚ) < (G:ℚ) := by exact_mod_cast (show 0 < G by omega)
  let v : ℚ := (10*(R:ℚ)+20)/(3*(R:ℚ)*(G:ℚ))
  have hvp : 0 < v := by dsimp [v]; positivity
  have hvb : v ≤ 34/100 := by
    dsimp [v]
    apply (div_le_iff₀ (by positivity)).mpr
    have hRq : (100:ℚ) ≤ (R:ℚ) := by exact_mod_cast hR100
    have hGq : (10:ℚ) ≤ (G:ℚ) := by exact_mod_cast hG10
    have hRG := mul_le_mul_of_nonneg_left hGq hRpos.le
    nlinarith only [hRq,hRG]
  obtain ⟨p,z,hp,hz,hzr,hlo,hhi⟩ := adjustment K hvp hvb
  let w := 10^(g-1)*p
  let a := w*H+a₀
  have hG : 10*w = G*p := by
    dsimp only [w,G]
    conv_rhs => rw [eg,pow_add]
    ring
  have ha₀ : 6*a₀ = R+2 := by rw [hR]; dsimp [a₀]; ring
  have ha : 60*a = 3*p*R*G+10*R+20 := by
    calc
      60*a = 3*(10*w)*(2*H)+10*(6*a₀) := by dsimp [a]; ring
      _ = _ := by rw [hG,hH,ha₀]; ring
  let J := 37*r-1-z
  obtain ⟨h1,h2⟩ := realize_quotient hr hR100 hG10 ht ha hzr hlo hhi
  change J*t^2 ≤ r*a^2 at h1
  change r*a^2 < (J+1)*t^2 at h2
  let D := 10^(K+2*L+2*g)
  have hD : t^2 = r*D := by
    change ((10:ℕ)^(K+L+g))^2 = 10^K*10^(K+2*L+2*g)
    rw [← pow_mul, ← pow_add]
    apply congrArg ((10:ℕ)^·)
    omega
  have hJ : a^2/D = J := by
    apply Nat.div_eq_of_lt_le
    · apply Nat.le_of_mul_le_mul_left _ hr
      calc
        r*(J*D) = J*t^2 := by rw [hD]; ring
        _ ≤ r*a^2 := h1
    · apply Nat.lt_of_mul_lt_mul_left (a:=r)
      calc
        r*a^2 < (J+1)*t^2 := h2
        _ = r*((J+1)*D) := by rw [hD]; ring
  have hm : a^2/t^2 = 36 := by
    rw [hD, Nat.mul_comm r D, ← Nat.div_div_eq_div_mul, hJ]
    exact Nat.div_eq_of_lt_le (by dsimp [J]; omega) (by dsimp [J]; omega)
  have aPos : 0 < a := by dsimp [a,a₀]; omega
  have aBound : a < 7*t := by
    by_contra! h
    have hl := Nat.pow_le_pow_left h 2
    have hu := (Nat.div_lt_iff_lt_mul (by positivity : 0 < t^2)).mp
      (show a^2/t^2 < 37 by omega)
    nlinarith only [hl,hu,show 0 < t^2 by positivity]
  have hSmall : onlySmallDigits (G*p+3) := by
    rw [← hG]
    apply onlySmallDigits_append _ (by decide)
    intro i
    have h := hp
    by_cases hi : i < g-1
    · dsimp [w]
      rw [Nat.mul_comm]
      have h0 := digit_add_block (x:=0) (h:=p) hi
      simp only [zero_add, Nat.zero_div, Nat.zero_mod] at h0
      rw [h0]
      decide
    · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (by omega : g-1 ≤ i)
      dsimp [w]
      rw [pow_add, ← Nat.div_div_eq_div_mul, Nat.mul_comm (10^(g-1)) p,
        Nat.mul_div_cancel _ (by positivity)]
      exact h j
  have hB : 20*a-37 = (G*p+3)*R + (3+3*ones u*100) := by
    have h₀ : 20*a₀ = 3*R+40+3*ones u*100 := by rw [hR]; dsimp [a₀]; ring
    have e : 20*a = (G*p+3)*R+40+3*ones u*100 := by
      calc
        20*a = (10*w)*(2*H)+20*a₀ := by dsimp [a]; ring
        _ = _ := by rw [hG,hH,h₀]; ring
    rw [e]
    omega
  have htBlt : 3+3*ones u*100 < R := by omega
  have haSq : a₀^2 = (89+(8*ones u)*100)+(25*ones u+2)*10^L := by
    change _ = _ + _ * R
    rw [hR]
    dsimp [a₀]
    ring
  refine ⟨a,z,aPos,aBound,hm,hzr,hz,hJ,?_,?_⟩
  · intro i
    rw [hB, add_comm]
    by_cases hi : i < L
    · change ((3+3*ones u*100+(G*p+3)*10^L)/10^i)%10 ≤ 3
      rw [digit_add_block hi]
      by_cases h : 2 ≤ i
      · rw [digit_concat 3 u 3 i (by decide) (by decide) h (by omega)]
      · have hi3 : i < 2 := by omega
        rw [show 100 = (10:ℕ)^2 by decide, digit_add_block hi3]
        interval_cases i <;> decide
    · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (by omega : L ≤ i)
      rw [pow_add, ← Nat.div_div_eq_div_mul]
      change (((3+3*ones u*100+(G*p+3)*R)/R)/10^j)%10 ≤ 3
      rw [Nat.add_mul_div_right _ _ (by dsimp [R]; positivity),
        Nat.div_eq_of_lt htBlt, zero_add]
      exact hSmall j
  · intro i hi
    have es : a^2 = a₀^2+(w^2*Q+w*a₀)*10^L := by
      change _ = _ + _ * R
      dsimp only [a]
      rw [hHQ,hRQ]
      ring
    rw [es, digit_add_block hi]
    rw [haSq, digit_add_block hi]
    by_cases h : 2 ≤ i
    · rw [digit_concat 8 u 89 i (by decide) (by decide) h (by omega)]
      decide
    · have hi3 : i < 2 := by omega
      rw [show 100 = (10:ℕ)^2 by decide, digit_add_block hi3]
      interval_cases i <;> decide

/-- A witness passing the three separated windows of the actual square, for
every admissible pair K,L and every sufficiently large digit length. -/
theorem separated_windows (K L n : ℕ) (hL : 2 ≤ L) (hn : K+L+1 ≤ n) :
    ∃ x : ℕ, 10^(2*n) ≤ x ∧ x < 10^(2*n+1) ∧ 10*yangEven n+6 < x ∧
      (∀ i < 2*n+2, 6 ≤ (x^2/10^(2*n+i))%10) ∧
      (∀ i < K, 6 ≤ (x^2/10^(2*n-K+i))%10) ∧
      (∀ i < L, 6 ≤ (x^2/10^i)%10) := by
  let g := n-K-L
  have hg : 1 ≤ g := by dsimp [g]; omega
  have en : K+L+g = n := by dsimp [g]; omega
  obtain ⟨a,z,ha0,haBound,hm,hzr,hz,hJ,hB,hTail⟩ := offset_exists K L g hL hg
  rw [en] at haBound hm
  let t := 10^n
  let x := 10*t^2-a
  let B := 20*a-37
  have ht : 10 ≤ t := Nat.pow_le_pow_right (n:=10) (i:=1) (by decide) (by omega)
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
  change a^2/t^2 = 36 at hm
  have hM : 100*t^2-20*a+36+B+1 = 100*t^2 := by
    have h1 : 20*a ≤ 100*t^2 := by nlinarith
    have h2 : 37 ≤ 20*a := by
      have h3 := Nat.div_mul_le_self (a^2) (t^2)
      rw [hm] at h3
      nlinarith
    dsimp [B]
    omega
  have hs := square_split (lt_of_lt_of_le haBound (by omega)) hsplit (by omega)
  rw [hm] at hs
  have hA : 100*t^2 = 10^(2*n+2) := by
    rw [ht2, pow_add]
    ring
  rw [ht2] at hs
  refine ⟨x, by rw [← ht2]; exact hxlo, by rw [← ht3]; exact hxhi, hxC, ?_, ?_, ?_⟩
  · intro i hi
    rw [hs,pow_add, ← Nat.div_div_eq_div_mul, add_comm,
      Nat.add_mul_div_right _ _ (by positivity : 0 < 10^(2*n)), Nat.div_eq_of_lt (Nat.mod_lt _ (by positivity)), zero_add]
    have hco := nine_complement (x:=100*t^2-20*a+36) (y:=B) hi (by rw [← hA]; exact hM)
    rw [ht2] at hco
    have hb := hB i
    change ((B/10^i)%10) ≤ 3 at hb
    omega
  · intro i hi
    have hKi : 2*n-K+i < 2*n := by omega
    rw [hs,add_comm,digit_add_block hKi,digit_below_mod hKi]
    have hEq : 2*n-K+i = K+2*L+2*g+i := by omega
    rw [hEq,pow_add, ← Nat.div_div_eq_div_mul, hJ]
    have hc := nine_complement (x:=10^K-1-z) (y:=z) hi (by omega)
    have hJsplit : 37*10^K-1-z = (10^K-1-z)+36*10^K := by omega
    rw [hJsplit,digit_add_block hi]
    have hzi := hz i
    omega
  · intro i hi
    have hilt : i < 2*n := by omega
    rw [hs,add_comm,digit_add_block hilt,digit_below_mod hilt]
    exact hTail i hi

#print axioms separated_windows

/-- Restriction to the range of the frozen conjecture. -/
theorem separated_windows_frozen (K L n : ℕ) (_hscope : 5 ≤ n)
    (hL : 2 ≤ L) (hn : K+L+1 ≤ n) :
    ∃ x : ℕ, 10^(2*n) ≤ x ∧ x < 10^(2*n+1) ∧ 10*yangEven n+6 < x ∧
      (∀ i < 2*n+2, 6 ≤ (x^2/10^(2*n+i))%10) ∧
      (∀ i < K, 6 ≤ (x^2/10^(2*n-K+i))%10) ∧
      (∀ i < L, 6 ≤ (x^2/10^i)%10) :=
  separated_windows K L n hL hn

#print axioms separated_windows_frozen

/-- The mathematical theorem includes the small boundary K=0,L=2,n=3. -/
example : let x := 9993933
    10^6 ≤ x ∧ x < 10^7 ∧ 10*yangEven 3+6 < x ∧
    x^2/10^6 = 99878696 ∧ x^2%10^6 = 808489 ∧ x^2%100 = 89 := by
  decide +kernel

end YangOddWindow
