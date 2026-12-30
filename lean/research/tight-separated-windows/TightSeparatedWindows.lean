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

lemma digit_concat (d k z i : ℕ) (hz : z < 1000) (hd : d < 10)
    (h₀ : 3 ≤ i) (hi : i < k+3) : ((z+(d*ones k)*1000)/10^i)%10 = d := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h₀
  rw [pow_add, ← Nat.div_div_eq_div_mul, show (10:ℕ)^3 = 1000 by decide,
    Nat.add_mul_div_right _ _ (by decide : 0 < 1000), Nat.div_eq_of_lt hz, zero_add]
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

private lemma mem_pairs {d e : ℕ} (hp : (d,e) ∈ pairs) : d ≤ 3 ∧ e ≤ 3 := by
  simp only [pairs, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hp
  omega

/-- A prefix exists at every depth. Both integers contain only digits 0–3.
The second integer is padded to k digits when read as a prefix. -/
theorem prefix_exists (k : ℕ) :
    ∃ p z : ℕ, onlySmallDigits p ∧ onlySmallDigits z ∧ z < 10^k ∧
      121*10^k ≤ p ∧ 3*p+1 ≤ 364*10^k ∧
      lower ≤ residual (10^k) p z ∧ residual (10^k) p z ≤ upper := by
  induction k with
  | zero =>
    refine ⟨121, 0, ?_, ?_, by decide, by decide, by decide, by norm_num [lower, residual], by norm_num [upper, residual]⟩
    · intro i
      by_cases hi : i < 3
      · interval_cases i <;> decide
      · have hb : 121 < (10:ℕ)^i := lt_of_lt_of_le (by decide : 121 < 10^3)
          (Nat.pow_le_pow_right (by decide) (by omega))
        simp [Nat.div_eq_of_lt hb]
    · intro i
      simp
  | succ k ih =>
    obtain ⟨p,z,hp,hz,hzr,hpl,hpu,hcl,hcu⟩ := ih
    have hr : 0 < (10:ℕ)^k := by positivity
    obtain ⟨d,e,hpair,hl,hu⟩ := cover (shift (10^k) p) (residual (10^k) p z)
      (by simp [shift]) (fun j hj => shift_gaps hr hpl hpu j hj) hcl hcu
    obtain ⟨hd,he⟩ := mem_pairs hpair
    refine ⟨10*p+d,10*z+e,onlySmallDigits_append hp hd,onlySmallDigits_append hz he,
      ?_, ?_, ?_, ?_, ?_⟩
    · rw [pow_succ']; omega
    · rw [pow_succ']; omega
    · rw [pow_succ']; omega
    · rw [pow_succ', residual_append hr]; exact hl
    · rw [pow_succ', residual_append hr]; exact hu

#print axioms cover
#print axioms prefix_exists


/-- The upper bound includes the first allowed gap of three decimal places. -/
theorem padding_perturbation (L g : ℕ) (hL : 3 ≤ L) (hg : 2 ≤ g) :
    let R : ℚ := 10^L
    let G : ℚ := 10^g
    let v := (10*R+20)/(3*R*G)
    0 < v ∧ v < 34/1000 := by
  dsimp only
  let R : ℚ := 10^L
  let G : ℚ := 10^g
  change 0 < (10*R+20)/(3*R*G) ∧ (10*R+20)/(3*R*G) < 34/1000
  have hR : 1000 ≤ R := by
    exact pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 10) hL
  have hG : 100 ≤ G := by
    exact pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 10) hg
  have hRp : 0 < R := by linarith
  have hGp : 0 < G := by linarith
  constructor
  · exact div_pos (by linarith) (by positivity)
  · apply (div_lt_iff₀ (by positivity)).mpr
    have hRG := mul_le_mul_of_nonneg_left hG hRp.le
    nlinarith only [hR,hRG]

/-- Perturbing a leading prefix by the padding amount keeps the square
strictly inside the same prescribed interval. -/
theorem stable_residual {r p z : ℕ} {v : ℚ}
    (hr : 0 < r) (hb : 3*p+1 ≤ 364*r)
    (hlo : lower ≤ residual r p z) (hhi : residual r p z ≤ upper)
    (hvp : 0 < v) (hvb : v < 34/1000) :
    0 < 37*(r:ℚ)-((p:ℚ)+v)^2/(400*(r:ℚ))-(z:ℚ) ∧
      37*(r:ℚ)-((p:ℚ)+v)^2/(400*(r:ℚ))-(z:ℚ) < 1 := by
  have hrq : (0:ℚ) < (r:ℚ) := by exact_mod_cast hr
  have hbq : 3*(p:ℚ)+1 ≤ 364*(r:ℚ) := by exact_mod_cast hb
  let f := (2*(p:ℚ)+v)/(400*(r:ℚ))
  have hfp : 0 < f := by dsimp [f]; positivity
  have hfb : f < 607/1000 := by
    dsimp [f]
    apply (div_lt_iff₀ (by positivity)).mpr
    linarith
  have hcorrection : 0 < f*v ∧ f*v < (607/1000)*(34/1000) :=
    ⟨mul_pos hfp hvp, mul_lt_mul'' hfb hvb hfp.le hvp.le⟩
  have he : 37*(r:ℚ)-((p:ℚ)+v)^2/(400*(r:ℚ))-(z:ℚ) =
      residual r p z-f*v := by
    dsimp [residual, f]
    field_simp
    ring
  rw [he]
  norm_num [lower,upper] at hlo hhi
  constructor <;> linarith [hcorrection.1,hcorrection.2]

/-- Boundary depth and shortest allowed tail meet the strict error bound. -/
example :
    (10*(10:ℚ)^3+20)/(3*(10:ℚ)^3*(10:ℚ)^2) = 167/5000 ∧
    (167:ℚ)/5000 < 34/1000 := by norm_num

#print axioms padding_perturbation
#print axioms stable_residual

/-- Integer realization of a prefix, expressed in terms of four independent
radices. The exact numerator identity is the only link required for a. -/
theorem realize_quotient {r p z R G t a : ℕ}
    (hr : 0 < r) (hR : 1000 ≤ R) (hG : 100 ≤ G)
    (ht : t = r*R*G)
    (ha : 60*a = 3*p*R*G+10*R+20)
    (hb : 3*p+1 ≤ 364*r)
    (hlo : lower ≤ residual r p z) (hhi : residual r p z ≤ upper) :
    let J := 37*r-1-z
    z < r → J*t^2 ≤ r*a^2 ∧ r*a^2 < (J+1)*t^2 := by
  dsimp only
  intro hz
  have hrq : 0 < (r:ℚ) := by exact_mod_cast hr
  have hRq : 1000 ≤ (R:ℚ) := by exact_mod_cast hR
  have hGq : 100 ≤ (G:ℚ) := by exact_mod_cast hG
  have hRp : 0 < (R:ℚ) := by linarith
  have hGp : 0 < (G:ℚ) := by linarith
  have htq : (t:ℚ) = (r:ℚ)*(R:ℚ)*(G:ℚ) := by exact_mod_cast ht
  have htp : 0 < (t:ℚ) := by rw [htq]; positivity
  let v := (10*(R:ℚ)+20)/(3*(R:ℚ)*(G:ℚ))
  have hvp : 0 < v := by dsimp [v]; exact div_pos (by linarith) (by positivity)
  have hvb : v < 34/1000 := by
    dsimp [v]
    apply (div_lt_iff₀ (by positivity)).mpr
    have hRG := mul_le_mul_of_nonneg_left hGq hRp.le
    nlinarith only [hRq,hRG]
  have heq : 20*(r:ℚ)*(a:ℚ)/(t:ℚ) = (p:ℚ)+v := by
    have haq : 60*(a:ℚ) = 3*(p:ℚ)*(R:ℚ)*(G:ℚ)+10*(R:ℚ)+20 := by exact_mod_cast ha
    rw [htq]
    dsimp [v]
    field_simp
    linear_combination haq
  obtain ⟨h1,h2⟩ := stable_residual hr hb hlo hhi hvp hvb
  rw [← heq] at h1 h2
  have he : (20*(r:ℚ)*(a:ℚ)/(t:ℚ))^2/(400*(r:ℚ)) = (r:ℚ)*(a:ℚ)^2/(t:ℚ)^2 := by
    field_simp
    ring
  rw [he] at h1 h2
  have hJ : 37*r-1-z+1+z = 37*r := by omega
  have hJq : ((37*r-1-z:ℕ):ℚ)+1+(z:ℚ) = 37*(r:ℚ) := by exact_mod_cast hJ
  have lowq : ((37*r-1-z:ℕ):ℚ) ≤ (r:ℚ)*(a:ℚ)^2/(t:ℚ)^2 := by linarith
  have hiq : (r:ℚ)*(a:ℚ)^2/(t:ℚ)^2 < (((37*r-1-z:ℕ):ℚ)+1) := by linarith
  have low := (le_div_iff₀ (sq_pos_of_pos htp)).mp lowq
  have hi := (div_lt_iff₀ (sq_pos_of_pos htp)).mp hiq
  constructor
  · exact_mod_cast low
  · exact_mod_cast hi

#print axioms realize_quotient

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
/-- An offset whose square has integer part 36 at the normalized scale.
The other fields retain the high complement and the leading lower prefix. -/
theorem offset_exists (K L g : ℕ) (hL : 3 ≤ L) (hg : 2 ≤ g) :
    ∃ a z : ℕ, let t := 10^(K+L+g)
      0 < a ∧ a < 7*t ∧ a^2/t^2 = 36 ∧
      z < 10^K ∧ onlySmallDigits z ∧
      a^2/10^(K+2*L+2*g) = 37*10^K-1-z ∧
      onlySmallDigits (20*a-37) ∧ (∀ i < L, 6 ≤ (a^2/10^i)%10) := by
  obtain ⟨p,z,hp,hz,hzr,hpl,hpu,hcl,hcu⟩ := prefix_exists K
  let r := 10^K
  let R := 10^L
  let G := 10^g
  let t := 10^(K+L+g)
  let u := L-3
  let w := 5*10^(g-2)*p
  let a₀ := 1500*ones u+167
  let a := w*R+a₀
  have eL : L = u+3 := by dsimp [u]; omega
  have eg : g = (g-2)+2 := by omega
  have hR1000 : 1000 ≤ R := Nat.pow_le_pow_right (n:=10) (i:=3) (by decide) hL
  have hG100 : 100 ≤ G := Nat.pow_le_pow_right (n:=10) (i:=2) (by decide) hg
  have hr : 0 < r := by dsimp [r]; positivity
  have ht : t = r*R*G := by dsimp only [t,r,R,G]; rw [← pow_add, ← pow_add]
  have htp : 0 < t := by dsimp [t]; positivity
  have hR : R = 9000*ones u+1000 := by
    dsimp only [R]
    rw [eL, pow_add, radix u]
    ring
  have hG : 20*w = G*p := by
    dsimp only [w,G]
    conv_rhs => rw [eg,pow_add]
    ring
  have ha₀ : 6*a₀ = R+2 := by rw [hR]; dsimp [a₀]; ring
  have ha : 60*a = 3*p*R*G+10*R+20 := by
    calc
      60*a = 3*(20*w)*R+10*(6*a₀) := by dsimp [a]; ring
      _ = _ := by rw [hG,ha₀]; ring
  let J := 37*r-1-z
  obtain ⟨h1,h2⟩ := realize_quotient hr hR1000 hG100 ht ha hpu hcl hcu hzr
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
    have hd : (G*p+3)/100 = 10^(g-2)*p := by
      change (10^g*p+3)/100 = _
      have hex : (10:ℕ)^g = 100*10^(g-2) := by
        change 10^g = 10^2*10^(g-2)
        rw [← pow_add]
        apply congrArg ((10:ℕ)^·)
        omega
      rw [hex, mul_assoc, add_comm, Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt (by decide), zero_add]
    intro i
    by_cases hi : i < 2
    · have hmod : (G*p+3)%100 = 3 := by
        have hDvd : 100 ∣ G := by
          change (10:ℕ)^2 ∣ 10^g
          exact Nat.pow_dvd_pow 10 (by omega)
        rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left hDvd p)]
      have h := digit_below_mod (x := G*p+3) (k := 2) hi
      change (((G*p+3)%100)/10^i)%10 = _ at h
      rw [hmod] at h
      rw [← h]
      interval_cases i <;> decide
    · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (by omega : 2 ≤ i)
      rw [pow_add, ← Nat.div_div_eq_div_mul]
      change (((G*p+3)/100)/10^j)%10 ≤ 3
      rw [hd]
      by_cases hj : j < g-2
      · rw [Nat.mul_comm]
        have h := digit_add_block (x:=0) (h:=p) hj
        simp only [zero_add, Nat.zero_div, Nat.zero_mod] at h
        rw [h]
        decide
      · obtain ⟨i,hi⟩ := Nat.exists_eq_add_of_le (show g-2 ≤ j by omega)
        rw [hi,pow_add, ← Nat.div_div_eq_div_mul, Nat.mul_comm (10^(g-2)) p,
          Nat.mul_div_cancel _ (by positivity)]
        exact hp i
  have hB : 20*a-37 = (G*p+3)*R + (303+3*ones u*1000) := by
    have h₀ : 20*a₀ = 3*R+340+3*ones u*1000 := by rw [hR]; dsimp [a₀]; ring
    have e : 20*a = (G*p+3)*R+340+3*ones u*1000 := by
      calc
        20*a = (20*w)*R+20*a₀ := by dsimp [a]; ring
        _ = _ := by rw [hG,h₀]; ring
    rw [e]
    omega
  have htBlt : 303+3*ones u*1000 < R := by omega
  have haSq : a₀^2 = (889+(8*ones u)*1000)+(250*ones u+27)*10^L := by
    change _ = _ + _ * R
    rw [hR]
    dsimp [a₀]
    ring
  refine ⟨a,z,aPos,aBound,hm,hzr,hz,hJ,?_,?_⟩
  · intro i
    rw [hB, add_comm]
    by_cases hi : i < L
    · change ((303+3*ones u*1000+(G*p+3)*10^L)/10^i)%10 ≤ 3
      rw [digit_add_block hi]
      by_cases h : 3 ≤ i
      · rw [digit_concat 3 u 303 i (by decide) (by decide) h (by omega)]
      · have hi3 : i < 3 := by omega
        rw [show 1000 = (10:ℕ)^3 by decide, digit_add_block hi3]
        interval_cases i <;> decide
    · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (by omega : L ≤ i)
      rw [pow_add, ← Nat.div_div_eq_div_mul]
      change (((303+3*ones u*1000+(G*p+3)*R)/R)/10^j)%10 ≤ 3
      rw [Nat.add_mul_div_right _ _ (by dsimp [R]; positivity),
        Nat.div_eq_of_lt htBlt, zero_add]
      exact hSmall j
  · intro i hi
    have es : a^2 = a₀^2+(w^2*R+2*w*a₀)*10^L := by change _ = _ + _ * R; dsimp [a]; ring
    rw [es, digit_add_block hi]
    rw [haSq, digit_add_block hi]
    by_cases h : 3 ≤ i
    · rw [digit_concat 8 u 889 i (by decide) (by decide) h (by omega)]
      decide
    · have hi3 : i < 3 := by omega
      rw [show 1000 = (10:ℕ)^3 by decide, digit_add_block hi3]
      interval_cases i <;> decide

#print axioms offset_exists

/-- A witness passing the three separated windows of the actual square, for
every admissible pair K,L and every sufficiently large digit length. -/
theorem separated_windows (K L n : ℕ) (hL : 3 ≤ L) (hn : K+L+2 ≤ n) :
    ∃ x : ℕ, 10^(2*n) ≤ x ∧ x < 10^(2*n+1) ∧ 10*yangEven n+6 < x ∧
      (∀ i < 2*n+2, 6 ≤ (x^2/10^(2*n+i))%10) ∧
      (∀ i < K, 6 ≤ (x^2/10^(2*n-K+i))%10) ∧
      (∀ i < L, 6 ≤ (x^2/10^i)%10) := by
  let g := n-K-L
  have hg : 2 ≤ g := by dsimp [g]; omega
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

/-- Smallest allowed boundary K=0, L=3, n=5. -/
example : let x := 99999394833
    10^10 ≤ x ∧ x < 10^11 ∧ 10*yangEven 5+6 < x ∧
    x^2/10^10 = 999987896696 ∧ x^2%10^10 = 6227097889 ∧
    x^2%1000 = 889 ∧ (x^2/10^8)%10 = 2 := by
  decide +kernel

end YangOddWindow
