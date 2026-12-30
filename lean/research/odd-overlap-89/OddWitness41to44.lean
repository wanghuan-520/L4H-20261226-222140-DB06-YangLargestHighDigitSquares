import Target
import Mathlib.Tactic

def proposedOddRoot (n : Nat) : Nat :=
  let t := 10 ^ n
  10 * (t*t - (5*t+1)/3) + 6

def checkedAdmissible (d x : Nat) : Bool :=
  decide (10 ^ (d-1) ≤ x) && decide (x < 10^d) && decide (x*x < 10^(2*d)) &&
  (List.range (2*d)).all (fun i => !(decide (10^i ≤ x*x)) || decide (5 < (x*x / 10^i) % 10))

def admissible (d x : Nat) : Prop :=
  10 ^ (d-1) ≤ x ∧ x < 10^d ∧
    ∀ i : Nat, 10^i ≤ x*x → 5 < (x*x / 10^i) % 10

theorem checkedAdmissible_works (d x : Nat) (h : checkedAdmissible d x = true) :
    admissible d x := by
  simp only [checkedAdmissible, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨lower, upper⟩, squareUpper⟩, allDigits⟩ := h
  refine ⟨lower, upper, ?_⟩
  intro i present
  have bound : i < 2*d := by
    by_cases below : i < 2*d
    · exact below
    · have power : 10^(2*d) ≤ 10^i := Nat.pow_le_pow_right (by decide) (by omega)
      omega
  have dig := List.all_eq_true.mp allDigits i (List.mem_range.mpr bound)
  simpa [present] using dig

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 40000 in
theorem rangeWitness :
    (List.range 4).all (fun i => checkedAdmissible (2*(i+41)+1) (proposedOddRoot (i+41))) = true := by
  decide +kernel

theorem proposedAdmissible (n : Nat) (lo : 41 ≤ n) (hi : n ≤ 44) :
    admissible (2*n+1) (proposedOddRoot n) := by
  have m : n-41 ∈ List.range 4 := List.mem_range.mpr (by omega)
  have h := List.all_eq_true.mp rangeWitness (n-41) m
  rw [Nat.sub_add_cancel lo] at h
  exact checkedAdmissible_works _ _ h

#print axioms proposedAdmissible

theorem frozenOddCandidate (n : Nat) (lo : 41 ≤ n) (hi : n ≤ 44) :
    yangAdmissible (2*n+1) (10*yangEven n+6) := by
  have hw := proposedAdmissible n lo hi
  have hpow : 100^n = 10^n*10^n := by
    rw [show (100 : Nat) = 10*10 by decide, Nat.mul_pow]
  simpa [admissible, proposedOddRoot, yangAdmissible, yangEven, hpow, pow_two] using hw

#print axioms frozenOddCandidate
