import Std

/-!
A numerical certificate for the sixteen-ray construction for Erdős 657, R1.H2.
The two-ray idea is due to @perturbedmuffin, formalized by @vailKAKO (desk note 649713).
This file treats the indices and the count. The Euclidean argument is in README.md.
-/
namespace SixteenRays

/-- Count indices in [0,r) outside residue c mod 8. -/
def kept (c : Nat) : Nat → Nat
  | 0 => 0
  | r+1 => kept c r + if r % 8 = c then 0 else 1

theorem kept_bounds (c r : Nat) (hc : c < 8) :
    kept c r ≤ r ∧ r ≤ kept c r + (r + 7 - c) / 8 := by
  induction r with
  | zero => simp [kept]
  | succ r ih =>
    rw [kept]
    split <;> omega

/-- In a row of length r, use pairs (i,r-1-i), possibly reflected in n-1. -/
def good (r : Nat) := kept ((r-1)/2 % 8) r

theorem cross (r i : Nat) (hi : i < r) (h : i % 8 ≠ (r-1)/2 % 8) :
    i % 16 ≠ (r-1-i) % 16 := by omega

theorem cross_reflected (n r i : Nat) (hr : r ≤ n) (hi : i < r)
    (h : i % 8 ≠ (r-1)/2 % 8) :
    (n-1-i) % 16 ≠ (n-1-(r-1-i)) % 16 := by omega

/-- Each retained edge loses at most itself and its reversal. -/
def row (r : Nat) := good r * (good r - 2)

theorem row_bound (r : Nat) : 49*r^2 ≤ 64*row r + 233*r := by
  have ⟨le, lo⟩ := kept_bounds ((r-1)/2 % 8) r (by omega)
  change good r ≤ r at le
  have h : 7*r ≤ 8*good r + 7 := by unfold good; omega
  have h' : 7*r ≤ 8*(good r - 2) + 23 := by omega
  have a := Nat.mul_le_mul_right (7*r) h
  have b := Nat.mul_le_mul_left (8*good r) h'
  unfold row
  grind

/-- Row lengths are 1,...,n,...,1. The zero-length row contributes nothing. -/
def lower : Nat → Nat
  | 0 => 0
  | n+1 => lower n + row n + row (n+1)

theorem total_bound (n : Nat) : 49*(2*n^3+n) ≤ 192*lower n + 699*n^2 := by
  induction n with
  | zero => simp [lower]
  | succ n ih =>
    rw [lower]
    have a := row_bound n
    have b := row_bound (n+1)
    grind

theorem beats_half (n : Nat) (hn : 350 ≤ n) : n^3 < 2*lower n := by
  have h := total_bound n
  have b := Nat.mul_le_mul_right (n^2) hn
  grind


/-- The arithmetic obstruction to three distinct collinear radii forming
an arithmetic progression. The displayed equality expands
(b - c)² = 8 (n² + a) (b + c - 2a) over the integers. -/
theorem midpoint (n a b c : Nat) (hb : b < n) (hc : c < n)
    (h : b^2 + c^2 + 16*(n^2+a)*a = 2*b*c + 8*(n^2+a)*(b+c)) :
    b = c := by
  have hb' := Nat.pow_lt_pow_left hb (by decide : 2 ≠ 0)
  have hc' := Nat.pow_lt_pow_left hc (by decide : 2 ≠ 0)
  have strict (x y : Nat) (hxy : x < y) : 2*x*y < x^2 + y^2 := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hxy
    grind
  apply Classical.byContradiction
  intro hne
  have hsq : 2*b*c < b^2 + c^2 := by
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · exact strict b c hlt
    · rw [Nat.add_comm (b^2), Nat.mul_assoc, Nat.mul_comm b, ← Nat.mul_assoc]
      exact strict c b hgt
  have he : b+c = 2*a := by
    rcases Nat.lt_trichotomy (b+c) (2*a) with hl | he | hg
    · have hmul := Nat.mul_le_mul_left (8*(n^2+a)) (Nat.succ_le_of_lt hl)
      grind
    · exact he
    · have hmul := Nat.mul_le_mul_left (8*(n^2+a)) (Nat.succ_le_of_lt hg)
      grind
  have eq := congrArg (fun x => 8*(n^2+a)*x) he
  grind

/-- Count possible second indices after additionally omitting i and j. -/
def partners (c i j : Nat) : Nat → Nat
  | 0 => 0
  | r+1 => partners c i j r + if r % 8 = c ∨ r = i ∨ r = j then 0 else 1

theorem partner_bound (c i j r : Nat) :
    kept c r ≤ partners c i j r + (if i < r then 1 else 0) + (if j < r then 1 else 0) := by
  induction r with
  | zero => simp [kept]
  | succ r ih =>
    rw [kept, partners]
    grind

/-- For the row of length r, process its first k possible first indices. -/
def countRow (r : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => countRow r k +
      if k % 8 = (r-1)/2 % 8 then 0 else partners ((r-1)/2 % 8) k (r-1-k) r

theorem counted (r k : Nat) :
    kept ((r-1)/2 % 8) k * (good r - 2) ≤ countRow r k := by
  induction k with
  | zero => simp [kept, countRow]
  | succ k ih =>
    rw [kept, countRow, Nat.add_mul]
    apply Nat.add_le_add ih
    split
    · simp
    · rw [Nat.one_mul]
      have h := partner_bound ((r-1)/2 % 8) k (r-1-k) r
      unfold good
      split at h <;> split at h <;> omega

/-- Count the selected pairs, using the same index test after reflection. -/
def selected : Nat → Nat
  | 0 => 0
  | n+1 => selected n + countRow n n + countRow (n+1) (n+1)

theorem selected_bound (n : Nat) : lower n ≤ selected n := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ n ih =>
    rw [lower, selected]
    exact Nat.add_le_add (Nat.add_le_add ih (counted n n)) (counted (n+1) (n+1))

theorem counterfamily (n : Nat) (hn : 350 ≤ n) : n^3 < 2*selected n :=
  Nat.lt_of_lt_of_le (beats_half n hn) (Nat.mul_le_mul_left 2 (selected_bound n))

end SixteenRays

#print axioms SixteenRays.midpoint
#print axioms SixteenRays.cross
#print axioms SixteenRays.cross_reflected
#print axioms SixteenRays.counterfamily
