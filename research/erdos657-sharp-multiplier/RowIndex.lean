import CollisionBound
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! The recursive certificate counts actual pairs, with distinct encodings. -/

namespace SixteenRays
open Finset

abbrev PairSlot := Σ _ : ℕ, ℕ
abbrev Tag := ℕ × Bool
abbrev Ticket := Σ _ : Tag, PairSlot

/-- After fixing a row and its first edge, choose the second edge. -/
def choices (c i j r : ℕ) :=
  (range r).filter fun k => ¬ (k % 8 = c ∨ k = i ∨ k = j)

theorem choices_card (c i j r : ℕ) : (choices c i j r).card = partners c i j r := by
  induction r with
  | zero => simp [choices, partners]
  | succ r ih =>
    unfold choices at *
    rw [range_add_one, filter_insert, partners]
    split <;> simp_all [mem_filter]
    assumption

def slots (r k : ℕ) : Finset PairSlot :=
  (range k).sigma fun i => if i % 8 = (r - 1) / 2 % 8 then ∅
    else choices ((r - 1) / 2 % 8) i (r - 1 - i) r

theorem slots_card (r k : ℕ) : (slots r k).card = countRow r k := by
  induction k with
  | zero => simp [slots, countRow]
  | succ k ih =>
    simp only [slots, card_sigma, sum_range_succ, countRow] at ih ⊢
    rw [ih]
    split <;> simp [choices_card]

/-- At each k there is an ascending row of width k+1 and a reflected row of width k. -/
def width (u : Tag) : ℕ := if u.2 then u.1 else u.1 + 1
def tickets (n : ℕ) : Finset Ticket :=
  ((range n) ×ˢ ({true, false} : Finset Bool)).sigma fun u => slots (width u) (width u)

theorem tickets_card (n : ℕ) : (tickets n).card = selected n := by
  induction n with
  | zero => simp [tickets, selected]
  | succ n ih =>
    simp only [tickets, card_sigma, sum_product, sum_range_succ, selected] at ih ⊢
    rw [ih]
    simp [slots_card, width, Nat.add_assoc]

/-- Recover the two within-row indices and all their constraints. -/
theorem valid {n : ℕ} {u : Tag} {i j : ℕ} (h : (⟨u, ⟨i, j⟩⟩ : Ticket) ∈ tickets n) :
    u.1 < n ∧ i < width u ∧ j < width u ∧
    i % 8 ≠ (width u - 1) / 2 % 8 ∧ j % 8 ≠ (width u - 1) / 2 % 8 ∧
    j ≠ i ∧ j ≠ width u - 1 - i := by
  simp only [tickets, mem_sigma, mem_product, mem_range, slots] at h
  obtain ⟨⟨h₁, _⟩, h₂, h₃⟩ := h
  split at h₃
  · simp at h₃
  · simp only [choices, mem_filter, mem_range, not_or] at h₃
    exact ⟨h₁, h₂, h₃.1, by assumption, h₃.2⟩

def label (n : ℕ) (u : Tag) (i : ℕ) : ℕ := if u.2 then n - 1 - i else i
def mate (u : Tag) (i : ℕ) : ℕ := width u - 1 - i

theorem label_inj {n i j : ℕ} {u : Tag} (hu : u.1 < n)
    (hi : i < width u) (hj : j < width u) (h : label n u i = label n u j) : i = j := by
  rcases u with ⟨k, _ | _⟩ <;> simp [label, width] at * <;> omega

theorem labels {n i : ℕ} {u : Tag} (hu : u.1 < n) (hi : i < width u)
    (h : i % 8 ≠ (width u - 1) / 2 % 8) :
    label n u i < n ∧ label n u (mate u i) < n ∧
    label n u i % 16 ≠ label n u (mate u i) % 16 := by
  rcases u with ⟨k, _ | _⟩ <;> simp only [label, mate, width, Bool.false_eq_true, ↓reduceIte] at *
  · exact ⟨by omega, by omega, cross _ _ hi h⟩
  · exact ⟨by omega, by omega, cross_reflected n _ _ (by omega) hi h⟩

theorem same_sum {n i j : ℕ} {u : Tag} (hu : u.1 < n) (hi : i < width u) (hj : j < width u) :
    label n u i + label n u (mate u i) = label n u j + label n u (mate u j) := by
  rcases u with ⟨k, _ | _⟩ <;> simp [label, mate, width] at * <;> omega

theorem recover_tag {n i j : ℕ} {u v : Tag} (hu : u.1 < n) (hv : v.1 < n)
    (hi : i < width u) (hj : j < width v)
    (h : label n u i = label n v j) (h' : label n u (mate u i) = label n v (mate v j)) :
    u = v := by
  rcases u with ⟨k, _ | _⟩ <;> rcases v with ⟨l, _ | _⟩ <;>
    simp [label, mate, width] at * <;> omega

end SixteenRays
