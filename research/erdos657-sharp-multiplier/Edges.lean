import RowIndex
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Counting ordered pairs of edges. Only the last file needs the Euclidean metric. -/
namespace SixteenRays
open Finset
open scoped Classical
noncomputable section

variable {X R : Type} [AddGroup X] [DecidableEq X] [DecidableEq R]
variable (D : X → X → R)

abbrev Edge (X : Type) := X × X
abbrev Pair (X : Type) := Edge X × Edge X

def edges (A : Finset X) (d : R) : Finset (Edge X) :=
  A.offDiag.filter fun e => D e.1 e.2 = d

def collisions (A : Finset X) (d : R) : Finset (Pair X) :=
  ((edges D A d) ×ˢ (edges D A d)).filter fun p =>
    ¬ (p.1.1 - p.1.2 = p.2.1 - p.2.2 ∨ p.1.1 - p.1.2 = p.2.2 - p.2.1)

def energy (A : Finset X) : ℕ :=
  ∑ d ∈ A.offDiag.image (fun e => D e.1 e.2), (collisions D A d).card

/-- At each vertex, distinct other vertices must have distinct distances. -/
def pinned (A : Finset X) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, x ≠ y → x ≠ z → D x y = D x z → y = z

theorem upper (A : Finset X) (h : pinned D A) :
    energy D A ≤ A.card ^ 2 * (A.card - 1) := by
  have he (d : R) : (edges D A d).card ≤ A.card := by
    refine card_le_card_of_injOn Prod.fst ?_ ?_
    · intro p hp
      exact (mem_offDiag.mp (mem_filter.mp hp).1).1
    · rintro ⟨x, y⟩ hxy ⟨z, w⟩ hzw (e : x = z)
      subst z
      obtain ⟨ha, he⟩ := mem_filter.mp hxy
      obtain ⟨hb, hf⟩ := mem_filter.mp hzw
      obtain ⟨hx, hy, hn⟩ := mem_offDiag.mp ha
      obtain ⟨_, hw, hm⟩ := mem_offDiag.mp hb
      exact Prod.ext rfl (h x hx y hy w hw hn hm (he.trans hf.symm))
  let S := A.offDiag.image fun e => D e.1 e.2
  have hs : ∑ d ∈ S, (edges D A d).card = A.offDiag.card :=
    (card_eq_sum_card_image (fun e => D e.1 e.2) A.offDiag).symm
  calc
    energy D A ≤ ∑ d ∈ S, A.card * (edges D A d).card := by
      apply sum_le_sum
      intro d _
      unfold collisions
      refine (card_filter_le _ _).trans ?_
      rw [card_product]
      exact Nat.mul_le_mul_right _ (he d)
    _ = _ := by
      rw [← mul_sum, hs, offDiag_card, ← Nat.mul_sub_one, ← Nat.mul_assoc, sq]

variable (n : ℕ) (P : ℕ → X)

def edgeAt (u : Tag) (i : ℕ) : Edge X :=
  (P (label n u i), P (label n u (mate u i)))

def encode (q : Ticket) : Pair X := (edgeAt n P q.1 q.2.1, edgeAt n P q.1 q.2.2)

omit [AddGroup X] [DecidableEq X] in
theorem encode_inj (hp : Function.Injective P) : Set.InjOn (encode n P) (tickets n) := by
  rintro ⟨u, i, j⟩ hx ⟨v, k, l⟩ hy e
  obtain ⟨hu, hi, hj, _⟩ := valid hx
  obtain ⟨hv, hk, hl, _⟩ := valid hy
  have a := hp (congrArg (fun p : Pair X => p.1.1) e)
  have b := hp (congrArg (fun p : Pair X => p.1.2) e)
  have c := hp (congrArg (fun p : Pair X => p.2.1) e)
  have h := recover_tag hu hv hi hk a b
  subst v
  have h₁ := label_inj hu hi hk a
  have h₂ := label_inj hu hj hl c
  rw [h₁, h₂]

/-- Every selected pair has its own entry in the sum of collision counts.
The cross-ray displacement needs to determine only the starting label.
Reversing the second edge then rules out opposite displacements too. -/
theorem lower_energy (hp : Function.Injective P)
    (hlen : ∀ a b c d, a % 16 ≠ b % 16 → c % 16 ≠ d % 16 → a + b = c + d →
      D (P a) (P b) = D (P c) (P d))
    (hdir : ∀ a b c d, a % 16 ≠ b % 16 → c % 16 ≠ d % 16 →
      P a - P b = P c - P d → a = c) :
    selected n ≤ energy D ((range n).image P) := by
  let A := (range n).image P
  let S := A.offDiag.image fun e => D e.1 e.2
  let f : Ticket → Σ _ : R, Pair X :=
    fun q => ⟨D (encode n P q).1.1 (encode n P q).1.2, encode n P q⟩
  change selected n ≤ ∑ d ∈ S, (collisions D A d).card
  rw [← tickets_card, ← card_sigma]
  refine card_le_card_of_injOn f ?_ ?_
  · rintro ⟨u, i, j⟩ h
    obtain ⟨hu, hi, hj, hri, hrj, hdiff, hrev⟩ := valid h
    obtain ⟨ha, hb, hab⟩ := labels hu hi hri
    obtain ⟨hc, hd, hcd⟩ := labels hu hj hrj
    have mem {a b : ℕ} (a' : a < n) (b' : b < n) (e : a % 16 ≠ b % 16) :
        (P a, P b) ∈ A.offDiag :=
      mem_offDiag.mpr ⟨mem_image_of_mem _ (mem_range.mpr a'),
        mem_image_of_mem _ (mem_range.mpr b'), fun t => e (congrArg (· % 16) (hp t))⟩
    have m₁ := mem ha hb hab
    have m₂ := mem hc hd hcd
    refine mem_sigma.mpr ⟨mem_image.mpr ⟨_, m₁, rfl⟩,
      mem_filter.mpr ⟨mem_product.mpr ⟨mem_filter.mpr ⟨m₁, rfl⟩,
        mem_filter.mpr ⟨m₂, (hlen _ _ _ _ hab hcd (same_sum hu hi hj)).symm⟩⟩, ?_⟩⟩
    rintro (e | e)
    · exact hdiff (label_inj hu hi hj (hdir _ _ _ _ hab hcd e)).symm
    · have h' := hdir _ _ _ _ hcd hab.symm (by
        change P (label n u i) - P (label n u (mate u i)) =
          P (label n u (mate u j)) - P (label n u j) at e
        simpa only [neg_sub] using congrArg Neg.neg e.symm)
      exact hrev (label_inj hu hj (by omega) h')
  · intro x hx y hy e
    exact encode_inj n P hp hx hy (congrArg (fun z : Σ _ : R, Pair X => z.2) e)

end
end SixteenRays
