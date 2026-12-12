import Euclidean
import OMAReductions.R_Erdos657_erdos_657_variants_higher_dim_R1

/-! Exact threshold for the multiplier in the nonparallel part of Erdős 657 R1.
The imported H2 is the project's own merged definition. -/

namespace SixteenRays
open Finset
open scoped EuclideanGeometry Classical

theorem free_iff_pinned {k : ℕ} (A : Finset (ℝ^k)) :
    (A : Set (ℝ^k)).IsIsoscelesFree ↔ pinned dist A := by
  constructor
  · intro h x hx y hy z hz hxy hxz eq
    by_contra hyz
    exact h hx hy hz hxy hyz hxz (Or.inr (Or.inr ((dist_comm z x).trans eq.symm)))
  · intro h x hx y hy z hz hxy hyz hxz iso
    rcases iso with e | e | e
    · exact hxz (h y hy x hx z hz hxy.symm hyz ((dist_comm y x).trans e))
    · exact hxy (h z hz y hy x hx hyz.symm hxz.symm ((dist_comm z y).trans e)).symm
    · exact hyz (h x hx z hz y hy hxz hxy ((dist_comm x z).trans e)).symm

theorem counterexample (n : ℕ) (hn : 350 ≤ n) :
    ∃ A : Finset (ℝ^16), A.card = n ∧ (A : Set (ℝ^16)).IsIsoscelesFree ∧
      n ^ 3 < 2 * energy dist A :=
  ⟨family n, family_card n, (free_iff_pinned _).mpr (pinned_family n), beats_cubic n hn⟩

/-- The nonparallel estimate holds for a fixed multiplier exactly when it is at most 1. -/
theorem sharp (t : ℕ) :
    (∀ k : ℕ, 1 ≤ k → ∃ N : ℕ, ∀ A : Finset (ℝ^k), N ≤ A.card →
      (A : Set (ℝ^k)).IsIsoscelesFree → t * energy dist A ≤ A.card ^ 3) ↔ t ≤ 1 := by
  constructor
  · intro h
    obtain ⟨N, hN⟩ := h 16 (by decide)
    obtain ⟨A, hcard, hfree, hbig⟩ := counterexample (N + 350) (by omega)
    have hsmall := hN A (by omega) hfree
    rw [hcard] at hsmall
    by_contra! h₂
    exact (Nat.not_lt.mpr ((Nat.mul_le_mul_right _ (show 2 ≤ t by omega)).trans hsmall)) hbig
  · intro ht k _
    refine ⟨0, ?_⟩
    intro A _ hf
    calc
      t * energy dist A ≤ 1 * energy dist A := Nat.mul_le_mul_right _ ht
      _ = energy dist A := one_mul _
      _ ≤ A.card ^ 2 * (A.card - 1) := upper dist _ ((free_iff_pinned A).mp hf)
      _ ≤ A.card ^ 2 * A.card := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
      _ = A.card ^ 3 := (pow_succ _ 2).symm

end SixteenRays

theorem OMA.disproof : ¬ OMA.R_Erdos657_erdos_657_variants_higher_dim_R1.H2 := by
  intro h
  have ht := (SixteenRays.sharp 2).mp (fun k hk => h k hk 2)
  exact (by decide : ¬ (2 : ℕ) ≤ 1) ht

#print axioms SixteenRays.counterexample
#print axioms SixteenRays.sharp
#print axioms OMA.disproof
