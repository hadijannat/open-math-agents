import Edges
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
The two perpendicular rays of perturbedmuffin and vailKAKO are replaced by 16.
The squared radii now have the integer offset n². The arithmetic obstruction in
CollisionBound rules out same-ray midpoints without an irrationality hypothesis.
-/

namespace SixteenRays
open Finset
open scoped Classical
noncomputable section

abbrev Space := EuclideanSpace ℝ (Fin 16)
def axis (i : ℕ) : Fin 16 := ⟨i % 16, by omega⟩
def rad (n i : ℕ) : ℝ := Real.sqrt ((n : ℝ)^2 + i)
def point (n i : ℕ) : Space := EuclideanSpace.single (axis i) (rad n i)
def family (n : ℕ) : Finset Space := (range n).image (point n)

theorem rad_sq (n i : ℕ) : rad n i ^ 2 = (n : ℝ)^2 + i :=
  Real.sq_sqrt (by positivity)

theorem rad_lo (n i : ℕ) : (n : ℝ) ≤ rad n i :=
  Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (by positivity))

theorem rad_inj (n : ℕ) : Function.Injective (rad n) := by
  intro i j h
  have e := congrArg (fun x : ℝ => x ^ 2) h
  rw [rad_sq, rad_sq] at e
  exact_mod_cast add_left_cancel e

theorem point_norm (n i : ℕ) : ‖point n i‖ = rad n i := by
  have h : 0 ≤ rad n i := Real.sqrt_nonneg _
  simp [point, EuclideanSpace.single, Real.norm_eq_abs, abs_of_nonneg h]

theorem point_inj (n : ℕ) : Function.Injective (point n) := by
  intro i j h
  apply rad_inj n
  rw [← point_norm, ← point_norm, h]

theorem family_card (n : ℕ) : (family n).card = n := by
  rw [family, card_image_of_injective _ (point_inj n), card_range]

theorem distance_sq (n i j : ℕ) :
    dist (point n i) (point n j) ^ 2 =
      if i % 16 = j % 16 then (rad n i - rad n j)^2 else rad n i ^ 2 + rad n j ^ 2 := by
  rw [dist_eq_norm, norm_sub_sq_real, point_norm, point_norm]
  have h : axis i = axis j ↔ i % 16 = j % 16 := Fin.ext_iff
  unfold point
  simp only [EuclideanSpace.inner_single_left, PiLp.single_apply, h]
  split <;> simp
  ring

/-- A same-ray tie forces an integral multiple of 8(n²+a) between 0 and n². -/
theorem midpoint_real {n a b c : ℕ} (hb : b < n) (hc : c < n)
    (h : rad n b + rad n c = 2 * rad n a) : b = c := by
  have hd : (rad n b - rad n c)^2 = 2 * ((b : ℝ) + c - 2*a) := by
    nlinarith only [rad_sq n a, rad_sq n b, rad_sq n c, congrArg (fun x : ℝ => x^2) h]
  have he : (b : ℝ) - c = 2 * rad n a * (rad n b - rad n c) := by
    rw [← h]
    nlinarith only [rad_sq n b, rad_sq n c]
  have hf : ((b : ℝ) - c)^2 = 8 * ((n : ℝ)^2 + a) * (b + (c : ℝ) - 2*a) := by
    rw [he, mul_pow, mul_pow, rad_sq, hd]
    ring
  apply midpoint n a b c hb hc
  have eg : (b : ℝ)^2 + (c : ℝ)^2 + 16 * ((n : ℝ)^2 + a) * a =
      2 * b * (c : ℝ) + 8 * ((n : ℝ)^2 + a) * (b + (c : ℝ)) := by
    linarith only [hf]
  exact_mod_cast eg

theorem same_lt_cross {n a b c : ℕ} (hb : b < n) :
    (rad n a - rad n b)^2 < rad n a ^ 2 + rad n c ^ 2 := by
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hc : (0 : ℝ) ≤ c := by positivity
  have hbn : (b : ℝ) < n := by exact_mod_cast hb
  have hp := mul_le_mul (rad_lo n a) (rad_lo n b) (by positivity)
    (show 0 ≤ rad n a from Real.sqrt_nonneg _)
  nlinarith only [hn, hc, hbn, hp, rad_sq n b, rad_sq n c]

theorem pinned_labels {n a b c : ℕ} (hb : b < n) (hc : c < n)
    (h : dist (point n a) (point n b) = dist (point n a) (point n c)) : b = c := by
  have h' := congrArg (fun x : ℝ => x^2) h
  rw [distance_sq, distance_sq] at h'
  split at h' <;> split at h'
  · rcases sq_eq_sq_iff_eq_or_eq_neg.mp h' with e | e
    · exact rad_inj n (by linarith only [e])
    · exact midpoint_real (a := a) hb hc (by linarith only [e])
  · exact False.elim ((same_lt_cross hb).ne h')
  · exact False.elim ((same_lt_cross hc).ne h'.symm)
  · rw [rad_sq n b, rad_sq n c] at h'
    exact_mod_cast add_left_cancel (add_left_cancel h')

theorem pinned_family (n : ℕ) : pinned dist (family n) := by
  intro x hx y hy z hz _ _ h
  obtain ⟨a, _, rfl⟩ := mem_image.mp hx
  obtain ⟨b, hb, rfl⟩ := mem_image.mp hy
  obtain ⟨c, hc, rfl⟩ := mem_image.mp hz
  exact congrArg (point n) (pinned_labels (mem_range.mp hb) (mem_range.mp hc) h)

theorem same_length (n a b c d : ℕ) (hab : a % 16 ≠ b % 16) (hcd : c % 16 ≠ d % 16)
    (h : a + b = c + d) : dist (point n a) (point n b) = dist (point n c) (point n d) := by
  apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
  rw [distance_sq, distance_sq, if_neg hab, if_neg hcd]
  simp only [rad_sq]
  have e : (a : ℝ) + b = c + (d : ℝ) := by exact_mod_cast h
  linarith only [e]

/-- The sole positive coordinate of the displacement determines the initial point. -/
theorem direction {n : ℕ} (hn : 0 < n) (a b c d : ℕ) (hab : a % 16 ≠ b % 16)
    (hcd : c % 16 ≠ d % 16) (e : point n a - point n b = point n c - point n d) : a = c := by
  have ab : axis a ≠ axis b := fun h => hab (congrArg Fin.val h)
  have cd : axis c ≠ axis d := fun h => hcd (congrArg Fin.val h)
  have v := congrArg (fun x : Space => x (axis a)) e
  simp only [PiLp.sub_apply, point, EuclideanSpace.single, PiLp.single_apply,
    ↓reduceIte, if_neg ab, sub_zero] at v
  by_cases ac : axis a = axis c
  · have ad : axis a ≠ axis d := ac ▸ cd
    rw [if_pos ac, if_neg ad, sub_zero] at v
    exact rad_inj n v
  · have hp : (0 : ℝ) < n := by exact_mod_cast hn
    rw [if_neg ac] at v
    split at v <;> linarith only [v, hp, rad_lo n a, rad_lo n d]

theorem beats_cubic (n : ℕ) (hn : 350 ≤ n) : n ^ 3 < 2 * energy dist (family n) :=
  (counterfamily n hn).trans_le (Nat.mul_le_mul_left 2
    (lower_energy dist n (point n) (point_inj n) (same_length n) (direction (by omega))))

end
end SixteenRays
