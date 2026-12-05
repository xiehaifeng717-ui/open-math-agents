import Mathlib

/-!
# A399147: Number of distinct proper side-crossing points among regular polygons inscribed in a
common circle and aligned by their side midpoints

Source: https://oeis.org/A399147
Credit: @xiehaifeng717-ui

For each `n >= 3`, `P_n` is the regular `n`-gon inscribed in the unit circle, with the polygons
rotated so that one side midpoint of each lies on the positive real axis.  A *proper crossing* is
an intersection point lying in the relative interiors of two sides of distinct polygons;
intersections at polygon vertices are not counted.  `a n` is the number of distinct proper
crossing points among the boundaries of `P_3, ..., P_n`.

The entry records two conjectures:

* no three sides belonging to distinct polygons `P_3, ..., P_n` meet at one proper crossing point
  (so the number of distinct crossing points equals the number of pairwise crossing events);
* `a n = 2 * sum_{3 <= m < k <= n} (m - [val_2 m = val_2 k] * gcd m k)`, where `val_2 r` is the
  exponent of `2` in the prime factorisation of `r`.

Both are stated below exactly as the source states them; the body stays `sorry`.
-/

namespace OMA.S_oeis_a399147

/-- The `j`-th vertex (zero based) of the regular `n`-gon inscribed in the unit circle whose side
midpoints lie at arguments `2jπ/n`: the vertices are at arguments `(2j+1)π/n`. -/
noncomputable def vertex (n j : ℕ) : ℂ :=
  Complex.exp (Complex.I * (((2 * (j : ℝ) + 1) * Real.pi) / (n : ℝ)))

/-- `x` lies in the relative interior of the segment from `a` to `b`. -/
def InOpenSegment (a b x : ℂ) : Prop :=
  ∃ t : ℝ, 0 < t ∧ t < 1 ∧ x = a + (t : ℂ) * (b - a)

/-- `x` is a proper crossing point of the `i`-th side of `P_m` and the `j`-th side of `P_k`. -/
def IsProperCrossing (m k i j : ℕ) (x : ℂ) : Prop :=
  InOpenSegment (vertex m i) (vertex m (i + 1)) x ∧
    InOpenSegment (vertex k j) (vertex k (j + 1)) x

/-- The set of proper crossing points among sides of two distinct polygons `P_m`, `P_k` with
`3 <= m < k <= n`. -/
def CrossingPoints (n : ℕ) : Set ℂ :=
  {x : ℂ | ∃ m k i j : ℕ, 3 ≤ m ∧ m < k ∧ k ≤ n ∧ i < m ∧ j < k ∧ IsProperCrossing m k i j x}

/-- `a n`: the number of distinct proper crossing points among the polygons `P_3, ..., P_n`. -/
noncomputable def a (n : ℕ) : ℕ := (CrossingPoints n).ncard

/-- The polygons whose boundary passes through `x` in the relative interior of one of their sides. -/
noncomputable def polygonsThrough (n : ℕ) (x : ℂ) : Finset ℕ := by
  classical
  exact (Finset.Icc 3 n).filter
    (fun m => ∃ j : ℕ, j < m ∧ InOpenSegment (vertex m j) (vertex m (j + 1)) x)

/-- The closed form conjectured in the entry. -/
noncomputable def expected (n : ℕ) : ℕ :=
  2 * ∑ m ∈ Finset.Icc 3 n, ∑ k ∈ Finset.Icc (m + 1) n,
    (m - (if (Nat.factorization m) 2 = (Nat.factorization k) 2 then Nat.gcd m k else 0))

theorem main :
    (∀ (n : ℕ) (x : ℂ), (polygonsThrough n x).card ≤ 2) ∧
    (∀ n : ℕ, 3 ≤ n → a n = expected n) := by
  sorry

end OMA.S_oeis_a399147
