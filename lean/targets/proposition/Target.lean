import Mathlib

open scoped BigOperators Topology
open Filter

abbrev A263160Target.Step (d : ℕ) := {s : Finset (Fin d) // s.Nonempty}

def A263160Target.decrements {d : ℕ} (w : List (A263160Target.Step d)) (i : Fin d) : ℕ :=
  w.countP (fun s => decide (i ∈ s.val))

def A263160Target.FirstZero {d : ℕ} (h : ℕ) (w : List (A263160Target.Step d)) : Prop :=
  if h = 0 ∨ d = 0 then w = [] else
    (∀ r < w.length, ∀ i, A263160Target.decrements (w.take r) i < h) ∧
      ∃ i, A263160Target.decrements w i = h

noncomputable def A263160Target.paths (d h : ℕ) : ℕ := by
  classical
  exact ∑ t ∈ Finset.range (d * h + 1),
    Fintype.card {w : Fin t → A263160Target.Step d // A263160Target.FirstZero h (List.ofFn w)}

noncomputable def A263160Target.a (n : ℕ) : ℕ := A263160Target.paths n n

/-- The real root limit of the diagonal first-zero path count. -/
def wishpool_target_prop : Prop :=
  Tendsto (fun n : ℕ => Real.rpow (A263160Target.a n : ℝ) (1 / (n : ℝ) ^ 2) / (n : ℝ))
    atTop (nhds (1 / Real.log 2))
