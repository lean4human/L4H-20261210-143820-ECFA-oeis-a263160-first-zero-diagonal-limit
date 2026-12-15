-- trureturing-ref: 5c944556f920f3b2806b458e82866ad0544e7b5b
import Target
import D5.S1.Words.LatticePaths.KotesovecA263160

open D5.S1.Words.LatticePaths.KotesovecA263160
open scoped BigOperators

private theorem a263160Target_paths_eq (d h : ℕ) : A263160Target.paths d h = paths d h := by
  classical
  have stoppingRule (w : List (A263160Target.Step d)) :
      A263160Target.FirstZero h w ↔ FirstZero h w := by
    by_cases hz : h = 0 ∨ d = 0
    · simp only [A263160Target.FirstZero, FirstZero, if_pos hz]
    · simp only [A263160Target.FirstZero, FirstZero, if_neg hz,
        A263160Target.decrements, decrements]
  unfold A263160Target.paths paths
  refine Finset.sum_congr rfl ?_
  intro t _
  let wordEquiv :
      {w : Fin t → A263160Target.Step d // A263160Target.FirstZero h (List.ofFn w)} ≃
      {w : Fin t → Step d // FirstZero h (List.ofFn w)} :=
    { toFun := fun w => ⟨w.val, (stoppingRule (List.ofFn w.val)).mp w.property⟩,
      invFun := fun w => ⟨w.val, (stoppingRule (List.ofFn w.val)).mpr w.property⟩,
      left_inv := fun _ => Subtype.ext rfl,
      right_inv := fun _ => Subtype.ext rfl }
  exact Fintype.card_congr wordEquiv

theorem wishpool_solution : wishpool_target_prop := by
  simpa only [wishpool_target_prop, A263160Target.a, a, a263160Target_paths_eq] using diagonal_limit
