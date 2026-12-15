import Target
import Research.DenseHierarchyLittleO

theorem wishpool_solution : wishpool_target_prop := by
  intro k hk
  exact Research.dense_adjacent_isLittleO k hk
