import Target
import Attaining0A9F
import Witness

theorem wishpool_solution : wishpool_target_prop := by
  constructor
  · exact ZeroA9F.quarter_mem_frozen_ratios
  · rintro _ ⟨A, B, hA, hB, harea, rfl⟩
    exact ZeroA9F.universal_area_ratio A B hA hB harea
