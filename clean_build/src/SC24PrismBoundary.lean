import SC24UniversalPrism

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option maxHeartbeats 4000000
set_option maxRecDepth 30000
open scoped BigOperators

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC24.Universal

theorem defect_zero : defect 0 = 0 := by
  norm_num [defect, diagonal, alexanderWhitneyDiagonal, subsets,
    shuffleSign, shuffleCell, horizontalBefore, List.range_succ]

theorem boundary_defect_one : boundary (defect 1) = faceSum 1 (defect 0) := by
  norm_num [defect, diagonal, alexanderWhitneyDiagonal, subsets,
    shuffleSign, shuffleCell, horizontalBefore, List.range_succ,
    faceSum, Finset.sum_range_succ, faceVertex, mapVertices_simplex,
    boundaryCell, cone_simplex, map_sub, map_add, map_neg, map_zsmul] <;> abel

theorem boundary_defect_two : boundary (defect 2) = faceSum 2 (defect 1) := by
  norm_num [defect, diagonal, alexanderWhitneyDiagonal, subsets,
    shuffleSign, shuffleCell, horizontalBefore, List.range_succ,
    faceSum, Finset.sum_range_succ, faceVertex, mapVertices_simplex,
    boundaryCell, cone_simplex, map_sub, map_add, map_neg, map_zsmul] <;> abel

theorem boundary_defect_three : boundary (defect 3) = faceSum 3 (defect 2) := by
  norm_num [defect, diagonal, alexanderWhitneyDiagonal, subsets,
    shuffleSign, shuffleCell, horizontalBefore, List.range_succ,
    faceSum, Finset.sum_range_succ, faceVertex, mapVertices_simplex,
    boundaryCell, cone_simplex, map_sub, map_add, map_neg, map_zsmul] <;> abel

theorem boundary_defect_four : boundary (defect 4) = faceSum 4 (defect 3) := by
  norm_num [defect, diagonal, alexanderWhitneyDiagonal, subsets,
    shuffleSign, shuffleCell, horizontalBefore, List.range_succ,
    faceSum, Finset.sum_range_succ, faceVertex, mapVertices_simplex,
    boundaryCell, cone_simplex, map_sub, map_add, map_neg, map_zsmul] <;> abel

end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC24.Universal
