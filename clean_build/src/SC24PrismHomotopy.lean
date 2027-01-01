import SC24PrismBoundary

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option maxHeartbeats 4000000
set_option maxRecDepth 30000
open scoped BigOperators

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC24.Universal

theorem mapVertices_comp (f g : Vertex → Vertex) (c : Chain) :
    mapVertices f (mapVertices g c) = mapVertices (f ∘ g) c := by
  induction c using FreeAbelianGroup.induction_on with
  | zero => simp
  | of s => simp [simplex, mapVertices, List.map_map]
  | neg s hs => simp [hs]
  | add a b ha hb => simp [ha, hb]

theorem faceVertex_comp (i j : ℕ) (h : i ≤ j) :
    faceVertex i ∘ faceVertex j = faceVertex (j+1) ∘ faceVertex i := by
  funext v
  apply Prod.ext <;>
    simp only [Function.comp_apply, faceVertex] <;>
    split_ifs <;> omega

theorem faceMap_comp (i j : ℕ) (h : i ≤ j) (c : Chain) :
    mapVertices (faceVertex i) (mapVertices (faceVertex j) c) =
      mapVertices (faceVertex (j+1)) (mapVertices (faceVertex i) c) := by
  rw [mapVertices_comp, mapVertices_comp, faceVertex_comp i j h]

theorem faceSum_two_one (c : Chain) : faceSum 2 (faceSum 1 c) = 0 := by
  simp only [faceSum, Finset.sum_range_succ, Finset.sum_range_zero,
    zero_add, pow_zero, one_zsmul, pow_one, neg_one_zsmul,
    map_add, map_neg, map_zero, map_zsmul]
  norm_num
  simp (disch := omega) only [faceMap_comp]
  abel

theorem faceSum_three_two (c : Chain) : faceSum 3 (faceSum 2 c) = 0 := by
  simp only [faceSum, Finset.sum_range_succ, Finset.sum_range_zero,
    zero_add, pow_zero, one_zsmul, pow_one, neg_one_zsmul,
    map_add, map_neg, map_zero, map_zsmul]
  norm_num
  simp (disch := omega) only [faceMap_comp]
  abel

theorem faceSum_four_three (c : Chain) : faceSum 4 (faceSum 3 c) = 0 := by
  simp only [faceSum, Finset.sum_range_succ, Finset.sum_range_zero,
    zero_add, pow_zero, one_zsmul, pow_one, neg_one_zsmul,
    map_add, map_neg, map_zero, map_zsmul]
  norm_num
  simp (disch := omega) only [faceMap_comp]
  abel

theorem faceSum_sub (m : ℕ) (a b : Chain) :
    faceSum m (a-b) = faceSum m a - faceSum m b := by
  simp [faceSum, smul_sub, Finset.sum_sub_distrib]

@[simp] theorem faceSum_zero (m : ℕ) : faceSum m 0 = 0 := by
  simp [faceSum]

theorem prism_boundary_one : boundary (prism 1) = defect 1 := by
  rw [prism_successor, prism, faceSum_zero, sub_zero, boundary_cone,
    boundary_defect_one, defect_zero, faceSum_zero, map_zero, sub_zero]

theorem prism_boundary_two :
    boundary (prism 2) = defect 2 - faceSum 2 (prism 1) := by
  rw [prism_successor, boundary_cone, map_sub, boundary_defect_two,
    boundary_faceSum, prism_boundary_one, sub_self, map_zero, sub_zero]

theorem prism_boundary_three :
    boundary (prism 3) = defect 3 - faceSum 3 (prism 2) := by
  rw [prism_successor, boundary_cone, map_sub, boundary_defect_three,
    boundary_faceSum, prism_boundary_two, faceSum_sub, faceSum_three_two,
    sub_zero, sub_self, map_zero, sub_zero]

/-- The universal degree-four affine prism identity.  This is an
integral formal-chain equality, before evaluation against any forms. -/
theorem prism_boundary_four :
    boundary (prism 4) = defect 4 - faceSum 4 (prism 3) := by
  rw [prism_successor, boundary_cone, map_sub, boundary_defect_four,
    boundary_faceSum, prism_boundary_three, faceSum_sub, faceSum_four_three,
    sub_zero, sub_self, map_zero, sub_zero]

/-- A closed evaluation on the degree-five prism therefore measures the
diagonal minus the actual AW-shuffle chain on its boundary faces. -/
theorem evaluate_prism_four {A : Type*} [AddCommGroup A]
    (I : Chain →+ A) (hclosed : I (boundary (prism 4)) = 0) :
    I (diagonal 4) - I (alexanderWhitneyDiagonal 4) = I (faceSum 4 (prism 3)) := by
  rw [prism_boundary_four, map_sub, defect, map_sub] at hclosed
  exact sub_eq_zero.mp hclosed

end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC24.Universal
