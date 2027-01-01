import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
import Mathlib.Topology.MetricSpace.Antilipschitz
import Mathlib.Topology.DenseEmbedding
import Lean.Util.CollectAxioms

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
open Set Function Filter Topology
open scoped Topology

namespace P038.RellichCompactTransport

variable {E F G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Pull compactness back through the closed actual chart image. The ambient
approximants need not lie in that image. -/
theorem compact_of_closed_embedding (J : G →L[ℝ] F) (hJ : IsClosedEmbedding J)
    (T : E →L[ℝ] G) (hT : IsCompactOperator (J.comp T)) :
    IsCompactOperator T := by
  rcases hT with ⟨K,hK,hKT⟩
  exact ⟨J ⁻¹' K,hJ.isCompact_preimage hK,hKT⟩

/-- An inverse estimate on the actual completion gives the required closed
image without any surjectivity claim onto the ambient Fourier space. -/
theorem compact_of_norm_lower_bound [CompleteSpace G]
    (J : G →L[ℝ] F) (C : NNReal) (hJ : ∀ y, ‖y‖ ≤ C * ‖J y‖)
    (T : E →L[ℝ] G) (hT : IsCompactOperator (J.comp T)) :
    IsCompactOperator T :=
  compact_of_closed_embedding J
    ((J.antilipschitz_of_bound hJ).isClosedEmbedding J.uniformContinuous) T hT

/-- The continuous map is pinned by the literal original dense insertion. -/
theorem original_core_agreement {W : Type*} (insert : W → E)
    (hDense : DenseRange insert) (J : G →L[ℝ] F) (T : E →L[ℝ] G)
    (A : E →L[ℝ] F) (hCore : ∀ w, J (T (insert w)) = A (insert w)) :
    J.comp T = A := by
  apply DFunLike.coe_injective
  exact hDense.equalizer (J.comp T).continuous A.continuous (funext hCore)

/-- The compact analytic map and the physical order-drop map are identified
on the same original core before compactness is transferred. -/
theorem compact_of_original_core_agreement [CompleteSpace G]
    {W : Type*} (insert : W → E) (hDense : DenseRange insert)
    (J : G →L[ℝ] F) (C : NNReal) (hJ : ∀ y, ‖y‖ ≤ C * ‖J y‖)
    (T : E →L[ℝ] G) (A : E →L[ℝ] F) (hA : IsCompactOperator A)
    (hCore : ∀ w, J (T (insert w)) = A (insert w)) :
    IsCompactOperator T := by
  apply compact_of_norm_lower_bound J C hJ T
  rw [original_core_agreement insert hDense J T A hCore]
  exact hA

/-- Every finite collection of compact coordinate maps is jointly compact. -/
theorem compact_pi {ι : Type*} [Fintype ι]
    (Fι : ι → Type*) [∀ i, NormedAddCommGroup (Fι i)] [∀ i, NormedSpace ℝ (Fι i)]
    (T : ∀ i, E →L[ℝ] Fι i) (hT : ∀ i, IsCompactOperator (T i)) :
    IsCompactOperator (ContinuousLinearMap.pi T) := by
  classical
  choose K hK hImage using fun i => (hT i).image_closedBall_subset_compact
    (f := (T i).toLinearMap) 1
  apply (isCompactOperator_iff_image_closedBall_subset_compact
    (ContinuousLinearMap.pi T).toLinearMap (show (0 : ℝ) < 1 by norm_num)).mpr
  refine ⟨Set.pi Set.univ K,isCompact_univ_pi hK,?_⟩
  rintro _ ⟨x,hx,rfl⟩ i _
  exact hImage i ⟨x,hx,rfl⟩

theorem compact_original_closed_unit_ball (T : E →L[ℝ] G)
    (hT : IsCompactOperator T) : IsCompact (closure (T '' Metric.closedBall 0 1)) :=
  hT.isCompact_closure_image_closedBall (f := T.toLinearMap) 1

#print axioms compact_of_original_core_agreement
#print axioms compact_pi

end P038.RellichCompactTransport
