import KnotHolonomy.Dots.Development.FixedConeFamilyBridge.NativeReferenceFamily
import KnotHolonomy.Dots.Development.FixedConeFamilyBridge.GraphCompactTransfer

/-!
# Exact bounded-ball transfer between actual native graph inclusions

This file only transfers an explicitly supplied reference compactness result.
The native geometric compactness supplier is proved separately.  No continuity
of a graph transport map is assumed: the actual reference graph pair and its
proved maximum-norm estimate give the required bounded-ball containment.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
open Set Function Filter Topology Manifold MeasureTheory Bundle
open scoped Manifold ContDiff InnerProductSpace Matrix Matrix.Norms.Elementwise

namespace KnotHolonomy.Dots.Development.FixedConeFamilyBridge
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open SphereIntegration GaugeGeometry ManifoldConnections ReferenceConnection
open SingularAnalysis SingularAnalysis.FixedCone SU2HilbertTrace SU2OneForm
open FixedConeBridge KnotHolonomy.Analysis.SU2AngularConnection

variable (K : Representative) {nu a b omega : ℝ} (hnu : 0 < nu) (z₀ : Circle)
  (ha : 0 < a) (hb : b < 1/2) (homega : omega ∈ Icc a b)
  (hgap : 1 < nu * boundaryGap a b)

include ha hb homega hgap

private theorem nativeReferenceGraphPair_mem (u : NativeBirthGraphDomain K hnu z₀ a) :
    (nativeBirthGraphValue K hnu z₀ a u,
      nativeReferenceHessian K hnu z₀ ha hb homega hgap u) ∈
    (nativeClosedGraph K hnu z₀ (referenceConnection K omega)
      (referenceConnection_mem_su2 K omega)
      (referenceConnection_contMDiff K omega)).toSubmodule := by
  change _ ∈ (minimalHessian K hnu z₀ (referenceConnection K omega)
    (referenceConnection_mem_su2 K omega) (referenceConnection_contMDiff K omega)).graph
  rw [nativeReferenceHessian_apply]
  exact (minimalHessian K hnu z₀ (referenceConnection K omega)
    (referenceConnection_mem_su2 K omega) (referenceConnection_contMDiff K omega)).mem_graph
    ⟨nativeBirthGraphValue K hnu z₀ a u,
      nativeReferenceHessian_mem_domain K hnu z₀ ha hb homega hgap u⟩

/-- The actual birth unit-ball values lie in a bounded ball of the actual
reference graph, with the proved uniform interval comparison constant. -/
theorem nativeBirthGraphValue_image_unitBall_subset_reference :
    nativeBirthGraphValue K hnu z₀ a '' Metric.closedBall 0 1 ⊆
      nativeGraphValue K hnu z₀ (referenceConnection K omega)
        (referenceConnection_mem_su2 K omega) (referenceConnection_contMDiff K omega) ''
        Metric.closedBall 0 (nativeReferenceGraphComparisonConstant K hnu.ne' z₀ a b) := by
  exact graphFirstProjection_image_unitBall_subset
    (nativeClosedGraph K hnu z₀ (referenceConnection K omega)
      (referenceConnection_mem_su2 K omega)
      (referenceConnection_contMDiff K omega)).toSubmodule
    (nativeBirthGraphValue K hnu z₀ a)
    (nativeReferenceHessian K hnu z₀ ha hb homega hgap)
    (nativeReferenceGraphComparisonConstant K hnu.ne' z₀ a b)
    (zero_le_one.trans (nativeReferenceGraphComparisonConstant_one_le K hnu z₀ hgap))
    (nativeReferenceGraphPair_mem K hnu z₀ ha hb homega hgap)
    (nativeReferenceHessian_graph_norm_le K hnu z₀ ha hb homega hgap)

/-- Conditional transfer only; a geometric native theorem supplies `hcompact`
in the final birth compactness consumer. -/
theorem nativeBirthGraphValue_isCompact_of_reference
    (hcompact : IsCompactOperator (nativeGraphValue K hnu z₀ (referenceConnection K omega)
      (referenceConnection_mem_su2 K omega) (referenceConnection_contMDiff K omega))) :
    IsCompactOperator (nativeBirthGraphValue K hnu z₀ a) := by
  obtain ⟨S, hS, hsub⟩ := hcompact.image_closedBall_subset_compact
    (nativeReferenceGraphComparisonConstant K hnu.ne' z₀ a b)
  apply (isCompactOperator_iff_image_closedBall_subset_compact
    (nativeBirthGraphValue K hnu z₀ a).toLinearMap (show (0 : ℝ) < 1 by norm_num)).mpr
  exact ⟨S, hS,
    (nativeBirthGraphValue_image_unitBall_subset_reference K hnu z₀ ha hb homega hgap).trans hsub⟩

end KnotHolonomy.Dots.Development.FixedConeFamilyBridge
