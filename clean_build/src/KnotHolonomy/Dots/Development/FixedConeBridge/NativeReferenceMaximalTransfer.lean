import KnotHolonomy.Dots.Development.FixedConeBridge.PartialGraphSmallPerturbation
import KnotHolonomy.Dots.Development.FixedConeBridge.PartialGraphCoreDifference
import KnotHolonomy.Dots.Development.FixedConeBridge.NativeMinimalMaximalPairing
import KnotHolonomy.Dots.Development.FixedConeBridge.NativeReferenceCommonDomain

/-!
# Actual small real-parameter transfer of minimal=maximal

The native compact difference estimate is first extended, with its actual
constant, to the literal old minimal domain.  The proved Hilbert graph
criterion then transfers a separately proved original minimal=maximal
baseline to a nearby real parameter.  A baseline is still explicitly
required here; neither it nor an analytic estimate is silently postulated.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
open Set Function Filter Topology Manifold MeasureTheory Bundle
open scoped Manifold ContDiff InnerProductSpace Matrix Matrix.Norms.Elementwise

namespace KnotHolonomy.Dots.Development.FixedConeBridge
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open SphereIntegration GaugeGeometry ManifoldConnections ReferenceConnection
open SingularAnalysis SingularAnalysis.FixedCone SU2HilbertTrace SU2OneForm

/-- The actual compact output estimate in the original maximum graph norm. -/
theorem native_reference_compact_output_difference_le
    (K : Representative) {nu a b omega : ℝ} (hnu : 0 < nu) (z₀ : Circle)
    (ha : 0 < a) (hb : b < 1/2) (homega : omega ∈ Icc a b)
    (hgap : 1 < nu * boundaryGap a b) (omega' : ℝ)
    (u : compactSmoothCore K nu z₀) :
    ‖compactCoreToH K z₀ hnu (compactCoreHessian K z₀ hnu
        (referenceConnection K omega') (referenceConnection_mem_su2 K omega')
        (referenceConnection_contMDiff K omega') u) -
      compactCoreToH K z₀ hnu (compactCoreHessian K z₀ hnu
        (referenceConnection K omega) (referenceConnection_mem_su2 K omega)
        (referenceConnection_contMDiff K omega) u)‖ ≤
      (|omega'-omega| * (nativeReferenceGraphRootFactor nu a b +
        nativeReferenceGraphValueFactor K hnu.ne' z₀ a b)) *
      max ‖compactCoreToH K z₀ hnu u‖
        ‖compactCoreToH K z₀ hnu (compactCoreHessian K z₀ hnu
          (referenceConnection K omega) (referenceConnection_mem_su2 K omega)
          (referenceConnection_contMDiff K omega) u)‖ := by
  let U := compactCoreToH K z₀ hnu u
  let T := nativeReferenceOutputH K hnu z₀ omega u.val u.property
  let S := nativeReferenceOutputH K hnu z₀ omega' u.val u.property
  let alpha := nativeReferenceGraphRootFactor nu a b
  let beta := nativeReferenceGraphValueFactor K hnu.ne' z₀ a b
  have hA : 0 ≤ alpha := nativeReferenceGraphRootFactor_nonneg hnu hgap
  have hB : 0 ≤ beta := nativeReferenceGraphValueFactor_nonneg K hnu z₀ hgap
  have h := nativeReferenceDifferenceH_graph_le K hnu z₀ ha hb homega hgap
    omega' u.val u.property
  change ‖S-T‖ ≤ |omega'-omega| * (alpha*‖T‖ + beta*‖U‖) at h
  change ‖S-T‖ ≤ (|omega'-omega| * (alpha+beta)) * max ‖U‖ ‖T‖
  apply h.trans
  calc
    _ ≤ |omega'-omega| * (alpha * max ‖U‖ ‖T‖ + beta * max ‖U‖ ‖T‖) :=
      mul_le_mul_of_nonneg_left (add_le_add
        (mul_le_mul_of_nonneg_left (le_max_right _ _) hA)
        (mul_le_mul_of_nonneg_left (le_max_left _ _) hB)) (abs_nonneg _)
    _ = _ := by ring

/-- The same proved sharp difference estimate on the literal original common
minimal domain, with both original partial-map outputs. -/
theorem native_reference_minimal_output_difference_le
    (K : Representative) {nu a b omega omega' : ℝ} (hnu : 0 < nu) (z₀ : Circle)
    (ha : 0 < a) (hb : b < 1/2) (homega : omega ∈ Icc a b)
    (homega' : omega' ∈ Icc a b) (hgap : 1 < nu * boundaryGap a b)
    (x : H K nu)
    (hx : x ∈ (minimalHessian K hnu z₀ (referenceConnection K omega)
      (referenceConnection_mem_su2 K omega) (referenceConnection_contMDiff K omega)).domain)
    (hx' : x ∈ (minimalHessian K hnu z₀ (referenceConnection K omega')
      (referenceConnection_mem_su2 K omega') (referenceConnection_contMDiff K omega')).domain) :
    ‖minimalHessian K hnu z₀ (referenceConnection K omega')
        (referenceConnection_mem_su2 K omega') (referenceConnection_contMDiff K omega') ⟨x,hx'⟩ -
      minimalHessian K hnu z₀ (referenceConnection K omega)
        (referenceConnection_mem_su2 K omega) (referenceConnection_contMDiff K omega) ⟨x,hx⟩‖ ≤
      (|omega'-omega| * (nativeReferenceGraphRootFactor nu a b +
        nativeReferenceGraphValueFactor K hnu.ne' z₀ a b)) *
      max ‖x‖ ‖minimalHessian K hnu z₀ (referenceConnection K omega)
        (referenceConnection_mem_su2 K omega) (referenceConnection_contMDiff K omega) ⟨x,hx⟩‖ := by
  let T := minimalHessian K hnu z₀ (referenceConnection K omega)
    (referenceConnection_mem_su2 K omega) (referenceConnection_contMDiff K omega)
  let S := minimalHessian K hnu z₀ (referenceConnection K omega')
    (referenceConnection_mem_su2 K omega') (referenceConnection_contMDiff K omega')
  have hd : T.domain ≤ S.domain := le_of_eq
    (native_reference_minimal_domain_eq K hnu z₀ ha hb homega homega' hgap).symm
  exact partial_graph_output_difference_of_core
    (fun u : compactSmoothCore K nu z₀ => compactCoreToH K z₀ hnu u)
    (fun u => compactCoreToH K z₀ hnu (compactCoreHessian K z₀ hnu
      (referenceConnection K omega) (referenceConnection_mem_su2 K omega)
      (referenceConnection_contMDiff K omega) u))
    (fun u => compactCoreToH K z₀ hnu (compactCoreHessian K z₀ hnu
      (referenceConnection K omega') (referenceConnection_mem_su2 K omega')
      (referenceConnection_contMDiff K omega') u))
    T (minimalHessian_isClosed K hnu z₀ (referenceConnection K omega)
      (referenceConnection_mem_su2 K omega) (referenceConnection_contMDiff K omega))
    S (minimalHessian_isClosed K hnu z₀ (referenceConnection K omega')
      (referenceConnection_mem_su2 K omega') (referenceConnection_contMDiff K omega')) hd
    (native_minimal_graph_eq_closure_core_range K hnu z₀ (referenceConnection K omega)
      (referenceConnection_mem_su2 K omega) (referenceConnection_contMDiff K omega))
    (fun u => (nativeCompactCoreToGraph K hnu z₀ (referenceConnection K omega')
      (referenceConnection_mem_su2 K omega') (referenceConnection_contMDiff K omega') u).property)
    (|omega'-omega| * (nativeReferenceGraphRootFactor nu a b +
      nativeReferenceGraphValueFactor K hnu.ne' z₀ a b))
    (native_reference_compact_output_difference_le K hnu z₀ ha hb homega hgap omega') ⟨x,hx⟩

/-- Actual minimal=maximal is preserved by a sufficiently small real change
of residue on the one fixed cone.  The original baseline is used explicitly. -/
theorem native_reference_minimal_eq_maximal_of_small_step
    (K : Representative) {nu a b omega omega' : ℝ} (hnu : 0 < nu) (z₀ : Circle)
    (ha : 0 < a) (hb : b < 1/2) (homega : omega ∈ Icc a b)
    (homega' : omega' ∈ Icc a b) (hgap : 1 < nu * boundaryGap a b)
    (hsmall : |omega'-omega| * (nativeReferenceGraphRootFactor nu a b +
      nativeReferenceGraphValueFactor K hnu.ne' z₀ a b) < 1)
    (hbase : minimalHessian K hnu z₀ (referenceConnection K omega)
      (referenceConnection_mem_su2 K omega) (referenceConnection_contMDiff K omega) =
      maximalHessian K hnu z₀ (referenceConnection K omega)
        (referenceConnection_mem_su2 K omega) (referenceConnection_contMDiff K omega)) :
    minimalHessian K hnu z₀ (referenceConnection K omega')
      (referenceConnection_mem_su2 K omega') (referenceConnection_contMDiff K omega') =
      maximalHessian K hnu z₀ (referenceConnection K omega')
        (referenceConnection_mem_su2 K omega') (referenceConnection_contMDiff K omega') := by
  let T := minimalHessian K hnu z₀ (referenceConnection K omega)
    (referenceConnection_mem_su2 K omega) (referenceConnection_contMDiff K omega)
  let S := minimalHessian K hnu z₀ (referenceConnection K omega')
    (referenceConnection_mem_su2 K omega') (referenceConnection_contMDiff K omega')
  have hd : T.domain ≤ S.domain := le_of_eq
    (native_reference_minimal_domain_eq K hnu z₀ ha hb homega homega' hgap).symm
  apply le_antisymm (minimalHessian_le_maximal K hnu z₀ (referenceConnection K omega')
    (referenceConnection_mem_su2 K omega') (referenceConnection_contMDiff K omega'))
  apply LinearPMap.le_of_le_graph
  intro p hp
  apply partial_graph_selfdual_of_small_output_difference
    T (minimalHessian_isClosed K hnu z₀ (referenceConnection K omega)
      (referenceConnection_mem_su2 K omega) (referenceConnection_contMDiff K omega))
    (minimalHessian_isFormalAdjoint K hnu z₀ (referenceConnection K omega)
      (referenceConnection_mem_su2 K omega) (referenceConnection_contMDiff K omega))
    S (minimalHessian_isClosed K hnu z₀ (referenceConnection K omega')
      (referenceConnection_mem_su2 K omega') (referenceConnection_contMDiff K omega'))
    (minimalHessian_isFormalAdjoint K hnu z₀ (referenceConnection K omega')
      (referenceConnection_mem_su2 K omega') (referenceConnection_contMDiff K omega')) hd
    (native_minimal_graph_selfdual_of_minimal_eq_maximal K hnu z₀
      (referenceConnection K omega) (referenceConnection_mem_su2 K omega)
      (referenceConnection_contMDiff K omega) hbase)
    (|omega'-omega| * (nativeReferenceGraphRootFactor nu a b +
      nativeReferenceGraphValueFactor K hnu.ne' z₀ a b))
    (mul_nonneg (abs_nonneg _) (add_nonneg
      (nativeReferenceGraphRootFactor_nonneg hnu hgap)
      (nativeReferenceGraphValueFactor_nonneg K hnu z₀ hgap))) hsmall
    (fun u => native_reference_minimal_output_difference_le K hnu z₀ ha hb
      homega homega' hgap u.val u.property (hd u.property)) p.1 p.2
  intro u
  exact native_maximal_minimal_graph_pairing K hnu z₀ (referenceConnection K omega')
    (referenceConnection_mem_su2 K omega') (referenceConnection_contMDiff K omega')
    p.1 p.2 hp (u.val,S u) (S.mem_graph u)

end KnotHolonomy.Dots.Development.FixedConeBridge
