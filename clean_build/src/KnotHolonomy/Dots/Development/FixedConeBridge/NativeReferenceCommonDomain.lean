import KnotHolonomy.Dots.Development.FixedConeBridge.NativeReferenceGraphBound
import KnotHolonomy.Dots.Development.FixedConeBridge.NativeGraphNormComparison

/-! Common first minimal domain for the actual real reference family on one
fixed native cone. The compact graph comparison is supplied by the proved
native estimate, and then passed to the original graph closures. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option maxHeartbeats 400000
open Set Function Filter Topology Manifold MeasureTheory Bundle
open scoped Manifold ContDiff InnerProductSpace Matrix.Norms.Elementwise

namespace KnotHolonomy.Dots.Development.FixedConeBridge
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open SphereIntegration GaugeGeometry ManifoldConnections ReferenceConnection
open SingularAnalysis SingularAnalysis.FixedCone SU2HilbertTrace SU2OneForm

/-- One comparison constant works for every pair of real residues in the
fixed interval. Its components are all actual previously proved bounds. -/
def nativeReferenceGraphComparisonConstant (K : Representative) {nu : ℝ} (hnu : nu ≠ 0)
    (z₀ : Circle) (a b : ℝ) : ℝ :=
  1 + |b-a| * (nativeReferenceGraphRootFactor nu a b +
    nativeReferenceGraphValueFactor K hnu z₀ a b)

theorem nativeReferenceGraphComparisonConstant_one_le (K : Representative) {nu a b : ℝ}
    (hnu : 0 < nu) (z₀ : Circle) (hgap : 1 < nu * boundaryGap a b) :
    1 ≤ nativeReferenceGraphComparisonConstant K hnu.ne' z₀ a b := by
  have h0 := nativeReferenceGraphRootFactor_nonneg hnu hgap
  have h1 := nativeReferenceGraphValueFactor_nonneg K hnu z₀ hgap
  exact le_add_of_nonneg_right (mul_nonneg (abs_nonneg _) (add_nonneg h0 h1))

/-- The missing native analytic supplier for the literal compact graph
comparison is discharged for every real pair in the same gap interval. -/
theorem nativeReference_compact_graph_norm_le (K : Representative) {nu a b omega omega' : ℝ}
    (hnu : 0 < nu) (z₀ : Circle) (ha : 0 < a) (hb : b < 1/2)
    (homega : omega ∈ Icc a b) (homega' : omega' ∈ Icc a b)
    (hgap : 1 < nu * boundaryGap a b) (u : compactSmoothCore K nu z₀) :
    max ‖compactCoreToH K z₀ hnu u‖
      ‖compactCoreToH K z₀ hnu (compactCoreHessian K z₀ hnu
        (referenceConnection K omega') (referenceConnection_mem_su2 K omega')
        (referenceConnection_contMDiff K omega') u)‖ ≤
      nativeReferenceGraphComparisonConstant K hnu.ne' z₀ a b *
        max ‖compactCoreToH K z₀ hnu u‖
          ‖compactCoreToH K z₀ hnu (compactCoreHessian K z₀ hnu
            (referenceConnection K omega) (referenceConnection_mem_su2 K omega)
            (referenceConnection_contMDiff K omega) u)‖ := by
  let U := toH K nu z₀ (smoothNativeField K u.val) (smoothNativeField_memL2 K hnu z₀ u.val u.property)
  let T := nativeReferenceOutputH K hnu z₀ omega u.val u.property
  let S := nativeReferenceOutputH K hnu z₀ omega' u.val u.property
  let G := max ‖U‖ ‖T‖
  let alpha := nativeReferenceGraphRootFactor nu a b
  let beta := nativeReferenceGraphValueFactor K hnu.ne' z₀ a b
  have hA : 0 ≤ alpha := nativeReferenceGraphRootFactor_nonneg hnu hgap
  have hB : 0 ≤ beta := nativeReferenceGraphValueFactor_nonneg K hnu z₀ hgap
  have hG : 0 ≤ G := (norm_nonneg U).trans (le_max_left _ _)
  have hd : |omega'-omega| ≤ |b-a| := by
    have h : |omega'-omega| ≤ b-a := abs_le.mpr ⟨by linarith [homega'.1, homega.2],
      by linarith [homega'.2, homega.1]⟩
    exact h.trans (le_abs_self _)
  have hsum : alpha * ‖T‖ + beta * ‖U‖ ≤ (alpha+beta) * G := by
    calc
      _ ≤ alpha * G + beta * G := add_le_add
        (mul_le_mul_of_nonneg_left (le_max_right _ _) hA)
        (mul_le_mul_of_nonneg_left (le_max_left _ _) hB)
      _ = _ := by ring
  have h := nativeReferenceOutputH_graph_le K hnu z₀ ha hb homega hgap omega' u.val u.property
  change ‖S‖ ≤ ‖T‖ + |omega'-omega| * (alpha * ‖T‖ + beta * ‖U‖) at h
  change max ‖U‖ ‖S‖ ≤ nativeReferenceGraphComparisonConstant K hnu.ne' z₀ a b * G
  apply max_le
  · exact (le_max_left _ _).trans (by
      nlinarith [nativeReferenceGraphComparisonConstant_one_le K hnu z₀ hgap])
  · calc
      ‖S‖ ≤ ‖T‖ + |omega'-omega| * (alpha * ‖T‖ + beta * ‖U‖) := h
      _ ≤ G + |b-a| * ((alpha+beta) * G) := add_le_add (le_max_right _ _)
        (mul_le_mul hd hsum (add_nonneg (mul_nonneg hA (norm_nonneg _))
          (mul_nonneg hB (norm_nonneg _))) (abs_nonneg _))
      _ = _ := by
        dsimp only [nativeReferenceGraphComparisonConstant, alpha, beta]
        ring

/-- Literal equality of the existing minimal domains for two arbitrary real
residues in the interval, on one unchanged native Hilbert carrier and cone. -/
theorem native_reference_minimal_domain_eq (K : Representative) {nu a b omega omega' : ℝ}
    (hnu : 0 < nu) (z₀ : Circle) (ha : 0 < a) (hb : b < 1/2)
    (homega : omega ∈ Icc a b) (homega' : omega' ∈ Icc a b)
    (hgap : 1 < nu * boundaryGap a b) :
    (minimalHessian K hnu z₀ (referenceConnection K omega') (referenceConnection_mem_su2 K omega')
      (referenceConnection_contMDiff K omega')).domain =
      (minimalHessian K hnu z₀ (referenceConnection K omega) (referenceConnection_mem_su2 K omega)
        (referenceConnection_contMDiff K omega)).domain := by
  have hC := (show (0 : ℝ) ≤ 1 by norm_num).trans
    (nativeReferenceGraphComparisonConstant_one_le K hnu z₀ hgap)
  exact native_minimal_domain_eq_of_core_graph_comparison K hnu z₀
    (referenceConnection K omega) (referenceConnection_mem_su2 K omega)
    (referenceConnection_contMDiff K omega)
    (referenceConnection K omega') (referenceConnection_mem_su2 K omega')
    (referenceConnection_contMDiff K omega')
    (nativeReferenceGraphComparisonConstant K hnu.ne' z₀ a b)
    (nativeReferenceGraphComparisonConstant K hnu.ne' z₀ a b) hC hC
    (nativeReference_compact_graph_norm_le K hnu z₀ ha hb homega homega' hgap)
    (nativeReference_compact_graph_norm_le K hnu z₀ ha hb homega' homega hgap)

/-- Actual two-sided graph norm comparison on the original minimal domains,
with the same explicit geometric constant for all real interval parameters. -/
theorem native_reference_minimal_graph_norm_equiv (K : Representative) {nu a b omega omega' : ℝ}
    (hnu : 0 < nu) (z₀ : Circle) (ha : 0 < a) (hb : b < 1/2)
    (homega : omega ∈ Icc a b) (homega' : omega' ∈ Icc a b)
    (hgap : 1 < nu * boundaryGap a b) (x : H K nu)
    (hx : x ∈ (minimalHessian K hnu z₀ (referenceConnection K omega)
      (referenceConnection_mem_su2 K omega) (referenceConnection_contMDiff K omega)).domain)
    (hx' : x ∈ (minimalHessian K hnu z₀ (referenceConnection K omega')
      (referenceConnection_mem_su2 K omega') (referenceConnection_contMDiff K omega')).domain) :
    max ‖x‖ ‖minimalHessian K hnu z₀ (referenceConnection K omega')
      (referenceConnection_mem_su2 K omega') (referenceConnection_contMDiff K omega') ⟨x,hx'⟩‖ ≤
      nativeReferenceGraphComparisonConstant K hnu.ne' z₀ a b *
        max ‖x‖ ‖minimalHessian K hnu z₀ (referenceConnection K omega)
          (referenceConnection_mem_su2 K omega) (referenceConnection_contMDiff K omega) ⟨x,hx⟩‖ ∧
    max ‖x‖ ‖minimalHessian K hnu z₀ (referenceConnection K omega)
      (referenceConnection_mem_su2 K omega) (referenceConnection_contMDiff K omega) ⟨x,hx⟩‖ ≤
      nativeReferenceGraphComparisonConstant K hnu.ne' z₀ a b *
        max ‖x‖ ‖minimalHessian K hnu z₀ (referenceConnection K omega')
          (referenceConnection_mem_su2 K omega') (referenceConnection_contMDiff K omega') ⟨x,hx'⟩‖ := by
  have hC := (show (0 : ℝ) ≤ 1 by norm_num).trans
    (nativeReferenceGraphComparisonConstant_one_le K hnu z₀ hgap)
  constructor
  · exact native_minimal_graph_norm_le_of_core_graph_bound K hnu z₀
      (referenceConnection K omega) (referenceConnection_mem_su2 K omega)
      (referenceConnection_contMDiff K omega)
      (referenceConnection K omega') (referenceConnection_mem_su2 K omega')
      (referenceConnection_contMDiff K omega')
      (nativeReferenceGraphComparisonConstant K hnu.ne' z₀ a b) hC
      (nativeReference_compact_graph_norm_le K hnu z₀ ha hb homega homega' hgap) x hx hx'
  · exact native_minimal_graph_norm_le_of_core_graph_bound K hnu z₀
      (referenceConnection K omega') (referenceConnection_mem_su2 K omega')
      (referenceConnection_contMDiff K omega')
      (referenceConnection K omega) (referenceConnection_mem_su2 K omega)
      (referenceConnection_contMDiff K omega)
      (nativeReferenceGraphComparisonConstant K hnu.ne' z₀ a b) hC
      (nativeReference_compact_graph_norm_le K hnu z₀ ha hb homega' homega hgap) x hx' hx

end KnotHolonomy.Dots.Development.FixedConeBridge
