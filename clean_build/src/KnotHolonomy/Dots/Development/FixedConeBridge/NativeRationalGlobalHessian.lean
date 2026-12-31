import KnotHolonomy.Dots.Development.FixedConeBridge.NativeRationalInnerGraph
import KnotHolonomy.Dots.Development.FixedConeBridge.NativeExteriorHessian

/-! The original global rational-compatible reference has equal minimal and
maximal Hessians. The actual inner minimal pair and its exact exterior
remainder are added in the original minimal graph. All exterior weak
regularization, native reconstruction, and closed-limit inputs are supplied
by proved theorems; no graph-density or min=max certificate is assumed. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000
open Set Function Filter Topology Manifold MeasureTheory
open scoped Manifold ContDiff InnerProductSpace Matrix Matrix.Norms.Elementwise

namespace KnotHolonomy.Dots.Development.FixedConeBridge
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Family.KnotTubularNeighborhood
open SingularAnalysis SingularAnalysis.FixedCone SU2OneForm
open SphereIntegration ReferenceConnection
open KnotHolonomy.Analysis.SU2AngularConnection
attribute [local instance] nativeTubeSourceBorel nativeTubeSourceBorelSpace

/-- Every pair in the literal original maximal graph of a compatible
rational reference is in its literal original minimal graph. The cone and
original operator remain fixed throughout both the inner and exterior
constructions, and only the actual covering compatibility is assumed. -/
theorem native_reference_rational_maximal_graph_mem_minimal
    (K : Representative) {n : ℕ} (hn : n ≠ 0) (ell : ℕ) (z₀ : Circle)
    (b : Complement K) (q : ℚ) (hcompat : (n : ℝ) * (q : ℝ) = (ell : ℝ))
    (u g : H K (n : ℝ))
    (hw : (u,g) ∈ (maximalHessian K (show 0 < (n : ℝ) from by exact_mod_cast Nat.pos_of_ne_zero hn) z₀
      (referenceConnection K (q : ℝ)) (referenceConnection_mem_su2 K (q : ℝ))
      (referenceConnection_contMDiff K (q : ℝ))).graph) :
    (u,g) ∈ (minimalHessian K (show 0 < (n : ℝ) from by exact_mod_cast Nat.pos_of_ne_zero hn) z₀
      (referenceConnection K (q : ℝ)) (referenceConnection_mem_su2 K (q : ℝ))
      (referenceConnection_contMDiff K (q : ℝ))).graph := by
  have hnu : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hi := native_reference_rational_inner_graph K hn ell z₀ b q hcompat u g hw
  obtain ⟨he,hs⟩ := native_reference_rational_exterior_remainder K hn ell z₀ b q hcompat u g hw
  have hRt : nativeInnerCutoffCoreRadius K ≤ tubeRadius K :=
    ((nativeInnerCutoffCoreRadius_lt_inner K).trans
      ((innerRadius_lt_outerRadius K).trans (outerRadius_lt_tubeRadius K))).le
  have hr := nativeExterior_maximal_graph_mem_minimal K hnu z₀
    (nativeInnerCutoffCoreRadius_pos K) hRt
    (referenceConnection K (q : ℝ)) (referenceConnection_mem_su2 K (q : ℝ))
    (referenceConnection_contMDiff K (q : ℝ))
    (u - nativeInnerRadialL2 K (n : ℝ) u)
    (g - nativeInnerRadialGraphOutput K hn ell z₀ b u g) hs he
  have hadd := (minimalHessian K hnu z₀ (referenceConnection K (q : ℝ))
    (referenceConnection_mem_su2 K (q : ℝ))
    (referenceConnection_contMDiff K (q : ℝ))).graph.add_mem hr hi
  simpa only [Prod.mk_add_mk,sub_add_cancel] using hadd

/-- Unconditional literal minimal=maximal equality at the one actual
rational-compatible reference. This is the baseline for the independently
proved small-step propagation over an interval of real residues. -/
theorem native_reference_rational_minimal_eq_maximal
    (K : Representative) {n : ℕ} (hn : n ≠ 0) (ell : ℕ) (z₀ : Circle)
    (b : Complement K) (q : ℚ) (hcompat : (n : ℝ) * (q : ℝ) = (ell : ℝ)) :
    minimalHessian K (show 0 < (n : ℝ) from by exact_mod_cast Nat.pos_of_ne_zero hn) z₀
      (referenceConnection K (q : ℝ)) (referenceConnection_mem_su2 K (q : ℝ))
      (referenceConnection_contMDiff K (q : ℝ)) =
    maximalHessian K (show 0 < (n : ℝ) from by exact_mod_cast Nat.pos_of_ne_zero hn) z₀
      (referenceConnection K (q : ℝ)) (referenceConnection_mem_su2 K (q : ℝ))
      (referenceConnection_contMDiff K (q : ℝ)) := by
  apply le_antisymm (minimalHessian_le_maximal K (show 0 < (n : ℝ) from by exact_mod_cast Nat.pos_of_ne_zero hn) z₀
    (referenceConnection K (q : ℝ)) (referenceConnection_mem_su2 K (q : ℝ))
    (referenceConnection_contMDiff K (q : ℝ)))
  apply LinearPMap.le_of_le_graph
  intro p hp
  exact native_reference_rational_maximal_graph_mem_minimal K hn ell z₀ b q hcompat p.1 p.2 hp

end KnotHolonomy.Dots.Development.FixedConeBridge
