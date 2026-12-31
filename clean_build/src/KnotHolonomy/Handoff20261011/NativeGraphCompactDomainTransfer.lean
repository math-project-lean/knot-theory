import KnotHolonomy.Dots.Development.FixedConeFamilyBridge.NativeBoundedRealization
import KnotHolonomy.Dots.Development.FixedConeFamilyBridge.GraphCompactTransfer

/-!
# Compactness transfer between literal closed native graphs

The original minimal operators and their original native L2 space are retained.
Closedness supplies the bounded map from the source graph to the target output.
No graph-norm comparison or compactness is inserted into the actual target
consumer as an assumption: this generic transfer is discharged there using the
proved reference compactness and actual common-domain equality.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000
open Set Function Filter Topology Manifold MeasureTheory Bundle
open scoped Manifold ContDiff InnerProductSpace Matrix Matrix.Norms.Elementwise

namespace KnotHolonomy.Handoff20261011.NativeGraphCompactDomainTransfer
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Dots.Development
open SphereIntegration GaugeGeometry ManifoldConnections ReferenceConnection
open SingularAnalysis SingularAnalysis.FixedCone SU2HilbertTrace SU2OneForm
open FixedConeBridge FixedConeFamilyBridge KnotHolonomy.Analysis.SU2AngularConnection

/-- Domain inclusion transfers the actually proved graph compactness.  The
source domain retains its original value norm; only its closed graph carries
the existing maximum graph norm. -/
theorem nativeGraphValue_compact_of_domain_le
    (K : Representative) {nu : ℝ} (hnu : 0 < nu) (z₀ : Circle)
    (A0 : TangentMatrixForm (𝓡 3) (M := Complement K))
    (hA0 : ∀ p v, A0 p v ∈ su2)
    (hreg0 : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A0 z.proj z.2))
    (A : TangentMatrixForm (𝓡 3) (M := Complement K))
    (hA : ∀ p v, A p v ∈ su2)
    (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))
    (hd : (minimalHessian K hnu z₀ A0 hA0 hreg0).domain ≤
      (minimalHessian K hnu z₀ A hA hreg).domain)
    (hc : IsCompactOperator (nativeGraphValue K hnu z₀ A hA hreg)) :
    IsCompactOperator (nativeGraphValue K hnu z₀ A0 hA0 hreg0) := by
  let i := nativeGraphValue K hnu z₀ A0 hA0 hreg0
  let L := nativeGraphHessian K hnu z₀ A0 hA0 hreg0 A hA hreg hd
  have hp : ∀ u : NativeGraphDomain K hnu z₀ A0 hA0 hreg0,
      (i u, L u) ∈ (nativeClosedGraph K hnu z₀ A hA hreg).toSubmodule := by
    intro u
    change (i u, nativeGraphHessian K hnu z₀ A0 hA0 hreg0 A hA hreg hd u) ∈
      (minimalHessian K hnu z₀ A hA hreg).graph
    rw [nativeGraphHessian_apply]
    exact (minimalHessian K hnu z₀ A hA hreg).mem_graph
      ⟨i u, hd (nativeGraphValue_mem_domain K hnu z₀ A0 hA0 hreg0 u)⟩
  have hb : ∀ u : NativeGraphDomain K hnu z₀ A0 hA0 hreg0,
      max ‖i u‖ ‖L u‖ ≤ max 1 ‖L‖ * ‖u‖ := by
    intro u
    apply max_le
    · calc
        ‖i u‖ ≤ ‖u‖ := norm_nativeGraphValue_apply_le K hnu z₀ A0 hA0 hreg0 u
        _ = 1 * ‖u‖ := (one_mul _).symm
        _ ≤ max 1 ‖L‖ * ‖u‖ :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg u)
    · exact (L.le_opNorm u).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg u))
  exact graphFirstProjection_compact_transfer
    (nativeClosedGraph K hnu z₀ A hA hreg).toSubmodule i L (max 1 ‖L‖)
    (zero_le_one.trans (le_max_left _ _)) hp hb hc

end KnotHolonomy.Handoff20261011.NativeGraphCompactDomainTransfer
