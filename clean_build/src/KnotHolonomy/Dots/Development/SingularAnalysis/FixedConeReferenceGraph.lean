import KnotHolonomy.Dots.Development.SingularAnalysis.FixedConeParallelGraph
import KnotHolonomy.Dots.Development.SingularAnalysis.FixedConeReferenceStabilizer

/-! Literal original reference stabilizer in the actual compact B graph closure.
The conclusion uses the real native reference, its nonzero fixed-H class, and
constructed compact approximants. It does not assert global flatness or select
a self-adjoint singular extension. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
open Set Function Filter Topology Metric Manifold MeasureTheory Bundle
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise InnerProductSpace
namespace KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open SphereIntegration GaugeGeometry ManifoldConnections SU2HilbertTrace
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open ReferenceConnection
attribute [local instance] LieRing.ofAssociativeRing nativeSU2Module

/-- The unchanged diagonal generator as an actual native smooth Hilbert section. -/
def referenceSmoothSection (K : Representative) : ConeSmoothSection K HilbertSU2 :=
  ⟨fun _ => referenceColor, (contMDiff_trivial_section_iff (𝓡 3) HilbertSU2 _).mpr contMDiff_const⟩

/-- Actual reference parallelism transported through the existing Hilbert-to-original equivalence. -/
theorem referenceSmoothSection_parallel (K : Representative) (omega : ℝ) (p : Complement K) :
    hilbertNativeAdjointConnection (𝓡 3) (referenceConnection K omega)
      (referenceConnection_mem_su2 K omega) (referenceSmoothSection K) p = 0 := by
  ext v
  change hilbertNativeAdjointConnection (𝓡 3) (referenceConnection K omega)
    (referenceConnection_mem_su2 K omega)
    (fun _ => toActual.symm (⟨KnotHolonomy.Analysis.SU2AngularConnection.H, H_mem_su2⟩ : su2)) p v = 0
  rw [hilbertNativeAdjointConnection_fromActual (𝓡 3) _ _ _ p v mdifferentiableAt_const]
  change toActual.symm (knotReferenceNativeAdjointConnection K omega
    (fun _ => (⟨KnotHolonomy.Analysis.SU2AngularConnection.H, H_mem_su2⟩ : su2)) p v) = 0
  rw [knotReferenceNative_diagonal_parallel, map_zero]

/-- The already constructed actual reference H class has compact B graph approximants with output tending to zero. -/
theorem referenceStabilizerH_mem_closedCompactHessianGraph (K : Representative) {nu : ℝ}
    (hnu : 0 < nu) (z₀ : Circle) (omega : ℝ) :
    (referenceStabilizerH K hnu z₀, 0) ∈ closedCompactHessianGraph K hnu z₀
      (referenceConnection K omega) (referenceConnection_mem_su2 K omega)
      (referenceConnection_contMDiff K omega) := by
  exact smoothParallel_mem_closedCompactHessianGraph K hnu z₀
    (referenceConnection K omega) (referenceConnection_mem_su2 K omega)
    (referenceConnection_contMDiff K omega) (referenceSmoothSection K)
    (referenceSmoothSection_parallel K omega) 1 (fun _ => referenceColor_norm)

/-- A genuine nonzero diagonal null vector in the actual closed compact-core relation. -/
theorem exists_nonzero_reference_closedCompactHessianGraph (K : Representative) {nu : ℝ}
    (hnu : 0 < nu) (z₀ : Circle) (omega : ℝ) (b : Complement K) :
    ∃ u : H K nu, u ≠ 0 ∧ (u, 0) ∈ closedCompactHessianGraph K hnu z₀
      (referenceConnection K omega) (referenceConnection_mem_su2 K omega)
      (referenceConnection_contMDiff K omega) :=
  ⟨referenceStabilizerH K hnu z₀, referenceStabilizerH_ne_zero K hnu z₀ b,
    referenceStabilizerH_mem_closedCompactHessianGraph K hnu z₀ omega⟩

end KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone
