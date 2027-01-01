import KnotHolonomy.ContractRevision20261021.ASDSetup
import KnotHolonomy.ContractRevision20261021.CoreGraphSequence
import KnotHolonomy.ContractRevision20261021.OriginalCanonicalWeakFamily

/-!
One actual curvature for each E21 solution on each original geometric Raw.
The reference curvature is recovered from the SAME genuine graph sequence;
the background and derivative are the zero and first tensors of the SAME
proved canonical weak family. No independent reference-curvature or weak-jet
assumption is added. The conclusion is actual weak curvature representation,
not yet its global energy, axis regularity, Fredholm index or bulk formula.

UNVERIFIED SOURCE until its exact dependency chain and fresh audit pass.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold BigOperators

namespace KnotHolonomy.ContractRevision20261021.ActualSolutionCurvature
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ContractRevision20261021.OriginalCanonicalWeakFamily
open KnotHolonomy.ContractRevision20261020.NativeWeakCurvatureConstruction
open KnotHolonomy.ContractRevision20261020.NativeReferenceCurvatureFromSolution
open KnotHolonomy.ContractRevision20261020.NativeCurvatureUniqueness
universe u

variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : KnotHolonomy.FullContracts20261013.ASDSetup.Raw.{u} d nu omega)
  (hS : S.GeometryConditions)
local instance actualSolutionCurvatureMeasurable :
    MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)

theorem referenceCurvature_exists
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S) :
    ∃ Fref : KnotHolonomy.ContractRevision20261021.ASDClosedGraph.TwoForm S.bundle,
      KnotHolonomy.ContractRevision20261021.ASDClosedGraph.CurvatureRepresents
        S.bundle S.reference.val.val Fref := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  obtain ⟨a, b, F, hF, htarget, ha, hb⟩ :=
    KnotHolonomy.ContractRevision20261021.CoreGraphSequence.originalCoreGraph_sequence
      S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference S.nativeAdjoint S.order u
  exact ⟨subtractCoreCurvature S.bundle S.adjoint S.reference S.nativeAdjoint
      (a 0).val.val (a 0).val.property.1 (F 0),
    subtractCoreCurvature_represents S.bundle S.adjoint S.reference S.nativeAdjoint
      (a 0).val.val (a 0).val.property.1 (F 0) (hF 0)⟩

def referenceCurvature
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S) :
    KnotHolonomy.ContractRevision20261021.ASDClosedGraph.TwoForm S.bundle :=
  Classical.choose (referenceCurvature_exists S u)

theorem referenceCurvature_represents
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S) :
    KnotHolonomy.ContractRevision20261021.ASDClosedGraph.CurvatureRepresents
      S.bundle S.reference.val.val (referenceCurvature S u) :=
  Classical.choose_spec (referenceCurvature_exists S u)

theorem referenceCurvature_independent_solution
    (u v : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S) :
    referenceCurvature S u = referenceCurvature S v :=
  curvatureRepresents_unique S.bundle S.reference.val.val
    (referenceCurvature S u) (referenceCurvature S v)
    (referenceCurvature_represents S u) (referenceCurvature_represents S v)

/-- The full weak family uses this one configuration's full jet array. -/
def canonicalFamily
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Configuration S) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
    KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev.WeakJetWitness
      ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val
      KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis
      S.measure (fun _ => 1) 1 (S.order-1) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  exact originalSobolev_canonicalWeakWitness S.bundle S.adjoint S.atlas
    S.metricData.metric S.measure S.reference.val.val S.nativeAdjoint
    hS.volume 1 (S.order-1) u

def canonicalBackground
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Configuration S) :
    ASDAdjoint.CovariantTensor S.bundle 1 :=
  (canonicalFamily S hS u).val 0

def canonicalDerivative
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Configuration S) :
    ASDAdjoint.CovariantTensor S.bundle 2 :=
  (canonicalFamily S hS u).val ⟨1, by have hm := hS.order_admissible; omega⟩

theorem canonicalBackground_realizes
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Configuration S) :
    KnotHolonomy.ContractRevision20261021.ASDDomains.PhysicalRealization
      S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint 1 (S.order-1) (fun _ => 1)
      u (canonicalBackground S hS u) :=
  originalSobolev_canonicalWeakWitness_physical S.bundle S.adjoint S.atlas
    S.metricData.metric S.measure S.reference.val.val S.nativeAdjoint
    hS.volume 1 (S.order-1) u

theorem canonicalDerivative_weak
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Configuration S) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
    KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev.WeakCovariantDerivative
      ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val
      KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis
      (canonicalBackground S hS u) (canonicalDerivative S hS u) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  exact (canonicalFamily S hS u).property.2.1
    ⟨0, by have hm := hS.order_admissible; omega⟩

def actualCurvature
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S) :
    KnotHolonomy.ContractRevision20261021.ASDClosedGraph.TwoForm S.bundle :=
  actualWeakCurvature S.bundle (canonicalBackground S hS u.val)
    (canonicalDerivative S hS u.val) (referenceCurvature S u)

/-- A single actual F is now supplied without a weak derivative premise. -/
theorem actualCurvature_represents
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S) :
    KnotHolonomy.ContractRevision20261021.ASDClosedGraph.OriginalCurvatureRepresents
      S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference S.nativeAdjoint S.order u.val (actualCurvature S hS u) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  exact ⟨canonicalBackground S hS u.val, canonicalDerivative S hS u.val,
    referenceCurvature S u, canonicalBackground_realizes S hS u.val,
    canonicalDerivative_weak S hS u.val, referenceCurvature_represents S u,
    actualWeakCurvature_identity S.bundle S.measure _ _ _⟩

#print axioms referenceCurvature_exists
#print axioms referenceCurvature_represents
#print axioms referenceCurvature_independent_solution
#print axioms canonicalBackground_realizes
#print axioms canonicalDerivative_weak
#print axioms actualCurvature_represents
end KnotHolonomy.ContractRevision20261021.ActualSolutionCurvature
