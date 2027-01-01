import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC20OriginalSmoothPairs
import KnotHolonomy.ContractRevision20261109.SourceActualCapInteriorModel
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open Set Function CategoryTheory Manifold Convexity
open scoped Topology ContDiff Manifold Simplicial
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC20Actual
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceCapBranchedCarrier SourceCapFilledChartedSpace SourceActualCapInteriorModel
open KnotHolonomy.Geometry.SurfaceHomology
open KnotHolonomy.Topology.SingularLoopClass
open DifferentialGeometry.Topology
section ActualCap
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)

/-- Literal original filled carrier; no substitute finite model. -/
abbrev Filled := CapFilledCarrier x d n
abbrev filledSingular : SSet.{0} := TopCat.toSSet.obj (TopCat.of (Filled x d n))

/-- The original intrinsic boundary as complement of the original open
interior, not an added trace condition. -/
def filledBoundary : Set (Filled x d n) := (capInteriorOpen x d n hn : Set (Filled x d n))ᶜ
abbrev filledBoundaryPair : TopPair.{0} :=
  TopPair.ofSubset (X := TopCat.of (Filled x d n)) (filledBoundary x d n hn)

/-- SAME actual filled halfspace model (not the Euclidean interior model). -/
def filledSmoothSingular : (filledSingular x d n).Subcomplex := by
  letI := capFilledChartedSpace x d n hn
  exact smoothSingularSubcomplex (𝓡∂ 4)

abbrev filledSmoothBoundaryPair : SSetPair.{0} :=
  (TopPair.toSSetPair.obj (filledBoundaryPair x d n hn)).restrict
    (filledSmoothSingular x d n hn)

def filledSmoothBoundaryInclusion :
    filledSmoothBoundaryPair x d n hn ⟶
      TopPair.toSSetPair.obj (filledBoundaryPair x d n hn) :=
  (TopPair.toSSetPair.obj (filledBoundaryPair x d n hn)).restrictι
    (filledSmoothSingular x d n hn)

/-- These two aliases preserve the original coefficient chain objects. -/
abbrev filledQChains := chainComplexQ (Filled x d n)
abbrev filledRelativeQChains :=
  (TopPair.toSSetPair.obj (filledBoundaryPair x d n hn)).chainComplex rationalCoeff
abbrev filledSmoothRelativeQChains :=
  (filledSmoothBoundaryPair x d n hn).chainComplex rationalCoeff

abbrev filledComplexCochain (k : ℕ) := Cochain (filledSingular x d n) k
abbrev filledRelativeComplexCochain (k : ℕ) :=
  RelativeCochain (TopPair.toSSetPair.obj (filledBoundaryPair x d n hn)) k
abbrev filledSmoothRelativeComplexCochain (k : ℕ) :=
  RelativeCochain (filledSmoothBoundaryPair x d n hn) k

/-- Actual relative comparison of chain objects, without asserting quasiiso. -/
def filledRelativeComparison :=
  SSetPair.chainComplexMap (filledSmoothBoundaryInclusion x d n hn) rationalCoeff

/-- An actual original-parameter consumer of the generic quotient D-law. -/
theorem filled_relative_d_sq (k : ℕ)
    (a : filledRelativeComplexCochain x d n hn k) :
    relativeCochainD (TopPair.toSSetPair.obj (filledBoundaryPair x d n hn)) (k + 1)
      (relativeCochainD (TopPair.toSSetPair.obj (filledBoundaryPair x d n hn)) k a) = 0 :=
  relativeCochainD_sq _ k a

/-- Boundary-relative smooth cochains have the SAME actual d²=0 law. -/
theorem filled_smooth_relative_d_sq (k : ℕ)
    (a : filledSmoothRelativeComplexCochain x d n hn k) :
    relativeCochainD (filledSmoothBoundaryPair x d n hn) (k + 1)
      (relativeCochainD (filledSmoothBoundaryPair x d n hn) k a) = 0 :=
  relativeCochainD_sq _ k a


abbrev originalRelativeCohomology (j : ℕ) :=
  (filledBoundaryPair x d n hn).singularCohomology rationalCoeff ℚ complexCoeff j
def forgetOriginalRelativeCohomology (j : ℕ) :
    originalRelativeCohomology x d n hn j ⟶
      TopCat.singularCohomology rationalCoeff ℚ complexCoeff (TopCat.of (Filled x d n)) j :=
  TopPair.singularCohomologyπ (filledBoundaryPair x d n hn) rationalCoeff ℚ complexCoeff j
#print axioms filled_smooth_relative_d_sq
#print axioms forgetOriginalRelativeCohomology
end ActualCap
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC20Actual
