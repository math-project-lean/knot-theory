import KnotHolonomy.Dots.ParameterDomain
import KnotHolonomy.Dots.FamilyInterface
import KnotHolonomy.Handoff20261011.TargetConvention
import KnotHolonomy.Geometry.IntrinsicImmersedDisk

/-!
The literal target and parameter carriers shared by the analytic and Floer contracts.
These definitions contain no configuration, count, invariant or regularity certificate.
The actual analytic construction is attached in FloerConstruction.
-/
noncomputable section
set_option autoImplicit false
namespace KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Interface
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Geometry.IntrinsicImmersedDisk
open KnotHolonomy.Handoff20261011.TargetConvention

/-- Exactly the rational strict-interior parameters of the original target family. -/
structure TargetSpectralPoint where
  m : ℕ
  hm : 2 ≤ m
  parameter : ParameterInterval m
  spectral : parameter ∈ spectralParameters m

namespace TargetSpectralPoint

def omega (x : TargetSpectralPoint) : HolonomyParameter :=
  parameterHolonomy x.m x.hm x.parameter

def representative (x : TargetSpectralPoint) : Representative := targetRepresentative x.m

def knot (x : TargetSpectralPoint) : Knot := targetKnot x.m

/-- The actual coefficient I-degree; fixed before constructing any complexes. -/
def coefficientWeight (x : TargetSpectralPoint) : ℝ := 2 * (x.omega : ℝ) - 1 / 2

theorem coefficientWeight_neg (x : TargetSpectralPoint) : x.coefficientWeight < 0 :=
  KnotHolonomy.small_holonomy_period_neg x.m x.hm x.parameter

/-- The existing numerical phase action, to be compared with an honest geometric action. -/
def phaseAction (x : TargetSpectralPoint) : ℝ :=
  (KnotHolonomy.concretePhaseModel x.m x.hm).action x.parameter

/-- A working disk on any representative of the same original target knot. -/
structure WorkingDisk (x : TargetSpectralPoint) where
  representative : Representative
  knot_eq : KnotHolonomy.Unknotting.KnotType.mk representative = x.knot
  disk : ImmersedDisk representative

/-- The original unrestricted proper-disk domain; no negative-count bound or P>0. -/
structure OriginalProperDisk (x : TargetSpectralPoint) where
  representative : Representative
  knot_eq : KnotHolonomy.Unknotting.KnotType.mk representative = x.knot
  disk : IntrinsicProperImmersedDisk representative

def workingPositiveCount {x : TargetSpectralPoint} (d : x.WorkingDisk) : ℕ :=
  positiveDoublePointCount d.disk

def originalPositiveCount {x : TargetSpectralPoint} (d : x.OriginalProperDisk) : ℕ :=
  intrinsicPositiveDoublePointCount d.disk

end TargetSpectralPoint
end KnotHolonomy.FullContracts20261013.FloerObjects
