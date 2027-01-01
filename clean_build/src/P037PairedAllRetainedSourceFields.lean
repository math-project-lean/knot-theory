import P037OriginalAllRetainedSource
import P037OriginalSourceSelectedReadout

/-! Actual same-witness cap fields from original retained SOURCE-only
sections. The only fibre readout is the unchanged original initialFrame;
no auxiliary cap value or cap compatibility is an input. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096
open Set Function Filter Topology MeasureTheory
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P037PairedNative
open Geometry.GG02.NormalizedFamily809 Geometry.GG41Original
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open SourceCapFilledChartedSpace SourceCapFilledSmoothManifold
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001 SourceActualTwoCapComplement
open SourceActualTwoCapMetricPieces001
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry

universe u v
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hn : 0<n) (anchor : Circle)
  (w : P037SameWitness.Paired x d n S hn anchor) (hS : S.GeometryConditions)
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local instance : MeasurableSpace (CapFilledCarrier x d n) := borel _
local instance : BorelSpace (CapFilledCarrier x d n) := ⟨rfl⟩

open GG28Construction P026FullBundle P026FullFamilyGroupoid
open Geometry.GG26CanonicalFibre
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry ASDCharacteristicNumbers
open KnotHolonomy.FullContracts20261013.ASDNormalConventions

variable (hAb : EndpointIndexContracts.AbelianBoundary S)
  (pos : PositiveNormalConvention S)
  (hR : ReductionEndCondition S.bundle S.normalReduction)

open P037OriginalSourceSections

abbrev AllRetainedOriginalSourceSection := AllRetainedSourceSection x d n S hn w.Q.D7.charts.beta
  (originalCoefficientFamily x d n S hn anchor w hS hAb pos hR)

variable (s : AllRetainedOriginalSourceSection x d n S hn anchor w hS hAb pos hR)
  (i : Normalized809Index x d n S)

def actualAllRetainedCanonicalScalar : E4 → V S hS hAb anchor :=
  fun y => initialFrame S hS hAb anchor (canonicalScalar s i y)
#print axioms actualAllRetainedCanonicalScalar

def actualAllRetainedCanonicalOne : E4 → E4 →L[ℝ] V S hS hAb anchor :=
  fun y => (initialFrame S hS hAb anchor).toContinuousLinearEquiv.toContinuousLinearMap.comp (canonicalOne s i y)
#print axioms actualAllRetainedCanonicalOne

def actualAllRetainedCanonicalTwo : E4 → E4 [⋀^Fin 2]→L[ℝ] V S hS hAb anchor :=
  fun y => (initialFrame S hS hAb anchor).toContinuousLinearEquiv.toContinuousLinearMap.compContinuousAlternatingMap (canonicalTwo s i y)
#print axioms actualAllRetainedCanonicalTwo

variable (j : AllRetainedIndex x d n S)
  (A : Arrow x d n S hn w.Q.D7.charts.beta i (allRetainedIndex x d n S j))

def actualAllRetainedFixedScalar : E4 → V S hS hAb anchor :=
  fun y => initialFrame S hS hAb anchor (pullScalar s j A y)
#print axioms actualAllRetainedFixedScalar

def actualAllRetainedFixedOne : E4 → E4 →L[ℝ] V S hS hAb anchor :=
  fun y => (initialFrame S hS hAb anchor).toContinuousLinearEquiv.toContinuousLinearMap.comp (pullOne s j A y)
#print axioms actualAllRetainedFixedOne

def actualAllRetainedFixedTwo : E4 → E4 [⋀^Fin 2]→L[ℝ] V S hS hAb anchor :=
  fun y => (initialFrame S hS hAb anchor).toContinuousLinearEquiv.toContinuousLinearMap.compContinuousAlternatingMap (pullTwo s j A y)
#print axioms actualAllRetainedFixedTwo

variable (U : Set E4)
  (L : ∀ y : U, SourceLiftAt (hn:=hn) (β:=w.Q.D7.charts.beta)
    (index:=allRetainedIndex x d n S) i y.val)

def actualAllRetainedChosenScalar : E4 → V S hS hAb anchor :=
  fun y => initialFrame S hS hAb anchor (copiedScalar s U i L y)
#print axioms actualAllRetainedChosenScalar

def actualAllRetainedChosenOne : E4 → E4 →L[ℝ] V S hS hAb anchor :=
  fun y => (initialFrame S hS hAb anchor).toContinuousLinearEquiv.toContinuousLinearMap.comp (copiedOne s U i L y)
#print axioms actualAllRetainedChosenOne

def actualAllRetainedChosenTwo : E4 → E4 [⋀^Fin 2]→L[ℝ] V S hS hAb anchor :=
  fun y => (initialFrame S hS hAb anchor).toContinuousLinearEquiv.toContinuousLinearMap.compContinuousAlternatingMap (copiedTwo s U i L y)
#print axioms actualAllRetainedChosenTwo

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P037PairedNative
