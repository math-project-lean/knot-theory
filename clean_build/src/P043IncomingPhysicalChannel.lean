import P053N12OriginalIncomingPhysicalChannel

import P039ActualCapMeasure
import P039OriginalChannelOperator

/-! Actual incoming finite-equivariant physical channel. Every geometric
field is read from the same original P037 cap, and the scalar is the N01
construction. Its measure is the original physical pushforward; the degree
normalization occurs exactly once. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 300000
set_option maxRecDepth 8192
open Set Function MeasureTheory
open scoped Topology ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043IncomingPhysicalChannel
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment
open Geometry.GG26CanonicalFibre Geometry.GG41Original Geometry.GG41Product
open P037IncomingAuxiliary P037IncomingGeometry P037OriginalFlat
open P036OriginalTargetDensity P039OriginalChannelOperator

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) [NeZero n]
  (hS : S.GeometryConditions) (hAb : AbelianBoundary S) (anchor : Circle)
  (B : GG41OriginalSelection x d n S hn anchor)
  (D26 : GG26Data x d S hS hAb anchor)
local instance : MeasurableSpace (ActualIncomingNativeCap x d) := borel _
local instance : BorelSpace (ActualIncomingNativeCap x d) := ⟨rfl⟩
local notation "D" => P043IncomingPhysicalAtlas.cover x d n
local notation "A" => P043IncomingPhysicalAtlas.atlas x d n
local notation "g" => P043IncomingPhysicalMetric.metric x d n hn S anchor B hS
local notation "V" => nativeFibres x d S hS hAb anchor A
local notation "Bc" => P043QuotientCoefficients.adjoint x d S hS hAb anchor D26 D
local notation "R" => P043QuotientCoefficients.ordered x d S hS hAb anchor D26 D
local notation "Ra" => P043QuotientCoefficients.alternating x d S hS hAb anchor D26 D
local notation "b" => (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis

def weightedCore (delta mu : ℝ) :=
  weightedNormalizedCore (channel x d n hn S hS hAb anchor B D26 delta mu)
    (coefficientLaws x d n hn S hS hAb anchor B D26 delta mu)

theorem original_measure (delta mu : ℝ) :
    (channel x d n hn S hS hAb anchor B D26 delta mu).measure=
      Measure.map (physicalProjection x d n)
        (P039ActualCapMeasure.Incoming.physicalNativeMeasure x d n hn S hS) :=
  (P039ActualCapMeasure.Incoming.physicalNativeMeasure_pushforward x d n hn S hS).symm

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043IncomingPhysicalChannel
