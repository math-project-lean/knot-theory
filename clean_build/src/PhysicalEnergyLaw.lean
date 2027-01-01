import TailEntry
import ReverseCore
import MetricSymbol
import OriginalTargetTail
import NativePairNorm
import K036SourceInverse
import CylinderTravelEscape
import K036SourceAllOrders
import K036IncomingDeep
import K036IncomingField
import OriginalRestriction
import RetainedPairNorm
/-! Actual six pieces in the low graph presentation. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxRecDepth 12288
set_option maxHeartbeats 3900000
set_option synthInstance.maxHeartbeats 220000
set_option linter.unusedSectionVars false
namespace Knot036.Cutoff
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.P043OriginalWeight
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.P002I02 KnotHolonomy.P036OriginalNativePhysicalCore
open KnotHolonomy.P036OriginalNativeHodgeData
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.ContractRevision20261030
open ActualRegularBackgroundDifference ActualOriginalLowerClosure
open ActualReferencePairClosure ActualReferencePairFredholm
open P036OriginalTargetDensity P043OriginalProductCores
attribute [local instance] originalA07Add originalA07Module

open KnotHolonomy.FullContracts20261013.ASDNormalConventions
open ASDGeometry ASDAdjoint ASDCharacteristicNumbers
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001 SourceActualIncomingUnknotCollar001 SourceActualCapAttachment
open Geometry.GG02 Geometry.GG02.NormalizedFamily809 Geometry.GG26CanonicalFibre
open P037SameWitness P043NativeChannelCores P053N12OriginalCoreDefect
open Excision Excision.Piece
attribute [local instance] originalSourceAdd originalSourceModule originalTargetAdd originalTargetModule
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S) (pos : PositiveNormalConvention S)
  (anchor : Circle) (hn : 0<n) (w : Paired x d n S hn anchor)
  (hR : ReductionEndCondition S.bundle S.normalReduction)
  (tau : capAttachmentTimeOpen x d) (D26 : GG26Data x d S hS hAb anchor)
  (hphi : KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S (fun _ => True))
  (R1 : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
    (originalNativeAdjoint S) 1)
  (R0 : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
    (originalNativeAdjoint S) 0)
  (Ra : NativeAlternatingTensorData (originalNativeAtlas S) (OriginalNativeColour S)
    (originalNativeAdjoint S) 2)
  (R2 : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
    (originalNativeAdjoint S) 2)
  (D0 : actualGraphSource S →L[ℝ] actualGraphTarget S)
  (hD : actualGraphRealizes S 0 D0)

local notation "rate" => effectiveRate (reducible:=fun _ => True) (delta:=S.delta)
local notation "μ₀" => (fun side : Bool => -rate side)
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local notation "Cap" => P043N01ActualChannels.caps (x:=x) (d:=d) (n:=n) (S:=S)
  (hn:=hn) (hS:=hS) (hAb:=hAb) (anchor:=anchor) (w:=w) (D26:=D26)
  (reducible:=fun _ => True) (mu:=μ₀)
local notation "C" => P043N01ActualChannels.compact (x:=x) (d:=d) (n:=n) (S:=S)
  (hn:=hn) (hS:=hS) (hAb:=hAb) (anchor:=anchor) (w:=w)
  (hphi:=hphi) (mu:=μ₀) (pos:=pos) (hReduction:=hR)
local notation "D" => P043N01ActualChannels.cylinders (x:=x) (d:=d) (n:=n) (S:=S)
  (hn:=hn) (hS:=hS) (hAb:=hAb) (anchor:=anchor) (w:=w) (D26:=D26)
  (hphi:=hphi) (mu:=μ₀)

local notation "std" => (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
open P037Hodge

theorem operator_law {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (g : E4 →L[ℝ] E4 →L[ℝ] ℝ) :
    EnergyLaw 4 g (P039CalibratedHodge.starOperator (std) W g) := by
  have he : ⇑(P039CalibratedHodge.starOperator (std) W g) =
      fun t : NativeAlternating 4 2 W => calibratedHodge (std) g 1 t :=
    funext (P039CalibratedHodge.starOperator_actual (std) W g)
  rw [he]
  exact calibrated_energy g

#print axioms operator_law

theorem closed_energy_law (i : (C).atlas.Chart) (z : (C).atlas.Model) :
    EnergyLaw (C).atlas.dimension ((C).metric.tensor i z) ((C).hodge.star i z) := by
  let F := GG28Construction.selectedFibre x d n S hS hAb anchor hn w.Q.D7 i
  let g := w.Q.D8.metric.tensor i z
  have he : ⇑((C).hodge.star i z) =
      (fun t : NativeAlternating 4 2 F => calibratedHodge (std) g 1 t) :=
    funext (P037OriginalNativeHodge.actual_selected_star x d n S hS hn hAb anchor w.Q i z)
  rw [he]
  exact calibrated_energy g

theorem incoming_energy_law (i : (D false).atlas.Chart) (z : (D false).atlas.Model) :
    EnergyLaw (D false).atlas.dimension ((D false).metric.tensor i z)
      ((D false).hodge.star i z) := by
  k036_done operator_law (W := (D false).colour i) ((D false).metric.tensor i z)

theorem outgoing_energy_law (i : (D true).atlas.Chart) (z : (D true).atlas.Model) :
    EnergyLaw (D true).atlas.dimension ((D true).metric.tensor i z)
      ((D true).hodge.star i z) := by
  k036_done operator_law (W := (D true).colour i) ((D true).metric.tensor i z)

#print axioms closed_energy_law
#print axioms incoming_energy_law
#print axioms outgoing_energy_law
end Knot036.Cutoff
end
