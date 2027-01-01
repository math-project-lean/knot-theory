import P037PairedNativeLift
import P037NativeLiftOrientation

/-! Actual prescribed metrics on auxiliary finite selections of the SAME
original normalized native chart family. Old selected charts retain exactly
their old metric; extra charts use the actual original D5 and physical tuple.
No metric equality, orientation or Hodge result is an input premise. -/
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

/-- The actual full original GG28/GG29 family, using the unchanged Q metric,
D5 and late reduction. It is reused on the added original chart, rather than
replacing an arbitrary old selected fibre transition by the identity. -/
def originalCoefficientFamily : Family x d n S hn w.Q.D7.charts.beta :=
  (P026Original.ofOriginal x d n S hS hAb pos anchor hn w.Q hR).D29.ordinary.family

/-- Reading this family on the old selected atlas is exactly its actual
original GG28 model operator, including the original finite deck action. -/
theorem originalCoefficientFamily_selected (a : w.Q.D7.native.Arrow) (y : E4) :
    (originalCoefficientFamily x d n S hn anchor w hS hAb pos hR).E
      (selectedArrow x d n S hn w.Q.D7 a
        (w.Q.D7.charts.finite.index (w.Q.D7.native.sourceChart a))
        (w.Q.D7.charts.finite.index (w.Q.D7.native.targetChart a)) rfl rfl) y =
      (P026Original.ofOriginal x d n S hS hAb pos anchor hn w.Q hR).D28.model.transition a y :=
  (P026Original.ofOriginal x d n S hS hAb pos anchor hn w.Q hR).D29.ordinary.selected_prescribed a y

variable (j : Normalized809Index x d n S)
  (a : (atlas x d n S hn anchor w j).native.Arrow) (y : E4)

/-- The genuine full-family coefficient map for this actual native arrow.
It carries all original physical and root-character transition data. -/
def actualArrowCoefficient : ModelMap :=
  P026SelectedFamilyBundle.selectedTransition x d n S hn
    (atlas x d n S hn anchor w j)
    (originalCoefficientFamily x d n S hn anchor w hS hAb pos hR) a y

/-- Pull back the old selected coefficient through the actual inverse
GG28 transition, then read the prescribed initial cap fibre. -/
def actualInitialFibreFrame (i : w.Q.D7.native.Chart) :
    selectedFibre x d n S hS hAb anchor hn w.Q.D7 i ≃ₗᵢ[ℝ]
      V S hS hAb anchor :=
  ((selectedCoordinates x d n S hS hAb anchor hn w.Q.D7 i).trans
    (actualArrowCoefficient x d n S hn anchor w hS hAb pos hR j a y).symm).trans
    (initialFrame S hS hAb anchor)

#print axioms originalCoefficientFamily
#print axioms originalCoefficientFamily_selected
#print axioms actualArrowCoefficient
#print axioms actualInitialFibreFrame
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P037PairedNative
