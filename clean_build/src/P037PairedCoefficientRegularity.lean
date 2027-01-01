import P037SelectedCoefficientRegularity

/-! The same original GG28 coefficient family on the actual augmented native atlas. Smoothness is for a fixed genuine arrow; composition, inverse, and identity are the original full-family laws. -/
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

variable (j : Normalized809Index x d n S)

/-- Smoothness is asserted for a specified native arrow, never for a
pointwise arbitrary choice of native arrows. -/
theorem actualArrowCoefficient_smooth
    (a : (atlas x d n S hn anchor w j).native.Arrow) :
    ContDiffOn ℝ ∞ (fun y => (actualArrowCoefficient x d n S hn anchor w hS hAb pos hR j a y).toContinuousLinearEquiv.toContinuousLinearMap)
      ((atlas x d n S hn anchor w j).native.arrowDomain a) :=
  selectedCoefficient_smooth x d n S hn (atlas x d n S hn anchor w j)
    (originalCoefficientFamily x d n S hn anchor w hS hAb pos hR) a

theorem actualArrowCoefficient_inverse_smooth
    (a : (atlas x d n S hn anchor w j).native.Arrow) :
    ContDiffOn ℝ ∞ (fun y => (actualArrowCoefficient x d n S hn anchor w hS hAb pos hR j a y).symm.toContinuousLinearEquiv.toContinuousLinearMap)
      ((atlas x d n S hn anchor w j).native.arrowDomain a) :=
  selectedCoefficient_inverse_smooth x d n S hn (atlas x d n S hn anchor w j)
    (originalCoefficientFamily x d n S hn anchor w hS hAb pos hR) a

/-- Actual initial-frame readout varies smoothly along that same fixed arrow. -/
theorem actualInitialFibreFrame_smooth
    (a : (atlas x d n S hn anchor w j).native.Arrow) (i : w.Q.D7.native.Chart) :
    ContDiffOn ℝ ∞ (fun y => (actualInitialFibreFrame x d n S hn anchor w hS hAb pos hR j a y i).toContinuousLinearEquiv.toContinuousLinearMap)
      ((atlas x d n S hn anchor w j).native.arrowDomain a) := by
  change ContDiffOn ℝ ∞ (fun y =>
    (initialFrame S hS hAb anchor).toContinuousLinearEquiv.toContinuousLinearMap.comp
      ((actualArrowCoefficient x d n S hn anchor w hS hAb pos hR j a y).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
          (selectedCoordinates x d n S hS hAb anchor hn w.Q.D7 i).toContinuousLinearEquiv.toContinuousLinearMap)) _
  exact contDiffOn_const.clm_comp
    ((actualArrowCoefficient_inverse_smooth x d n S hn anchor w hS hAb pos hR j a).clm_comp contDiffOn_const)

theorem actualArrowCoefficient_compose
    (a b : (atlas x d n S hn anchor w j).native.Arrow)
    (h : (atlas x d n S hn anchor w j).native.targetChart a =
      (atlas x d n S hn anchor w j).native.sourceChart b)
    (y : E4) (hy : y ∈ (atlas x d n S hn anchor w j).native.arrowDomain a)
    (hz : (atlas x d n S hn anchor w j).native.arrow a y ∈
      (atlas x d n S hn anchor w j).native.arrowDomain b) :
    actualArrowCoefficient x d n S hn anchor w hS hAb pos hR j
      ((atlas x d n S hn anchor w j).laws.compose a b h) y =
    (actualArrowCoefficient x d n S hn anchor w hS hAb pos hR j a y).trans
      (actualArrowCoefficient x d n S hn anchor w hS hAb pos hR j b
        ((atlas x d n S hn anchor w j).native.arrow a y)) :=
  P026SelectedFamilyBundle.selectedCompose x d n S hn (atlas x d n S hn anchor w j)
    (originalCoefficientFamily x d n S hn anchor w hS hAb pos hR) a b h y hy hz

theorem actualArrowCoefficient_inverse
    (a : (atlas x d n S hn anchor w j).native.Arrow) (y : E4)
    (hy : y ∈ (atlas x d n S hn anchor w j).native.arrowDomain a) :
    actualArrowCoefficient x d n S hn anchor w hS hAb pos hR j
      ((atlas x d n S hn anchor w j).laws.inverse a)
      ((atlas x d n S hn anchor w j).native.arrow a y) =
    (actualArrowCoefficient x d n S hn anchor w hS hAb pos hR j a y).symm :=
  P026SelectedFamilyBundle.selectedInverse x d n S hn (atlas x d n S hn anchor w j)
    (originalCoefficientFamily x d n S hn anchor w hS hAb pos hR) a y hy

theorem actualArrowCoefficient_identity
    (i : (atlas x d n S hn anchor w j).native.Chart) (y : E4)
    (hy : y ∈ (atlas x d n S hn anchor w j).native.domain i) :
    actualArrowCoefficient x d n S hn anchor w hS hAb pos hR j
      ((atlas x d n S hn anchor w j).laws.identity i) y = LinearIsometryEquiv.refl ℝ _ :=
  P026SelectedFamilyBundle.selectedIdentity x d n S hn (atlas x d n S hn anchor w j)
    (originalCoefficientFamily x d n S hn anchor w hS hAb pos hR) i y hy

#print axioms actualArrowCoefficient_smooth
#print axioms actualArrowCoefficient_inverse_smooth
#print axioms actualInitialFibreFrame_smooth
#print axioms actualArrowCoefficient_compose
#print axioms actualArrowCoefficient_inverse
#print axioms actualArrowCoefficient_identity
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P037PairedNative
