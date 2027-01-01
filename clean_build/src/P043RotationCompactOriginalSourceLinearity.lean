import P043RotationCompactOriginal
import P043RotationOriginalSourceLinearity

set_option linter.unusedSectionVars false

/-! Exact linearity and selected-chart readback of the actual retained
column of the compact rotation. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 300000
set_option maxRecDepth 8192
open Set Function
open scoped Topology ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationCompactOriginal
open Geometry.GG02 Geometry.GG02.NormalizedFamily809 GG28Construction
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects ASDAdjoint ASDGeometry ASDCharacteristicNumbers
open KnotHolonomy.FullContracts20261013.ASDNormalConventions
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001
open KnotHolonomy.P002I02 KnotHolonomy.P036OriginalNativePhysicalCore
open P037OriginalSourceSections P037PairedNative P037SameWitness
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hn : 0<n) [NeZero n]
  (anchor : Circle) (w : Paired x d n S hn anchor)
  (hS : S.GeometryConditions) (hAb : EndpointIndexContracts.AbelianBoundary S)
  (pos : PositiveNormalConvention S) (hR : ReductionEndCondition S.bundle S.normalReduction)
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local notation "D" => P026Original.ofOriginal x d n S hS hAb pos anchor hn w.Q hR
local notation "e" => selectedCoordinates x d n S hS hAb anchor hn w.Q.D7
variable (R : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
    (originalNativeAdjoint S) 1)

theorem source_one_add (s t : OriginalCore S 1 R) (i : AllRetainedIndex x d n S) (z : E4) :
    (source x d n S hn anchor w hS hAb pos hR R (s+t)).one i z=
      (source x d n S hn anchor w hS hAb pos hR R s).one i z+
      (source x d n S hn anchor w hS hAb pos hR R t).one i z := by
  exact P043RotationOriginalSource.sourceSectionFamily_one_add x d n S R hn w.Q.D7.charts.beta
    (originalCoefficientFamily x d n S hn anchor w hS hAb pos hR)
    (P043RotationOriginalSource.coefficient_noncap x d n S hn anchor w hS hAb pos hR)
    s t i z


theorem source_one_smul (c : ℝ) (s : OriginalCore S 1 R) (i : AllRetainedIndex x d n S) (z : E4) :
    (source x d n S hn anchor w hS hAb pos hR R (c•s)).one i z=
      c•(source x d n S hn anchor w hS hAb pos hR R s).one i z := by
  exact P043RotationOriginalSource.sourceSectionFamily_one_smul x d n S R hn w.Q.D7.charts.beta
    (originalCoefficientFamily x d n S hn anchor w hS hAb pos hR)
    (P043RotationOriginalSource.coefficient_noncap x d n S hn anchor w hS hAb pos hR)
    c s i z



#print axioms source_one_add
#print axioms source_one_smul
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationCompactOriginal
