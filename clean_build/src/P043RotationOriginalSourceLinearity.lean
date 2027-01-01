import P043RotationOriginalSourceSectionSmooth

/-! Exact linearity of the actual original one-form source field, factored
at an arbitrary original coefficient family before large data are inserted. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 300000
set_option maxRecDepth 8192
open Set Function
open scoped Topology ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationOriginalSource
open Geometry.GG02.NormalizedFamily809 GG28Construction
open P026FullBundle P026FullFamilyGroupoid P037OriginalSourceSections
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001
open KnotHolonomy.P002I02 KnotHolonomy.P036OriginalNativePhysicalCore
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega)
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
variable (R : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
  (originalNativeAdjoint S) 1)

theorem one_add (s t : OriginalCore S 1 R) (i : AllRetainedIndex x d n S) (z : E4) :
    one x d n S R (s+t) i z=one x d n S R s i z+one x d n S R t i z := by
  unfold one
  rw [P043RotationNoncap.ordered_add]
  exact map_add (continuousMultilinearCurryFin1 ℝ E4 AdjointModel) _ _

theorem one_smul (c : ℝ) (s : OriginalCore S 1 R) (i : AllRetainedIndex x d n S) (z : E4) :
    one x d n S R (c•s) i z=c•one x d n S R s i z := by
  unfold one
  rw [P043RotationNoncap.ordered_smul]
  exact map_smul (continuousMultilinearCurryFin1 ℝ E4 AdjointModel) c _

variable (hn : 0<n) (β : ℝ) (D : Family x d n S hn β)
  (hD : ∀ {i j : P026NoncapBundle.Index x d n S}
    (A : P026FullBundle.Arrow x d n S hn β (.inr (.inr i)) (.inr (.inr j))) z,
    D.E A z=A.noncap.transition z)

theorem sourceSectionFamily_one_add (s t : OriginalCore S 1 R)
    (i : AllRetainedIndex x d n S) (z : E4) :
    (sourceSectionFamily x d n S R (s+t) hn β D hD).one i z=
      (sourceSectionFamily x d n S R s hn β D hD).one i z+
      (sourceSectionFamily x d n S R t hn β D hD).one i z := by
  rw [sourceSectionFamily_one x d n S hn β R (s+t) D hD i,
    sourceSectionFamily_one x d n S hn β R s D hD i,
    sourceSectionFamily_one x d n S hn β R t D hD i]
  exact one_add x d n S R s t i z

theorem sourceSectionFamily_one_smul (c : ℝ) (s : OriginalCore S 1 R)
    (i : AllRetainedIndex x d n S) (z : E4) :
    (sourceSectionFamily x d n S R (c•s) hn β D hD).one i z=
      c•(sourceSectionFamily x d n S R s hn β D hD).one i z := by
  rw [sourceSectionFamily_one x d n S hn β R (c•s) D hD i,
    sourceSectionFamily_one x d n S hn β R s D hD i]
  exact one_smul x d n S R c s i z

#print axioms sourceSectionFamily_one_add
#print axioms sourceSectionFamily_one_smul
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationOriginalSource
