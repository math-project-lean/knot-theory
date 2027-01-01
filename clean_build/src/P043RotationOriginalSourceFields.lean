import P043RotationOriginalSourceBase

/-! The actual original tensor supplies the retained SOURCE family.
The coefficient-family readback is isolated from the local tensor proof
so the large same-witness construction remains opaque during elaboration. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 300000
set_option synthInstance.maxHeartbeats 300000
set_option maxRecDepth 8192
open Set Function Bundle Manifold
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationOriginalSource
open Geometry.GG02 Geometry.GG02.NormalizedFamily809
open Geometry.GG02.Reentry983 Geometry.GG02.Reentry984 Geometry.GG02.Reentry996
open Geometry.GG06.Rescue809 Geometry.GG02.OriginalFrame809
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceOpenCollarGluing
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001 SourceActualCapAttachment
open KnotHolonomy.P002I02 KnotHolonomy.P036OriginalNativePhysicalCore
open P026Ordinary P037OriginalSourceSections P037PairedNative
open GG28Construction
open P026FullBundle P026FullFamilyGroupoid
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega)
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
variable (R : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
    (originalNativeAdjoint S) 1) (s : OriginalCore S 1 R)

def one (i : AllRetainedIndex x d n S) (z : E4) : E4 →L[ℝ] AdjointModel :=
  continuousMultilinearCurryFin1 ℝ E4 AdjointModel
    (P043RotationNoncap.ordered x d n S R s (noncapIndex x d n S i) z)

theorem one_apply (i : AllRetainedIndex x d n S) (z v : E4) :
    one x d n S R s i z v =
      P043RotationNoncap.ordered x d n S R s (noncapIndex x d n S i) z (fun _=>v) := by
  rw [one,continuousMultilinearCurryFin1_apply]
  congr 1

variable (hn : 0<n) (β : ℝ) (D : Family x d n S hn β)

theorem one_covariant_family
    (hD : ∀ {i j : P026NoncapBundle.Index x d n S}
      (A : P026FullBundle.Arrow x d n S hn β (.inr (.inr i)) (.inr (.inr j))) z,
      D.E A z=A.noncap.transition z)
    (i j : AllRetainedIndex x d n S)
    (A : P026FullBundle.Arrow x d n S hn β
      (allRetainedIndex x d n S i) (allRetainedIndex x d n S j))
    (z : E4) (hz : z∈A.base.source) (v : E4) :
    one x d n S R s j (A.base z) (fderiv ℝ A.base z v)=
      D.E A z (one x d n S R s i z v) := by
  rcases i with ⟨ii,⟨i,hi⟩⟩
  rcases j with ⟨jj,⟨j,hj⟩⟩
  subst ii
  subst jj
  simp only [one_apply,noncapIndex_mk]
  exact (P043RotationNoncap.ordered_covariant x d n S R s A.noncap z hz (fun _=>v)).trans
    (congrArg (fun L : AdjointModel ≃ₗᵢ[ℝ] AdjointModel=>
      L (P043RotationNoncap.ordered x d n S R s i z (fun _=>v))) (hD A z).symm)

def sourceSectionFamily
    (hD : ∀ {i j : P026NoncapBundle.Index x d n S}
      (A : P026FullBundle.Arrow x d n S hn β (.inr (.inr i)) (.inr (.inr j))) z,
      D.E A z=A.noncap.transition z) :
    AllRetainedSourceSection x d n S hn β D where
  scalar := fun _ _=>0
  one := one x d n S R s
  two := fun _ _=>0
  scalar_compatible := by intro i j A z hz; exact (map_zero _).symm
  one_compatible := one_covariant_family x d n S R s hn β D hD
  two_compatible := by intro i j A z hz v; exact (map_zero _).symm

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationOriginalSource
