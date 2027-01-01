import P043RotationNoncap
import P043RotationOriginalFamilyReads
import P037PairedAllRetainedSourceFields
import Mathlib.Analysis.Normed.Module.Multilinear.Curry

/-! A producer of the P037 original retained SOURCE section from the
unchanged original native one-form core. The source section is an output,
with all covariance derived from the original core. It is not an extra
rotation or compatibility premise. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 220000
set_option synthInstance.maxHeartbeats 300000
set_option maxRecDepth 8192

open Set Function Bundle Manifold
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationOriginalSource
open Geometry.GG02 Geometry.GG02.NormalizedFamily809
open Geometry.GG02.Reentry983 Geometry.GG02.Reentry984 Geometry.GG02.Reentry996
open Geometry.GG06.Rescue809 Geometry.GG02.OriginalFrame809
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry ASDCharacteristicNumbers
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceOpenCollarGluing
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001 SourceActualCapAttachment
open KnotHolonomy.P002I02 KnotHolonomy.P036OriginalNativePhysicalCore
open P026Ordinary P037OriginalSourceSections P037PairedNative
open KnotHolonomy.FullContracts20261013.ASDNormalConventions

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega)

local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion

def noncapIndex (i : AllRetainedIndex x d n S) : P026NoncapBundle.Index x d n S :=
  Classical.choose i.property

theorem noncapIndex_read (i : AllRetainedIndex x d n S) :
    i.val = .inr (.inr (noncapIndex x d n S i)) := Classical.choose_spec i.property

theorem noncapIndex_mk (i : P026NoncapBundle.Index x d n S) :
    noncapIndex x d n S ⟨.inr (.inr i),⟨i,rfl⟩⟩ = i := by
  have h := noncapIndex_read x d n S ⟨.inr (.inr i),⟨i,rfl⟩⟩
  exact (Sum.inr.inj (Sum.inr.inj h)).symm

variable (hn : 0<n) (anchor : Circle)
  (w : P037SameWitness.Paired x d n S hn anchor) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S)
  (pos : PositiveNormalConvention S)
  (hR : ReductionEndCondition S.bundle S.normalReduction)

theorem coefficient_noncap {i j : P026NoncapBundle.Index x d n S}
    (A : P026FullBundle.Arrow x d n S hn w.Q.D7.charts.beta (.inr (.inr i)) (.inr (.inr j)))
    (z : E4) :
    (originalCoefficientFamily x d n S hn anchor w hS hAb pos hR).E A z =
      A.noncap.transition z := by
  letI : NeZero n := ⟨Nat.ne_of_gt hn⟩
  exact P043RotationOriginalFamilyReads.noncap w.Q.g w.Q.D5 hS hAb pos anchor hR
    (P026OriginalContext.originalD20 x d n S anchor) A z


end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationOriginalSource
