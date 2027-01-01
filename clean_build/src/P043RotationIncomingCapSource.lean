import P043RotationIncomingCapSourceNative
import Mathlib.Analysis.Normed.Module.Multilinear.Curry

/-! The actual incoming quotient core produces its full incoming SOURCE
section in the identical original D29 coefficient family.  Every genuine
arrow is read through the preserved finite deck germ, including the axis. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 120000
set_option maxRecDepth 8192
open Set Function Filter Topology
open scoped Topology ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationIncomingCapSource
open Geometry.GG02 Geometry.GG02.Incoming809 Geometry.GG02.NormalizedFamily809
open Geometry.GG26CanonicalFibre GG28Construction P026FullBundle P026FullFamilyGroupoid
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.Incoming809
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry ASDCharacteristicNumbers
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110 SourceActualIncomingUnknotCollar001
open KnotHolonomy.FullContracts20261013.ASDNormalConventions
open P037OriginalFlat P037OriginalSourceSections P037PairedNative

universe u
variable (n : ℕ) [NeZero n]


variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
  (S : ASDSetup.Raw.{u} d.disk n x.omega)
  (hS : S.GeometryConditions) (hAb : EndpointIndexContracts.AbelianBoundary S)
  (anchor : Circle) (hn : 0<n)
  (w : P037SameWitness.Paired x d n S hn anchor)
  (pos : PositiveNormalConvention S) (hR : ReductionEndCondition S.bundle S.normalReduction)
  (D26 : GG26Data x d S hS hAb anchor)

local instance : TopologicalSpace
    (SourceActualTwoCapGluing001.ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion

local notation "D" => P043IncomingPhysicalAtlas.cover x d n
local notation "V" => InitialFibre x d S hS hAb anchor
local instance : NormedAddCommGroup V := P043InitialFibreInstances.normed x d S hS hAb anchor
local instance : InnerProductSpace ℝ V := P043InitialFibreInstances.inner x d S hS hAb anchor
local notation "B" => P043QuotientCoefficients.adjoint x d S hS hAb anchor D26 D
local notation "R" => P043QuotientCoefficients.ordered x d S hS hAb anchor D26 D 1
local notation "QF" => originalCoefficientFamily x d n S hn anchor w hS hAb pos hR
local notation "F" => initialFrame S hS hAb anchor

variable (s : CapCore n x d S hS hAb anchor D26)

theorem one_covariant (a b : incomingCapBall)
    (A : Arrow x d n S hn w.Q.D7.charts.beta (index n x d S a) (index n x d S b))
    (z : E4) (hz : z∈A.base.source) (v : E4) :
    one n x d S hS hAb anchor D26 s b (A.base z) (fderiv ℝ A.base z v)=
      (QF).E A z (one n x d S hS hAb anchor D26 s a z v) := by
  have h := one_covariant_native n x d S hS hAb anchor hn D26 s A.incoming z hz v
  have hc : (QF).E A z=P026FullModelPieces.capAction (S:=S) anchor (A.incoming.index z) :=
    (P026Original.ofOriginal x d n S hS hAb pos anchor hn w.Q hR).D29.ordinary.caps_prescribed.1 A z
  exact h.trans (congrArg (fun E : AdjointModel≃ₗᵢ[ℝ]AdjointModel=>
    E (one n x d S hS hAb anchor D26 s a z v)) hc.symm)

def sourceSection : SourceSection x d n S hn w.Q.D7.charts.beta QF incomingCapBall
    (index n x d S) where
  scalar := fun _ _=>0
  one := one n x d S hS hAb anchor D26 s
  two := fun _ _=>0
  scalar_compatible := by intro a b A z hz; exact (map_zero _).symm
  one_compatible := one_covariant n x d S hS hAb anchor hn w pos hR D26 s
  two_compatible := by intro a b A z hz v; exact (map_zero _).symm

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationIncomingCapSource
