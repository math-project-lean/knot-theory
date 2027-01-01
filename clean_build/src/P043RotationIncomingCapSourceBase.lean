import P053E29OriginalIncomingPhysicalAtlas
import P043InitialFibreInstances
import P053E29OriginalIncomingActionOrbitTypes
import P053E29OriginalQuotientCoefficients
import P043RotationQuotientCore
import P037PairedAllRetainedSourceFields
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

def index (a : incomingCapBall) : Normalized809Index x d n S := .inr (.inl a)

abbrev CapCore := P043RotationQuotientAtlas.OrderedCore D V B R

variable (s : CapCore n x d S hS hAb anchor D26)

def one (_a : incomingCapBall) (z : E4) : E4→L[ℝ]AdjointModel :=
  (F).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (continuousMultilinearCurryFin1 ℝ E4 V (s.val () z))

theorem one_apply (a : incomingCapBall) (z v : E4) :
    one n x d S hS hAb anchor D26 s a z v=(F).symm (s.val () z (fun _=>v)) := by
  rw [one,ContinuousLinearMap.comp_apply,continuousMultilinearCurryFin1_apply]
  change (F).symm (s.val () z (Fin.snoc 0 v))=(F).symm (s.val () z (fun _=>v))
  apply congrArg (fun u : Fin 1→E4 => (F).symm (s.val () z u))
  funext j
  fin_cases j
  rfl

theorem one_smooth (a : incomingCapBall) :
    ContDiff ℝ ∞ (one n x d S hS hAb anchor D26 s a) := by
  have hh : ContDiff ℝ ∞ (s.val ()) :=
    (contDiffOn_univ.mp (NativeCompactCore.core_smooth s ()))
  exact contDiff_const.clm_comp
    ((continuousMultilinearCurryFin1 ℝ E4 V).contDiff.comp hh)


#print axioms one_smooth
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationIncomingCapSource
