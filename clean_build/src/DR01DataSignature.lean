import DR01DataCore
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC01
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC12
import DR01ActualLocalContraction
import SC01ActualLocalEndpoints
import DR01NativeIntegralOperator

universe uRaw36

/-!
The original DR01Data contract on the actual SC01 local complex and actual
GC12 finite intersections. This file defines the result type. Its existence
must be established by the separately proved integral construction; defining
this structure is not evidence that DR01 is complete.
-/

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

open Set Manifold
open scoped Manifold Topology

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306

open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open SourceCapBranchedCarrier SourceCapFilledChartedSpace
open GC01 SC01

namespace DR01

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)

/-- The literal SC01 integral readback; this predicate changes no carrier
or operation and keeps the original actual geometry map. -/
def actualLocalDR01IntegralReadback (V : TopologicalSpace.Opens (Filled x d n))
    (geometry : ActualLocalContraction x d n hn V)
    (K : ∀ k, localForms x d n hn V (k + 1) →ₗ[ℂ] localForms x d n hn V k) : Prop :=
  letI := capFilledChartedSpace x d n hn
  ∀ k (a : localForms x d n hn V (k + 1)),
    (K k a).val = nativeIntegralK (𝓡∂ 4) geometry.map k a.val

/-- Exact specialization to the original SC01 local form spaces,
differentials, relative inclusion, endpoint pullback and genuine integral. -/
abbrev ActualLocalDR01Data (V : TopologicalSpace.Opens (Filled x d n)) :=
  letI : ∀ k, AddCommGroup (localForms x d n hn V k) := fun _ => inferInstance
  letI : ∀ k, Module ℂ (localForms x d n hn V k) := fun _ => inferInstance
  letI : ∀ k, AddCommGroup (localRelative x d n hn V k) := fun _ => inferInstance
  letI : ∀ k, Module ℂ (localRelative x d n hn V k) := fun _ => inferInstance
  LocalDR01Storage (ActualLocalContraction x d n hn V)
    (fun k => (localForms x d n hn V k : Type))
    (fun k => (localRelative x d n hn V k : Type))
    (localD x d n hn V) (localRelativeD x d n hn V)
    (fun k => (localRelative x d n hn V k).subtype)
    (actualLocalDR01IntegralReadback x d n hn V)
    (fun A k => localConstantPullback x d n hn V A.point k)

end DR01

/-- The original named DR01Data contract, specialized to the original SC01
and GC12 inputs and exactly the original nonempty boundary intersections. -/
abbrev DR01Data
    (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
    (gphysical : KnotHolonomy.FullContracts20261013.ASDSetup.Raw.{uRaw36} d.disk n x.omega) :=
  DR01.FiniteCoverDR01Storage
    (range (inclusion (actualBoundary x d n hn) true))
    (range (actualInteriorInclusion x d n hn))
    (SC01Data x d n hn) (GC12Data x d n hn gphysical)
    (fun S labels open_sets J hJ => DR01.ActualLocalDR01Data x d n hn
      (DR01.actualIntersectionOpen x d n hn S labels open_sets J hJ))

#print axioms DR01Data
#print axioms DR01.ActualLocalDR01Data
#print axioms DR01.actualLocalDR01IntegralReadback

end KnotHolonomy.ContractRevision20261117.SourceForward0306
