import DR01DataSignature
import DR01ActualIntegralRegularity
import DR01NativeHomotopyIdentity

/-!
DR01 on the original SC01 relative complex of one actual GC12 intersection.
All analytic identities come from the proved negative integral. The actual
boundary point supplies the degree-zero vanishing of the endpoint pullback.
-/

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

open Set Manifold
open scoped ContDiff Manifold Topology

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DR01

open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open SourceCapBranchedCarrier SourceCapFilledChartedSpace SourceCapFilledSmoothManifold
open GC01 SC01

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)

local notation "F" => Filled x d n
local notation "IF" => modelWithCornersEuclideanHalfSpace 4

/-- Construct the full local result from the actual geometric contraction.
No homotopy equation, derivative/integral interchange, or primitive is assumed. -/
def actualLocalDR01Data (V : TopologicalSpace.Opens F)
    (A : ActualLocalContraction x d n hn V) : ActualLocalDR01Data x d n hn V := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  letI : ∀ k, AddCommGroup (localForms x d n hn V k) := fun _ => inferInstance
  letI : ∀ k, Module ℂ (localForms x d n hn V k) := fun _ => inferInstance
  letI : ∀ k, AddCommGroup (localRelative x d n hn V k) := fun _ => inferInstance
  letI : ∀ k, Module ℂ (localRelative x d n hn V k) := fun _ => inferInstance
  let R : LocalIntegralRegularity x d n hn V A.map :=
    actualIntegralRegularity x d n hn V A.map A.map_smooth
  let K := fun k => localIntegralK x d n hn V A.map R k
  let KR := fun k => localRelativeIntegralK x d n hn V A.ambient A.point
    A.point_boundary A.ambient_maps A.ambient_face R k A.ambient_smooth
  have habs : ∀ k (a : localForms x d n hn V (k + 1)),
      localD x d n hn V k (K k a) + K (k + 1) (localD x d n hn V (k + 1) a) =
        a - localConstantPullback x d n hn V A.point (k + 1) a := by
    intro k a
    apply Subtype.ext
    change nativeRawD IF k (nativeIntegralK IF A.map k a.val) +
        nativeIntegralK IF A.map (k + 1) (nativeRawD IF (k + 1) a.val) =
      a.val - rawPullback IF IF (fun _ : V => A.point) (k + 1) a.val
    exact nativeIntegralK_contraction_succ IF A.map_smooth A.point A.map_zero A.map_one k a
  have habs0 : ∀ a : localForms x d n hn V 0,
      K 0 (localD x d n hn V 0 a) =
        a - localConstantPullback x d n hn V A.point 0 a := by
    intro a
    apply Subtype.ext
    change nativeIntegralK IF A.map 0 (nativeRawD IF 0 a.val) =
      a.val - rawPullback IF IF (fun _ : V => A.point) 0 a.val
    exact nativeIntegralK_contraction_zero IF A.map_smooth A.point A.map_zero A.map_one a
  refine {
    geometry := A
    K := K
    integral_readback := ?_
    Krel := KR
    relative_underlying := ?_
    absolute_positive := habs
    absolute_zero := habs0
    relative_positive := ?_
    relative_zero := ?_
  }
  · intro k a
    rfl
  · intro k a
    rfl
  · intro k a
    apply Subtype.ext
    change localD x d n hn V k (K k a.val) +
      K (k + 1) (localD x d n hn V (k + 1) a.val) = a.val
    have h := habs k a.val
    rw [localConstantPullback_relative_zero x d n hn V A.point
      A.point_boundary (k + 1) a, sub_zero] at h
    exact h
  · intro a
    apply Subtype.ext
    change K 0 (localD x d n hn V 0 a.val) = a.val
    have h := habs0 a.val
    rw [localConstantPullback_relative_zero x d n hn V A.point A.point_boundary 0 a,
      sub_zero] at h
    exact h

#print axioms actualLocalDR01Data

end KnotHolonomy.ContractRevision20261117.SourceForward0306.DR01
