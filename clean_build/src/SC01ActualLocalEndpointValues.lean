import SC01ActualLocalEndpoints

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Function Manifold Topology Filter
open scoped ContDiff Manifold Topology

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DR01

open SC01 GC01
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open SourceCapBranchedCarrier SourceCapFilledChartedSpace SourceCapFilledSmoothManifold

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)

local notation "F" => Filled x d n
local notation "IF" => 𝓡∂ 4

/-- The absolute zero-degree endpoint is exactly the constant form with
the original value at the contraction point. -/
theorem localConstantPullback_zero_eq_constant
    (V : TopologicalSpace.Opens F) (b : V) (a : localForms x d n hn V 0) :
    localConstantPullback x d n hn V b 0 a =
      localConstantZeroForm x d n hn V (a.val b (fun i => Fin.elim0 i)) := by
  apply Subtype.ext
  funext p
  ext v
  exact localConstantPullback_zero_apply x d n hn V b a p v

/-- Thus the identity-minus-endpoint expression in absolute degree zero
subtracts the actual constant point value. -/
theorem localAbsolute_zero_endpoint_difference
    (V : TopologicalSpace.Opens F) (b : V) (a : localForms x d n hn V 0) :
    a - localConstantPullback x d n hn V b 0 a =
      a - localConstantZeroForm x d n hn V (a.val b (fun i => Fin.elim0 i)) := by
  rw [localConstantPullback_zero_eq_constant]

/-- Genuine constant zero-forms are closed for SC01's original d. -/
theorem localConstantZeroForm_closed (V : TopologicalSpace.Opens F)
    (b : V) (c : ℂ) :
    localD x d n hn V 0 (localConstantZeroForm x d n hn V c) = 0 := by
  let := capFilledChartedSpace x d n hn
  let := capFilledIsManifold x d n hn
  have h := LinearMap.congr_fun
    (nativeD_pullback IF IF (f := fun _ : V => b) contMDiff_const 0)
    (localConstantZeroForm x d n hn V c)
  change localD x d n hn V 0
      (localConstantPullback x d n hn V b 0 (localConstantZeroForm x d n hn V c)) =
    localConstantPullback x d n hn V b 1
      (localD x d n hn V 0 (localConstantZeroForm x d n hn V c)) at h
  rw [localConstantPullback_preserves_constants,
    localConstantPullback_positive x d n hn V b 0] at h
  exact h

#print axioms localConstantPullback_zero_eq_constant
#print axioms localAbsolute_zero_endpoint_difference
#print axioms localConstantZeroForm_closed

end KnotHolonomy.ContractRevision20261117.SourceForward0306.DR01
