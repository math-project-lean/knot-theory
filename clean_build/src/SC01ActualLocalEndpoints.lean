import SC01ActualLocalForms

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

open Set Function Manifold Topology Filter
open scoped ContDiff Manifold Topology

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DR01

open SC01
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open SourceCapBranchedCarrier SourceCapFilledChartedSpace SourceCapFilledSmoothManifold
open GC01

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)

local notation "F" => Filled x d n
local notation "IF" => 𝓡∂ 4

/-- The constant endpoint acts by the original SC01 pullback. -/
def localConstantPullback (V : TopologicalSpace.Opens F) (b : V) (k : ℕ) :
    localForms x d n hn V k →ₗ[ℂ] localForms x d n hn V k := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  exact nativeSmoothPullback IF IF (f := fun _ : V => b) contMDiff_const k

/-- In positive degrees the differential of a constant map annihilates
every alternating covector. -/
theorem localConstantPullback_positive (V : TopologicalSpace.Opens F) (b : V) (k : ℕ) :
    localConstantPullback x d n hn V b (k + 1) = 0 := by
  let := capFilledChartedSpace x d n hn
  let := capFilledIsManifold x d n hn
  ext a : 1
  apply Subtype.ext
  funext p
  ext v
  change (a.val b).compContinuousLinearMap (mfderiv IF IF (fun _ : V => b) p) v = 0
  rw [mfderiv_const]
  exact (a.val b).map_coord_zero (0 : Fin (k + 1)) rfl

/-- In degree zero the same endpoint retains the original point value. -/
theorem localConstantPullback_zero_apply (V : TopologicalSpace.Opens F) (b : V)
    (a : localForms x d n hn V 0) (p : V) :
    letI := capFilledChartedSpace x d n hn
    ∀ v : Fin 0 → TangentSpace IF p,
    (localConstantPullback x d n hn V b 0 a).val p v =
      a.val b (fun i => Fin.elim0 i) := by
  let := capFilledChartedSpace x d n hn
  intro v
  change a.val b _ = a.val b _
  exact congrArg (a.val b) (Subsingleton.elim _ _)

/-- The genuine constant zero-form on the actual local filled manifold. -/
def localConstantZeroForm (V : TopologicalSpace.Opens F) (c : ℂ) :
    localForms x d n hn V 0 := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  refine ⟨fun p => ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace IF p) (Fin 0) c, ?_⟩
  intro p
  have hcoord : nativeCoordinate IF 0
      (fun q : V => ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace IF q) (Fin 0) c) p =
      fun _ => ContinuousAlternatingMap.constOfIsEmpty ℝ E4 (Fin 0) c := by
    funext z
    ext v
    rfl
  rw [hcoord]
  exact contDiffOn_const

theorem localConstantZeroForm_apply (V : TopologicalSpace.Opens F) (c : ℂ)
    (p : V) :
    letI := capFilledChartedSpace x d n hn
    ∀ v : Fin 0 → TangentSpace IF p,
      (localConstantZeroForm x d n hn V c).val p v = c := by
  intro _
  rfl

/-- The absolute complex preserves constant degree-zero functions at the
constant endpoint. It does not satisfy a contraction to zero in degree zero. -/
theorem localConstantPullback_preserves_constants (V : TopologicalSpace.Opens F)
    (b : V) (c : ℂ) :
    localConstantPullback x d n hn V b 0 (localConstantZeroForm x d n hn V c) =
      localConstantZeroForm x d n hn V c := by
  apply Subtype.ext
  funext p
  ext v
  rfl

/-- The endpoint vanishes on relative forms in every degree because its
point is on the same actual boundary; degree zero uses the trace condition. -/
theorem localConstantPullback_relative_zero (V : TopologicalSpace.Opens F)
    (b : V) (hb : b.val ∈ actualBoundary x d n hn) (k : ℕ)
    (a : localRelative x d n hn V k) :
    localConstantPullback x d n hn V b k a.val = 0 := by
  cases k with
  | zero =>
      apply Subtype.ext
      funext p
      ext v
      rw [localConstantPullback_zero_apply]
      exact localRelative_zero_of_mem_boundary x d n hn V a b hb _
  | succ k =>
      exact LinearMap.congr_fun (localConstantPullback_positive x d n hn V b k) a.val

#print axioms localConstantPullback_positive
#print axioms localConstantPullback_zero_apply
#print axioms localConstantPullback_preserves_constants
#print axioms localConstantPullback_relative_zero

end KnotHolonomy.ContractRevision20261117.SourceForward0306.DR01
