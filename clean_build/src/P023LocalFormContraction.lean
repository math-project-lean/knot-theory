import DR01LocalConstruction
import SC01ActualLocalEndpointValues

/-!
The absolute part of the adopted DR01 integral, on an actual open subset.
It needs only the original smooth contraction and therefore applies to an
interior intersection without inventing a boundary point.  The operator is
the very same negative homotopy integral as in DR01.
-/

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192

open Set Manifold
open scoped ContDiff Manifold Topology

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P023Forms

open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open SourceCapBranchedCarrier SourceCapFilledChartedSpace SourceCapFilledSmoothManifold
open GC01 SC01 DR01

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)

local notation "F" => Filled x d n
local notation "IF" => modelWithCornersEuclideanHalfSpace 4

/-- Small storage whose projections do not unfold the physical carrier. -/
structure AbsoluteStorage (Forms : ℕ → Type)
    [∀ k, AddCommGroup (Forms k)] [∀ k, Module ℂ (Forms k)]
    (D : ∀ k, Forms k →ₗ[ℂ] Forms (k + 1))
    (constant : ℂ → Forms 0) (eval : Forms 0 → ℂ)
    (readback : (∀ k, Forms (k + 1) →ₗ[ℂ] Forms k) → Prop) where
  K : ∀ k, Forms (k + 1) →ₗ[ℂ] Forms k
  integral_readback : readback K
  positive : ∀ k (a : Forms (k + 1)), D k (K k a) + K (k + 1) (D (k + 1) a) = a
  zero : ∀ a : Forms 0, K 0 (D 0 a) = a - constant (eval a)

local instance localFormsGroups (V : TopologicalSpace.Opens F) :
    ∀ k, AddCommGroup (localForms x d n hn V k) := fun _ => inferInstance
local instance localFormsModules (V : TopologicalSpace.Opens F) :
    ∀ k, Module ℂ (localForms x d n hn V k) := fun _ => inferInstance
local instance localRelativeGroups (V : TopologicalSpace.Opens F) :
    ∀ k, AddCommGroup (localRelative x d n hn V k) := fun _ => inferInstance
local instance localRelativeModules (V : TopologicalSpace.Opens F) :
    ∀ k, Module ℂ (localRelative x d n hn V k) := fun _ => inferInstance

/-- The storage specialized to the original SC01 local forms and integral. -/
abbrev AbsoluteData (V : TopologicalSpace.Opens F) (b : V) (P : ℝ × V → V) :=
  AbsoluteStorage (fun k => (localForms x d n hn V k : Type))
    (localD x d n hn V) (localConstantZeroForm x d n hn V)
    (fun a => a.val b (fun i => Fin.elim0 i))
    (fun K => letI := capFilledChartedSpace x d n hn
      ∀ k (a : localForms x d n hn V (k + 1)),
        (K k a).val = nativeIntegralK IF P k a.val)

/-- Construct the actual absolute DR01 integral without relative hypotheses. -/
def absoluteData (V : TopologicalSpace.Opens F) (b : V) (P : ℝ × V → V)
    (hP : letI := capFilledChartedSpace x d n hn
      ContMDiffOn ((𝓘(ℝ, ℝ)).prod IF) IF ∞ P
        (Icc (0 : ℝ) 1 ×ˢ (univ : Set V)))
    (h0 : ∀ p : V, P (0,p) = p) (h1 : ∀ p : V, P (1,p) = b) :
    AbsoluteData x d n hn V b P := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  let R := actualIntegralRegularity x d n hn V P hP
  let K := fun k => localIntegralK x d n hn V P R k
  refine ⟨K, ?_, ?_, ?_⟩
  · intro k a
    rfl
  · intro k a
    have h : localD x d n hn V k (K k a) +
        K (k + 1) (localD x d n hn V (k + 1) a) =
          a - localConstantPullback x d n hn V b (k + 1) a := by
      apply Subtype.ext
      change nativeRawD IF k (nativeIntegralK IF P k a.val) +
        nativeIntegralK IF P (k + 1) (nativeRawD IF (k + 1) a.val) =
          a.val - rawPullback IF IF (fun _ : V => b) (k + 1) a.val
      exact nativeIntegralK_contraction_succ IF hP b h0 h1 k a
    rw [localConstantPullback_positive, LinearMap.zero_apply] at h
    exact h.trans (sub_zero a)
  · intro a
    have h : K 0 (localD x d n hn V 0 a) =
        a - localConstantPullback x d n hn V b 0 a := by
      apply Subtype.ext
      change nativeIntegralK IF P 0 (nativeRawD IF 0 a.val) =
        a.val - rawPullback IF IF (fun _ : V => b) 0 a.val
      exact nativeIntegralK_contraction_zero IF hP b h0 h1 a
    exact h.trans (localAbsolute_zero_endpoint_difference x d n hn V b a)

variable {x d n hn}

/-- A closed positive form has the explicitly constructed integral primitive. -/
theorem positive_primitive {V : TopologicalSpace.Opens F} {b : V} {P : ℝ × V → V}
    (A : AbsoluteData x d n hn V b P) (k : ℕ)
    (a : localForms x d n hn V (k + 1))
    (ha : localD x d n hn V (k + 1) a = 0) :
    localD x d n hn V k (A.K k a) = a := by
  have h := A.positive k a
  rw [ha, map_zero, add_zero] at h
  exact h

/-- Closed degree zero is exactly the constant at the retained endpoint. -/
theorem closed_eq_constant {V : TopologicalSpace.Opens F} {b : V} {P : ℝ × V → V}
    (A : AbsoluteData x d n hn V b P) (f : localForms x d n hn V 0)
    (hf : localD x d n hn V 0 f = 0) :
    f = localConstantZeroForm x d n hn V (f.val b (fun i => Fin.elim0 i)) := by
  have h := A.zero f
  rw [hf, map_zero] at h
  exact sub_eq_zero.mp h.symm

/-- Evaluations of a closed zero-form agree at every actual point. -/
theorem closed_value {V : TopologicalSpace.Opens F} {b : V} {P : ℝ × V → V}
    (A : AbsoluteData x d n hn V b P) (f : localForms x d n hn V 0)
    (hf : localD x d n hn V 0 f = 0) (y : V) :
    f.val y (fun i => Fin.elim0 i) = f.val b (fun i => Fin.elim0 i) := by
  have h := congrArg (fun u : localForms x d n hn V 0 =>
    u.val y (fun i => Fin.elim0 i)) (closed_eq_constant A f hf)
  exact h

/-- The genuine constant coefficient is unique, since the intersection has b. -/
theorem constant_injective (V : TopologicalSpace.Opens F) (b : V) :
    Function.Injective (localConstantZeroForm x d n hn V) := by
  intro c c' h
  exact congrArg (fun u : localForms x d n hn V 0 =>
    u.val b (fun i => Fin.elim0 i)) h

/-- Boundary intersections reuse the adopted DR01 operator, including its
actual geometric map and endpoint. -/
def ofBoundary (V : TopologicalSpace.Opens F)
    (L : ActualLocalDR01Data x d n hn V) :
    AbsoluteData x d n hn V L.geometry.point L.geometry.map := by
  refine ⟨L.K, L.integral_readback, ?_, ?_⟩
  · intro k a
    have h := L.absolute_positive k a
    rw [localConstantPullback_positive, LinearMap.zero_apply] at h
    exact h.trans (sub_zero a)
  · intro a
    exact (L.absolute_zero a).trans
      (localAbsolute_zero_endpoint_difference x d n hn V L.geometry.point a)

/-- The actual trace-kernel primitive, from the original DR01 result. -/
theorem relative_primitive (V : TopologicalSpace.Opens F)
    (L : ActualLocalDR01Data x d n hn V) (k : ℕ)
    (a : localRelative x d n hn V (k + 1))
    (ha : localRelativeD x d n hn V (k + 1) a = 0) :
    localRelativeD x d n hn V k (L.Krel k a) = a := by
  have h := L.relative_positive k a
  rw [ha, map_zero, add_zero] at h
  exact h

theorem relative_zero (V : TopologicalSpace.Opens F)
    (L : ActualLocalDR01Data x d n hn V) (f : localRelative x d n hn V 0)
    (hf : localRelativeD x d n hn V 0 f = 0) : f = 0 := by
  have h := L.relative_zero f
  rw [hf, map_zero] at h
  exact h.symm

#print axioms absoluteData
#print axioms closed_eq_constant
#print axioms positive_primitive
#print axioms ofBoundary
#print axioms relative_primitive
#print axioms relative_zero

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P023Forms
