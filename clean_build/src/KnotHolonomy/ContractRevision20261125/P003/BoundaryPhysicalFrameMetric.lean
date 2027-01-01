import KnotHolonomy.ContractRevision20261125.P003.BoundaryActualPrimitiveReadback
import KnotHolonomy.ContractRevision20261125.P003.BoundaryFrameInverseGram

/-! The literal original globally smooth patched-cone frame is orthonormal
in the actual retained/full coordinates. The full-coordinate result is
proved by the actual physical tangent pullback, not by choosing a new norm.
-/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold BigOperators
namespace KnotHolonomy.ContractRevision20261125.P003.BoundaryPhysicalFrameMetric
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open NativeFiniteJets BoundaryI01Atlas BoundaryActualAtlas BoundaryActualMixedColour
open BoundaryActualCoreRecovery BoundaryActualCoreMatching BoundaryPhysicalTangentInverse
open BoundaryActualPrimitiveReadback
universe u
variable {K : Representative} {d : ImmersedDisk K} {n : ℕ} {omega : ℝ}
abbrev E3 := BoundaryI01Atlas.E3

theorem regular_rho_inner (Y : Representative) (nu : ℝ) (p : Complement Y)
    (x : E3) (hx : x ∈ (regularChart Y p).target)
    (v w : TangentSpace (𝓡 3) ((regularChart Y p).symm x)) :
    BoundaryOriginalMetric.tensor Y nu p x (regularRho Y p x v) (regularRho Y p x w) =
      patchedConeInner Y nu ((regularChart Y p).symm x) v w := by
  rw [BoundaryOriginalMetric.tensor_apply,chartVelocity_regularRho Y p x hx,
    chartVelocity_regularRho Y p x hx]

theorem full_physical_quadratic (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions)
    (side : Bool) (c : Circle) (x : E3) (hx : x ∈ regularDomain S hS side c) (v : E3) :
    (BoundaryActualMetric.metric S hS side).tensor (.inl c) x v v =
      patchedConeInner (ASDGeometry.endKnot (K := K) side) (n : ℝ)
        (physicalPoint S side c x) (physicalTangent S side c x v) (physicalTangent S side c x v) := by
  let p := physicalPoint S side c x
  let a := outward S hS side c p
  have ha : x ∈ a.domain := outward_center S hS side c x hx
  have hm := (BoundaryActualMetric.metric S hS side).arrow_covariant (.outward c p) x ha v v
  change BoundaryOriginalMetric.tensor _ (n : ℝ) p (a.toFun x)
    (arrowDerivative a x v) (arrowDerivative a x v) =
      (BoundaryActualMetric.metric S hS side).tensor (.inl c) x v v at hm
  apply hm.symm.trans
  exact congrArg (fun z : TangentBundle (𝓡 3) (Complement (ASDGeometry.endKnot (K := K) side)) =>
    patchedConeInner _ (n : ℝ) z.proj z.2 z.2)
    (outward_tangentMap S hS side c p x v hx ha)

theorem full_rho_quadratic (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions)
    (side : Bool) (c : Circle) (x : E3) (hx : x ∈ regularDomain S hS side c)
    (v : TangentSpace (𝓡 3) (physicalPoint S side c x)) :
    (BoundaryActualMetric.metric S hS side).tensor (.inl c) x
      (rho S hS side c x v) (rho S hS side c x v) =
      patchedConeInner (ASDGeometry.endKnot (K := K) side) (n : ℝ) (physicalPoint S side c x) v v := by
  rw [full_physical_quadratic S hS side c x hx,physicalTangent_rho S hS side c x hx]

theorem full_rho_inner (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions)
    (side : Bool) (c : Circle) (x : E3) (hx : x ∈ regularDomain S hS side c)
    (v w : TangentSpace (𝓡 3) (physicalPoint S side c x)) :
    (BoundaryActualMetric.metric S hS side).tensor (.inl c) x
      (rho S hS side c x v) (rho S hS side c x w) =
      patchedConeInner (ASDGeometry.endKnot (K := K) side) (n : ℝ) (physicalPoint S side c x) v w := by
  have h := full_rho_quadratic S hS side c x hx (v+w)
  simp only [map_add,_root_.add_apply,patchedConeInner_add_left,
    patchedConeInner_add_right] at h
  rw [(BoundaryActualMetric.metric S hS side).symmetric (.inl c) x hx.1
    (rho S hS side c x w) (rho S hS side c x v),
    patchedConeInner_symmetric _ (n : ℝ) _ w v] at h
  linarith [full_rho_quadratic S hS side c x hx v,full_rho_quadratic S hS side c x hx w]

theorem regular_frame_orthonormal (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions)
    (side : Bool) (circle0 : Circle) (p : Complement (ASDGeometry.endKnot (K := K) side))
    (x : E3) (hx : x ∈ (regularChart _ p).target) (i j : Fin 3) :
    (BoundaryActualMetric.metric S hS side).tensor (.inr p) x
      (regularRho _ p x (patchedConeFrame _ (n : ℝ) circle0 ((regularChart _ p).symm x) i))
      (regularRho _ p x (patchedConeFrame _ (n : ℝ) circle0 ((regularChart _ p).symm x) j)) =
      if i = j then 1 else 0 := by
  rw [BoundaryActualMetric.metric_regular,regular_rho_inner _ (n : ℝ) p x hx]
  exact patchedConeFrame_inner _ (Nat.cast_ne_zero.mpr hS.metric.1.ne') circle0 _ i j

theorem full_frame_orthonormal (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions)
    (side : Bool) (circle0 c : Circle) (x : E3) (hx : x ∈ regularDomain S hS side c)
    (i j : Fin 3) :
    (BoundaryActualMetric.metric S hS side).tensor (.inl c) x
      (rho S hS side c x (patchedConeFrame _ (n : ℝ) circle0 (physicalPoint S side c x) i))
      (rho S hS side c x (patchedConeFrame _ (n : ℝ) circle0 (physicalPoint S side c x) j)) =
      if i = j then 1 else 0 := by
  rw [full_rho_inner S hS side c x hx]
  exact patchedConeFrame_inner _ (Nat.cast_ne_zero.mpr hS.metric.1.ne') circle0 _ i j

theorem regular_frame_inverseGram (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions)
    (side : Bool) (circle0 : Circle) (p : Complement (ASDGeometry.endKnot (K := K) side))
    (x : E3) (hx : x ∈ (regularChart _ p).target) (j k : Fin 3) :
    let e := fun i => regularRho _ p x
      (patchedConeFrame _ (n : ℝ) circle0 ((regularChart _ p).symm x) i)
    (∑ s : Fin 3,orderedFrameCoordinates e j s * orderedFrameCoordinates e k s) =
      (KnotHolonomy.ContractRevision20261109.SourcePositiveMetricGram.metricGram
        (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
        ((BoundaryActualMetric.metric S hS side).tensor (.inr p) x))⁻¹ j k :=
  BoundaryFrameInverseGram.frame_inverseGram _ _
    (regular_frame_orthonormal S hS side circle0 p x hx) j k

theorem full_frame_inverseGram (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions)
    (side : Bool) (circle0 c : Circle) (x : E3) (hx : x ∈ regularDomain S hS side c)
    (j k : Fin 3) :
    let e := fun i => rho S hS side c x
      (patchedConeFrame _ (n : ℝ) circle0 (physicalPoint S side c x) i)
    (∑ s : Fin 3,orderedFrameCoordinates e j s * orderedFrameCoordinates e k s) =
      (KnotHolonomy.ContractRevision20261109.SourcePositiveMetricGram.metricGram
        (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
        ((BoundaryActualMetric.metric S hS side).tensor (.inl c) x))⁻¹ j k :=
  BoundaryFrameInverseGram.frame_inverseGram _ _
    (full_frame_orthonormal S hS side circle0 c x hx) j k

#print axioms full_rho_inner
#print axioms full_frame_inverseGram
#print axioms regular_frame_inverseGram
end KnotHolonomy.ContractRevision20261125.P003.BoundaryPhysicalFrameMetric
