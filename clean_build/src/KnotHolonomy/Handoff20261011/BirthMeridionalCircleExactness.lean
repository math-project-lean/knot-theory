import KnotHolonomy.Handoff20261011.BirthMeridionalCircleLift
import KnotHolonomy.Handoff20261011.BirthMeridionalPullbackPrimitive
import KnotHolonomy.Handoff20261011.BirthMeridionalDeRham

/-!
# Genuine circle covariant exactness is the native meridian period kernel

The reverse implication is produced by an actual lift of the same affine
primitive covering and native smooth pullback gluing. All local primitives
come from the existing complement Poincare construction. The circle is the
actual positively parametrized normal circle, with its explicit whisker.
The final equivalence retains the original connection's unchanged native
smooth closed/exact quotient. Singular L2 domains and Hodge realization
remain separate analytical statements.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise
open Set Topology Filter Manifold Bundle

namespace KnotHolonomy.Handoff20261011.BirthMeridionalCircleExactness

open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.BoundaryTransport
open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Dots.Development.RepresentationDeformation
open KnotHolonomy.Dots.Development.ReferenceConnection
open KnotHolonomy.Dots.Development.FlatCorrespondence
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Family.KnotTubularNeighborhood
open KnotHolonomy.Topology.CircleFundamentalGroup
open BirthMeridionalCohomology BirthMeridionalRestriction BirthMeridionalDeRham
open BirthMeridionalCircleLift BirthMeridionalPullbackPrimitive
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
attribute [local instance] LieRing.ofAssociativeRing nativeSU2Module
attribute [local instance] coreFiber_topologicalAddGroup coreFiber_continuousSMul
attribute [local instance] pullbackFlatFiber_addCommGroup pullbackFlatFiber_topologicalAddGroup
  pullbackFlatFiber_continuousSMul pullbackSourceTriv_memAtlas pullbackFlatTriv_memAtlas

variable (K : Representative) (b : Complement K)
  (p : (x : Complement K) → Path.Homotopic.Quotient b x)
  (rho : FundamentalGroup (Complement K) b →* SU2)

local instance circleExactComplement_locallyPathConnected :
    LocallyPathConnectedSpace (Complement K) := complement_locallyPathConnected K

/-- A genuine native smooth closed form satisfying the actual meridian
cocycle condition has a smooth covariant primitive on that exact circle. -/
theorem nativeMeridionalExact_of_cocycle_constraint
    (alpha : complementClosedOneForms K b p rho)
    (r : ℝ) (hr : 0 < r) (hrR : r < tubeRadius K) (s : Circle)
    (eta : Path.Homotopic.Quotient b (radialMeridianCircleMap K r hr hrR s 1))
    (h : complementClosedFormCocycle K b p rho alpha ∈
      meridionalCocycles rho (basedRadialMeridian K b r hr hrR s eta)) :
    NativeMeridionalExact K b p rho alpha r hr hrR s := by
  let f := radialMeridianCircleMap K r hr hrR s
  let fc : C(Circle, Complement K) := ⟨f, f.contMDiff.continuous⟩
  let C := complementSimplyConnectedOpenCover K
  let q := fun i => complementPrimitiveFunction K b p rho i alpha.val
  let hshift := complementClosedOneForm_shift K b p rho alpha
  obtain ⟨lift, hlift⟩ := primitive_meridional_constraint_circle_lift C p rho q hshift fc eta h
  let hC := complementCoordinateForm_contDiffOn_of_smoothHom K b p rho alpha.val
    alpha.val.contMDiff
  let hN := (nativeSmoothOneForm_evaluation_contMDiff alpha.val).mdifferentiable (by simp)
  let hS := complementNativeClosed_coordinateSymmetry K b p rho alpha.val hC hN
    (complementClosedOneForm_native_closed K b p rho alpha)
  exact exists_native_pullback_primitive (complementAdjointBundleCore K b p rho)
    f q (adjointBundleCore_locallyConstant C p rho) hshift lift hlift
    (fun i j x hx => adjointTransition_eventually_eq C p rho i j hx)
    (fun i x hx => complementPrimitiveFunction_contMDiffAt K b p rho i alpha.val
      (hC i) (hS i) hx) alpha.val
    (fun i x hx => complementPrimitiveSection_covariantDerivative K b p rho i alpha.val
      ((hC i).differentiableOn (by simp)) (hS i) hx)

/-- Exact equivalence for the literal actual normal circle. No longitude or
whole-torus exactness condition is inserted. -/
theorem nativeMeridionalExact_iff_cocycle_constraint
    (alpha : complementClosedOneForms K b p rho)
    (r : ℝ) (hr : 0 < r) (hrR : r < tubeRadius K) (s : Circle)
    (eta : Path.Homotopic.Quotient b (radialMeridianCircleMap K r hr hrR s 1)) :
    NativeMeridionalExact K b p rho alpha r hr hrR s ↔
      complementClosedFormCocycle K b p rho alpha ∈
        meridionalCocycles rho (basedRadialMeridian K b r hr hrR s eta) :=
  ⟨nativeMeridionalExact_cocycle_constraint K b p rho alpha r hr hrR s eta,
    nativeMeridionalExact_of_cocycle_constraint K b p rho alpha r hr hrR s eta⟩

/-- The native smooth period-kernel definition coincides exactly with genuine
covariant exactness on the original physical connection's actual meridian circle. -/
theorem originalNativeMeridionalExact_iff_class_mem
    (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ x u, A x u ∈ su2)
    (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))
    (hflat : ∀ x, complementCurvature K A x = 0)
    (B : complementOriginalClosedOneForms K A hA)
    (r : ℝ) (hr : 0 < r) (hrR : r < tubeRadius K) (s : Circle)
    (eta : Path.Homotopic.Quotient b (radialMeridianCircleMap K r hr hrR s 1)) :
    OriginalNativeMeridionalExact K A hA hreg hflat b p B r hr hrR s ↔
      (complementOriginalExactOneForms K A hA hreg).mkQ B ∈
        originalNativeMeridionalDeRham K A hA hreg hflat b p
          (basedRadialMeridian K b r hr hrR s eta) := by
  rw [OriginalNativeMeridionalExact,
    nativeMeridionalExact_iff_cocycle_constraint K b p
      (complementFlatHolonomy K A hA hreg hflat b) _ r hr hrR s eta]
  change _ ↔ nativeCyclicRestriction (complementFlatHolonomy K A hA hreg hflat b)
    (basedRadialMeridian K b r hr hrR s eta)
      (complementOriginalDeRhamToGroupH1 K A hA hreg hflat b p
        ((complementOriginalExactOneForms K A hA hreg).mkQ B)) = 0
  rw [originalDeRhamToGroupH1_mk]
  exact (nativeCyclicRestriction_H1π_eq_zero_iff _ _ _).symm

end KnotHolonomy.Handoff20261011.BirthMeridionalCircleExactness
