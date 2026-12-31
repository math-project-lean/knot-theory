import KnotHolonomy.Handoff20261011.BirthMeridionalRestriction
import KnotHolonomy.Dots.Development.FlatCorrespondence.OriginalDeRhamEquivalence
import KnotHolonomy.Dots.Development.FlatCorrespondence.ComplementMeridionalBoundary

/-!
# Actual smooth native de Rham restriction to the integral meridian

The source remains the original flat connection's native smooth closed/exact
quotient. Its restriction uses the proved original comparison followed by the
actual native group-cohomology map along integral powers of the same meridian.
Genuine covariant exactness on the actual radial circle places the original
class in this kernel. No singular Sobolev or Hessian domain is substituted.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise
open Set Topology Filter Manifold Bundle

namespace KnotHolonomy.Handoff20261011.BirthMeridionalDeRham

open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.BoundaryTransport
open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Dots.Development.RepresentationDeformation
open KnotHolonomy.Dots.Development.ReferenceConnection
open KnotHolonomy.Dots.Development.FlatCorrespondence
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Family.KnotTubularNeighborhood
open BirthMeridionalCohomology BirthMeridionalRestriction
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
attribute [local instance] LieRing.ofAssociativeRing nativeSU2Module
attribute [local instance] coreFiber_topologicalAddGroup coreFiber_continuousSMul

variable (K : Representative)
  (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ x u, A x u ∈ su2)
  (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
    (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))
  (hflat : ∀ x, complementCurvature K A x = 0)
  (b : Complement K) (p : (x : Complement K) → Path.Homotopic.Quotient b x)

local instance originalMeridionalComplement_locallyPathConnected :
    LocallyPathConnectedSpace (Complement K) := complement_locallyPathConnected K

/-- The actual original native smooth quotient maps to the native cohomology
of the integral meridian with the same restricted full holonomy local system. -/
def originalNativeMeridionalRestriction (mu : FundamentalGroup (Complement K) b) :
    ComplementOriginalNativeDeRhamH1 K A hA hreg →ₗ[ℝ]
      groupCohomology.H1 (Rep.res (meridianPowers mu)
        (adjointRep (complementFlatHolonomy K A hA hreg hflat b))) :=
  (nativeCyclicRestriction (complementFlatHolonomy K A hA hreg hflat b) mu).comp
    (complementOriginalDeRhamToGroupH1 K A hA hreg hflat b p)

/-- This is a submodule of the unchanged native closed/exact quotient, cut out
by the actual meridian restriction map, without a dimension assumption. -/
def originalNativeMeridionalDeRham (mu : FundamentalGroup (Complement K) b) :
    Submodule ℝ (ComplementOriginalNativeDeRhamH1 K A hA hreg) :=
  LinearMap.ker (originalNativeMeridionalRestriction K A hA hreg hflat b p mu)

/-- The already constructed actual smooth de Rham equivalence restricts to
the literal native meridional group-H1 image. -/
def originalNativeMeridionalDeRhamEquiv (mu : FundamentalGroup (Complement K) b) :
    originalNativeMeridionalDeRham K A hA hreg hflat b p mu ≃ₗ[ℝ]
      meridionalH1Image (complementFlatHolonomy K A hA hreg hflat b) mu := by
  let e := complementOriginalNativeDeRhamEquivGroupH1 K A hA hreg hflat b p
  apply e.ofSubmodules
  rw [meridionalH1Image_eq_ker_nativeCyclicRestriction]
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact hy
  · intro hx
    refine ⟨e.symm x, ?_, e.apply_symm_apply x⟩
    change nativeCyclicRestriction (complementFlatHolonomy K A hA hreg hflat b) mu
      (e (e.symm x)) = 0
    rw [e.apply_symm_apply]
    exact hx

theorem originalNativeMeridionalDeRham_finrank (mu : FundamentalGroup (Complement K) b) :
    Module.finrank ℝ (originalNativeMeridionalDeRham K A hA hreg hflat b p mu) =
      Module.finrank ℝ (meridionalH1Image (complementFlatHolonomy K A hA hreg hflat b) mu) :=
  (originalNativeMeridionalDeRhamEquiv K A hA hreg hflat b p mu).finrank_eq

/-- Evaluation on an actual original closed one-form retains the proved
reconstruction and actual affine primitive-cover cocycle. -/
theorem originalDeRhamToGroupH1_mk
    (B : complementOriginalClosedOneForms K A hA) :
    complementOriginalDeRhamToGroupH1 K A hA hreg hflat b p
      ((complementOriginalExactOneForms K A hA hreg).mkQ B) =
      groupCohomology.H1π (adjointRep (complementFlatHolonomy K A hA hreg hflat b))
        (complementClosedFormCocycle K b p (complementFlatHolonomy K A hA hreg hflat b)
          ((complementClosedReconstruction K A hA hreg hflat b p).symm B)) := rfl

/-- Actual radial-circle covariant exactness of the original field, expressed
through the proved native reconstruction of this same flat connection. -/
def OriginalNativeMeridionalExact (B : complementOriginalClosedOneForms K A hA)
    (r : ℝ) (hr : 0 < r) (hrR : r < tubeRadius K) (s : Circle) : Prop :=
  NativeMeridionalExact K b p (complementFlatHolonomy K A hA hreg hflat b)
    ((complementClosedReconstruction K A hA hreg hflat b p).symm B) r hr hrR s

/-- Genuine covariant exactness on the actual positive meridian circle sends
the original smooth closed/exact class into the literal native restriction kernel. -/
theorem originalNativeMeridionalExact_class_mem
    (B : complementOriginalClosedOneForms K A hA)
    (r : ℝ) (hr : 0 < r) (hrR : r < tubeRadius K) (s : Circle)
    (eta : Path.Homotopic.Quotient b (radialMeridianCircleMap K r hr hrR s 1))
    (h : OriginalNativeMeridionalExact K A hA hreg hflat b p B r hr hrR s) :
    (complementOriginalExactOneForms K A hA hreg).mkQ B ∈
      originalNativeMeridionalDeRham K A hA hreg hflat b p
        (basedRadialMeridian K b r hr hrR s eta) := by
  change nativeCyclicRestriction (complementFlatHolonomy K A hA hreg hflat b)
    (basedRadialMeridian K b r hr hrR s eta)
      (complementOriginalDeRhamToGroupH1 K A hA hreg hflat b p
        ((complementOriginalExactOneForms K A hA hreg).mkQ B)) = 0
  rw [originalDeRhamToGroupH1_mk]
  apply (nativeCyclicRestriction_H1π_eq_zero_iff _ _ _).mpr
  exact nativeMeridionalExact_cocycle_constraint K b p
    (complementFlatHolonomy K A hA hreg hflat b)
    ((complementClosedReconstruction K A hA hreg hflat b p).symm B) r hr hrR s eta h

end KnotHolonomy.Handoff20261011.BirthMeridionalDeRham
