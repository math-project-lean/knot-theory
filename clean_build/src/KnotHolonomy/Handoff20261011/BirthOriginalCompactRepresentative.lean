import KnotHolonomy.Handoff20261011.BirthNativeCompactRepresentative
import KnotHolonomy.Dots.Development.FlatCorrespondence.ComplementDeRhamReconstruction

/-!
# Compact representatives for the unchanged original flat connection

The already proved actual fiber reconstruction preserves zero pointwise and
the genuine closed/exact quotient.  It therefore transports the constructed
native compact representative to the literal original form, without an
additional analytic or compact-exterior certificate.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise
open Set Function Filter Topology Bundle Manifold

namespace KnotHolonomy.Handoff20261011.BirthOriginalCompactRepresentative
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Dots.Development.ReferenceConnection
open KnotHolonomy.Dots.Development.FlatCorrespondence
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open BirthPeripheralCollarExactness BirthNativeCompactRepresentative
attribute [local instance] LieRing.ofAssociativeRing nativeSU2Module
attribute [local instance] coreFiber_topologicalAddGroup coreFiber_continuousSMul

variable (K : Representative)
  (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ x u, A x u ∈ su2)
  (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
    (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))
  (hflat : ∀ x, complementCurvature K A x = 0)
  (b : Complement K) (p : (x : Complement K) → Path.Homotopic.Quotient b x)

local instance originalCompactComplementLocallyPathConnected : LocallyPathConnectedSpace (Complement K) :=
  complement_locallyPathConnected K

/-- The genuine pointwise fiber reconstruction preserves support containment. -/
theorem complementClosedReconstruction_hasCompactSupport
    (β : complementClosedOneForms K b p (complementFlatHolonomy K A hA hreg hflat b))
    (hβ : HasCompactSupport (fun x => (show ComplementCoordinates →L[ℝ] su2 from β.val x))) :
    HasCompactSupport (fun x => (show ComplementCoordinates →L[ℝ] su2 from
      (complementClosedReconstruction K A hA hreg hflat b p β).val x)) := by
  apply hβ.mono
  intro x hx
  change (show ComplementCoordinates →L[ℝ] su2 from β.val x) ≠ 0
  intro hz
  apply hx
  apply ContinuousLinearMap.ext
  intro v
  change complementAdjointReconstruction K A hA hreg hflat b p x (β.val x v) = 0
  have hv : β.val x v = 0 := by
    change (show ComplementCoordinates →L[ℝ] su2 from β.val x) v = 0
    rw [hz]
    rfl
  rw [hv, map_zero]

/-- Equality of genuine native quotient classes transports through the proved quotient equivalence. -/
theorem complementClosedReconstruction_class_eq
    (α β : complementClosedOneForms K b p (complementFlatHolonomy K A hA hreg hflat b))
    (h : (complementExactOneForms K b p (complementFlatHolonomy K A hA hreg hflat b)).mkQ β =
      (complementExactOneForms K b p (complementFlatHolonomy K A hA hreg hflat b)).mkQ α) :
    (complementOriginalExactOneForms K A hA hreg).mkQ
        (complementClosedReconstruction K A hA hreg hflat b p β) =
      (complementOriginalExactOneForms K A hA hreg).mkQ
        (complementClosedReconstruction K A hA hreg hflat b p α) := by
  have he := congrArg (complementNativeDeRhamReconstruction K A hA hreg hflat b p) h
  exact he

/-- The actual proved collar primitive constructs a compact representative of the literal original class. -/
theorem exists_original_compactRepresentative_of_nativeCollarExact
    (B : complementOriginalClosedOneForms K A hA)
    (hB : OriginalNativeCollarExact K b p A hA hreg hflat B) :
    ∃ B' : complementOriginalClosedOneForms K A hA,
      HasCompactSupport (fun x => (show ComplementCoordinates →L[ℝ] su2 from B'.val x)) ∧
      (complementOriginalExactOneForms K A hA hreg).mkQ B' =
        (complementOriginalExactOneForms K A hA hreg).mkQ B := by
  let e := complementClosedReconstruction K A hA hreg hflat b p
  let α := e.symm B
  obtain ⟨β, hβ, hclass⟩ := exists_compactRepresentative_of_nativeCollarExact K b p
    (complementFlatHolonomy K A hA hreg hflat b) α hB
  refine ⟨e β, complementClosedReconstruction_hasCompactSupport K A hA hreg hflat b p β hβ, ?_⟩
  have hc := complementClosedReconstruction_class_eq K A hA hreg hflat b p α β hclass
  change (complementOriginalExactOneForms K A hA hreg).mkQ (e β) =
    (complementOriginalExactOneForms K A hA hreg).mkQ (e α) at hc
  rw [show e α = B from e.apply_symm_apply B] at hc
  exact hc

end KnotHolonomy.Handoff20261011.BirthOriginalCompactRepresentative
