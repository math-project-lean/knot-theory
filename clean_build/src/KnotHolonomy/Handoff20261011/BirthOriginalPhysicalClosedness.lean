import KnotHolonomy.Handoff20261011.BirthOriginalCompactPhysicalCore

/-!
# Original closed forms in the unchanged physical differential

The fixed Hilbert color equivalence intertwines the genuine native exterior
derivatives, using actual smooth tangent evaluation and the native local vector
extensions. Thus an original closed one-form has zero physical star-D1 term.
The remaining divergence component is kept in the literal Hessian formula.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
open Set Function Filter Topology Manifold MeasureTheory Bundle
open scoped Manifold ContDiff InnerProductSpace Matrix Matrix.Norms.Elementwise

namespace KnotHolonomy.Handoff20261011.BirthOriginalPhysicalClosedness
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Dots.Development
open FlatCorrespondence GaugeGeometry ManifoldConnections SphereIntegration
open SingularAnalysis SingularAnalysis.FixedCone SU2HilbertTrace
open KnotHolonomy.Analysis.SU2AngularConnection
open BirthOriginalCompactPhysicalCore
attribute [local instance] LieRing.ofAssociativeRing nativeSU2Module

/-- Exact native D1 transport through the same faithful Hilbert color equivalence. -/
theorem originalPhysicalExtended_D1 (K : Representative)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ p v, A p v ∈ su2)
    (B : ComplementOriginalSmoothOneForms K) (p : Complement K)
    (u w : TangentSpace (𝓡 3) p) :
    nativeSmoothD1 (hilbertNativeAdjointConnection (𝓡 3) A hA)
      (originalPhysicalExtended K B).2 p u w =
      toActual.symm (nativeSmoothD1 (nativeAdjointConnection (𝓡 3) A hA) B p u w) := by
  have hB := (nativeSmoothOneForm_evaluation_contMDiff B).mdifferentiable (by simp)
  have hu : MDifferentiableAt (𝓡 3) 𝓘(ℝ, su2)
      (fun q => B q (FiberBundle.extend ComplementCoordinates u q)) p :=
    (mdifferentiableAt_trivial_section_iff (𝓡 3) su2 _ p).mp
      (nativeOneForm_apply_mdifferentiableAt B hB (FiberBundle.mdifferentiableAt_extend (𝓡 3) ComplementCoordinates u))
  have hw : MDifferentiableAt (𝓡 3) 𝓘(ℝ, su2)
      (fun q => B q (FiberBundle.extend ComplementCoordinates w q)) p :=
    (mdifferentiableAt_trivial_section_iff (𝓡 3) su2 _ p).mp
      (nativeOneForm_apply_mdifferentiableAt B hB (FiberBundle.mdifferentiableAt_extend (𝓡 3) ComplementCoordinates w))
  simp only [nativeSmoothD1_apply, nativeCovariantExteriorDerivative_apply_extend]
  change hilbertNativeAdjointConnection (𝓡 3) A hA
      (fun q => toActual.symm (B q (FiberBundle.extend ComplementCoordinates w q))) p u -
    hilbertNativeAdjointConnection (𝓡 3) A hA
      (fun q => toActual.symm (B q (FiberBundle.extend ComplementCoordinates u q))) p w -
    toActual.symm (B p (VectorField.mlieBracket (𝓡 3)
      (FiberBundle.extend ComplementCoordinates u) (FiberBundle.extend ComplementCoordinates w) p)) = _
  rw [hilbertNativeAdjointConnection_fromActual (𝓡 3) A hA _ p u hw,
    hilbertNativeAdjointConnection_fromActual (𝓡 3) A hA _ p w hu, map_sub, map_sub]

/-- Closedness is obtained from the existing original closed-form carrier. -/
theorem originalPhysicalExtended_closed (K : Representative)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ p v, A p v ∈ su2)
    (B : complementOriginalClosedOneForms K A hA) :
    nativeSmoothD1 (hilbertNativeAdjointConnection (𝓡 3) A hA)
      (originalPhysicalExtended K B.val).2 = 0 := by
  have hB : nativeSmoothD1 (nativeAdjointConnection (𝓡 3) A hA) B.val = 0 :=
    B.property
  funext p
  apply ContinuousLinearMap.ext
  intro u
  apply ContinuousLinearMap.ext
  intro w
  rw [originalPhysicalExtended_D1 K A hA B.val p u w, hB]
  exact map_zero _

/-- The exact physical Hessian of an original closed form retains only its divergence row. -/
theorem originalPhysicalExtended_hessian_of_closed (K : Representative) {nu : ℝ}
    (hnu : nu ≠ 0) (z₀ : Circle)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ p v, A p v ∈ su2)
    (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))
    (B : complementOriginalClosedOneForms K A hA) :
    nativeConeExtendedHessian K hnu z₀ A hA hreg (originalPhysicalExtended K B.val) =
      (coneSmoothCoordinateDivergence K hnu z₀ (hilbertNativeAdjointConnection (𝓡 3) A hA)
        (hilbertNativeAdjointConnection_contMDiff (𝓡 3) A hA hreg)
        (originalPhysicalExtended K B.val).2, 0) := by
  rw [nativeConeExtendedHessian, coneSmoothExtendedHessian_apply]
  apply Prod.ext
  · rfl
  · change -nativeSmoothD0 (hilbertNativeAdjointConnection (𝓡 3) A hA)
        (hilbertNativeAdjointConnection_contMDiff (𝓡 3) A hA hreg) 0 +
      nativeSmoothHodgeD1 K hnu z₀ (hilbertNativeAdjointConnection (𝓡 3) A hA)
        (hilbertNativeAdjointConnection_contMDiff (𝓡 3) A hA hreg)
        (originalPhysicalExtended K B.val).2 = 0
    rw [map_zero, neg_zero, zero_add]
    apply ContMDiffSection.ext
    intro p
    apply ContinuousLinearMap.ext
    intro u
    rw [nativeSmoothHodgeD1_apply, originalPhysicalExtended_closed K A hA B]
    simp [patchedConeHodgeTwo_apply]

end KnotHolonomy.Handoff20261011.BirthOriginalPhysicalClosedness
