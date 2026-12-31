import KnotHolonomy.Handoff20261011.BirthOriginalPhysicalClosedness

/-!
# Exact original gauge correction in the unchanged physical differential

A genuine smooth original su2 gauge section is transported by the fixed color
equivalence. The actual native D0 commutes with that transport. Subtracting its
original covariant derivative preserves the literal closed/exact quotient and
changes the physical Hessian by the actual divergence of that derivative.
No solution of the scalar equation, harmonic representative, or singular-domain
admission of a noncompact correction is asserted.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
open Set Function Filter Topology Manifold MeasureTheory Bundle
open scoped Manifold ContDiff InnerProductSpace Matrix Matrix.Norms.Elementwise

namespace KnotHolonomy.Handoff20261011.BirthOriginalPhysicalExactCorrection
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Dots.Development
open FlatCorrespondence GaugeGeometry ManifoldConnections SphereIntegration
open SingularAnalysis SingularAnalysis.FixedCone SU2HilbertTrace
open KnotHolonomy.Analysis.SU2AngularConnection
open BirthOriginalCompactPhysicalCore BirthOriginalPhysicalClosedness
attribute [local instance] LieRing.ofAssociativeRing nativeSU2Module

/-- The fixed faithful color equivalence applied to a genuine original smooth gauge section. -/
def originalPhysicalGauge (K : Representative) (σ : ConeSmoothSection K su2) :
    ConeSmoothSection K HilbertSU2 :=
  ⟨fun p => toActual.symm (σ p),
    (contMDiff_trivial_section_iff (𝓡 3) HilbertSU2 _).mpr
      (toActual.symm.contDiff.comp_contMDiff
        ((contMDiff_trivial_section_iff (𝓡 3) su2 σ).mp σ.contMDiff))⟩

variable (K : Representative)
  (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ p v, A p v ∈ su2)
  (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
    (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))

/-- The physical realization of the genuine original exact form is the genuine physical D0. -/
theorem originalPhysicalExtended_D0 (σ : ConeSmoothSection K su2) :
    (originalPhysicalExtended K (complementOriginalSmoothD0 K A hA hreg σ)).2 =
      nativeSmoothD0 (hilbertNativeAdjointConnection (𝓡 3) A hA)
        (hilbertNativeAdjointConnection_contMDiff (𝓡 3) A hA hreg)
        (originalPhysicalGauge K σ) := by
  apply ContMDiffSection.ext
  intro p
  apply ContinuousLinearMap.ext
  intro v
  change toActual.symm (nativeAdjointConnection (𝓡 3) A hA σ p v) =
    hilbertNativeAdjointConnection (𝓡 3) A hA
      (fun q => toActual.symm (σ q)) p v
  exact (hilbertNativeAdjointConnection_fromActual (𝓡 3) A hA σ p v
    (((contMDiff_trivial_section_iff (𝓡 3) su2 σ).mp σ.contMDiff).mdifferentiable
      (by simp) p)).symm

variable (hflat : ∀ p, complementCurvature K A p = 0)
  (B : complementOriginalClosedOneForms K A hA) (σ : ConeSmoothSection K su2)

/-- A genuine exact correction remains in the original native closed kernel by actual flatness. -/
def originalExactCorrection : complementOriginalClosedOneForms K A hA :=
  ⟨B.val - complementOriginalSmoothD0 K A hA hreg σ,
    (complementOriginalClosedOneForms K A hA).sub_mem B.property
      (complementOriginalSmoothD0_range_le_closed K A hA hreg hflat ⟨σ, rfl⟩)⟩

/-- Subtracting the actual original native covariant derivative leaves its literal quotient class unchanged. -/
theorem originalExactCorrection_class :
    (complementOriginalExactOneForms K A hA hreg).mkQ
        (originalExactCorrection K A hA hreg hflat B σ) =
      (complementOriginalExactOneForms K A hA hreg).mkQ B := by
  apply (Submodule.Quotient.eq (complementOriginalExactOneForms K A hA hreg)).mpr
  change (originalExactCorrection K A hA hreg hflat B σ).val - B.val ∈
    LinearMap.range (complementOriginalSmoothD0 K A hA hreg)
  refine ⟨-σ, ?_⟩
  rw [map_neg]
  change -(complementOriginalSmoothD0 K A hA hreg σ) =
    (B.val - complementOriginalSmoothD0 K A hA hreg σ) - B.val
  abel

/-- The corrected physical one-form subtracts the actual physical derivative, with no surrogate operator. -/
theorem originalExactCorrection_physicalForm :
    (originalPhysicalExtended K (originalExactCorrection K A hA hreg hflat B σ).val).2 =
      (originalPhysicalExtended K B.val).2 -
        nativeSmoothD0 (hilbertNativeAdjointConnection (𝓡 3) A hA)
          (hilbertNativeAdjointConnection_contMDiff (𝓡 3) A hA hreg)
          (originalPhysicalGauge K σ) := by
  rw [← originalPhysicalExtended_D0 K A hA hreg σ]
  apply ContMDiffSection.ext
  intro p
  apply ContinuousLinearMap.ext
  intro v
  change toActual.symm (B.val p v - complementOriginalSmoothD0 K A hA hreg σ p v) =
    toActual.symm (B.val p v) - toActual.symm (complementOriginalSmoothD0 K A hA hreg σ p v)
  exact map_sub _ _ _

/-- The remaining gauge equation is exactly the native covariant divergence of D0 on the same cone. -/
theorem originalExactCorrection_hessian {nu : ℝ} (hnu : nu ≠ 0) (z₀ : Circle) :
    nativeConeExtendedHessian K hnu z₀ A hA hreg
        (originalPhysicalExtended K (originalExactCorrection K A hA hreg hflat B σ).val) =
      (coneSmoothCoordinateDivergence K hnu z₀ (hilbertNativeAdjointConnection (𝓡 3) A hA)
          (hilbertNativeAdjointConnection_contMDiff (𝓡 3) A hA hreg)
          (originalPhysicalExtended K B.val).2 -
        coneSmoothCoordinateDivergence K hnu z₀ (hilbertNativeAdjointConnection (𝓡 3) A hA)
          (hilbertNativeAdjointConnection_contMDiff (𝓡 3) A hA hreg)
          (nativeSmoothD0 (hilbertNativeAdjointConnection (𝓡 3) A hA)
            (hilbertNativeAdjointConnection_contMDiff (𝓡 3) A hA hreg)
            (originalPhysicalGauge K σ)), 0) := by
  rw [originalPhysicalExtended_hessian_of_closed K hnu z₀ A hA hreg
    (originalExactCorrection K A hA hreg hflat B σ),
    originalExactCorrection_physicalForm K A hA hreg hflat B σ, map_sub]

end KnotHolonomy.Handoff20261011.BirthOriginalPhysicalExactCorrection
