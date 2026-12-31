import KnotHolonomy.Dots.Development.FlatCorrespondence.CocycleMonodromyClass
import KnotHolonomy.Dots.Development.FlatCorrespondence.PrimitiveDifferentialClosed
import KnotHolonomy.Dots.Development.FlatCorrespondence.PrimitiveClassIndependence
import KnotHolonomy.Dots.Development.FlatCorrespondence.ComplementDeRhamInjection

/-!
# Genuine smooth realization of native group H1 on the actual complement

A constructed smooth affine-extension section gives actual smooth local
primitives and a genuine native closed one-form. Native primitive-independence
compares its covering class with the existing segment-integral obstruction.
This completes surjectivity only after those geometric and analytic constructions.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise
open Set Topology Bundle Filter
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Dots.Development.RepresentationDeformation
open KnotHolonomy.Dots.Development.GaugeGeometry
namespace KnotHolonomy.Dots.Development.FlatCorrespondence
attribute [local instance] LieRing.ofAssociativeRing nativeSU2Module
attribute [local instance] coreFiber_topologicalAddGroup coreFiber_continuousSMul

variable (K : Representative) (b : Complement K)
  (p : (x : Complement K) → Path.Homotopic.Quotient b x)
  (ρ : FundamentalGroup (Complement K) b →* SU2)
local instance cocycleRealizationComplement_locallyPathConnected : LocallyPathConnectedSpace (Complement K) :=
  complement_locallyPathConnected K
variable (c : groupCohomology.cocycles₁ (adjointRep ρ))
  (σ : ContMDiffSection (𝓡 3) (su2 × ℝ) ∞
    (cocycleExtensionBundleCore (complementSimplyConnectedOpenCover K) p ρ c).Fiber)
  (hσ : ∀ x, (σ x).2 = 1)

/-- Actual native closed adjoint one-form differentiated from the genuinely
constructed smooth homogeneous section, on the unchanged canonical bundle. -/
def complementCocycleClosedForm : complementClosedOneForms K b p ρ := by
  let q := cocycleLocalPrimitive (complementSimplyConnectedOpenCover K) p ρ c (𝓡 3) σ
  let hZ := fun i j x (hx : x ∈ (complementAdjointBundleCore K b p ρ).baseSet i ∩
    (complementAdjointBundleCore K b p ρ).baseSet j) =>
      adjointTransition_eventually_eq (complementSimplyConnectedOpenCover K) p ρ i j hx
  let hs := cocycleLocalPrimitive_shift_locallyConstant (complementSimplyConnectedOpenCover K)
    p ρ c (𝓡 3) σ hσ
  let hq := fun i x hx => cocycleLocalPrimitive_contMDiffAt (complementSimplyConnectedOpenCover K)
    p ρ c (𝓡 3) σ i (x := x) hx
  exact ⟨primitiveSmoothDifferential (complementAdjointBundleCore K b p ρ) q hZ hs hq,
    primitiveSmoothDifferential_closed (complementAdjointBundleCore K b p ρ) q hZ hs hq⟩

/-- The existing actual segment-primitive obstruction of the constructed native
closed form is exactly the supplied native group-H1 class. -/
theorem complementCocycleClosedForm_H1 :
    complementClosedFormH1 K b p ρ (complementCocycleClosedForm K b p ρ c σ hσ) =
      groupCohomology.H1π (adjointRep ρ) c := by
  let B := complementCocycleClosedForm K b p ρ c σ hσ
  let C := complementSimplyConnectedOpenCover K
  let q := cocycleLocalPrimitive C p ρ c (𝓡 3) σ
  let hs := cocycleLocalPrimitive_shift_locallyConstant C p ρ c (𝓡 3) σ hσ
  have hq : ∀ i x, x ∈ C.baseSet i → ContMDiffAt (𝓡 3) 𝓘(ℝ, su2) ∞ (q i) x :=
    fun i x hx => cocycleLocalPrimitive_contMDiffAt C p ρ c (𝓡 3) σ i hx
  have hcoord := complementCoordinateForm_contDiffOn_of_smoothHom K b p ρ B.val B.val.contMDiff
  have hN := (nativeSmoothOneForm_evaluation_contMDiff B.val).mdifferentiable (by simp)
  have hsym := complementNativeClosed_coordinateSymmetry K b p ρ B.val hcoord hN
    (complementClosedOneForm_native_closed K b p ρ B)
  have he := primitiveMonodromyH1_eq_of_same_localDerivative C p ρ
    (fun i => complementPrimitiveFunction K b p ρ i B.val) q
    (complementClosedOneForm_shift K b p ρ B) hs
    (fun i x hx => complementPrimitiveFunction_contMDiffAt K b p ρ i B.val (hcoord i) (hsym i) hx)
    hq B.val
    (fun i x hx => complementPrimitiveSection_covariantDerivative K b p ρ i B.val
      ((hcoord i).differentiableOn (by simp)) (hsym i) hx)
    (fun i x hx => primitiveDifferential_localPrimitive (complementAdjointBundleCore K b p ρ) q
      (fun j k _ hjk => adjointTransition_eventually_eq C p ρ j k hjk) hs hq i hx)
  change groupCohomology.H1π (adjointRep ρ)
    (primitiveMonodromyCocycle C p ρ (fun i => complementPrimitiveFunction K b p ρ i B.val)
      (complementClosedOneForm_shift K b p ρ B)) = _
  exact he.trans (cocyclePrimitiveMonodromy_H1 C p ρ c (𝓡 3) σ hσ)

/-- Every genuine native group H1 class has a constructed actual smooth closed
adjoint one-form representative on the actual Complement. -/
theorem complementClosedFormH1_surjective : Function.Surjective (complementClosedFormH1 K b p ρ) := by
  intro a
  refine groupCohomology.H1_induction_on a ?_
  intro cocycle
  obtain ⟨sectionField, hsection⟩ := exists_complementCocycleSmoothSection K b p ρ cocycle
  exact ⟨complementCocycleClosedForm K b p ρ cocycle sectionField hsection,
    complementCocycleClosedForm_H1 K b p ρ cocycle sectionField hsection⟩

/-- The existing native closed/exact quotient map is surjective by the actual
closed-form construction, not by a postulated integration map. -/
theorem complementDeRhamToGroupH1_surjective : Function.Surjective (complementDeRhamToGroupH1 K b p ρ) := by
  intro a
  obtain ⟨B, hB⟩ := complementClosedFormH1_surjective K b p ρ a
  exact ⟨(complementExactOneForms K b p ρ).mkQ B, hB⟩

/-- A genuine real-linear equivalence of the existing smooth native de Rham
quotient and Mathlib group H1. It makes no singular Sobolev/Hessian or boundary
restriction identification beyond the previously proved smooth carriers. -/
def complementNativeDeRhamEquivGroupH1 :
    ComplementNativeDeRhamH1 K b p ρ ≃ₗ[ℝ] groupCohomology.H1 (adjointRep ρ) :=
  LinearEquiv.ofBijective (complementDeRhamToGroupH1 K b p ρ)
    ⟨complementDeRhamToGroupH1_injective K b p ρ, complementDeRhamToGroupH1_surjective K b p ρ⟩

end KnotHolonomy.Dots.Development.FlatCorrespondence
