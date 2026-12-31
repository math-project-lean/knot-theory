import KnotHolonomy.Dots.Development.FlatCorrespondence.PrimitiveGlobalExactness

/-!
# Actual covering sections have fixed native monodromy

The assertion follows by comparing the section along an actual continuous path
with the native covering lift. It supplies the converse direction for the
primitive-cover obstruction without assuming a monodromy classification.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Matrix Matrix.Norms.Elementwise
open Set Topology Bundle Filter unitInterval
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.RepresentationDeformation
namespace KnotHolonomy.Dots.Development.FlatCorrespondence

/-- An actual continuous covering section is preserved by genuine covering monodromy. -/
theorem discreteMonodromy_section {X F ι : Type*} [TopologicalSpace X]
    (A : FiberBundleCore ι X (DiscretePrimitiveFiber F))
    (s : C(X, A.TotalSpace)) (hs : A.proj ∘ s = id)
    {a z : X} (γ : Path.Homotopic.Quotient a z) :
    discreteMonodromyValue A γ (discreteBundleValue A (s a)) = discreteBundleValue A (s z) := by
  induction γ using Path.Homotopic.Quotient.ind with | mk γ =>
  have he := discretePathLift_unique A γ (discreteBundleValue A (s a))
    (fun t => s (γ t)) (s.continuous.comp γ.continuous)
    (fun t => congrFun hs (γ t)) (by
      rw [γ.source]
      exact (discreteSection_reconstruct A s hs a).symm)
  rw [discreteMonodromyValue_path, ← he]
  change discreteBundleValue A (s (γ 1)) = discreteBundleValue A (s z)
  rw [γ.target]

attribute [local instance] LieRing.ofAssociativeRing
local instance : Module ℝ su2 := (inferInstance : NormedSpace ℝ su2).toModule
variable {X : Type} [TopologicalSpace X] [LocallyPathConnectedSpace X]
  {ι : Type*} {b : X} (C : SimplyConnectedOpenCover X ι)
  (p : (x : X) → Path.Homotopic.Quotient b x)
  (ρ : FundamentalGroup X b →* SU2)
  (q : ι → X → su2)
  (hshift : ∀ i j, IsLocallyConstant
    (fun x : ↥((adjointBundleCore C p ρ).baseSet i ∩ (adjointBundleCore C p ρ).baseSet j) =>
      primitiveShift (adjointBundleCore C p ρ) q i j x.val))

/-- An actual primitive-cover section forces the extracted native H1 class to vanish. -/
theorem primitiveMonodromy_H1_zero_of_section
    (s : C(X, (adjointPrimitiveCore C p ρ q hshift).TotalSpace))
    (hs : (adjointPrimitiveCore C p ρ q hshift).proj ∘ s = id) :
    groupCohomology.H1π (adjointRep ρ) (primitiveMonodromyCocycle C p ρ q hshift) = 0 := by
  apply (primitiveMonodromy_H1_zero_iff_fixed C p ρ q hshift).mpr
  refine ⟨adjointLinear (show SU2 from representationBaseFrame C p ρ)⁻¹
    (discreteBundleValue (adjointPrimitiveCore C p ρ q hshift) (s b)), ?_⟩
  intro γ
  unfold framedPrimitiveMonodromy primitiveMonodromy
  rw [adjointLinear_apply_inv_cancel,
    discreteMonodromy_section (adjointPrimitiveCore C p ρ q hshift) s hs γ]

/-- Exact obstruction criterion for the actual native primitive covering. -/
theorem primitiveMonodromy_H1_zero_iff_section :
    groupCohomology.H1π (adjointRep ρ) (primitiveMonodromyCocycle C p ρ q hshift) = 0 ↔
      ∃ s : C(X, (adjointPrimitiveCore C p ρ q hshift).TotalSpace),
        (adjointPrimitiveCore C p ρ q hshift).proj ∘ s = id := by
  exact ⟨primitiveCover_section_of_H1_zero C p ρ q hshift,
    fun ⟨s, hs⟩ => primitiveMonodromy_H1_zero_of_section C p ρ q hshift s hs⟩

end KnotHolonomy.Dots.Development.FlatCorrespondence
