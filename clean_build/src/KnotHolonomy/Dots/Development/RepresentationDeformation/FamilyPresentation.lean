import KnotHolonomy.Dots.Development.RepresentationDeformation.RelatorDerivative
import KnotHolonomy.Family.SU2SmoothCharacterFamily

/-! Literal specialization to the existing CPresentation and its actually
constructed whole-chamber canonical SU2 representation. The single relator is
the frozen word, not a substitute equation. Its derivative interpretation is
inherited from actual generator-curve differentiation. No exterior π1 or local
slice/Hessian identification is asserted. -/

noncomputable section
open scoped Matrix Matrix.Norms.Elementwise
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.BoundaryTransport
namespace KnotHolonomy.Dots.Development.RepresentationDeformation
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
attribute [local instance] LieRing.ofAssociativeRing

open KnotHolonomy.Family

/-- The actual C-family relation set has exactly its literal frozen relator. -/
theorem familyRelatorAssignments_eq_kernel (m : ℕ) (ρ : CPresentation.Presented m →* SU2) :
    relatorAssignments ρ = LinearMap.ker (relatorLinearMap ρ (CPresentation.relator m)) := by
  ext v
  change (∀ w ∈ CPresentation.relations m, relatorLinearMap ρ w v = 0) ↔ _
  simp only [CPresentation.relations, Set.mem_singleton_iff, forall_eq,
    LinearMap.mem_ker]

/-- Actual C-presentation cocycles are exactly the kernel of its actual relator map. -/
def familyCocyclesEquiv (m : ℕ) (ρ : CPresentation.Presented m →* SU2) :
    groupCohomology.cocycles₁ (adjointRep ρ) ≃ₗ[ℝ]
      LinearMap.ker (relatorLinearMap ρ (CPresentation.relator m)) :=
  (cocyclesPresentationEquiv ρ).trans
    (LinearEquiv.ofEq _ _ (familyRelatorAssignments_eq_kernel m ρ))

/-- The actual relator linear map at the previously constructed canonical character. -/
def canonicalFamilyRelatorMap (m : ℕ) (hm : 2 ≤ m) (θ : SU2SmoothCharacterFamily.chamber m) :
    (CPresentation.Generator → su2) →ₗ[ℝ] su2 :=
  relatorLinearMap (SU2SmoothCharacterFamily.representation m hm θ) (CPresentation.relator m)

/-- Exact specialization to the genuine whole-chamber SU2 family, with no assumed
representation or replacement of the relator by the scalar Riley equation. -/
def canonicalFamilyCocyclesEquiv (m : ℕ) (hm : 2 ≤ m) (θ : SU2SmoothCharacterFamily.chamber m) :
    groupCohomology.cocycles₁ (adjointRep (SU2SmoothCharacterFamily.representation m hm θ)) ≃ₗ[ℝ]
      LinearMap.ker (canonicalFamilyRelatorMap m hm θ) :=
  familyCocyclesEquiv m (SU2SmoothCharacterFamily.representation m hm θ)

@[simp] theorem canonicalFamilyCocyclesEquiv_meridian (m : ℕ) (hm : 2 ≤ m)
    (θ : SU2SmoothCharacterFamily.chamber m)
    (τ : groupCohomology.cocycles₁ (adjointRep (SU2SmoothCharacterFamily.representation m hm θ))) :
    ((canonicalFamilyCocyclesEquiv m hm θ τ : LinearMap.ker (canonicalFamilyRelatorMap m hm θ)) :
      CPresentation.Generator → su2) CPresentation.Generator.a = τ (CPresentation.meridian m) := rfl

@[simp] theorem canonicalFamilyCocyclesEquiv_secondGenerator (m : ℕ) (hm : 2 ≤ m)
    (θ : SU2SmoothCharacterFamily.chamber m)
    (τ : groupCohomology.cocycles₁ (adjointRep (SU2SmoothCharacterFamily.representation m hm θ))) :
    ((canonicalFamilyCocyclesEquiv m hm θ τ : LinearMap.ker (canonicalFamilyRelatorMap m hm θ)) :
      CPresentation.Generator → su2) CPresentation.Generator.b = τ (CPresentation.secondGenerator m) := rfl

/-- The literal C relator map is its actual derivative along actual SU2 generator
curves based at the canonical representation, with no assumption that the curves
continue to satisfy the relator away from the basepoint. -/
theorem canonicalFamilyRelator_deriv (m : ℕ) (hm : 2 ≤ m) (θ : SU2SmoothCharacterFamily.chamber m)
    (f : ℝ → CPresentation.Generator → SU2) (t : ℝ)
    (hf : ∀ gen, DifferentiableAt ℝ (fun s => (f s gen : Matrix2)) t)
    (hbase : ∀ gen, f t gen = SU2SmoothCharacterFamily.representation m hm θ (PresentedGroup.of gen)) :
    deriv (fun s => (FreeGroup.lift (f s) (CPresentation.relator m) : Matrix2)) t =
      (canonicalFamilyRelatorMap m hm θ (generatorCurveVelocity f t hf) : Matrix2) :=
  actualRelator_deriv (SU2SmoothCharacterFamily.representation m hm θ) f t hf hbase
    (CPresentation.relator m) (by simp [CPresentation.relations])

end KnotHolonomy.Dots.Development.RepresentationDeformation
