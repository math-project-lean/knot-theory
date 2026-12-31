import KnotHolonomy.Dots.Development.FlatCorrespondence.CoveringMonodromySection
import KnotHolonomy.Dots.Development.FlatCorrespondence.PrimitiveCorrectionSection

/-! The exact kernel criterion for the actual primitive-cover native H1 obstruction. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise
open Set Topology Bundle Filter
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.RepresentationDeformation
namespace KnotHolonomy.Dots.Development.FlatCorrespondence
attribute [local instance] LieRing.ofAssociativeRing
local instance : Module ℝ su2 := (inferInstance : NormedSpace ℝ su2).toModule
attribute [local instance] coreFiber_topologicalAddGroup coreFiber_continuousSMul

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  [LocallyPathConnectedSpace X]
  {ι : Type*} {b : X} (C : SimplyConnectedOpenCover X ι)
  (p : (x : X) → Path.Homotopic.Quotient b x)
  (ρ : FundamentalGroup X b →* SU2)
  (q : ι → X → su2)
  (hshift : ∀ i j, IsLocallyConstant
    (fun x : ↥((adjointBundleCore C p ρ).baseSet i ∩ (adjointBundleCore C p ρ).baseSet j) =>
      primitiveShift (adjointBundleCore C p ρ) q i j x.val))


/-- A genuine global native primitive makes the extracted native H1 class zero. -/
theorem primitiveMonodromy_H1_zero_of_nativePrimitive
    (hq : ∀ i x, x ∈ C.baseSet i → MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, su2) (q i) x)
    (B : (x : X) → TangentSpace 𝓘(ℝ, E) x →L[ℝ] (adjointBundleCore C p ρ).Fiber x)
    (hB : ∀ i x, x ∈ C.baseSet i →
      coreChartConnection 𝓘(ℝ, E) (adjointBundleCore C p ρ)
        (sectionFromCoordinate (adjointBundleCore C p ρ) i (q i)) x = B x)
    (sectionField : (x : X) → (adjointBundleCore C p ρ).Fiber x)
    (hsection : MDifferentiable 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, su2))
      (fun x => (⟨x, sectionField x⟩ : (adjointBundleCore C p ρ).TotalSpace)))
    (hexact : ∀ x, coreChartConnection 𝓘(ℝ, E) (adjointBundleCore C p ρ) sectionField x = B x) :
    groupCohomology.H1π (adjointRep ρ) (primitiveMonodromyCocycle C p ρ q hshift) = 0 := by
  let s : C(X, (adjointPrimitiveCore C p ρ q hshift).TotalSpace) :=
    ⟨primitiveCorrectionMap (adjointBundleCore C p ρ) q
        (adjointBundleCore_locallyConstant C p ρ) hshift sectionField,
      primitiveCorrectionMap_continuous (adjointBundleCore C p ρ) q
        (adjointBundleCore_locallyConstant C p ρ) hshift
        (fun i j _ hx => adjointTransition_eventually_eq C p ρ i j hx)
        hq B hB sectionField hsection hexact⟩
  exact primitiveMonodromy_H1_zero_of_section C p ρ q hshift s rfl

/-- Exact native H1 kernel criterion for actual smooth global primitives.
The actual local primitives and derivative equations are explicit analytic inputs. -/
theorem primitiveMonodromy_H1_zero_iff_smoothPrimitive
    (hq : ∀ i x, x ∈ C.baseSet i → ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, su2) ∞ (q i) x)
    (B : (x : X) → TangentSpace 𝓘(ℝ, E) x →L[ℝ] (adjointBundleCore C p ρ).Fiber x)
    (hB : ∀ i x, x ∈ C.baseSet i →
      coreChartConnection 𝓘(ℝ, E) (adjointBundleCore C p ρ)
        (sectionFromCoordinate (adjointBundleCore C p ρ) i (q i)) x = B x) :
    groupCohomology.H1π (adjointRep ρ) (primitiveMonodromyCocycle C p ρ q hshift) = 0 ↔
      ∃ sectionField : (x : X) → (adjointBundleCore C p ρ).Fiber x,
        ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, su2)) ∞
          (fun x => (⟨x, sectionField x⟩ : (adjointBundleCore C p ρ).TotalSpace)) ∧
        ∀ x, coreChartConnection 𝓘(ℝ, E) (adjointBundleCore C p ρ) sectionField x = B x := by
  refine ⟨primitiveSmoothExact_of_H1_zero C p ρ q hshift hq B hB, ?_⟩
  rintro ⟨sectionField, hsection, hexact⟩
  exact primitiveMonodromy_H1_zero_of_nativePrimitive C p ρ q hshift
    (fun i x hx => (hq i x hx).mdifferentiableAt (by simp)) B hB
    sectionField (hsection.mdifferentiable (by simp)) hexact

end KnotHolonomy.Dots.Development.FlatCorrespondence
