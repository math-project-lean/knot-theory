import KnotHolonomy.Dots.Development.FlatCorrespondence.PrimitiveAffineMonodromy
import KnotHolonomy.Dots.Development.FlatCorrespondence.CoveringSection

/-!
# Actual primitive-cover monodromy defines a native group H1 obstruction

The cocycle is extracted from the affine monodromy already proved for the actual
covering. A zero native H1 class gives a fixed actual fiber point, and the native
covering lifting theorem constructs a global continuous section. No arbitrary
cocycle is integrated to a nonlinear representation.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Matrix Matrix.Norms.Elementwise
open Set Topology Bundle Filter
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.RepresentationDeformation
namespace KnotHolonomy.Dots.Development.FlatCorrespondence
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

/-- A native group cocycle extracted from actual primitive-cover monodromy. -/
def primitiveMonodromyCocycle : groupCohomology.cocycles₁ (adjointRep ρ) := by
  refine ⟨fun γ => framedPrimitiveMonodromy C p ρ q hshift γ 0,
    (groupCohomology.mem_cocycles₁_iff _).mpr ?_⟩
  intro γ η
  change framedPrimitiveMonodromy C p ρ q hshift (γ * η) 0 = _
  rw [framedPrimitiveMonodromy_mul, framedPrimitiveMonodromy_affine]
  rfl

@[simp] theorem primitiveMonodromyCocycle_apply (γ : FundamentalGroup X b) :
    primitiveMonodromyCocycle C p ρ q hshift γ =
      framedPrimitiveMonodromy C p ρ q hshift γ 0 := rfl

/-- Native H1 vanishing is exactly a fixed point of the actual affine monodromy.
The sign is derived from Mathlib's d01 convention Ad(rho(g))w - w. -/
theorem primitiveMonodromy_H1_zero_iff_fixed :
    groupCohomology.H1π (adjointRep ρ) (primitiveMonodromyCocycle C p ρ q hshift) = 0 ↔
      ∃ v : su2, ∀ γ : FundamentalGroup X b, framedPrimitiveMonodromy C p ρ q hshift γ v = v := by
  constructor
  · intro h
    obtain ⟨w, hw⟩ := (groupCohomology.H1π_eq_zero_iff _).mp h
    refine ⟨-w, fun γ => ?_⟩
    have hγ := congrFun hw γ
    change adjointLinear (ρ γ) w - w = framedPrimitiveMonodromy C p ρ q hshift γ 0 at hγ
    rw [framedPrimitiveMonodromy_affine, ← hγ, map_neg]
    abel
  · rintro ⟨v, hv⟩
    apply (groupCohomology.H1π_eq_zero_iff _).mpr
    refine ⟨-v, funext fun γ => ?_⟩
    have h := hv γ
    rw [framedPrimitiveMonodromy_affine] at h
    change adjointLinear (ρ γ) (-v) - (-v) = framedPrimitiveMonodromy C p ρ q hshift γ 0
    rw [map_neg]
    calc
      -adjointLinear (ρ γ) v - -v = v - adjointLinear (ρ γ) v := by abel
      _ = framedPrimitiveMonodromy C p ρ q hshift γ 0 := (eq_sub_of_add_eq' h).symm

/-- A zero native cohomology class constructs an actual continuous global section
of the actual correction cover, by the native covering lifting criterion. -/
theorem primitiveCover_section_of_H1_zero
    (h : groupCohomology.H1π (adjointRep ρ) (primitiveMonodromyCocycle C p ρ q hshift) = 0) :
    ∃ sectionMap : C(X, (adjointPrimitiveCore C p ρ q hshift).TotalSpace),
      (adjointPrimitiveCore C p ρ q hshift).proj ∘ sectionMap = id := by
  obtain ⟨v, hv⟩ := (primitiveMonodromy_H1_zero_iff_fixed C p ρ q hshift).mp h
  obtain ⟨sectionMap, hsection, _⟩ :=
    existsUnique_coveringSection_of_referencePaths
      (discreteBundleCovering (adjointPrimitiveCore C p ρ q hshift)) b p
      (discreteFiberPoint (adjointPrimitiveCore C p ρ q hshift) b
        (adjointLinear (show SU2 from representationBaseFrame C p ρ) v))
      (primitiveCover_fixed_of_framed C p ρ q hshift v hv)
  exact ⟨sectionMap, hsection.2⟩

end KnotHolonomy.Dots.Development.FlatCorrespondence
