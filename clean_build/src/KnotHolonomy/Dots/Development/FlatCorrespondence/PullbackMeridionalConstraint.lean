import KnotHolonomy.Dots.Development.FlatCorrespondence.PullbackPrimitiveCorrection
import KnotHolonomy.Dots.Development.FlatCorrespondence.PrimitiveMeridionalMonodromy
import KnotHolonomy.Dots.Development.FlatCorrespondence.CoveringLiftedMonodromy

/-!
# An actual pullback primitive gives the exact single-loop parabolic constraint

All loops, maps, fibers, and basepoint whiskers are actual native objects. The
native derivative equation on the actual pullback bundle produces a genuine
continuous primitive-cover lift, so the original representation's cocycle lies
in image(Ad rho(mu)-id) at that particular based loop.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise
open Set Topology Bundle Filter
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.RepresentationDeformation
namespace KnotHolonomy.Dots.Development.FlatCorrespondence
attribute [local instance] LieRing.ofAssociativeRing
local instance pullbackMeridionalSu2Module : Module ℝ su2 := (inferInstance : NormedSpace ℝ su2).toModule

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  [LocallyPathConnectedSpace X]
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {N : Type} [TopologicalSpace N] [ChartedSpace V N] [IsManifold 𝓘(ℝ, V) ∞ N]
  {ι : Type*} {b : X} (C : SimplyConnectedOpenCover X ι)
  (p : (x : X) → Path.Homotopic.Quotient b x)
  (ρ : FundamentalGroup X b →* SU2)
  (f : ContMDiffMap 𝓘(ℝ, V) 𝓘(ℝ, E) N X ∞)
  (q : ι → X → su2)
  (hshift : ∀ i j, IsLocallyConstant
    (fun x : ↥((adjointBundleCore C p ρ).baseSet i ∩ (adjointBundleCore C p ρ).baseSet j) =>
      primitiveShift (adjointBundleCore C p ρ) q i j x.val))
attribute [local instance] coreFiber_topologicalAddGroup coreFiber_continuousSMul
attribute [local instance] pullbackFlatFiber_addCommGroup pullbackFlatFiber_topologicalAddGroup
  pullbackFlatFiber_continuousSMul pullbackSourceTriv_memAtlas pullbackFlatTriv_memAtlas

/-- Actual native exactness after pullback is sufficient for the exact meridional
cocycle restriction on every supplied loop in that source, with an explicit whisker. -/
theorem primitiveCocycle_meridional_of_pullbackPrimitive
    (hq : ∀ i x, x ∈ C.baseSet i → MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, su2) (q i) x)
    (B : (x : X) → TangentSpace 𝓘(ℝ, E) x →L[ℝ] (adjointBundleCore C p ρ).Fiber x)
    (hB : ∀ i x, x ∈ C.baseSet i →
      coreChartConnection 𝓘(ℝ, E) (adjointBundleCore C p ρ)
        (sectionFromCoordinate (adjointBundleCore C p ρ) i (q i)) x = B x)
    (σ : (x : N) → ((f : N → X) *ᵖ (adjointBundleCore C p ρ).Fiber) x)
    (hσ : MDifferentiable 𝓘(ℝ, V) (𝓘(ℝ, V).prod 𝓘(ℝ, su2))
      (fun x => (⟨x, σ x⟩ : TotalSpace su2 ((f : N → X) *ᵖ (adjointBundleCore C p ρ).Fiber))))
    (hexact : ∀ x, pullbackCoreConnection 𝓘(ℝ, E) 𝓘(ℝ, V) (adjointBundleCore C p ρ) f σ x =
      pullbackBundleForm 𝓘(ℝ, E) 𝓘(ℝ, V) (adjointBundleCore C p ρ) f B x)
    (a : N) (γ : FundamentalGroup N a) (η : Path.Homotopic.Quotient b (f a)) :
    primitiveMonodromyCocycle C p ρ q hshift ∈
      meridionalCocycles ρ ((η.trans (Path.Homotopic.Quotient.map γ ⟨f, f.contMDiff.continuous⟩)).trans η.symm) := by
  let A := adjointPrimitiveCore C p ρ q hshift
  let fc : C(N, X) := ⟨f, f.contMDiff.continuous⟩
  let lift : C(N, A.TotalSpace) :=
    ⟨pullbackPrimitiveCorrectionMap (adjointBundleCore C p ρ) f q
        (adjointBundleCore_locallyConstant C p ρ) hshift σ,
      pullbackPrimitiveCorrectionMap_continuous (adjointBundleCore C p ρ) f q
        (adjointBundleCore_locallyConstant C p ρ) hshift
        (fun i j _ hij => adjointTransition_eventually_eq C p ρ i j hij)
        hq B hB σ hσ hexact⟩
  have hproj : A.proj ∘ lift = fc := rfl
  let e : A.proj ⁻¹' {fc a} := discreteFiberPoint A (fc a) (discreteBundleValue A (lift a))
  have hfixed : (discreteBundleCovering A).monodromy (Path.Homotopic.Quotient.map γ fc) e = e :=
    discreteMonodromy_map_loop_fixed A fc lift hproj a γ
  exact primitiveCocycle_meridional_of_cover_fixed C p ρ q hshift _
    ((discreteBundleCovering A).monodromy η.symm e)
    (coveringMonodromy_whisker_fixed (discreteBundleCovering A) η (Path.Homotopic.Quotient.map γ fc) e hfixed)

end KnotHolonomy.Dots.Development.FlatCorrespondence
