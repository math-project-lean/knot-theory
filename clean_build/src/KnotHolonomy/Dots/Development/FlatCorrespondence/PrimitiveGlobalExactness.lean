import KnotHolonomy.Dots.Development.FlatCorrespondence.PrimitiveMonodromyCohomology
import KnotHolonomy.Dots.Development.FlatCorrespondence.PrimitiveSectionGluing

/-!
# Vanishing actual monodromy obstruction gives an actual smooth primitive

This connects the native H1 obstruction to the already constructed affine
covering and its local-primitive gluing. The inputs are genuine smooth local
primitives with the genuine native derivative equation, not a global exactness
certificate. Complement Poincare constructions supply these local inputs.
-/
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

/-- Read an actual covering section in distinguished coordinates, retaining its
actual projection equation rather than postulating coordinate continuity. -/
theorem discreteSection_reconstruct {X F ι : Type*} [TopologicalSpace X]
    (A : FiberBundleCore ι X (DiscretePrimitiveFiber F))
    (s : X → A.TotalSpace) (hs : A.proj ∘ s = id) (x : X) :
    (⟨x, ⟨discreteBundleValue A (s x)⟩⟩ : A.TotalSpace) = s x := by
  have hx := congrFun hs x
  change (s x).proj = x at hx
  rcases h : s x with ⟨y, v⟩
  rw [h] at hx
  change y = x at hx
  subst y
  cases v
  rfl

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

/-- The native group-H1 zero class produces a globally smooth actual section
whose native covariant derivative is the supplied genuine bundle-valued form. -/
theorem primitiveSmoothExact_of_H1_zero
    (hq : ∀ i x, x ∈ C.baseSet i → ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, su2) ∞ (q i) x)
    (B : (x : X) → TangentSpace 𝓘(ℝ, E) x →L[ℝ] (adjointBundleCore C p ρ).Fiber x)
    (hB : ∀ i x, x ∈ C.baseSet i →
      coreChartConnection 𝓘(ℝ, E) (adjointBundleCore C p ρ)
        (sectionFromCoordinate (adjointBundleCore C p ρ) i (q i)) x = B x)
    (h : groupCohomology.H1π (adjointRep ρ) (primitiveMonodromyCocycle C p ρ q hshift) = 0) :
    ∃ sectionField : (x : X) → (adjointBundleCore C p ρ).Fiber x,
      ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, su2)) ∞
        (fun x => (⟨x, sectionField x⟩ : (adjointBundleCore C p ρ).TotalSpace)) ∧
      ∀ x, coreChartConnection 𝓘(ℝ, E) (adjointBundleCore C p ρ) sectionField x = B x := by
  obtain ⟨s, hs⟩ := primitiveCover_section_of_H1_zero C p ρ q hshift h
  let c : X → DiscretePrimitiveFiber su2 :=
    fun x => ⟨discreteBundleValue (adjointPrimitiveCore C p ρ q hshift) (s x)⟩
  have hc : Continuous (fun x => (⟨x, c x⟩ : (adjointPrimitiveCore C p ρ q hshift).TotalSpace)) := by
    have he : (fun x => (⟨x, c x⟩ : (adjointPrimitiveCore C p ρ q hshift).TotalSpace)) = s :=
      funext (discreteSection_reconstruct _ s hs)
    rw [he]
    exact s.continuous
  refine ⟨primitiveGluedSection (adjointBundleCore C p ρ) q c,
    primitiveGluedSection_contMDiff (adjointBundleCore C p ρ) q
      (adjointBundleCore_locallyConstant C p ρ) hshift hq c hc, ?_⟩
  intro x
  exact primitiveGluedSection_covariantDerivative (adjointBundleCore C p ρ) q
    (adjointBundleCore_locallyConstant C p ρ) hshift
    (fun i j _ hx => adjointTransition_eventually_eq C p ρ i j hx)
    (fun i y hy => (hq i y hy).mdifferentiableAt (by simp)) B hB c hc x

end KnotHolonomy.Dots.Development.FlatCorrespondence
