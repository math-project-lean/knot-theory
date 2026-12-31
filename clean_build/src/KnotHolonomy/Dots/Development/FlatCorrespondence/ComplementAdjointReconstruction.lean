import KnotHolonomy.Dots.Development.FlatCorrespondence.AdjointReconstructionSmooth
import KnotHolonomy.Dots.Development.FlatCorrespondence.ComplementNativeReconstruction

/-!
# Actual original/associated adjoint native connection identification

The source is exactly complementAdjointBundleCore and complementAdjointConnection
used by the existing native de Rham quotient. Full SU2 frames from the proved
principal reconstruction induce the real su2 maps. Genuine smooth section
carriers and native derivatives are preserved; no weighted/Hessian conclusion
is inserted into this smooth correspondence.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise
open Set Topology Filter Manifold Bundle
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.BoundaryTransport
open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Dots.Development.RepresentationDeformation
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
namespace KnotHolonomy.Dots.Development.FlatCorrespondence
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
attribute [local instance] LieRing.ofAssociativeRing nativeSU2Module
attribute [local instance] coreFiber_topologicalAddGroup coreFiber_continuousSMul

variable (K : Representative)
  (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ p u, A p u ∈ su2)
  (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
    (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))
  (hflat : ∀ p, complementCurvature K A p = 0)
  (b : Complement K) (p : (x : Complement K) → Path.Homotopic.Quotient b x)

local instance adjointReconstructionComplement_locallyPathConnected : LocallyPathConnectedSpace (Complement K) :=
  complement_locallyPathConnected K

/-- Actual real continuous-linear adjoint fiber equivalence on the unchanged canonical core. -/
def complementAdjointReconstruction (x : Complement K) :
    (complementAdjointBundleCore K b p (complementFlatHolonomy K A hA hreg hflat b)).Fiber x ≃L[ℝ] su2 :=
  reconstructedAdjointEquiv (E := ComplementCoordinates)
    (complementParallelCover K A hA hreg hflat) A (complementParallelFrame K A hA hreg hflat)
    (complementParallelFrame_mdifferentiableAt K A hA hreg hflat)
    (complementParallelFrame_mvfderiv K A hA hreg hflat)
    (complementSimplyConnectedOpenCover K) p x

/-- The exact native C∞ adjoint section carriers are real-linearly equivalent. -/
def complementAdjointSmoothReconstruction :
    ContMDiffSection (𝓡 3) su2 ∞
      (complementAdjointBundleCore K b p (complementFlatHolonomy K A hA hreg hflat b)).Fiber ≃ₗ[ℝ]
    ContMDiffSection (𝓡 3) su2 ∞ (Bundle.Trivial (Complement K) su2) :=
  reconstructedAdjointSmoothEquiv (E := ComplementCoordinates)
    (complementParallelCover K A hA hreg hflat) A (complementParallelFrame K A hA hreg hflat)
    (complementParallelFrame_mdifferentiableAt K A hA hreg hflat)
    (complementParallelFrame_mvfderiv K A hA hreg hflat)
    (complementSimplyConnectedOpenCover K) p
    (complementParallelFrame_contMDiffAt K A hA hreg hflat)

/-- Exact native adjoint connection intertwining on genuinely differentiable
sections of the unchanged representation-derived bundle. -/
theorem complementAdjointReconstruction_connection
    (σ : (x : Complement K) →
      (complementAdjointBundleCore K b p (complementFlatHolonomy K A hA hreg hflat b)).Fiber x)
    {x : Complement K}
    (hσ : MDifferentiableAt (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, su2))
      (fun y => (⟨y, σ y⟩ :
        (complementAdjointBundleCore K b p (complementFlatHolonomy K A hA hreg hflat b)).TotalSpace)) x)
    (v : TangentSpace (𝓡 3) x) :
    nativeAdjointConnection (𝓡 3) A hA
      (fun y => complementAdjointReconstruction K A hA hreg hflat b p y (σ y)) x v =
      complementAdjointReconstruction K A hA hreg hflat b p x
        (complementAdjointConnection K b p (complementFlatHolonomy K A hA hreg hflat b) σ x v) :=
  reconstructedAdjointSection_connection (E := ComplementCoordinates)
    (complementParallelCover K A hA hreg hflat) A (complementParallelFrame K A hA hreg hflat)
    (complementParallelFrame_mdifferentiableAt K A hA hreg hflat)
    (complementParallelFrame_mvfderiv K A hA hreg hflat)
    (complementSimplyConnectedOpenCover K) p hA σ hσ v

/-- The actual native parallel-section condition is preserved in both directions.
This is the smooth H0/stabilizer transfer, not yet a singular Hessian statement. -/
theorem complementAdjointSmoothReconstruction_parallel_iff
    (σ : ContMDiffSection (𝓡 3) su2 ∞
      (complementAdjointBundleCore K b p (complementFlatHolonomy K A hA hreg hflat b)).Fiber) :
    (∀ x, nativeAdjointConnection (𝓡 3) A hA
      (complementAdjointSmoothReconstruction K A hA hreg hflat b p σ) x = 0) ↔
    (∀ x, complementAdjointConnection K b p (complementFlatHolonomy K A hA hreg hflat b) σ x = 0) := by
  constructor
  · intro hz x
    apply ContinuousLinearMap.ext
    intro v
    apply (complementAdjointReconstruction K A hA hreg hflat b p x).injective
    change complementAdjointReconstruction K A hA hreg hflat b p x
      (complementAdjointConnection K b p (complementFlatHolonomy K A hA hreg hflat b) σ x v) =
      complementAdjointReconstruction K A hA hreg hflat b p x 0
    rw [map_zero]
    have he := congrArg (fun L : TangentSpace (𝓡 3) x →L[ℝ] su2 => L v) (hz x)
    exact (complementAdjointReconstruction_connection K A hA hreg hflat b p σ σ.mdifferentiableAt v).symm.trans he
  · intro hz x
    apply ContinuousLinearMap.ext
    intro v
    change nativeAdjointConnection (𝓡 3) A hA
      (fun y => complementAdjointReconstruction K A hA hreg hflat b p y (σ y)) x v = 0
    rw [complementAdjointReconstruction_connection K A hA hreg hflat b p σ σ.mdifferentiableAt v, hz x]
    exact map_zero _

end KnotHolonomy.Dots.Development.FlatCorrespondence
