import KnotHolonomy.Dots.Development.FlatCorrespondence.AdjointDifferentialReconstruction
import KnotHolonomy.Dots.Development.FlatCorrespondence.ComplementAdjointReconstruction
import KnotHolonomy.Dots.Development.FlatCorrespondence.ComplementDeRhamInjection

/-! Actual native one-form and differential reconstruction on the unchanged Complement. -/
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

local instance adjointFormReconstructionComplement_locallyPathConnected : LocallyPathConnectedSpace (Complement K) :=
  complement_locallyPathConnected K

/-- The exact native smooth Hom(TM,su2) carriers are real-linearly equivalent. -/
def complementAdjointSmoothFormReconstruction :
    ComplementSmoothOneForms K b p (complementFlatHolonomy K A hA hreg hflat b) ≃ₗ[ℝ]
    ContMDiffSection (𝓡 3) (ComplementCoordinates →L[ℝ] su2) ∞
      (fun x : Complement K => TangentSpace (𝓡 3) x →L[ℝ] su2) :=
  reconstructedAdjointSmoothFormEquiv (E := ComplementCoordinates)
    (complementParallelCover K A hA hreg hflat) A (complementParallelFrame K A hA hreg hflat)
    (complementParallelFrame_mdifferentiableAt K A hA hreg hflat)
    (complementParallelFrame_mvfderiv K A hA hreg hflat)
    (complementSimplyConnectedOpenCover K) p
    (complementParallelFrame_contMDiffAt K A hA hreg hflat)

/-- The actual native smooth D0 maps intertwine on the unchanged carriers. -/
theorem complementAdjointSmoothReconstruction_D0
    (σ : ComplementSmoothSections K b p (complementFlatHolonomy K A hA hreg hflat b)) :
    nativeSmoothD0 (nativeAdjointConnection (𝓡 3) A hA)
      (nativeAdjointConnection_contMDiff (𝓡 3) A hA hreg)
      (complementAdjointSmoothReconstruction K A hA hreg hflat b p σ) =
    complementAdjointSmoothFormReconstruction K A hA hreg hflat b p
      (complementSmoothD0 K b p (complementFlatHolonomy K A hA hreg hflat b) σ) :=
  reconstructedAdjointSmooth_D0 (E := ComplementCoordinates)
    (complementParallelCover K A hA hreg hflat) A (complementParallelFrame K A hA hreg hflat)
    (complementParallelFrame_mdifferentiableAt K A hA hreg hflat)
    (complementParallelFrame_mvfderiv K A hA hreg hflat)
    (complementSimplyConnectedOpenCover K) p
    (complementParallelFrame_contMDiffAt K A hA hreg hflat) hA hreg σ

/-- The actual native exterior derivative is intertwined on literal tangent values. -/
theorem complementAdjointSmoothReconstruction_D1
    (B : ComplementSmoothOneForms K b p (complementFlatHolonomy K A hA hreg hflat b))
    (x : Complement K) (v w : TangentSpace (𝓡 3) x) :
    nativeSmoothD1 (nativeAdjointConnection (𝓡 3) A hA)
      (complementAdjointSmoothFormReconstruction K A hA hreg hflat b p B) x v w =
    complementAdjointReconstruction K A hA hreg hflat b p x
      (nativeSmoothD1 (complementAdjointConnection K b p
        (complementFlatHolonomy K A hA hreg hflat b)) B x v w) :=
  reconstructedAdjointSmooth_D1 (E := ComplementCoordinates)
    (complementParallelCover K A hA hreg hflat) A (complementParallelFrame K A hA hreg hflat)
    (complementParallelFrame_mdifferentiableAt K A hA hreg hflat)
    (complementParallelFrame_mvfderiv K A hA hreg hflat)
    (complementSimplyConnectedOpenCover K) p
    (complementParallelFrame_contMDiffAt K A hA hreg hflat) hA B x v w

/-- The actual native closedness conditions correspond in both directions. -/
theorem complementAdjointSmoothReconstruction_closed_iff
    (B : ComplementSmoothOneForms K b p (complementFlatHolonomy K A hA hreg hflat b)) :
    nativeSmoothD1 (nativeAdjointConnection (𝓡 3) A hA)
      (complementAdjointSmoothFormReconstruction K A hA hreg hflat b p B) = 0 ↔
    nativeSmoothD1 (complementAdjointConnection K b p
      (complementFlatHolonomy K A hA hreg hflat b)) B = 0 :=
  reconstructedAdjointSmooth_closed_iff (E := ComplementCoordinates)
    (complementParallelCover K A hA hreg hflat) A (complementParallelFrame K A hA hreg hflat)
    (complementParallelFrame_mdifferentiableAt K A hA hreg hflat)
    (complementParallelFrame_mvfderiv K A hA hreg hflat)
    (complementSimplyConnectedOpenCover K) p
    (complementParallelFrame_contMDiffAt K A hA hreg hflat) hA B

end KnotHolonomy.Dots.Development.FlatCorrespondence
