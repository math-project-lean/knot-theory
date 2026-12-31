import KnotHolonomy.Dots.Development.FlatCorrespondence.FundamentalReconstructionSmooth
import KnotHolonomy.Dots.Development.FlatCorrespondence.ComplementFlatHolonomy
import KnotHolonomy.Dots.Development.FlatCorrespondence.ComplementConnection

/-!
# Actual canonical-bundle reconstruction of a flat complement connection

The source principal and faithful native bundles are the exact previously
constructed canonical complement cores. Every local-frame premise is supplied
by the actual smooth flat original form. Full principal normalization and native
faithful connection intertwining are retained; arbitrary representation bundle
triviality and singular-compatible gauge estimates are not inferred.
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
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
namespace KnotHolonomy.Dots.Development.FlatCorrespondence
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
attribute [local instance] coreFiber_topologicalAddGroup coreFiber_continuousSMul

variable (K : Representative)
  (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ p u, A p u ∈ su2)
  (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
    (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))
  (hflat : ∀ p, complementCurvature K A p = 0)
  (b : Complement K) (p : (x : Complement K) → Path.Homotopic.Quotient b x)

local instance reconstructionComplement_locallyPathConnected : LocallyPathConnectedSpace (Complement K) :=
  complement_locallyPathConnected K

/-- The already constructed actual parallel frames have genuine C∞ matrix germs. -/
theorem complementParallelFrame_contMDiffAt (i x : Complement K)
    (hx : x ∈ (complementParallelCover K A hA hreg hflat).baseSet i) :
    ContMDiffAt (𝓡 3) 𝓘(ℝ, Matrix2) ∞
      (fun y => (complementParallelFrame K A hA hreg hflat i y : Matrix2)) x :=
  ((complementParallelFrame_contMDiffOn K A hA hreg hflat i) x hx).contMDiffAt
    ((complementParallelDomain K A hA hreg hflat i).isOpen.mem_nhds hx)

/-- The unchanged canonical principal bundle of the recovered rho is identified
with the actual original trivial full SU2 bundle by a genuine homeomorphism. -/
def complementPrincipalReconstruction :
    (complementPrincipalBundleCore K b p (complementFlatHolonomy K A hA hreg hflat b)).TotalSpace ≃ₜ
      Complement K × SU2 :=
  principalReconstructionHomeomorph (E := ComplementCoordinates)
    (complementParallelCover K A hA hreg hflat) A (complementParallelFrame K A hA hreg hflat)
    (complementParallelFrame_mdifferentiableAt K A hA hreg hflat)
    (complementParallelFrame_mvfderiv K A hA hreg hflat)
    (complementSimplyConnectedOpenCover K) p

/-- The full original representation base frame goes to the actual identity frame. -/
theorem complementPrincipalReconstruction_baseFrame :
    (complementPrincipalReconstruction K A hA hreg hflat b p
      (⟨b, representationBaseFrame (complementSimplyConnectedOpenCover K) p
        (complementFlatHolonomy K A hA hreg hflat b)⟩ :
        (complementPrincipalBundleCore K b p (complementFlatHolonomy K A hA hreg hflat b)).TotalSpace)).2 = 1 :=
  reconstructedPrincipalValue_baseFrame (E := ComplementCoordinates)
    (complementParallelCover K A hA hreg hflat) A (complementParallelFrame K A hA hreg hflat)
    (complementParallelFrame_mdifferentiableAt K A hA hreg hflat)
    (complementParallelFrame_mvfderiv K A hA hreg hflat)
    (complementSimplyConnectedOpenCover K) p

/-- Actual continuous-linear faithful fiber equivalence on the unchanged canonical core. -/
def complementFundamentalReconstruction (x : Complement K) :
    (complementFundamentalBundleCore K b p (complementFlatHolonomy K A hA hreg hflat b)).Fiber x ≃L[ℝ]
      FundamentalFiber :=
  reconstructedFundamentalEquiv (E := ComplementCoordinates)
    (complementParallelCover K A hA hreg hflat) A (complementParallelFrame K A hA hreg hflat)
    (complementParallelFrame_mdifferentiableAt K A hA hreg hflat)
    (complementParallelFrame_mvfderiv K A hA hreg hflat)
    (complementSimplyConnectedOpenCover K) p x

/-- The exact native smooth section spaces are real-linearly equivalent by the
constructed faithful reconstruction, with genuine smoothness in both directions. -/
def complementFundamentalSmoothReconstruction :
    ContMDiffSection (𝓡 3) FundamentalFiber ∞
      (complementFundamentalBundleCore K b p (complementFlatHolonomy K A hA hreg hflat b)).Fiber ≃ₗ[ℝ]
    ContMDiffSection (𝓡 3) FundamentalFiber ∞ (Bundle.Trivial (Complement K) FundamentalFiber) :=
  reconstructedFundamentalSmoothEquiv (E := ComplementCoordinates)
    (complementParallelCover K A hA hreg hflat) A (complementParallelFrame K A hA hreg hflat)
    (complementParallelFrame_mdifferentiableAt K A hA hreg hflat)
    (complementParallelFrame_mvfderiv K A hA hreg hflat)
    (complementSimplyConnectedOpenCover K) p
    (complementParallelFrame_contMDiffAt K A hA hreg hflat)

/-- Exact identification with the original native defining connection, on genuine
native differentiable sections of the unchanged canonical associated bundle. -/
theorem complementFundamentalReconstruction_connection
    (σ : (x : Complement K) →
      (complementFundamentalBundleCore K b p (complementFlatHolonomy K A hA hreg hflat b)).Fiber x)
    {x : Complement K}
    (hσ : MDifferentiableAt (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, FundamentalFiber))
      (fun y => (⟨y, σ y⟩ :
        (complementFundamentalBundleCore K b p (complementFlatHolonomy K A hA hreg hflat b)).TotalSpace)) x)
    (v : TangentSpace (𝓡 3) x) :
    nativeFundamentalConnection (𝓡 3) A
      (fun y => complementFundamentalReconstruction K A hA hreg hflat b p y (σ y)) x v =
      complementFundamentalReconstruction K A hA hreg hflat b p x
        (complementFundamentalConnection K b p (complementFlatHolonomy K A hA hreg hflat b) σ x v) :=
  reconstructedFundamentalSection_connection (E := ComplementCoordinates)
    (complementParallelCover K A hA hreg hflat) A (complementParallelFrame K A hA hreg hflat)
    (complementParallelFrame_mdifferentiableAt K A hA hreg hflat)
    (complementParallelFrame_mvfderiv K A hA hreg hflat)
    (complementSimplyConnectedOpenCover K) p σ hσ v

end KnotHolonomy.Dots.Development.FlatCorrespondence
