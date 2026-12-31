import KnotHolonomy.Dots.Development.FlatCorrespondence.PrimitiveGlobalExactness
import KnotHolonomy.Dots.Development.FlatCorrespondence.ComplementPrimitiveCover
import KnotHolonomy.Dots.Development.FlatCorrespondence.ComplementPathChoices

/-!
# Actual-complement local Poincare forms and their native H1 obstruction

The cocycle is extracted from the actual covering of constructed local primitives.
Its zero native group-H1 class produces a genuine global smooth primitive for the
constructed actual adjoint connection. Local smoothness and symmetric derivatives
are explicit Poincare hypotheses; the native exterior-closedness bridge and
peripheral/parabolic/Hessian-domain conditions remain separate obligations.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise
open Set Topology Bundle Filter
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Dots.Development.RepresentationDeformation
namespace KnotHolonomy.Dots.Development.FlatCorrespondence

variable (K : Representative) (b : Complement K)
  (p : (x : Complement K) → Path.Homotopic.Quotient b x)
  (ρ : FundamentalGroup (Complement K) b →* SU2)

local instance : LocallyPathConnectedSpace (Complement K) := complement_locallyPathConnected K
attribute [local instance] coreFiber_topologicalAddGroup coreFiber_continuousSMul

variable (B : (x : Complement K) → TangentSpace (𝓡 3) x →L[ℝ]
  (complementAdjointBundleCore K b p ρ).Fiber x)
  (hB : ∀ i : Complement K, ContDiffOn ℝ ∞
    (coordinateBundleForm (𝓡 3) (complementAdjointBundleCore K b p ρ) i B
      (complementFlatChart K i).symm) (complementFlatChart K i).target)
  (hclosed : ∀ (i : Complement K) q, q ∈ (complementFlatChart K i).target → ∀ u v,
    fderiv ℝ (coordinateBundleForm (𝓡 3) (complementAdjointBundleCore K b p ρ) i B
      (complementFlatChart K i).symm) q u v =
    fderiv ℝ (coordinateBundleForm (𝓡 3) (complementAdjointBundleCore K b p ρ) i B
      (complementFlatChart K i).symm) q v u)


/-- The actual form gives a native group cocycle via its constructed primitive cover. -/
def complementPrimitiveCocycle : groupCohomology.cocycles₁ (adjointRep ρ) :=
  primitiveMonodromyCocycle (complementSimplyConnectedOpenCover K) p ρ
    (fun i => complementPrimitiveFunction K b p ρ i B)
    (complementPrimitiveShift_locallyConstant K b p ρ B hB hclosed)

/-- Zero of the actual native H1 obstruction yields an actual smooth global
primitive of the genuine bundle-valued one-form for the native connection. -/
theorem complementPrimitive_exact_of_H1_zero
    (h : groupCohomology.H1π (adjointRep ρ)
      (complementPrimitiveCocycle K b p ρ B hB hclosed) = 0) :
    ∃ sectionField : (x : Complement K) → (complementAdjointBundleCore K b p ρ).Fiber x,
      ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, su2)) ∞
        (fun x => (⟨x, sectionField x⟩ : (complementAdjointBundleCore K b p ρ).TotalSpace)) ∧
      ∀ x, complementAdjointConnection K b p ρ sectionField x = B x := by
  apply primitiveSmoothExact_of_H1_zero (complementSimplyConnectedOpenCover K) p ρ
    (fun i => complementPrimitiveFunction K b p ρ i B)
    (complementPrimitiveShift_locallyConstant K b p ρ B hB hclosed)
  · intro i x hx
    exact complementPrimitiveFunction_contMDiffAt K b p ρ i B (hB i) (hclosed i) hx
  · intro i x hx
    exact complementPrimitiveSection_covariantDerivative K b p ρ i B
      ((hB i).differentiableOn (by simp)) (hclosed i) hx
  · exact h

end KnotHolonomy.Dots.Development.FlatCorrespondence
