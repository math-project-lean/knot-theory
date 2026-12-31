import KnotHolonomy.Dots.Development.FlatCorrespondence.CocycleDeRhamRealization
import KnotHolonomy.Dots.Development.FlatCorrespondence.ComplementDeRhamReconstruction

/-! Exact smooth native degree-one comparison for the original actual flat connection. -/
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

local instance originalEquivalenceComplement_locallyPathConnected : LocallyPathConnectedSpace (Complement K) :=
  complement_locallyPathConnected K

/-- The original actual smooth flat connection's literal native closed/exact
quotient is real-linearly equivalent to genuine H1 of its recovered full-SU2
representation. This uses the constructed smooth realization in the reverse direction. -/
def complementOriginalNativeDeRhamEquivGroupH1 :
    ComplementOriginalNativeDeRhamH1 K A hA hreg ≃ₗ[ℝ]
      groupCohomology.H1 (adjointRep (complementFlatHolonomy K A hA hreg hflat b)) :=
  (complementNativeDeRhamReconstruction K A hA hreg hflat b p).symm.trans
    (complementNativeDeRhamEquivGroupH1 K b p (complementFlatHolonomy K A hA hreg hflat b))

/-- Its forward map is literally the already constructed original comparison,
so the new equivalence does not replace that native geometric obstruction map. -/
theorem complementOriginalNativeDeRhamEquivGroupH1_toLinearMap :
    (complementOriginalNativeDeRhamEquivGroupH1 K A hA hreg hflat b p).toLinearMap =
      complementOriginalDeRhamToGroupH1 K A hA hreg hflat b p := rfl

include p in
/-- Exact real dimension transfer on the smooth native quotient. Actual
singular fixed-cone or Hessian-domain identification is an additional theorem. -/
theorem complementOriginalNativeDeRham_finrank :
    Module.finrank ℝ (ComplementOriginalNativeDeRhamH1 K A hA hreg) =
      Module.finrank ℝ (groupCohomology.H1
        (adjointRep (complementFlatHolonomy K A hA hreg hflat b))) :=
  (complementOriginalNativeDeRhamEquivGroupH1 K A hA hreg hflat b p).finrank_eq

end KnotHolonomy.Dots.Development.FlatCorrespondence
