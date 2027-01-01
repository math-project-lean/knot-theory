import KnotHolonomy.ContractRevision20261021.OriginalCoreCoverBianchi
import KnotHolonomy.ContractRevision20261020.NativeLocalSmoothBianchiTests

/-! Genuine compact Bianchi tests for the SAME full-cover curvature of
each original smooth core connection. The actual normal axis is included
in the open source; no punctured-test restriction is added. -/
/-! E21 SOURCE CANDIDATE. The original smooth actual geometry and physical
curvature equations are retained. Only the core carrier and its single
chosen full-cover lift use the E21 namespace. No old-vector MemLp or
old-core conversion is called. Any explicit smooth CurvatureRepresents
premise below is to be supplied by the SAME adopted E21 nonlinear graph
core sequence, not added to a Raw input or to the final contract. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold BigOperators

namespace KnotHolonomy.ContractRevision20261021.OriginalCoreCoverCurvature
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint CovariantSobolev
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ContractRevision20261020.NativeFirstJetCurvature
open KnotHolonomy.ContractRevision20261021.OriginalCoreCoverJets
open KnotHolonomy.ContractRevision20261020.NativeModelCurvaturePolynomial
open KnotHolonomy.ContractRevision20261020.NativeModelScalarCoordinates
open KnotHolonomy.ContractRevision20261020.NativeCoverCoefficientCurvature
open KnotHolonomy.ContractRevision20261020.NativeWeakCurvatureConstruction

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : KnotHolonomy.FullContracts20261013.ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)

local instance nativeCoreCoverBianchiTestsMeasurable : MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)
local instance nativeCoreCoverBianchiTestsBorel : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩

theorem originalCoreCoverCurvature_bianchi_test_identity
    (q₀ : ASDGeometry.Complement S.completion) (s : Completion.Surface d) (k : ℕ)
    (a : KnotHolonomy.ContractRevision20261021.ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint 1 k)
    (Fref : ASDClosedGraph.TwoForm S.bundle)
    (hFref : ASDClosedGraph.CurvatureRepresents S.bundle S.reference.val.val Fref)
    (hF : letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
      letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
      ASDClosedGraph.CurvatureRepresents S.bundle (addToConnection S.bundle S.reference.val.val a.val.val)
        (actualWeakCurvature S.bundle a.val.val
          (actualFirstJetTensor AdjointModel S.metricData.metric S.nativeAdjoint.val
            KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis a.val.val) Fref))
    {r : ℕ} (b : Module.Basis (Fin r) ℝ AdjointModel)
    (i j l : Fin 4) (out : Fin r) (test : Model 4 → ℝ)
    (htest : ContDiff ℝ ∞ test) (hsupp : HasCompactSupport test)
    (hsub : tsupport test ⊆ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart) :
    let aC : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 1 => Model 4) AdjointModel :=
      originalCoreCoverTensorJet S hS s 1 k a 0
    let f := originalCoreCoverCurvature S hS s k a;
    -(∫ z, nativeModelScalarTensorCoefficient b f ![j,l] out z*
        fderiv ℝ test z (EuclideanSpace.basisFun (Fin 4) ℝ i))+
      (∫ z, nativeModelScalarTensorCoefficient b f ![i,l] out z*
        fderiv ℝ test z (EuclideanSpace.basisFun (Fin 4) ℝ j))-
      (∫ z, nativeModelScalarTensorCoefficient b f ![i,j] out z*
        fderiv ℝ test z (EuclideanSpace.basisFun (Fin 4) ℝ l)) =
        ∫ z, nativeModelCurvatureBianchiSource b (referenceCoverCoefficients S hS s)
          aC f i j l out z*test z := by
  let U : Set (Model 4) := ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart
  let aC : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 1 => Model 4) AdjointModel :=
    originalCoreCoverTensorJet S hS s 1 k a 0
  let f := originalCoreCoverCurvature S hS s k a
  let fc : Fin 4 → Fin 4 → Model 4 → ℝ := fun v w =>
    nativeModelScalarTensorCoefficient b f ![v,w] out
  let gc : Fin 4 → Fin 4 → Fin 4 → Model 4 → ℝ := fun t v w =>
    nativeModelCurvatureBianchiSource b (referenceCoverCoefficients S hS s) aC f t v w out
  have hf (v w : Fin 4) : ContDiffOn ℝ ∞ (fc v w) U :=
    nativeModelScalarTensorCoefficient_contDiffOn b U f
      (originalCoreCoverCurvature_contDiffOn S hS s k a) ![v,w] out
  have heq (z : Model 4) (hz : z ∈ U) (t v w : Fin 4) :
      fderiv ℝ (fc v w) z (EuclideanSpace.basisFun (Fin 4) ℝ t)-
        fderiv ℝ (fc t w) z (EuclideanSpace.basisFun (Fin 4) ℝ v)+
        fderiv ℝ (fc t v) z (EuclideanSpace.basisFun (Fin 4) ℝ w) = gc t v w z := by
    have h := originalCoreCoverCurvature_bianchi_scalar S hS q₀ s k a Fref hFref hF
      b z hz t v w out
    change (fderiv ℝ (fc v w) z (EuclideanSpace.basisFun (Fin 4) ℝ t)-
      fderiv ℝ (fc t w) z (EuclideanSpace.basisFun (Fin 4) ℝ v)+
      fderiv ℝ (fc t v) z (EuclideanSpace.basisFun (Fin 4) ℝ w))+
      (nativeModelCurvatureLowerCoefficient b (referenceCoverCoefficients S hS s) aC f t v w out z-
        nativeModelCurvatureLowerCoefficient b (referenceCoverCoefficients S hS s) aC f v t w out z+
        nativeModelCurvatureLowerCoefficient b (referenceCoverCoefficients S hS s) aC f w t v out z) = 0 at h
    exact eq_neg_iff_add_eq_zero.mpr h
  exact nativeLocalSmooth_bianchi_test_identity U
    (ASDGeometry.uniformizingSource_isOpen S.completion nu (S.atlas.charts s).chart)
    fc gc hf heq i j l test htest hsupp hsub

#print axioms originalCoreCoverCurvature_bianchi_test_identity
end KnotHolonomy.ContractRevision20261021.OriginalCoreCoverCurvature
