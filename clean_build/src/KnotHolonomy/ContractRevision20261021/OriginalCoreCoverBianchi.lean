import KnotHolonomy.ContractRevision20261021.OriginalCoreCoverCurvature
import KnotHolonomy.ContractRevision20261020.NativeNormalCoverTensorBianchi
import KnotHolonomy.ContractRevision20261020.NativeModelTensorBianchiCoordinates

/-! The SAME original core connection and its specified native curvature
satisfy the actual scalar Bianchi equation on the FULL normal source.
Its one fixed zero/first lift supplies every coefficient; normal-axis
values come from the same C∞ polynomial, not an extra extension choice. -/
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
open KnotHolonomy.ContractRevision20261020.NativeNormalCoverLeviCivita
open KnotHolonomy.ContractRevision20261020.NativeNormalCoverCovariantTensor
open KnotHolonomy.ContractRevision20261020.NativeWeakCurvatureConstruction
open KnotHolonomy.ContractRevision20261020.NativeNormalCoverTensorBianchi
open KnotHolonomy.ContractRevision20261020.NativeModelTensorBianchiCoordinates

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : KnotHolonomy.FullContracts20261013.ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)

local instance nativeCoreCoverBianchiMeasurable : MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)
local instance nativeCoreCoverBianchiBorel : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩

/- Keep the original reference-to-model conversion on free tensor variables.
This avoids expanding the full original core polynomial during elaboration. -/
private theorem nativeReferenceCover_bianchi_scalar
    (s : Completion.Surface d) {r : ℕ} (b : Module.Basis (Fin r) ℝ AdjointModel)
    (aC : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 1 => Model 4) AdjointModel)
    (f : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Model 4) AdjointModel)
    (z : Model 4) (hf : DifferentiableAt ℝ f z)
    (hswap : ∀ X Y : Model 4, f z ![X,Y] = -f z ![Y,X])
    (hcov : ∀ X Y Z : Model 4,
      (actualReferenceCoverCovariantTensor S hS s f z ![X,Y,Z]+
        actualCommutator ASDSectors.SU2Model (aC z ![X]) (f z ![Y,Z]))-
      (actualReferenceCoverCovariantTensor S hS s f z ![Y,X,Z]+
        actualCommutator ASDSectors.SU2Model (aC z ![Y]) (f z ![X,Z]))+
      (actualReferenceCoverCovariantTensor S hS s f z ![Z,X,Y]+
        actualCommutator ASDSectors.SU2Model (aC z ![Z]) (f z ![X,Y])) = 0)
    (i j l : Fin 4) (out : Fin r) :
    fderiv ℝ (nativeModelScalarTensorCoefficient b f ![j,l] out) z (EuclideanSpace.basisFun (Fin 4) ℝ i)-
      fderiv ℝ (nativeModelScalarTensorCoefficient b f ![i,l] out) z (EuclideanSpace.basisFun (Fin 4) ℝ j)+
      fderiv ℝ (nativeModelScalarTensorCoefficient b f ![i,j] out) z (EuclideanSpace.basisFun (Fin 4) ℝ l)+
      (nativeModelCurvatureLowerCoefficient b (referenceCoverCoefficients S hS s) aC f i j l out z-
        nativeModelCurvatureLowerCoefficient b (referenceCoverCoefficients S hS s) aC f j i l out z+
        nativeModelCurvatureLowerCoefficient b (referenceCoverCoefficients S hS s) aC f l i j out z) = 0 := by
  have hD : actualReferenceCoverCovariantTensor S hS s f =
      KnotHolonomy.ContractRevision20261020.NativeModelCovariantTensor.actualModelCovariantTensor (actualAtlasCoverSmoothMetric S hS s)
        (referenceCoverCoefficients S hS s) f := rfl
  refine nativeModelCurvature_bianchi_scalar b (actualAtlasCoverSmoothMetric S hS s)
    (referenceCoverCoefficients S hS s) aC f z hf hswap ?_ i j l out
  intro X Y Z
  have h := hcov X Y Z
  rw [hD] at h
  exact h

theorem originalCoreCoverCurvature_bianchi_scalar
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
    (z : Model 4) (hz : z ∈ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
    (i j l : Fin 4) (out : Fin r) :
    let aC : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 1 => Model 4) AdjointModel :=
      originalCoreCoverTensorJet S hS s 1 k a 0
    let f := originalCoreCoverCurvature S hS s k a
    fderiv ℝ (nativeModelScalarTensorCoefficient b f ![j,l] out) z (EuclideanSpace.basisFun (Fin 4) ℝ i)-
      fderiv ℝ (nativeModelScalarTensorCoefficient b f ![i,l] out) z (EuclideanSpace.basisFun (Fin 4) ℝ j)+
      fderiv ℝ (nativeModelScalarTensorCoefficient b f ![i,j] out) z (EuclideanSpace.basisFun (Fin 4) ℝ l)+
      (nativeModelCurvatureLowerCoefficient b (referenceCoverCoefficients S hS s) aC f i j l out z-
        nativeModelCurvatureLowerCoefficient b (referenceCoverCoefficients S hS s) aC f j i l out z+
        nativeModelCurvatureLowerCoefficient b (referenceCoverCoefficients S hS s) aC f l i j out z) = 0 := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  let U : Set (Model 4) := ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart
  have hU : IsOpen U := ASDGeometry.uniformizingSource_isOpen S.completion nu (S.atlas.charts s).chart
  let aC : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 1 => Model 4) AdjointModel :=
    originalCoreCoverTensorJet S hS s 1 k a 0
  let f := originalCoreCoverCurvature S hS s k a
  let F := actualWeakCurvature S.bundle a.val.val
    (actualFirstJetTensor AdjointModel S.metricData.metric S.nativeAdjoint.val
      KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis a.val.val) Fref
  have haC : ContDiffOn ℝ ∞ aC U := (originalCoreCoverTensorJet_spec S hS s 1 k a 0).1
  have hf : ContDiffOn ℝ ∞ f U := originalCoreCoverCurvature_contDiffOn S hS s k a
  have heq := originalCoreCoverCurvature_offAxis S hS s k a Fref hFref
  have hswap (X Y : Model 4) : f z ![X,Y] = -f z ![Y,X] :=
    actualContinuousCoverTwoForm_swap S s F f hf.continuousOn heq z hz X Y
  have ha : SmoothTensor AdjointModel a.val.val := a.val.property.1
  have haeq : ∀ (w : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart)
      (v : Fin 1 → Model 4), aC w.val v = (S.atlas.charts s).fiberIsometry w
      (a.val.val (coverPoint nu (S.atlas.charts s).chart w)
        (fun l => coverTangent nu (S.atlas.charts s).chart w (v l))) :=
    originalCoreCoverTensorJet_zero_actualPullback S hS s k a
  let df : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 3 => Model 4) AdjointModel :=
    actualReferenceCoverCovariantTensor S hS s f
  have hcovNative (X Y Z : Model 4) :
      (df z ![X,Y,Z] + actualCommutator ASDSectors.SU2Model (aC z ![X]) (f z ![Y,Z])) -
      (df z ![Y,X,Z] + actualCommutator ASDSectors.SU2Model (aC z ![Y]) (f z ![X,Z])) +
      (df z ![Z,X,Y] + actualCommutator ASDSectors.SU2Model (aC z ![Z]) (f z ![X,Y])) = 0 := by
    exact actualReferenceCoverTensor_bianchi S hS q₀ s a.val.val ha Fref F hFref hF
      aC f haC hf haeq heq z hz X Y Z
  exact nativeReferenceCover_bianchi_scalar S hS s b aC f z
    ((hf.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)) hswap hcovNative i j l out

#print axioms originalCoreCoverCurvature_bianchi_scalar
end KnotHolonomy.ContractRevision20261021.OriginalCoreCoverCurvature
