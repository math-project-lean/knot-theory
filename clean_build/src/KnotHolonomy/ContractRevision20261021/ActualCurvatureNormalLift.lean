import KnotHolonomy.ContractRevision20261021.ActualSolutionASD
import KnotHolonomy.ContractRevision20261020.NativeNormalCurvaturePolynomial
import KnotHolonomy.ContractRevision20261020.NativeCanonicalNormalTensor
import KnotHolonomy.ContractRevision20261020.NativeModelCurvatureAlternation
import KnotHolonomy.ContractRevision20261020.NativeNormalCoverAEGlobal
import KnotHolonomy.ContractRevision20261020.NativeNormalCoverHodge
import KnotHolonomy.ContractRevision20261020.NativeFiniteCoefficientAction

/-!
The actual full normal-cover curvature of the SAME E21 solution. Its zero
and first tensors are the literal normal pullbacks of that solution's one
canonical weak family. Its reference tensor comes from the same actual
cover connection and the same represented reference curvature.

The off-axis identity holds on every tangent tuple. The full-source Hodge
equation follows from the already proved physical ASD statement through
the original measure law. No old Solution, old-vector MemLp or extra ASD
input is used. Full-source Bianchi, H2/H3 regularity and a continuous axis
representative remain separate obligations. SOURCE CANDIDATE.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold BigOperators

namespace KnotHolonomy.ContractRevision20261021.ActualCurvatureNormalLift
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint
open KnotHolonomy.ContractRevision20261021.ActualSolutionCurvature
open KnotHolonomy.ContractRevision20261021.ActualSolutionASD
open KnotHolonomy.ContractRevision20261020.NativeCanonicalNormalTensor
open KnotHolonomy.ContractRevision20261020.NativeNormalCurvaturePolynomial
open KnotHolonomy.ContractRevision20261020.NativeModelCurvaturePolynomial
open KnotHolonomy.ContractRevision20261020.NativeModelScalarCoordinates
open KnotHolonomy.ContractRevision20261020.NativeCoverCoefficientCurvature
open KnotHolonomy.ContractRevision20261020.NativeReferenceCoverCurvature
open KnotHolonomy.ContractRevision20261020.NativeNormalCoverHodge
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus

private theorem actualTwoForm_pullback_scalar
    {X W : Type*} [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]
    [AddCommGroup W] [Module ℝ W] [TopologicalSpace W]
    {r : ℕ} (b : Module.Basis (Fin r) ℝ AdjointModel)
    (I : W →L[ℝ] AdjointModel) (V : Model 4 →L[ℝ] X)
    (F : X [⋀^Fin 2]→L[ℝ] W)
    (f : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Model 4) AdjointModel)
    (heq : ∀ v, f v = I (F (fun j => V (v j))))
    (out : Fin r) (k : Fin 6) :
    b.repr (f ![EuclideanSpace.basisFun (Fin 4) ℝ (ASDGeometry.pairFirst k),
      EuclideanSpace.basisFun (Fin 4) ℝ (ASDGeometry.pairSecond k)]) out =
      ((b.coord out).comp I.toLinearMap)
        (actualTwoFormFrameCoefficient F (fun i => V (EuclideanSpace.basisFun (Fin 4) ℝ i)) k) := by
  rw [heq]
  have hv : (fun j => V ((![EuclideanSpace.basisFun (Fin 4) ℝ (ASDGeometry.pairFirst k),
      EuclideanSpace.basisFun (Fin 4) ℝ (ASDGeometry.pairSecond k)] : Fin 2 → Model 4) j)) =
      ![V (EuclideanSpace.basisFun (Fin 4) ℝ (ASDGeometry.pairFirst k)),
        V (EuclideanSpace.basisFun (Fin 4) ℝ (ASDGeometry.pairSecond k))] := by
    funext j
    fin_cases j <;> rfl
  rw [hv]
  rfl

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)

local instance : MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)
local instance : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩

/-- The same physical polynomial in the original actual normal frame.
This definition selects no additional physical curvature witness. -/
def actualCoverCurvature (s : Completion.Surface d)
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S) :
    Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Model 4) AdjointModel :=
  nativeModelWeakCurvature
    (nativeNormalTensorPullback S s (canonicalBackground S hS u.val))
    (nativeNormalTensorPullback S s (canonicalDerivative S hS u.val))
    (recoveredCoverTensor (referenceCoverCoefficients S hS s))

/-- Pointwise identification with the F already used for representation,
physical ASD and scalar energy; it holds at every off-axis point. -/
theorem actualCoverCurvature_offAxis (s : Completion.Surface d)
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
    ∀ (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart)
      (v : Fin 2 → Model 4),
      actualCoverCurvature S hS s u z.val v = (S.atlas.charts s).fiberIsometry z
        (actualCurvature S hS u (coverPoint nu (S.atlas.charts s).chart z)
          (fun j => coverTangent nu (S.atlas.charts s).chart z (v j))) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  intro z v
  exact nativeModelWeakCurvature_actualPullback S.bundle (S.atlas.charts s)
    (canonicalBackground S hS u.val) (canonicalDerivative S hS u.val) (referenceCurvature S u)
    (nativeNormalTensorPullback S s (canonicalBackground S hS u.val))
    (nativeNormalTensorPullback S s (canonicalDerivative S hS u.val))
    (recoveredCoverTensor (referenceCoverCoefficients S hS s))
    (nativeNormalTensorPullback_offAxis S s (canonicalBackground S hS u.val))
    (nativeNormalTensorPullback_offAxis S s (canonicalDerivative S hS u.val))
    (recoveredReferenceCoverTensor_eq S.bundle (S.atlas.charts s) S.adjoint S.reference
      S.nativeAdjoint (referenceCoverCoefficients S hS s)
      (referenceCoverCoefficients_condition S hS s) (referenceCurvature S u)
      (referenceCurvature_represents S u)) z v

theorem actualCoverCurvature_coefficient_diagonal (s : Completion.Surface d)
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S)
    {r : ℕ} (b : Module.Basis (Fin r) ℝ AdjointModel) (i : Fin 4) (out : Fin r) (z : Model 4) :
    nativeModelScalarTensorCoefficient b (actualCoverCurvature S hS s u) ![i,i] out z = 0 := by
  rw [nativeModelScalarTensorCoefficient_pair]
  unfold actualCoverCurvature
  rw [nativeModelWeakCurvature_recovered_self, map_zero]
  rfl

theorem actualCoverCurvature_coefficient_skew (s : Completion.Surface d)
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S)
    {r : ℕ} (b : Module.Basis (Fin r) ℝ AdjointModel) (i j : Fin 4) (out : Fin r) (z : Model 4) :
    nativeModelScalarTensorCoefficient b (actualCoverCurvature S hS s u) ![i,j] out z =
      -nativeModelScalarTensorCoefficient b (actualCoverCurvature S hS s u) ![j,i] out z := by
  rw [nativeModelScalarTensorCoefficient_pair, nativeModelScalarTensorCoefficient_pair]
  unfold actualCoverCurvature
  rw [nativeModelWeakCurvature_recovered_swap, map_neg]
  rfl

/-- The actual normal Hodge equation is derived on the full source from
the same physical ASD theorem and the original exact measure law. -/
theorem actualCoverCurvature_asd_coefficients
    (q₀ : ASDGeometry.Complement S.completion) (s : Completion.Surface d)
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S)
    {r : ℕ} (b : Module.Basis (Fin r) ℝ AdjointModel) (out : Fin r) :
    let f := actualCoverCurvature S hS s u
    let c : Model 4 → Fin 6 → ℝ := fun z k => nativeModelScalarTensorCoefficient b f
      ![ASDGeometry.pairFirst k, ASDGeometry.pairSecond k] out z
    ∀ᵐ z ∂volume, z ∈ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart →
      c z + nativeCoefficientMatrixAction (actualNormalCoverHodgeCoefficient S s z) (c z) = 0 := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  let F := actualCurvature S hS u
  let f := actualCoverCurvature S hS s u
  have hphysical : ∀ᵐ q ∂S.measure, ASDClosedGraph.selfDualPart S.bundle S.metricData.metric F q = 0 :=
    actualCurvature_asd S hS u
  have hpull := nativeNormalCover_ae_source S hS q₀ s
    (fun q => ASDClosedGraph.selfDualPart S.bundle S.metricData.metric F q = 0) hphysical
  filter_upwards [hpull] with z hz
  intro hzU
  obtain ⟨hzO, hASD⟩ := hz hzU
  let zz : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart := ⟨z, hzO⟩
  let q := coverPoint nu (S.atlas.charts s).chart zz
  let I : Fiber S.bundle q →L[ℝ] AdjointModel :=
    ((S.atlas.charts s).fiberIsometry zz).toContinuousLinearEquiv.toContinuousLinearMap
  let V : Model 4 →L[ℝ] TangentSpace (𝓡 4) q := coverTangent nu (S.atlas.charts s).chart zz
  let L : Fiber S.bundle q →ₗ[ℝ] ℝ := (b.coord out).comp I.toLinearMap
  have hfv (v : Fin 2 → Model 4) : f z v = I (F q (fun j => V (v j))) :=
    actualCoverCurvature_offAxis S hS s u zz v
  have hcoord (k : Fin 6) : nativeModelScalarTensorCoefficient b f
      ![ASDGeometry.pairFirst k, ASDGeometry.pairSecond k] out z =
      L (actualTwoFormFrameCoefficient (F q)
        (fun i => V (EuclideanSpace.basisFun (Fin 4) ℝ i)) k) := by
    rw [nativeModelScalarTensorCoefficient_pair]
    exact actualTwoForm_pullback_scalar b I V (F q) (f z) hfv out k
  apply funext
  intro k
  change nativeModelScalarTensorCoefficient b f ![ASDGeometry.pairFirst k, ASDGeometry.pairSecond k] out z +
    (∑ l : Fin 6, actualNormalCoverHodgeCoefficient S s z k l *
      nativeModelScalarTensorCoefficient b f ![ASDGeometry.pairFirst l, ASDGeometry.pairSecond l] out z) = 0
  have h := actualASD_coverCoefficient_relation S hS s zz F hASD L k
  simp only [hcoord]
  exact h

#print axioms actualCoverCurvature
#print axioms actualCoverCurvature_offAxis
#print axioms actualCoverCurvature_coefficient_diagonal
#print axioms actualCoverCurvature_coefficient_skew
#print axioms actualCoverCurvature_asd_coefficients
end KnotHolonomy.ContractRevision20261021.ActualCurvatureNormalLift
