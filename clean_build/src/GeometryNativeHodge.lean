import GeometrySourceFrame
import GeometryIntrinsicMetric

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096
open Set Function
open scoped ContDiff Topology BigOperators Matrix
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P038Geometry
open KnotHolonomy.ContractRevision20261109.SourcePositiveMetricGram
section Native
universe u
variable {M : Type u} [TopologicalSpace M] {A : NativeAtlasData M}
  (g : NativeMetricData A) (i : A.Chart)

def actualTangentFrameCLE (z : A.Model) : A.Model ≃L[ℝ] A.Model :=
  (coframeField (A.domain i) (g.tensor i) (g.symmetric i) (g.positive i)
    (EuclideanSpace.basisFun (Fin A.dimension) ℝ).toBasis z).symm

def actualTangentBasis (z : A.Model) : Module.Basis (Fin A.dimension) ℝ A.Model :=
  (EuclideanSpace.basisFun (Fin A.dimension) ℝ).toBasis.map
    (actualTangentFrameCLE g i z).toLinearEquiv

theorem actualTangentBasis_on (z : A.Model) (hz : z ∈ A.domain i) :
    actualTangentBasis g i z =
      metricUnitBasis (g.tensor i z) (g.symmetric i z hz) (g.positive i z hz)
        (EuclideanSpace.basisFun (Fin A.dimension) ℝ).toBasis := by
  ext j : 1
  change (coframeField (A.domain i) (g.tensor i) (g.symmetric i) (g.positive i)
    (EuclideanSpace.basisFun (Fin A.dimension) ℝ).toBasis z).symm
      (EuclideanSpace.basisFun (Fin A.dimension) ℝ j) = _
  rw [coframeField_inverse_basis (A.domain i) (g.tensor i) (g.symmetric i) (g.positive i)
    (EuclideanSpace.basisFun (Fin A.dimension) ℝ).toBasis z hz j]
  change actualTangentFrame g i z j = _
  rw [actualTangentFrame_on g i z hz, metricUnitBasis_apply]

theorem actualTangentBasis_metricGram (z : A.Model) (hz : z ∈ A.domain i) :
    metricGram (actualTangentBasis g i z) (g.tensor i z) = 1 := by
  ext j k
  rw [actualTangentBasis_on g i z hz]
  change g.tensor i z (metricUnitBasis _ _ _ _ j) (metricUnitBasis _ _ _ _ k) = _
  simp only [metricUnitBasis_apply, metricUnitFrame_orthonormal, Matrix.one_apply]

theorem actualTangentFrameCLE_det_pos (z : A.Model) (hz : z ∈ A.domain i) :
    0 < ((EuclideanSpace.basisFun (Fin A.dimension) ℝ).toBasis.toMatrix
      (actualTangentBasis g i z)).det := by
  rw [actualTangentBasis_on g i z hz]
  have hm : (EuclideanSpace.basisFun (Fin A.dimension) ℝ).toBasis.toMatrix
      (metricUnitBasis (g.tensor i z) (g.symmetric i z hz) (g.positive i z hz)
        (EuclideanSpace.basisFun (Fin A.dimension) ℝ).toBasis) =
      (EuclideanSpace.basisFun (Fin A.dimension) ℝ).toBasis.toMatrix
        (metricUnitFrame (g.tensor i z) (g.symmetric i z hz) (g.positive i z hz)
          (EuclideanSpace.basisFun (Fin A.dimension) ℝ).toBasis) := by
    ext j k
    simp only [Module.Basis.toMatrix_apply, metricUnitBasis_apply]
  rw [hm]
  exact metricUnitFrame_det_pos (g.tensor i z) (g.symmetric i z hz) (g.positive i z hz)
      (EuclideanSpace.basisFun (Fin A.dimension) ℝ).toBasis

end Native

open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.FullContracts20261013.ASDGeometry

theorem coefficientPullback_identity {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] (c : Fin 6 → V) :
    actualTwoFormCoefficientPullback (1 : Matrix (Fin 4) (Fin 4) ℝ) c = c := by
  funext k
  fin_cases k <;>
    norm_num [actualTwoFormCoefficientPullback, Fin.sum_univ_succ, pairFirst, pairSecond, Matrix.one_apply]

section Original
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open KnotHolonomy.ContractRevision20261110.SourceActualTwoCapGluing001
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open P026OriginalContext GG28Construction P026Hodge P030ExactHodge
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S) (anchor : Circle) (hn : 0 < n)
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
variable (Q : C0 x d n S hn anchor)
local notation "A" => Q.D7.native
local notation "F" => selectedFibre x d n S hS hAb anchor hn Q.D7
local notation "H" => originalSelectedHodge x d n S hS hAb anchor hn Q

/-- Actual original star in the newly constructed smooth oriented frame. -/
theorem originalHodge_smoothFrame (i : (A).Chart) (z : E4) (hz : z ∈ (A).domain i)
    (T : NativeAlternating 4 2 (F i)) :
    actualTwoFormFrameCoefficient ((H).star i z T) (actualTangentBasis Q.D8.metric i z) =
      actualTwoFormCoefficientHodge
        (actualTwoFormFrameCoefficient T (actualTangentBasis Q.D8.metric i z)) := by
  have hd : 0 < (baseMatrix (selectedBasis x d n S hn Q.D7)
      (actualTangentFrameCLE Q.D8.metric i z)).det := by
    have he : baseMatrix (selectedBasis x d n S hn Q.D7) (actualTangentFrameCLE Q.D8.metric i z) =
        (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.toMatrix (actualTangentBasis Q.D8.metric i z) := by
      ext a b
      simp only [baseMatrix, selectedBasis, actualTangentBasis,
        LinearMap.toMatrix_apply, Module.Basis.toMatrix_apply, Module.Basis.map_apply,
        ContinuousLinearEquiv.coe_coe, ContinuousLinearMap.coe_coe, ContinuousLinearEquiv.coe_toLinearEquiv]
      rfl
    rw [he]
    exact actualTangentFrameCLE_det_pos Q.D8.metric i z hz
  have h := originalHodge_orientedFrame_coefficients x d n S hS hAb anchor hn Q
    i z (actualTangentFrameCLE Q.D8.metric i z) hd T
  change actualTwoFormFrameCoefficient ((H).star i z T) (actualTangentBasis Q.D8.metric i z) =
    tensorHodgeCoefficients (actualTangentBasis Q.D8.metric i z) (Q.D8.metric.tensor i z) T at h
  have hg : P026Hodge.metricGram (actualTangentBasis Q.D8.metric i z)
      (Q.D8.metric.tensor i z) = 1 := by
    have he : P026Hodge.metricGram (actualTangentBasis Q.D8.metric i z)
        (Q.D8.metric.tensor i z) = SourcePositiveMetricGram.metricGram
          (actualTangentBasis Q.D8.metric i z) (Q.D8.metric.tensor i z) := by
      ext j k
      simp only [P026Hodge.metricGram, LinearMap.BilinForm.toMatrix_apply,
        ContinuousLinearMap.toBilinForm_apply, SourcePositiveMetricGram.metricGram]
      rfl
    rw [he]
    exact actualTangentBasis_metricGram Q.D8.metric i z hz
  unfold tensorHodgeCoefficients at h
  rw [hg] at h
  rw [h]
  unfold P026Hodge.inverseGramHodge
  funext k
  simp only [Matrix.det_one, inv_one, Real.sqrt_one, one_smul, coefficientPullback_identity]
  rfl

end Original
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P038Geometry
