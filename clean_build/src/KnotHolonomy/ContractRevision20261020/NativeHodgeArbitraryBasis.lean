import KnotHolonomy.ContractRevision20261020.PositiveWeightNativeHodgeFrame
import KnotHolonomy.ContractRevision20261020.NativeIntrinsicTensorNorm
import Mathlib.LinearAlgebra.Determinant

/-! The original hodgeAt in an arbitrary actual tangent basis. This is
proved from the original metric frame and finite change-of-frame
identities. No smoothness of the preferred frame selector is used. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold BigOperators Matrix

namespace KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 CovariantSobolev
open NativeMetricCoordinates

section Finite
variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

theorem nativeTwoFormCoefficientPullback_one (c : Fin 6 → W) :
    actualTwoFormCoefficientPullback (1 : Matrix (Fin 4) (Fin 4) ℝ) c = c := by
  funext k
  fin_cases k <;>
    simp [actualTwoFormCoefficientPullback,ASDGeometry.pairFirst,ASDGeometry.pairSecond,
      Fin.sum_univ_succ,Matrix.one_apply]

theorem nativeTwoFormCoefficientPullback_injective
    (R S : Matrix (Fin 4) (Fin 4) ℝ) (hRS : R*S = 1) :
    Injective (actualTwoFormCoefficientPullback (W := W) R) := by
  intro c d h
  have h' := congrArg (actualTwoFormCoefficientPullback S) h
  simpa only [actualTwoFormCoefficientPullback_comp,hRS,nativeTwoFormCoefficientPullback_one] using h'

/-- Every entry is the actual alternating map in the new actual basis. -/
theorem nativeTwoForm_basis_change (A : V [⋀^Fin 2]→L[ℝ] W)
    (b e : Module.Basis (Fin 4) ℝ V) :
    actualTwoFormFrameCoefficient A e =
      actualTwoFormCoefficientPullback (b.toMatrix e) (actualTwoFormFrameCoefficient A b) := by
  have he (i : Fin 4) : e i = ∑ j : Fin 4, b.toMatrix e j i • b j := by
    simpa only [Module.Basis.toMatrix_apply] using (b.sum_repr (e i)).symm
  funext k
  change A ![e (ASDGeometry.pairFirst k),e (ASDGeometry.pairSecond k)] = _
  rw [he,he]
  exact actualTwoForm_matrix_frame_apply A b (b.toMatrix e) k

/-- Nonzero top forms have a nonzero value on any actual basis. -/
theorem nativeTopForm_basis_ne_zero
    (b : Module.Basis (Fin 4) ℝ V) (omega : V [⋀^Fin 4]→L[ℝ] ℝ)
    (homega : omega ≠ 0) : omega b ≠ 0 := by
  intro h
  have hz : omega.toAlternatingMap = 0 :=
    (AlternatingMap.map_basis_eq_zero_iff b omega.toAlternatingMap).mp h
  exact homega (ContinuousAlternatingMap.toAlternatingMap_injective hz)

end Finite

variable {K : Representative} {d : ImmersedDisk K}
  (G : Completion.Geometry d) (g : ASDGeometry.Metric G)
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The literal coefficient factor accompanying the original Hodge
operator in a specified actual tangent basis. -/
def nativeHodgeBasisVolume (q : ASDGeometry.Complement G)
    (b : Module.Basis (Fin 4) ℝ (TangentSpace (𝓡 4) q)) : ℝ :=
  nativeOrientationSign G q / (b.toMatrix (actualMetricBasis g q)).det

theorem nativeMetricBasisChange_det_ne_zero (q : ASDGeometry.Complement G)
    (b : Module.Basis (Fin 4) ℝ (TangentSpace (𝓡 4) q)) :
    (b.toMatrix (actualMetricBasis g q)).det ≠ 0 := by
  let P := b.toMatrix (actualMetricBasis g q)
  let Q := (actualMetricBasis g q).toMatrix b
  have hPQ : P*Q = 1 := Module.Basis.toMatrix_mul_toMatrix_flip b (actualMetricBasis g q)
  have hd : P.det*Q.det = 1 := by rw [← Matrix.det_mul,hPQ,Matrix.det_one]
  intro hz
  change P.det = 0 at hz
  rw [hz,zero_mul] at hd
  exact zero_ne_one hd

/-- Exact arbitrary-basis form of the original inverse-Gram Hodge
formula. Both the tensor and the metric are the original objects. -/
theorem nativeHodgeAt_basisCoefficients (q : ASDGeometry.Complement G)
    (b : Module.Basis (Fin 4) ℝ (TangentSpace (𝓡 4) q))
    (A : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] W) :
    actualTwoFormFrameCoefficient (ASDGeometry.hodgeAt G g q A) b =
      fun k => nativeHodgeBasisVolume G g q b • actualTwoFormCoefficientHodge
        (actualTwoFormCoefficientPullback ((actualMetricBilinear g q).toMatrix b)⁻¹
          (actualTwoFormFrameCoefficient A b)) k := by
  letI := G.ambientCharts; letI := G.ambientManifold
  let e := actualMetricBasis g q
  let P := b.toMatrix e
  let Q := e.toMatrix b
  have hPQ : P*Q = 1 := Module.Basis.toMatrix_mul_toMatrix_flip b e
  have hP : P.det ≠ 0 := nativeMetricBasisChange_det_ne_zero G g q b
  have hmetric : actualTwoFormFrameCoefficient (ASDGeometry.hodgeAt G g q A) e =
      fun k => nativeOrientationSign G q •
        actualTwoFormCoefficientHodge (actualTwoFormFrameCoefficient A e) k := by
    have he : (e : Fin 4 → TangentSpace (𝓡 4) q) = metricFrame g q :=
      funext (actualMetricBasis_apply g q)
    rw [he]
    exact nativeHodgeAt_metricCoefficients G g q A
  have hGram : ((actualMetricBilinear g q).toMatrix b)⁻¹ = P*Pᵀ :=
    actualMetricBasis_inverseGram g q b
  apply nativeTwoFormCoefficientPullback_injective P Q hPQ
  rw [← nativeTwoForm_basis_change (ASDGeometry.hodgeAt G g q A) b e,hmetric,
    nativeTwoForm_basis_change A b e,actualTwoFormCoefficientPullback_smul,hGram,
    actualTwoFormCoefficientPullback_hodge_inverseGram]
  funext k
  rw [smul_smul]
  change nativeOrientationSign G q • _ =
    ((nativeOrientationSign G q/P.det)*P.det) • _
  rw [div_mul_cancel₀ _ hP]

end KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
