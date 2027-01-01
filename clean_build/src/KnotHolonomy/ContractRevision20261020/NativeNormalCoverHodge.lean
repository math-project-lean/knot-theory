import KnotHolonomy.ContractRevision20261020.NativeNormalCoverSignedDensity

/-! The actual original hodgeAt, in the SAME literal normal-cover frame,
has this smooth finite matrix on the entire original uniformizing source.
The full-axis coefficients are obtained from the original orientation
and metric, while the identity with physical curvature is pointwise
off-axis. No alternate Hodge operator or cover orientation is assumed. -/
noncomputable section
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold BigOperators Matrix
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.ContractRevision20261020.NativeNormalCoverHodge
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint
open NativeNormalCoverTangentBasis NativeNormalCoverSignedDensity NativeNormalCoverMetricGram
open NativeCovariantCalculus

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)

def actualNormalCoverHodgeCoefficient (s : Completion.Surface d) (z : Model 4)
    (k l : Fin 6) : ℝ :=
  actualNormalCoverSignedDensity S s z *
    ((actualCoverMetricGram nu (S.metricData.surfaceMetrics s)
        (S.metricData.normalConnections s) z)⁻¹ (ASDGeometry.pairFirst l)
          (ASDGeometry.pairFirst (ASDGeometry.complementaryPair k)) *
      (actualCoverMetricGram nu (S.metricData.surfaceMetrics s)
        (S.metricData.normalConnections s) z)⁻¹ (ASDGeometry.pairSecond l)
          (ASDGeometry.pairSecond (ASDGeometry.complementaryPair k)) -
     (actualCoverMetricGram nu (S.metricData.surfaceMetrics s)
        (S.metricData.normalConnections s) z)⁻¹ (ASDGeometry.pairFirst l)
          (ASDGeometry.pairSecond (ASDGeometry.complementaryPair k)) *
      (actualCoverMetricGram nu (S.metricData.surfaceMetrics s)
        (S.metricData.normalConnections s) z)⁻¹ (ASDGeometry.pairSecond l)
          (ASDGeometry.pairFirst (ASDGeometry.complementaryPair k)))

include hS in
theorem actualNormalCoverHodgeCoefficient_contDiffOn (s : Completion.Surface d)
    (k l : Fin 6) :
    ContDiffOn ℝ ∞ (fun z => actualNormalCoverHodgeCoefficient S s z k l)
      (ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart) := by
  have hI (i j : Fin 4) : ContDiffOn ℝ ∞ (fun z =>
      (actualCoverMetricGram nu (S.metricData.surfaceMetrics s)
        (S.metricData.normalConnections s) z)⁻¹ i j)
      (ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart) :=
    (actualCoverInverseMetric_coefficient_contDiff nu (S.metricData.surfaceMetrics s)
      (S.metricData.normalConnections s) (hS.metric.2.1.2.1 s) i j).contDiffOn
  exact (actualNormalCoverSignedDensity_contDiffOn S hS s).mul
    (((hI _ _).mul (hI _ _)).sub ((hI _ _).mul (hI _ _)))

section Form
variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

include hS in
theorem actualHodgeAt_coverCoefficients (s : Completion.Surface d)
    (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart)
    (A : TangentSpace (𝓡 4) (coverPoint nu (S.atlas.charts s).chart z) [⋀^Fin 2]→L[ℝ] W)
    (k : Fin 6) :
    actualTwoFormFrameCoefficient
      (ASDGeometry.hodgeAt S.completion S.metricData.metric
        (coverPoint nu (S.atlas.charts s).chart z) A)
      (fun i => coverTangent nu (S.atlas.charts s).chart z
        (EuclideanSpace.basisFun (Fin 4) ℝ i)) k =
      ∑ l : Fin 6, actualNormalCoverHodgeCoefficient S s z.val k l •
        actualTwoFormFrameCoefficient A
          (fun i => coverTangent nu (S.atlas.charts s).chart z
            (EuclideanSpace.basisFun (Fin 4) ℝ i)) l := by
  have h := congrFun (nativeHodgeAt_basisCoefficients S.completion S.metricData.metric
    (coverPoint nu (S.atlas.charts s).chart z) (actualAtlasCoverTangentBasis S hS s z) A) k
  rw [actualNormalCoverSignedDensity_eq_original,actualAtlasCoverTangentBasis_gram] at h
  simpa only [actualTwoFormFrameCoefficient,actualAtlasCoverTangentBasis_apply,
    actualTwoFormCoefficientHodge,actualTwoFormCoefficientPullback,
    Finset.smul_sum,smul_smul,actualNormalCoverHodgeCoefficient] using h

include hS in
theorem actualHodgeAt_coverCoefficients_linear (s : Completion.Surface d)
    (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart)
    (A : TangentSpace (𝓡 4) (coverPoint nu (S.atlas.charts s).chart z) [⋀^Fin 2]→L[ℝ] W)
    (L : W →ₗ[ℝ] ℝ) (k : Fin 6) :
    L (actualTwoFormFrameCoefficient
      (ASDGeometry.hodgeAt S.completion S.metricData.metric
        (coverPoint nu (S.atlas.charts s).chart z) A)
      (fun i => coverTangent nu (S.atlas.charts s).chart z
        (EuclideanSpace.basisFun (Fin 4) ℝ i)) k) =
      ∑ l : Fin 6, actualNormalCoverHodgeCoefficient S s z.val k l *
        L (actualTwoFormFrameCoefficient A
          (fun i => coverTangent nu (S.atlas.charts s).chart z
            (EuclideanSpace.basisFun (Fin 4) ℝ i)) l) := by
  rw [actualHodgeAt_coverCoefficients S hS s z A k,map_sum]
  simp only [map_smul,smul_eq_mul]

end Form

include hS in
theorem actualASD_coverCoefficient_relation (s : Completion.Surface d)
    (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart)
    (F : ASDClosedGraph.TwoForm S.bundle)
    (hF : ASDClosedGraph.selfDualPart S.bundle S.metricData.metric F
      (coverPoint nu (S.atlas.charts s).chart z) = 0)
    (L : Fiber S.bundle (coverPoint nu (S.atlas.charts s).chart z) →ₗ[ℝ] ℝ) (k : Fin 6) :
    L (actualTwoFormFrameCoefficient (F (coverPoint nu (S.atlas.charts s).chart z))
      (fun i => coverTangent nu (S.atlas.charts s).chart z
        (EuclideanSpace.basisFun (Fin 4) ℝ i)) k) +
      ∑ l : Fin 6, actualNormalCoverHodgeCoefficient S s z.val k l *
        L (actualTwoFormFrameCoefficient (F (coverPoint nu (S.atlas.charts s).chart z))
          (fun i => coverTangent nu (S.atlas.charts s).chart z
            (EuclideanSpace.basisFun (Fin 4) ℝ i)) l) = 0 := by
  let q := coverPoint nu (S.atlas.charts s).chart z
  let b := fun i => coverTangent nu (S.atlas.charts s).chart z
    (EuclideanSpace.basisFun (Fin 4) ℝ i)
  let w := ![b (ASDGeometry.pairFirst k),b (ASDGeometry.pairSecond k)]
  have heval : (1/2 : ℝ) • ((F q) w +
      (ASDGeometry.hodgeAt S.completion S.metricData.metric q (F q)) w) = 0 := by
    have h := congrArg (fun T : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] Fiber S.bundle q => T w) hF
    exact h
  have hsum : (F q) w + (ASDGeometry.hodgeAt S.completion S.metricData.metric q (F q)) w = 0 := by
    have h := congrArg (fun t : Fiber S.bundle q => (2 : ℝ) • t) heval
    simpa only [smul_smul,smul_zero,
      show (2 : ℝ) * (1/2) = 1 by norm_num,one_smul] using h
  have hv := congrArg L hsum
  rw [map_add,map_zero] at hv
  change L (actualTwoFormFrameCoefficient (F q) b k) +
    L (actualTwoFormFrameCoefficient (ASDGeometry.hodgeAt S.completion S.metricData.metric q (F q)) b k) = 0 at hv
  rw [actualHodgeAt_coverCoefficients_linear S hS s z (F q) L k] at hv
  exact hv

#print axioms actualNormalCoverHodgeCoefficient_contDiffOn
#print axioms actualHodgeAt_coverCoefficients
#print axioms actualASD_coverCoefficient_relation

end KnotHolonomy.ContractRevision20261020.NativeNormalCoverHodge
