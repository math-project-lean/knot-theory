import KnotHolonomy.ContractRevision20261020.NativeEndParameterGeometry
import KnotHolonomy.ContractRevision20261020.NativeMetricPullbackTensorNorm
import KnotHolonomy.ContractRevision20261020.NativeHodgeSignedDensity

/-! The original outward time and the SAME native patched-cone spatial
frame form an orthonormal basis for the actual product-end metric.
The original four-dimensional orientation sign is retained explicitly. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold BigOperators Matrix InnerProductSpace

namespace KnotHolonomy.ContractRevision20261020.NativeProductEndTangentBasis
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 CovariantSobolev
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Dots.Development.ImmersedCobordism
open NativeEndParameterGeometry NativeMetricPullbackTensorNorm
open NativeCovariantCalculus NativeMetricCoordinates

variable {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d)
  (nu : ℕ) (z₀ : Circle) (side : Bool) (p : UnitS3 × Completion.PositiveTime)
  (hp : ASDGeometry.openEndMap (d := d) side p ∉ range (Completion.surfaceMap d))

/-- Index zero is the literal outward-time vector.  The other vectors
are the actual native three-dimensional patched-cone orthonormal frame. -/
def actualProductEndSourceFrame (i : Fin 4) : TangentSpace Completion.ambientEndModel p :=
  Fin.cases (0,1) (fun j =>
    ((mfderiv (𝓡 3) (𝓡 3)
      (Subtype.val : KnotHolonomy.Family.KnotComplement.Complement
        (ASDGeometry.endKnot (K := K) side) → UnitS3)
      (ASDGeometry.endBoundaryPoint G side p hp))
      (patchedConeFrame (ASDGeometry.endKnot (K := K) side) (nu : ℝ) z₀
        (ASDGeometry.endBoundaryPoint G side p hp) j),0)) i

def actualProductEndFrame (i : Fin 4) :
    TangentSpace (𝓡 4) (ASDGeometry.endPoint G side p hp) :=
  ASDGeometry.endVector G side p hp (actualProductEndSourceFrame G nu z₀ side p hp i)

theorem actualProductEndSourceFrame_spatial_zero :
    ASDGeometry.endSpatialVector G side p hp
      (actualProductEndSourceFrame G nu z₀ side p hp 0) = 0 := by
  change (mfderiv (𝓡 3) (𝓡 3)
    (Subtype.val : KnotHolonomy.Family.KnotComplement.Complement
      (ASDGeometry.endKnot (K := K) side) → UnitS3)
    (ASDGeometry.endBoundaryPoint G side p hp)).inverse 0 = 0
  exact map_zero _

theorem actualProductEndSourceFrame_spatial_succ (i : Fin 3) :
    ASDGeometry.endSpatialVector G side p hp
      (actualProductEndSourceFrame G nu z₀ side p hp i.succ) =
        patchedConeFrame (ASDGeometry.endKnot (K := K) side) (nu : ℝ) z₀
          (ASDGeometry.endBoundaryPoint G side p hp) i := by
  exact (boundaryInclusion_isInvertible (ASDGeometry.endKnot (K := K) side)
    (ASDGeometry.endBoundaryPoint G side p hp)).inverse_apply_self _

private theorem nativePatchedConeInner_zero_left
    (L : Representative) (r : ℝ) (q : KnotHolonomy.Family.KnotComplement.Complement L)
    (v : TangentSpace (𝓡 3) q) : patchedConeInner L r q 0 v = 0 := by
  simpa only [zero_smul,zero_mul] using patchedConeInner_smul_left L r 0 q v v

private theorem nativePatchedConeInner_zero_right
    (L : Representative) (r : ℝ) (q : KnotHolonomy.Family.KnotComplement.Complement L)
    (v : TangentSpace (𝓡 3) q) : patchedConeInner L r q v 0 = 0 := by
  rw [patchedConeInner_symmetric]
  exact nativePatchedConeInner_zero_left L r q v

variable (D : ASDGeometry.MetricData G) (hD : ASDGeometry.MetricConditions G nu D)
  (ht : 1 < p.2.val)

include hD ht in
theorem actualProductEndFrame_metric (i j : Fin 4) :
    D.metric.tensor (ASDGeometry.endPoint G side p hp)
      (actualProductEndFrame G nu z₀ side p hp i)
      (actualProductEndFrame G nu z₀ side p hp j) = if i = j then 1 else 0 := by
  rw [actualProductEndFrame,actualProductEndFrame,hD.2.2 side p ht hp]
  have hnu : (nu : ℝ) ≠ 0 := by exact_mod_cast hD.1.ne'
  refine Fin.cases ?_ (fun i => ?_) i
  · refine Fin.cases ?_ (fun j => ?_) j
    · rw [actualProductEndSourceFrame_spatial_zero]
      simp only [actualProductEndSourceFrame,Fin.cases_zero,Prod.snd,
        nativePatchedConeInner_zero_left,mul_one,add_zero,ite_true]
    · rw [actualProductEndSourceFrame_spatial_zero,actualProductEndSourceFrame_spatial_succ]
      simp only [actualProductEndSourceFrame,Fin.cases_zero,Fin.cases_succ,Prod.snd,
        nativePatchedConeInner_zero_left,mul_zero,zero_add,
        Ne.symm (Fin.succ_ne_zero j),ite_false]
  · refine Fin.cases ?_ (fun j => ?_) j
    · rw [actualProductEndSourceFrame_spatial_succ,actualProductEndSourceFrame_spatial_zero]
      simp only [actualProductEndSourceFrame,Fin.cases_zero,Fin.cases_succ,Prod.snd,
        nativePatchedConeInner_zero_right,zero_mul,zero_add,Fin.succ_ne_zero,ite_false]
    · rw [actualProductEndSourceFrame_spatial_succ,actualProductEndSourceFrame_spatial_succ]
      simp only [actualProductEndSourceFrame,Fin.cases_succ,Prod.snd,zero_mul,zero_add,
        patchedConeFrame_inner _ hnu,Fin.succ_inj]

/-- The coefficient map has these actual four physical frame values. -/
def actualProductEndTangent : Model 4 →ₗ[ℝ]
    TangentSpace (𝓡 4) (ASDGeometry.endPoint G side p hp) :=
  (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.constr ℝ
    (actualProductEndFrame G nu z₀ side p hp)

theorem actualProductEndTangent_basis (i : Fin 4) :
    actualProductEndTangent G nu z₀ side p hp (EuclideanSpace.basisFun (Fin 4) ℝ i) =
      actualProductEndFrame G nu z₀ side p hp i := by
  exact (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.constr_basis ℝ _ i

include hD ht in
theorem actualProductEndTangent_inner (v w : Model 4) :
    D.metric.tensor (ASDGeometry.endPoint G side p hp)
      (actualProductEndTangent G nu z₀ side p hp v)
      (actualProductEndTangent G nu z₀ side p hp w) = ⟪v,w⟫_ℝ := by
  have hexp (x : Model 4) : actualProductEndTangent G nu z₀ side p hp x =
      ∑ i : Fin 4, x i • actualProductEndFrame G nu z₀ side p hp i := by
    have hx : (∑ i : Fin 4, x i • EuclideanSpace.basisFun (Fin 4) ℝ i) = x := by
      simpa only [EuclideanSpace.basisFun_repr] using
        (EuclideanSpace.basisFun (Fin 4) ℝ).sum_repr x
    rw [← hx,map_sum]
    simp only [map_smul,actualProductEndTangent_basis]
    rw [hx]
  rw [hexp v,hexp w]
  simp only [map_sum,map_smul,ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.smul_apply,smul_eq_mul,Finset.mul_sum,
    actualProductEndFrame_metric G nu z₀ side p hp D hD ht]
  simp [PiLp.inner_apply,Real.inner_apply,mul_comm]

include D hD ht in
theorem actualProductEndTangent_bijective :
    Bijective (actualProductEndTangent G nu z₀ side p hp) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  apply actualMetricPullback_bijective_of_positive D.metric
    (ASDGeometry.endPoint G side p hp) (actualProductEndTangent G nu z₀ side p hp)
  intro v hv
  rw [actualProductEndTangent_inner G nu z₀ side p hp D hD ht]
  exact real_inner_self_pos.mpr hv

def actualProductEndTangentBasis :
    Module.Basis (Fin 4) ℝ (TangentSpace (𝓡 4) (ASDGeometry.endPoint G side p hp)) :=
  (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.map
    (LinearEquiv.ofBijective (actualProductEndTangent G nu z₀ side p hp)
      (actualProductEndTangent_bijective G nu z₀ side p hp D hD ht))

theorem actualProductEndTangentBasis_apply (i : Fin 4) :
    actualProductEndTangentBasis G nu z₀ side p hp D hD ht i =
      actualProductEndFrame G nu z₀ side p hp i :=
  actualProductEndTangent_basis G nu z₀ side p hp i

theorem actualProductEndTangentBasis_gram :
    (actualMetricBilinear D.metric (ASDGeometry.endPoint G side p hp)).toMatrix
      (actualProductEndTangentBasis G nu z₀ side p hp D hD ht) = 1 := by
  ext i j
  rw [LinearMap.BilinForm.toMatrix_apply,actualProductEndTangentBasis_apply,
    actualProductEndTangentBasis_apply,Matrix.one_apply]
  exact actualProductEndFrame_metric G nu z₀ side p hp D hD ht i j

def actualProductEndOrientationSign : ℝ :=
  nativeScalarOrientationSign (ASDGeometry.orientationForm G (ASDGeometry.endPoint G side p hp)
    (actualProductEndFrame G nu z₀ side p hp))

theorem actualProductEndTangentBasis_volume :
    nativeHodgeBasisVolume G D.metric (ASDGeometry.endPoint G side p hp)
      (actualProductEndTangentBasis G nu z₀ side p hp D hD ht) =
        actualProductEndOrientationSign G nu z₀ side p hp := by
  rw [nativeHodgeBasisVolume_eq_signedDensity,actualProductEndTangentBasis_gram]
  have hb : (actualProductEndTangentBasis G nu z₀ side p hp D hD ht :
      Fin 4 → TangentSpace (𝓡 4) (ASDGeometry.endPoint G side p hp)) =
        actualProductEndFrame G nu z₀ side p hp :=
    funext (actualProductEndTangentBasis_apply G nu z₀ side p hp D hD ht)
  simp only [hb,Matrix.det_one,Real.sqrt_one,mul_one,actualProductEndOrientationSign]

section Form
variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

include hD ht in
theorem actualHodgeAt_productEndFrame
    (A : TangentSpace (𝓡 4) (ASDGeometry.endPoint G side p hp) [⋀^Fin 2]→L[ℝ] W) :
    actualTwoFormFrameCoefficient
      (ASDGeometry.hodgeAt G D.metric (ASDGeometry.endPoint G side p hp) A)
      (actualProductEndFrame G nu z₀ side p hp) =
    fun k => actualProductEndOrientationSign G nu z₀ side p hp •
      actualTwoFormFrameCoefficient A (actualProductEndFrame G nu z₀ side p hp)
        (ASDGeometry.complementaryPair k) := by
  have h := nativeHodgeAt_basisCoefficients G D.metric (ASDGeometry.endPoint G side p hp)
    (actualProductEndTangentBasis G nu z₀ side p hp D hD ht) A
  rw [actualProductEndTangentBasis_gram,inv_one,nativeTwoFormCoefficientPullback_one,
    actualProductEndTangentBasis_volume] at h
  have hb : (actualProductEndTangentBasis G nu z₀ side p hp D hD ht :
      Fin 4 → TangentSpace (𝓡 4) (ASDGeometry.endPoint G side p hp)) =
        actualProductEndFrame G nu z₀ side p hp :=
    funext (actualProductEndTangentBasis_apply G nu z₀ side p hp D hD ht)
  simpa only [hb,actualTwoFormCoefficientHodge] using h
end Form

#print axioms actualProductEndFrame_metric
#print axioms actualHodgeAt_productEndFrame

end KnotHolonomy.ContractRevision20261020.NativeProductEndTangentBasis
