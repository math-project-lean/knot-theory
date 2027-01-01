import KnotHolonomy.ContractRevision20261109.SourceActualCapMetricCalculus
import KnotHolonomy.ContractRevision20261109.SourceActualCapChartMetric

/-! The actual metric on the punctured SOURCE cap collar is the pullback
of the SAME original metric.  Its smoothness comes from the literal original
product-end normal form and the same native boundary cone metric.  No metric,
quadratic smoothness, or new Raw instance is an added supplier assumption. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold Filter Topology Metric
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261109.SourceActualCapCollarMetric
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.Geometry
open KnotHolonomy.ContractRevision20261020.NativeProductEndSmoothOneForm
open KnotHolonomy.ContractRevision20261020.NativeEndParameterGeometry
open KnotHolonomy.ContractRevision20261020.NativeEndTranslation
open SourceEndpointContracts SourceActualSeifertCap
open SourceActualCapPuncturedCollar SourceActualCapProductCoordinates SourceActualCapMetricCalculus
open SourceActualCapChartMetric

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) {nu : ℕ} {omega : ℝ}
variable (S : ASDSetup.Raw d.disk nu omega) (hS : S.GeometryConditions)

def capMetricTensor (y : capPuncturedCollarOpen x d) :
    TangentSpace (𝓡 4) y →L[ℝ] TangentSpace (𝓡 4) y →L[ℝ] ℝ := by
  let D := mfderiv (𝓡 4) (𝓡 4) (capProductPhysicalPoint x d S.completion) y
  let g := S.metricData.metric.tensor (capProductPhysicalPoint x d S.completion y)
  exact (D.precomp ℝ).comp (g.comp D)

theorem capMetricTensor_apply (y : capPuncturedCollarOpen x d)
    (u v : TangentSpace (𝓡 4) y) :
    capMetricTensor x d S y u v =
      S.metricData.metric.tensor (capProductPhysicalPoint x d S.completion y)
        (mfderiv (𝓡 4) (𝓡 4) (capProductPhysicalPoint x d S.completion) y u)
        (mfderiv (𝓡 4) (𝓡 4) (capProductPhysicalPoint x d S.completion) y v) := rfl

theorem capMetricTensor_symmetric (y : capPuncturedCollarOpen x d)
    (u v : TangentSpace (𝓡 4) y) :
    capMetricTensor x d S y u v = capMetricTensor x d S y v u :=
  S.metricData.metric.symmetric _ _ _

theorem capProductPhysicalPoint_derivative_injective (y : capPuncturedCollarOpen x d) :
    Injective (mfderiv (𝓡 4) (𝓡 4) (capProductPhysicalPoint x d S.completion) y) := by
  let e := capPuncturedOriginalDiffeomorph x d S.completion
  have heq : capProductPhysicalPoint x d S.completion =
      (Subtype.val : capOriginalComplementBand x d S.completion →
        ASDGeometry.Complement S.completion) ∘ e :=
    funext (capProductPhysicalPoint_eq x d S.completion)
  rw [heq,mfderiv_comp y
    ((contMDiff_subtype_val (U := capOriginalComplementBand x d S.completion) (n := ∞)
      (e y)).mdifferentiableAt (by simp))
    ((e.contMDiff y).mdifferentiableAt (by simp))]
  exact ((Manifold.IsSmoothEmbedding.of_opens (I := 𝓡 4) (n := ∞)
    (capOriginalComplementBand x d S.completion)).isImmersion.mfderiv_injective
      (by simp) (e y)).comp
    ((e.isInvertible_mfderiv (by simp)).injective)

theorem capMetricTensor_positive (y : capPuncturedCollarOpen x d)
    (v : TangentSpace (𝓡 4) y) (hv : v≠0) : 0<capMetricTensor x d S y v v := by
  apply S.metricData.metric.positive
  intro h
  apply hv
  exact (capProductPhysicalPoint_derivative_injective x d S y)
    (h.trans (map_zero _).symm)

include hS in
theorem originalProduct_metric
    (p : KnotHolonomy.Family.KnotComplement.Complement d.representative × Completion.PositiveTime)
    (ht : 1<p.2.val) (u v : TangentSpace Completion.ambientEndModel p) :
    S.metricData.metric.tensor (nativeProductEndPoint S.completion true p)
      (mfderiv Completion.ambientEndModel (𝓡 4) (nativeProductEndPoint S.completion true) p u)
      (mfderiv Completion.ambientEndModel (𝓡 4) (nativeProductEndPoint S.completion true) p v) =
      u.2*v.2+patchedConeInner d.representative (nu : ℝ) p.1 u.1 v.1 := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  rw [nativeProductEndPoint_mfderiv,nativeProductEndPoint_mfderiv]
  have hm := hS.metric.2.2 true (p.1.val,p.2) ht
    ((nativeOpenEnd_offAxis_iff S.completion true (p.1.val,p.2)).mpr p.1.property)
    ((mfderiv (𝓡 3) (𝓡 3) Subtype.val p.1) u.1,u.2)
    ((mfderiv (𝓡 3) (𝓡 3) Subtype.val p.1) v.1,v.2)
  change _ = _ at hm
  change _ = u.2*v.2+patchedConeInner d.representative (nu : ℝ) p.1
    ((mfderiv (𝓡 3) (𝓡 3) Subtype.val p.1).inverse
      ((mfderiv (𝓡 3) (𝓡 3) Subtype.val p.1) u.1))
    ((mfderiv (𝓡 3) (𝓡 3) Subtype.val p.1).inverse
      ((mfderiv (𝓡 3) (𝓡 3) Subtype.val p.1) v.1)) at hm
  rw [(boundaryInclusion_isInvertible d.representative p.1).inverse_apply_self,
    (boundaryInclusion_isInvertible d.representative p.1).inverse_apply_self] at hm
  exact hm

def capTimeVelocity (y : capPuncturedCollarOpen x d) (v : TangentSpace (𝓡 4) y) : ℝ :=
  mfderiv (𝓡 4) 𝓘(ℝ,ℝ) (fun z => (capProductCoordinates x d z).2) y v

include hS in
theorem capMetricTensor_product (y : capPuncturedCollarOpen x d)
    (u v : TangentSpace (𝓡 4) y) :
    capMetricTensor x d S y u v =
      capTimeVelocity x d y u * capTimeVelocity x d y v +
      patchedConeInner d.representative (nu : ℝ) (capProductCoordinates x d y).1
        (mfderiv (𝓡 4) (𝓡 3) (fun z => (capProductCoordinates x d z).1) y u)
        (mfderiv (𝓡 4) (𝓡 3) (fun z => (capProductCoordinates x d z).1) y v) := by
  rw [capMetricTensor_apply,capProductPhysicalPoint_mfderiv,capProductPhysicalPoint_mfderiv]
  have ht : 1<(capProductCoordinates x d y).2.val :=
    lt_trans (by norm_num) (capProductCoordinates_time_gt_two x d y)
  refine (originalProduct_metric x d S hS _ ht
    (mfderiv (𝓡 4) Completion.ambientEndModel (capProductCoordinates x d) y u)
    (mfderiv (𝓡 4) Completion.ambientEndModel (capProductCoordinates x d) y v)).trans ?_
  have hd := mfderiv_prodMk
    (((capProductCoordinates_smooth x d).fst y).mdifferentiableAt (by simp))
    (((capProductCoordinates_smooth x d).snd y).mdifferentiableAt (by simp))
  change mfderiv (𝓡 4) Completion.ambientEndModel (capProductCoordinates x d) y = _ at hd
  rw [hd]
  rfl

include hS in
theorem capMetricTensor_quadratic_smooth :
    ContMDiff (𝓡 4).tangent 𝓘(ℝ,ℝ) ∞
      (fun z : TangentBundle (𝓡 4) (capPuncturedCollarOpen x d) =>
        capMetricTensor x d S z.proj z.2 z.2) := by
  have hs := (patchedConeInner_quadratic_contMDiff d.representative (nu : ℝ)).comp
    ((capProductCoordinates_smooth x d).fst.contMDiff_tangentMap (m := ∞) (by simp))
  have ht := positiveTime_velocity_smooth.comp
    ((capProductCoordinates_smooth x d).snd.contMDiff_tangentMap (m := ∞) (by simp))
  apply ((ht.mul ht).add hs).congr
  intro z
  exact capMetricTensor_product x d S hS z.proj z.2 z.2

/-- The actual original metric, pulled to the actual punctured cap collar. -/
def capCollarSmoothMetric : SmoothMetric (n := 4) (capPuncturedCollarOpen x d) where
  tensor := capMetricTensor x d S
  symmetric := capMetricTensor_symmetric x d S
  positive := capMetricTensor_positive x d S
  coefficients_smooth a i j := by
    have hc (w : Model 4) := ((capMetricTensor_quadratic_smooth x d S hS).comp_contMDiffOn
      (chartVector_smooth a w)).contDiffOn
    have h := (((hc (EuclideanSpace.basisFun (Fin 4) ℝ i+EuclideanSpace.basisFun (Fin 4) ℝ j)).sub
      (hc (EuclideanSpace.basisFun (Fin 4) ℝ i))).sub
      (hc (EuclideanSpace.basisFun (Fin 4) ℝ j))).div_const 2
    apply h.congr
    intro z hz
    simp only [Function.comp_apply,chartFrame,map_add,add_apply]
    rw [capMetricTensor_symmetric x d S _
      (mfderiv 𝓘(ℝ,Model 4) (𝓡 4) (extChartAt (𝓡 4) a).symm z
        ((NormedSpace.fromTangentSpace z).symm (EuclideanSpace.basisFun (Fin 4) ℝ j)))
      (mfderiv 𝓘(ℝ,Model 4) (𝓡 4) (extChartAt (𝓡 4) a).symm z
        ((NormedSpace.fromTangentSpace z).symm (EuclideanSpace.basisFun (Fin 4) ℝ i)))]
    ring

theorem capCollarSmoothMetric_isometry (y : capPuncturedCollarOpen x d)
    (u v : TangentSpace (𝓡 4) y) :
    (capCollarSmoothMetric x d S hS).tensor y u v =
      S.metricData.metric.tensor (capProductPhysicalPoint x d S.completion y)
        (mfderiv (𝓡 4) (𝓡 4) (capProductPhysicalPoint x d S.completion) y u)
        (mfderiv (𝓡 4) (𝓡 4) (capProductPhysicalPoint x d S.completion) y v) := rfl

#print axioms originalProduct_metric
#print axioms capMetricTensor_quadratic_smooth
#print axioms capCollarSmoothMetric
#print axioms capCollarSmoothMetric_isometry
end KnotHolonomy.ContractRevision20261109.SourceActualCapCollarMetric
