import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25LiteralCartanEquationInEveryOriginalBoundaryColumn
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG27
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter
open scoped Topology ContDiff Manifold Matrix.Norms.Elementwise
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25Canonical
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261020 NativeEndParameterGeometry PositiveWeightSupply
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development ReferenceConnection SingularAnalysis.NormalCone
open GG17 GG20 GG22 GG24 GG01 GG13CoverNative
universe u


open GG13 GG14
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) {n : ℕ}
  (S : ASDSetup.Raw.{u} d.disk n x.omega)
  (p₁ p₂ : Completion.Surface d.disk)
local notation "N" => normalUniformizingCoordinates n
set_option quotPrecheck false
local notation "C₁" => (S.atlas.charts p₁).chart
local notation "C₂" => (S.atlas.charts p₂).chart
local notation "F₁" => uniformizingMap S.completion n C₁
local notation "F₂" => uniformizingMap S.completion n C₂

open KnotHolonomy.ContractRevision20261109.SourceNativeProductAngleCover
open KnotHolonomy.ContractRevision20261020 NativeOriginalConeCoverMetric NativeNormalCoverMetricRegularity
local notation "m(" p ")" => actualCoverMetricTensor n (S.metricData.surfaceMetrics p) (S.metricData.normalConnections p)
open MeasureTheory
open GG26CanonicalFibre KnotHolonomy.FullContracts20261013.ASDNormalConventions
variable (hS : S.GeometryConditions) (hAb : AbelianBoundary S) (hPositive : PositiveNormalConvention S)
  (anchor : Circle) (D20 : GG20Data x d S anchor)
variable {a : axisPlane} {r : ℝ} (f : C(axisBox a r,Model 4)) (post : axisBoxPosting x d S p₁ p₂ f)




open GG21AdjointConjugation
local instance genuineEndColumnGNormedGroup : NormedAddCommGroup ActualModelEnd := ContinuousLinearMap.toNormedAddCommGroup
local instance genuineEndColumnGNormedSpace : NormedSpace ℝ ActualModelEnd := ContinuousLinearMap.toNormedSpace
local instance genuineEndColumnGOneNormedGroup : NormedAddCommGroup (Model 4 →L[ℝ] ActualModelEnd) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance genuineEndColumnGOneNormedSpace : NormedSpace ℝ (Model 4 →L[ℝ] ActualModelEnd) :=
  ContinuousLinearMap.toNormedSpace
open GG24 GG25Axis GG14 GG16 GG24Overlap
open GG13StrictEndLocation
variable {p : Completion.Surface d.disk}
open GG21PhysicalCoefficient
open GG21NativeTransportCoefficient GG21PhysicalODEReadback
open GG21ModelDerivative
open KnotHolonomy.Analysis.SU2AngularConnection
open GG21EndAdjoint GG21EndFrame GG21PhysicalCoefficient
theorem true_matrix_column_is_operator (A : AdjointModel) (v : SU2Model) : literalMatrixEval v (modelMatrix A)=AdjointFiber.toEnd _ A v := by
  let e := EuclideanSpace.basisFun (Fin 2) ℂ
  have hv : v=∑ j : Fin 2,v j • e j := by
    ext i; fin_cases i <;> simp [e,Fin.sum_univ_two]
  conv_rhs => rw [hv,map_sum]
  ext i
  change (∑j : Fin 2, modelMatrix A i j*v j) = _
  change (∑j : Fin 2, AdjointFiber.toEnd _ A (e j) i*v j) = _
  simp [Fin.sum_univ_two,map_smul]; ring
include hPositive D20 in
theorem original_physical_Cartan_column_product_readback [NeZero n]
    (a₀ q : physicalEndOpen S.completion true) (v : SU2Model) :
    nativeEndAdjointValue S.bundle true q.val (descendedOriginalCartan x d S hS hAb anchor q) v=
      actualPhysicalCartanColumn x d S hS hAb anchor v (endBoundary S.completion true a₀ q.val) := by
  rw [← originalAdjointEndFrame_column S.bundle true q.val q.property,←true_matrix_column_is_operator]
  change literalMatrixEval v (modelMatrix (actualCartanEndValue x d S hS hAb anchor q))=_
  rw [actual_cartan_product_readback x d S hS hAb hPositive anchor D20 q,actualPhysicalProjection_originalBoundary S.completion true a₀ q]
  rfl
include hPositive D20 in
theorem original_GG27_on_every_realization_of_Cartan_germ [NeZero n]
    (a₀ q : physicalEndOpen S.completion true)
    (T : Section S.bundle) (hT : SmoothSection S.bundle S.adjoint T)
    (ht : 1<actualAttachedTime d.disk q.val.val)
    (germ : ∀ᶠ z in 𝓝 q,T z.val=descendedOriginalCartan x d S hS hAb anchor z) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    ∀ X : TangentSpace (𝓡 4) q.val,S.nativeAdjoint.val T q.val X=0 := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  apply GG27.original_product_all_slots S hS true a₀ T hT q.val q.property ht (actualPhysicalCartanColumn x d S hS hAb anchor)
  · exact fun v=>(actualPhysicalCartanColumn_smooth x d S hS hAb hPositive anchor D20 v).contMDiffAt
  · intro v
    have sub : _root_.Topology.IsOpenEmbedding (Subtype.val : physicalEndOpen S.completion true→ASDGeometry.Complement S.completion) :=
      (physicalEndOpen S.completion true).isOpen.isOpenEmbedding_subtypeVal
    rw [←sub.map_nhds_eq q]
    change ∀ᶠ z in 𝓝 q,nativeEndAdjointColumn S.bundle true T v z.val=actualPhysicalCartanColumn x d S hS hAb anchor v (endBoundary S.completion true a₀ z.val)
    filter_upwards [germ] with z eq
    change nativeEndAdjointValue S.bundle true z.val (T z.val) v=_
    rw [eq]; exact original_physical_Cartan_column_product_readback x d S hS hAb hPositive anchor D20 a₀ z v
  · exact fun w v=>physicalCartan_column_all_tangent_slots x d S hS hAb hPositive anchor D20 _ w v
#print axioms original_physical_Cartan_column_product_readback
#print axioms original_GG27_on_every_realization_of_Cartan_germ
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25Canonical
