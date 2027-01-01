import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25ActualSignedNormalCoordinateSheet
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25IndependentChartSeedGluing
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter
open scoped Topology ContDiff Manifold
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
local instance prescribedSheetGNormedGroup : NormedAddCommGroup ActualModelEnd := ContinuousLinearMap.toNormedAddCommGroup
local instance prescribedSheetGNormedSpace : NormedSpace ℝ ActualModelEnd := ContinuousLinearMap.toNormedSpace
local instance prescribedSheetGOneNormedGroup : NormedAddCommGroup (Model 4 →L[ℝ] ActualModelEnd) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance prescribedSheetGOneNormedSpace : NormedSpace ℝ (Model 4 →L[ℝ] ActualModelEnd) :=
  ContinuousLinearMap.toNormedSpace
open GG24 GG25Axis GG14 GG16 GG24Overlap
open KnotHolonomy.ContractRevision20261109 SourceCapBranchedCarrier SourceActualCollarIdentification
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment
open KnotHolonomy.Dots.Development.ImmersedCobordism

include hPositive D20 in
theorem actual_sheet_columns_solve_on_whole_window (p : Completion.Surface d.disk)
    (U : Set (Model 4)) (op : IsOpen U) (z0 : U)
    (L : C(U,ActualPulledEndCover x d S))
    (read : ∀ y : U,(L y).val.2.val.val=uniformizingMap S.completion n (S.atlas.charts p).chart y.val ∧
      y.val∈OffAxisSource n (S.atlas.charts p).chart)
    (v : V S hS hAb anchor) :
    ∃ G : Model 4→AdjointModel, ContDiffOn ℝ ∞ G U ∧
      (∀ y : U,HEq ((S.atlas.charts p).fiberIsometry ⟨y.val,(read y).2⟩ |>.symm (G y.val))
        (actualCanonicalPhysicalFrame x d S hS hAb anchor (L y) v)) ∧
      ∀ y∈U,1<actualAttachedTime d.disk (uniformizingMap S.completion n (S.atlas.charts p).chart y)→
        ∀ w,fderiv ℝ G y w + actualReferenceCoverCoefficients S hS p y w (G y)=0 := by
  let g := actualCoordinateTotalizer U z0.val
  let t : Model 4→U := fun y=>⟨g y,actualCoordinateTotalizer_mem U z0.val z0.property y⟩
  have o (y) : g y∈OffAxisSource n (S.atlas.charts p).chart := (read (t y)).2
  have eq (y) : (L (t y)).val.2.val=actualNativeParameterPoint S p g o y := Subtype.ext (read (t y)).1
  have e (y) : (actualNativeParameterPoint S p g o y).val∈actualEndOpen S.completion true := eq y ▸ (L (t y)).val.2.property
  let B := fun y=>(L (t y)).val.1
  have posted (y) : actualBoundaryCoverProjection x d n (B y)=actualPhysicalEndProjection S.completion true ⟨actualNativeParameterPoint S p g o y,e y⟩ :=
    (L (t y)).property.trans (congrArg _ (Subtype.ext (eq y)))
  let F := actualNativeFrameParameter x d S hS hAb anchor p g o e B posted v
  have bc (y) (hy : y∈U) : ContinuousAt B y := by
    have c : ContinuousAt t y := tendsto_subtype_rng.mpr (actualCoordinateTotalizer_smoothAt U op z0.val y hy).continuousAt
    exact (continuous_fst.comp continuous_subtype_val).continuousAt.comp (L.continuous.continuousAt.comp c)
  refine ⟨F,fun y hy=>(actualNativeFrameParameter_local_smoothAt x d S hS hAb hPositive anchor D20 p g o e B posted v y (bc y hy) (actualCoordinateTotalizer_smoothAt U op z0.val y hy)).contDiffWithinAt,?_,?_⟩
  · intro y
    have hty : t y.val=y := Subtype.ext (actualCoordinateTotalizer_germ U op z0.val _ y.property).self_of_nhds
    have ly : actualNativeParameterLift x d S p g o e B posted y.val=L (t y.val) := Subtype.ext (Prod.ext rfl (Subtype.ext (eq _).symm))
    have oo : (⟨g y.val,o y.val⟩ : OffAxisSource n (S.atlas.charts p).chart)=⟨y.val,(read y).2⟩ := Subtype.ext (actualCoordinateTotalizer_germ U op z0.val _ y.property).self_of_nhds
    have cancel (z z' : OffAxisSource n (S.atlas.charts p).chart) (h : z=z') (l : _) :
        HEq (((S.atlas.charts p).fiberIsometry z').symm ((S.atlas.charts p).fiberIsometry z l)) l := by
      subst z'; rw [LinearIsometryEquiv.symm_apply_apply]
    have frame (i j : ActualPulledEndCover x d S) (h : i=j) :
        HEq (actualCanonicalPhysicalFrame x d S hS hAb anchor i v) (actualCanonicalPhysicalFrame x d S hS hAb anchor j v) := by
      subst j; rfl
    exact (cancel _ _ oo _).trans (frame _ _ (ly.trans (congrArg L hty)))
  · intro y hy ht w
    have hg := actualCoordinateTotalizer_germ U op z0.val y hy
    have hh : 1<actualAttachedTime d.disk (actualNativeParameterPoint S p g o y).val := by
      change 1<actualAttachedTime d.disk (uniformizingMap S.completion n (S.atlas.charts p).chart (g y))
      rwa [show g y=y from hg.self_of_nhds]
    have od := actualNativeFrameParameter_fderiv x d S hS hAb hPositive anchor D20 p g o e B posted v y w (bc y hy)
      (actualCoordinateTotalizer_smoothAt U op z0.val y hy) hh
    have gd : fderiv ℝ g y=ContinuousLinearMap.id ℝ (Model 4) := hg.fderiv_eq.trans fderiv_id
    change fderiv ℝ F y w = -actualReferenceCoverCoefficients S hS p (g y) (fderiv ℝ g y w) (F y) at od
    rw [show g y=y from hg.self_of_nhds,gd,ContinuousLinearMap.id_apply] at od
    rw [od,neg_add_cancel]
#print axioms actual_sheet_columns_solve_on_whole_window
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25Canonical
