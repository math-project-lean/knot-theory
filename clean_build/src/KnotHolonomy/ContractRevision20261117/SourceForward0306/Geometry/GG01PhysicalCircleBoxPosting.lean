import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01PostedBoxMeridianClass

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Function
open scoped Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SingularAnalysis NormalCone
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier SourceUnknotNormalCoordinates
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment SourceActualTwoCapGluing001 SourceActualIncomingAttachment001
open GG25Canonical GP01 GG13
open ASDNormalConventions GG21PositiveNormalDictionary
open KnotHolonomy.ContractRevision20261020.PositiveWeightSupply
open KnotHolonomy.ContractRevision20261110.SourceOriginalOutgoingNormalOrientation
open KnotHolonomy.ContractRevision20261031.ActualOriginalEndNormalBlock
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hPositive : PositiveNormalConvention S) (p : Completion.Surface d.disk)
set_option quotPrecheck false
local notation "C" => (S.atlas.charts p).chart
open KnotHolonomy.ContractRevision20261031.ActualOriginalEndTubeDerivative
open KnotHolonomy.ContractRevision20261029.ActualAxisCoordinateSplit
open KnotHolonomy.Family.KnotTubeMap
open scoped ContDiff Manifold
open GG21PositiveNormalWinding GG19 DifferentialGeometry.Topology
open KnotHolonomy.ContractRevision20261110.SourceOriginalEndTubeOrientations
theorem actualSliceBoxGerm (z : Model 2) (hz : 0<z 1) (a : axisPlane) (ha : a.val∈(C).chart.source)
    (e : originalEndTube (d:=d.disk) true z 0=(C).chart a.val) (R : ℝ) (hR : 0<R) :
    ∃ T : ℝ,0<T ∧ ∃ V : C(Metric.ball (0:Model 2) T, axisBox a R), ∀ v,
      (C).chart (originalBoxPos (V v))=originalEndTube (d:=d.disk) true z v.val ∧
      (V v).2.val=actualMeridianSlice x d n S p true z v.val := by
  let G := S.completion
  letI := G.ambientCharts; letI := G.ambientManifold
  let A := originalOutgoingTubeParameter d.disk z hz
  have ca := (originalOutgoingTubeParameter_smooth d.disk G z hz (z,0)).continuousAt
  let P (v : Model 2) := A (z,v)
  have ep (v) : P v=originalEndTube (d:=d.disk) true z v := by
    change openEndMap true (originalEndTubeParameter true z hz (z,v))=_
    have ht : Completion.positiveTimeToEndTime (⟨z 1,hz⟩ : Completion.PositiveTime)=
      (⟨max (z 1) 0,by change (0:ℝ)≤max (z 1) 0; exact le_max_right _ _⟩ : Completion.EndTime) := Subtype.ext (max_eq_left hz.le).symm
    simp only [originalEndTubeParameter,sub_self,actualPositiveExponentialTime_zero,openEndMap,endKnot,originalEndTube,ite_true,Completion.outerOpenEnd,ht]
  have cp : Continuous P := (originalOutgoingTubeParameter_smooth d.disk G z hz).continuous.comp (continuous_const.prodMk continuous_id)
  let Y := (C).chart.symm ∘ P
  have hp0 : P 0∈(C).chart.target := (ep 0).symm ▸ e.symm ▸ (C).chart.map_source ha
  have co : (fun v=>P v) ⁻¹' (C).chart.target ∈ 𝓝 (0:Model 2) := ((C).chart.open_target.preimage cp).mem_nhds hp0
  have cy0 : ContinuousAt Y 0 := ((C).chart.continuousAt_symm hp0).comp cp.continuousAt
  have y0 : Y 0=a.val := by change (C).chart.symm (P 0)=_; rw [ep,e,(C).chart.left_inv ha]
  have hf : Y ⁻¹' {w | boxFits a R w} ∈ 𝓝 (0:Model 2) := cy0 (by rw [y0];exact (boxFits_open a R).mem_nhds (boxFits_center a hR))
  obtain ⟨T,hT,sub⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem co hf)
  let D := Metric.ball (0:Model 2) T
  have cy : Continuous (fun v : D=>Y v.val) := (C).chart.continuousOn_symm.comp_continuous (cp.comp continuous_subtype_val) (fun v=>(sub v.property).1)
  let V (v : D) := boxRestrict (Y v.val) (sub v.property).2
  have cv : Continuous V := ((continuous_fst.comp (boxSplit_cont.comp cy)).subtype_mk _).prodMk ((continuous_snd.comp (boxSplit_cont.comp cy)).subtype_mk _)
  refine ⟨T,hT,⟨V,cv⟩,?_⟩
  intro v
  have eq : originalBoxPos (V v)=Y v.val := boxPost_restrict _ _
  refine ⟨?_,?_⟩
  · change (C).chart (originalBoxPos (V v))=_; rw [eq]; exact ((C).chart.right_inv (sub v.property).1).trans (ep v.val)
  · change normalProjection ((C).chart.symm (P v.val))=_
    rw [ep]; rfl
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01.actualSliceBoxGerm
