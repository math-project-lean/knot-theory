import KnotHolonomy.ContractRevision20261031.ActualOriginalEndNormalWinding
import KnotHolonomy.ContractRevision20261031.FixedPuncturedProductWinding
import KnotHolonomy.ContractRevision20261020.NativeEndParameterGeometry
import KnotHolonomy.ContractRevision20261031.NativeNormalMeridianCoordinates

/-!
A small product box is chosen INSIDE the SAME adapted chart and actual
physical end. Removing its normal zero section gives a continuous map to
the ORIGINAL boundary complement. The chart map, original end retraction
and the actual normal-circle formula are retained literally. The box is
supplied from the original S/hS, not as a new physical input. SOURCE_ONLY.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology Bundle Manifold
open scoped Topology ContDiff Manifold unitInterval

namespace KnotHolonomy.ContractRevision20261031.ActualOriginalEndPuncturedChart
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDGeometry ASDNormalConventions
open KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotBoundaryTorus
open KnotHolonomy.ContractRevision20261020
open PositiveWeightSupply NativeEndParameterGeometry
open KnotHolonomy.ContractRevision20261029.ActualAxisCoordinateSplit
open FixedPuncturedProductWinding ActualOriginalEndNormalWinding

/-- The fixed original real normal frame is only written in (1,I)
coordinates; base and normal coordinates are not rotated. -/
def normalBaseComplexSplit : Model 4 ≃L[ℝ] Model 2 × ℂ :=
  (normalFirstSplit.trans (ContinuousLinearEquiv.prodComm ℝ (Model 2) (Model 2))).trans
    ((ContinuousLinearEquiv.refl ℝ (Model 2)).prodCongr
      Complex.orthonormalBasisOneI.repr.symm.toContinuousLinearEquiv)

theorem normalBaseComplexSplit_apply (v : Model 4) :
    normalBaseComplexSplit v=(baseCoordinates v,
      Complex.orthonormalBasisOneI.repr.symm (normalProjection v)) := by
  change (((normalFirstSplit v).swap).1,
    Complex.orthonormalBasisOneI.repr.symm (((normalFirstSplit v).swap).2))=_
  rw [normalFirstSplit_apply]
  rfl

theorem normalBaseComplexSplit_normal (x : Model 2) (w : ℂ) :
    normalProjection (normalBaseComplexSplit.symm (x,w))=
      Complex.orthonormalBasisOneI.repr w := by
  have h := congrArg Prod.snd (normalBaseComplexSplit.apply_symm_apply (x,w))
  rw [normalBaseComplexSplit_apply] at h
  exact Complex.orthonormalBasisOneI.repr.symm.injective (by
    rw [Complex.orthonormalBasisOneI.repr.symm_apply_apply]
    exact h)

theorem normalBaseComplexSplit_nativeMeridian (x : Model 2) (r t : ℝ) :
    normalBaseComplexSplit.symm (x,r • (Circle.exp t : ℂ))=
      nativeMeridianCoordinates x r t := by
  apply normalBaseComplexSplit.injective
  rw [normalBaseComplexSplit.apply_symm_apply,normalBaseComplexSplit_apply]
  apply Prod.ext
  · ext i
    fin_cases i <;> simp [baseCoordinates,nativeMeridianCoordinates,axisCoordinates,
      EuclideanSpace.basisFun_apply]
  · apply Complex.orthonormalBasisOneI.repr.injective
    rw [Complex.orthonormalBasisOneI.repr.apply_symm_apply,map_smul]
    ext i
    fin_cases i <;> simp [normalProjection,nativeMeridianCoordinates,axisCoordinates,
      Complex.orthonormalBasisOneI_repr_apply,EuclideanSpace.basisFun_apply,
      EuclideanSpace.inner_single_left,Circle.coe_exp,Complex.exp_re,Complex.exp_im]

variable {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d)

/-- This property is supplied by the actual radius theorem below; it is
only an intermediate local-chart interface. The zero section is allowed
here, so all later homotopies remain in the same original open end. -/
def EndProductBox (C : AdaptedNormalChart G) (side : Bool) (b : Model 2) (R : ℝ) : Prop :=
  ∀ (x : Model 2) (w : ℂ), ‖x-b‖<R → ‖w‖<R →
    normalBaseComplexSplit.symm (x,w)∈C.chart.source ∧
      C.chart (normalBaseComplexSplit.symm (x,w))∈actualEndOpen G side

private theorem endBox_offAxis (C : AdaptedNormalChart G) (side : Bool)
    (b : Model 2) (R : ℝ) (hb : EndProductBox G C side b R)
    (p : PuncturedProductBall b R) :
    C.chart (normalBaseComplexSplit.symm p.val)∉range (Completion.surfaceMap d) := by
  intro hs
  have hz := (C.surface_iff _ (hb p.val.1 p.val.2 p.property.1 p.property.2.1).1).mp hs
  have hn := actualNormalProjection_eq_zero_of_coords hz
  rw [normalBaseComplexSplit_normal] at hn
  exact p.property.2.2 (Complex.orthonormalBasisOneI.repr.injective (by simpa using hn))

/-- The target is the ORIGINAL boundary complement. No ambient extension
or arbitrary representative is chosen outside the actual chart box. -/
def actualEndProductChart (C : AdaptedNormalChart G) (side : Bool)
    (b : Model 2) (R : ℝ) (hb : EndProductBox G C side b R) :
    C(PuncturedProductBall b R,KnotHolonomy.Family.KnotComplement.Complement (endKnot (K:=K) side)) where
  toFun p := physicalEndBoundary G side
    ⟨⟨C.chart (normalBaseComplexSplit.symm p.val),endBox_offAxis G C side b R hb p⟩,
      (hb p.val.1 p.val.2 p.property.1 p.property.2.1).2⟩
  continuous_toFun := by
    letI := G.ambientCharts
    letI := G.ambientManifold
    apply (physicalEndBoundary_contMDiff G side).continuous.comp
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    exact C.chart.continuousOn.comp_continuous
      (normalBaseComplexSplit.symm.continuous.comp continuous_subtype_val)
      (fun p => (hb p.val.1 p.val.2 p.property.1 p.property.2.1).1)

/-- Agreement with the existing exact end retraction at the same actual
point. This also removes every auxiliary totalization anchor. -/
theorem actualEndProductChart_readback (C : AdaptedNormalChart G) (side : Bool)
    (b : Model 2) (R : ℝ) (hb : EndProductBox G C side b R)
    (p : PuncturedProductBall b R) (q : Complement G)
    (hq : q.val=C.chart (normalBaseComplexSplit.symm p.val))
    (anchor : physicalEndOpen G side) :
    actualEndProductChart G C side b R hb p=endBoundary G side anchor q := by
  have hend : q.val∈actualEndOpen G side := by
    rw [hq]
    exact (hb p.val.1 p.val.2 p.property.1 p.property.2.1).2
  change physicalEndBoundary G side _=physicalEndBoundary G side (physicalEndRetraction G side anchor q)
  apply congrArg (physicalEndBoundary G side)
  apply Subtype.ext
  rw [physicalEndRetraction_val G side anchor q hend]
  exact Subtype.ext hq.symm

universe u
variable {nu : ℕ} {omega : ℝ} (S : ASDSetup.Raw.{u} d nu omega)
  (hS : S.GeometryConditions)

include hS in
/-- The actual chart and actual positive-time end internally supply one
box, before a radius, curve or homotopy is selected. Arbitrary original S
is retained; no preferred/positively-orthogonal framing is required. -/
theorem exists_actualOriginalEndProduct_radius (side : Bool) (z : Model 2) (hz : 0<z 1) :
    let C := S.metricData.normalCharts (surfaceEndPoint side z)
    let b := baseCoordinates (C.chart.symm (originalEndTube (d:=d) side z 0))
    ∃ R : ℝ, 0<R ∧ EndProductBox S.completion C side b R := by
  let G := S.completion
  let C := S.metricData.normalCharts (surfaceEndPoint side z)
  let a := C.chart.symm (originalEndTube (d:=d) side z 0)
  let b := baseCoordinates a
  have he : originalEndTube (d:=d) side z 0=Completion.surfaceMap d (surfaceEndPoint side z) := by
    cases side <;>
      simp only [surfaceEndPoint,originalEndTube,Bool.false_eq_true,ite_false,ite_true,
        tubeMap_zero,Completion.surfaceMap_innerEnd,Completion.surfaceMap_outerEnd]
  have hp : originalEndTube (d:=d) side z 0∈C.chart.target := by
    rw [he]
    exact hS.metric.2.1.1 (surfaceEndPoint side z)
  have ha : a∈C.chart.source := C.chart.map_target hp
  have hca : C.chart a=originalEndTube (d:=d) side z 0 := C.chart.right_inv hp
  have hn : normalProjection a=0 := by
    apply actualNormalProjection_eq_zero_of_coords
    apply (C.surface_iff a ha).mp
    rw [hca,he]
    exact ⟨surfaceEndPoint side z,rfl⟩
  have hsplit : normalBaseComplexSplit a=(b,0) := by
    rw [normalBaseComplexSplit_apply,hn,map_zero]
  have hinv : normalBaseComplexSplit.symm (b,0)=a := by
    rw [← hsplit,normalBaseComplexSplit.symm_apply_apply]
  have hend : C.chart a∈actualEndOpen G side := by
    rw [hca]
    have htime : Completion.positiveTimeToEndTime (⟨z 1,hz⟩ : Completion.PositiveTime)=
        (⟨max (z 1) 0,by
          change (0 : ℝ) ≤ max (z 1) 0
          exact le_max_right _ _⟩ : Completion.EndTime) := by
      apply Subtype.ext
      exact (max_eq_left (le_of_lt hz)).symm
    refine ⟨(ASDGeometry.endKnot (K:=K) side (Circle.exp (z 0)),⟨z 1,hz⟩),?_⟩
    cases side <;>
      simp only [openEndMap,endKnot,originalEndTube,Bool.false_eq_true,ite_false,ite_true,
        Completion.outerOpenEnd,Completion.innerOpenEnd,tubeMap_zero,htime]
  let O := C.chart.source ∩ C.chart ⁻¹' (actualEndOpen G side : Set (Completion.Ambient d))
  have hO : O∈𝓝 a := inter_mem (C.chart.open_source.mem_nhds ha)
    ((C.chart.continuousAt ha).preimage_mem_nhds ((actualEndOpen G side).isOpen.mem_nhds hend))
  have hnear : normalBaseComplexSplit.symm ⁻¹' O∈𝓝 (b,(0 : ℂ)) :=
    normalBaseComplexSplit.symm.continuous.continuousAt.preimage_mem_nhds (hinv.symm ▸ hO)
  obtain ⟨R,hR,hbox⟩ := Metric.mem_nhds_iff.mp hnear
  refine ⟨R,hR,?_⟩
  intro x w hx hw
  apply hbox
  rw [Metric.mem_ball,dist_eq_norm]
  change max ‖x-b‖ ‖w-(0 : ℂ)‖<R
  simpa only [sub_zero] using max_lt hx hw

#print axioms normalBaseComplexSplit_nativeMeridian
#print axioms actualEndProductChart
#print axioms actualEndProductChart_readback
#print axioms exists_actualOriginalEndProduct_radius
end KnotHolonomy.ContractRevision20261031.ActualOriginalEndPuncturedChart
end
