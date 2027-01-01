import KnotHolonomy.ContractRevision20261031.NativeNormalMeridianCoordinates
import KnotHolonomy.ContractRevision20261028.CanonicalReferenceStage01Bundle
import KnotHolonomy.ContractRevision20261029.NativeAmbientFourFormParameters

/-!
The regular term is the SAME original ambient connection potential in the
retained full end trivialization. Its already proved native smoothness is
composed with the original normal chart, including the axis. The literal
normal-circle velocity has norm r, so one radius and one constant give a
uniform C*r bound in the angle. No radius-dependent section choice, zero
regular-term premise, or boundary normal-form input is introduced.
SOURCE_ONLY until matching native and recursive-axiom validation.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Bundle Manifold
open scoped Topology ContDiff Manifold Bundle BigOperators

namespace KnotHolonomy.ContractRevision20261031.ActualNormalMeridianRegularBound
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 Completion ASDSectors ASDReference
open ASDGeometry ASDNormalConventions
open KnotHolonomy.ContractRevision20261027
open NativeActualAmbientLocalConnectionForm NativeActualAmbientLocalConnectionRegularity
open NativeNormalMeridianCoordinates

universe u
variable {K : Representative} {d : ImmersedDisk K}
  (G : Completion.Geometry d) (E : FramedSU2Bundle.{u} d G)

local instance actualAmbientFiberCharts :
    ChartedSpace (ModelProd (Model 4) SU2Model) (TotalSpace SU2Model E.AmbientFiber) := by
  letI := G.ambientCharts
  exact FiberBundle.chartedSpace (B := Ambient d) (HB := Model 4)
    (F := SU2Model) (E := E.AmbientFiber)

variable (e : letI := G.ambientCharts;
  Trivialization SU2Model (TotalSpace.proj : TotalSpace SU2Model E.AmbientFiber → Ambient d))
variable [e.IsLinear ℂ] [MemTrivializationAtlas e]

/-- The original connection potential, on one original model-fiber vector,
pulled back by the genuine derivative of the spatial parameter. -/
def actualAmbientParameterColumn (B : AmbientConnection E)
    (P : Model 4 → Ambient d) (v : SU2Model) (z : Model 4) : Model 4 →L[ℝ] SU2Model := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  exact (actualAmbientChartPotential G E e B (P z) v).comp
    (mfderiv 𝓘(ℝ,Model 4) (𝓡 4) P z)

/-- Continuity at the actual normal axis is inherited from the already
verified original ambient potential, in the same retained bundle frame. -/
theorem actualAmbientParameterColumn_continuousAt (B : AmbientConnection E)
    (hB : letI := G.ambientCharts; letI := G.ambientManifold;
      CovariantDerivative.ContMDiffCovariantDerivative B ∞)
    (P : Model 4 → Ambient d) (v : SU2Model) (z : Model 4)
    (hz : P z ∈ e.baseSet)
    (hP : letI := G.ambientCharts; letI := G.ambientManifold;
      ContMDiffAt 𝓘(ℝ,Model 4) (𝓡 4) ∞ P z) :
    ContinuousAt (actualAmbientParameterColumn G E e B P v) z := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  let tau := trivializationAt (Model 4) (TangentSpace (𝓡 4)) (P z)
  let A := actualAmbientCoordinatePotential G E e tau B
  let D := inTangentCoordinates 𝓘(ℝ,Model 4) (𝓡 4) id P
    (mfderiv 𝓘(ℝ,Model 4) (𝓡 4) P) z
  have hA : ContinuousAt (fun y => A (P y) v) z :=
    ((actualAmbientCoordinatePotential_smoothAt G E e tau B hB (P z) hz
      (FiberBundle.mem_baseSet_trivializationAt _ _ _)).continuousAt.comp hP.continuousAt).clm_apply
        continuousAt_const
  have hD : ContinuousAt D z := (hP.mfderiv_const (m := 0) (by simp)).continuousAt
  have hAD : ContinuousAt (fun y => (A (P y) v).comp (D y)) z := hA.clm_comp hD
  apply hAD.congr_of_eventuallyEq
  filter_upwards [hP.continuousAt.preimage_mem_nhds
    (tau.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt _ _ _))] with y hy
  change P y ∈ tau.baseSet at hy
  apply ContinuousLinearMap.ext
  intro w
  simp only [actualAmbientParameterColumn,A,D,actualAmbientCoordinatePotential_apply,
    inTangentCoordinates,ContinuousLinearMap.inCoordinates,id_eq,
    ContinuousLinearMap.comp_apply,TangentBundle.symmL_model_space]
  change actualAmbientChartPotential G E e B (P y) v
      (mfderiv 𝓘(ℝ,Model 4) (𝓡 4) P y w) =
    actualAmbientChartPotential G E e B (P y) v
      (tau.symmL ℝ (P y) (tau.continuousLinearMapAt ℝ (P y)
        (mfderiv 𝓘(ℝ,Model 4) (𝓡 4) P y w)))
  rw [Trivialization.symmL_continuousLinearMapAt tau hy]

/-- A fixed original smooth potential has a common O(r) bound on all
angles of the literal shrinking circle. All constants are selected here. -/
theorem actualAmbientParameterColumn_meridian_bound (B : AmbientConnection E)
    (hB : letI := G.ambientCharts; letI := G.ambientManifold;
      CovariantDerivative.ContMDiffCovariantDerivative B ∞)
    (C : AdaptedNormalChart G) (x : Model 2) (hx : axisCoordinates x ∈ C.chart.source)
    (he : C.chart (axisCoordinates x) ∈ e.baseSet) (v : SU2Model) :
    ∃ R : ℝ, 0 < R ∧ ∃ B0 : ℝ, 0 < B0 ∧
      ∀ r : ℝ, 0 < r → r < R → ∀ t : ℝ,
        ‖actualAmbientParameterColumn G E e B C.chart v
          (nativeMeridianCoordinates x r t) (nativeMeridianVelocity r t)‖ ≤ B0*r := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  let A : Model 4 → Model 4 →L[ℝ] SU2Model :=
    actualAmbientParameterColumn G E e B C.chart v
  have hc : ContinuousAt A (axisCoordinates x) :=
    actualAmbientParameterColumn_continuousAt G E e B hB C.chart v (axisCoordinates x) he
      (C.smooth.contMDiffAt (C.chart.open_source.mem_nhds hx))
  obtain ⟨R,hR,hbound⟩ := Metric.continuousAt_iff.mp hc 1 zero_lt_one
  refine ⟨R,hR,‖A (axisCoordinates x)‖+1,by positivity,?_⟩
  intro r hr hrR t
  have hg := nativeMeridianCoordinates_geometry x hr t
  have hdist : dist (nativeMeridianCoordinates x r t) (axisCoordinates x) < R := by
    rw [dist_eq_norm,hg.2.2.2.2.1]
    exact hrR
  have hnorm : ‖A (nativeMeridianCoordinates x r t)‖ ≤ ‖A (axisCoordinates x)‖+1 := by
    exact norm_le_norm_add_const_of_dist_le (hbound hdist).le
  change ‖A (nativeMeridianCoordinates x r t) (nativeMeridianVelocity r t)‖ ≤
    (‖A (axisCoordinates x)‖+1)*r
  calc
    _ ≤ ‖A (nativeMeridianCoordinates x r t)‖ * ‖nativeMeridianVelocity r t‖ :=
      (A (nativeMeridianCoordinates x r t)).le_opNorm _
    _ = ‖A (nativeMeridianCoordinates x r t)‖*r := by rw [hg.2.2.2.2.2]
    _ ≤ _ := mul_le_mul_of_nonneg_right hnorm hr.le

/-- The full original ambient end framing, also at the surface axis. -/
def originalAmbientEndFrame (side : Bool) :
    letI := G.ambientCharts;
    Trivialization SU2Model (TotalSpace.proj : TotalSpace SU2Model E.AmbientFiber → Ambient d) := by
  letI := G.ambientCharts
  exact if side then E.outer else E.inner

instance originalAmbientEndFrame_linear (side : Bool) :
    (originalAmbientEndFrame G E side).IsLinear ℂ := by
  cases side <;> simp only [originalAmbientEndFrame, Bool.false_eq_true, if_false, if_true] <;>
    infer_instance

instance originalAmbientEndFrame_atlas (side : Bool) :
    MemTrivializationAtlas (originalAmbientEndFrame G E side) := by
  cases side <;> simp only [originalAmbientEndFrame, Bool.false_eq_true, if_false, if_true] <;>
    infer_instance

/-- A fixed actual end slice above the threshold in EndReferenceCondition. -/
def originalEndSurfaceAtTwo (side : Bool) (s : Circle) : Completion.Surface d :=
  if side then Completion.outerSurfaceEnd d (s,⟨2,by norm_num⟩)
  else Completion.innerSurfaceEnd d (s,⟨2,by norm_num⟩)

variable {nu : ℕ} {omega : ℝ} (S : ASDSetup.Raw.{u} d nu omega)
  (hS : S.GeometryConditions)

include hS in
/-- Same-Raw end caller. The original framing contains the axis, the
original normal chart contains its centre, and original ambient smoothness
supplies the coefficient bound. None of these is added as an input. -/
theorem actualBoundaryNormalMeridian_regular_bound (side : Bool) (s : Circle) (v : SU2Model) :
    let p := originalEndSurfaceAtTwo (d := d) side s
    let C := S.metricData.normalCharts p
    let x := baseCoordinates (C.chart.symm (Completion.surfaceMap d p))
    ∃ R : ℝ, 0 < R ∧ ∃ B0 : ℝ, 0 < B0 ∧
      ∀ r : ℝ, 0 < r → r < R → ∀ t : ℝ,
        ‖actualAmbientParameterColumn S.completion S.bundle
          (originalAmbientEndFrame S.completion S.bundle side) S.ambientReference C.chart v
          (nativeMeridianCoordinates x r t) (nativeMeridianVelocity r t)‖ ≤ B0*r := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  let p := originalEndSurfaceAtTwo (d := d) side s
  let C := S.metricData.normalCharts p
  let z := C.chart.symm (Completion.surfaceMap d p)
  let x := baseCoordinates z
  have hp : Completion.surfaceMap d p ∈ C.chart.target := hS.metric.2.1.1 p
  have hz : z ∈ C.chart.source := C.chart.map_target hp
  have hn : z 2 = 0 ∧ z 3 = 0 := (C.surface_iff z hz).mp (by
    rw [show C.chart z = Completion.surfaceMap d p from C.chart.right_inv hp]
    exact ⟨p,rfl⟩)
  have haxis : axisCoordinates x = z := by
    ext i
    fin_cases i <;> simp [x,baseCoordinates,axisCoordinates,EuclideanSpace.basisFun_apply,
      hn.1,hn.2]
  have hx : axisCoordinates x ∈ C.chart.source := haxis.symm ▸ hz
  have he : C.chart (axisCoordinates x) ∈
      (originalAmbientEndFrame S.completion S.bundle side).baseSet := by
    rw [haxis,show C.chart z = Completion.surfaceMap d p from C.chart.right_inv hp]
    cases side with
    | false =>
      change Completion.surfaceMap d (Completion.innerSurfaceEnd d (s,⟨2,by norm_num⟩)) ∈
        S.bundle.inner.baseSet
      rw [Completion.surfaceMap_innerEnd]
      exact S.bundle.inner_end ⟨(unknotRepresentative s,⟨2,by norm_num⟩),rfl⟩
    | true =>
      change Completion.surfaceMap d (Completion.outerSurfaceEnd d (s,⟨2,by norm_num⟩)) ∈
        S.bundle.outer.baseSet
      rw [Completion.surfaceMap_outerEnd]
      exact S.bundle.outer_end ⟨(K s,⟨2,by norm_num⟩),rfl⟩
  exact actualAmbientParameterColumn_meridian_bound S.completion S.bundle
    (originalAmbientEndFrame S.completion S.bundle side) S.ambientReference hS.ambient_smooth
    C x hx he v

#print axioms actualAmbientParameterColumn_continuousAt
#print axioms actualAmbientParameterColumn_meridian_bound
#print axioms actualBoundaryNormalMeridian_regular_bound
end KnotHolonomy.ContractRevision20261031.ActualNormalMeridianRegularBound
end
