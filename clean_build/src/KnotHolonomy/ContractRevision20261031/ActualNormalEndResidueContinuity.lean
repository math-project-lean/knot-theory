import KnotHolonomy.ContractRevision20261031.ActualBoundaryNormalEndPotential

/-!
Continuity of the SAME original i(2P-id) column in the retained ambient
end frame, including the surface axis. The original projection smoothness
and a genuine original frame-section germ supply this continuity. The
normal-circle coordinate displacement then gives a uniform-in-angle
small-radius limit to that axis column. No value or orientation of the
axis residue is prescribed. SOURCE_ONLY until native validation.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Bundle Manifold
open scoped Topology ContDiff Manifold Bundle BigOperators

namespace KnotHolonomy.ContractRevision20261031.ActualNormalEndResidueContinuity
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 Completion ASDSectors ASDReference ASDGeometry ASDNormalConventions
open KnotHolonomy.ContractRevision20261020.PositiveWeightSupply
open KnotHolonomy.ContractRevision20261025.NativeClosedSurfaceNeighborhood
open KnotHolonomy.ContractRevision20261027
open NativeActualAmbientReferenceNecessity NativeActualAmbientReferenceDeterminantNecessity
open KnotHolonomy.ContractRevision20261029.ActualParallelResidueDifferential
open NativeNormalMeridianCoordinates ActualNormalMeridianRegularBound ActualBoundaryNormalEndPotential

universe u
variable {K : Representative} {d : ImmersedDisk K}
  (G : Geometry d) (E : FramedSU2Bundle.{u} d G) (R : NormalReduction E)

local instance actualAmbientFiberCharts :
    ChartedSpace (ModelProd (Model 4) SU2Model) (TotalSpace SU2Model E.AmbientFiber) := by
  letI := G.ambientCharts
  exact FiberBundle.chartedSpace (B := Ambient d) (HB := Model 4)
    (F := SU2Model) (E := E.AmbientFiber)

/-- Only a total ambient representative. All readback/continuity conclusions
below stay inside the actual reduction and original end-frame domain. -/
def originalAmbientEndResidueTotalColumn (side : Bool) (v : SU2Model)
    (q : Ambient d) : SU2Model :=
  ((originalAmbientEndFrame G E side)
    (TotalSpace.mk' SU2Model q
      (residueSection G E R
        (fun y => (originalAmbientEndFrame G E side).symmL ℂ y v) q))).2

theorem originalAmbientEndResidueTotalColumn_apply (side : Bool)
    (q : R.neighborhood) (hq : q.val ∈ (originalAmbientEndFrame G E side).baseSet)
    (v : SU2Model) :
    originalAmbientEndResidueTotalColumn G E R side v q.val =
      originalAmbientEndResidueColumn G E R side q v := by
  unfold originalAmbientEndResidueTotalColumn originalAmbientEndResidueColumn
  rw [residueSection_apply G E R _ q,
    Trivialization.continuousLinearMapAt_apply_of_mem ℝ
      (originalAmbientEndFrame G E side) hq]

theorem originalAmbientEndResidueTotalColumn_continuousAt (side : Bool)
    (q : R.neighborhood) (hq : q.val ∈ (originalAmbientEndFrame G E side).baseSet)
    (v : SU2Model) :
    ContinuousAt (originalAmbientEndResidueTotalColumn G E R side v) q.val := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.ambientT2
  letI := ambient_sigmaCompact G
  letI := ambient_normal G
  let e := originalAmbientEndFrame G E side
  obtain ⟨sigma,hsigma,hgerm⟩ := actualFrameSection_globalGerm E.bundle e q.val hq v
  have hr := residueSection_smoothOn G E R sigma hsigma
  have htotal := hr.contMDiffAt (R.neighborhood.isOpen.mem_nhds q.property)
  have hc : ContMDiffAt (𝓡 4) 𝓘(ℝ,SU2Model) ∞
      (fun y => (e (TotalSpace.mk' SU2Model y (residueSection G E R sigma y))).2) q.val :=
    ((e.contMDiffAt_iff (IM := 𝓡 4) (IB := 𝓡 4) (n := ∞)
      (f := fun y => (TotalSpace.mk' SU2Model y (residueSection G E R sigma y) :
        TotalSpace SU2Model E.AmbientFiber))
      (x₀ := q.val) (e.mem_source.mpr hq)).mp htotal).2
  apply hc.continuousAt.congr_of_eventuallyEq
  filter_upwards [hgerm,R.neighborhood.isOpen.mem_nhds q.property] with y hy hyR
  change (e (TotalSpace.mk' SU2Model y
      (residueSection G E R (fun z => e.symmL ℂ z v) y))).2 =
    (e (TotalSpace.mk' SU2Model y (residueSection G E R sigma y))).2
  apply congrArg (fun w : E.AmbientFiber y => (e (TotalSpace.mk' SU2Model y w)).2)
  rw [residueSection_apply G E R _ ⟨y,hyR⟩,
    residueSection_apply G E R sigma ⟨y,hyR⟩,hy]

/-- Only the original coordinate displacement norm=r is used to make
continuity uniform over the angular variable. -/
theorem originalNormalResidueColumn_uniform_axis_limit
    (side : Bool) (v : SU2Model) (C : AdaptedNormalChart G) (x : Model 2)
    (hx : axisCoordinates x ∈ C.chart.source)
    (hR : C.chart (axisCoordinates x) ∈ R.neighborhood)
    (he : C.chart (axisCoordinates x) ∈ (originalAmbientEndFrame G E side).baseSet) :
    ∀ epsilon : ℝ, 0 < epsilon → ∃ radius : ℝ, 0 < radius ∧
      ∀ r : ℝ, 0 < r → r < radius → ∀ t : ℝ,
        ‖originalAmbientEndResidueTotalColumn G E R side v
            (C.chart (nativeMeridianCoordinates x r t)) -
          originalAmbientEndResidueColumn G E R side
            ⟨C.chart (axisCoordinates x),hR⟩ v‖ < epsilon := by
  have hc : ContinuousAt
      (fun z => originalAmbientEndResidueTotalColumn G E R side v (C.chart z))
        (axisCoordinates x) :=
    ContinuousAt.comp (g := originalAmbientEndResidueTotalColumn G E R side v)
      (f := (C.chart : Model 4 → Ambient d))
      (originalAmbientEndResidueTotalColumn_continuousAt G E R side
        ⟨C.chart (axisCoordinates x),hR⟩ he v) (C.chart.continuousAt hx)
  intro epsilon hepsilon
  obtain ⟨radius,hradius,hbound⟩ := Metric.continuousAt_iff.mp hc epsilon hepsilon
  refine ⟨radius,hradius,?_⟩
  intro r hr hrr t
  have hdist : dist (nativeMeridianCoordinates x r t) (axisCoordinates x) < radius := by
    rw [dist_eq_norm,(nativeMeridianCoordinates_geometry x hr t).2.2.2.2.1]
    exact hrr
  have hb := hbound hdist
  rw [dist_eq_norm,originalAmbientEndResidueTotalColumn_apply G E R side
    ⟨C.chart (axisCoordinates x),hR⟩ he v] at hb
  exact hb

variable {nu : ℕ} {omega : ℝ} (S : ASDSetup.Raw.{u} d nu omega)
  (hS : S.GeometryConditions)

include hS in
/-- Same-Raw caller; the axis, frame and reduction membership are supplied
from the original end geometry, without an added axis-residue hypothesis. -/
theorem actualBoundaryNormalResidue_uniform_axis_limit (side : Bool) (s : Circle)
    (v : SU2Model) :
    let p := originalEndSurfaceAtTwo (d := d) side s
    let C := S.metricData.normalCharts p
    let x := baseCoordinates (C.chart.symm (Completion.surfaceMap d p))
    ∀ epsilon : ℝ, 0 < epsilon → ∃ radius : ℝ, 0 < radius ∧
      ∀ r : ℝ, 0 < r → r < radius → ∀ t : ℝ,
        ‖originalAmbientEndResidueTotalColumn S.completion S.bundle S.normalReduction side v
            (C.chart (nativeMeridianCoordinates x r t)) -
          originalAmbientEndResidueColumn S.completion S.bundle S.normalReduction side
            ⟨Completion.surfaceMap d p,S.normalReduction.contains_surface ⟨p,rfl⟩⟩ v‖ < epsilon := by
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
  have heq : C.chart (axisCoordinates x) = Completion.surfaceMap d p := by
    rw [haxis]
    exact C.chart.right_inv hp
  have hR : C.chart (axisCoordinates x) ∈ S.normalReduction.neighborhood := by
    rw [heq]
    exact S.normalReduction.contains_surface ⟨p,rfl⟩
  have he : C.chart (axisCoordinates x) ∈
      (originalAmbientEndFrame S.completion S.bundle side).baseSet := by
    rw [heq]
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
  have h := originalNormalResidueColumn_uniform_axis_limit S.completion S.bundle
    S.normalReduction side v C x hx hR he
  simpa only [heq] using h

#print axioms originalAmbientEndResidueTotalColumn_apply
#print axioms originalAmbientEndResidueTotalColumn_continuousAt
#print axioms originalNormalResidueColumn_uniform_axis_limit
#print axioms actualBoundaryNormalResidue_uniform_axis_limit
end KnotHolonomy.ContractRevision20261031.ActualNormalEndResidueContinuity
end
