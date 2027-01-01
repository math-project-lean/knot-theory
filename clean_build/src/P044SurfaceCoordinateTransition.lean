import P044CartanFrame
import P044ReferenceRecovery

/-! Actual original normal coordinates on the surface and their true
two-slot transition differential.  The original orbifold transition is
used on its whole axis; no chosen heat chart replaces the surface. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000
open Set Function Bundle Manifold Filter
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P044NativeSurface
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013 FloerObjects ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261109.SourceEndpointContracts
open KnotHolonomy.ContractRevision20261020 NativeAxisCurvatureUniqueness NativeSurfaceEndRegularity
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open P044Recovery
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega)
local notation "I2" => 𝓡 2
local notation "I4" => 𝓘(ℝ, Model 4)
local notation "V2" => EuclideanSpace ℝ (Fin 2)

def surfaceCoordinate (s : Completion.Surface d.disk) (p : Completion.Surface d.disk) : Model 4 :=
  (S.atlas.charts s).chart.chart.symm (Completion.surfaceMap d.disk p)

def surfaceCoordinateDerivative (s p : Completion.Surface d.disk) : V2 →L[ℝ] Model 4 := by
  letI := S.completion.surfaceCharts
  exact mfderiv I2 I4 (surfaceCoordinate x d n S s) p

theorem surfaceCoordinate_axis (s p : Completion.Surface d.disk)
    (hp : Completion.surfaceMap d.disk p ∈ (S.atlas.charts s).chart.chart.target) :
    normalProjection (surfaceCoordinate x d n S s p) = 0 := by
  let C := (S.atlas.charts s).chart
  let z := surfaceCoordinate x d n S s p
  have hz : z ∈ C.chart.source := C.chart.map_target hp
  exact (normalProjection_eq_zero_iff z).mpr
    ((C.surface_iff z hz).mp (by
      change C.chart (C.chart.symm (Completion.surfaceMap d.disk p)) ∈ _
      rw [C.chart.right_inv hp]
      exact mem_range_self p))

/-- An actual original lift transition carries each surface coordinate
to the unique target axis coordinate of the very same physical point. -/
theorem surfaceCoordinate_transition (s t p : Completion.Surface d.disk)
    (F : OrbifoldTransition S.bundle (S.atlas.charts s) (S.atlas.charts t))
    (hp : Completion.surfaceMap d.disk p ∈ (S.atlas.charts s).chart.chart.target)
    (hz : surfaceCoordinate x d n S s p ∈ F.change.source) :
    F.change (surfaceCoordinate x d n S s p) = surfaceCoordinate x d n S t p := by
  let z := surfaceCoordinate x d n S s p
  let C := (S.atlas.charts t).chart
  have hw := F.target_subset (F.change.map_source hz)
  have hb : uniformizingMap S.completion n C (F.change z) = Completion.surfaceMap d.disk p := by
    rw [F.base_agreement z hz]
    exact surface_coordinates_readback S s p hp
  have ha : normalProjection (F.change z) = 0 :=
    (actualUniformizingMap_surface_iff S.completion n C (F.change z) hw).mp
      (by rw [hb]; exact mem_range_self p)
  have hn := normalUniformizingCoordinates_eq_self_of_axis n (F.change z) ha
  have hsrc : F.change z ∈ C.chart.source := by
    change normalUniformizingCoordinates n (F.change z) ∈ C.chart.source at hw
    rwa [hn] at hw
  have hval : C.chart (F.change z) = Completion.surfaceMap d.disk p := by
    change C.chart (normalUniformizingCoordinates n (F.change z)) = _ at hb
    rwa [hn] at hb
  exact (C.chart.left_inv hsrc).symm.trans (congrArg C.chart.symm hval)

/-- The original surface transition equality holds as a germ, so its
actual derivative carries both independent tangent slots correctly. -/
theorem surfaceCoordinate_transition_derivative (s t p : Completion.Surface d.disk)
    (F : OrbifoldTransition S.bundle (S.atlas.charts s) (S.atlas.charts t))
    (hp : Completion.surfaceMap d.disk p ∈ (S.atlas.charts s).chart.chart.target)
    (hz : surfaceCoordinate x d n S s p ∈ F.change.source) :
    (fderiv ℝ F.change (surfaceCoordinate x d n S s p)).comp
      (surfaceCoordinateDerivative x d n S s p) =
        surfaceCoordinateDerivative x d n S t p := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.completion.surfaceCharts
  letI := S.completion.surfaceManifold
  have hcoord := surfaceChartCoordinates_contMDiffAt S.completion (S.atlas.charts s).chart p hp
  have hn1 : ∀ᶠ q in 𝓝 p, surfaceCoordinate x d n S s q ∈ F.change.source :=
    hcoord.continuousAt.preimage_mem_nhds (F.change.open_source.mem_nhds hz)
  have hn2 : ∀ᶠ q in 𝓝 p, Completion.surfaceMap d.disk q ∈ (S.atlas.charts s).chart.chart.target :=
    S.completion.surfaceEmbedding.contMDiff.continuous.continuousAt.preimage_mem_nhds
      ((S.atlas.charts s).chart.chart.open_target.mem_nhds hp)
  have heq : (F.change ∘ surfaceCoordinate x d n S s) =ᶠ[𝓝 p]
      surfaceCoordinate x d n S t := by
    filter_upwards [hn1, hn2] with q hq htarget
    exact surfaceCoordinate_transition x d n S s t q F htarget hq
  have hd := heq.mfderiv_eq (I := I2) (I' := I4)
  change mfderiv I2 I4 (F.change ∘ surfaceCoordinate x d n S s) p =
    mfderiv I2 I4 (surfaceCoordinate x d n S t) p at hd
  rw [mfderiv_comp p
    ((F.smooth.contDiffAt (F.change.open_source.mem_nhds hz)).contMDiffAt.mdifferentiableAt (by simp))
    (hcoord.mdifferentiableAt (by simp)), mfderiv_eq_fderiv] at hd
  exact hd

#print axioms surfaceCoordinate_transition_derivative
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P044NativeSurface
