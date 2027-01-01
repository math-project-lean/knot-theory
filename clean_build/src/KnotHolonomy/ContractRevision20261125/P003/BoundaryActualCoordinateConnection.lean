import KnotHolonomy.ContractRevision20261125.P003.BoundaryCoverBoundaryConnection
import KnotHolonomy.ContractRevision20261125.P003.BoundaryActualNativeLift
import KnotHolonomy.ContractRevision20261125.P003.BoundaryI01Atlas

/-!
Actual full three-dimensional native charts and the actual original
connection. The smooth full-axis lift is obtained from the same hS; the
punctured physical projection is literally nativeTubeCoveredParam, composed
with the inverse of the original longitude/normal Cartesian chart.
-/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Bundle Manifold
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261125.P003.BoundaryActualCoordinateConnection
open KnotHolonomy.Dots.SharedGeometry (ImmersedDisk)
open KnotHolonomy.Dots.Development
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Family.KnotComplement KnotHolonomy.Family.KnotNormalTwoFrame
open KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotTubularNeighborhood
open SphereIntegration SingularAnalysis.SU2HilbertTrace
open ASDSectors ASDAdjoint BoundaryConnectionRestriction BoundaryEndColour
open BoundaryEndAdjointConnection BoundaryCoverConnectionPullback BoundaryCoverConnectionChain
open BoundaryCoverBoundaryConnection BoundaryI01Atlas BoundaryNativeEndChart

universe u
variable {K : Representative} {d : ImmersedDisk K}
variable {n : ℕ} {omega : ℝ}

def puncturedChartDomain (Y : Representative) (c : Circle) : Set (Model 3) :=
  fullChartDomain Y c ∩ {x | (splitModel x).2 ≠ 0}

theorem puncturedChartDomain_open (Y : Representative) (c : Circle) :
    IsOpen (puncturedChartDomain Y c) :=
  (fullChartDomain_open Y c).inter
    (isClosed_singleton.isOpen_compl.preimage (continuous_snd.comp splitModel.continuous))

def chartSourcePoint (Y : Representative) (c : Circle) (x : Model 3)
    (hx : x ∈ puncturedChartDomain Y c) : nativeTubeSourceOpen Y :=
  ⟨(fullChart c).symm x, fullChartDomain_lift Y c hx.1, hx.2⟩

/-- A totalization only outside the declared punctured chart domain. On that
domain this is exactly the existing original nativeTubeCoveredParam. -/
def coordinateBoundaryProjection (Y : Representative) (n : ℕ) (c : Circle)
    (x : Model 3) : Complement Y := by
  classical
  exact if hx : x ∈ puncturedChartDomain Y c then
    nativeTubeCoveredParam Y n (chartSourcePoint Y c x hx) else chosenPoint Y

theorem coordinateBoundaryProjection_eq (Y : Representative) (n : ℕ) (c : Circle)
    (x : Model 3) (hx : x ∈ puncturedChartDomain Y c) :
    coordinateBoundaryProjection Y n c x = nativeTubeCoveredParam Y n
      (chartSourcePoint Y c x hx) := by
  exact dite_eq_left hx

theorem coordinateBoundaryProjection_coe (Y : Representative) (n : ℕ) (c : Circle)
    (x : Model 3) (hx : x ∈ puncturedChartDomain Y c) :
    (coordinateBoundaryProjection Y n c x).val = fullProjection Y n c x := by
  rw [coordinateBoundaryProjection_eq Y n c x hx]
  rfl

theorem coordinateBoundaryProjection_contMDiffOn (Y : Representative) (n : ℕ) (hn : n ≠ 0)
    (c : Circle) :
    ContMDiffOn 𝓘(ℝ,Model 3) (𝓡 3) ∞ (coordinateBoundaryProjection Y n c)
      (puncturedChartDomain Y c) := by
  intro x hx
  apply ContMDiffAt.contMDiffWithinAt
  apply (ContMDiffAt.subtypeVal_comp_iff (I := 𝓘(ℝ,Model 3)) (I' := (𝓡 3))
    (complementOpen Y) (coordinateBoundaryProjection Y n c) x).mp
  apply (fullProjection_localDiffeomorph Y n hn c x hx.1 hx.2).contMDiffAt.congr_of_eventuallyEq
  filter_upwards [(puncturedChartDomain_open Y c).mem_nhds hx] with y hy
  exact coordinateBoundaryProjection_coe Y n c y hy

def coordinateLiftDomain (c : Circle) (U : Set Source) : Set (Model 3) :=
  (fullChart c).target ∩ (fullChart c).symm ⁻¹' U

def coordinateLift (c : Circle) (L : Source → Model 4) : Model 3 → Model 4 :=
  L ∘ (fullChart c).symm

theorem coordinateLiftDomain_open (c : Circle) {U : Set Source} (hU : IsOpen U) :
    IsOpen (coordinateLiftDomain c U) :=
  (fullChart c).continuousOn_symm.isOpen_inter_preimage (fullChart c).open_target hU

theorem coordinateLiftDomain_axis (c : Circle) {U : Set Source} (hU : (c,(0 : E2)) ∈ U) :
    fullChart c (c,(0 : E2)) ∈ coordinateLiftDomain c U := by
  have hc : (c,(0 : E2)) ∈ (fullChart c).source := by
    simpa [fullChart,longitudeChart] using mem_chart_source BoundaryI01Atlas.E1 c
  refine ⟨(fullChart c).map_source hc,?_⟩
  change (fullChart c).symm (fullChart c (c,(0 : E2))) ∈ U
  rw [(fullChart c).left_inv hc]
  exact hU

theorem coordinateLiftDomain_subset (Y : Representative) (c : Circle) {U : Set Source}
    (hU : U ⊆ BoundaryFullCore.fullDomain Y) :
    coordinateLiftDomain c U ⊆ fullChartDomain Y c := by
  intro x hx
  refine ⟨hx.1,?_⟩
  have h : (fullChart c).symm x ∈ BoundaryFullCore.fullDomain Y :=
    hU (a := (fullChart c).symm x) hx.2
  change ‖((fullChart c).symm x).2‖ < tubeRadius Y at h
  exact h

theorem coordinateLift_smooth (c : Circle) (L : Source → Model 4) (U : Set Source)
    (hL : ContMDiffOn sourceModel 𝓘(ℝ,Model 4) ∞ L U) :
    ContDiffOn ℝ ∞ (coordinateLift c L) (coordinateLiftDomain c U) := by
  exact (hL.comp ((fullChart_symm_contMDiffOn c).mono inter_subset_left)
    (fun _ hx => hx.2)).contDiffOn

theorem coordinate_physical_square (S : ASDSetup.Raw.{u} d n omega)
    (a : Completion.Surface d) (side : Bool) (t : Completion.PositiveTime)
    (c : Circle) (U : Set Source) (L : Source → Model 4)
    (hsquare : ∀ y ∈ U, ASDGeometry.uniformizingMap S.completion n (S.atlas.charts a).chart
      (L y) = endTubePoint (d := d) side t (tubeSourceCover n y))
    (x : Model 3) (hx : x ∈ coordinateLiftDomain c U)
    (hxp : x ∈ puncturedChartDomain (ASDGeometry.endKnot (K := K) side) c) :
    ASDGeometry.uniformizingMap S.completion n (S.atlas.charts a).chart (coordinateLift c L x) =
      ASDGeometry.openEndMap (d := d) side (endPosition side t
        (coordinateBoundaryProjection (ASDGeometry.endKnot (K := K) side) n c x)) := by
  rw [coordinateLift, Function.comp_apply, hsquare _ hx.2]
  change ASDGeometry.openEndMap (d := d) side
      (fullProjection (ASDGeometry.endKnot (K := K) side) n c x,t) =
    ASDGeometry.openEndMap (d := d) side
      ((coordinateBoundaryProjection (ASDGeometry.endKnot (K := K) side) n c x).val,t)
  rw [coordinateBoundaryProjection_coe _ n c x hxp]

def CoordinateReadback (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions)
    (a : Completion.Surface d) (side : Bool) (t : Completion.PositiveTime)
    (c : Circle) (L : Model 3 → Model 4) (V : Set (Model 3)) : Prop :=
  ∀ x ∈ V, (splitModel x).2 ≠ 0 →
    ∃ (hxL : L x ∈ OffAxisSource (G := S.completion) n (S.atlas.charts a).chart)
      (hp : coverPoint n (S.atlas.charts a).chart ⟨L x,hxL⟩ =
        endSlice S.completion side t
          (coordinateBoundaryProjection (ASDGeometry.endKnot (K := K) side) n c x)),
      ∀ (T : Section S.bundle), SmoothSection S.bundle S.adjoint T → ∀ v : Model 3,
      fderiv ℝ (pulledLift S.bundle (S.atlas.charts a) T L) x v +
        nativeCoefficient S hS a L x v (pulledLift S.bundle (S.atlas.charts a) T L x) =
      actualSColourChange S a ⟨L x,hxL⟩ side t
        (coordinateBoundaryProjection (ASDGeometry.endKnot (K := K) side) n c x) hp
        (GaugeGeometry.hilbertNativeAdjointConnection (𝓡 3) (S.boundary side).val
          (S.boundary side).property.1 (boundaryAdjointSection S.bundle side t T)
          (coordinateBoundaryProjection (ASDGeometry.endKnot (K := K) side) n c x)
          (boundaryProjectionTangent side
            (coordinateBoundaryProjection (ASDGeometry.endKnot (K := K) side) n c) x v))

/-- Applies to any actual smooth native lift, including a slice of a later
four-dimensional local lift diffeomorphism. -/
theorem coordinate_readback_of_native_lift
    (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions)
    (a : Completion.Surface d) (side : Bool) (t : Completion.PositiveTime) (ht : 1 < t.val)
    (c : Circle) (U : Set Source) (L : Source → Model 4)
    (hU : IsOpen U) (hUD : U ⊆ BoundaryFullCore.fullDomain (ASDGeometry.endKnot (K := K) side))
    (hL : ContMDiffOn sourceModel 𝓘(ℝ,Model 4) ∞ L U)
    (hLU : ∀ x ∈ U, L x ∈ ASDGeometry.uniformizingSource S.completion n (S.atlas.charts a).chart)
    (hsquare : ∀ x ∈ U, ASDGeometry.uniformizingMap S.completion n (S.atlas.charts a).chart
      (L x) = endTubePoint (d := d) side t (tubeSourceCover n x)) :
    CoordinateReadback S hS a side t c (coordinateLift c L) (coordinateLiftDomain c U) := by
  let Y := ASDGeometry.endKnot (K := K) side
  let V := coordinateLiftDomain c U
  let P := coordinateBoundaryProjection Y n c
  have hV := coordinateLiftDomain_open c hU
  have hVD := coordinateLiftDomain_subset Y c hUD
  have hLc := coordinateLift_smooth c L U hL
  intro x hx hx0
  have hxp : x ∈ puncturedChartDomain Y c := ⟨hVD hx,hx0⟩
  have hp := coordinate_physical_square S a side t c U L hsquare x hx hxp
  have hxL : coordinateLift c L x ∈ OffAxisSource (G := S.completion) n
      (S.atlas.charts a).chart := by
    refine ⟨hLU _ hx.2,?_⟩
    rw [hp]
    exact endPosition_not_surface S.completion side t (P x)
  have hs : (ASDGeometry.uniformizingMap S.completion n (S.atlas.charts a).chart ∘
      coordinateLift c L) =ᶠ[𝓝 x]
      (ASDGeometry.openEndMap (d := d) side ∘ endPosition side t ∘ P) := by
    filter_upwards [hV.mem_nhds hx,(puncturedChartDomain_open Y c).mem_nhds hxp] with y hy hyp
    exact coordinate_physical_square S a side t c U L hsquare y hy hyp
  refine ⟨hxL,coverPoint_eq_endSlice _ ⟨_,hxL⟩ side t (P x) hp,?_⟩
  intro T hT v
  exact original_boundary_connection_at S hS a side t ht T hT (coordinateLift c L) P x v
    ((hLc.contDiffAt (hV.mem_nhds hx)).differentiableAt (by simp))
    (((coordinateBoundaryProjection_contMDiffOn Y n (Nat.ne_of_gt hS.metric.1) c).contMDiffAt
      ((puncturedChartDomain_open Y c).mem_nhds hxp)).mdifferentiableAt (by simp)) hxL hs

/-- Closed actual-S construction: each actual axis point has a full native
three-dimensional chart, a smooth pulled original connection including the
axis, and exact physical boundary connection readback off the axis. -/
theorem actual_native_coordinate_connection
    (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions)
    (side : Bool) (t : Completion.PositiveTime) (ht : 1 < t.val) (c : Circle) :
    let a := endSurfacePoint (d := d) side t c
    ∃ (V : Set (Model 3)) (L : Model 3 → Model 4),
      IsOpen V ∧ fullChart c (c,(0 : E2)) ∈ V ∧
      V ⊆ fullChartDomain (ASDGeometry.endKnot (K := K) side) c ∧
      ContDiffOn ℝ ∞ L V ∧
      MapsTo L V (ASDGeometry.uniformizingSource S.completion n (S.atlas.charts a).chart) ∧
      ContDiffOn ℝ ∞ (nativeCoefficient S hS a L) V ∧
      (∀ x ∈ V, ASDGeometry.uniformizingMap S.completion n (S.atlas.charts a).chart (L x) =
        endTubePoint (d := d) side t (tubeSourceCover n ((fullChart c).symm x))) ∧
      CoordinateReadback S hS a side t c L V := by
  let a := endSurfacePoint (d := d) side t c
  obtain ⟨U,L,reverse,hU,haxis,hUD,hL,hLU,hsquare,_⟩ :=
    BoundaryActualNativeLift.actual_native_lift S hS side t ht c
  let V := coordinateLiftDomain c U
  let Lc := coordinateLift c L
  have hV := coordinateLiftDomain_open c hU
  have hLc := coordinateLift_smooth c L U hL
  have hLV : MapsTo Lc V
      (ASDGeometry.uniformizingSource S.completion n (S.atlas.charts a).chart) :=
    fun _ hx => hLU _ hx.2
  refine ⟨V,Lc,hV,coordinateLiftDomain_axis c haxis,
    coordinateLiftDomain_subset _ c hUD,hLc,hLV,
    nativeCoefficient_smooth S hS a Lc V hV hLc hLV,?_,?_⟩
  · intro x hx
    exact hsquare _ hx.2
  · exact coordinate_readback_of_native_lift S hS a side t ht c U L hU hUD hL hLU hsquare

#print axioms coordinateBoundaryProjection_contMDiffOn
#print axioms coordinate_readback_of_native_lift
#print axioms actual_native_coordinate_connection

end KnotHolonomy.ContractRevision20261125.P003.BoundaryActualCoordinateConnection
