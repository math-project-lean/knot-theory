import KnotHolonomy.ContractRevision20261125.P003.BoundaryCoverConnectionChain
import KnotHolonomy.ContractRevision20261125.P003.BoundaryNativeEndFullChart

/-!
The physical commuting square identifies the actual covering differential
with the original spatial end differential. The original cover connection
therefore reads as the original boundary connection in the actual atlas/end
colour change. L and P are internal geometric suppliers; no new assumption
on the original Raw input or on its connection is introduced here.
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

namespace KnotHolonomy.ContractRevision20261125.P003.BoundaryCoverBoundaryConnection
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Dots.Development.SingularAnalysis SU2HilbertTrace
open ASDSectors ASDAdjoint BoundaryAdjointModel
open BoundaryConnectionRestriction BoundaryEndSliceDerivative BoundaryEndColour
open BoundaryEndAdjointConnection BoundaryCoverConnectionPullback BoundaryCoverConnectionChain

universe u
variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
variable {n : ℕ} {omega : ℝ}

theorem offAxis_normal_ne (C : ASDGeometry.AdaptedNormalChart G)
    (z : OffAxisSource (G := G) n C) : ASDGeometry.normalProjection z.val ≠ 0 := by
  intro hn
  apply z.property.2
  apply (C.surface_iff _ z.property.1).mpr
  simp [ASDGeometry.normalUniformizingCoordinates, hn, NormalCone.coverMap,
    ASDGeometry.tangentialProjection, EuclideanSpace.inner_eq_star_dotProduct]

theorem coverPoint_eq_endSlice (C : ASDGeometry.AdaptedNormalChart G)
    (z : OffAxisSource (G := G) n C) (side : Bool) (t : Completion.PositiveTime)
    (q : Complement (ASDGeometry.endKnot (K := K) side))
    (h : ASDGeometry.uniformizingMap G n C z.val =
      ASDGeometry.openEndMap (d := d) side (endPosition side t q)) :
    coverPoint n C z = endSlice G side t q := Subtype.ext h

/-- Ordinary coordinate tangent of the given physical boundary projection. -/
def boundaryProjectionTangent (side : Bool)
    (P : Model 3 → Complement (ASDGeometry.endKnot (K := K) side))
    (x v : Model 3) : TangentSpace (𝓡 3) (P x) :=
  mfderiv 𝓘(ℝ,Model 3) (𝓡 3) P x
    ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm v)

/-- Equality of actual ambient derivatives, with all coordinate/tangent
identifications and the genuine end inclusion explicitly retained. -/
theorem physical_square_differential (C : ASDGeometry.AdaptedNormalChart G)
    (side : Bool) (t : Completion.PositiveTime)
    (L : Model 3 → Model 4)
    (P : Model 3 → Complement (ASDGeometry.endKnot (K := K) side))
    (x v : Model 3) (hL : DifferentiableAt ℝ L x)
    (hP : MDifferentiableAt 𝓘(ℝ,Model 3) (𝓡 3) P x)
    (hx : L x ∈ OffAxisSource (G := G) n C)
    (hsquare : (ASDGeometry.uniformizingMap G n C ∘ L) =ᶠ[𝓝 x]
      (ASDGeometry.openEndMap (d := d) side ∘ endPosition side t ∘ P)) :
    letI := G.ambientCharts
    ASDGeometry.uniformizingDerivative G n C (L x)
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (L x)).symm (fderiv ℝ L x v)) =
    mfderiv Completion.ambientEndModel (𝓡 4) (ASDGeometry.openEndMap (d := d) side)
      (endPosition side t (P x))
      (endSpatialLift side t (P x) (boundaryProjectionTangent side P x v)) := by
  let ambientCharts := G.ambientCharts
  let ambientManifold := G.ambientManifold
  have hc := (ASDGeometry.uniformizingMap_contMDiffAt G n C hx.1
    (offAxis_normal_ne C ⟨L x,hx⟩)).mdifferentiableAt (by simp)
  have he := (BoundaryNativeEndFullChart.openEndMap_isImmersion G side).contMDiff
    |>.mdifferentiableAt (by simp) (x := endPosition side t (P x))
  have hp := (endPosition_contMDiff (K := K) side t).mdifferentiable (by simp) (P x)
  have hm : mfderiv 𝓘(ℝ,Model 3) (𝓡 4) (ASDGeometry.uniformizingMap G n C ∘ L) x =
      mfderiv 𝓘(ℝ,Model 3) (𝓡 4)
        (ASDGeometry.openEndMap (d := d) side ∘ endPosition side t ∘ P) x :=
    hsquare.mfderiv_eq
  rw [mfderiv_comp x hc hL.mdifferentiableAt,
    mfderiv_comp x he (hp.comp x hP), mfderiv_comp x hp hP] at hm
  have hv := congrArg (fun D => D ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm v)) hm
  rw [mfderiv_eq_fderiv] at hv
  change mfderiv 𝓘(ℝ,Model 4) (𝓡 4) (ASDGeometry.uniformizingMap G n C) (L x)
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (L x)).symm
        (fderiv ℝ L x ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x)
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm v)))) =
    mfderiv Completion.ambientEndModel (𝓡 4) (ASDGeometry.openEndMap (d := d) side)
      (endPosition side t (P x))
      (mfderiv (𝓡 3) Completion.ambientEndModel (endPosition side t) (P x)
        (mfderiv 𝓘(ℝ,Model 3) (𝓡 3) P x
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm v))) at hv
  rw [ContinuousLinearEquiv.apply_symm_apply, endPosition_mfderiv] at hv
  exact hv

/-- The cover tangent and the original end tangent are identical in the
actual complement, after the physical square has fixed their base point. -/
theorem coverTangent_eq_endSpatial (C : ASDGeometry.AdaptedNormalChart G)
    (side : Bool) (t : Completion.PositiveTime)
    (L : Model 3 → Model 4)
    (P : Model 3 → Complement (ASDGeometry.endKnot (K := K) side))
    (x v : Model 3) (hL : DifferentiableAt ℝ L x)
    (hP : MDifferentiableAt 𝓘(ℝ,Model 3) (𝓡 3) P x)
    (hx : L x ∈ OffAxisSource (G := G) n C)
    (hsquare : (ASDGeometry.uniformizingMap G n C ∘ L) =ᶠ[𝓝 x]
      (ASDGeometry.openEndMap (d := d) side ∘ endPosition side t ∘ P)) :
    coverTangent n C ⟨L x,hx⟩ (fderiv ℝ L x v) =
      ASDGeometry.endVector G side (endPosition side t (P x))
        (endPosition_not_surface G side t (P x))
        (endSpatialLift side t (P x) (boundaryProjectionTangent side P x v)) := by
  let ambientCharts := G.ambientCharts
  have hpoint := coverPoint_eq_endSlice C ⟨L x,hx⟩ side t (P x) hsquare.eq_of_nhds
  have hd := physical_square_differential C side t L P x v hL hP hx hsquare
  change ASDGeometry.inclusionDerivativeInverse G (coverPoint n C ⟨L x,hx⟩)
      (ASDGeometry.uniformizingDerivative G n C (L x)
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (L x)).symm (fderiv ℝ L x v))) =
    ASDGeometry.inclusionDerivativeInverse G (endSlice G side t (P x))
      (mfderiv Completion.ambientEndModel (𝓡 4) (ASDGeometry.openEndMap (d := d) side)
        (endPosition side t (P x))
        (endSpatialLift side t (P x) (boundaryProjectionTangent side P x v)))
  rw [hpoint]
  exact congrArg (ASDGeometry.inclusionDerivativeInverse G (endSlice G side t (P x))) hd

/-- Dependent fibre transport is equality transport on the same physical
point, not a choice of a different vector bundle or connection. -/
theorem derivative_fiber_cast (E : FramedSU2Bundle.{u} d G)
    (D : ∀ q : ASDGeometry.Complement G, TangentSpace (𝓡 4) q → Fiber E q)
    {p q : ASDGeometry.Complement G} (h : p = q)
    (v : TangentSpace (𝓡 4) p) (w : TangentSpace (𝓡 4) q) (hv : v = w) :
    D p v = adjointFiberCast E h.symm (D q w) := by
  subst q
  subst w
  rfl

theorem section_fiber_cast (E : FramedSU2Bundle.{u} d G) (T : Section E)
    {p q : ASDGeometry.Complement G} (h : p = q) :
    T p = adjointFiberCast E h.symm (T q) := by
  subst q
  rfl

/-- The composed original cover lift is exactly the actual colour change
of the original boundary adjoint section. -/
theorem pulledLift_eq_actualColour (E : FramedSU2Bundle.{u} d G)
    (C : OrbifoldChart E n omega) (side : Bool) (t : Completion.PositiveTime)
    (T : Section E) (L : Model 3 → Model 4) (x : Model 3)
    (q : Complement (ASDGeometry.endKnot (K := K) side))
    (hx : L x ∈ OffAxisSource (G := G) n C.chart)
    (hp : coverPoint n C.chart ⟨L x,hx⟩ = endSlice G side t q) :
    pulledLift E C T L x = actualColourChange E C ⟨L x,hx⟩ side t q hp
      (boundaryAdjointSection E side t T q) := by
  change _ = actualColourChange E C ⟨L x,hx⟩ side t q hp
    (endColour E side t q (T (endSlice G side t q)))
  rw [actualColourChange_apply]
  change modelIdentification.val (localLift E C T (L x)) =
    atlasColour E C ⟨L x,hx⟩ (adjointFiberCast E hp.symm (T (endSlice G side t q)))
  rw [← section_fiber_cast E T hp]
  unfold localLift
  rw [dite_eq_left hx]
  rfl

/-- Literal connection readback: the same S.coverConnection coefficient,
the same S.nativeAdjoint, and the same original boundary Hilbert connection.
The colour change is forced by the actual matching end/atlas frames. -/
theorem original_boundary_connection_at
    (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions)
    (a : Completion.Surface d) (side : Bool) (t : Completion.PositiveTime) (ht : 1 < t.val)
    (T : Section S.bundle) (hT : SmoothSection S.bundle S.adjoint T)
    (L : Model 3 → Model 4)
    (P : Model 3 → Complement (ASDGeometry.endKnot (K := K) side))
    (x v : Model 3) (hL : DifferentiableAt ℝ L x)
    (hP : MDifferentiableAt 𝓘(ℝ,Model 3) (𝓡 3) P x)
    (hx : L x ∈ OffAxisSource (G := S.completion) n (S.atlas.charts a).chart)
    (hsquare : (ASDGeometry.uniformizingMap S.completion n (S.atlas.charts a).chart ∘ L)
      =ᶠ[𝓝 x] (ASDGeometry.openEndMap (d := d) side ∘ endPosition side t ∘ P)) :
    fderiv ℝ (pulledLift S.bundle (S.atlas.charts a) T L) x v +
      nativeCoefficient S hS a L x v (pulledLift S.bundle (S.atlas.charts a) T L x) =
    actualSColourChange S a ⟨L x,hx⟩ side t (P x)
      (coverPoint_eq_endSlice _ ⟨L x,hx⟩ side t (P x) hsquare.eq_of_nhds)
      (GaugeGeometry.hilbertNativeAdjointConnection (𝓡 3) (S.boundary side).val
        (S.boundary side).property.1 (boundaryAdjointSection S.bundle side t T)
        (P x) (boundaryProjectionTangent side P x v)) := by
  let hp := coverPoint_eq_endSlice (S.atlas.charts a).chart ⟨L x,hx⟩ side t (P x)
    hsquare.eq_of_nhds
  have hd := coverTangent_eq_endSpatial (S.atlas.charts a).chart side t L P x v hL hP hx hsquare
  have hc := derivative_fiber_cast S.bundle (fun q v => S.nativeAdjoint.val T q v) hp _ _ hd
  rw [original_connection_chain_at S hS a T hT L x v hL hx]
  change atlasColour S.bundle (S.atlas.charts a) ⟨L x,hx⟩ _ = _
  rw [hc]
  rw [← actualEndAdjoint_boundaryConnection S hS side t ht (P x)
    (boundaryProjectionTangent side P x v) T hT]
  exact (actualColourChange_apply S.bundle (S.atlas.charts a) ⟨L x,hx⟩
    side t (P x) hp _).symm

/-- The open-chart version used by a local geometric lift supplier. -/
theorem original_boundary_connection_on
    (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions)
    (a : Completion.Surface d) (side : Bool) (t : Completion.PositiveTime) (ht : 1 < t.val)
    (T : Section S.bundle) (hT : SmoothSection S.bundle S.adjoint T)
    (L : Model 3 → Model 4)
    (P : Model 3 → Complement (ASDGeometry.endKnot (K := K) side))
    (U : Set (Model 3)) (hU : IsOpen U) (hL : ContDiffOn ℝ ∞ L U)
    (hP : ContMDiffOn 𝓘(ℝ,Model 3) (𝓡 3) ∞ P U)
    (hLU : MapsTo L U (OffAxisSource (G := S.completion) n (S.atlas.charts a).chart))
    (hsquare : ∀ y ∈ U, ASDGeometry.uniformizingMap S.completion n (S.atlas.charts a).chart
      (L y) = ASDGeometry.openEndMap (d := d) side (endPosition side t (P y)))
    (x : Model 3) (hx : x ∈ U) (v : Model 3) :
    fderiv ℝ (pulledLift S.bundle (S.atlas.charts a) T L) x v +
      nativeCoefficient S hS a L x v (pulledLift S.bundle (S.atlas.charts a) T L x) =
    actualSColourChange S a ⟨L x,hLU hx⟩ side t (P x)
      (coverPoint_eq_endSlice _ ⟨L x,hLU hx⟩ side t (P x) (hsquare x hx))
      (GaugeGeometry.hilbertNativeAdjointConnection (𝓡 3) (S.boundary side).val
        (S.boundary side).property.1 (boundaryAdjointSection S.bundle side t T)
        (P x) (boundaryProjectionTangent side P x v)) := by
  have he : (ASDGeometry.uniformizingMap S.completion n (S.atlas.charts a).chart ∘ L)
      =ᶠ[𝓝 x] (ASDGeometry.openEndMap (d := d) side ∘ endPosition side t ∘ P) := by
    filter_upwards [hU.mem_nhds hx] with y hy
    exact hsquare y hy
  exact original_boundary_connection_at S hS a side t ht T hT L P x v
    ((hL.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp))
    ((hP.contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp)) (hLU hx) he

/-- The connection readback preserves the actual trace-Hilbert norm because
the comparison is the original fibre isometry, not a substituted norm. -/
theorem original_boundary_connection_norm
    (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions)
    (a : Completion.Surface d) (side : Bool) (t : Completion.PositiveTime) (ht : 1 < t.val)
    (T : Section S.bundle) (hT : SmoothSection S.bundle S.adjoint T)
    (L : Model 3 → Model 4)
    (P : Model 3 → Complement (ASDGeometry.endKnot (K := K) side))
    (x v : Model 3) (hL : DifferentiableAt ℝ L x)
    (hP : MDifferentiableAt 𝓘(ℝ,Model 3) (𝓡 3) P x)
    (hx : L x ∈ OffAxisSource (G := S.completion) n (S.atlas.charts a).chart)
    (hsquare : (ASDGeometry.uniformizingMap S.completion n (S.atlas.charts a).chart ∘ L)
      =ᶠ[𝓝 x] (ASDGeometry.openEndMap (d := d) side ∘ endPosition side t ∘ P)) :
    ‖fderiv ℝ (pulledLift S.bundle (S.atlas.charts a) T L) x v +
      nativeCoefficient S hS a L x v (pulledLift S.bundle (S.atlas.charts a) T L x)‖ =
    ‖GaugeGeometry.hilbertNativeAdjointConnection (𝓡 3) (S.boundary side).val
      (S.boundary side).property.1 (boundaryAdjointSection S.bundle side t T)
      (P x) (boundaryProjectionTangent side P x v)‖ := by
  rw [original_boundary_connection_at S hS a side t ht T hT L P x v hL hP hx hsquare]
  exact LinearIsometryEquiv.norm_map _ _

#print axioms coverTangent_eq_endSpatial
#print axioms original_boundary_connection_at
#print axioms original_boundary_connection_on
#print axioms original_boundary_connection_norm

end KnotHolonomy.ContractRevision20261125.P003.BoundaryCoverBoundaryConnection
