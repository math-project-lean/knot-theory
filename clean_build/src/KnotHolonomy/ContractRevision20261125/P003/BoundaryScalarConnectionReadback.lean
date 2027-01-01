import KnotHolonomy.ContractRevision20261125.P003.BoundaryCoverBoundaryConnection
import KnotHolonomy.ContractRevision20261125.P003.BoundaryEndAdjointGerm

/-!
The actual connection readback for every original smooth boundary scalar.
The temporary global four-dimensional adjoint section is constructed with
the same boundary germ, then eliminated from the final statement. The
scalar colour lift is exactly the actual end/atlas fibre isometry.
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

namespace KnotHolonomy.ContractRevision20261125.P003.BoundaryScalarConnectionReadback
open KnotHolonomy.Dots.SharedGeometry (ImmersedDisk)
open KnotHolonomy.Dots.Development
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Dots.Development.SingularAnalysis.SU2HilbertTrace
open ASDSectors ASDAdjoint BoundaryConnectionRestriction BoundaryEndColour
open BoundaryEndAdjointConnection BoundaryCoverConnectionPullback BoundaryCoverConnectionChain
open BoundaryCoverBoundaryConnection BoundaryEndAdjointGerm

universe u
variable {K : Representative} {d : ImmersedDisk K}
variable {n : ℕ} {omega : ℝ}

def boundaryColourLift (S : ASDSetup.Raw.{u} d n omega)
    (a : Completion.Surface d) (side : Bool) (t : Completion.PositiveTime)
    (L : Model 3 → Model 4)
    (P : Model 3 → Complement (ASDGeometry.endKnot (K := K) side))
    (f : Complement (ASDGeometry.endKnot (K := K) side) → HilbertSU2)
    (x : Model 3) : HilbertSU2 := by
  classical
  exact if hx : L x ∈ OffAxisSource (G := S.completion) n (S.atlas.charts a).chart then
    if hp : coverPoint n (S.atlas.charts a).chart ⟨L x,hx⟩ = endSlice S.completion side t (P x) then
      actualSColourChange S a ⟨L x,hx⟩ side t (P x) hp (f (P x)) else 0
    else 0

theorem boundaryColourLift_eq (S : ASDSetup.Raw.{u} d n omega)
    (a : Completion.Surface d) (side : Bool) (t : Completion.PositiveTime)
    (L : Model 3 → Model 4)
    (P : Model 3 → Complement (ASDGeometry.endKnot (K := K) side))
    (f : Complement (ASDGeometry.endKnot (K := K) side) → HilbertSU2)
    (x : Model 3) (hx : L x ∈ OffAxisSource (G := S.completion) n (S.atlas.charts a).chart)
    (hp : coverPoint n (S.atlas.charts a).chart ⟨L x,hx⟩ = endSlice S.completion side t (P x)) :
    boundaryColourLift S a side t L P f x = actualSColourChange S a ⟨L x,hx⟩ side t (P x) hp
      (f (P x)) := by
  simp only [boundaryColourLift, dite_eq_left hx, dite_eq_left hp]

theorem original_connection_germ (S : ASDSetup.Raw.{u} d n omega)
    (side : Bool) (f g : Complement (ASDGeometry.endKnot (K := K) side) → HilbertSU2)
    (q : Complement (ASDGeometry.endKnot (K := K) side)) (hg : f =ᶠ[𝓝 q] g)
    (v : TangentSpace (𝓡 3) q) :
    GaugeGeometry.hilbertNativeAdjointConnection (𝓡 3) (S.boundary side).val
      (S.boundary side).property.1 f q v =
    GaugeGeometry.hilbertNativeAdjointConnection (𝓡 3) (S.boundary side).val
      (S.boundary side).property.1 g q v := by
  rw [GaugeGeometry.hilbertNativeAdjointConnection_apply,
    GaugeGeometry.hilbertNativeAdjointConnection_apply,
    mvfderiv_eventuallyEq (𝓡 3) hg, hg.eq_of_nhds]

theorem exists_smooth_lift_germ (S : ASDSetup.Raw.{u} d n omega)
    (a : Completion.Surface d) (side : Bool) (t : Completion.PositiveTime)
    (L : Model 3 → Model 4)
    (P : Model 3 → Complement (ASDGeometry.endKnot (K := K) side))
    (U : Set (Model 3)) (hU : IsOpen U)
    (hLU : MapsTo L U (OffAxisSource (G := S.completion) n (S.atlas.charts a).chart))
    (hsquare : ∀ y ∈ U, ASDGeometry.uniformizingMap S.completion n (S.atlas.charts a).chart
      (L y) = ASDGeometry.openEndMap (d := d) side (endPosition side t (P y)))
    (f : Complement (ASDGeometry.endKnot (K := K) side) → HilbertSU2)
    (hf : ContMDiff (𝓡 3) 𝓘(ℝ,HilbertSU2) ∞ f)
    (x : Model 3) (hx : x ∈ U) (hP : ContinuousAt P x) :
    ∃ T : Section S.bundle, SmoothSection S.bundle S.adjoint T ∧
      boundaryAdjointSection S.bundle side t T =ᶠ[𝓝 (P x)] f ∧
      boundaryColourLift S a side t L P f =ᶠ[𝓝 x] pulledLift S.bundle (S.atlas.charts a) T L := by
  obtain ⟨T,hT,hg⟩ := exists_smooth_boundary_germ S.bundle S.adjoint side t (P x) f hf
  refine ⟨T,hT,hg,?_⟩
  have hgP := hg.comp_tendsto hP
  filter_upwards [hU.mem_nhds hx,hgP] with y hy hgy
  change boundaryAdjointSection S.bundle side t T (P y) = f (P y) at hgy
  have hp := coverPoint_eq_endSlice (S.atlas.charts a).chart ⟨L y,hLU hy⟩ side t (P y)
    (hsquare y hy)
  rw [boundaryColourLift_eq S a side t L P f y (hLU hy) hp,
    pulledLift_eq_actualColour S.bundle (S.atlas.charts a) side t T L y (P y) (hLU hy) hp,
    hgy]
  rfl

/-- Smoothness off the axis of the literal colour lift follows from the
constructed original adjoint germ and proved original orbifold lift smoothness. -/
theorem boundaryColourLift_contDiffOn (S : ASDSetup.Raw.{u} d n omega)
    (a : Completion.Surface d) (side : Bool) (t : Completion.PositiveTime)
    (L : Model 3 → Model 4)
    (P : Model 3 → Complement (ASDGeometry.endKnot (K := K) side))
    (U : Set (Model 3)) (hU : IsOpen U) (hL : ContDiffOn ℝ ∞ L U)
    (hP : ContMDiffOn 𝓘(ℝ,Model 3) (𝓡 3) ∞ P U)
    (hLU : MapsTo L U (OffAxisSource (G := S.completion) n (S.atlas.charts a).chart))
    (hsquare : ∀ y ∈ U, ASDGeometry.uniformizingMap S.completion n (S.atlas.charts a).chart
      (L y) = ASDGeometry.openEndMap (d := d) side (endPosition side t (P y)))
    (f : Complement (ASDGeometry.endKnot (K := K) side) → HilbertSU2)
    (hf : ContMDiff (𝓡 3) 𝓘(ℝ,HilbertSU2) ∞ f) :
    ContDiffOn ℝ ∞ (boundaryColourLift S a side t L P f) U := by
  intro x hx
  obtain ⟨T,hT,_,hg⟩ := exists_smooth_lift_germ S a side t L P U hU hLU hsquare f hf x hx
    ((hP.contMDiffAt (hU.mem_nhds hx)).continuousAt)
  have hs := (pulledLift_contDiffOn S.bundle S.adjoint (S.atlas.charts a) T hT L U hL hLU).contDiffAt
    (hU.mem_nhds hx)
  exact (hs.congr_of_eventuallyEq hg).contDiffWithinAt

/-- Exact scalar connection identity for arbitrary original smooth f.
The global test section used in the proof is absent from the conclusion. -/
theorem scalar_connection_readback (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions)
    (a : Completion.Surface d) (side : Bool) (t : Completion.PositiveTime) (ht : 1 < t.val)
    (L : Model 3 → Model 4)
    (P : Model 3 → Complement (ASDGeometry.endKnot (K := K) side))
    (U : Set (Model 3)) (hU : IsOpen U) (hL : ContDiffOn ℝ ∞ L U)
    (hP : ContMDiffOn 𝓘(ℝ,Model 3) (𝓡 3) ∞ P U)
    (hLU : MapsTo L U (OffAxisSource (G := S.completion) n (S.atlas.charts a).chart))
    (hsquare : ∀ y ∈ U, ASDGeometry.uniformizingMap S.completion n (S.atlas.charts a).chart
      (L y) = ASDGeometry.openEndMap (d := d) side (endPosition side t (P y)))
    (f : Complement (ASDGeometry.endKnot (K := K) side) → HilbertSU2)
    (hf : ContMDiff (𝓡 3) 𝓘(ℝ,HilbertSU2) ∞ f)
    (x : Model 3) (hx : x ∈ U) (v : Model 3) :
    fderiv ℝ (boundaryColourLift S a side t L P f) x v +
      nativeCoefficient S hS a L x v (boundaryColourLift S a side t L P f x) =
    actualSColourChange S a ⟨L x,hLU hx⟩ side t (P x)
      (coverPoint_eq_endSlice _ ⟨L x,hLU hx⟩ side t (P x) (hsquare x hx))
      (GaugeGeometry.hilbertNativeAdjointConnection (𝓡 3) (S.boundary side).val
        (S.boundary side).property.1 f (P x) (boundaryProjectionTangent side P x v)) := by
  obtain ⟨T,hT,hg,hgl⟩ := exists_smooth_lift_germ S a side t L P U hU hLU hsquare f hf x hx
    ((hP.contMDiffAt (hU.mem_nhds hx)).continuousAt)
  rw [hgl.fderiv_eq,hgl.eq_of_nhds,
    original_boundary_connection_on S hS a side t ht T hT L P U hU hL hP hLU hsquare x hx v,
    original_connection_germ S side _ f (P x) hg (boundaryProjectionTangent side P x v)]

#print axioms exists_smooth_lift_germ
#print axioms boundaryColourLift_contDiffOn
#print axioms scalar_connection_readback

end KnotHolonomy.ContractRevision20261125.P003.BoundaryScalarConnectionReadback
