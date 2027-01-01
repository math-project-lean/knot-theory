import KnotHolonomy.ContractRevision20261125.P003.BoundaryScalarConnectionReadback

/-!
The same original scalar connection identity for locally smooth functions.
This is required for contractions with the original locally smooth tangent
extensions in CovariantSobolev.jetAt; no global smoothness of those arbitrary
extensions is silently assumed.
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

namespace KnotHolonomy.ContractRevision20261125.P003.BoundaryLocalScalarConnection
open KnotHolonomy.Dots.SharedGeometry (ImmersedDisk)
open KnotHolonomy.Dots.Development
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Dots.Development.SingularAnalysis.SU2HilbertTrace
open ASDSectors ASDAdjoint BoundaryConnectionRestriction BoundaryEndColour
open BoundaryEndSectionCoordinates BoundaryEndAdjointConnection BoundaryCoverConnectionPullback
open BoundaryCoverBoundaryConnection BoundaryEndAdjointGerm BoundaryScalarConnectionReadback

universe u
variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
variable {n : ℕ} {omega : ℝ}

theorem exists_smooth_boundary_germ_on (E : FramedSU2Bundle.{u} d G) (J : Geometry E)
    (side : Bool) (t : Completion.PositiveTime)
    (q : Complement (ASDGeometry.endKnot (K := K) side))
    (f : Complement (ASDGeometry.endKnot (K := K) side) → HilbertSU2)
    (V : Set (Complement (ASDGeometry.endKnot (K := K) side))) (hV : IsOpen V) (hq : q ∈ V)
    (hf : ContMDiffOn (𝓡 3) 𝓘(ℝ,HilbertSU2) ∞ f V) :
    ∃ T : Section E, SmoothSection E J T ∧ boundaryAdjointSection E side t T =ᶠ[𝓝 q] f := by
  let F := f ∘ endBoundaryLocal G side
  let U := endDomain G side ∩ endBoundaryLocal G side ⁻¹' V
  have hU : IsOpen U := (endBoundaryLocal_smooth G side).continuousOn.isOpen_inter_preimage
    (endDomain_open G side) hV
  have hp : endPosition side t q ∈ endDomain G side := endPosition_not_surface G side t q
  have hpU : endPosition side t q ∈ U := by
    refine ⟨hp,?_⟩
    change endBoundaryLocal G side (endPosition side t q) ∈ V
    rw [endBoundaryLocal_eq G side _ hp]
    exact hq
  have hF : ContMDiffOn Completion.ambientEndModel 𝓘(ℝ,HilbertSU2) ∞ F U :=
    hf.comp ((endBoundaryLocal_smooth G side).mono inter_subset_left) (fun _ hx => hx.2)
  obtain ⟨T,hT,hg⟩ := exists_smooth_end_germ E J side (endPosition side t q) hp F U hU hpU hF
  refine ⟨T,hT,?_⟩
  have h := hg.comp_tendsto (BoundaryEndSliceDerivative.endPosition_contMDiff side t q).continuousAt
  filter_upwards [h] with r hr
  change endAdjointCoefficient E side T (endPosition side t r) =
    f (endBoundaryLocal G side (endPosition side t r)) at hr
  rw [endAdjointCoefficient_endPosition, endBoundaryLocal_eq G side (endPosition side t r)
    (endPosition_not_surface G side t r)] at hr
  exact hr

theorem boundaryColourLift_congr_germ (S : ASDSetup.Raw.{u} d n omega)
    (a : Completion.Surface d) (side : Bool) (t : Completion.PositiveTime)
    (L : Model 3 → Model 4)
    (P : Model 3 → Complement (ASDGeometry.endKnot (K := K) side))
    (f g : Complement (ASDGeometry.endKnot (K := K) side) → HilbertSU2)
    (x : Model 3) (hP : ContinuousAt P x) (hfg : f =ᶠ[𝓝 (P x)] g) :
    boundaryColourLift S a side t L P f =ᶠ[𝓝 x] boundaryColourLift S a side t L P g := by
  have h := hfg.comp_tendsto hP
  filter_upwards [h] with y hy
  change f (P y) = g (P y) at hy
  simp only [boundaryColourLift, hy]

/-- Local smoothness is sufficient for the true connection readback.
In particular it applies to actual smooth moving-field contractions. -/
theorem scalar_connection_readback_local (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions)
    (a : Completion.Surface d) (side : Bool) (t : Completion.PositiveTime) (ht : 1 < t.val)
    (L : Model 3 → Model 4)
    (P : Model 3 → Complement (ASDGeometry.endKnot (K := K) side))
    (U : Set (Model 3)) (hU : IsOpen U) (hL : ContDiffOn ℝ ∞ L U)
    (hP : ContMDiffOn 𝓘(ℝ,Model 3) (𝓡 3) ∞ P U)
    (hLU : MapsTo L U (OffAxisSource (G := S.completion) n (S.atlas.charts a).chart))
    (hsquare : ∀ y ∈ U, ASDGeometry.uniformizingMap S.completion n (S.atlas.charts a).chart
      (L y) = ASDGeometry.openEndMap (d := d) side (endPosition side t (P y)))
    (f : Complement (ASDGeometry.endKnot (K := K) side) → HilbertSU2)
    (V : Set (Complement (ASDGeometry.endKnot (K := K) side))) (hV : IsOpen V)
    (hf : ContMDiffOn (𝓡 3) 𝓘(ℝ,HilbertSU2) ∞ f V)
    (x : Model 3) (hx : x ∈ U) (hxV : P x ∈ V) (v : Model 3) :
    fderiv ℝ (boundaryColourLift S a side t L P f) x v +
      nativeCoefficient S hS a L x v (boundaryColourLift S a side t L P f x) =
    actualSColourChange S a ⟨L x,hLU hx⟩ side t (P x)
      (coverPoint_eq_endSlice _ ⟨L x,hLU hx⟩ side t (P x) (hsquare x hx))
      (GaugeGeometry.hilbertNativeAdjointConnection (𝓡 3) (S.boundary side).val
        (S.boundary side).property.1 f (P x) (boundaryProjectionTangent side P x v)) := by
  obtain ⟨T,hT,hg⟩ := exists_smooth_boundary_germ_on S.bundle S.adjoint side t (P x) f V hV hxV hf
  let g := boundaryAdjointSection S.bundle side t T
  have hgs : ContMDiff (𝓡 3) 𝓘(ℝ,HilbertSU2) ∞ g :=
    boundaryAdjointSection_contMDiff S.bundle S.adjoint side t T hT
  have hfg := boundaryColourLift_congr_germ S a side t L P f g x
    ((hP.contMDiffAt (hU.mem_nhds hx)).continuousAt) hg.symm
  rw [hfg.fderiv_eq,hfg.eq_of_nhds,
    scalar_connection_readback S hS a side t ht L P U hU hL hP hLU hsquare g hgs x hx v,
    original_connection_germ S side g f (P x) hg (boundaryProjectionTangent side P x v)]

#print axioms exists_smooth_boundary_germ_on
#print axioms scalar_connection_readback_local

end KnotHolonomy.ContractRevision20261125.P003.BoundaryLocalScalarConnection
