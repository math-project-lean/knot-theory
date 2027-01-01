import KnotHolonomy.ContractRevision20261125.P003.BoundaryActualConnection
import KnotHolonomy.ContractRevision20261125.P003.BoundaryLocalScalarConnection

/-! Exact local scalar readback of the assembled actual connection.
The same original end connection appears on the right, with the actual
physical projection derivative and the actual corrected colour isometry. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open Set Function Filter Manifold Bundle
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261125.P003.BoundaryActualConnectionReadback
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Dots.Development
open SingularAnalysis.SU2HilbertTrace GaugeGeometry
open BoundaryI01Atlas BoundaryActualFullChart BoundaryActualChartSelection
open BoundaryConnectionRestriction BoundaryCoverConnectionPullback BoundaryActualColourTransition
open BoundaryScalarConnectionReadback BoundaryLocalScalarConnection BoundaryCoverBoundaryConnection
open BoundaryActualConnection BoundaryActualMixedColour
universe u
variable {K : Representative} {d : ImmersedDisk K} {n : ℕ} {omega : ℝ}
abbrev E3 := BoundaryI01Atlas.E3

theorem regular_scalar_readback (S : ASDSetup.Raw.{u} d n omega) (side : Bool)
    (p : Complement (ASDGeometry.endKnot (K := K) side))
    (f : Complement (ASDGeometry.endKnot (K := K) side) → HilbertSU2)
    (x : E3) (hx : x ∈ (regularChart _ p).target)
    (hf : ContMDiffAt (𝓡 3) 𝓘(ℝ,HilbertSU2) ∞ f ((regularChart _ p).symm x)) (v : E3) :
    fderiv ℝ (fun y => f ((regularChart _ p).symm y)) x v +
      regularCoefficient S side p x v (f ((regularChart _ p).symm x)) =
    hilbertNativeAdjointConnection (𝓡 3) (S.boundary side).val (S.boundary side).property.1
      f ((regularChart _ p).symm x) (BoundaryOriginalMetric.chartVelocity _ p x v) := by
  rw [regularCoefficient_apply,hilbertNativeAdjointConnection_apply]
  congr 1
  have hP := ((regularChartPartial _ p).contMDiffOn_invFun.contMDiffAt
    ((regularChart _ p).open_target.mem_nhds hx)).mdifferentiableAt (by simp)
  have h := mvfderiv_comp_apply x (hf.mdifferentiableAt (by simp)) hP
    ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm v)
  rw [mvfderiv_eq_fderiv] at h
  simpa only [ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.apply_symm_apply,
    BoundaryOriginalMetric.chartVelocity,ContinuousLinearEquiv.coe_coe,Function.comp_def] using h

theorem full_colour_lift (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions)
    (side : Bool) (c : Circle)
    (f : Complement (ASDGeometry.endKnot (K := K) side) → HilbertSU2)
    (x : E3) (hx : x ∈ regularDomain S hS side c) :
    colour S hS side c x (f (physicalPoint S side c x)) =
      branchColour (fullLift S hS side c).reverse
        (boundaryColourLift S (endSurfacePoint (d := d) side sliceTime c) side sliceTime
          (lift S hS side c) (physicalPoint S side c) f x) := by
  rw [colour_eq S hS side c x hx,
    boundaryColourLift_eq S (endSurfacePoint (d := d) side sliceTime c) side sliceTime
      (lift S hS side c) (physicalPoint S side c) f x (lift_offAxis S hS side c hx)
      (coverPoint_base S hS side c x hx)]
  rfl

theorem full_scalar_readback (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions)
    (side : Bool) (c : Circle)
    (f : Complement (ASDGeometry.endKnot (K := K) side) → HilbertSU2)
    (V : Set (Complement (ASDGeometry.endKnot (K := K) side))) (hV : IsOpen V)
    (hf : ContMDiffOn (𝓡 3) 𝓘(ℝ,HilbertSU2) ∞ f V)
    (x : E3) (hx : x ∈ regularDomain S hS side c) (hxV : physicalPoint S side c x ∈ V)
    (v : E3) :
    fderiv ℝ (fun y => colour S hS side c y (f (physicalPoint S side c y))) x v +
      fullCoefficient S hS side c x v (colour S hS side c x (f (physicalPoint S side c x))) =
    colour S hS side c x
      (hilbertNativeAdjointConnection (𝓡 3) (S.boundary side).val (S.boundary side).property.1
        f (physicalPoint S side c x) (boundaryProjectionTangent side (physicalPoint S side c) x v)) := by
  let a := endSurfacePoint (d := d) side sliceTime c
  let L := lift S hS side c
  let P := physicalPoint S side c
  let e := branchColour (fullLift S hS side c).reverse
  let F := boundaryColourLift S a side sliceTime L P f
  have he : (fun y => colour S hS side c y (f (P y))) =ᶠ[𝓝 x] (fun y => e (F y)) := by
    filter_upwards [(regularDomain_open S hS side c).mem_nhds hx] with y hy
    exact full_colour_lift S hS side c f y hy
  have hc := scalar_connection_readback_local S hS a side sliceTime sliceTime_gt_one L P
    (regularDomain S hS side c) (regularDomain_open S hS side c)
    ((lift_smooth S hS side c).mono inter_subset_left) (physicalPoint_smooth S hS side c)
    (fun y hy => lift_offAxis S hS side c hy) (fun y hy => physical_square S hS side c hy)
    f V hV hf x hx hxV v
  have hd := congrArg (fun D : E3 →L[ℝ] HilbertSU2 => D v)
    (e.toContinuousLinearEquiv.comp_fderiv (f := F) (x := x))
  change fderiv ℝ (fun y => e (F y)) x v = e (fderiv ℝ F x v) at hd
  rw [he.fderiv_eq,hd,full_colour_lift S hS side c f x hx]
  change e (fderiv ℝ F x v) +
    BoundaryColourMapSmoothness.coefficientConjugation e (nativeCoefficient S hS a L x) v (e (F x)) = _
  rw [BoundaryColourMapSmoothness.coefficientConjugation_apply,e.symm_apply_apply,← e.map_add,hc]
  rw [colour_eq S hS side c x hx]
  rfl

#print axioms regular_scalar_readback
#print axioms full_scalar_readback
end KnotHolonomy.ContractRevision20261125.P003.BoundaryActualConnectionReadback
