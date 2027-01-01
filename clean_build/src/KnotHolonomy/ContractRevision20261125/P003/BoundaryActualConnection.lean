import KnotHolonomy.ContractRevision20261125.P003.BoundaryActualMetric
import KnotHolonomy.ContractRevision20261125.P003.BoundaryNativeChristoffel
import KnotHolonomy.ContractRevision20261125.P003.BoundaryColourMapSmoothness
import KnotHolonomy.ContractRevision20261125.P003.BoundaryActualMixedColour

/-! Actual connection coefficients on the SAME original S-dependent atlas.
Full charts use exactly hS.coverConnection, the chosen actual lift and its
necessary constant Weyl correction. Retained charts use the literal original
boundary tangent form. The Christoffel term is the original metric formula. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open Set Function Filter Manifold Bundle
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261125.P003.BoundaryActualConnection
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.Dots.Development
open SingularAnalysis.SU2HilbertTrace GaugeGeometry NativeFiniteJets
open BoundaryI01Atlas BoundaryActualFullChart BoundaryActualChartSelection
open BoundaryConnectionRestriction BoundaryCoverConnectionPullback BoundaryActualColourTransition
universe u
variable {K : Representative} {d : ImmersedDisk K} {n : ℕ} {omega : ℝ}
abbrev E3 := BoundaryI01Atlas.E3

def fullCoefficient (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions)
    (side : Bool) (c : Circle) (x : E3) : E3 →L[ℝ] HilbertSU2 →L[ℝ] HilbertSU2 :=
  BoundaryColourMapSmoothness.coefficientConjugation (branchColour (fullLift S hS side c).reverse)
    (nativeCoefficient S hS (endSurfacePoint (d := d) side sliceTime c) (lift S hS side c) x)

theorem fullCoefficient_smooth (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions)
    (side : Bool) (c : Circle) :
    ContDiffOn ℝ ∞ (fullCoefficient S hS side c) (nativeDomain S hS side c) :=
  BoundaryColourMapSmoothness.coefficientConjugation_smooth _ _ _
    (nativeCoefficient_smooth S hS (endSurfacePoint (d := d) side sliceTime c)
      (lift S hS side c) (nativeDomain S hS side c) (nativeDomain_open S hS side c)
      (lift_smooth S hS side c) (fun _ hx => lift_mem_uniform S hS side c hx))

def regularBilinear (S : ASDSetup.Raw.{u} d n omega) (side : Bool)
    (p : Complement (ASDGeometry.endKnot (K := K) side)) (x : E3) :
    E3 →ₗ[ℝ] HilbertSU2 →ₗ[ℝ] HilbertSU2 :=
  LinearMap.mk₂ ℝ (fun v w =>
    hilbertAdjointOneForm (𝓡 3) (S.boundary side).val (S.boundary side).property.1
      ((regularChart _ p).symm x) w (BoundaryOriginalMetric.chartVelocity _ p x v))
    (by intro v w z; simp [map_add])
    (by intro r v w; simp [map_smul])
    (by intro v w z; simp [map_add])
    (by intro r v w; simp [map_smul])

def regularCoefficient (S : ASDSetup.Raw.{u} d n omega) (side : Bool)
    (p : Complement (ASDGeometry.endKnot (K := K) side)) (x : E3) :
    E3 →L[ℝ] HilbertSU2 →L[ℝ] HilbertSU2 :=
  (((LinearMap.toContinuousLinearMap : (HilbertSU2 →ₗ[ℝ] HilbertSU2) ≃ₗ[ℝ]
      HilbertSU2 →L[ℝ] HilbertSU2).toLinearMap).comp (regularBilinear S side p x)).toContinuousLinearMap

theorem regularCoefficient_apply (S : ASDSetup.Raw.{u} d n omega) (side : Bool)
    (p : Complement (ASDGeometry.endKnot (K := K) side)) (x v : E3) (w : HilbertSU2) :
    regularCoefficient S side p x v w = adjoint
      (tangentFormToSU2 (𝓡 3) (S.boundary side).val (S.boundary side).property.1
        ((regularChart _ p).symm x) (BoundaryOriginalMetric.chartVelocity _ p x v)) w := by
  exact hilbertAdjointOneForm_apply (𝓡 3) (S.boundary side).val (S.boundary side).property.1
    ((regularChart _ p).symm x) w (BoundaryOriginalMetric.chartVelocity _ p x v)

theorem regularCoefficient_eval_smooth (S : ASDSetup.Raw.{u} d n omega) (side : Bool)
    (p : Complement (ASDGeometry.endKnot (K := K) side)) (v : E3) (w : HilbertSU2) :
    ContDiffOn ℝ ∞ (fun x => regularCoefficient S side p x v w) (regularChart _ p).target := by
  have hs := hilbertNativeAdjointConnection_evaluation_contMDiff (𝓡 3)
    (S.boundary side).val (S.boundary side).property.1 (S.boundary side).property.2
    (fun _ => w) contMDiff_const
  have h := (hs.comp_contMDiffOn (BoundaryOriginalMetric.tangentChart_smooth _ p v)).contDiffOn
  apply h.congr
  intro x hx
  rw [regularCoefficient_apply]
  simp only [hilbertNativeAdjointConnection_apply,mvfderiv_const,zero_apply,zero_add]
  rfl

theorem regularCoefficient_smooth (S : ASDSetup.Raw.{u} d n omega) (side : Bool)
    (p : Complement (ASDGeometry.endKnot (K := K) side)) :
    ContDiffOn ℝ ∞ (regularCoefficient S side p) (regularChart _ p).target := by
  intro x hx
  have h : ContMDiffAt 𝓘(ℝ,E3) 𝓘(ℝ,E3 →L[ℝ] HilbertSU2 →L[ℝ] HilbertSU2) ∞
      (regularCoefficient S side p) x := by
    apply contMDiffAt_clm_apply_iff.mpr
    intro v
    apply contMDiffAt_clm_apply_iff.mpr
    intro w
    exact ((regularCoefficient_eval_smooth S side p v w).contDiffAt
      ((regularChart _ p).open_target.mem_nhds hx)).contMDiffAt
  exact h.contDiffAt.contDiffWithinAt

def coefficient (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions) (side : Bool) :
    (BoundaryActualAtlas.atlas S hS side).Chart → E3 → E3 →L[ℝ] HilbertSU2 →L[ℝ] HilbertSU2
  | .inl c => fullCoefficient S hS side c
  | .inr p => regularCoefficient S side p

def connection (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions) (side : Bool) :
    LocalConnectionCoefficients (BoundaryActualAtlas.atlas S hS side) (fun _ => HilbertSU2) :=
  BoundaryNativeChristoffel.withMetric _ _ (BoundaryActualMetric.metric S hS side)
    (coefficient S hS side)

theorem coefficient_smooth (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions)
    (side : Bool) (i : (BoundaryActualAtlas.atlas S hS side).Chart) :
    ContDiffOn ℝ ∞ ((connection S hS side).coefficient i)
      ((BoundaryActualAtlas.atlas S hS side).domain i) := by
  cases i with
  | inl c => exact fullCoefficient_smooth S hS side c
  | inr p => exact regularCoefficient_smooth S side p

theorem christoffel_smooth (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions)
    (side : Bool) (i : (BoundaryActualAtlas.atlas S hS side).Chart) :
    ContDiffOn ℝ ∞ ((connection S hS side).christoffel i)
      ((BoundaryActualAtlas.atlas S hS side).domain i) :=
  BoundaryNativeChristoffel.christoffel_smooth _ (BoundaryActualMetric.metric S hS side) i

#print axioms connection
#print axioms coefficient_smooth
#print axioms christoffel_smooth
end KnotHolonomy.ContractRevision20261125.P003.BoundaryActualConnection
