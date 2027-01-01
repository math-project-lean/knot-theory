import KnotHolonomy.ContractRevision20261031.ActualAbelianBoundaryScalarConnection
import KnotHolonomy.ContractRevision20261031.FixedLocalClosedScalarPrimitive

/-!
A local primitive of the literal scalar coefficient of the ORIGINAL
Abelian boundary connection. The ball and primitive are selected from
the original chart and hAb before any boundary kernel element. Smoothness,
closedness and the compact bounds of the radial construction are derived
internally. No global gauge or period condition is introduced.
SOURCE_ONLY until matching kernel-on and recursive-axiom receipts pass.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold
open scoped Topology ContDiff Manifold

namespace KnotHolonomy.ContractRevision20261031.ActualAbelianBoundaryLocalPrimitive
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 EndpointIndexContracts
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Dots.Development.ManifoldConnections
open ActualAbelianBoundaryScalarConnection FixedLocalClosedScalarPrimitive

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega)

/-- Every derivative appearing here is a derivative of the same actual
scalar connection. The concluding reconstruction is an equality with the
original chart matrix form, with its unchanged generator H. -/
theorem exists_actualBoundaryChartScalarPrimitive
    (hAb : AbelianBoundary S) (side : Bool)
    (a : Complement (ASDGeometry.endKnot (K := K) side))
    (z0 : ComplementCoordinates) (hz0 : z0 ∈ (extChartAt (𝓡 3) a).target) :
    ∃ R : ℝ, 0 < R ∧ Metric.closedBall z0 R ⊆ (extChartAt (𝓡 3) a).target ∧
      ∃ psi : ComplementCoordinates → ℝ,
        psi z0 = 0 ∧ ContDiffOn ℝ ∞ psi (Metric.ball z0 R) ∧
        (∀ z ∈ Metric.ball z0 R,
          HasFDerivAt psi (actualBoundaryChartScalarConnection S side a z) z) ∧
        (∀ z ∈ Metric.ball z0 R, ∀ v : ComplementCoordinates,
          complementChartForm (ASDGeometry.endKnot (K := K) side)
            (S.boundary side).val a z v = fderiv ℝ psi z v • H) := by
  let beta := actualBoundaryChartScalarConnection S side a
  obtain ⟨R,hR,hRU,hpsi,hpsi0,hd⟩ := exists_local_scalar_primitive
    (extChartAt (𝓡 3) a).target (isOpen_extChartAt_target a) beta
    (actualBoundaryChartScalarConnection_contDiffOn S side a)
    (fun z hz v w => actualBoundaryChartScalarConnection_closed S hAb side a z hz v w)
    z0 hz0
  refine ⟨R,hR,hRU,radialScalarPrimitive beta z0,hpsi0,hpsi,hd,?_⟩
  intro z hz v
  rw [(hd z hz).fderiv]
  exact actualBoundaryChartScalarConnection_reconstruct S hAb side a z v

#print axioms exists_actualBoundaryChartScalarPrimitive
end KnotHolonomy.ContractRevision20261031.ActualAbelianBoundaryLocalPrimitive
end
