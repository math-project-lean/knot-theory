import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG24BasedPaths
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21GlobalEndTransport
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG24
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint EndpointIndexContracts
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261114.ActualSmoothScalarPeriod075
open KnotHolonomy.Family KnotComplement
open GG22 GG21ConjugationFunctor
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) {n : ℕ}
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hAb : AbelianBoundary S)

/-- Actual original coefficient integration, not eta raised to a prescribed link. -/
def actualBoundaryPathAction {a b : Complement d.representative} (p : Path a b) :
    AdjointModel ≃ₗᵢ[ℝ] AdjointModel :=
  cartanAdjointHom (Circle.exp (actualSmoothScalarPathValue S hAb true p))

theorem actualBoundaryPathAction_trans {a b c : Complement d.representative}
    (p : Path a b) (q : Path b c) :
    actualBoundaryPathAction x d S hAb (p.trans q) =
      actualBoundaryPathAction x d S hAb p * actualBoundaryPathAction x d S hAb q := by
  unfold actualBoundaryPathAction
  rw [actualSmoothScalarPathValue_trans,Circle.exp_add,map_mul]

theorem actualBoundaryPathAction_symm {a b : Complement d.representative}
    (p : Path a b) :
    actualBoundaryPathAction x d S hAb p.symm = (actualBoundaryPathAction x d S hAb p)⁻¹ := by
  unfold actualBoundaryPathAction
  rw [actualSmoothScalarPathValue_symm,Circle.exp_neg,map_inv]

/-- The SAME pullback cover and SAME original boundary projection. -/
def actualCoverPathAction {a b : ActualBoundaryCover x d n} (p : Path a b) :
    AdjointModel ≃ₗᵢ[ℝ] AdjointModel :=
  actualBoundaryPathAction x d S hAb (p.map (actualBoundaryCoverProjection x d n).continuous)

theorem actualCoverPathAction_trans {a b c : ActualBoundaryCover x d n}
    (p : Path a b) (q : Path b c) :
    actualCoverPathAction x d S hAb (p.trans q) =
      actualCoverPathAction x d S hAb p * actualCoverPathAction x d S hAb q := by
  have he : (p.trans q).map (actualBoundaryCoverProjection x d n).continuous =
      (p.map (actualBoundaryCoverProjection x d n).continuous).trans
        (q.map (actualBoundaryCoverProjection x d n).continuous) := by
    rw [Path.map_trans]
  unfold actualCoverPathAction
  rw [he,actualBoundaryPathAction_trans]

theorem actualCoverPathAction_symm {a b : ActualBoundaryCover x d n} (p : Path a b) :
    actualCoverPathAction x d S hAb p.symm = (actualCoverPathAction x d S hAb p)⁻¹ := by
  have he : p.symm.map (actualBoundaryCoverProjection x d n).continuous =
      (p.map (actualBoundaryCoverProjection x d n).continuous).symm := by
    apply Path.ext
    funext t
    rfl
  unfold actualCoverPathAction
  rw [he,actualBoundaryPathAction_symm]

/-- A concrete global choice on the literal cover. Independence, smoothness,
and parallelness are separate obligations, not premises of this definition. -/
def actualChosenCoverModelFrame (a : ActualBoundaryCover x d n) :
    AdjointModel ≃ₗᵢ[ℝ] AdjointModel :=
  actualCoverPathAction x d S hAb (actualBoundaryBasedPath x d n a)

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG24
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG24.actualCoverPathAction_trans
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG24.actualCoverPathAction_symm
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG24.actualChosenCoverModelFrame
