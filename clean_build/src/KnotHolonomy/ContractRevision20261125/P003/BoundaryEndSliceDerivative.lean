import KnotHolonomy.ContractRevision20261125.P003.BoundaryConnectionRestriction

/-! Exact spatial restriction of the actual original end differential. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261125.P003.BoundaryEndSliceDerivative
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Family.KnotComplement
open BoundaryConnectionRestriction

variable {K : Representative}

theorem endPosition_contMDiff (side : Bool) (t : Completion.PositiveTime) :
    ContMDiff (𝓡 3) Completion.ambientEndModel ∞ (endPosition (K := K) side t) :=
  contMDiff_subtype_val.prodMk contMDiff_const

theorem endPosition_mfderiv (side : Bool) (t : Completion.PositiveTime)
    (q : Complement (ASDGeometry.endKnot (K := K) side))
    (v : TangentSpace (𝓡 3) q) :
    mfderiv (𝓡 3) Completion.ambientEndModel (endPosition side t) q v =
      endSpatialLift side t q v := by
  have hinc : ContMDiff (𝓡 3) (𝓡 3) ∞
      (Subtype.val : Complement (ASDGeometry.endKnot (K := K) side) → UnitS3) :=
    contMDiff_subtype_val
  have hi := hinc.mdifferentiable (by simp) q
  change mfderiv (𝓡 3) Completion.ambientEndModel
    (fun r : Complement (ASDGeometry.endKnot (K := K) side) => (r.val,t)) q v = _
  rw [mfderiv_prodMk hi mdifferentiableAt_const, mfderiv_const]
  rfl

theorem mvfderiv_endPosition {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (side : Bool) (t : Completion.PositiveTime)
    (q : Complement (ASDGeometry.endKnot (K := K) side))
    (v : TangentSpace (𝓡 3) q) (σ : UnitS3 × Completion.PositiveTime → F)
    (hσ : MDifferentiableAt Completion.ambientEndModel 𝓘(ℝ,F) σ (endPosition side t q)) :
    mvfderiv (𝓡 3) (fun r => σ (endPosition side t r)) q v =
      mvfderiv Completion.ambientEndModel σ (endPosition side t q)
        (endSpatialLift side t q v) := by
  have hp := (endPosition_contMDiff (K := K) side t).mdifferentiable (by simp) q
  change mvfderiv (𝓡 3) (σ ∘ endPosition side t) q v = _
  rw [mvfderiv_comp_apply q hσ hp, endPosition_mfderiv]

#print axioms mvfderiv_endPosition

end KnotHolonomy.ContractRevision20261125.P003.BoundaryEndSliceDerivative
