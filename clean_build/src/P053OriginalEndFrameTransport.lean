import P026OriginalEndFrame
import KnotHolonomy.ContractRevision20261125.P003.BoundaryEndColour

/- Original source P053OriginalEndColourBridge.lean; SHA256 0bee7cfaaecb0f514be299eb9e605ace7f73dbad590e01d3a094517d74b2f9dd. -/
#check "P053OriginalEndColourBridge_IMPORTS_READY"

/-! The P003 trace-Hilbert end colour and the original GG21/P026 end
coordinates are the same literal bundle frame.  All equalities below keep
the physical fibre and its actual end point.  No frame law is a premise. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 250000
set_option maxRecDepth 4096
open Set Function Bundle Manifold
open scoped Topology Manifold ContDiff InnerProductSpace

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P053OriginalEndColour
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.Family.KnotComplement
open KnotHolonomy.ContractRevision20261020 NativeEndParameterGeometry PositiveWeightSupply
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapEndFrame
open Geometry.GG21EndFrame Geometry.GG21EndAdjoint Geometry.GG21PhysicalCoefficient
open P026Ordinary
open KnotHolonomy.ContractRevision20261125.P003 BoundaryEndColour BoundaryConnectionRestriction
open KnotHolonomy.Dots.Development.SingularAnalysis SU2HilbertTrace

universe u
variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
  (E : FramedSU2Bundle.{u} d G)

#check "P053OriginalEndColourBridge_originalEndFrame_at_slice_BEGIN"

theorem originalEndFrame_at_slice (side : Bool) (t : Completion.PositiveTime)
    (q : Complement (endKnot (K := K) side))
    (hq : (endSlice G side t q).val ∈ actualEndOpen G side) :
    originalEndFrame E side (endSlice G side t q) hq = endFrame E side t q := by
  apply LinearIsometryEquiv.ext
  intro v
  exact (originalEndFrame_apply E side (endSlice G side t q) hq v).trans
    (endFrame_apply E side t q v).symm

#check "P053OriginalEndColourBridge_actualEndAdjointFrame_eq_original_BEGIN"

theorem actualEndAdjointFrame_eq_original (side : Bool) (q : Complement G)
    (hq : q.val ∈ actualEndOpen G side) (A : Fiber E q) :
    actualEndAdjointFrame E side q hq A = originalAdjointEndFrame E side q hq A := by
  apply Subtype.ext
  apply ContinuousLinearMap.ext
  intro v
  exact (nativeEndAdjointValue_eq_actualFrame E side q hq A v).symm.trans
    (originalAdjointEndFrame_column E side q hq A v).symm

#check "P053OriginalEndColourBridge_endColour_eq_original_BEGIN"

theorem endColour_eq_original (side : Bool) (t : Completion.PositiveTime)
    (q : Complement (endKnot (K := K) side))
    (hq : (endSlice G side t q).val ∈ actualEndOpen G side)
    (A : Fiber E (endSlice G side t q)) :
    endColour E side t q A = BoundaryAdjointModel.modelIdentification.val
      (originalAdjointEndFrame E side (endSlice G side t q) hq A) := by
  change BoundaryAdjointModel.modelIdentification.val
      (BoundaryAdjointConjugation.conjugation (endFrame E side t q) A) = _
  apply congrArg BoundaryAdjointModel.modelIdentification.val
  apply Subtype.ext
  apply ContinuousLinearMap.ext
  intro v
  change AdjointFiber.toEnd SU2Model
      (BoundaryAdjointConjugation.conjugation (endFrame E side t q) A) v =
    AdjointFiber.toEnd SU2Model (originalAdjointEndFrame E side (endSlice G side t q) hq A) v
  rw [BoundaryAdjointConjugation.toEnd_conjugation,
    originalAdjointEndFrame_column E side (endSlice G side t q) hq A v,
    originalEndAdjointValue_frame E side (endSlice G side t q) hq A v,
    originalEndFrame_at_slice E side t q hq]
  rfl

#check "P053OriginalEndColourBridge_endColour_global_coordinates_BEGIN"

theorem endColour_global_coordinates (side : Bool) (t : Completion.PositiveTime)
    (q : Complement (endKnot (K := K) side))
    (hq : (endSlice G side t q).val ∈ actualEndOpen G side)
    (A : Fiber E (endSlice G side t q)) :
    endColour E side t q A = BoundaryAdjointModel.modelIdentification.val
      (actualGlobalToEndFrame E side (endSlice G side t q)
        ((actualOriginalFrame E (endSlice G side t q)).symm A)) := by
  rw [actualGlobalToEndFrame_read E side (endSlice G side t q) hq,
    LinearIsometryEquiv.apply_symm_apply, actualEndAdjointFrame_eq_original]
  exact endColour_eq_original E side t q hq A

#check "P053OriginalEndColourBridge_inverse_endColour_global_coordinates_BEGIN"

theorem inverse_endColour_global_coordinates (side : Bool) (t : Completion.PositiveTime)
    (q : Complement (endKnot (K := K) side))
    (hq : (endSlice G side t q).val ∈ actualEndOpen G side) (b : HilbertSU2) :
    (actualOriginalFrame E (endSlice G side t q)).symm ((endColour E side t q).symm b) =
      (actualGlobalToEndFrame E side (endSlice G side t q)).symm
        (BoundaryAdjointModel.modelIdentification.val.symm b) := by
  apply (actualGlobalToEndFrame E side (endSlice G side t q)).injective
  rw [LinearIsometryEquiv.apply_symm_apply]
  apply BoundaryAdjointModel.modelIdentification.val.injective
  exact (endColour_global_coordinates E side t q hq ((endColour E side t q).symm b)).symm.trans
    ((endColour E side t q).apply_symm_apply b |>.trans
      (BoundaryAdjointModel.modelIdentification.val.apply_symm_apply b).symm)

#print axioms originalEndFrame_at_slice
#print axioms endColour_eq_original
#print axioms endColour_global_coordinates
#print axioms inverse_endColour_global_coordinates
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P053OriginalEndColour

end -- close the original noncomputable section

/- Original source P053OriginalEndCoefficientRetiming.lean; SHA256 b04cb1d619a440c653c7c07f72acccdf4bf5e0c9804fe2312ff718497bec2037. -/
/-! The actual original end coefficient depends only on the boundary map
and its full derivative. Two smooth physical postings with the same local
boundary projection therefore have the same pulled-back coefficient,
including time directions. No connection equation is an input. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 180000
open Set Function Filter Manifold Bundle
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P053OriginalEndFull
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 ASDGeometry ASDAdjoint
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261020 NativeEndHilbertAlongMap
open NativeCovariantCalculus NativeProductEndAdjointFrame NativeEndParameterGeometry PositiveWeightSupply
open NativeCoverCoefficientCurvature
open KnotHolonomy.Family.KnotComplement
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapEndFrame
open SourceActualTwoCapEndFrameSmooth SourceActualTwoCapFrameConnection SourceActualCapAttachment
open P026Ordinary
universe u
variable {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d)
  (boundary : ASDReference.BoundaryConnections (K := K))

private theorem model_coefficient_eq (side : Bool)
    (p q : Complement (endKnot (K := K) side)) (v w : Model 3)
    (hp : p = q) (hv : v = w) :
    actualEndModelCoefficient ⟨(boundary side).val p v,(boundary side).property.1 p v⟩ =
      actualEndModelCoefficient ⟨(boundary side).val q w,(boundary side).property.1 q w⟩ := by
  subst q
  subst w
  rfl

theorem coefficient_along_eq (side : Bool) (a b : physicalEndOpen G side)
    (P Q : Model 4 → Complement G) (z : Model 4)
    (hp : (P z).val ∈ actualEndOpen G side)
    (hq : (Q z).val ∈ actualEndOpen G side) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ContMDiffAt (𝓡 4) (𝓡 4) ∞ P z →
    ContMDiffAt (𝓡 4) (𝓡 4) ∞ Q z →
    (fun y => endBoundary G side a (P y)) =ᶠ[𝓝 z]
      (fun y => endBoundary G side b (Q y)) →
    ∀ v : Model 4,
    actualEndBoundaryCoefficient (G := G) boundary side a (P z)
      (mfderiv (𝓡 4) (𝓡 4) P z v) =
    actualEndBoundaryCoefficient (G := G) boundary side b (Q z)
      (mfderiv (𝓡 4) (𝓡 4) Q z v) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro hP hQ he v
  have hbp := (endBoundary_contMDiffAt G side a (P z) hp).mdifferentiableAt (by simp)
  have hbq := (endBoundary_contMDiffAt G side b (Q z) hq).mdifferentiableAt (by simp)
  have hdp := mfderiv_comp_apply z hbp (hP.mdifferentiableAt (by simp)) v
  have hdq := mfderiv_comp_apply z hbq (hQ.mdifferentiableAt (by simp)) v
  have he' := congrArg (fun L : Model 4 →L[ℝ] Model 3 => L v)
    (he.mfderiv_eq (I := 𝓡 4) (I' := 𝓡 3))
  have hd : mfderiv (𝓡 4) (𝓡 3) (endBoundary G side a) (P z)
      (mfderiv (𝓡 4) (𝓡 4) P z v) =
      mfderiv (𝓡 4) (𝓡 3) (endBoundary G side b) (Q z)
        (mfderiv (𝓡 4) (𝓡 4) Q z v) := hdp.symm.trans (he'.trans hdq)
  have hv : endBoundary G side a (P z) = endBoundary G side b (Q z) :=
    he.self_of_nhds
  exact model_coefficient_eq boundary side _ _ _ _ hv hd

#print axioms coefficient_along_eq
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P053OriginalEndFull

end -- close the original noncomputable section
