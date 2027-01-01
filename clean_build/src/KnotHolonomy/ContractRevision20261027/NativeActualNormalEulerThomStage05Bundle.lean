import KnotHolonomy.ContractRevision20261027.NativeActualNormalEulerThomStage01Bundle
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Topology.UniformSpace.HeineCantor
import KnotHolonomy.ContractRevision20261026.NativeActualSourceCapAndLocalChainBundle
import KnotHolonomy.ContractRevision20261027.NativeActualAmbientTopologyBundle
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Analysis.Calculus.Deriv.Shift

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open Set Function Filter Manifold
open scoped Topology ContDiff Manifold InnerProductSpace
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 Completion ASDGeometry ASDNormalConventions
open KnotHolonomy.ContractRevision20261024.NativeProperSourceFrame
open KnotHolonomy.ContractRevision20261026.NativeOriginalCoreOrientationBridge

namespace KnotHolonomy.ContractRevision20261027.NativeActualSignedSheetCoreOrientation

variable {K : Representative} {d : ImmersedDisk K}

/-- The original positive reference volume evaluated on an arbitrary
original tangent frame in an arbitrary original global atlas chart. -/
theorem originalReferenceVolume_frame (d : ImmersedDisk K)
    (a : GlobalBlowupPieces d) (x : E4)
    (hx : x ∈ ((globalPieceChart d a).extend (𝓡∂ 4)).target)
    (v : Fin 4 → TangentSpace (𝓡∂ 4)
      (((globalPieceChart d a).extend (𝓡∂ 4)).symm x)) :
    globalReferenceFourVolume d (((globalPieceChart d a).extend (𝓡∂ 4)).symm x) v =
      globalFourFormExtendedChart d (globalReferenceFourVolume d) a x
        (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis *
      (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.det
        (fun i => mvfderiv (𝓡∂ 4) ((globalPieceChart d a).extend (𝓡∂ 4))
          (((globalPieceChart d a).extend (𝓡∂ 4)).symm x) (v i)) := by
  let w : Fin 4 → E4 := fun i => mvfderiv (𝓡∂ 4) ((globalPieceChart d a).extend (𝓡∂ 4))
    (((globalPieceChart d a).extend (𝓡∂ 4)).symm x) (v i)
  let A := globalFourFormExtendedChart d (globalReferenceFourVolume d) a x
  have h := congrArg (fun f : E4 [⋀^Fin 4]→ₗ[ℝ] ℝ => f w)
    (A.toAlternatingMap.eq_smul_basis_det (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis)
  change globalReferenceFourVolume d (((globalPieceChart d a).extend (𝓡∂ 4)).symm x)
    (fun i => globalExtendedChartTangent d a x (w i)) = _ at h
  have he : (fun i => globalExtendedChartTangent d a x (w i)) = v := by
    funext i
    exact originalExtendedChartTangent_reconstruct d a x hx (v i)
  rw [he] at h
  exact h

/-- Positivity is checked against the actual global atlas, not against a
newly chosen orientation. The reference volume's coefficients are proved
positive relative to that atlas on every original chart. -/
theorem originalPositiveAmbientFrame_of_reference (d : ImmersedDisk K)
    (p : GlobalBlowup d) (v : Fin 4 → TangentSpace (𝓡∂ 4) p)
    (hv : 0 < globalReferenceFourVolume d p v) : PositiveAmbientFrame d p v := by
  obtain ⟨a, ha⟩ := (actual_global_oriented_atlas d).1 p
  let e := (globalPieceChart d a).extend (𝓡∂ 4)
  have he : p ∈ e.source := by
    simpa only [e, OpenPartialHomeomorph.extend_source] using ha
  have hx := e.map_source he
  have hf := originalReferenceVolume_frame d a (e p) hx v
  change globalReferenceFourVolume d (e.symm (e p)) v =
    globalFourFormExtendedChart d (globalReferenceFourVolume d) a (e p)
      (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis *
      (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.det
        (fun i => mvfderiv (𝓡∂ 4) e (e.symm (e p)) (v i)) at hf
  rw [e.left_inv he] at hf
  have hc := globalReferenceFourVolume_orientation d a (e p) hx
  let c := globalFourFormExtendedChart d (globalReferenceFourVolume d) a (e p)
    (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
  let o := globalOrientationCoefficient d a (e p)
  let t := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.det
    (fun i => mvfderiv (𝓡∂ 4) e p (v i))
  have hct : 0 < c * t := by
    change 0 < globalFourFormExtendedChart d (globalReferenceFourVolume d) a (e p)
      (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis *
      (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.det
        (fun i => mvfderiv (𝓡∂ 4) e p (v i))
    rw [← hf]
    exact hv
  have hoc : 0 < o * c := hc
  have hot : 0 < o * t := by
    rcases (mul_pos_iff.mp hoc) with ⟨ho,hc⟩ | ⟨ho,hc⟩
    · rcases (mul_pos_iff.mp hct) with ⟨_,ht⟩ | ⟨hc',_⟩
      · exact mul_pos ho ht
      · exact (not_lt_of_gt hc hc').elim
    · rcases (mul_pos_iff.mp hct) with ⟨hc',_⟩ | ⟨_,ht⟩
      · exact (not_lt_of_gt hc' hc).elim
      · exact mul_pos_of_neg_of_neg ho ht
  exact ⟨a, ha, hot⟩
end KnotHolonomy.ContractRevision20261027.NativeActualSignedSheetCoreOrientation
end
