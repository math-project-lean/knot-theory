import P026OriginalEndFrame

/-! A parallel gauge in the original end frame is parallel in the SAME
once-chosen global original frame. This is the common calculus bridge for
both actual cap/ordinary overlaps. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 250000
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
open Set Function Filter Manifold Bundle
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P026Ordinary
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261020 NativeCovariantCalculus NativeEndParameterGeometry
open NativeCoverCoefficientCurvature NativeEndHilbertAlongMap NativeProductEndAdjointFrame PositiveWeightSupply
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapEndFrame
open SourceActualTwoCapEndFrameSmooth SourceActualTwoCapFrameConnection SourceActualTwoCapEndReference
open SourceActualCapAttachment
open KnotHolonomy.Dots.Development.ImmersedCobordism

universe u
variable {Knot : Representative} {d : ImmersedDisk Knot} {G : Completion.Geometry d}
  (E : FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E)
  (Aref : ASDConfiguration.SmoothSU2Connection E)
  (Dref : ASDAdjoint.NativeAdjointConnection E J Aref.val.val)
  (boundary : ASDReference.BoundaryConnections (K := Knot))
  (hA : ASDReference.EndReferenceCondition E boundary Aref)
local instance gaugeEndGroup : NormedAddCommGroup ModelEnd := ContinuousLinearMap.toNormedAddCommGroup
local instance gaugeEndSpace : NormedSpace ℝ ModelEnd := ContinuousLinearMap.toNormedSpace

include hA

/-- Exact inverse-frame and gauge composition. The end parallel equation
is consumed once; no ordinary coefficient equation is assumed. -/
theorem actualEndParallel_toGlobal (side : Bool) (anchor : physicalEndOpen G side)
    (P : Model 4 → Complement G) (K : Model 4 → AdjointModel) (z : Model 4)
    (hq : (P z).val ∈ actualEndOpen G side) (ht : 1 < actualAttachedTime d (P z).val) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ContMDiffAt (𝓡 4) (𝓡 4) ∞ P z → ContDiffAt ℝ ∞ K z → ∀ (v : Model 4),
    fderiv ℝ K z v + actualEndBoundaryCoefficient (G := G) boundary side anchor (P z)
        (mfderiv (𝓡 4) (𝓡 4) P z v) (K z) = 0 →
    fderiv ℝ (fun y => (actualGlobalToEndFrame E side (P y)).symm (K y)) z v +
      actualOriginalCoefficients E J Aref Dref (P z) (mfderiv (𝓡 4) (𝓡 4) P z v)
        ((actualGlobalToEndFrame E side (P z)).symm (K z)) = 0 := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro hP hK v hk
  let H := fun y => actualGlobalToEndFrame E side (P y)
  let F := fun y => (H y).symm (K y)
  let C := actualOriginalCoefficients E J Aref Dref (P z) (mfderiv (𝓡 4) (𝓡 4) P z v)
  let R := actualEndBoundaryCoefficient (G := G) boundary side anchor (P z)
    (mfderiv (𝓡 4) (𝓡 4) P z v)
  have hH : ContDiffAt ℝ ∞ (fun y => (H y).toContinuousLinearEquiv.toContinuousLinearMap) z :=
    ((actualGlobalToEndFrame_smoothAt E J side (P z) hq).comp z hP).contDiffAt
  have hHi : ContDiffAt ℝ ∞ (fun y => (H y).symm.toContinuousLinearEquiv.toContinuousLinearMap) z :=
    ((actualEndToGlobalFrame_smoothAt E J side (P z) hq).comp z hP).contDiffAt
  have hF : ContDiffAt ℝ ∞ F z := hHi.clm_apply hK
  have hprod := ((hH.differentiableAt (by simp)).hasFDerivAt.clm_apply
    (hF.differentiableAt (by simp)).hasFDerivAt).fderiv
  have hf : (fun y => (H y).toContinuousLinearEquiv.toContinuousLinearMap (F y)) = K := by
    funext y
    exact (H y).apply_symm_apply (K y)
  rw [hf] at hprod
  have hdv : fderiv ℝ K z v = H z (fderiv ℝ F z v) +
      fderiv ℝ (fun y => (H y).toContinuousLinearEquiv.toContinuousLinearMap) z v (F z) :=
    congrArg (fun L : Model 4 →L[ℝ] AdjointModel => L v) hprod
  have hcol := ((hH.differentiableAt (by simp)).hasFDerivAt.clm_apply
    (hasFDerivAt_const (F z) z)).fderiv
  have hcolv : fderiv ℝ (fun y => H y (F z)) z v =
      fderiv ℝ (fun y => (H y).toContinuousLinearEquiv.toContinuousLinearMap) z v (F z) := by
    have hv := congrArg (fun L : Model 4 →L[ℝ] AdjointModel => L v) hcol
    simpa only [ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.flip_apply, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
      ContinuousLinearEquiv.coe_coe, add_apply, zero_apply, map_zero, zero_add] using hv
  have hc := actualGlobalToEndFrame_referencePDE_along E J Aref Dref boundary hA
    side anchor P z hq ht hP v (F z)
  change fderiv ℝ (fun y => H y (F z)) z v + R (H z (F z)) = H z (C (F z)) at hc
  rw [hcolv] at hc
  have hHF : H z (F z) = K z := (H z).apply_symm_apply (K z)
  change fderiv ℝ F z v + C (F z) = 0
  apply (H z).injective
  rw [map_zero, map_add]
  calc
    _ = H z (fderiv ℝ F z v) +
        (fderiv ℝ (fun y => (H y).toContinuousLinearEquiv.toContinuousLinearMap) z v (F z) +
          R (H z (F z))) := by rw [hc]
    _ = (H z (fderiv ℝ F z v) +
        fderiv ℝ (fun y => (H y).toContinuousLinearEquiv.toContinuousLinearMap) z v (F z)) + R (K z) := by
      rw [← add_assoc, hHF]
    _ = fderiv ℝ K z v + R (K z) := by rw [← hdv]
    _ = 0 := hk

#print axioms actualEndParallel_toGlobal
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P026Ordinary
