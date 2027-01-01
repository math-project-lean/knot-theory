import P026OrdinaryGlobalFrameLaws

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
open Set Function Filter Manifold Bundle
open scoped Topology ContDiff Manifold

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P026Ordinary
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261026 NativeActualSectionUnitaryFrame
open KnotHolonomy.ContractRevision20261020 NativeCovariantCalculus NativeOrbifoldLiftRegularity

universe u
variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
  (E : FramedSU2Bundle.{u} d G)

open KnotHolonomy.ContractRevision20261020.NativeCoverCoefficientCurvature
open KnotHolonomy.ContractRevision20261020.NativeCoverGradientRelation
open KnotHolonomy.ContractRevision20261020.NativeCoverCartanCalculus

variable (J : ASDAdjoint.Geometry E) (Aref : ASDConfiguration.SmoothSU2Connection E)
  (Dref : ASDAdjoint.NativeAdjointConnection E J Aref.val.val)

def actualOriginalCoefficients (q : Complement G) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    TangentSpace (𝓡 4) q →L[ℝ] AdjointModel →L[ℝ] AdjointModel :=
  originalFrameConnection E (actualAmbientSection E) (actualAmbientSection_smooth E)
    J Aref Dref (actualOriginalPoint E q)

theorem actualOriginalCoefficients_read (q : Complement G) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ (v : TangentSpace (𝓡 4) q) (T : AdjointModel),
    actualOriginalCoefficients E J Aref Dref q v T =
      (actualOriginalFrame E q).symm (Dref.val
        (originalFrameSection E (actualAmbientSection E) (actualAmbientSection_smooth E) T) q v) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro v T
  rfl

theorem actualRetainedFrame_coefficients {ν : ℕ} {omega : ℝ}
    (C : OrbifoldChart E ν omega) (B : CoverCoefficients)
    (hB : CoverConnectionCondition E C J Aref.val.val Dref B)
    (z : OffAxisSource ν C.chart) (v : Model 4) (T : AdjointModel) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    fderiv ℝ (fun w => actualRetainedFrame E C w T) z.val v +
      B z.val v (actualRetainedFrame E C z.val T) =
    actualRetainedFrame E C z.val
      (actualOriginalCoefficients E J Aref Dref (coverPoint ν C.chart z)
        (coverTangent ν C.chart z v) T) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  let t := originalFrameSection E (actualAmbientSection E) (actualAmbientSection_smooth E) T
  have ht : SmoothSection E J t := actualOriginalFrame_smooth E J T
  have heq : (fun w => actualRetainedFrame E C w T) =ᶠ[𝓝 z.val] localLift E C t := by
    filter_upwards [C.offAxis_open.mem_nhds z.property] with w hw
    rw [actualRetainedFrame_read E C ⟨w,hw⟩ T]
    simp only [localLift, dite_eq_left hw, t, actualOriginalFrame_section]
  have hd := heq.fderiv_eq (𝕜 := ℝ)
  have hc := coverDirection_localLift E C J Aref Dref B hB t ht z v
  change fderiv ℝ (localLift E C t) z.val v + B z.val v (localLift E C t z.val) = _ at hc
  rw [← hd, ← heq.self_of_nhds] at hc
  refine hc.trans ?_
  rw [actualRetainedFrame_read, actualOriginalCoefficients_read,
    LinearIsometryEquiv.apply_symm_apply]

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P026Ordinary
