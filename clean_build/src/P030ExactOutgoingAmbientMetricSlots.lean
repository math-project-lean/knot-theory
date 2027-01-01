import P030ExactOutgoingBallMetricSlots
import P030ExactOutgoingPhysicalRay
import Mathlib.LinearAlgebra.Determinant
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.Bilinear

/-! Source-only CP032: real ambient two-slot metric in the selected
regular outgoing chart. Reuse independently checked CP031 and CP025;
no Gram matrix, density, or new geometric proof is included. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Manifold
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P030ExactHodge
open P026OriginalContext Geometry.GG02 Geometry.GG02.Outgoing809 Geometry.GP01
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Geometry.SeifertRadialPushIn (ClosedBall4)
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001
open SourceActualTwoCapComplement SourceActualTwoCapDivisor001
open SourceActualCapOrdinaryMetric001 SourceActualCapProjectionMetric001

attribute [local instance]
  KnotHolonomy.ContractRevision20261109.SourceActualBallSmoothAtlas.actualBallChartedSpace

universe u

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hn : 0 < n) (anchor : Circle)

local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion

variable (Q : C0 x d n S hn anchor)

/-- Use the same closed-ball witness as original CP031. The original
ambient representation of the cap metric is defined, not postulated. -/
theorem outgoingExactAmbientMetricSlots
    (i : Q.D7.native.Chart) (q : actual962FullPiece x d n)
    (hi : Q.D7.charts.finite.index i = .inl q) (z : E4)
    (hz : z ∈ Q.D7.native.domain i)
    (hr : Q.D7.native.projection i z ∉ actualTwoCapDivisor x d S.completion) :
    ∃ (l : E4 → outgoingComplementOpen x d) (T : E4 ≃L[ℝ] E4),
      let f : E4 → ClosedBall4 := actualOutgoingClosedBallPoint x d ∘ l
      let b : ClosedBall4 := f z
      let E : E4 →L[ℝ] E4 := mfderiv (𝓡∂ 4) (𝓡 4) (fun c : ClosedBall4 => c.val) b
      let K : E4 →L[ℝ] E4 := mfderiv (𝓡 4) (𝓡∂ 4) f z
      let J : E4 →L[ℝ] E4 := fderiv ℝ (outgoingCapAmbient x d n S hn q) z
      let B : E4 →L[ℝ] E4 →L[ℝ] ℝ := capDownstairsMetric x d n hn Q.g b
      let M : E4 →L[ℝ] E4 →L[ℝ] ℝ :=
        B.bilinearComp T.symm.toContinuousLinearMap T.symm.toContinuousLinearMap
      ((fun t => (f t).val) =ᶠ[𝓝 z] outgoingCapAmbient x d n S hn q) ∧
      T.toContinuousLinearMap = E ∧
      J = T.toContinuousLinearMap.comp K ∧ J.toLinearMap.det ≠ 0 ∧
      ∀ u v : E4, M (J u) (J v) = Q.D8.metric.tensor i z u v := by
  obtain ⟨l, hgerm, hchain, hslots⟩ :=
    outgoingExactBallMetricSlots x d n S hn anchor Q i q hi z hz hr
  let f : E4 → ClosedBall4 := actualOutgoingClosedBallPoint x d ∘ l
  let b : ClosedBall4 := f z
  let E0 : E4 →L[ℝ] E4 := mfderiv (𝓡∂ 4) (𝓡 4) (fun c : ClosedBall4 => c.val) b
  let K : E4 →L[ℝ] E4 := mfderiv (𝓡 4) (𝓡∂ 4) f z
  let J : E4 →L[ℝ] E4 := fderiv ℝ (outgoingCapAmbient x d n S hn q) z
  have hJ : J = E0.comp K := hchain
  obtain ⟨_, hvol⟩ := outgoingExactPhysicalRay x d n S hn anchor Q i q hi z hz hr
  change 0 < physicalCalibratedVolume true (fun k => J (incoming909PhysicalBasis k)) at hvol
  have hcal : physicalCalibratedVolume true (fun k => J (incoming909PhysicalBasis k)) =
      -J.toLinearMap.det := by
    change ((-1 : ℝ) • physicalFourVolume) (fun k => J (incoming909PhysicalBasis k)) =
      -J.toLinearMap.det
    rw [ContinuousAlternatingMap.smul_apply, smul_eq_mul, neg_one_mul, incoming909_frame_jacobian]
  rw [hcal] at hvol
  have hnJ : J.toLinearMap.det ≠ 0 := ne_of_lt (neg_pos.mp hvol)
  have hdet : J.toLinearMap.det = E0.toLinearMap.det * K.toLinearMap.det := by
    calc
      J.toLinearMap.det = (E0.comp K).toLinearMap.det :=
        congrArg (fun A : E4 →L[ℝ] E4 => A.toLinearMap.det) hJ
      _ = E0.toLinearMap.det * K.toLinearMap.det :=
        LinearMap.det_comp E0.toLinearMap K.toLinearMap
  have hnE : E0.det ≠ 0 := by
    intro hzE
    change E0.toLinearMap.det = 0 at hzE
    apply hnJ
    rw [hdet, hzE, zero_mul]
  letI : T2Space E4 := (inferInstance : T2Space (EuclideanSpace ℝ (Fin 4)))
  let T : E4 ≃L[ℝ] E4 := E0.toContinuousLinearEquivOfDetNeZero hnE
  have hT : T.toContinuousLinearMap = E0 :=
    ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero E0 hnE
  have hJT : J = T.toContinuousLinearMap.comp K :=
    hJ.trans (congrArg (fun A : E4 →L[ℝ] E4 => A.comp K) hT.symm)
  have hJv (w : E4) : J w = T (K w) :=
    congrArg (fun A : E4 →L[ℝ] E4 => A w) hJT
  refine ⟨l, T, hgerm, hT, hJT, hnJ, ?_⟩
  intro u v
  let B : E4 →L[ℝ] E4 →L[ℝ] ℝ := capDownstairsMetric x d n hn Q.g b
  change B (T.symm (J u)) (T.symm (J v)) = Q.D8.metric.tensor i z u v
  rw [hJv u, hJv v, T.symm_apply_apply, T.symm_apply_apply]
  exact (hslots u v).symm

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P030ExactHodge
