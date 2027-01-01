import KnotHolonomy.ContractRevision20261029.ActualEndTensorTemporalJet
import KnotHolonomy.ContractRevision20261029.ActualEndTimePullback

/-! Ordinary real-time derivatives of the SAME original smooth tensor
readouts. Extension outside positive time is only a definition; smoothness
is asserted and proved locally where the actual end parameter exists. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter
open scoped Topology ContDiff Manifold

namespace KnotHolonomy.ContractRevision20261029.ActualEndTensorRealTime
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDSectors ASDAdjoint CovariantSobolev
open KnotHolonomy.ContractRevision20261020
open NativeCovariantCalculus NativeProductEndFields NativeProductEndInverse
open NativeProductEndSmoothOneForm NativeProductEndAdjointFrame
open NativeEndParameterGeometry NativeProductEndHilbertConnection
open KnotHolonomy.ContractRevision20261021.ActualProductEndCoordinateChart
open ActualEndTensorReadout ActualEndTensorTemporalJet ActualEndTimePullback

def positiveTimeExtension {V : Type*} [Zero V]
    (f : Completion.PositiveTime → V) : ℝ → V :=
  Function.extend (Subtype.val : Completion.PositiveTime → ℝ) f (fun _ => 0)

theorem positiveTimeExtension_atPositive {V : Type*} [Zero V]
    (f : Completion.PositiveTime → V) (t : Completion.PositiveTime) :
    positiveTimeExtension f t.val = f t :=
  Subtype.val_injective.extend_apply f (fun _ => 0) t

theorem positiveTimeExtension_contDiffAt
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : Completion.PositiveTime → V) (t : Completion.PositiveTime)
    (hf : ContMDiffAt 𝓘(ℝ,ℝ) 𝓘(ℝ,V) ∞ f t) :
    ContDiffAt ℝ ∞ (positiveTimeExtension f) t.val := by
  have h : ContMDiffAt 𝓘(ℝ,ℝ) 𝓘(ℝ,V) ∞
      (fun s : Completion.PositiveTime => positiveTimeExtension f s.val) t := by
    simpa only [positiveTimeExtension_atPositive] using hf
  exact (contMDiffAt_subtype_iff.mp h).contDiffAt

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)

def actualEndTensorRealComponent {r : ℕ} (T : CovariantTensor S.bundle r)
    (z0 : Circle) (side : Bool) (index : Fin r → Fin 4)
    (x : KnotHolonomy.Family.KnotComplement.Complement (ASDGeometry.endKnot (K := K) side)) :
    ℝ → SU2HilbertTrace.HilbertSU2 :=
  positiveTimeExtension (fun t => actualEndTensorComponent S T z0 side index (x,t))

theorem actualEndTensorRealComponent_atPositive {r : ℕ} (T : CovariantTensor S.bundle r)
    (z0 : Circle) (side : Bool) (index : Fin r → Fin 4)
    (p : NativeEndProduct K side) :
    actualEndTensorRealComponent S T z0 side index p.1 p.2.val =
      actualEndTensorComponent S T z0 side index p :=
  positiveTimeExtension_atPositive _ p.2

include hS in
theorem actualEndTensorRealComponent_contDiffAt {r : ℕ} (T : CovariantTensor S.bundle r)
    (hT : letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
      letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
      SmoothTensor AdjointModel T)
    (z0 : Circle) (side : Bool) (anchor : physicalEndOpen S.completion side)
    (index : Fin r → Fin 4) (p : NativeEndProduct K side) :
    ContDiffAt ℝ ∞ (actualEndTensorRealComponent S T z0 side index p.1) p.2.val := by
  apply positiveTimeExtension_contDiffAt
  have h := (actualEndTensorContraction_readout_contMDiffAt S hS T hT z0 side anchor index p).comp
    p.2 (contMDiffAt_const.prodMk contMDiffAt_id)
  exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall (fun t =>
    (actualEndTensorContraction_readout S T z0 side anchor index (p.1,t)).symm))

include hS in
/-- Every tensor degree uses the literal first slot of its SAME original
covariant derivative, with no new smoothness premise on the rough limit. -/
theorem actualEndTensorRealComponent_hasDerivAt {r : ℕ} (T : CovariantTensor S.bundle r)
    (hT : letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
      letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
      SmoothTensor AdjointModel T)
    (z0 : Circle) (side : Bool) (anchor : physicalEndOpen S.completion side)
    (index : Fin r → Fin 4) (p : NativeEndProduct K side) (ht : 1 < p.2.val) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
    HasDerivAt (actualEndTensorRealComponent S T z0 side index p.1)
      (actualEndTensorComponent S
        (nativeCovariantTensor AdjointModel S.metricData.metric S.nativeAdjoint.val T hT)
        z0 side (Fin.cases 0 index) p) p.2.val := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  have hf := (actualEndTensorRealComponent_contDiffAt S hS T hT z0 side anchor index p).differentiableAt (by simp)
  have hF := (actualEndTensorContraction_readout_contMDiffAt S hS T hT z0 side anchor index p).mdifferentiableAt (by simp)
  have hd := actualEndTime_deriv_of_positive_readout p.1.val p.2
    (actualEndTensorRealComponent S T z0 side index p.1) _ hf.hasDerivAt
    (nativeProductEndHilbertSection S.bundle side
      (actualEndTensorContraction S T z0 side anchor index)) hF
    (fun t => (actualEndTensorRealComponent_atPositive S T z0 side index (p.1,t)).trans
      (actualEndTensorContraction_readout S T z0 side anchor index (p.1,t)).symm)
  have he := actualEndTensorCovariant_time_readout S hS T hT z0 side anchor index p ht
  exact hd.trans he.symm ▸ hf.hasDerivAt

#print axioms actualEndTensorRealComponent_hasDerivAt
end KnotHolonomy.ContractRevision20261029.ActualEndTensorRealTime
end
