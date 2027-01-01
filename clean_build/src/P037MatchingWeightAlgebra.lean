import P037BandFieldBase

/-! Positive scalar weights preserve the actual calibrated two-form Hodge
subspace and act in all scalar/one/two-form coefficient slots. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 300000
open Set Function Manifold
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P037MatchingWeight
open P037Hodge P037BandFields
open P026Hodge
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ContractRevision20261109.SourceActualEndHodgeTransport
open KnotHolonomy.ContractRevision20261109.SourceOrientedHodgeModel
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ContractRevision20261020.NativeMetricCoordinates
open KnotHolonomy.FullContracts20261013.ASDGeometry
universe u v
variable {X : Type u} {F : Type v}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem calibratedHodge_smul (b : Module.Basis (Fin 4) ℝ X)
    (g : X →L[ℝ] X →L[ℝ] ℝ) (σ r : ℝ) (A : X [⋀^Fin 2]→L[ℝ] F) :
    calibratedHodge b g σ (r • A) = r • calibratedHodge b g σ A := by
  apply actualTwoFormFrameCoefficient_injective b
  have hs (B : X [⋀^Fin 2]→L[ℝ] F) :
      actualTwoFormFrameCoefficient (r • B) b =
        fun k => r • actualTwoFormFrameCoefficient B b k := by
    funext k
    rfl
  rw [calibratedHodge_coefficients,hs,hs,calibratedHodge_coefficients]
  exact calibratedCoefficients_map (metricGram b g) σ
    (actualTwoFormFrameCoefficient A b) (r • ContinuousLinearMap.id ℝ F)

def packetWeight (g : E4 →L[ℝ] E4 →L[ℝ] ℝ) (σ r : ℝ)
    (s : Packet (V:=F) g σ) : Packet (V:=F) g σ :=
  (r • s.1,r • s.2.1,⟨r • s.2.2.val,by
    rw [calibratedHodge_smul,s.2.2.property]⟩)

theorem packetWeight_coefficients (g : E4 →L[ℝ] E4 →L[ℝ] ℝ) (σ r : ℝ)
    (s : Packet (V:=F) g σ) :
    coefficients (packetWeight g σ r s) = r • coefficients s := rfl

#print axioms calibratedHodge_smul
#print axioms packetWeight
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P037MatchingWeight
