import P053NormalizedTargetFramePairing

/-! The scalar curry and the genuine target readout agree before any
concrete original geometry is substituted. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 120000
open Set Function
open KnotHolonomy.ContractRevision20261117.SourceForward0306 NativeFiniteJets
namespace P053.NormalizedTargetReadout
universe u v
variable {M : Type u} [TopologicalSpace M] [T2Space M]
  (A : NativeAtlasData M) (V : A.Chart → Type v)
  [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace ℝ (V i)]
  (B : NativeAdjointData A V) (g : NativeMetricData A) (H : NativeHodgeTwoData A V)
  (i : A.Chart) (z : A.domain i)

theorem of_value (r : ℝ) (v : V i × NativeAlternating A.dimension 2 (V i))
    (p : GenuineTargetPairing.Fibre A V B g H i z) (h : v = (p.1,p.2.val)) :
    RawTargetReconstructionData.scalarLift (r • v) =
      r • GenuineTargetPairing.read A V B g H i z p := by
  change RawTargetReconstructionData.scalarLift (r • v) =
    r • RawTargetReconstructionData.scalarLift (p.1,p.2.val)
  exact NormalizedTargetFramePairing.curry_smul r h

#print axioms of_value
end P053.NormalizedTargetReadout
