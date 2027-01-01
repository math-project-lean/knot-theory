import P053RetainedSourcePairing
import P053RetainedSourceReconstructionBound
import P053RetainedTargetPairing
import P053RetainedSignedCarriers
import P053PhysicalChartLocalization

/-! Actual retained localization/reconstruction at every integer order.
Positive maps extend the original I06 compact-core maps. Negative maps are
exactly their opposite-order continuous duals. The physical duality is a
proved theorem on the original native tests, with no receiving-map port. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 300000
set_option synthInstance.maxHeartbeats 80000
set_option maxRecDepth 4096
open Set Function MeasureTheory
open scoped Topology ContDiff InnerProductSpace
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013 ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.P002I02
open NativeFiniteJets NativeEuclideanL2 NativeSobolevCompletion P038.Cutoffs P038.SignedFourier
namespace P053.RetainedSignedLocalization
universe u
variable {Knot : Representative} {d : ImmersedDisk Knot} {n : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions) [T2Space (Completion.Ambient d)]
  {i : (originalNativeAtlas S).Chart} {K : Set (NativeE 4)}
  (η : NativeCutoff (originalNativeAtlas S) i K)

/-- The necessary support guard is produced by the original cutoff theorem. -/
def guard : NativeCutoff (originalNativeAtlas S) i η.carrier :=
  nativeCutoff (originalNativeAtlas S) i η.carrier η.compact_carrier η.carrier_subset

def sourceTest (a : E29RetainedI13.sourceCore S) : P046.SignedTests.Test 4 12 :=
  RetainedSourceLocalized.physicalTest S hS η (guard S η) a

def targetTest (a : E29RetainedI13.targetCore S hS) : P046.SignedTests.Test 4 12 :=
  RetainedTargetLocalized.physicalTest S hS η (guard S η) a

def sourceLocal (s : ℤ) : PhysicalSigned.Carrier (E29RetainedI13.orderedForm S hS 1) s →L[ℝ] Chart 4 12 s :=
  PhysicalChartLocalization.localize (E29RetainedI13.orderedForm S hS 1)
    (RetainedSourceLocalized.localizePositive S hS η (guard S η))
    (RetainedSourceLocalized.reconstructGlobal S hS η) s

def sourceReconstruct (s : ℤ) : Chart 4 12 s →L[ℝ]
    PhysicalSigned.Carrier (E29RetainedI13.orderedForm S hS 1) s :=
  PhysicalChartLocalization.reconstruct (E29RetainedI13.orderedForm S hS 1)
    (RetainedSourceLocalized.localizePositive S hS η (guard S η))
    (RetainedSourceLocalized.reconstructGlobal S hS η) s

def targetLocal (s : ℤ) : PhysicalSigned.Carrier (E29RetainedI13.targetForm S hS) s →L[ℝ] Chart 4 12 s :=
  PhysicalChartLocalization.localize (E29RetainedI13.targetForm S hS)
    (RetainedTargetLocalized.localizePositive S hS η (guard S η))
    (RetainedTargetLocalized.reconstructGlobal S hS η) s

def targetReconstruct (s : ℤ) : Chart 4 12 s →L[ℝ]
    PhysicalSigned.Carrier (E29RetainedI13.targetForm S hS) s :=
  PhysicalChartLocalization.reconstruct (E29RetainedI13.targetForm S hS)
    (RetainedTargetLocalized.localizePositive S hS η (guard S η))
    (RetainedTargetLocalized.reconstructGlobal S hS η) s

 theorem sourcePositiveCore (m : ℕ) (a : E29RetainedI13.sourceCore S) :
    RetainedSourceLocalized.localizePositive S hS η (guard S η) m
      (coreInsertion (E29RetainedI13.orderedForm S hS 1 m) a) =
      P046.SignedTests.insertion 4 12 (m : ℤ) (sourceTest S hS η a) := by
  rw [RetainedSourceLocalized.localizePositive_core,
    RetainedSourceLocalized.localizePositiveCore_sameTest,P046.SignedTests.insertion_positive]
  rfl

 theorem targetPositiveCore (m : ℕ) (a : E29RetainedI13.targetCore S hS) :
    RetainedTargetLocalized.localizePositive S hS η (guard S η) m
      (coreInsertion (E29RetainedI13.targetForm S hS m) a) =
      P046.SignedTests.insertion 4 12 (m : ℤ) (targetTest S hS η a) := by
  rw [RetainedTargetLocalized.localizePositive_core,
    RetainedTargetLocalized.localizePositiveCore_sameTest,P046.SignedTests.insertion_positive]
  rfl

 theorem sourceReconstructPositiveCore (m : ℕ) (f : P046.SignedTests.Test 4 12) :
    RetainedSourceLocalized.reconstructGlobal S hS η m
      (P046.SignedTests.insertion 4 12 (m : ℤ) f) =
      coreInsertion (E29RetainedI13.orderedForm S hS 1 m)
        (RetainedSourceReconstruction.reconstructCoreStage S hS η f).val := by
  exact (congrArg (RetainedSourceLocalized.reconstructGlobal S hS η m)
    (P046.SignedTests.insertion_positive 4 12 m f)).trans
      (RetainedSourceLocalized.reconstructGlobal_core S hS η (guard S η) m f)

 theorem targetReconstructPositiveCore (m : ℕ) (f : P046.SignedTests.Test 4 12) :
    RetainedTargetLocalized.reconstructGlobal S hS η m
      (P046.SignedTests.insertion 4 12 (m : ℤ) f) =
      coreInsertion (E29RetainedI13.targetForm S hS m)
        (RetainedTargetReconstruction.reconstructCoreStage S hS η f).val := by
  exact (congrArg (RetainedTargetLocalized.reconstructGlobal S hS η m)
    (P046.SignedTests.insertion_positive 4 12 m f)).trans
      (RetainedTargetLocalized.reconstructGlobal_core S hS η (guard S η) m f)

 theorem source_localization_duality (s : ℤ)
    (u : PhysicalSigned.Carrier (E29RetainedI13.orderedForm S hS 1) s)
    (f : P046.SignedTests.Test 4 12) :
    P046.SignedTests.distribution 4 12 s (sourceLocal S hS η s u) f =
      PhysicalSigned.distribution (E29RetainedI13.orderedForm S hS 1) (RetainedSignedI13.sourceDown S hS)
        s u (RetainedSourceReconstruction.reconstructCoreStage S hS η f).val :=
  PhysicalChartLocalization.localization_duality (E29RetainedI13.orderedForm S hS 1)
    (RetainedSignedI13.sourceDown S hS) (RetainedSignedI13.sourceDown_core S hS)
    (RetainedSourceLocalized.localizePositive S hS η (guard S η))
    (RetainedSourceLocalized.reconstructGlobal S hS η) (sourceTest S hS η)
    (fun f => (RetainedSourceReconstruction.reconstructCoreStage S hS η f).val)
    (sourcePositiveCore S hS η) (sourceReconstructPositiveCore S hS η)
    (RetainedSourceLocalized.core_physical_pairing S hS η (guard S η)) s u f

 theorem source_reconstruction_duality (s : ℤ) (u : Chart 4 12 s) (a : E29RetainedI13.sourceCore S) :
    PhysicalSigned.distribution (E29RetainedI13.orderedForm S hS 1) (RetainedSignedI13.sourceDown S hS)
      s (sourceReconstruct S hS η s u) a =
      P046.SignedTests.distribution 4 12 s u (sourceTest S hS η a) :=
  PhysicalChartLocalization.reconstruction_duality (E29RetainedI13.orderedForm S hS 1)
    (RetainedSignedI13.sourceDown S hS) (RetainedSignedI13.sourceDown_core S hS)
    (RetainedSourceLocalized.localizePositive S hS η (guard S η))
    (RetainedSourceLocalized.reconstructGlobal S hS η) (sourceTest S hS η)
    (fun f => (RetainedSourceReconstruction.reconstructCoreStage S hS η f).val)
    (sourcePositiveCore S hS η) (sourceReconstructPositiveCore S hS η)
    (RetainedSourceLocalized.core_physical_pairing S hS η (guard S η)) s u a

 theorem target_localization_duality (s : ℤ)
    (u : PhysicalSigned.Carrier (E29RetainedI13.targetForm S hS) s)
    (f : P046.SignedTests.Test 4 12) :
    P046.SignedTests.distribution 4 12 s (targetLocal S hS η s u) f =
      PhysicalSigned.distribution (E29RetainedI13.targetForm S hS) (RetainedSignedI13.targetDown S hS)
        s u (RetainedTargetReconstruction.reconstructCoreStage S hS η f).val :=
  PhysicalChartLocalization.localization_duality (E29RetainedI13.targetForm S hS)
    (RetainedSignedI13.targetDown S hS) (RetainedSignedI13.targetDown_core S hS)
    (RetainedTargetLocalized.localizePositive S hS η (guard S η))
    (RetainedTargetLocalized.reconstructGlobal S hS η) (targetTest S hS η)
    (fun f => (RetainedTargetReconstruction.reconstructCoreStage S hS η f).val)
    (targetPositiveCore S hS η) (targetReconstructPositiveCore S hS η)
    (RetainedTargetLocalized.core_physical_pairing S hS η (guard S η)) s u f

 theorem target_reconstruction_duality (s : ℤ) (u : Chart 4 12 s) (a : E29RetainedI13.targetCore S hS) :
    PhysicalSigned.distribution (E29RetainedI13.targetForm S hS) (RetainedSignedI13.targetDown S hS)
      s (targetReconstruct S hS η s u) a =
      P046.SignedTests.distribution 4 12 s u (targetTest S hS η a) :=
  PhysicalChartLocalization.reconstruction_duality (E29RetainedI13.targetForm S hS)
    (RetainedSignedI13.targetDown S hS) (RetainedSignedI13.targetDown_core S hS)
    (RetainedTargetLocalized.localizePositive S hS η (guard S η))
    (RetainedTargetLocalized.reconstructGlobal S hS η) (targetTest S hS η)
    (fun f => (RetainedTargetReconstruction.reconstructCoreStage S hS η f).val)
    (targetPositiveCore S hS η) (targetReconstructPositiveCore S hS η)
    (RetainedTargetLocalized.core_physical_pairing S hS η (guard S η)) s u a

#print axioms source_localization_duality
#print axioms source_reconstruction_duality
#print axioms target_localization_duality
#print axioms target_reconstruction_duality
end P053.RetainedSignedLocalization
