import P053RetainedSourceChartCore
import P053RetainedSourceGlobalNorm
import P053ChartNormComposition
import GeometryPhysicalSchwartz

/-! Actual retained positive localization. The cutoff is the original
finite invariant native cutoff descended to the same physical base, and
the completion map is proved bounded in the original global I03 norm. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 80000
set_option maxRecDepth 4096
open Set Function MeasureTheory
open scoped Topology ContDiff ENNReal
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013 ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.P002I02
open NativeFiniteJets NativeEuclideanL2 NativeCompactMultipliers NativeSobolevCompletion P038.Cutoffs
namespace P053.RetainedSourceLocalized
open P053E28
universe u
variable {Knot : Representative} {d : ImmersedDisk Knot} {n : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions) [T2Space (Completion.Ambient d)]
  {i : (originalNativeAtlas S).Chart} {K : Set (NativeE 4)}
  (η : NativeCutoff (originalNativeAtlas S) i K)
attribute [local instance] originalAmbientMeasurableSpace originalAmbientBorelSpace
  originalComplementMeasurableSpace originalComplementBorelSpace

 theorem coarse_cutoff_coordinate_zero (z : NativeE 4)
    (hz : z ∈ (originalNativeAtlas S).domain i) (hnot : z ∉ η.carrier) :
    coarseCutoff η ((originalNativeAtlas S).projection i z) = 0 := by
  rw [coarseCutoff_on η z hz]
  exact cutoff_zero_of_out η.support_subset hnot

def localCore : E29RetainedI13.sourceCore S →ₗ[ℝ] Stage S i η.carrier :=
  NativeLocalizedStage.localize (RetainedPacket.ordered S 1) i η.carrier (coarseCutoff η)
    (coarseCutoff_native_smooth (originalNativeAtlas_lift_complete S) η)
    (coarse_cutoff_coordinate_zero S η) (coarseCutoff_support η)

 theorem localCore_readback (a : E29RetainedI13.sourceCore S) (z : NativeE 4) :
    (localCore S η a).val.val i z = η.value z • a.val i z := by
  change coarseCutoff η ((originalNativeAtlas S).projection i z) • a.val i z = _
  by_cases hz : z ∈ (originalNativeAtlas S).domain i
  · rw [coarseCutoff_on η z hz]
  · have ha := a.property.2.2.2 i z hz
    have hleft : coarseCutoff η ((originalNativeAtlas S).projection i z) •
        (0 : NativeOrdered 4 1 ((OriginalNativeColour S) i)) = 0 :=
      @smul_zero ℝ (NativeOrdered 4 1 ((OriginalNativeColour S) i)) _ _
        (coarseCutoff η ((originalNativeAtlas S).projection i z))
    have hright : η.value z • (0 : NativeOrdered 4 1 ((OriginalNativeColour S) i)) = 0 :=
      @smul_zero ℝ (NativeOrdered 4 1 ((OriginalNativeColour S) i)) _ _ (η.value z)
    exact (congrArg (fun T : NativeOrdered 4 1 ((OriginalNativeColour S) i) =>
      coarseCutoff η ((originalNativeAtlas S).projection i z) • T) ha).trans
      (hleft.trans (hright.symm.trans
        (congrArg (fun T : NativeOrdered 4 1 ((OriginalNativeColour S) i) => η.value z • T) ha.symm)))

 theorem localCore_bound (m : ℕ) : ∃ c : ℝ, 0 ≤ c ∧ ∀ a : E29RetainedI13.sourceCore S,
    ‖coreInsertion (E29RetainedI13.orderedForm S hS 1 m) (localCore S η a).val‖ ≤
      c * ‖coreInsertion (E29RetainedI13.orderedForm S hS 1 m) a‖ := by
  letI := originalFullMeasure_finiteOnCompacts S hS
  exact OriginalNativeLocalizationBound.raw_ordered_bound
    (originalNativeAdjoint S) (originalNativeAtlas_lift_complete S)
    (originalNativeConnection S hS) (originalNativeMetric S hS)
    (originalNativeConnection_colour_smooth S hS) (originalNativeConnection_tangent_smooth S hS)
    (originalNativeConnection_firstArrow S hS) m (originalFullMeasure S)
    i η.carrier η.compact_carrier η.carrier_subset
    (coarseCutoff η) (coarseCutoff_native_smooth (originalNativeAtlas_lift_complete S) η)
    (coarse_cutoff_coordinate_zero S η) (coarseCutoff_support η)
    (RetainedPacket.ordered S 1) 12 (fixedCoordinates S hS i) 1

variable (δ : NativeCutoff (originalNativeAtlas S) i η.carrier) (m : ℕ)

def localizePositiveCore : E29RetainedI13.sourceCore S →ₗ[ℝ] SchwartzGraphCompletion 4 12 m :=
  (chartCore S hS i η.carrier η.compact_carrier η.carrier_subset δ m).comp (localCore S η)

 theorem localizePositiveCore_bound : ∃ B : ℝ, ∀ a : E29RetainedI13.sourceCore S,
    ‖localizePositiveCore S hS η δ m a‖ ≤
      B * ‖coreInsertion (E29RetainedI13.orderedForm S hS 1 m) a‖ := by
  exact ChartNormComposition.weighted_localization
    (localCore S η)
    (rawChart S hS i η.carrier η.compact_carrier η.carrier_subset m)
    (physicalInsertion S hS i η.carrier δ m)
    (fun s => coreInsertion (E29RetainedI13.orderedForm S hS 1 m) s.val)
    (coreInsertion (E29RetainedI13.orderedForm S hS 1 m))
    (P038.ChartMatrixTransport.multiplier δ (matrix S hS i) (matrix_smooth S hS i) m)
    1 (by norm_num) (localCore_bound S hS η m)
    (raw_two_sided S hS i η.carrier η.compact_carrier η.carrier_subset δ m)
    (fun s => (physicalInsertion_global_norm S hS i η.carrier
      η.compact_carrier η.carrier_subset δ m s).le.trans_eq (one_mul _).symm)

def localizePositive : completedCore (E29RetainedI13.orderedForm S hS 1 m) →L[ℝ]
    SchwartzGraphCompletion 4 12 m :=
  (localizePositiveCore S hS η δ m).extendOfNorm
    (coreInsertion (E29RetainedI13.orderedForm S hS 1 m))

 theorem localizePositive_core (a : E29RetainedI13.sourceCore S) :
    localizePositive S hS η δ m (coreInsertion (E29RetainedI13.orderedForm S hS 1 m) a) =
      localizePositiveCore S hS η δ m a :=
  LinearMap.extendOfNorm_eq (coreInsertion_denseRange (E29RetainedI13.orderedForm S hS 1 m))
    (localizePositiveCore_bound S hS η δ m) a

/-- One literal physical test is used at every finite order. -/
def physicalTest (a : E29RetainedI13.sourceCore S) : SchwartzMap (NativeE 4) (NativeE 12) :=
  P038.RawPhysicalSchwartz.field (RetainedPacket.ordered S 1) i η.carrier
    η.compact_carrier η.carrier_subset (fixedCoordinates S hS i) δ
    (RetainedFrame.originalPhysicalSource S hS i)
    (RetainedFrame.originalPhysicalSource_smooth S hS i) (localCore S η a)

 theorem physicalTest_apply (a : E29RetainedI13.sourceCore S) (z : NativeE 4) :
    physicalTest S hS η δ a z =
      η.value z • RetainedFrame.originalPhysicalSource S hS i z (a.val i z) := by
  exact (P038.RawPhysicalSchwartz.field_apply (RetainedPacket.ordered S 1) i η.carrier
    η.compact_carrier η.carrier_subset (fixedCoordinates S hS i) δ
    (RetainedFrame.originalPhysicalSource S hS i)
    (RetainedFrame.originalPhysicalSource_smooth S hS i) (localCore S η a) z).trans
    ((congrArg (RetainedFrame.originalPhysicalSource S hS i z)
      (localCore_readback S η a z)).trans
      ((RetainedFrame.originalPhysicalSource S hS i z).map_smul (η.value z) (a.val i z)))

 theorem localizePositiveCore_sameTest (a : E29RetainedI13.sourceCore S) :
    localizePositiveCore S hS η δ m a =
      ((show SchwartzGraphCore 4 12 m from physicalTest S hS η δ a) : SchwartzGraphCompletion 4 12 m) :=
  P038.RawPhysicalSchwartz.original_graph (RetainedPacket.ordered S 1) i η.carrier
    η.compact_carrier η.carrier_subset (fixedCoordinates S hS i) δ
    (RetainedFrame.originalPhysicalSource S hS i)
    (RetainedFrame.originalPhysicalSource_smooth S hS i) m (localCore S η a)

#print axioms localCore_bound
#print axioms localizePositive_core
#print axioms physicalTest_apply
#print axioms localizePositiveCore_sameTest
end P053.RetainedSourceLocalized
