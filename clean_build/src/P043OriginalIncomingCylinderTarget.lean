import P043OriginalIncomingCylinderTwo
import P043NativeDenseHodge
import P053N12RawTargetOriginalNativeHodgeData

/-! The original incoming forward target is the genuine scalar plus SD2
native target on the full cylinder. The actual physical Hodge equation
extends across the complete axis by the proved dense smooth reading. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 360000
set_option maxRecDepth 8192
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043OriginalIncomingCylinderTarget
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceActualCapSphereRegularity
open Geometry.GG26CanonicalFibre Geometry.GG41Original
open P037OriginalFlat P037NativeAtlas P037SameWitness P037ActualNative P037Hodge P037BandFields
open P043RotationNativeCoordinates P039FlatSignedSource P043RotationPhysicalCutoff
open P043OriginalIncomingCylinderTensor P043OriginalIncomingCylinderCore
open P043OriginalIncomingCylinderHodge P043NativeLocalTensorDescent
open KnotHolonomy.P002I02 KnotHolonomy.P036OriginalNativePhysicalCore
open KnotHolonomy.P036OriginalNativeHodgeData
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013.ASDCharacteristicNumbers
open KnotHolonomy.ContractRevision20261110.SourceActualIncomingBallNative001 (incomingNativeSphereMap)
open KnotHolonomy.ContractRevision20261110.SourceActualIncomingBoundaryNative001 (incomingNativeSphereMap_divisor_iff)
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : AbelianBoundary S) (pos : ASDNormalConventions.PositiveNormalConvention S)
  (anchor : Circle) (hR : ReductionEndCondition S.bundle S.normalReduction)
  (tau : capAttachmentTimeOpen x d) (hn : 0<n) (w : Paired x d n S hn anchor)
local notation "J" => SphereTimeModel
local notation "C" => P043IncomingCylinderAtlas.oldCharts
local notation "cv" => P043IncomingCylinderAtlas.oldCharts_cover
local notation "O" => P043OriginalIncomingCylinderLocal.known x d n
local notation "F" => incomingCylinderFiniteDiffeomorph n
local notation "A" => ofDiffeomorphicCover J C cv
local notation "V" => nativeFibres x d S hS hAb anchor A
local notation "B" => nativeCoefficients x d S hS hAb anchor A
local notation "Rout" => nativeOrdered x d S hS hAb anchor A
local notation "Raout" => nativeAlternating x d S hS hAb anchor A 2
local notation "g" => P037ProductOriented.incomingCylinderMetric x d n hn S hS
local notation "H" => P039ActualCapHodge.nativeData x d S hS hAb anchor A g nativeBasis
local notation "V0" => InitialFibre x d S hS hAb anchor
local instance : NormedAddCommGroup V0 := P043InitialFibreInstances.normed x d S hS hAb anchor
local instance : InnerProductSpace ℝ V0 := P043InitialFibreInstances.inner x d S hS hAb anchor
variable (Ra : NativeAlternatingTensorData (originalNativeAtlas S) (OriginalNativeColour S) (originalNativeAdjoint S) 2)
  (R2 : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S) (originalNativeAdjoint S) 2)

set_option maxHeartbeats 1000000 in
theorem selfDual_known (s : SelfDualCore S hS Ra) (i) (z : E4)
    (hz : z∈(C i).target) (hk : (C i).symm z∈O) :
    (H).star i z ((twoLinear x d n S hS hAb anchor hR tau hn w Ra R2 s.val).val i z)=
      (twoLinear x d n S hS hAb anchor hR tau hn w Ra R2 s.val).val i z := by
  classical
  by_cases hlo : ((C i).symm z).2≤2+w.B.gamma/3
  · rw [two_low x d n S hS hAb anchor hR tau hn w Ra R2 s.val i z hz hk hlo,map_zero]
  have ht : 2<((C i).symm z).2 := by
    have hg : 0 < w.B.gamma := w.B.gamma_pos
    have hh := lt_of_not_ge hlo
    linarith
  have hr : incomingNativeSphereMap n ((C i).symm z).1∉Set.range KnotHolonomy.Unknotting.KnotType.unknotRepresentative := by
    rcases hk with hl|hr
    · exact False.elim ((not_lt_of_ge ht.le) hl)
    · exact hr
  let p : active := ⟨(C i).symm z,
    (fun ha=>hr ((incomingNativeSphereMap_divisor_iff n _).mpr ha)),by
      change (0:ℝ)<((C i).symm z).2
      exact lt_trans (by norm_num : (0:ℝ)<2) ht⟩
  let T := positivePull x d n S hS hAb anchor hR tau p i z
    (physicalAlternating S Ra s.val (point x d n S p))
  let c := gIncoming x d n S hn anchor w.B p.val
  have hread : (twoLinear x d n S hS hAb anchor hR tau hn w Ra R2 s.val).val i z=c • T :=
    two_active_read x d n S hS hAb anchor hR tau hn w Ra R2 s.val p i z hz rfl
  have hpTime : 1<p.val.2 := by
    change (1:ℝ)<((C i).symm z).2
    exact lt_trans (by norm_num : (1:ℝ)<2) ht
  have hpositive := positiveSelfDual x d n S hS hAb anchor hR tau hn p hpTime
    i z hz rfl (physicalAlternating S Ra s.val (point x d n S p))
    (physicalAlternating_selfDual S hS Ra R2 s (point x d n S p))
  have hnative := P039ActualCapHodge.nativeData_actual
    x d S hS hAb anchor A g nativeBasis i z T
  have hfixed : (H).star i z T=T := hnative.trans hpositive
  have hscaled : (H).star i z (c • T)=c • T :=
    (((H).star i z).toLinearMap.map_smul' c T).trans
      (congrArg (fun W : E4 [⋀^Fin 2]→L[ℝ]V0 => c • W) hfixed)
  exact (congrArg (fun W : E4 [⋀^Fin 2]→L[ℝ]V0 => (H).star i z W) hread).trans
    (hscaled.trans hread.symm)

theorem selfDual (s : SelfDualCore S hS Ra) (i) (z : E4) (hz : z∈(C i).target) :
    (H).star i z ((twoLinear x d n S hS hAb anchor hR tau hn w Ra R2 s.val).val i z)=
      (twoLinear x d n S hS hAb anchor hR tau hn w Ra R2 s.val).val i z := by
  exact P043NativeDenseHodge.selfDual A V B Raout H (regularSet J C O)
    (fun i=>chart_dense x d n S hS anchor hn w i (C i).target (C i).open_target (Subset.refl _))
    (twoLinear x d n S hS hAb anchor hR tau hn w Ra R2 s.val)
    (fun i z hz ho=>selfDual_known x d n S hS hAb anchor hR tau hn w Ra R2 s i z hz ho.2)
    i z hz

abbrev TargetCore := ActualNativeCores.Target A V B Raout H (Rout 0)

variable (R0 : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S) (originalNativeAdjoint S) 0)

def targetLinear : (OriginalCore S 0 R0×SelfDualCore S hS Ra)→ₗ[ℝ]
    TargetCore x d n S hS hAb anchor hn where
  toFun s := ⟨linear x d n S hS hAb anchor hR tau hn w R0 s.1,
    ⟨twoLinear x d n S hS hAb anchor hR tau hn w Ra R2 s.2.val,
      selfDual x d n S hS hAb anchor hR tau hn w Ra R2 s.2⟩⟩
  map_add' s t := by
    apply Prod.ext
    · exact map_add (linear x d n S hS hAb anchor hR tau hn w R0) s.1 t.1
    · apply Subtype.ext
      exact map_add (twoLinear x d n S hS hAb anchor hR tau hn w Ra R2) s.2.val t.2.val
  map_smul' c s := by
    apply Prod.ext
    · exact (linear x d n S hS hAb anchor hR tau hn w R0).map_smul' c s.1
    · apply Subtype.ext
      exact (twoLinear x d n S hS hAb anchor hR tau hn w Ra R2).map_smul' c s.2.val

variable (D26 : GG26Data x d S hS hAb anchor)

include pos in
theorem target_scalar_signed (s : OriginalCore S 0 R0×SelfDualCore S hS Ra) :
    OrderedSigned x d S hS hAb anchor D26 J C cv F
      (targetLinear x d n S hS hAb anchor hR tau hn w Ra R2 R0 s).1 :=
  core_signed x d n S hS hAb anchor hR tau hn w pos D26 R0 s.1

include pos in
theorem target_two_signed (s : OriginalCore S 0 R0×SelfDualCore S hS Ra) :
    OrderedSigned x d S hS hAb anchor D26 J C cv F
      (NativeTargetJets.alternatingCoreToOrdered Raout (Rout 2)
        (targetLinear x d n S hS hAb anchor hR tau hn w Ra R2 R0 s).2.val) :=
  two_signed x d n S hS hAb pos anchor hR tau hn w Ra R2 D26 s.2.val

#print axioms selfDual
#print axioms targetLinear
#print axioms target_two_signed
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043OriginalIncomingCylinderTarget
