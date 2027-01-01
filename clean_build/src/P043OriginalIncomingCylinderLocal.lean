import P043OriginalIncomingAxisTensor
import P043OriginalIncomingCylinderRegular
import P043OriginalIncomingBandParameter
import P043NativeLocalModelTransfer

set_option linter.unusedSectionVars false

/-! Actual local models at every incoming cylinder point: the zero
region, the literal regular physical end, and the complete native axis
box obtained from the same P037 paired witness. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 460000
set_option maxRecDepth 8192
open Set Function Filter Bundle Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043OriginalIncomingCylinderLocal
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry ASDCharacteristicNumbers
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment SourceActualIncomingBallNative001
open SourceActualIncomingBoundaryNative001
open KnotHolonomy.ContractRevision20261020 NativeEndParameterGeometry PositiveWeightSupply
open Geometry.GG13 Geometry.GG14 Geometry.GG16 Geometry.GG25Axis Geometry.GG26CanonicalFibre Geometry.GG41Original
open KnotHolonomy.P002I02 KnotHolonomy.P036OriginalNativePhysicalCore
open KnotHolonomy.P043OriginalEndReferenceTransport
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.P036LocalSmoothDescent
open P037OriginalFlat P037SameWitness P043RotationPhysicalCutoff P043OriginalIncomingCylinderTensor
open P043OriginalPuncturedWindow
open Geometry.GG25Canonical (axisPlane)
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : AbelianBoundary S) (anchor : Circle)
  (hR : ReductionEndCondition S.bundle S.normalReduction)
  (tau : capAttachmentTimeOpen x d) (hn : 0<n) (w : Paired x d n S hn anchor)
local notation "J" => (𝓡 3).prod 𝓘(ℝ,ℝ)
local notation "V0" => InitialFibre x d S hS hAb anchor
local instance : NormedAddCommGroup V0 := P043InitialFibreInstances.normed x d S hS hAb anchor
local instance : InnerProductSpace ℝ V0 := P043InitialFibreInstances.inner x d S hS hAb anchor

def known : Set (UnitS3×ℝ) :=
  KnotHolonomy.P043OriginalEndRegularDensity.known
    (pi:=incomingNativeSphereMap n) (K:=d.representative) (side:=false)

include hS hn anchor w in
theorem known_dense : Dense (known x d n) := by
  apply KnotHolonomy.P043OriginalEndRegularDensity.known_dense (S:=S) (I:=𝓡 3)
  intro y c hy t ht
  obtain ⟨p,L,hL,_⟩ := P043OriginalIncomingBandParameter.all_time_axis
    x d n S hn anchor w hS y c hy t ht
  exact ⟨p,L,hL⟩

variable {r : ℕ}
  (R : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S) (originalNativeAdjoint S) r)
  (s : OriginalCore S r R)
local notation "T" => tensor x d n S hS hAb anchor hR tau R s hn w.B

theorem localData (D : PartialDiffeomorph J (𝓡 4) (UnitS3×ℝ) (Model 4) ∞)
    (z : Model 4) (hz : z∈D.target) :
    Nonempty (LocalSmoothData D.target (D.target∩D.symm⁻¹' known x d n)
      (P043NativeLocalModelTransfer.reading J D T) z) := by
  classical
  let p0 := D.symm z
  by_cases hlo : p0.2<2
  · let A : Set (Model 4) := D.target∩D.symm⁻¹' {p : UnitS3×ℝ | p.2<2}
    refine ⟨{
      carrier := A
      open_carrier := D.symm.toOpenPartialHomeomorph.continuousOn.isOpen_inter_preimage
        D.open_target (isOpen_lt continuous_snd continuous_const)
      mem_carrier := ⟨hz,hlo⟩
      domain := inter_subset_left
      value := fun _=>0
      smooth := contDiffOn_const
      agrees := ?_ }⟩
    intro y hy
    have ht : (D.symm y).2≤2+w.B.gamma/3 := by
      have hg : 0 < w.B.gamma := w.B.gamma_pos
      have hl : (D.symm y).2<2 := hy.1.2
      linarith
    have hzero := tensor_low x d n S hS hAb anchor hR tau R s hn w.B (D.symm y) ht
    apply ContinuousMultilinearMap.ext
    intro v
    change 0=T (D.symm y) (fun a=>mfderiv (𝓡 4) J D.symm y (v a))
    rw [hzero]
    rfl
  by_cases hreg : incomingNativeSphereMap n p0.1∉range KnotHolonomy.Unknotting.KnotType.unknotRepresentative
  · have hp : p0∈active := by
      refine ⟨fun h=>hreg ((incomingNativeSphereMap_divisor_iff n _).mpr h),?_⟩
      have ht : 2≤p0.2 := le_of_not_gt hlo
      change (0 : ℝ)<p0.2
      exact lt_of_lt_of_le (by norm_num) ht
    let F := P043OriginalIncomingCylinderRegular.chart D z hp
    refine ⟨{
      carrier := F.source
      open_carrier := F.open_source
      mem_carrier := P043OriginalIncomingCylinderRegular.chart_mem D z hz hp
      domain := fun _ h=>h.1
      value := P043OriginalIncomingCylinderRegular.value x d n S hS hAb anchor hR tau hn w.B D z hp R s
      smooth := P043OriginalIncomingCylinderRegular.value_smooth x d n S hS hAb anchor hR tau hn w.B D z hp R s
      agrees := ?_ }⟩
    intro y hy
    exact P043OriginalIncomingCylinderRegular.value_read x d n S hS hAb anchor hR tau hn w.B D z hp R s y hy.1
  · have hdiv : incomingNativeSphereMap n p0.1∈range KnotHolonomy.Unknotting.KnotType.unknotRepresentative :=
      not_not.mp hreg
    obtain ⟨c,hc⟩ := hdiv
    let t : Completion.PositiveTime := ⟨p0.2,by
      change (0 : ℝ)<p0.2
      exact lt_of_lt_of_le (by norm_num) (le_of_not_gt hlo)⟩
    have ht : 1<t.val := by
      change (1 : ℝ)<p0.2
      exact lt_of_lt_of_le (by norm_num) (le_of_not_gt hlo)
    have hAxis := P043OriginalIncomingBandParameter.all_time_axis
      x d n S hn anchor w hS p0.1 c hc.symm t ht
    let p : Completion.Surface d.disk := Classical.choose hAxis
    let L : ReferenceLift S (𝓡 3) (incomingNativeSphereMap n) false p :=
      Classical.choose (Classical.choose_spec hAxis)
    have hL : p0∈L.chart.source := (Classical.choose_spec (Classical.choose_spec hAxis)).1
    have deep : ∀q∈L.chart.source,1<q.2 :=
      (Classical.choose_spec (Classical.choose_spec hAxis)).2
    have hzero : normalProjection (L.chart p0)=0 := reference_axis_zero L p0.1 t c hL hc.symm
    let a : axisPlane := ⟨L.chart p0,hzero⟩
    have ha : a.val∈actualStrictTail S p := by
      refine ⟨L.maps hL,?_⟩
      change 1<actualAttachedTime d.disk (uniformizingMap S.completion n (S.atlas.charts p).chart (L.chart p0))
      rw [L.physical p0 hL,actualAttachedTime_openEnd_all]
      exact deep p0 hL
    have hLa : a.val∈L.chart.target := L.chart.map_source hL
    let rad := P043OriginalIncomingAxisFrame.radius x d n S hS hAb p L a ha hLa
    have hcenter : L.chart (D.symm z)∈full a rad :=
      full_center a rad (P043OriginalIncomingAxisFrame.radius_pos x d n S hS hAb p L a ha hLa)
    exact ⟨P043NativeLocalModelTransfer.localData J D L.chart T (known x d n)
      (full a rad) (full_open a rad)
      (P043OriginalIncomingAxisTensor.value x d n S hS hAb anchor hR p L a ha hLa tau hn w.B R s)
      (P043OriginalIncomingAxisTensor.value_smooth x d n S hS hAb anchor hR p L a ha hLa tau hn w.B R s)
      (P043OriginalIncomingAxisTensor.value_read x d n S hS hAb anchor hR p L a ha hLa tau hn w.B R s)
      z hz hL hcenter⟩

#print axioms known_dense
#print axioms localData
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043OriginalIncomingCylinderLocal
