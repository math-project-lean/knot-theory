import P053OutgoingFixedTensorFrame

import P053OutgoingEndTensorLinear

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 360000
set_option maxRecDepth 4096
open Set Function Filter Bundle Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P053OutgoingFixedTensor
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint ASDSectors ASDNormalConventions ASDCharacteristicNumbers
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open SourceActualCapNormalCharts SourceActualCapBoundaryNormalTrivialization SourceCapBoundaryRootData
open SourceActualCapNativeChartReadout SourceCapFilledChartedSpace SourceCapNativeTubeDiffeomorph
open KnotHolonomy.ContractRevision20261125.P003
open BoundaryActualFullLift BoundaryNativeEndFullChart BoundaryActualNormalIsometry
open Geometry.GG41 Geometry.GG41Original Geometry.GG41Product Geometry.GG26CanonicalFibre
open P037OriginalProduct P037OriginalFlat P037SameWitness P037ActualNative P026Ordinary
open KnotHolonomy.P002I02 NativeFiniteJets P053OutgoingDeepEnd
open _root_.P053.OutgoingNativeCoordinateChange
open _root_.P053.OutgoingOriginalMetricChange
open _root_.P053.ParallelMetricExtension4D

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n) [NeZero n]
  (R : CapMetricRootData x d n) (cap : CapSurface x) (a₀ : CapSmoothFullDomain x d cap)
  (y₀ : fixedSheetBoundaryDomain x d n hn R cap a₀)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (c : Completion.Surface d.disk) (b : normalBase)
  (L : FullLift S.completion (S.atlas.charts c).chart true n b)
  (ia : OutgoingChartIndex x d n hn × ℝ)
attribute [local instance] outgoingDeepBoundaryCharts outgoingDeepBoundarySmooth

local instance sheetOrderedSMul (q : ℕ) : SMul ℝ (NativeOrdered 4 q AdjointModel) := inferInstance


variable (hAb : AbelianBoundary S) (anchor : Circle) (paired : Paired x d n S hn anchor)

private theorem outgoingFibre_value_heq
    (p₁ p₂ : outgoingRegularBoundaryOpen x d n × Completion.PositiveTime) (hp : p₁ = p₂)
    (v : InitialFibre x d S hS hAb anchor) :
    HEq (P053OriginalDeepEnd.outgoingFibre x d n S hn anchor paired hS hAb p₁.1 p₁.2 v)
      (P053OriginalDeepEnd.outgoingFibre x d n S hn anchor paired hS hAb p₂.1 p₂.2 v) := by
  cases hp
  rfl

theorem coordinate_chart_target
    (z : _root_.KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4)
    (hz : z ∈ (coordinateChange x d n hn R cap a₀ y₀ S c b L ia).source) :
    z ∈ (outgoingCylinderChartE4 x d n hn ia).target := hz.1

/-- The actual full-axis field reads back the same original tensor, for
every degree and every tangent slot. -/
theorem tensorField_readback {q : ℕ} (a : _root_.P053.OriginalPhysicalTensor.Core S q)
    (H : _root_.KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4 → AdjointModel ≃ₗᵢ[ℝ] AdjointModel) (z : _root_.KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4)
    (hz : z ∈ (coordinateChange x d n hn R cap a₀ y₀ S c b L ia).source)
    (hoff : coordinateChange x d n hn R cap a₀ y₀ S c b L ia z ∈
      originalNativeOffAxisSet S (.inl c))
    (hH : ∀ v : AdjointModel, HEq (((S.atlas.charts c).fiberIsometry
      ⟨coordinateChange x d n hn R cap a₀ y₀ S c b L ia z,hoff⟩).symm
        (H (coordinateChange x d n hn R cap a₀ y₀ S c b L ia z) v))
      (P053OriginalDeepEnd.outgoingFibre x d n S hn anchor paired hS hAb
        (regularParameter x d n hn R cap a₀ y₀ ia z).1 (regularParameter x d n hn R cap a₀ y₀ ia z).2
        (initialFrame S hS hAb anchor v))) :
    @Eq (NativeOrdered 4 q (InitialFibre x d S hS hAb anchor))
      (tensorField x d n hn R cap a₀ y₀ S hS c b L ia hAb anchor a H z)
      (P053OriginalEndTensor.outgoing (q := q) x d n S hS hn hAb anchor paired a
        (regularParameter x d n hn R cap a₀ y₀ ia z) (regular_time x d n hn R cap a₀ y₀ S c b L ia z hz hoff)
        ia z (coordinate_chart_target x d n hn R cap a₀ y₀ S c b L ia z hz)
        (regular_readback x d n hn R cap a₀ y₀ S c b L ia z hz hoff)) := by
  let F := coordinateChange x d n hn R cap a₀ y₀ S c b L ia
  let zi : OriginalNativeOffAxis S (.inl c) := ⟨F z,hoff⟩
  apply ContinuousMultilinearMap.ext
  intro v
  have hread := native_tensor_readback x d n hn S hS hAb anchor paired a (.inl c) zi
    (regularParameter x d n hn R cap a₀ y₀ ia z)
    (regular_time x d n hn R cap a₀ y₀ S c b L ia z hz hoff) ia z hz.1
    (regular_readback x d n hn R cap a₀ y₀ S c b L ia z hz hoff)
    (coordinateChange_originalPoint x d n hn R cap a₀ y₀ S c b L ia z hz hoff)
    (H (F z)) hH (fderiv ℝ F z)
    (coordinateChange_fderiv_eq_outgoingChange x d n hn R cap a₀ y₀ S hS c b L ia anchor paired.B z hz hoff) v
  exact hread

variable (pos : PositiveNormalConvention S)

include pos in
/-- An actual smooth tensor extension at each axis point covered by the
fixed original full lift.  The frame is produced by the original native
connection and its full four-dimensional extension theorem. -/
theorem actual_local_tensor_extension {q : ℕ}
    (a : _root_.P053.OriginalPhysicalTensor.Core S q) (z₀ : _root_.KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4)
    (hz₀ : z₀ ∈ (coordinateChange x d n hn R cap a₀ y₀ S c b L ia).source)
    (haxis : normalProjection
      (coordinateChange x d n hn R cap a₀ y₀ S c b L ia z₀) = 0) :
    ∃ U : Set (_root_.KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4), IsOpen U ∧ z₀ ∈ U ∧
    ∃ hUsub : U ⊆ (coordinateChange x d n hn R cap a₀ y₀ S c b L ia).source,
    ∃ f : _root_.KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4 → NativeOrdered 4 q (InitialFibre x d S hS hAb anchor),
      ContDiffOn ℝ ∞ f U ∧
      ∀ z (hz : z ∈ U)
        (hoff : coordinateChange x d n hn R cap a₀ y₀ S c b L ia z ∈
          originalNativeOffAxisSet S (.inl c)),
        f z = P053OriginalEndTensor.outgoing (q := q) x d n S hS hn hAb anchor paired a
          (regularParameter x d n hn R cap a₀ y₀ ia z)
          (regular_time x d n hn R cap a₀ y₀ S c b L ia z (hUsub hz) hoff)
          ia z (hUsub hz).1 (regular_readback x d n hn R cap a₀ y₀ S c b L ia z (hUsub hz) hoff) := by
  let F := coordinateChange x d n hn R cap a₀ y₀ S c b L ia
  obtain ⟨r,hr,hsub,p,H,hHs,hHi,hparam,hread,hparallel⟩ :=
    actual_fixed_sheet_axis_extension x d n hn R cap a₀ S c b L anchor paired hS hAb pos
      (F z₀) haxis (coordinate_native_domain x d n hn R cap a₀ y₀ S c b L ia z₀ hz₀)
  let U : Set (_root_.KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4) := F.source ∩ F ⁻¹' box canonicalSplit (F z₀) r
  have hU : IsOpen U := F.toOpenPartialHomeomorph.continuousOn.isOpen_inter_preimage
    F.open_source (box_open canonicalSplit (F z₀) r)
  have hc : F z₀ ∈ box canonicalSplit (F z₀) r :=
    mem_box canonicalSplit (F z₀) hr ((original_normalProjection_eq_zero_iff (F z₀)).mp haxis)
  refine ⟨U,hU,⟨hz₀,hc⟩,inter_subset_left,
    tensorField x d n hn R cap a₀ y₀ S hS c b L ia hAb anchor a H,?_,?_⟩
  · exact tensorField_smooth x d n hn R cap a₀ y₀ S hS c b L ia hAb anchor a H U hU
      inter_subset_left (box canonicalSplit (F z₀) r) (fun z hz => hz.2) hHi
  · intro z hz hoff
    apply tensorField_readback x d n hn R cap a₀ y₀ S hS c b L ia hAb anchor paired a H z hz.1 hoff
    have he := (hparam (F z) hz.2 hoff).trans
      (coordinate_regular_parameter x d n hn R cap a₀ y₀ S c b L ia z hz.1 hoff)
    have hp : p (F z) = regularParameter x d n hn R cap a₀ y₀ ia z :=
      Prod.ext (Subtype.ext (congrArg
        (fun q : OutgoingBoundary x d n × Completion.PositiveTime => q.1) he))
      (congrArg (fun q : OutgoingBoundary x d n × Completion.PositiveTime => q.2) he)
    intro v
    exact (hread v (F z) hz.2 hoff).trans
      (outgoingFibre_value_heq x d n hn S hS hAb anchor paired
        (p (F z)) (regularParameter x d n hn R cap a₀ y₀ ia z) hp
        (initialFrame S hS hAb anchor v))

/-- The actual physical readout on the regular part of this fixed sheet;
the value outside that part is only a totalization. -/
def offAxisValue {q : ℕ} (a : _root_.P053.OriginalPhysicalTensor.Core S q) (z : _root_.KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4) :
    NativeOrdered 4 q (InitialFibre x d S hS hAb anchor) := by
  classical
  exact if hz : z ∈ (coordinateChange x d n hn R cap a₀ y₀ S c b L ia).source ∧
      coordinateChange x d n hn R cap a₀ y₀ S c b L ia z ∈
        originalNativeOffAxisSet S (.inl c) then
    P053OriginalEndTensor.outgoing (q := q) x d n S hS hn hAb anchor paired a
      (regularParameter x d n hn R cap a₀ y₀ ia z) (regular_time x d n hn R cap a₀ y₀ S c b L ia z hz.1 hz.2)
      ia z hz.1.1 (regular_readback x d n hn R cap a₀ y₀ S c b L ia z hz.1 hz.2)
  else 0

theorem offAxisValue_readback {q : ℕ} (a : _root_.P053.OriginalPhysicalTensor.Core S q)
    (z : _root_.KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4)
    (hz : z ∈ (coordinateChange x d n hn R cap a₀ y₀ S c b L ia).source)
    (hoff : coordinateChange x d n hn R cap a₀ y₀ S c b L ia z ∈
      originalNativeOffAxisSet S (.inl c)) :
    offAxisValue x d n hn R cap a₀ y₀ S hS c b L ia hAb anchor paired a z =
      P053OriginalEndTensor.outgoing (q := q) x d n S hS hn hAb anchor paired a
        (regularParameter x d n hn R cap a₀ y₀ ia z) (regular_time x d n hn R cap a₀ y₀ S c b L ia z hz hoff)
        ia z hz.1 (regular_readback x d n hn R cap a₀ y₀ S c b L ia z hz hoff) := by
  simp only [offAxisValue,dif_pos (show z ∈
    (coordinateChange x d n hn R cap a₀ y₀ S c b L ia).source ∧
      coordinateChange x d n hn R cap a₀ y₀ S c b L ia z ∈
        originalNativeOffAxisSet S (.inl c) from ⟨hz,hoff⟩)]

/-- The same regular physical tensor readout, linear in the original
compact core. The actual tangent in every slot and the actual end colour
are fixed by the physical point; neither is an input to this map. -/
def offAxisLinear (q : ℕ) :
    _root_.P053.OriginalPhysicalTensor.Core S q →ₗ[ℝ]
      _root_.KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4 → NativeOrdered 4 q (InitialFibre x d S hS hAb anchor) where
  toFun a := offAxisValue x d n hn R cap a₀ y₀ S hS c b L ia hAb anchor paired a
  map_add' a a₂ := by
    funext z
    by_cases hz : z ∈ (coordinateChange x d n hn R cap a₀ y₀ S c b L ia).source ∧
        coordinateChange x d n hn R cap a₀ y₀ S c b L ia z ∈ originalNativeOffAxisSet S (.inl c)
    · simp only [offAxisValue,dif_pos hz,Pi.add_apply]
      apply ContinuousMultilinearMap.ext
      intro v
      exact outgoing_add_apply x d n hn S hS hAb anchor paired a a₂
        (regularParameter x d n hn R cap a₀ y₀ ia z)
        (regular_time x d n hn R cap a₀ y₀ S c b L ia z hz.1 hz.2)
        ia z hz.1.1 (regular_readback x d n hn R cap a₀ y₀ S c b L ia z hz.1 hz.2) v
    · simp only [offAxisValue,dif_neg hz,Pi.add_apply,add_zero]
  map_smul' r a := by
    funext z
    by_cases hz : z ∈ (coordinateChange x d n hn R cap a₀ y₀ S c b L ia).source ∧
        coordinateChange x d n hn R cap a₀ y₀ S c b L ia z ∈ originalNativeOffAxisSet S (.inl c)
    · simp only [offAxisValue,dif_pos hz,Pi.smul_apply,RingHom.id_apply]
      apply ContinuousMultilinearMap.ext
      intro v
      exact outgoing_smul_apply x d n hn S hS hAb anchor paired r a
        (regularParameter x d n hn R cap a₀ y₀ ia z)
        (regular_time x d n hn R cap a₀ y₀ S c b L ia z hz.1 hz.2)
        ia z hz.1.1 (regular_readback x d n hn R cap a₀ y₀ S c b L ia z hz.1 hz.2) v
    · simp only [offAxisValue,dif_neg hz,Pi.smul_apply,RingHom.id_apply]
      apply ContinuousMultilinearMap.ext
      intro v
      change (0 : InitialFibre x d S hS hAb anchor) = r • (0 : InitialFibre x d S hS hAb anchor)
      exact (smul_zero r).symm

theorem offAxisLinear_apply {q : ℕ} (a : _root_.P053.OriginalPhysicalTensor.Core S q) :
    offAxisLinear x d n hn R cap a₀ y₀ S hS c b L ia hAb anchor paired q a = offAxisValue x d n hn R cap a₀ y₀ S hS c b L ia hAb anchor paired a := rfl

include pos in
theorem local_model_regular {q : ℕ} (a : _root_.P053.OriginalPhysicalTensor.Core S q)
    (z₀ : _root_.KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4)
    (hz₀ : z₀ ∈ (coordinateChange x d n hn R cap a₀ y₀ S c b L ia).source)
    (hoff₀ : coordinateChange x d n hn R cap a₀ y₀ S c b L ia z₀ ∈
      originalNativeOffAxisSet S (.inl c)) :
    Nonempty (_root_.P053.DenseSmoothExtension.LocalModel
      (coordinateChange x d n hn R cap a₀ y₀ S c b L ia).source
      ((coordinateChange x d n hn R cap a₀ y₀ S c b L ia) ⁻¹'
        originalNativeOffAxisSet S (.inl c))
      (offAxisValue x d n hn R cap a₀ y₀ S hS c b L ia hAb anchor paired a) z₀) := by
  let F := coordinateChange x d n hn R cap a₀ y₀ S c b L ia
  let P := fixedSheetNativePuncture x d n R cap S c b L
  obtain ⟨γ,hγoff,p,J₀,hγ,hparam,hpoint,hread,hJ₀s,hJparallel⟩ :=
    fixed_sheet_whole_punctured_frame x d n hn R cap a₀ S c b L anchor paired hS hAb pos
      (F z₀) ⟨coordinate_native_domain x d n hn R cap a₀ y₀ S c b L ia z₀ hz₀,hoff₀⟩
  let J : _root_.KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4 → AdjointModel ≃ₗᵢ[ℝ] AdjointModel :=
    fun z => (initialFrame S hS hAb anchor).trans (J₀ z)
  have hJs : ContDiffOn ℝ ∞ (fun z => (J z).toContinuousLinearEquiv.toContinuousLinearMap) P := by
    change ContDiffOn ℝ ∞ (fun z => (J₀ z).toContinuousLinearEquiv.toContinuousLinearMap.comp
      (initialFrame S hS hAb anchor).toContinuousLinearEquiv.toContinuousLinearMap) P
    exact hJ₀s.clm_comp contDiffOn_const
  have hJi : ContDiffOn ℝ ∞ (fun z => (J z).symm.toContinuousLinearEquiv.toContinuousLinearMap) P := by
    intro z hz
    let C := fun y => (J y).toContinuousLinearEquiv.toContinuousLinearMap
    have hC := hJs.contDiffAt (P.isOpen.mem_nhds hz)
    have hi : (C z).IsInvertible := ⟨(J z).toContinuousLinearEquiv,rfl⟩
    have hs := hi.contDiffAt_map_inverse.comp z hC
    have he : (fun y => (C y).inverse) =
        (fun y => (J y).symm.toContinuousLinearEquiv.toContinuousLinearMap) := by
      funext y
      exact ContinuousLinearMap.inverse_equiv _
    change ContDiffAt ℝ ∞ (fun y => (C y).inverse) z at hs
    rw [he] at hs
    exact hs.contDiffWithinAt
  let U := F.source ∩ F ⁻¹' originalNativeOffAxisSet S (.inl c)
  have hU : IsOpen U := F.toOpenPartialHomeomorph.continuousOn.isOpen_inter_preimage
    F.open_source (originalNativeOffAxisSet_open S (.inl c))
  have hUP : MapsTo F U P := fun z hz =>
    ⟨coordinate_native_domain x d n hn R cap a₀ y₀ S c b L ia z hz.1,hz.2⟩
  refine ⟨{
    domain := U
    isOpen := hU
    centre := ⟨hz₀,hoff₀⟩
    subset := inter_subset_left
    value := tensorField x d n hn R cap a₀ y₀ S hS c b L ia hAb anchor a J
    smooth := tensorField_smooth x d n hn R cap a₀ y₀ S hS c b L ia hAb anchor a J
      U hU inter_subset_left P hUP hJi
    readback := ?_ }⟩
  intro z hz
  rw [offAxisValue_readback x d n hn R cap a₀ y₀ S hS c b L ia hAb anchor paired a z hz.1.1 hz.1.2]
  apply tensorField_readback x d n hn R cap a₀ y₀ S hS c b L ia hAb anchor paired a J z hz.1.1 hz.1.2
  have he := (hparam (F z) (hUP hz.1)).trans
    (coordinate_regular_parameter x d n hn R cap a₀ y₀ S c b L ia z hz.1.1 hz.1.2)
  have hp : p (F z) = regularParameter x d n hn R cap a₀ y₀ ia z :=
    Prod.ext (Subtype.ext (congrArg
        (fun q : OutgoingBoundary x d n × Completion.PositiveTime => q.1) he))
      (congrArg (fun q : OutgoingBoundary x d n × Completion.PositiveTime => q.2) he)
  have hγz : γ (F z) = F z := hγ (F z) (hUP hz.1)
  intro v
  have hcast (a b : OffAxisSource n (S.atlas.charts c).chart) (hab : a = b)
      (u : AdjointModel) : HEq (((S.atlas.charts c).fiberIsometry a).symm u)
        (((S.atlas.charts c).fiberIsometry b).symm u) := by
    cases hab
    rfl
  exact (hcast ⟨F z,hz.1.2⟩ ⟨γ (F z),hγoff (F z)⟩
    (Subtype.ext hγz.symm) (J (F z) v)).trans
      ((hread (initialFrame S hS hAb anchor v) (F z)).trans
        (outgoingFibre_value_heq x d n hn S hS hAb anchor paired
          (p (F z)) (regularParameter x d n hn R cap a₀ y₀ ia z) hp
          (initialFrame S hS hAb anchor v)))

include pos in
theorem local_model {q : ℕ} (a : _root_.P053.OriginalPhysicalTensor.Core S q)
    (z₀ : _root_.KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4)
    (hz₀ : z₀ ∈ (coordinateChange x d n hn R cap a₀ y₀ S c b L ia).source) :
    Nonempty (_root_.P053.DenseSmoothExtension.LocalModel
      (coordinateChange x d n hn R cap a₀ y₀ S c b L ia).source
      ((coordinateChange x d n hn R cap a₀ y₀ S c b L ia) ⁻¹'
        originalNativeOffAxisSet S (.inl c))
      (offAxisValue x d n hn R cap a₀ y₀ S hS c b L ia hAb anchor paired a) z₀) := by
  classical
  let F := coordinateChange x d n hn R cap a₀ y₀ S c b L ia
  by_cases haxis : normalProjection (F z₀) = 0
  · obtain ⟨U,hU,hcentre,hsub,f,hf,hread⟩ :=
      actual_local_tensor_extension x d n hn R cap a₀ y₀ S hS c b L ia hAb anchor paired pos a z₀ hz₀ haxis
    refine ⟨{
      domain := U
      isOpen := hU
      centre := hcentre
      subset := hsub
      value := f
      smooth := hf
      readback := ?_ }⟩
    intro z hz
    exact (hread z hz.1 hz.2).trans
      (offAxisValue_readback x d n hn R cap a₀ y₀ S hS c b L ia hAb anchor paired a z (hsub hz.1) hz.2).symm
  · apply local_model_regular x d n hn R cap a₀ y₀ S hS c b L ia hAb anchor paired pos a z₀ hz₀
    exact (originalOffAxis_iff_normalProjection_ne_zero S.bundle (S.atlas.charts c)).mpr
      ⟨L.target_uniform (image_native x d n hn R cap a₀ y₀ S c b L ia z₀ hz₀),haxis⟩

theorem regular_density :
    ∀ V : Set (_root_.KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4), IsOpen V →
      V ⊆ (coordinateChange x d n hn R cap a₀ y₀ S c b L ia).source →
      V ⊆ closure (V ∩ ((coordinateChange x d n hn R cap a₀ y₀ S c b L ia) ⁻¹'
        originalNativeOffAxisSet S (.inl c))) := by
  apply _root_.P053.PartialChartDensity.transfer
    (coordinateChange x d n hn R cap a₀ y₀ S c b L ia).toOpenPartialHomeomorph
    (originalNativeOffAxisSet S (.inl c))
  intro V hV hsub
  exact originalOpenSource_subset_closure_offAxis S.bundle (S.atlas.charts c) hV
    (fun z hz => _root_.P053.OutgoingOriginalFullMetricChange.target_original
      x d n hn R cap a₀ y₀ S c b L ia (hsub hz))

/-- The unique actual smooth extension on the full original fixed-sheet
coordinate source, including its complete axis. -/
def extendedField {q : ℕ} (a : _root_.P053.OriginalPhysicalTensor.Core S q) :
    _root_.KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4 → NativeOrdered 4 q (InitialFibre x d S hS hAb anchor) :=
  _root_.P053.DenseSmoothExtension.extension
    (coordinateChange x d n hn R cap a₀ y₀ S c b L ia).source
    ((coordinateChange x d n hn R cap a₀ y₀ S c b L ia) ⁻¹'
      originalNativeOffAxisSet S (.inl c))
    (offAxisValue x d n hn R cap a₀ y₀ S hS c b L ia hAb anchor paired a)
    (local_model x d n hn R cap a₀ y₀ S hS c b L ia hAb anchor paired pos a)

include pos in
theorem extendedField_smooth {q : ℕ} (a : _root_.P053.OriginalPhysicalTensor.Core S q) :
    ContDiffOn ℝ ∞ (extendedField x d n hn R cap a₀ y₀ S hS c b L ia hAb anchor paired pos a)
      (coordinateChange x d n hn R cap a₀ y₀ S c b L ia).source :=
  _root_.P053.DenseSmoothExtension.extension_smooth _ _
    (regular_density x d n hn R cap a₀ y₀ S c b L ia) _ _

include pos in
theorem extendedField_readback {q : ℕ} (a : _root_.P053.OriginalPhysicalTensor.Core S q)
    (z : _root_.KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4)
    (hz : z ∈ (coordinateChange x d n hn R cap a₀ y₀ S c b L ia).source)
    (hoff : coordinateChange x d n hn R cap a₀ y₀ S c b L ia z ∈
      originalNativeOffAxisSet S (.inl c)) :
    extendedField x d n hn R cap a₀ y₀ S hS c b L ia hAb anchor paired pos a z =
      P053OriginalEndTensor.outgoing (q := q) x d n S hS hn hAb anchor paired a
        (regularParameter x d n hn R cap a₀ y₀ ia z) (regular_time x d n hn R cap a₀ y₀ S c b L ia z hz hoff)
        ia z hz.1 (regular_readback x d n hn R cap a₀ y₀ S c b L ia z hz hoff) :=
  (_root_.P053.DenseSmoothExtension.extension_readback _ _ _ _ ⟨hz,hoff⟩).trans
    (offAxisValue_readback x d n hn R cap a₀ y₀ S hS c b L ia hAb anchor paired a z hz hoff)

/-- The canonical actual fixed-sheet smooth extension is a linear map
on the same original compact core, by uniqueness on its actual dense
regular locus. -/
def extendedLinear (q : ℕ) :
    _root_.P053.OriginalPhysicalTensor.Core S q →ₗ[ℝ]
      _root_.KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4 → NativeOrdered 4 q (InitialFibre x d S hS hAb anchor) :=
  _root_.P053.DenseSmoothExtension.linearExtension
    (coordinateChange x d n hn R cap a₀ y₀ S c b L ia).source
    ((coordinateChange x d n hn R cap a₀ y₀ S c b L ia) ⁻¹' originalNativeOffAxisSet S (.inl c))
    (regular_density x d n hn R cap a₀ y₀ S c b L ia) (coordinateChange x d n hn R cap a₀ y₀ S c b L ia).open_source
    (offAxisLinear x d n hn R cap a₀ y₀ S hS c b L ia hAb anchor paired q)
    (fun a => local_model x d n hn R cap a₀ y₀ S hS c b L ia hAb anchor paired pos a)

theorem extendedLinear_apply {q : ℕ} (a : _root_.P053.OriginalPhysicalTensor.Core S q) :
    extendedLinear x d n hn R cap a₀ y₀ S hS c b L ia hAb anchor paired pos q a = extendedField x d n hn R cap a₀ y₀ S hS c b L ia hAb anchor paired pos a := rfl

#print axioms coordinate_native_domain
#print axioms coordinate_parameter
#print axioms coordinate_regular_parameter
#print axioms native_colour_readback
#print axioms tensorField_smooth
#print axioms tensorField_readback
#print axioms actual_local_tensor_extension
#print axioms offAxisLinear
#print axioms offAxisLinear_apply
#print axioms local_model_regular
#print axioms local_model
#print axioms regular_density
#print axioms extendedField_smooth
#print axioms extendedField_readback
#print axioms extendedLinear
#print axioms extendedLinear_apply
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P053OutgoingFixedTensor
