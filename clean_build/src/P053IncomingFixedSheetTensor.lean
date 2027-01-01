import P053IncomingFixedSheetCoordinates
import P053OriginalDeepEndTensorReadback
import P053DenseSmoothExtension
import P053PartialChartDensity

/-! The measure-coordinate map and the axis-frame map have the same
original root boundary and clock. Their tensor pullback therefore agrees
in every slot with the original physical core. -/
open KnotHolonomy.FullContracts20261013.ASDCharacteristicNumbers
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 360000
set_option maxRecDepth 4096
open Set Function Filter Bundle Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P053IncomingFixedTensor
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint ASDSectors
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110 SourceActualIncomingRootTube001
open KnotHolonomy.ContractRevision20261125.P003
open BoundaryActualFullLift BoundaryNativeEndFullChart BoundaryActualNormalIsometry
open Geometry.GG41 Geometry.GG41Original Geometry.GG41Product Geometry.GG26CanonicalFibre
open P037OriginalProduct P037OriginalFlat P037SameWitness P037ActualNative P026Ordinary
open KnotHolonomy.P002I02 NativeFiniteJets P053IncomingDeepEnd
open _root_.P053.IncomingRootProductCoordinates _root_.P053.IncomingNativeCoordinateChange
open _root_.P053.IncomingOriginalMetricChange
open _root_.P053.ParallelMetricExtension4D

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (c : Completion.Surface d.disk) (b : normalBase)
  (L : FullLift S.completion (S.atlas.charts c).chart false n b) (circle : Circle)
  (ia : IncomingChartIndex × ℝ)
variable [NeZero n]

variable (hAb : AbelianBoundary S) (anchor : Circle) (paired : Paired x d n S hn anchor)
  (hR : ReductionEndCondition S.bundle S.normalReduction)


private theorem incomingFibre_value_heq
    (p₁ p₂ : Complement unknotRepresentative × Completion.PositiveTime) (hp : p₁ = p₂)
    (v : InitialFibre x d S hS hAb anchor) :
    HEq (P053OriginalDeepEnd.incomingFibre x d n S hn anchor paired hS hAb hR p₁.1 p₁.2 v)
      (P053OriginalDeepEnd.incomingFibre x d n S hn anchor paired hS hAb hR p₂.1 p₂.2 v) := by
  cases hp
  rfl

def tensorField {q : ℕ} (a : _root_.P053.OriginalPhysicalTensor.Core S q)
    (H : KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4 → AdjointModel ≃ₗᵢ[ℝ] AdjointModel) :
    KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4 → NativeOrdered 4 q (InitialFibre x d S hS hAb anchor) :=
  _root_.P053.FramedMultilinearPullback.value q
    (fun z => (initialFrame S hS hAb anchor).toContinuousLinearEquiv.toContinuousLinearMap.comp
      (H (coordinateChange n hn circle S.completion (S.atlas.charts c).chart b L ia z)).symm.toContinuousLinearEquiv.toContinuousLinearMap)
    (fderiv ℝ (coordinateChange n hn circle S.completion (S.atlas.charts c).chart b L ia))
    (fun z => a.val (.inl c) (coordinateChange n hn circle S.completion (S.atlas.charts c).chart b L ia z))

theorem tensorField_smooth {q : ℕ} (a : _root_.P053.OriginalPhysicalTensor.Core S q)
    (H : KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4 → AdjointModel ≃ₗᵢ[ℝ] AdjointModel) (V : Set (KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4)) (hV : IsOpen V)
    (hVU : V ⊆ (coordinateChange n hn circle S.completion (S.atlas.charts c).chart b L ia).source)
    (W : Set (KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4))
    (hmap : MapsTo (coordinateChange n hn circle S.completion (S.atlas.charts c).chart b L ia) V W)
    (hH : ContDiffOn ℝ ∞ (fun z => (H z).symm.toContinuousLinearEquiv.toContinuousLinearMap) W) :
    ContDiffOn ℝ ∞ (tensorField x d n hn S hS c b L circle ia hAb anchor a H) V := by
  let F := coordinateChange n hn circle S.completion (S.atlas.charts c).chart b L ia
  have hf : ContDiffOn ℝ ∞ F V := (F.contMDiffOn_toFun.contDiffOn).mono hVU
  apply _root_.P053.FramedMultilinearPullback.smooth
  · exact contDiffOn_const.clm_comp (hH.comp hf hmap)
  · exact hf.fderiv_of_isOpen hV (by simp)
  · exact (NativeCompactCore.core_smooth a (.inl c)).comp hf (fun z hz =>
      _root_.P053.IncomingOriginalFullMetricChange.target_original x d n hn S c b L circle ia
        (F.map_source (hVU hz)))

/-- The actual full-axis field reads back the same original tensor, for
every degree and every tangent slot. -/
theorem tensorField_readback {q : ℕ} (a : _root_.P053.OriginalPhysicalTensor.Core S q)
    (H : KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4 → AdjointModel ≃ₗᵢ[ℝ] AdjointModel) (z : KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4)
    (hz : z ∈ (coordinateChange n hn circle S.completion (S.atlas.charts c).chart b L ia).source)
    (hoff : coordinateChange n hn circle S.completion (S.atlas.charts c).chart b L ia z ∈
      originalNativeOffAxisSet S (.inl c))
    (hH : ∀ v, HEq (((S.atlas.charts c).fiberIsometry
      ⟨coordinateChange n hn circle S.completion (S.atlas.charts c).chart b L ia z,hoff⟩).symm
        (H (coordinateChange n hn circle S.completion (S.atlas.charts c).chart b L ia z) v))
      (P053OriginalDeepEnd.incomingFibre x d n S hn anchor paired hS hAb hR
        (regularParameter ia z).1 (regularParameter ia z).2
        (initialFrame S hS hAb anchor v))) :
    tensorField x d n hn S hS c b L circle ia hAb anchor a H z =
      P053OriginalEndTensor.incoming x d n S hS hn hAb anchor paired a hR
        (regularParameter ia z) (regular_time x d n hn S c b L circle ia z hz hoff)
        ia z hz.1 (regular_readback x d n hn S c b L circle ia z hz hoff) := by
  let F := coordinateChange n hn circle S.completion (S.atlas.charts c).chart b L ia
  let zi : OriginalNativeOffAxis S (.inl c) := ⟨F z,hoff⟩
  have hp := coordinateChange_originalPoint x d n hn S c b L circle ia z hz hoff
  apply ContinuousMultilinearMap.ext
  intro v
  rw [P053OriginalEndTensor.incoming_all_slots x d n S hS hn hAb anchor paired a hR
    (.inl c) zi (regularParameter ia z) (regular_time x d n hn S c b L circle ia z hz hoff)
    ia z hz.1 (regular_readback x d n hn S c b L circle ia z hz hoff) hp v]
  rw [native_colour_readback x d n hn S hS hAb anchor paired hR (.inl c) zi
    (regularParameter ia z) hp (H (F z)) hH]
  change initialFrame S hS hAb anchor
    ((H (F z)).symm (a.val (.inl c) (F z) (fun j => fderiv ℝ F z (v j)))) = _
  rw [coordinateChange_fderiv_eq_incomingChange x d n hn S hS c b L circle ia z hz hoff]
  rfl

/-- An actual smooth tensor extension at each axis point covered by the
fixed original full lift.  The frame is produced by the original native
connection and its full four-dimensional extension theorem. -/
theorem actual_local_tensor_extension {q : ℕ}
    (a : _root_.P053.OriginalPhysicalTensor.Core S q) (z₀ : KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4)
    (hz₀ : z₀ ∈ (coordinateChange n hn circle S.completion (S.atlas.charts c).chart b L ia).source)
    (haxis : normalProjection
      (coordinateChange n hn circle S.completion (S.atlas.charts c).chart b L ia z₀) = 0) :
    ∃ U : Set (KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4), IsOpen U ∧ z₀ ∈ U ∧
    ∃ hUsub : U ⊆ (coordinateChange n hn circle S.completion (S.atlas.charts c).chart b L ia).source,
    ∃ f : KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4 → NativeOrdered 4 q (InitialFibre x d S hS hAb anchor),
      ContDiffOn ℝ ∞ f U ∧
      ∀ z (hz : z ∈ U)
        (hoff : coordinateChange n hn circle S.completion (S.atlas.charts c).chart b L ia z ∈
          originalNativeOffAxisSet S (.inl c)),
        f z = P053OriginalEndTensor.incoming x d n S hS hn hAb anchor paired a hR
          (regularParameter ia z)
          (regular_time x d n hn S c b L circle ia z (hUsub hz) hoff)
          ia z (hUsub hz).1 (regular_readback x d n hn S c b L circle ia z (hUsub hz) hoff) := by
  let F := coordinateChange n hn circle S.completion (S.atlas.charts c).chart b L ia
  obtain ⟨r,hr,hsub,p,H,hHs,hHi,hparam,hread,hparallel⟩ :=
    actual_fixed_sheet_axis_extension x d n S hn c b L circle anchor paired hS hAb hR
      (F z₀) haxis (coordinate_native_domain x d n hn S c b L circle ia z₀ hz₀)
  let U : Set (KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4) := F.source ∩ F ⁻¹' box canonicalSplit (F z₀) r
  have hU : IsOpen U := F.toOpenPartialHomeomorph.continuousOn.isOpen_inter_preimage
    F.open_source (box_open canonicalSplit (F z₀) r)
  have hc : F z₀ ∈ box canonicalSplit (F z₀) r :=
    mem_box canonicalSplit (F z₀) hr ((original_normalProjection_eq_zero_iff (F z₀)).mp haxis)
  refine ⟨U,hU,⟨hz₀,hc⟩,inter_subset_left,
    tensorField x d n hn S hS c b L circle ia hAb anchor a H,?_,?_⟩
  · exact tensorField_smooth x d n hn S hS c b L circle ia hAb anchor a H U hU
      inter_subset_left (box canonicalSplit (F z₀) r) (fun z hz => hz.2) hHi
  · intro z hz hoff
    apply tensorField_readback x d n hn S hS c b L circle ia hAb anchor paired hR a H z hz.1 hoff
    have he := (hparam (F z) hz.2 hoff).trans
      (coordinate_regular_parameter x d n hn S c b L circle ia z hz.1 hoff)
    have hp : p (F z) = regularParameter ia z :=
      Prod.ext (Subtype.ext (congrArg
        (fun q : IncomingBoundary × Completion.PositiveTime => q.1) he))
      (congrArg (fun q : IncomingBoundary × Completion.PositiveTime => q.2) he)
    intro v
    exact (hread v (F z) hz.2 hoff).trans
      (incomingFibre_value_heq x d n hn S hS hAb anchor paired hR
        (p (F z)) (regularParameter ia z) hp (initialFrame S hS hAb anchor v))

/-- The actual physical readout on the regular part of this fixed sheet;
the value outside that part is only a totalization. -/
def offAxisValue {q : ℕ} (a : _root_.P053.OriginalPhysicalTensor.Core S q) (z : KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4) :
    NativeOrdered 4 q (InitialFibre x d S hS hAb anchor) := by
  classical
  exact if hz : z ∈ (coordinateChange n hn circle S.completion (S.atlas.charts c).chart b L ia).source ∧
      coordinateChange n hn circle S.completion (S.atlas.charts c).chart b L ia z ∈
        originalNativeOffAxisSet S (.inl c) then
    P053OriginalEndTensor.incoming x d n S hS hn hAb anchor paired a hR
      (regularParameter ia z) (regular_time x d n hn S c b L circle ia z hz.1 hz.2)
      ia z hz.1.1 (regular_readback x d n hn S c b L circle ia z hz.1 hz.2)
  else 0

theorem offAxisValue_readback {q : ℕ} (a : _root_.P053.OriginalPhysicalTensor.Core S q)
    (z : KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4)
    (hz : z ∈ (coordinateChange n hn circle S.completion (S.atlas.charts c).chart b L ia).source)
    (hoff : coordinateChange n hn circle S.completion (S.atlas.charts c).chart b L ia z ∈
      originalNativeOffAxisSet S (.inl c)) :
    offAxisValue x d n hn S hS c b L circle ia hAb anchor paired hR a z =
      P053OriginalEndTensor.incoming x d n S hS hn hAb anchor paired a hR
        (regularParameter ia z) (regular_time x d n hn S c b L circle ia z hz hoff)
        ia z hz.1 (regular_readback x d n hn S c b L circle ia z hz hoff) := by
  simp only [offAxisValue,dif_pos (show z ∈
    (coordinateChange n hn circle S.completion (S.atlas.charts c).chart b L ia).source ∧
      coordinateChange n hn circle S.completion (S.atlas.charts c).chart b L ia z ∈
        originalNativeOffAxisSet S (.inl c) from ⟨hz,hoff⟩)]

/-- The same regular physical tensor readout, linear in the original
compact core. The actual tangent in every slot and the actual end colour
are fixed by the physical point; neither is an input to this map. -/
def offAxisLinear (q : ℕ) :
    _root_.P053.OriginalPhysicalTensor.Core S q →ₗ[ℝ]
      KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4 → NativeOrdered 4 q (InitialFibre x d S hS hAb anchor) where
  toFun a := offAxisValue x d n hn S hS c b L circle ia hAb anchor paired hR a
  map_add' a a₂ := by
    funext z
    by_cases hz : z ∈ (coordinateChange n hn circle S.completion (S.atlas.charts c).chart b L ia).source ∧
        coordinateChange n hn circle S.completion (S.atlas.charts c).chart b L ia z ∈ originalNativeOffAxisSet S (.inl c)
    · simp only [offAxisValue,dif_pos hz,Pi.add_apply]
      apply ContinuousMultilinearMap.ext
      intro v
      let p₀ := regularParameter ia z
      have ht : 1 < p₀.2.val := regular_time x d n hn S c b L circle ia z hz.1 hz.2
      have hb := regular_readback x d n hn S c b L circle ia z hz.1 hz.2
      let T := incomingChartTangentEquiv x d n hn S hS p₀ ht ia z hz.1.1 hb
      let C := P053OriginalEndTensor.incomingColour x d n S hS hn hAb anchor paired hR p₀
      let V := _root_.P053.OriginalPhysicalTensor.valueLinear S hS q
        (incomingSourcePoint x d n S p₀)
      have hread (a₀ : _root_.P053.OriginalPhysicalTensor.Core S q) :=
        P053OriginalEndTensor.incoming_apply x d n S hS hn hAb anchor paired a₀ hR
          p₀ ht ia z hz.1.1 hb v
      rw [ContinuousMultilinearMap.add_apply,hread (a+a₂),hread a,hread a₂]
      exact (congrArg (fun t : NativeOrdered 4 q AdjointModel =>
        C (t (fun j => T (v j)))) (V.map_add a a₂)).trans (C.map_add _ _)
    · simp only [offAxisValue,dif_neg hz,Pi.add_apply,add_zero]
  map_smul' r a := by
    funext z
    by_cases hz : z ∈ (coordinateChange n hn circle S.completion (S.atlas.charts c).chart b L ia).source ∧
        coordinateChange n hn circle S.completion (S.atlas.charts c).chart b L ia z ∈ originalNativeOffAxisSet S (.inl c)
    · simp only [offAxisValue,dif_pos hz,Pi.smul_apply,RingHom.id_apply]
      apply ContinuousMultilinearMap.ext
      intro v
      let p₀ := regularParameter ia z
      have ht : 1 < p₀.2.val := regular_time x d n hn S c b L circle ia z hz.1 hz.2
      have hb := regular_readback x d n hn S c b L circle ia z hz.1 hz.2
      let T := incomingChartTangentEquiv x d n hn S hS p₀ ht ia z hz.1.1 hb
      let C := P053OriginalEndTensor.incomingColour x d n S hS hn hAb anchor paired hR p₀
      let V := _root_.P053.OriginalPhysicalTensor.valueLinear S hS q
        (incomingSourcePoint x d n S p₀)
      have hread (a₀ : _root_.P053.OriginalPhysicalTensor.Core S q) :=
        P053OriginalEndTensor.incoming_apply x d n S hS hn hAb anchor paired a₀ hR
          p₀ ht ia z hz.1.1 hb v
      rw [ContinuousMultilinearMap.smul_apply,hread _,hread a]
      exact (congrArg (fun t : NativeOrdered 4 q AdjointModel =>
        C (t (fun j => T (v j)))) (V.map_smul r a)).trans (C.map_smul r _)
    · simp only [offAxisValue,dif_neg hz,Pi.smul_apply,RingHom.id_apply]
      apply ContinuousMultilinearMap.ext
      intro v
      change (0 : InitialFibre x d S hS hAb anchor) = r • (0 : InitialFibre x d S hS hAb anchor)
      exact (smul_zero r).symm

theorem offAxisLinear_apply {q : ℕ} (a : _root_.P053.OriginalPhysicalTensor.Core S q) :
    offAxisLinear x d n hn S hS c b L circle ia hAb anchor paired hR q a = offAxisValue x d n hn S hS c b L circle ia hAb anchor paired hR a := rfl

theorem local_model_regular {q : ℕ} (a : _root_.P053.OriginalPhysicalTensor.Core S q)
    (z₀ : KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4)
    (hz₀ : z₀ ∈ (coordinateChange n hn circle S.completion (S.atlas.charts c).chart b L ia).source)
    (hoff₀ : coordinateChange n hn circle S.completion (S.atlas.charts c).chart b L ia z₀ ∈
      originalNativeOffAxisSet S (.inl c)) :
    Nonempty (_root_.P053.DenseSmoothExtension.LocalModel
      (coordinateChange n hn circle S.completion (S.atlas.charts c).chart b L ia).source
      ((coordinateChange n hn circle S.completion (S.atlas.charts c).chart b L ia) ⁻¹'
        originalNativeOffAxisSet S (.inl c))
      (offAxisValue x d n hn S hS c b L circle ia hAb anchor paired hR a) z₀) := by
  let F := coordinateChange n hn circle S.completion (S.atlas.charts c).chart b L ia
  let P := fixedSheetNativePuncture x d n S c b L circle
  obtain ⟨γ,hγoff,p,J,hγ,hparam,hpoint,hread,hJs,hJparallel⟩ :=
    fixed_sheet_whole_punctured_frame x d n S hn c b L circle anchor paired hS hAb hR
      (F z₀) ⟨coordinate_native_domain x d n hn S c b L circle ia z₀ hz₀,hoff₀⟩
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
    ⟨coordinate_native_domain x d n hn S c b L circle ia z hz.1,hz.2⟩
  refine ⟨{
    domain := U
    isOpen := hU
    centre := ⟨hz₀,hoff₀⟩
    subset := inter_subset_left
    value := tensorField x d n hn S hS c b L circle ia hAb anchor a J
    smooth := tensorField_smooth x d n hn S hS c b L circle ia hAb anchor a J
      U hU inter_subset_left P hUP hJi
    readback := ?_ }⟩
  intro z hz
  rw [offAxisValue_readback x d n hn S hS c b L circle ia hAb anchor paired hR a z hz.1.1 hz.1.2]
  apply tensorField_readback x d n hn S hS c b L circle ia hAb anchor paired hR a J z hz.1.1 hz.1.2
  have he := (hparam (F z) (hUP hz.1)).trans
    (coordinate_regular_parameter x d n hn S c b L circle ia z hz.1.1 hz.1.2)
  have hp : p (F z) = regularParameter ia z :=
    Prod.ext (Subtype.ext (congrArg
        (fun q : IncomingBoundary × Completion.PositiveTime => q.1) he))
      (congrArg (fun q : IncomingBoundary × Completion.PositiveTime => q.2) he)
  have hγz : γ (F z) = F z := hγ (F z) (hUP hz.1)
  intro v
  have hcast (a b : OffAxisSource n (S.atlas.charts c).chart) (hab : a = b)
      (u : AdjointModel) : HEq (((S.atlas.charts c).fiberIsometry a).symm u)
        (((S.atlas.charts c).fiberIsometry b).symm u) := by
    cases hab
    rfl
  exact (hcast ⟨F z,hz.1.2⟩ ⟨γ (F z),hγoff (F z)⟩
    (Subtype.ext hγz.symm) (J (F z) v)).trans
      ((hread v (F z)).trans
        (incomingFibre_value_heq x d n hn S hS hAb anchor paired hR
          (p (F z)) (regularParameter ia z) hp (initialFrame S hS hAb anchor v)))

theorem local_model {q : ℕ} (a : _root_.P053.OriginalPhysicalTensor.Core S q)
    (z₀ : KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4)
    (hz₀ : z₀ ∈ (coordinateChange n hn circle S.completion (S.atlas.charts c).chart b L ia).source) :
    Nonempty (_root_.P053.DenseSmoothExtension.LocalModel
      (coordinateChange n hn circle S.completion (S.atlas.charts c).chart b L ia).source
      ((coordinateChange n hn circle S.completion (S.atlas.charts c).chart b L ia) ⁻¹'
        originalNativeOffAxisSet S (.inl c))
      (offAxisValue x d n hn S hS c b L circle ia hAb anchor paired hR a) z₀) := by
  classical
  let F := coordinateChange n hn circle S.completion (S.atlas.charts c).chart b L ia
  by_cases haxis : normalProjection (F z₀) = 0
  · obtain ⟨U,hU,hcentre,hsub,f,hf,hread⟩ :=
      actual_local_tensor_extension x d n hn S hS c b L circle ia hAb anchor paired hR a z₀ hz₀ haxis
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
      (offAxisValue_readback x d n hn S hS c b L circle ia hAb anchor paired hR a z (hsub hz.1) hz.2).symm
  · apply local_model_regular x d n hn S hS c b L circle ia hAb anchor paired hR a z₀ hz₀
    exact (originalOffAxis_iff_normalProjection_ne_zero S.bundle (S.atlas.charts c)).mpr
      ⟨L.target_uniform (image_native n hn circle S.completion (S.atlas.charts c).chart b L ia z₀ hz₀),haxis⟩

theorem regular_density :
    ∀ V : Set (KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4), IsOpen V →
      V ⊆ (coordinateChange n hn circle S.completion (S.atlas.charts c).chart b L ia).source →
      V ⊆ closure (V ∩ ((coordinateChange n hn circle S.completion (S.atlas.charts c).chart b L ia) ⁻¹'
        originalNativeOffAxisSet S (.inl c))) := by
  apply _root_.P053.PartialChartDensity.transfer
    (coordinateChange n hn circle S.completion (S.atlas.charts c).chart b L ia).toOpenPartialHomeomorph
    (originalNativeOffAxisSet S (.inl c))
  intro V hV hsub
  exact originalOpenSource_subset_closure_offAxis S.bundle (S.atlas.charts c) hV
    (fun z hz => _root_.P053.IncomingOriginalFullMetricChange.target_original
      x d n hn S c b L circle ia (hsub hz))

/-- The unique actual smooth extension on the full original fixed-sheet
coordinate source, including its complete axis. -/
def extendedField {q : ℕ} (a : _root_.P053.OriginalPhysicalTensor.Core S q) :
    KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4 → NativeOrdered 4 q (InitialFibre x d S hS hAb anchor) :=
  _root_.P053.DenseSmoothExtension.extension
    (coordinateChange n hn circle S.completion (S.atlas.charts c).chart b L ia).source
    ((coordinateChange n hn circle S.completion (S.atlas.charts c).chart b L ia) ⁻¹'
      originalNativeOffAxisSet S (.inl c))
    (offAxisValue x d n hn S hS c b L circle ia hAb anchor paired hR a)
    (local_model x d n hn S hS c b L circle ia hAb anchor paired hR a)

theorem extendedField_smooth {q : ℕ} (a : _root_.P053.OriginalPhysicalTensor.Core S q) :
    ContDiffOn ℝ ∞ (extendedField x d n hn S hS c b L circle ia hAb anchor paired hR a)
      (coordinateChange n hn circle S.completion (S.atlas.charts c).chart b L ia).source :=
  _root_.P053.DenseSmoothExtension.extension_smooth _ _
    (regular_density x d n hn S c b L circle ia) _ _

theorem extendedField_readback {q : ℕ} (a : _root_.P053.OriginalPhysicalTensor.Core S q)
    (z : KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4)
    (hz : z ∈ (coordinateChange n hn circle S.completion (S.atlas.charts c).chart b L ia).source)
    (hoff : coordinateChange n hn circle S.completion (S.atlas.charts c).chart b L ia z ∈
      originalNativeOffAxisSet S (.inl c)) :
    extendedField x d n hn S hS c b L circle ia hAb anchor paired hR a z =
      P053OriginalEndTensor.incoming x d n S hS hn hAb anchor paired a hR
        (regularParameter ia z) (regular_time x d n hn S c b L circle ia z hz hoff)
        ia z hz.1 (regular_readback x d n hn S c b L circle ia z hz hoff) :=
  (_root_.P053.DenseSmoothExtension.extension_readback _ _ _ _ ⟨hz,hoff⟩).trans
    (offAxisValue_readback x d n hn S hS c b L circle ia hAb anchor paired hR a z hz hoff)

/-- The canonical actual fixed-sheet smooth extension is a linear map
on the same original compact core, by uniqueness on its actual dense
regular locus. -/
def extendedLinear (q : ℕ) :
    _root_.P053.OriginalPhysicalTensor.Core S q →ₗ[ℝ]
      KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4 → NativeOrdered 4 q (InitialFibre x d S hS hAb anchor) :=
  _root_.P053.DenseSmoothExtension.linearExtension
    (coordinateChange n hn circle S.completion (S.atlas.charts c).chart b L ia).source
    ((coordinateChange n hn circle S.completion (S.atlas.charts c).chart b L ia) ⁻¹' originalNativeOffAxisSet S (.inl c))
    (regular_density x d n hn S c b L circle ia) (coordinateChange n hn circle S.completion (S.atlas.charts c).chart b L ia).open_source
    (offAxisLinear x d n hn S hS c b L circle ia hAb anchor paired hR q)
    (fun a => local_model x d n hn S hS c b L circle ia hAb anchor paired hR a)

theorem extendedLinear_apply {q : ℕ} (a : _root_.P053.OriginalPhysicalTensor.Core S q) :
    extendedLinear x d n hn S hS c b L circle ia hAb anchor paired hR q a = extendedField x d n hn S hS c b L circle ia hAb anchor paired hR a := rfl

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
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P053IncomingFixedTensor
