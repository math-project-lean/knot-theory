import P053IncomingDeepEndFrames
import P053IncomingNativeTubeScalar

/- Original unverified module: P053IncomingDeepEndFixedSheetLift; public declarations retained. -/
/-! The incoming root-sphere inverse supplies a specified native sheet on
the entire root tube, including its axis.  It is the original P015 map,
and its projection is the original degree-n tube map.  Pulling the same
map through the actual P003 four-dimensional lift supplies the physical
posting equality used by the deep-time frame equation. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 260000
set_option maxRecDepth 4096
open Set Function Filter Bundle Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P053IncomingDeepEnd
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Family.KnotTubeMap
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint ASDSectors
open ASDCharacteristicNumbers
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open SourceActualCapSphereRegularity SourceActualCollarIdentification
open KnotHolonomy.ContractRevision20261110 SourceActualIncomingRootTube001
open SourceActualIncomingBoundaryNative001 SourceActualIncomingBallNative001
open KnotHolonomy.ContractRevision20261020 NativeEndParameterGeometry NativeCoverCoefficientCurvature
open KnotHolonomy.ContractRevision20261125.P003
open BoundaryActualFullLift BoundaryNativeEndFullChart BoundaryFullNativeCover
open BoundaryActualNormalIsometry BoundaryConnectionRestriction
open Geometry Geometry.GG13 Geometry.GG14 Geometry.GG16
open Geometry.GG24 Geometry.GG41 Geometry.GG41Original Geometry.GG41Product
open Geometry.GG26CanonicalFibre P037OriginalProduct P037OriginalFlat P037SameWitness
open P053OriginalDeepEnd P053OriginalEndFull
open P053NativeTubeScalar
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hn : 0 < n)

def fixedRootParameter (circle : Circle) (q : fullEndSource)
    (hq : q.1 ∈ incomingRootTubeDomain circle) : UnitS3 × Completion.PositiveTime :=
  (incomingRootBoundaryMap n hn circle ⟨q.1,hq⟩,q.2)

theorem fixedRoot_physical_square (c : Completion.Surface d.disk) (b : normalBase)
    (H : FullLift S.completion (S.atlas.charts c).chart false n b)
    (circle : Circle) (q : fullEndSource) (hq : q ∈ H.chart.source)
    (hr : q.1 ∈ incomingRootTubeDomain circle) :
    uniformizingMap S.completion n (S.atlas.charts c).chart (H.chart q) =
      openEndMap (d := d.disk) false
        (incomingNativeSphereMap n (fixedRootParameter n hn circle q hr).1,
          (fixedRootParameter n hn circle q hr).2) := by
  rw [H.physical_square q hq]
  change openEndMap (d := d.disk) false
    (tubeMap unknotRepresentative (q.1.1,
      KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone.coverMap n q.1.2),q.2) = _
  simp only [fixedRootParameter,incoming_root_projection_readback]

theorem fixedRoot_offAxis_iff (c : Completion.Surface d.disk) (b : normalBase)
    (H : FullLift S.completion (S.atlas.charts c).chart false n b)
    (circle : Circle) (q : fullEndSource) (hq : q ∈ H.chart.source)
    (hr : q.1 ∈ incomingRootTubeDomain circle) :
    H.chart q ∈ OffAxisSource n (S.atlas.charts c).chart ↔
      (fixedRootParameter n hn circle q hr).1 ∉ range unknotRepresentative := by
  have hdiv : uniformizingMap S.completion n (S.atlas.charts c).chart (H.chart q) ∈
      range (Completion.surfaceMap d.disk) ↔
      (fixedRootParameter n hn circle q hr).1 ∈ range unknotRepresentative := by
    rw [fixedRoot_physical_square x d n S hn c b H circle q hq hr]
    have h := actualEndDiffeomorph_divisor_iff S.completion false
      (incomingNativeSphereMap n (fixedRootParameter n hn circle q hr).1,q.2)
    rw [actualEndDiffeomorph_apply_val] at h
    change openEndMap false
      (incomingNativeSphereMap n (fixedRootParameter n hn circle q hr).1,q.2) ∈
        range (Completion.surfaceMap d.disk) ↔
      incomingNativeSphereMap n (fixedRootParameter n hn circle q hr).1 ∈
        range unknotRepresentative at h
    exact h.trans (incomingNativeSphereMap_divisor_iff n _)
  constructor
  · intro h hbad
    exact h.2 (hdiv.mpr hbad)
  · intro h
    exact ⟨H.target_uniform (H.chart.map_source hq),fun hb => h (hdiv.mp hb)⟩

theorem fixedRootParameter_smoothAt (circle : Circle) (Q : KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4 → fullEndSource)
    (hr : ∀ y, (Q y).1 ∈ incomingRootTubeDomain circle) (z : KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4)
    (hQ : ContMDiffAt (𝓡 4) fullEndModel ∞ Q z) :
    ContMDiffAt (𝓡 4) SphereTimeModel ∞
      (fun y => fixedRootParameter n hn circle (Q y) (hr y)) z := by
  have hR : ContMDiffAt (𝓡 4) sourceModel ∞
      (fun y => (⟨(Q y).1,hr y⟩ : incomingRootTubeDomain circle)) z :=
    (ContMDiffAt.subtypeVal_comp_iff (incomingRootTubeDomain circle) _ z).mp hQ.fst
  exact ((incomingRootBoundaryMap_smooth n hn circle).contMDiffAt.comp z hR).prodMk hQ.snd

variable (hS : S.GeometryConditions) (hAb : AbelianBoundary S)
  (anchor : Circle) (w : Paired x d n S hn anchor) [NeZero n]
  (hR : ReductionEndCondition S.bundle S.normalReduction)

theorem fixed_sheet_native_parameter
    (c : Completion.Surface d.disk) (b : normalBase)
    (H : FullLift S.completion (S.atlas.charts c).chart false n b)
    (circle : Circle) (Q : KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4 → fullEndSource)
    (hQ : ∀ y, Q y ∈ H.chart.source)
    (hr : ∀ y, (Q y).1 ∈ incomingRootTubeDomain circle)
    (hoff : ∀ y, H.chart (Q y) ∈ OffAxisSource n (S.atlas.charts c).chart) :
    ∃ p : KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4 → Complement unknotRepresentative × Completion.PositiveTime,
      (∀ y, ((p y).1.val,(p y).2) = fixedRootParameter n hn circle (Q y) (hr y)) ∧
      (∀ y, actualNativeParameterPoint S c (H.chart ∘ Q) hoff y = incomingSourcePoint x d n S (p y)) ∧
      (∀ y, 1 < (p y).2.val) ∧
      (∀ z, ContMDiffAt (𝓡 4) fullEndModel ∞ Q z →
        ContMDiffAt (𝓡 4) SphereTimeModel ∞ p z) := by
  let hp := fun y => (fixedRoot_offAxis_iff x d n S hn c b H circle (Q y) (hQ y) (hr y)).mp (hoff y)
  let p : KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4 → Complement unknotRepresentative × Completion.PositiveTime :=
    fun y => (⟨(fixedRootParameter n hn circle (Q y) (hr y)).1,hp y⟩,(Q y).2)
  refine ⟨p,fun _ => rfl,?_,fun y => H.source_time (Q y) (hQ y),?_⟩
  · intro y
    apply Subtype.ext
    exact fixedRoot_physical_square x d n S hn c b H circle (Q y) (hQ y) (hr y)
  · intro z hs
    have hp0 := fixedRootParameter_smoothAt n hn circle Q hr z hs
    have hpc : ContMDiffAt (𝓡 4) (𝓡 3) ∞ (fun y => (p y).1) z :=
      (ContMDiffAt.subtypeVal_comp_iff (complementOpen unknotRepresentative) _ z).mp hp0.fst
    exact hpc.prodMk hp0.snd

/-- The fixed sheet and every native connection direction are supplied
together.  The operator law is obtained by the actual incoming producer. -/
theorem fixed_sheet_native_frame
    (c : Completion.Surface d.disk) (b : normalBase)
    (H : FullLift S.completion (S.atlas.charts c).chart false n b)
    (circle : Circle) (Q : KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4 → fullEndSource)
    (hQ : ∀ y, Q y ∈ H.chart.source)
    (hr : ∀ y, (Q y).1 ∈ incomingRootTubeDomain circle)
    (hoff : ∀ y, H.chart (Q y) ∈ OffAxisSource n (S.atlas.charts c).chart) :
    ∃ p : KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4 → Complement unknotRepresentative × Completion.PositiveTime,
    ∃ J : KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4 → AdjointModel ≃ₗᵢ[ℝ] AdjointModel,
      (∀ y, ((p y).1.val,(p y).2) = fixedRootParameter n hn circle (Q y) (hr y)) ∧
      (∀ a y, HEq (((S.atlas.charts c).fiberIsometry ⟨H.chart (Q y),hoff y⟩).symm (J y a))
        (incomingFibre x d n S hn anchor w hS hAb hR (p y).1 (p y).2
          (initialFrame S hS hAb anchor a))) ∧
      (∀ z, ContMDiffAt (𝓡 4) fullEndModel ∞ Q z →
        ContDiffAt ℝ ∞ (fun y => (J y).toContinuousLinearEquiv.toContinuousLinearMap) z ∧
        ∀ a v, fderiv ℝ (fun y => J y a) z v +
          actualReferenceCoverCoefficients S hS c (H.chart (Q z))
            (fderiv ℝ (H.chart ∘ Q) z v) (J z a) = 0) := by
  obtain ⟨p,hread,hpoint,ht,hs⟩ := fixed_sheet_native_parameter x d n S hn c b H circle Q hQ hr hoff
  obtain ⟨J,hJ,hJs,hJp⟩ := native_parameter_frame x d n S hn anchor w hS hAb hR
    c (H.chart ∘ Q) hoff p hpoint
  refine ⟨p,J,hread,hJ,?_⟩
  intro z hz
  have hγ : ContDiffAt ℝ ∞ (H.chart ∘ Q) z :=
    (((H.chart.contMDiffOn_toFun _ (hQ z)).contMDiffAt
      (H.chart.open_source.mem_nhds (hQ z))).comp z hz).contDiffAt
  exact ⟨hJs z (hs z hz) hγ,fun a v => hJp a z (hs z hz) hγ (ht z) v⟩

#print axioms fixedRoot_physical_square
#print axioms fixedRoot_offAxis_iff
#print axioms fixed_sheet_native_parameter
#print axioms fixed_sheet_native_frame
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P053IncomingDeepEnd

end -- close the original noncomputable section

/- Original unverified module: P053IncomingFixedSheetGeometry; public declarations retained. -/
/-! The inverse of the same original full lift is used on an entire
native neighborhood. Its incoming root-sphere chart is fixed once.
The totalizer changes values only outside the specified puncture; on
that puncture its germ is the identity in all four native coordinates. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 280000
set_option maxRecDepth 4096
open Set Function Filter Bundle Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P053IncomingDeepEnd
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Family.KnotTubeMap
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint ASDSectors
open ASDCharacteristicNumbers
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open SourceActualCapSphereRegularity SourceActualCollarIdentification
open KnotHolonomy.ContractRevision20261110 SourceActualIncomingRootTube001
open SourceActualIncomingBoundaryNative001 SourceActualIncomingBallNative001
open KnotHolonomy.ContractRevision20261020 NativeEndParameterGeometry NativeCoverCoefficientCurvature
open KnotHolonomy.ContractRevision20261125.P003
open BoundaryActualFullLift BoundaryNativeEndFullChart BoundaryFullNativeCover
open BoundaryActualNormalIsometry BoundaryConnectionRestriction
open Geometry Geometry.GG13 Geometry.GG14 Geometry.GG16
open Geometry.GG24 Geometry.GG41 Geometry.GG41Original Geometry.GG41Product
open Geometry.GG26CanonicalFibre P037OriginalProduct P037OriginalFlat P037SameWitness
open P053OriginalDeepEnd P053OriginalEndFull
open KnotHolonomy.P002I02
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hn : 0 < n)
  (c : Completion.Surface d.disk) (b : normalBase)
  (H : FullLift S.completion (S.atlas.charts c).chart false n b) (circle : Circle)

def fixedSheetNativeDomain : TopologicalSpace.Opens (KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4) :=
  ⟨H.chart.target ∩ H.chart.symm ⁻¹' (Prod.fst ⁻¹' incomingRootTubeDomain circle),by
    exact H.chart.symm.contMDiffOn.continuousOn.isOpen_inter_preimage
      H.chart.open_target ((incomingRootTubeDomain circle).isOpen.preimage continuous_fst)⟩

def fixedSheetNativeParameter (z : fixedSheetNativeDomain x d n S c b H circle) :
    UnitS3 × Completion.PositiveTime :=
  fixedRootParameter n hn circle (H.chart.symm z.val) z.property.2

theorem fixedSheetNativeParameter_smooth :
    ContMDiff (𝓡 4) SphereTimeModel ∞ (fixedSheetNativeParameter x d n S hn c b H circle) := by
  have hH : ContMDiff (𝓡 4) fullEndModel ∞
      (fun z : fixedSheetNativeDomain x d n S c b H circle => H.chart.symm z.val) := by
    intro z
    exact (H.chart.symm.contMDiffOn.contMDiffAt
      (H.chart.open_target.mem_nhds z.property.1)).comp z
      (contMDiff_subtype_val (U := fixedSheetNativeDomain x d n S c b H circle)).contMDiffAt
  have hroot : ContMDiff (𝓡 4) sourceModel ∞
      (fun z : fixedSheetNativeDomain x d n S c b H circle =>
        (⟨(H.chart.symm z.val).1,z.property.2⟩ : incomingRootTubeDomain circle)) := by
    apply (ContMDiff.subtypeVal_comp_iff (incomingRootTubeDomain circle) _).mp
    exact hH.fst
  exact ((incomingRootBoundaryMap_smooth n hn circle).comp hroot).prodMk hH.snd

theorem fixedSheetNativeParameter_physical
    (z : fixedSheetNativeDomain x d n S c b H circle) :
    uniformizingMap S.completion n (S.atlas.charts c).chart z.val =
      openEndMap (d := d.disk) false
        (incomingNativeSphereMap n (fixedSheetNativeParameter x d n S hn c b H circle z).1,
          (fixedSheetNativeParameter x d n S hn c b H circle z).2) := by
  have he := fixedRoot_physical_square x d n S hn c b H circle
    (H.chart.symm z.val) (H.chart.map_target z.property.1) z.property.2
  erw [H.chart.right_inv z.property.1] at he
  exact he

theorem fixedSheetNativeParameter_time
    (z : fixedSheetNativeDomain x d n S c b H circle) :
    1 < (fixedSheetNativeParameter x d n S hn c b H circle z).2.val :=
  H.source_time (H.chart.symm z.val) (H.chart.map_target z.property.1)

theorem fixedSheetNativeParameter_regular
    (z : fixedSheetNativeDomain x d n S c b H circle)
    (hz : z.val ∈ OffAxisSource n (S.atlas.charts c).chart) :
    (fixedSheetNativeParameter x d n S hn c b H circle z).1 ∉ range unknotRepresentative := by
  apply (fixedRoot_offAxis_iff x d n S hn c b H circle
    (H.chart.symm z.val) (H.chart.map_target z.property.1) z.property.2).mp
  erw [H.chart.right_inv z.property.1]
  exact hz

theorem fixedSheetNativeParameter_forward (q : fullEndSource)
    (hq : q ∈ H.chart.source) (hr : q.1 ∈ incomingRootTubeDomain circle) :
    ∃ hz : H.chart q ∈ fixedSheetNativeDomain x d n S c b H circle,
      fixedSheetNativeParameter x d n S hn c b H circle ⟨H.chart q,hz⟩ =
        fixedRootParameter n hn circle q hr := by
  have hz : H.chart q ∈ fixedSheetNativeDomain x d n S c b H circle :=
    ⟨H.chart.map_source hq,by
      change (H.chart.symm (H.chart q)).1 ∈ incomingRootTubeDomain circle
      erw [H.chart.left_inv hq]
      exact hr⟩
  refine ⟨hz,?_⟩
  change (incomingRootBoundaryMap n hn circle _,(H.chart.symm (H.chart q)).2) =
    (incomingRootBoundaryMap n hn circle ⟨q.1,hr⟩,q.2)
  apply Prod.ext
  · apply congrArg (incomingRootBoundaryMap n hn circle)
    apply Subtype.ext
    exact congrArg Prod.fst (H.chart.left_inv hq)
  · change (H.chart.symm (H.chart q)).2 = q.2
    exact congrArg (fun y : fullEndSource => y.2) (H.chart.left_inv hq)

def fixedSheetNativePuncture : TopologicalSpace.Opens (KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4) :=
  ⟨fixedSheetNativeDomain x d n S c b H circle ∩ OffAxisSource n (S.atlas.charts c).chart,
    (fixedSheetNativeDomain x d n S c b H circle).isOpen.inter (S.atlas.charts c).offAxis_open⟩

theorem fixedSheetNativePuncture_eq :
    (fixedSheetNativePuncture x d n S c b H circle : Set (KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4)) =
      (fixedSheetNativeDomain x d n S c b H circle : Set (KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4)) ∩
        {z | normalProjection z ≠ 0} := by
  ext z
  constructor
  · intro hz
    exact ⟨hz.1,originalOffAxis_normalProjection_ne_zero S.bundle (S.atlas.charts c) ⟨z,hz.2⟩⟩
  · intro hz
    exact ⟨hz.1,(originalOffAxis_iff_normalProjection_ne_zero S.bundle (S.atlas.charts c)).mpr
      ⟨H.target_uniform hz.1.1,hz.2⟩⟩

variable (anchor : Circle) (w : Paired x d n S hn anchor) [NeZero n]
  (hS : S.GeometryConditions) (hAb : AbelianBoundary S)
  (hR : ReductionEndCondition S.bundle S.normalReduction)

theorem fixed_sheet_whole_punctured_frame
    (z₀ : KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4) (hz₀ : z₀ ∈ fixedSheetNativePuncture x d n S c b H circle) :
    ∃ γ : KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4 → KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4,
    ∃ hoff : ∀ z, γ z ∈ OffAxisSource n (S.atlas.charts c).chart,
    ∃ p : KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4 → Complement unknotRepresentative × Completion.PositiveTime,
    ∃ J : KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4 → AdjointModel ≃ₗᵢ[ℝ] AdjointModel,
      (∀ z ∈ fixedSheetNativePuncture x d n S c b H circle, γ z = z) ∧
      (∀ z (hz : z ∈ fixedSheetNativePuncture x d n S c b H circle),
        ((p z).1.val,(p z).2) = fixedSheetNativeParameter x d n S hn c b H circle ⟨z,hz.1⟩) ∧
      (∀ z, actualNativeParameterPoint S c γ hoff z = incomingSourcePoint x d n S (p z)) ∧
      (∀ a z, HEq (((S.atlas.charts c).fiberIsometry ⟨γ z,hoff z⟩).symm (J z a))
        (incomingFibre x d n S hn anchor w hS hAb hR (p z).1 (p z).2
          (initialFrame S hS hAb anchor a))) ∧
      ContDiffOn ℝ ∞ (fun z => (J z).toContinuousLinearEquiv.toContinuousLinearMap)
        (fixedSheetNativePuncture x d n S c b H circle) ∧
      (∀ a z, z ∈ fixedSheetNativePuncture x d n S c b H circle → ∀ v,
        fderiv ℝ (fun y => J y a) z v +
          actualReferenceCoverCoefficients S hS c z v (J z a) = 0) := by
  classical
  let V := fixedSheetNativePuncture x d n S c b H circle
  let γ : KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4 → KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4 := fun z => if z ∈ V then z else z₀
  have hγV (z) : γ z ∈ V := by
    dsimp only [γ]
    split_ifs with hz
    · exact hz
    · exact hz₀
  let hoff := fun z => (hγV z).2
  let N := fun z => fixedSheetNativeParameter x d n S hn c b H circle ⟨γ z,(hγV z).1⟩
  have hreg (z) : (N z).1 ∉ range unknotRepresentative :=
    fixedSheetNativeParameter_regular x d n S hn c b H circle ⟨γ z,(hγV z).1⟩ (hoff z)
  let p : KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4 → Complement unknotRepresentative × Completion.PositiveTime :=
    fun z => (⟨(N z).1,hreg z⟩,(N z).2)
  have hpoint (z) : actualNativeParameterPoint S c γ hoff z = incomingSourcePoint x d n S (p z) := by
    apply Subtype.ext
    exact fixedSheetNativeParameter_physical x d n S hn c b H circle ⟨γ z,(hγV z).1⟩
  have hgerm (z) (hz : z ∈ V) : γ =ᶠ[𝓝 z] id := by
    filter_upwards [V.isOpen.mem_nhds hz] with y hy
    exact if_pos hy
  have hγsmooth (z) (hz : z ∈ V) : ContDiffAt ℝ ∞ γ z :=
    contDiffAt_id.congr_of_eventuallyEq (hgerm z hz)
  have hp (z) (hz : z ∈ V) : ContMDiffAt (𝓡 4) SphereTimeModel ∞ p z := by
    have harg : ContMDiffAt (𝓡 4) (𝓡 4) ∞
        (fun y => (⟨γ y,(hγV y).1⟩ : fixedSheetNativeDomain x d n S c b H circle)) z :=
      (ContMDiffAt.subtypeVal_comp_iff (fixedSheetNativeDomain x d n S c b H circle) _ z).mp
        (hγsmooth z hz).contMDiffAt
    have hN := (fixedSheetNativeParameter_smooth x d n S hn c b H circle).contMDiffAt.comp z harg
    have hpc : ContMDiffAt (𝓡 4) (𝓡 3) ∞ (fun y => (p y).1) z :=
      (ContMDiffAt.subtypeVal_comp_iff (complementOpen unknotRepresentative) _ z).mp hN.fst
    exact hpc.prodMk hN.snd
  obtain ⟨J,hread,hs,hparallel⟩ := native_parameter_frame x d n S hn anchor w hS hAb hR
    c γ hoff p hpoint
  refine ⟨γ,hoff,p,J,?_,?_,hpoint,hread,?_,?_⟩
  · intro z hz
    exact if_pos hz
  · intro z hz
    change fixedSheetNativeParameter x d n S hn c b H circle ⟨γ z,(hγV z).1⟩ = _
    exact congrArg (fixedSheetNativeParameter x d n S hn c b H circle) (Subtype.ext (if_pos hz))
  · intro z hz
    exact (hs z (hp z hz) (hγsmooth z hz)).contDiffWithinAt
  · intro a z hz v
    have ht : 1 < (p z).2.val :=
      fixedSheetNativeParameter_time x d n S hn c b H circle ⟨γ z,(hγV z).1⟩
    have he := hparallel a z (hp z hz) (hγsmooth z hz) ht v
    have hγz : γ z = z := if_pos hz
    have hd : fderiv ℝ γ z v = v := by
      rw [(hgerm z hz).fderiv_eq]
      simp only [fderiv_id,ContinuousLinearMap.id_apply]
    simpa only [hγz,hd] using he

#print axioms fixedSheetNativeParameter_physical
#print axioms fixedSheetNativeParameter_forward
#print axioms fixedSheetNativePuncture_eq
#print axioms fixed_sheet_whole_punctured_frame
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P053IncomingDeepEnd

end -- close the original noncomputable section

/- Original unverified module: P053IncomingDeepEndAxisExtension; public declarations retained. -/
/-! Actual incoming application of the four-dimensional axis extension.
Only original S, its full lift and its fixed incoming root chart enter
the assumptions. No smooth extension or parallel frame is assumed. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 300000
set_option maxRecDepth 4096
open Set Function Filter Bundle Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P053IncomingDeepEnd
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint ASDSectors
open ASDCharacteristicNumbers
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open SourceActualCapSphereRegularity SourceActualCollarIdentification
open KnotHolonomy.ContractRevision20261110 SourceActualIncomingRootTube001
open SourceActualIncomingBoundaryNative001 SourceActualIncomingBallNative001
open KnotHolonomy.ContractRevision20261020 NativeEndParameterGeometry NativeCoverCoefficientCurvature PositiveWeightSupply
open KnotHolonomy.ContractRevision20261125.P003
open BoundaryActualFullLift BoundaryNativeEndFullChart BoundaryFullNativeCover
open BoundaryActualNormalIsometry BoundaryConnectionRestriction
open Geometry.GG13 Geometry.GG24 Geometry.GG41 Geometry.GG41Original Geometry.GG41Product
open Geometry.GG26CanonicalFibre P037OriginalProduct P037OriginalFlat P037SameWitness
open P053OriginalDeepEnd P053OriginalEndFull
open KnotHolonomy.P002I02
open _root_.P053.ParallelMetricExtension4D
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hn : 0 < n)
  (c : Completion.Surface d.disk) (b : normalBase)
  (L : FullLift S.completion (S.atlas.charts c).chart false n b) (circle : Circle)
  (anchor : Circle) (w : Paired x d n S hn anchor) [NeZero n]
  (hS : S.GeometryConditions) (hAb : AbelianBoundary S)
  (hR : ReductionEndCondition S.bundle S.normalReduction)

theorem actual_fixed_sheet_axis_extension
    (a : KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4) (haxis : normalProjection a = 0)
    (ha : a ∈ fixedSheetNativeDomain x d n S c b L circle) :
    ∃ r : ℝ, ∃ hr : 0 < r,
    ∃ hsub : box canonicalSplit a r ⊆ fixedSheetNativeDomain x d n S c b L circle,
    ∃ p : KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4 → Complement unknotRepresentative × Completion.PositiveTime,
    ∃ H : KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4 → AdjointModel ≃ₗᵢ[ℝ] AdjointModel,
      ContDiffOn ℝ ∞ (fun z => (H z).toContinuousLinearEquiv.toContinuousLinearMap)
        (box canonicalSplit a r) ∧
      ContDiffOn ℝ ∞ (fun z => (H z).symm.toContinuousLinearEquiv.toContinuousLinearMap)
        (box canonicalSplit a r) ∧
      (∀ z (hz : z ∈ box canonicalSplit a r)
        (hoff : z ∈ OffAxisSource n (S.atlas.charts c).chart),
        ((p z).1.val,(p z).2) = fixedSheetNativeParameter x d n S hn c b L circle ⟨z,hsub hz⟩) ∧
      (∀ v z (hz : z ∈ box canonicalSplit a r)
        (hoff : z ∈ OffAxisSource n (S.atlas.charts c).chart),
        HEq (((S.atlas.charts c).fiberIsometry ⟨z,hoff⟩).symm (H z v))
          (incomingFibre x d n S hn anchor w hS hAb hR (p z).1 (p z).2
            (initialFrame S hS hAb anchor v))) ∧
      (∀ v z, z ∈ box canonicalSplit a r → ∀ e,
        fderiv ℝ (fun y => H y v) z e +
          actualReferenceCoverCoefficients S hS c z e (H z v) = 0) := by
  let V := fixedSheetNativeDomain x d n S c b L circle
  have hVU : (V : Set (KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4)) ⊆ uniformizingSource S.completion n (S.atlas.charts c).chart :=
    fun z hz => L.target_uniform hz.1
  have hstrict : a ∈ actualStrictTail S c := by
    refine ⟨hVU ha,?_⟩
    change 1 < actualAttachedTime d.disk
      (uniformizingMap S.completion n (S.atlas.charts c).chart a)
    rw [fixedSheetNativeParameter_physical x d n S hn c b L circle ⟨a,ha⟩,
      actualAttachedTime_openEnd_all]
    exact fixedSheetNativeParameter_time x d n S hn c b L circle ⟨a,ha⟩
  have hne : (fixedSheetNativePuncture x d n S c b L circle : Set (KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4)).Nonempty := by
    apply Set.Nonempty.of_closure
    exact ⟨a,originalOpenSource_subset_closure_offAxis S.bundle (S.atlas.charts c) V.isOpen hVU ha⟩
  obtain ⟨z₀,hz₀⟩ := hne
  obtain ⟨γ,hoff,p,J,hγ,hparam,hpoint,hread,hJs,hJp⟩ :=
    fixed_sheet_whole_punctured_frame x d n S hn c b L circle anchor w hS hAb hR z₀ hz₀
  obtain ⟨r,hr,hsub,H,hs,hsi,hH,hHp⟩ :=
    P053OriginalNativeParallel.local_parallel_isometry_extension S hS hAb c a hstrict haxis
      V V.isOpen ha hVU J hJs hJp
  refine ⟨r,hr,hsub,p,H,hs,hsi,?_,?_,hHp⟩
  · intro z hz hoffz
    exact hparam z ⟨hsub hz,hoffz⟩
  · intro v z hz hoffz
    have he := hread v z
    have hγz : γ z = z := hγ z ⟨hsub hz,hoffz⟩
    rw [hH z hz hoffz]
    have hcast (a b : OffAxisSource n (S.atlas.charts c).chart) (hab : a = b)
        (u : AdjointModel) : HEq (((S.atlas.charts c).fiberIsometry a).symm u)
          (((S.atlas.charts c).fiberIsometry b).symm u) := by
      cases hab
      rfl
    exact (hcast ⟨z,hoffz⟩ ⟨γ z,hoff z⟩ (Subtype.ext hγz.symm) (J z v)).trans he

#print axioms actual_fixed_sheet_axis_extension
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P053IncomingDeepEnd

end -- close the original noncomputable section
