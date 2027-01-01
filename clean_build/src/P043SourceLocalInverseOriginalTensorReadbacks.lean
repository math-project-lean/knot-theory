import P043RotationOutgoingPhysicalSource
import P043SourceLocalInverseOriginalFactoryPrefix

/-! CP536: exact original helper sections factored into a separately qualified module.
Original public statements, namespaces, local instances, options, and proof bodies are retained. -/


section P043SourceLocalInverseAssemblyPart4
set_option maxErrors 1 -- P043_MINIMAL_INVERSE_INSTRUMENTATION

/-! Original helper P043RotationTensorInverseReadbacks; exact post-import bytes follow. -/
section SourceAssemblyPart3

/-! The actual inverse compact field in every retained normalized chart.
The fixed-chart local witness agrees with the physical tensor off the
axis, so the preserved original extension uniqueness includes the axis.
No inverse identity or extra output covariance is assumed. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 300000
set_option synthInstance.maxHeartbeats 300000
set_option maxRecDepth 8192
open Set Function Filter Bundle Manifold
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationTensorInverseReadbacks
open Geometry.GG02 Geometry.GG02.NormalizedFamily809 Geometry.GG02.OriginalFrame809
open Geometry.GG02.Reentry983 Geometry.GG02.Reentry984 Geometry.GG02.Reentry996
open Geometry.GG06.Rescue809 Geometry.GG41Original
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceOpenCollarGluing
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment SourceActualTwoCapGluing001
open KnotHolonomy.ContractRevision20261020.PositiveWeightSupply
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open P026Ordinary GG28Construction P026FullBundle P026FullFamilyGroupoid NativeInvariantSmoothing
open P043RotationOrdinaryParameter P043RotationOrdinaryDescent
open KnotHolonomy.P002I02 KnotHolonomy.P036OriginalNativePhysicalCore
open KnotHolonomy.P036LocalSmoothDescent KnotHolonomy.P036NativeLocalSmoothPullback
open P043RotationPhysicalCutoff GG39bOriginalNative GG39bOriginalTails
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hn : 0<n) (anchor : Circle)
  (B : GG41OriginalSelection x d n S hn anchor)
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
variable (D : Family x d n S hn B.D.charts.beta) {r : ℕ}
  (s : P043RotationFullOrderedSection.Data D r)
  (hD : ∀ {i j : P026NoncapBundle.Index x d n S}
    (G : Arrow x d n S hn B.D.charts.beta (.inr (.inr i)) (.inr (.inr j))) z,
    D.E G z=G.noncap.transition z)
local notation "φ" => fA x d n S hn anchor B
local notation "χ" => fC x d n S hn anchor B
local notation "T" => P043RotationTensorWeighted.tensor x d n S hn B.D.charts D s φ
variable (p : Completion.Surface d.disk) (a : retained949Domain x d n S p)
local notation "L" => retained950NativeGauge (retained984Weight x d n S p a.val)
local notation "C" => retained809NormalizedChart x d n S hn B.D.charts.beta p a
local notation "i" => P043RotationOriginalPhysicalTensor.normalIndex x d n S p a

p043_full_data_linearity_observe "original_column_035"
def normalWindow : Set E4 := L ⁻¹' (C).domain

p043_full_data_linearity_observe "original_column_036"
theorem normalWindow_open : IsOpen (normalWindow x d n S hn anchor B p a) :=
  (C).domain_open.preimage (L).continuous

p043_full_data_linearity_observe "original_column_037"
theorem normalWindow_subset : normalWindow x d n S hn anchor B p a⊆
    (originalNativeAtlas S).domain (.inl p) := by
  intro y hy
  have h := P043RotationRetained.gauge_mapsTo x d n S hn B.D.charts.beta p a hy
  exact (L).symm_apply_apply y ▸ h

p043_full_data_linearity_observe "original_column_038"
theorem normal_projection (y : E4) (hy : y∈normalWindow x d n S hn anchor B p a) :
    ∃q : capAttachmentOriginalPiece x d S.completion,
      q.val=originalNativeProjection S (.inl p) y ∧ (C).projection (L y)=copy x d n S q := by
  obtain ⟨hsrc,hproj,hinside,hgauge⟩ :=
    retained996_readback x d n S hn B.D.charts.beta p a (L y) hy
  refine ⟨⟨uniformizingMap S.completion n (S.atlas.charts p).chart ((L).symm (L y)),hsrc.2⟩,?_,hproj⟩
  change uniformizingMap S.completion n (S.atlas.charts p).chart ((L).symm (L y))=
    uniformizingMap S.completion n (S.atlas.charts p).chart y
  rw [ContinuousLinearEquiv.symm_apply_apply]

p043_full_data_linearity_observe "original_column_039"
theorem normal_scalar (y : E4) (hy : y∈normalWindow x d n S hn anchor B p a) :
    φ (originalNativeProjection S (.inl p) y)=χ ((C).projection (L y)) := by
  obtain ⟨q,hq,hproj⟩ := normal_projection x d n S hn anchor B p a y hy
  rw [hproj,←original_f_read x d n S hn anchor B q,hq]

p043_full_data_linearity_observe "original_column_040"
def normalValue (y : E4) : NativeOrdered 4 r AdjointModel :=
  φ (originalNativeProjection S (.inl p) y) •
    (s.value i (L y)).compContinuousLinearMap (fun _=>(L).toContinuousLinearMap)

p043_full_data_linearity_observe "original_column_041"
theorem normalValue_smooth :
    ContDiffOn ℝ ∞ (normalValue x d n S hn anchor B D s p a)
      (normalWindow x d n S hn anchor B p a) := by
  have hf0 := (compact_f_smooth x d n S hn anchor B i).comp
    (L).contDiff.contDiffOn (fun _ hy=>hy)
  have hf : ContDiffOn ℝ ∞ (fun y=>φ (originalNativeProjection S (.inl p) y))
      (normalWindow x d n S hn anchor B p a) :=
    hf0.congr (fun y hy=>normal_scalar x d n S hn anchor B p a y hy)
  have hfield := (s.smooth i).comp (L).contDiff.contDiffOn (fun _ hy=>hy)
  exact hf.smul (orderedPullback_smooth 4 r AdjointModel _
    (fun y=>s.value i (L y)) (fun _=>(L).toContinuousLinearMap) hfield contDiffOn_const)

p043_full_data_linearity_observe "original_column_042"
include hD in
theorem normalValue_read (y : E4)
    (hy : y∈normalWindow x d n S hn anchor B p a∩originalNativeOffAxisSet S (.inl p)) :
    normalValue x d n S hn anchor B D s p a y=rawNativeReading S T (.inl p) y := by
  rw [rawNativeReading,dif_pos hy.2]
  apply ContinuousMultilinearMap.ext
  intro v
  let w : OffAxisSource n (S.atlas.charts p).chart := ⟨y,hy.2⟩
  change φ (originalNativeProjection S (.inl p) y) • s.value i (L y) (fun j=>L (v j))=
    (S.atlas.charts p).fiberIsometry w
      (φ (originalNativeProjection S (.inl p) y) •
        P043RotationTensorPhysical.tensor x d n S hn B.D.charts D s
          (coverPoint n (S.atlas.charts p).chart w)
          (fun j=>coverTangent n (S.atlas.charts p).chart w (v j)))
  rw [map_smul]
  by_cases hf : φ (originalNativeProjection S (.inl p) y)=0
  · rw [hf,zero_smul,zero_smul]
  · have htheta : originalNativeProjection S (.inl p) y∈tsupport (thetaA x d n S hn anchor B) := by
      apply subset_closure
      intro hzero
      apply hf
      change entryF (thetaA x d n S hn anchor B (originalNativeProjection S (.inl p) y))=0
      rw [hzero,entryF_zero]
    obtain ⟨q,hq,hproj⟩ := normal_projection x d n S hn anchor B p a y hy.1
    have hp : coverPoint n (S.atlas.charts p).chart w∈region x d n S hn B.D.charts :=
      P043RotationTensorInverseFactory.support_region x d n S hn anchor B _ htheta
    have hq' : q=⟨(coverPoint n (S.atlas.charts p).chart w).val,hp.1⟩ := Subtype.ext hq
    have hprojection : (C).projection (L y)=
        rightInclusion (actualTwoCapOverlap x d S.completion)
          ⟨(coverPoint n (S.atlas.charts p).chart w).val,hp.1⟩ := hproj.trans (congrArg _ hq')
    have hr := P043RotationTensorPhysical.normal_read_of_projection
      x d n S hn B.D.charts B.g B.sameD5 D s hD p a (L y) hy.1 w
      ((L).symm_apply_apply y).symm hp hprojection (fun j=>L (v j))
    have hv : (fun j=>coverTangent n (S.atlas.charts p).chart w ((L).symm (L (v j))))=
        (fun j=>coverTangent n (S.atlas.charts p).chart w (v j)) :=
      funext (fun j=>congrArg (coverTangent n (S.atlas.charts p).chart w) ((L).symm_apply_apply (v j)))
    rw [hv] at hr
    exact congrArg (fun t : AdjointModel=>φ (originalNativeProjection S (.inl p) y) • t) hr.symm

p043_full_data_linearity_observe "original_column_043"
include hD in
def normalLocalData (y : E4) (hy : y∈normalWindow x d n S hn anchor B p a) :
    LocalSmoothData ((originalNativeAtlas S).domain (.inl p))
      (originalNativeOffAxisSet S (.inl p)) (rawNativeReading S T (.inl p)) y :=
  ⟨normalWindow x d n S hn anchor B p a,normalWindow_open x d n S hn anchor B p a,hy,
    normalWindow_subset x d n S hn anchor B p a,
    normalValue x d n S hn anchor B D s p a,
    normalValue_smooth x d n S hn anchor B D s p a,
    normalValue_read x d n S hn anchor B D s hD p a⟩

variable (R : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
  (originalNativeAdjoint S) r)
local notation "core" => P043RotationTensorInverseFactory.core x d n S hn anchor B D s hD R

p043_full_data_linearity_observe "original_column_044"
include hD in
theorem normal_core_read (y : E4) (hy : y∈normalWindow x d n S hn anchor B p a) :
    (core).val (.inl p) y=normalValue x d n S hn anchor B D s p a y := by
  let H := P043RotationTensorInverseFactory.localData x d n S hn anchor B D s hD
  let N := normalLocalData x d n S hn anchor B D s hD p a y hy
  exact P043RotationOriginalLocalCore.family_local S T H (.inl p) y
    (normalWindow_subset x d n S hn anchor B p a hy) N y N.mem_carrier

p043_full_data_linearity_observe "original_column_045"
include hD in
theorem normal_ordered (z : E4) (hz : z∈(C).domain) (v : Fin r→E4) :
    P043RotationRetained.ordered x d n S p a R core z v=
      χ ((C).projection z) • s.value i z v := by
  have hy : (L).symm z∈normalWindow x d n S hn anchor B p a := by
    change L ((L).symm z)∈(C).domain
    simpa only [ContinuousLinearEquiv.apply_symm_apply] using hz
  rw [P043RotationRetained.ordered_slots,
    normal_core_read x d n S hn anchor B D s hD p a R ((L).symm z) hy]
  change φ (originalNativeProjection S (.inl p) ((L).symm z)) •
    s.value i (L ((L).symm z)) (fun j=>L ((L).symm (v j)))=_
  simp only [ContinuousLinearEquiv.apply_symm_apply]
  have hf := normal_scalar x d n S hn anchor B p a ((L).symm z) hy
  simp only [ContinuousLinearEquiv.apply_symm_apply] at hf
  rw [hf]

p043_full_data_linearity_observe "original_column_046"
include hD in
theorem ordinary_ordered (q : capAttachmentOriginalPiece x d S.completion)
    (b : (retained949RegularChart x d n S q).domain) (z : E4)
    (hz : z∈(retained809OrdinaryNormalizedChart x d n S B.D.charts.beta q b).domain)
    (v : Fin r→E4) :
    P043RotationOrdinary.ordered x d n S R core q b z v=
      χ ((retained809OrdinaryNormalizedChart x d n S B.D.charts.beta q b).projection z) •
        s.value (index x d n S q b) z v := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.completion.ambientT2
  rw [P043RotationOrdinary.ordered_slots,
    P043RotationTensorInverseFactory.core_physical x d n S hn anchor B D s hD R]
  change (actualOriginalFrame S.bundle (ordinaryPoint x d S q b z)).symm
      (φ (ordinaryPoint x d S q b z).val •
        P043RotationTensorPhysical.tensor x d n S hn B.D.charts D s (ordinaryPoint x d S q b z)
          (fun j=>mfderiv (𝓡 4) (𝓡 4) (ordinaryPoint x d S q b) z (v j)))=_
  rw [map_smul,P043RotationTensorPhysical.ordinary_read x d n S hn B.D.charts B.g B.sameD5 D s hD q b z hz v]
  obtain ⟨q0,hq,hproj⟩ := P043OrdinaryPhysicalCoverage.point_projection x d n S B.D.charts.beta q b z hz
  have hf : φ (ordinaryPoint x d S q b z).val=
      χ ((retained809OrdinaryNormalizedChart x d n S B.D.charts.beta q b).projection z) := by
    have hcutoff : φ q0.val =
        χ (rightInclusion (actualTwoCapOverlap x d S.completion) q0) :=
      original_f_read x d n S hn anchor B q0
    exact (congrArg φ hq.symm).trans (hcutoff.trans (congrArg χ hproj.symm))
  rw [hf]

p043_full_data_linearity_observe "original_column_047"
include hD in
theorem noncap_ordered (j : P026NoncapBundle.Index x d n S) (z : E4)
    (hz : z∈(normalized809Family x d n S hn B.D.charts.beta (.inr (.inr j))).domain)
    (v : Fin r→E4) :
    P043RotationNoncap.ordered x d n S R core j z v=
      χ ((normalized809Family x d n S hn B.D.charts.beta (.inr (.inr j))).projection z) •
        s.value (.inr (.inr j)) z v := by
  rcases j with ⟨p,a⟩ | ⟨q,b⟩
  · exact normal_ordered x d n S hn anchor B D s hD p a R z hz v
  · exact ordinary_ordered x d n S hn anchor B D s hD R q b z hz v

#print axioms normal_ordered
#print axioms noncap_ordered
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationTensorInverseReadbacks

end
end SourceAssemblyPart3

end P043SourceLocalInverseAssemblyPart4

