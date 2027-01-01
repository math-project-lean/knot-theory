import P053KernelApplication
import P043SourceLocalInverseFullDataLinearityPrefixAssembly
import P043SourceInverseAssembly01
import P043SourceLocalInversePrefixAssembly01

/-! CP536: exact original helper sections factored into a separately qualified module.
Original public statements, namespaces, local instances, options, and proof bodies are retained. -/


section P043SourceLocalInverseAssemblyPart3
set_option maxErrors 1 -- P043_MINIMAL_INVERSE_INSTRUMENTATION

/-! Original helper P043RotationTensorWeightedRegular; exact post-import bytes follow. -/
section SourceAssemblyPart9

/-! All-rank regular local witnesses for the actual inverse compact
column. Its scalar is read from the same physical compact cutoff. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 260000
set_option maxRecDepth 8192
open Set Function Filter Bundle Manifold
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationTensorWeighted
open Geometry.GG02 Geometry.GG02.NormalizedFamily809 Geometry.GG02.OriginalFrame809
open Geometry.GG02.Reentry983 Geometry.GG06.Rescue809
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier SourceOpenCollarGluing
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment SourceActualTwoCapGluing001
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open P026Ordinary GG28Construction P026FullBundle P026FullFamilyGroupoid
open P043RotationOrdinaryParameter P043RotationOrdinaryDescent
open KnotHolonomy.P002I02 KnotHolonomy.P036OriginalNativePhysicalCore
open KnotHolonomy.P036LocalSmoothDescent KnotHolonomy.P036NativeLocalSmoothPullback
private theorem p043OriginalColumnScalarSmooth {X TensorSpace : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup TensorSpace] [NormedSpace ℝ TensorSpace]
    {f : X→ℝ} {g : X→TensorSpace} {U : Set X}
    (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g U) :
    ContDiffOn ℝ ∞ (fun z=>f z • g z) U := hf.smul hg

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hn : 0<n)
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
variable (A : GG06Data x d n S hn)
  (g : CapFilledCarrier x d n→E4→L[ℝ]E4→L[ℝ]ℝ)
  (D5 : GG05Data x d n S hn g A.beta)
  (D : Family x d n S hn A.beta) {r : ℕ}
  (s : P043RotationFullOrderedSection.Data D r)
  (hD : ∀ {i j : P026NoncapBundle.Index x d n S}
    (G : Arrow x d n S hn A.beta (.inr (.inr i)) (.inr (.inr j))) z,
    D.E G z=G.noncap.transition z)
  (φ : Completion.Ambient d.disk→ℝ)
  (χ : ActualTwoCapAttachment x d S.completion→ℝ)
  (hφ : ∀p : capAttachmentOriginalPiece x d S.completion,
    φ p.val=χ (rightInclusion (actualTwoCapOverlap x d S.completion) p))

p043_full_data_linearity_observe "original_column_000"
def tensor : CovariantTensor S.bundle r := fun p=>
  φ p.val • P043RotationTensorPhysical.tensor x d n S hn A D s p

p043_full_data_linearity_observe "original_column_001"
theorem tensor_zero (p : Complement S.completion) (hp : φ p.val=0) :
    tensor x d n S hn A D s φ p=0 := by
  rw [tensor, hp]
  exact _root_.zero_smul ℝ (P043RotationTensorPhysical.tensor x d n S hn A D s p)

variable (q : capAttachmentOriginalPiece x d S.completion)
  (a : (retained949RegularChart x d n S q).domain)
  (p : Complement S.completion)
local notation "Z" => regularChange x d n S q a p
local notation "U" => regularWindow x d n S q a p A.beta
local notation "C" => retained809OrdinaryNormalizedChart x d n S A.beta q a

p043_full_data_linearity_observe "original_column_002"
include hφ in
theorem scalar_regular_read (y : E4) (hy : y∈U) :
    φ (originalNativeProjection S (.inr p) y)=χ ((C).projection (Z y)) := by
  obtain ⟨a0,hr,hrp⟩ := P043OrdinaryPhysicalCoverage.point_projection x d n S A.beta q a (Z y) hy.2
  have hr' : a0.val=(originalRegularPoint S p y).val :=
    hr.trans (congrArg Subtype.val (regularChange_square x d n S q a p y hy.1))
  calc
    φ (originalNativeProjection S (.inr p) y)=φ a0.val := congrArg φ hr'.symm
    _=χ (rightInclusion (actualTwoCapOverlap x d S.completion) a0) := hφ a0
    _=χ ((C).projection (Z y)) := congrArg χ hrp.symm

p043_full_data_linearity_observe "original_column_003"
def regularValue (y : E4) : NativeOrdered 4 r AdjointModel :=
  χ ((C).projection (Z y)) • P043RotationTensorRegularRead.value x d n S hn A D s q a p y

p043_full_data_linearity_observe "original_column_004"
theorem regularValue_smooth
    (hχ : ∀i,ContDiffOn ℝ ∞ (χ∘(normalized809Family x d n S hn A.beta i).projection)
      (normalized809Family x d n S hn A.beta i).domain) :
    ContDiffOn ℝ ∞ (regularValue x d n S hn A D s χ q a p) U := by
  have hZ : ContDiffOn ℝ ∞ Z U :=
    (regularChange x d n S q a p).contMDiffOn_toFun.contDiffOn.mono inter_subset_left
  have hscalar := (hχ (index x d n S q a)).comp
    hZ (fun _ hy=>hy.2)
  exact p043OriginalColumnScalarSmooth hscalar
    (P043RotationTensorRegularRead.value_smooth x d n S hn A D s q a p)

p043_full_data_linearity_observe "original_column_005"
include g D5 hD hφ in
theorem regularValue_read (y : E4) (hy : y∈U) :
    regularValue x d n S hn A D s χ q a p y=
      rawNativeReading S (tensor x d n S hn A D s φ) (.inr p) y := by
  have hyo : y∈originalNativeOffAxisSet S (.inr p) :=
    ⟨regularChange_original x d n S q a p y hy.1,(originalRegularPoint S p y).property⟩
  rw [rawNativeReading,dif_pos hyo]
  apply ContinuousMultilinearMap.ext
  intro v
  have h := P043RotationTensorRegularRead.value_read x d n S hn A g D5 D s hD q a p y hy v
  change χ ((C).projection (Z y)) • P043RotationTensorRegularRead.value x d n S hn A D s q a p y v=_
  rw [h]
  change χ ((C).projection (Z y)) •
      originalNativeFrame S (.inr p) ⟨y,hyo⟩
        (P043RotationTensorPhysical.tensor x d n S hn A D s (originalRegularPoint S p y)
          (fun j=>originalNativeTangent S (.inr p) ⟨y,hyo⟩ (v j)))=
    originalNativeFrame S (.inr p) ⟨y,hyo⟩
      (φ (originalNativeProjection S (.inr p) y) •
        P043RotationTensorPhysical.tensor x d n S hn A D s (originalRegularPoint S p y)
          (fun j=>originalNativeTangent S (.inr p) ⟨y,hyo⟩ (v j)))
  rw [map_smul,scalar_regular_read x d n S hn A φ χ hφ q a p y hy]

p043_full_data_linearity_observe "original_column_006"
include g D5 hD hφ in
def regularLocalData
    (hχ : ∀i,ContDiffOn ℝ ∞ (χ∘(normalized809Family x d n S hn A.beta i).projection)
      (normalized809Family x d n S hn A.beta i).domain)
    (y : E4) (hy : y∈U) :
    LocalSmoothData ((originalNativeAtlas S).domain (.inr p))
      (originalNativeOffAxisSet S (.inr p))
      (rawNativeReading S (tensor x d n S hn A D s φ) (.inr p)) y :=
  ⟨U,regularWindow_open x d n S q a p A.beta,hy,
    (fun y hy=>regularChange_original x d n S q a p y hy.1),
    regularValue x d n S hn A D s χ q a p,
    regularValue_smooth x d n S hn A D s χ q a p hχ,
    fun y hy=>regularValue_read x d n S hn A g D5 D s hD φ χ hφ q a p y hy.1⟩

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationTensorWeighted

end
end SourceAssemblyPart9

/-! Original helper P043RotationTensorWeightedNormal; exact post-import bytes follow. -/
section SourceAssemblyPart10

/-! Every-slot inverse compact readback across the original branch axis. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 280000
set_option maxRecDepth 8192
open Set Function Filter Bundle Manifold
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationTensorWeightedNormal
open Geometry.GG02 Geometry.GG02.NormalizedFamily809 Geometry.GG02.OriginalFrame809
open Geometry.GG02.Reentry983 Geometry.GG02.Reentry984 Geometry.GG06.Rescue809 Geometry.GG41Original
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
open P043RotationPhysicalCutoff P043RotationOriginalNormalWindow
open GG39bOriginalNative GG39bOriginalTails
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
  (p : Completion.Surface d.disk) (z : E4)
  (hz : z∈(originalNativeAtlas S).domain (.inl p))
  (hθ : originalNativeProjection S (.inl p) z∈tsupport (thetaA x d n S hn anchor B))
local notation "a" => center x d n S hn anchor B p z hz hθ
local notation "L" => gauge x d n S hn anchor B p z hz hθ
local notation "U" => window x d n S hn anchor B p z hz hθ
local notation "i" => P043RotationOriginalPhysicalTensor.normalIndex x d n S p a
local notation "φ" => fA x d n S hn anchor B
local notation "T" => P043RotationTensorWeighted.tensor x d n S hn B.D.charts D s φ

p043_full_data_linearity_observe "original_column_007"
theorem scalar_read (y : E4) (hy : y∈U) :
    φ (originalNativeProjection S (.inl p) y)=
      fC x d n S hn anchor B
        ((retained809NormalizedChart x d n S hn B.D.charts.beta p a).projection (L y)) := by
  obtain ⟨q,hq,hproj⟩ := window_read x d n S hn anchor B p z hz hθ y hy
  rw [hproj,←original_f_read x d n S hn anchor B q,hq]

p043_full_data_linearity_observe "original_column_008"
def value (y : E4) : NativeOrdered 4 r AdjointModel :=
  φ (originalNativeProjection S (.inl p) y) •
    (s.value i (L y)).compContinuousLinearMap (fun _=>(L).toContinuousLinearMap)

p043_full_data_linearity_observe "original_column_009"
theorem value_smooth :
    ContDiffOn ℝ ∞ (value x d n S hn anchor B D s p z hz hθ) U := by
  have hf0 := (compact_f_smooth x d n S hn anchor B i).comp
    (L).contDiff.contDiffOn (fun _ hy=>hy)
  have hf : ContDiffOn ℝ ∞ (fun y=>φ (originalNativeProjection S (.inl p) y)) U :=
    hf0.congr (fun y hy=>scalar_read x d n S hn anchor B p z hz hθ y hy)
  have hfield := (s.smooth i).comp (L).contDiff.contDiffOn (fun _ hy=>hy)
  exact P043RotationTensorWeighted.p043OriginalColumnScalarSmooth hf
    (orderedPullback_smooth 4 r AdjointModel U
    (fun y=>s.value i (L y)) (fun _=>(L).toContinuousLinearMap) hfield contDiffOn_const)

p043_full_data_linearity_observe "original_column_010"
include hD in
theorem value_read (y : E4) (hy : y∈U∩originalNativeOffAxisSet S (.inl p)) :
    value x d n S hn anchor B D s p z hz hθ y=rawNativeReading S T (.inl p) y := by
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
    obtain ⟨q,hq,hproj⟩ := window_read x d n S hn anchor B p z hz hθ y hy.1
    have hb := originalCutoff_support x d n S hn B.D
      (sameBandLevels x d n S hn anchor B) htheta
    have hpiece : originalNativeProjection S (.inl p) y∈
        capAttachmentOriginalPiece x d S.completion := hq ▸ q.property
    have hp : coverPoint n (S.atlas.charts p).chart w∈region x d n S hn B.D.charts := by
      refine ⟨hpiece,?_⟩
      change actualAttachedTime d.disk (originalNativeProjection S (.inl p) y)<(1+B.D.charts.beta)+1
      have hbeta : B.D.charts.beta=B.gamma := B.same_beta
      rw [hbeta]
      change actualAttachedTime d.disk (originalNativeProjection S (.inl p) y)<2+2*B.gamma/3 at hb
      have hgamma : 0<B.gamma := B.gamma_pos
      linarith
    have hq' : q=⟨(coverPoint n (S.atlas.charts p).chart w).val,hp.1⟩ := Subtype.ext hq
    have hprojection : (retained809NormalizedChart x d n S hn B.D.charts.beta p a).projection (L y)=
        rightInclusion (actualTwoCapOverlap x d S.completion)
          ⟨(coverPoint n (S.atlas.charts p).chart w).val,hp.1⟩ := hproj.trans (congrArg _ hq')
    have hr := P043RotationTensorPhysical.normal_read_of_projection
      x d n S hn B.D.charts B.g B.sameD5 D s hD p a (L y) hy.1 w
      ((L).symm_apply_apply y).symm hp hprojection (fun j=>L (v j))
    have hv : (fun j=>coverTangent n (S.atlas.charts p).chart w
        ((retained950NativeGauge (retained984Weight x d n S p (a).val)).symm (L (v j))))=
        (fun j=>coverTangent n (S.atlas.charts p).chart w (v j)) :=
      funext (fun j=>congrArg (coverTangent n (S.atlas.charts p).chart w) ((L).symm_apply_apply (v j)))
    rw [hv] at hr
    exact congrArg (fun t : AdjointModel=>φ (originalNativeProjection S (.inl p) y) • t) hr.symm

p043_full_data_linearity_observe "original_column_011"
include hD in
def localData :
    LocalSmoothData ((originalNativeAtlas S).domain (.inl p))
      (originalNativeOffAxisSet S (.inl p)) (rawNativeReading S T (.inl p)) z :=
  ⟨U,window_open x d n S hn anchor B p z hz hθ,window_mem x d n S hn anchor B p z hz hθ,
    window_subset x d n S hn anchor B p z hz hθ,
    value x d n S hn anchor B D s p z hz hθ,
    value_smooth x d n S hn anchor B D s p z hz hθ,
    value_read x d n S hn anchor B D s hD p z hz hθ⟩

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationTensorWeightedNormal

end
end SourceAssemblyPart10

/-! Original helper P043RotationTensorInverseFactory; exact post-import bytes follow. -/
section SourceAssemblyPart11

/-! Construction of the full original native inverse compact column at every tensor rank.
All local witnesses are derived from the genuine normalized SOURCE:
ordinary physical descent, original normal retained windows, and zero
outside the actual compact original cutoff support. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 260000
set_option maxRecDepth 8192
open Set Function Filter Bundle Manifold
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationTensorInverseFactory
open Geometry.GG02 Geometry.GG02.NormalizedFamily809 Geometry.GG02.OriginalFrame809
open Geometry.GG02.Reentry983 Geometry.GG06.Rescue809 Geometry.GG41Original
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceOpenCollarGluing
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment SourceActualTwoCapGluing001
open KnotHolonomy.ContractRevision20261020.PositiveWeightSupply
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open P026Ordinary GG28Construction P026FullBundle P037OriginalSourceSections P026FullFamilyGroupoid
open P043RotationOrdinaryParameter P043RotationOrdinaryDescent
open KnotHolonomy.P002I02 KnotHolonomy.P036OriginalNativePhysicalCore
open KnotHolonomy.P036LocalSmoothDescent KnotHolonomy.P036NativeLocalSmoothPullback
open KnotHolonomy.P036NativeChartGlobalization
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
local notation "K" => tsupport (thetaA x d n S hn anchor B)

p043_full_data_linearity_observe "original_column_012"
theorem support_compact : IsCompact K :=
  originalCutoff_compact x d n S hn B.D (sameBandLevels x d n S hn anchor B)

p043_full_data_linearity_observe "original_column_013"
theorem support_height (p : Completion.Ambient d.disk) (hp : p∈K) :
    actualAttachedTime d.disk p<2+2*B.gamma/3 :=
  originalCutoff_support x d n S hn B.D (sameBandLevels x d n S hn anchor B) hp

p043_full_data_linearity_observe "original_column_014"
theorem support_originalPiece : K⊆capAttachmentOriginalPiece x d S.completion := by
  intro p hp
  change actualAttachedTime d.disk p<(1+capAttachmentWidth x d)+1
  exact (support_height x d n S hn anchor B p hp).trans
    (sameBandLevels x d n S hn anchor B).inside_retained

p043_full_data_linearity_observe "original_column_015"
theorem support_beta (p : Completion.Ambient d.disk) (hp : p∈K) :
    actualAttachedTime d.disk p<(1+B.D.charts.beta)+1 := by
  have h := support_height x d n S hn anchor B p hp
  have hbeta : B.D.charts.beta=B.gamma := B.same_beta
  rw [hbeta]
  have hgamma : 0<B.gamma := B.gamma_pos
  linarith

p043_full_data_linearity_observe "original_column_016"
theorem tensor_zero (p : Complement S.completion) (hp : p.val∉K) : T p=0 := by
  apply P043RotationTensorWeighted.tensor_zero
  have hzero := image_eq_zero_of_notMem_tsupport hp
  change entryF (thetaA x d n S hn anchor B p.val)=0
  rw [hzero,entryF_zero]

p043_full_data_linearity_observe "original_column_017"
theorem support_region (p : Complement S.completion) (hp : p.val∈K) :
    p∈region x d n S hn B.D.charts := by
  have hb := originalCutoff_support x d n S hn B.D (sameBandLevels x d n S hn anchor B) hp
  constructor
  · change actualAttachedTime d.disk p.val<(1+capAttachmentWidth x d)+1
    exact hb.trans (sameBandLevels x d n S hn anchor B).inside_retained
  · change actualAttachedTime d.disk p.val<(1+B.D.charts.beta)+1
    have hbeta : B.D.charts.beta=B.gamma := B.same_beta
    rw [hbeta]
    change actualAttachedTime d.disk p.val<2+2*B.gamma/3 at hb
    have hgamma : 0<B.gamma := B.gamma_pos
    linarith

p043_full_data_linearity_observe "original_column_018"
def localData : P043RotationOriginalLocalCore.LocalData S T := by
  classical
  letI : T2Space (Completion.Ambient d.disk) := S.completion.ambientT2
  intro j z hz
  by_cases hp : (originalNativeAtlas S).projection j z∈K
  · cases j with
    | inl p =>
      exact ⟨P043RotationTensorWeightedNormal.localData x d n S hn anchor B D s hD p z hz hp⟩
    | inr p =>
      let p0 := originalRegularPoint S p z
      have hp0 : p0.val∈K := hp
      have hreg := support_region x d n S hn anchor B p0 hp0
      obtain ⟨q,a,y,hy,he⟩ := P043OrdinaryPhysicalCoverage.regular_coverage
        x d n S B.D.charts.beta p0 hreg.1 hreg.2
      have hw := regularWindow_center x d n S q a p B.D.charts.beta z y hz hy he
      exact ⟨P043RotationTensorWeighted.regularLocalData
        x d n S hn B.D.charts B.g B.sameD5 D s hD φ χ
        (original_f_read x d n S hn anchor B) q a p
        (compact_f_smooth x d n S hn anchor B) z hw⟩
  · exact ⟨zeroLocalData S T K (support_compact x d n S hn anchor B).isClosed
      (tensor_zero x d n S hn anchor B D s) j z hz hp⟩

p043_full_data_linearity_observe "original_column_019"
def core (R : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
    (originalNativeAdjoint S) r) : OriginalCore S r R :=
  P043RotationOriginalLocalCore.core S T (localData x d n S hn anchor B D s hD)
    K (support_compact x d n S hn anchor B) (tensor_zero x d n S hn anchor B D s) R

p043_full_data_linearity_observe "original_column_020"
theorem core_physical (R : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
    (originalNativeAdjoint S) r) :
    physicalTensor S R (core x d n S hn anchor B D s hD R)=T :=
  P043RotationOriginalLocalCore.core_physical S T
    (localData x d n S hn anchor B D s hD) K
    (support_compact x d n S hn anchor B) (tensor_zero x d n S hn anchor B D s) R

p043_full_data_linearity_observe "original_column_021"
theorem core_zero (R : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
    (originalNativeAdjoint S) r) (j : OriginalNativeChart S) (z : E4)
    (hz : z∈(originalNativeAtlas S).domain j)
    (hp : originalNativeProjection S j z∉K) :
    (core x d n S hn anchor B D s hD R).val j z=0 :=
  P043RotationOriginalLocalCore.family_support S T (localData x d n S hn anchor B D s hD)
    K (support_compact x d n S hn anchor B) (tensor_zero x d n S hn anchor B D s) j z hz hp

p043_full_data_linearity_observe "original_column_022"
theorem core_normal (R : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
    (originalNativeAdjoint S) r) (p : Completion.Surface d.disk) (z : E4)
    (hz : z∈(originalNativeAtlas S).domain (.inl p))
    (hp : originalNativeProjection S (.inl p) z∈K) :
    (core x d n S hn anchor B D s hD R).val (.inl p) z=
      P043RotationTensorWeightedNormal.value x d n S hn anchor B D s p z hz hp z := by
  let L := P043RotationTensorWeightedNormal.localData x d n S hn anchor B D s hD p z hz hp
  exact P043RotationOriginalLocalCore.family_local S T (localData x d n S hn anchor B D s hD)
    (.inl p) z hz L z L.mem_carrier

p043_full_data_linearity_observe "original_column_023"
theorem core_regular (R : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
    (originalNativeAdjoint S) r) (p : Complement S.completion)
    (q : capAttachmentOriginalPiece x d S.completion)
    (a : (retained949RegularChart x d n S q).domain)
    (z : E4) (hz : z∈regularWindow x d n S q a p B.D.charts.beta) :
    (core x d n S hn anchor B D s hD R).val (.inr p) z=
      P043RotationTensorWeighted.regularValue x d n S hn B.D.charts D s χ q a p z := by
  let L := P043RotationTensorWeighted.regularLocalData
    x d n S hn B.D.charts B.g B.sameD5 D s hD φ χ
    (original_f_read x d n S hn anchor B) q a p
    (compact_f_smooth x d n S hn anchor B) z hz
  exact P043RotationOriginalLocalCore.family_local S T (localData x d n S hn anchor B D s hD)
    (.inr p) z (regularChange_original x d n S q a p z hz.1) L z L.mem_carrier

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationTensorInverseFactory

end
end SourceAssemblyPart11

end P043SourceLocalInverseAssemblyPart3

