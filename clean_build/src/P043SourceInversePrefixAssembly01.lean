import P043RotationNativePointReadback
import P043RotationPhysicalCutoff
import P043RotationRetained
import P043RotationSelectedSourceSmooth
import P043RotationCanonicalLinearity
import P043RotationTensorPhysical
import P043RotationOriginalRegularFrame
import P043RotationOrdinaryRegularChange
import P043RotationTensorPostSmooth
import P043CoreCapCylinderIncomingCapLiftRead
import P043PartialCopyReadbacks
import P043RotationCylinderTransitionBand
import P043OriginalIncomingBandParameter
import P043OriginalOutgoingBandParameter
import P043RotationOutgoingCapParameter
import P043RotationOriginalSourceReadbacks
import P037PairedCoefficientPhysical

set_option linter.unusedSectionVars false

set_option maxErrors 1 -- P043_FIRST_ERROR_REPORTING_ONLY

/-! Literal source/inverse helper assembly; original file scopes are isolated below. -/

/-! Original helper P043RotationOriginalNormalWindow; exact post-import bytes follow. -/
section SourceAssemblyPart1

/-! Literal original normal-chart windows for the inverse compact column.
The window and fixed gauge are produced from actual cutoff support; all
points of the original branch axis remain in the construction. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 700000
set_option maxRecDepth 8192
open Set Function Filter Topology
open scoped ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationOriginalNormalWindow
open Geometry.GG02 Geometry.GG02.NormalizedFamily809 Geometry.GG02.OriginalBeta809
open Geometry.GG02.Reentry983 Geometry.GG02.Reentry984 Geometry.GG02.Reentry996
open Geometry.GG06.Rescue809 Geometry.GG02.OriginalFrame809
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceOpenCollarGluing
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001 SourceActualCapAttachment
open KnotHolonomy.ContractRevision20261020 PositiveWeightSupply
open KnotHolonomy.P002I02 GG39bOriginalNative GG39bOriginalTails
open P043RotationPhysicalCutoff Geometry.GG41Original
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hn : 0<n) (anchor : Circle)
  (B : GG41OriginalSelection x d n S hn anchor)
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
variable (p : Completion.Surface d.disk) (z : E4)
  (hz : z∈(originalNativeAtlas S).domain (.inl p))
  (hθ : originalNativeProjection S (.inl p) z∈tsupport (thetaA x d n S hn anchor B))

include hθ in
theorem original_piece : originalNativeProjection S (.inl p) z∈
    capAttachmentOriginalPiece x d S.completion := by
  have h := originalCutoff_support x d n S hn B.D (sameBandLevels x d n S hn anchor B) hθ
  change actualAttachedTime d.disk (originalNativeProjection S (.inl p) z)<
    (1+capAttachmentWidth x d)+1
  exact lt_trans h (sameBandLevels x d n S hn anchor B).inside_retained

def center : retained949Domain x d n S p :=
  ⟨z,hz,original_piece x d n S hn anchor B p z hθ⟩

theorem center_beta :
    (retained949Chart x d n hn S p (center x d n S hn anchor B p z hz hθ)).projection z∈
      actual950RetainedBetaImage x d S.completion B.D.charts.beta := by
  let a := center x d n S hn anchor B p z hz hθ
  have he := Registry809.native949_extend_apply (retained949Map x d n S p) a a
  change (retained949Chart x d n hn S p a).projection a.val∈
    actual950RetainedBetaImage x d S.completion B.D.charts.beta
  have he' : (retained949Chart x d n hn S p a).projection a.val=retained949Map x d n S p a := he
  rw [he']
  apply (actual950_retained_beta_readback x d S.completion B.D.charts.beta _).mpr
  have h := originalCutoff_support x d n S hn B.D (sameBandLevels x d n S hn anchor B) hθ
  change actualAttachedTime d.disk (originalNativeProjection S (.inl p) z)<2+2*B.gamma/3 at h
  change actualAttachedTime d.disk (originalNativeProjection S (.inl p) z)<(1+B.D.charts.beta)+1
  have hbeta : B.D.charts.beta=B.gamma := B.same_beta
  rw [hbeta]
  have hgamma : 0<B.gamma := B.gamma_pos
  linarith

def gauge : E4≃L[ℝ]E4 := retained950NativeGauge
  (retained984Weight x d n S p (center x d n S hn anchor B p z hz hθ).val)

def window : Set E4 := gauge x d n S hn anchor B p z hz hθ ⁻¹'
  (retained809NormalizedChart x d n S hn B.D.charts.beta p
    (center x d n S hn anchor B p z hz hθ)).domain

theorem window_open : IsOpen (window x d n S hn anchor B p z hz hθ) :=
  (retained809NormalizedChart x d n S hn B.D.charts.beta p
    (center x d n S hn anchor B p z hz hθ)).domain_open.preimage
      (gauge x d n S hn anchor B p z hz hθ).continuous

theorem window_mem : z∈window x d n S hn anchor B p z hz hθ :=
  (retained809_normalized_center x d n S hn B.D.charts.beta p
    (center x d n S hn anchor B p z hz hθ)
    (center_beta x d n S hn anchor B p z hz hθ)).1

theorem window_subset : window x d n S hn anchor B p z hz hθ⊆
    (originalNativeAtlas S).domain (.inl p) := by
  intro y hy
  have h := P043RotationRetained.gauge_mapsTo x d n S hn B.D.charts.beta p
    (center x d n S hn anchor B p z hz hθ) hy
  exact (gauge x d n S hn anchor B p z hz hθ).symm_apply_apply y ▸ h

theorem window_read (y : E4) (hy : y∈window x d n S hn anchor B p z hz hθ) :
    ∃ q : capAttachmentOriginalPiece x d S.completion,
      q.val=originalNativeProjection S (.inl p) y ∧
      (retained809NormalizedChart x d n S hn B.D.charts.beta p
        (center x d n S hn anchor B p z hz hθ)).projection
          (gauge x d n S hn anchor B p z hz hθ y)=copy x d n S q := by
  let a := center x d n S hn anchor B p z hz hθ
  let L := gauge x d n S hn anchor B p z hz hθ
  obtain ⟨hsrc,hproj,hinside,hgauge⟩ := retained996_readback x d n S hn B.D.charts.beta p a (L y) hy
  refine ⟨⟨uniformizingMap S.completion n (S.atlas.charts p).chart (L.symm (L y)),hsrc.2⟩,?_,hproj⟩
  change uniformizingMap S.completion n (S.atlas.charts p).chart (L.symm (L y))=
    uniformizingMap S.completion n (S.atlas.charts p).chart y
  rw [ContinuousLinearEquiv.symm_apply_apply]

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationOriginalNormalWindow

end
end SourceAssemblyPart1

/-! Original helper P043RotationSelectedSourceLinearity; exact post-import bytes follow. -/
section SourceAssemblyPart2

/-! Pointwise linearity of the true selected-to-full normalized SOURCE. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 240000
set_option maxRecDepth 8192
open Set Function
open scoped Topology ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationSelectedSource
open Geometry.GG02.NormalizedFamily809 GG28Construction
open P026FullBundle P026FullFamilyGroupoid P026SelectedFamilyBundle
open P037OriginalSourceSections
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega)
  (hS : S.GeometryConditions) (hAb : EndpointIndexContracts.AbelianBoundary S)
  (anchor : Circle) (hn : 0<n) (D7 : GG07Data x d n S hn)
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
variable (D28 : GG28Data x d n S hS hAb anchor hn D7)
  (D29 : GG29Data x d n S hS hAb anchor hn D7 D28)
local notation "e" => selectedCoordinates x d n S hS hAb anchor hn D7
local notation "Core" => P043RotationSelectedCore.Core x d n S hS hAb anchor hn D7 D28 D29
local instance : SMul ℝ Core := (Submodule.module Core).toSMul

theorem one_add (s t : Core) (i : D7.native.Chart) (z : E4) :
    one x d n S hS hAb anchor hn D7 D28 D29 (s+t) i z=
      one x d n S hS hAb anchor hn D7 D28 D29 s i z+
      one x d n S hS hAb anchor hn D7 D28 D29 t i z := by
  apply ContinuousLinearMap.ext
  intro v
  simp only [ContinuousLinearMap.add_apply,one_apply,NativeCompactCore.add_apply,
    ContinuousMultilinearMap.add_apply,map_add]

theorem one_smul (c : ℝ) (s : Core) (i : D7.native.Chart) (z : E4) :
    one x d n S hS hAb anchor hn D7 D28 D29 (c•s) i z=
      c•one x d n S hS hAb anchor hn D7 D28 D29 s i z := by
  apply ContinuousLinearMap.ext
  intro v
  simp only [ContinuousLinearMap.smul_apply,one_apply,NativeCompactCore.smul_apply,
    ContinuousMultilinearMap.smul_apply,map_smul]

theorem full_one_add (s t : Core) (i : Normalized809Index x d n S) (z : E4) :
    (fullSection x d n S hS hAb anchor hn D7 D28 D29 (s+t)).one i z=
      (fullSection x d n S hS hAb anchor hn D7 D28 D29 s).one i z+
      (fullSection x d n S hS hAb anchor hn D7 D28 D29 t).one i z :=
  P043RotationCanonicalSection.canonicalOne_add_of
    (sourceSection x d n S hS hAb anchor hn D7 D28 D29 s)
    (sourceSection x d n S hS hAb anchor hn D7 D28 D29 t)
    (sourceSection x d n S hS hAb anchor hn D7 D28 D29 (s+t))
    (one_add x d n S hS hAb anchor hn D7 D28 D29 s t) i z

theorem full_one_smul (c : ℝ) (s : Core) (i : Normalized809Index x d n S) (z : E4) :
    (fullSection x d n S hS hAb anchor hn D7 D28 D29 (c•s)).one i z=
      c•(fullSection x d n S hS hAb anchor hn D7 D28 D29 s).one i z :=
  P043RotationCanonicalSection.canonicalOne_smul_of
    (sourceSection x d n S hS hAb anchor hn D7 D28 D29 s)
    (sourceSection x d n S hS hAb anchor hn D7 D28 D29 (c•s)) c
    (one_smul x d n S hS hAb anchor hn D7 D28 D29 c s) i z

#print axioms full_one_add
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationSelectedSource

end
end SourceAssemblyPart2

/-! Original helper P043RotationTensorPhysicalLinearity; exact post-import bytes follow. -/
section SourceAssemblyPart3

/-! Linearity of actual physical descent with the original fixed ordinary
representative and every genuine tangent slot. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 220000
set_option maxRecDepth 8192
open Set Function Filter Bundle Manifold
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationTensorPhysical
open Geometry.GG02 Geometry.GG02.NormalizedFamily809
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment SourceActualTwoCapGluing001
open P026FullBundle P026FullFamilyGroupoid
open P043RotationOrdinaryDescent P043RotationTensorDescent
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hn : 0<n)
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
variable (A : GG06Data x d n S hn) (D : Family x d n S hn A.beta) {r : ℕ}
  (s t u : P043RotationFullOrderedSection.Data D r)

theorem physicalValue_add_of (h : ∀i z,u.value i z=s.value i z+t.value i z)
    (p : Complement S.completion) :
    physicalValue x d n S hn A D u p=
      physicalValue x d n S hn A D s p+physicalValue x d n S hn A D t p := by
  classical
  by_cases hp : p∈region x d n S hn A
  · simp only [P043RotationTensorDescent.physicalValue,dif_pos hp,P043RotationTensorDescent.value]
    apply ContinuousMultilinearMap.ext
    intro v
    simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply,h,
      ContinuousMultilinearMap.add_apply]
  · simp only [P043RotationTensorDescent.physicalValue,dif_neg hp,add_zero]

theorem physicalValue_smul_of (c : ℝ) (h : ∀i z,t.value i z=c•s.value i z)
    (p : Complement S.completion) :
    physicalValue x d n S hn A D t p=c•physicalValue x d n S hn A D s p := by
  classical
  by_cases hp : p∈region x d n S hn A
  · simp only [P043RotationTensorDescent.physicalValue,dif_pos hp,P043RotationTensorDescent.value]
    apply ContinuousMultilinearMap.ext
    intro v
    simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply,h,
      ContinuousMultilinearMap.smul_apply]
  · simp only [P043RotationTensorDescent.physicalValue,dif_neg hp]
    apply ContinuousMultilinearMap.ext
    intro v
    change (0 : AdjointModel) = c • (0 : AdjointModel)
    exact (smul_zero c).symm

theorem tensor_add_of (h : ∀i z,u.value i z=s.value i z+t.value i z) :
    tensor x d n S hn A D u=tensor x d n S hn A D s+tensor x d n S hn A D t := by
  funext p
  apply ContinuousMultilinearMap.ext
  intro v
  simp only [Pi.add_apply,ContinuousMultilinearMap.add_apply,tensor_apply,
    physicalValue_add_of x d n S hn A D s t u h,ContinuousMultilinearMap.add_apply,map_add]

theorem tensor_smul_of (c : ℝ) (h : ∀i z,t.value i z=c•s.value i z) :
    tensor x d n S hn A D t=c•tensor x d n S hn A D s := by
  funext p
  apply ContinuousMultilinearMap.ext
  intro v
  simp only [Pi.smul_apply,ContinuousMultilinearMap.smul_apply,tensor_apply,
    physicalValue_smul_of x d n S hn A D s t c h,ContinuousMultilinearMap.smul_apply,map_smul]

#print axioms tensor_add_of
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationTensorPhysical

end
end SourceAssemblyPart3

/-! Original helper P043RotationTensorRegularRead; exact post-import bytes follow. -/
section SourceAssemblyPart4

/-! The unchanged original regular-chart reading in every tensor slot. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 220000
set_option maxRecDepth 8192
open Set Function Filter Bundle Manifold
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationTensorRegularRead
open Geometry.GG02 Geometry.GG02.NormalizedFamily809 Geometry.GG02.OriginalFrame809
open Geometry.GG02.Reentry983 Geometry.GG06.Rescue809
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier SourceOpenCollarGluing
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment SourceActualTwoCapGluing001
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open P026Ordinary GG28Construction P026FullBundle P026FullFamilyGroupoid NativeInvariantSmoothing
open P043RotationOrdinaryParameter P043RotationOrdinaryDescent
open KnotHolonomy.P002I02 KnotHolonomy.P036OriginalNativePhysicalCore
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
  (q : capAttachmentOriginalPiece x d S.completion)
  (a : (retained949RegularChart x d n S q).domain)
  (p : Complement S.completion)
local notation "Z" => regularChange x d n S q a p
local notation "U" => regularWindow x d n S q a p A.beta

def value (y : E4) : NativeOrdered 4 r AdjointModel :=
  (P043RotationOriginalRegularFrame.matrix S p y).compContinuousMultilinearMap
    ((s.value (index x d n S q a) (Z y)).compContinuousLinearMap (fun _=>fderiv ℝ Z y))

theorem value_smooth : ContDiffOn ℝ ∞ (value x d n S hn A D s q a p) U := by
  have hZ0 : ContDiffOn ℝ ∞ Z (Z).source :=
    (regularChange x d n S q a p).contMDiffOn_toFun.contDiffOn
  have hZ : ContDiffOn ℝ ∞ Z U := hZ0.mono inter_subset_left
  have hd : ContDiffOn ℝ ∞ (fderiv ℝ Z) U := by
    intro y hy
    exact ((hZ0.contDiffAt ((regularChange x d n S q a p).open_source.mem_nhds hy.1)).fderiv_right
      (by simp)).contDiffWithinAt
  have hfield := (s.smooth (index x d n S q a)).comp hZ (fun _ hy=>hy.2)
  have hpre := orderedPullback_smooth 4 r AdjointModel U
    (fun y=>s.value (index x d n S q a) (Z y)) (fderiv ℝ Z) hfield hd
  have hmat : ContDiffOn ℝ ∞ (P043RotationOriginalRegularFrame.matrix S p) U :=
    (P043RotationOriginalRegularFrame.matrix_smooth S p).mono
      (fun y hy=>regularChange_original x d n S q a p y hy.1)
  exact KnotHolonomy.P043RotationTensorPostSmooth.post_smooth hmat hpre

include g D5 hD in
theorem value_read (y : E4) (hy : y∈U) (v : Fin r→E4) :
    value x d n S hn A D s q a p y v=
      nativeRead S (P043RotationTensorPhysical.tensor x d n S hn A D s)
        (.inr p) ⟨y,regularChange_original x d n S q a p y hy.1,
          (originalRegularPoint S p y).property⟩ v := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.completion.ambientT2
  have ho := P043RotationTensorPhysical.ordinary_read x d n S hn A g D5 D s hD
    q a (Z y) hy.2 (fun j=>fderiv ℝ Z y (v j))
  have ht : (fun j=>mfderiv (𝓡 4) (𝓡 4) (ordinaryPoint x d S q a) (Z y)
      (fderiv ℝ Z y (v j)))=(fun j=>originalPreferredChartTangentMap S p y (v j)) :=
    funext (fun j=>regularChange_tangent x d n S q a p y hy.1 (v j))
  rw [ht,regularChange_square x d n S q a p y hy.1] at ho
  have he := congrArg (actualOriginalFrame S.bundle (originalRegularPoint S p y)) ho
  rw [LinearIsometryEquiv.apply_symm_apply] at he
  have hf := P043RotationOriginalRegularFrame.matrix_read S p y
    (regularChange_original x d n S q a p y hy.1)
    (s.value (index x d n S q a) (Z y) (fun j=>fderiv ℝ Z y (v j)))
  exact hf.trans (congrArg (originalNativeFrame S (.inr p)
    ⟨y,regularChange_original x d n S q a p y hy.1,(originalRegularPoint S p y).property⟩) he.symm)

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationTensorRegularRead

end
end SourceAssemblyPart4

/-! Original helper P043CoreCapCylinderIncomingFieldRead; exact post-import bytes follow. -/
section SourceAssemblyPart5

/-! Exact all-point readings of the actual incoming physical source
maps. The finite quotient equivalences cancel before reading the genuine
partial diffeomorphism and its derivative. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 300000
set_option maxRecDepth 8192
open Set Function Filter Topology Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043CoreCapCylinderIncomingFieldRead
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDSectors ASDAdjoint
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261109.SourceActualCapSphereRegularity (SphereTimeModel)
open Geometry.GG41Original Geometry.GG41Product Geometry.GG26CanonicalFibre
open P037OriginalFlat P037NativeAtlas P037ActualNative P037IncomingAuxiliary P037IncomingGeometry
open P039FlatSignedSource P043RotationNativeCoordinates P043RotationPartialCopy
open P043RotationPhysicalCutoff
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) [NeZero n]
  (hS : S.GeometryConditions) (hAb : AbelianBoundary S) (anchor : Circle)
  (B : GG41OriginalSelection x d n S hn anchor) (D26 : GG26Data x d S hS hAb anchor)
local notation "CS" => P037IncomingShort.chartedSpace x d B.gamma B.gamma_pos B.gamma_lt_width.le
local notation "C0" => P037IncomingCalibration.charts x d B.gamma B.gamma_pos B.gamma_lt_width.le
local notation "cal" => P037IncomingOriented.calibration x d B.gamma B.gamma_pos B.gamma_lt_width.le
local notation "C" => P037OrientedGeometry.charts (𝓡 4) C0 cal
local notation "cv" => P037OrientedGeometry.charts_cover (𝓡 4) C0 cal
  (P037IncomingShort.charts_cover x d B.gamma B.gamma_pos B.gamma_lt_width.le)
local notation "base" => shortFiniteDiffeomorph x d B.gamma B.gamma_pos B.gamma_lt_width.le n
local notation "Z" => P043IncomingCylinderAtlas.oldCharts
local notation "zcv" => P043IncomingCylinderAtlas.oldCharts_cover
local notation "G" => incomingCylinderFiniteDiffeomorph n
local notation "F" => P043RotationIncomingCylinderPosting.toCap x d n S hn anchor B
local notation "L" => radialDiffeomorph x d B.gamma B.gamma_pos B.gamma_lt_width.le
local notation "fN" => P043RotationIncomingCapCutoff.f x d n S hn anchor B
local notation "fZ" => fIncoming x d n S hn anchor B
local notation "incN" => signedInclusion x d S hS hAb anchor D26 (𝓡 4) C cv base
local notation "incZ" => signedInclusion x d S hS hAb anchor D26 SphereTimeModel Z zcv G
variable (dc mc dz mz : ℝ)
local notation "EC" => P043CoreCapCylinderPhysicalSource.Incoming.capEquivalence x d n hn S hS hAb anchor B D26 dc mc
local notation "EZ" => P043CoreCapCylinderPhysicalSource.Incoming.cylinderEquivalence x d n hn S hS hAb anchor B D26 dz mz
local notation "TC" => P043CoreCapCylinderPhysicalSource.Incoming.toCap x d n hn S hS hAb anchor B D26 dc mc dz mz
local notation "TZ" => P043CoreCapCylinderPhysicalSource.Incoming.toCylinder x d n hn S hS hAb anchor B D26 dc mc dz mz
local notation "QC" => (P043IncomingPhysicalChannel.channel x d n hn S hS hAb anchor B D26 dc mc).SourceCore
local notation "QZ" => (P043IncomingCylinderChannel.channel x d n hn S hS hAb anchor B D26 dz mz).SourceCore

theorem capLift_tangent (s : QC) (p : ActualIncomingNativeCap x d) (v : Fin 1→E4) : letI := CS;
    tangent x d S hS hAb anchor (𝓡 4) C cv (incN ((EC).symm s)) p v=
      s.val () (L p) (fun a=>mfderiv (𝓡 4) (𝓡 4) L p (v a)) := by
  letI := CS
  have hPoint := P043RotationNativeCoordinates.tangent_of_globalField
    x d S hS hAb anchor (𝓡 4) C cv (incN ((EC).symm s)) L p v
  have hField := congrArg
    (fun T=>T (fun a=>mfderiv (𝓡 4) (𝓡 4) L p (v a)))
    (P043CoreCapCylinderRoundtrip.Incoming.capLift_field x d n hn S hS hAb anchor B D26 dc mc s (L p))
  have h := hPoint.trans hField
  exact h

theorem toCap_field (s : QZ) (z : E4) (v : Fin 1→E4) : letI := CS;
    (TC s).val () z v=fN ((L).symm z) •
      tangent x d S hS hAb anchor SphereTimeModel Z zcv (incZ ((EZ).symm s))
        ((F).symm ((L).symm z))
        (fun a=>mfderiv (𝓡 4) SphereTimeModel (F).symm ((L).symm z)
          (mfderiv (𝓡 4) (𝓡 4) (L).symm z (v a))) := by
  letI := CS
  have hField := congrArg (fun t => t v)
    (P043CoreCapCylinderRoundtrip.Incoming.capLift_field
      x d n hn S hS hAb anchor B D26 dc mc (TC s) z)
  have hLift := P043CoreCapCylinderRoundtrip.Incoming.capLift_toCap
    x d n hn S hS hAb anchor B D26 dc mc dz mz s
  have hSigned := P043CoreCapCylinderRoundtrip.Incoming.signedToCap_ordered
    x d n hn S hS hAb anchor B D26 ((EZ).symm s)
  have hCore := (congrArg incN hLift).trans hSigned
  have hRead := congrArg
    (fun a => globalField x d S hS hAb anchor (𝓡 4) C cv a L z v) hCore
  have hPoint := P043PartialCopyReadbacks.pairedCore_tangent x d S hS hAb anchor
    SphereTimeModel (𝓡 4) Z zcv C cv (F).symm (incZ ((EZ).symm s)) fN fZ
    (P043RotationIncomingCapCutoff.f_smooth x d n S hn anchor B)
    (P043CoreCapCylinderSupport.Incoming.cap_f_support x d n S hn anchor B)
    (P043CoreCapCylinderSupport.Incoming.cylinder_f_support x d n S hn anchor B)
    (P043CoreCapCylinderIncoming.match_target x d n S hn anchor B)
    ((L).symm z) (fun a=>mfderiv (𝓡 4) (𝓡 4) (L).symm z (v a))
  exact hField.symm.trans (hRead.trans hPoint)

theorem toCylinder_tangent (s : QC) (p : IncomingCylinder) (v : Fin 1→Model 3×ℝ) : letI := CS;
    tangent x d S hS hAb anchor SphereTimeModel Z zcv (incZ ((EZ).symm (TZ s))) p v=
      fZ p • tangent x d S hS hAb anchor (𝓡 4) C cv (incN ((EC).symm s)) (F p)
        (fun a=>mfderiv SphereTimeModel (𝓡 4) F p (v a)) := by
  letI := CS
  have hLift := P043CoreCapCylinderRoundtrip.Incoming.cylinderLift_toCylinder
    x d n hn S hS hAb anchor B D26 dc mc dz mz s
  have hSigned := P043CoreCapCylinderRoundtrip.Incoming.signedToCylinder_ordered
    x d n hn S hS hAb anchor B D26 ((EC).symm s)
  have hCore := (congrArg incZ hLift).trans hSigned
  have hRead := congrArg
    (fun a => tangent x d S hS hAb anchor SphereTimeModel Z zcv a p v) hCore
  have hPoint := P043PartialCopyReadbacks.pairedCore_tangent x d S hS hAb anchor
    (𝓡 4) SphereTimeModel C cv Z zcv F (incN ((EC).symm s)) fZ fN
    (incoming_f_smooth x d n S hn anchor B)
    (P043CoreCapCylinderSupport.Incoming.cylinder_f_support x d n S hn anchor B)
    (P043CoreCapCylinderSupport.Incoming.cap_f_support x d n S hn anchor B)
    (P043CoreCapCylinderIncoming.match_source x d n S hn anchor B) p v
  have h := hRead.trans hPoint
  exact h

theorem toCylinder_field (s : QC) (p : IncomingCylinder) (v : Fin 1→Model 3×ℝ) : letI := CS;
    tangent x d S hS hAb anchor SphereTimeModel Z zcv (incZ ((EZ).symm (TZ s))) p v=
      fZ p • s.val () (L (F p))
        (fun a=>mfderiv (𝓡 4) (𝓡 4) L (F p)
          (mfderiv SphereTimeModel (𝓡 4) F p (v a))) := by
  letI := CS
  have hTangent := toCylinder_tangent x d n hn S hS hAb anchor B D26 dc mc dz mz s p v
  have hField := capLift_tangent x d n hn S hS hAb anchor B D26 dc mc s (F p)
    (fun a=>mfderiv SphereTimeModel (𝓡 4) F p (v a))
  exact hTangent.trans (congrArg (fun a => fZ p • a) hField)

theorem toCap_zero (s : QZ) (z : E4) (hf : letI := CS; fN ((L).symm z)=0) :
    (TC s).val () z=(0 : NativeOrdered 4 1 (InitialFibre x d S hS hAb anchor)) := by
  letI := CS
  apply ContinuousMultilinearMap.ext
  intro v
  change (TC s).val () z v = (0 : InitialFibre x d S hS hAb anchor)
  have hField := toCap_field x d n hn S hS hAb anchor B D26 dc mc dz mz s z v
  let T : InitialFibre x d S hS hAb anchor :=
    tangent x d S hS hAb anchor SphereTimeModel Z zcv (incZ ((EZ).symm s))
      ((F).symm ((L).symm z))
      (fun a=>mfderiv (𝓡 4) SphereTimeModel (F).symm ((L).symm z)
        (mfderiv (𝓡 4) (𝓡 4) (L).symm z (v a)))
  have hZero : fN ((L).symm z) • T = (0 : InitialFibre x d S hS hAb anchor) :=
    (congrArg (fun c : ℝ => c • T) hf).trans (zero_smul ℝ T)
  exact hField.trans hZero

#print axioms toCap_field
#print axioms toCylinder_tangent
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043CoreCapCylinderIncomingFieldRead

end
end SourceAssemblyPart5

/-! Original helper P043CoreCapCylinderTransitionBand; exact post-import bytes follow. -/
section SourceAssemblyPart6

/-! Both actual cap cutoffs have the same g readback through the genuine
short-tail posting. Nonzero f and g therefore select the original band. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 240000
open Set Function Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043CoreCapCylinderTransitionBand
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open SourceCapFilledChartedSpace
open Geometry.GG41Original Geometry.GG41Product P043RotationPhysicalCutoff
open P037IncomingAuxiliary P037IncomingGeometry P037IncomingShort P037ActualNative
open GG40OutgoingAuxiliary Geometry.GG40OutgoingAuxiliary
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hn : 0<n) (anchor : Circle)
  (B : GG41OriginalSelection x d n S hn anchor)

namespace Incoming
local notation "CS" => P037IncomingShort.chartedSpace x d B.gamma B.gamma_pos B.gamma_lt_width.le
local notation "F" => P043RotationIncomingCylinderPosting.toCap x d n S hn anchor B
local notation "fN" => P043RotationIncomingCapCutoff.f x d n S hn anchor B
local notation "gN" => P043RotationIncomingCapCutoff.g x d n S hn anchor B
local notation "fZ" => fIncoming x d n S hn anchor B
local notation "gZ" => gIncoming x d n S hn anchor B

theorem g_match (p : IncomingCylinder) (hp : p.2<2+B.gamma) : letI := CS;
    gZ p=gN (F p) := by
  letI := CS
  rw [P043RotationIncomingCylinderPosting.toCap_value x d n S hn anchor B p hp,
    P043RotationIncomingCapCutoff.g_tail]
  congr 1
  refine Prod.ext (by rfl) ?_
  change p.2=2-(2-p.2)
  ring

theorem g_match_target (p : ActualIncomingNativeCap x d) (hp : letI := CS;p∈(F).target) :
    letI := CS; gN p=gZ ((F).symm p) := by
  letI := CS
  have hs : ((F).symm p).2<2+B.gamma := by
    simpa only [PartialDiffeomorph.symm_toPartialEquiv (F),
      P043RotationIncomingCylinderPosting.toCap_source,mem_setOf_eq] using (F).map_target hp
  have h := g_match x d n S hn anchor B ((F).symm p) hs
  have hright : (F).toPartialEquiv ((F).symm.toPartialEquiv p) = p := by
    simpa only [PartialDiffeomorph.symm_toPartialEquiv (F)] using (F).right_inv hp
  rw [hright] at h
  exact h.symm

theorem cap_band (p : ActualIncomingNativeCap x d) (hf : fN p≠0) (hg : gN p≠0) :
    letI := CS;
    p∈(F).target ∧ ((F).symm p).2∈Ioo (2+B.gamma/3) (2+2*B.gamma/3) := by
  letI := CS
  have hp : p∈(F).target := P043CoreCapCylinderSupport.Incoming.cap_f_support
    x d n S hn anchor B (subset_tsupport fN hf)
  have hs : ((F).symm p).2<2+B.gamma := by
    simpa only [PartialDiffeomorph.symm_toPartialEquiv (F),
      P043RotationIncomingCylinderPosting.toCap_source,mem_setOf_eq] using (F).map_target hp
  have he := P043CoreCapCylinderSupport.Incoming.f_match x d n S hn anchor B ((F).symm p) hs
  have hright : (F).toPartialEquiv ((F).symm.toPartialEquiv p) = p := by
    simpa only [PartialDiffeomorph.symm_toPartialEquiv (F)] using (F).right_inv hp
  rw [hright] at he
  refine ⟨hp,P043RotationCylinderTransitionBand.incoming x d n S hn anchor B ((F).symm p) ?_ ?_⟩
  · rwa [he]
  · rwa [←g_match_target x d n S hn anchor B p hp]
end Incoming

namespace Outgoing
variable (hS : S.GeometryConditions)
local instance : ChartedSpace (EuclideanHalfSpace 4) (CapFilledCarrier x d n) :=
  capFilledChartedSpace x d n (NeZero.pos n)
local instance : ChartedSpace BoundaryCoord (OutgoingBoundary x d n) :=
  outgoingBoundaryChartedSpace x d n (NeZero.pos n)
local notation "CS" => P037OutgoingAtlas.chartedSpace x d n hn S anchor B
local notation "F" => P043RotationOutgoingCylinderPosting.toCap x d n hn S anchor B hS
local notation "fN" => P043RotationOutgoingCapCutoff.f x d n S hn anchor B hS
local notation "gN" => P043RotationOutgoingCapCutoff.g x d n S hn anchor B hS
local notation "fZ" => fOutgoing x d n S hn anchor B
local notation "gZ" => gOutgoing x d n S hn anchor B

theorem g_match (p : OutgoingCylinder x d n) (hp : p.2<2+B.gamma) : letI := CS;
    gZ p=gN (F p) := by
  letI := CS
  rw [P043RotationOutgoingCylinderPosting.toCap_value x d n hn S anchor B hS p hp,
    P043RotationOutgoingCapCutoff.g_tail]
  congr 1
  refine Prod.ext (by rfl) ?_
  change p.2=2-(2-p.2)
  ring

theorem g_match_target (p : ActualOutgoingAuxiliaryNativeCap x d n hn)
    (hp : letI := CS;p∈(F).target) : letI := CS;gN p=gZ ((F).symm p) := by
  letI := CS
  have hs : ((F).symm p).2<2+B.gamma := by
    simpa only [PartialDiffeomorph.symm_toPartialEquiv (F),
      P043RotationOutgoingCylinderPosting.toCap_source,mem_setOf_eq] using (F).map_target hp
  have h := g_match x d n S hn anchor B hS ((F).symm p) hs
  have hright : (F).toPartialEquiv ((F).symm.toPartialEquiv p) = p := by
    simpa only [PartialDiffeomorph.symm_toPartialEquiv (F)] using (F).right_inv hp
  rw [hright] at h
  exact h.symm

theorem cap_band (p : ActualOutgoingAuxiliaryNativeCap x d n hn) (hf : fN p≠0) (hg : gN p≠0) :
    letI := CS;
    p∈(F).target ∧ ((F).symm p).2∈Ioo (2+B.gamma/3) (2+2*B.gamma/3) := by
  letI := CS
  have hp : p∈(F).target := P043CoreCapCylinderSupport.Outgoing.cap_f_support
    x d n S hn anchor B hS (subset_tsupport fN hf)
  have hs : ((F).symm p).2<2+B.gamma := by
    simpa only [PartialDiffeomorph.symm_toPartialEquiv (F),
      P043RotationOutgoingCylinderPosting.toCap_source,mem_setOf_eq] using (F).map_target hp
  have he := P043CoreCapCylinderSupport.Outgoing.f_match x d n S hn anchor B hS ((F).symm p) hs
  have hright : (F).toPartialEquiv ((F).symm.toPartialEquiv p) = p := by
    simpa only [PartialDiffeomorph.symm_toPartialEquiv (F)] using (F).right_inv hp
  rw [hright] at he
  refine ⟨hp,P043RotationCylinderTransitionBand.outgoing x d n S hn anchor B ((F).symm p) ?_ ?_⟩
  · rwa [he]
  · rwa [←g_match_target x d n S hn anchor B hS p hp]
end Outgoing

#print axioms Incoming.cap_band
#print axioms Outgoing.cap_band
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043CoreCapCylinderTransitionBand

end
end SourceAssemblyPart6

/-! Original helper P043CoreIncomingBandCoordinates; exact post-import bytes follow. -/
section SourceAssemblyPart7

/-! The full short-tail copy and the preserved original band coordinate
agree on their genuine common domain, including the branched axis. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 240000
set_option maxRecDepth 8192
open Set Function Filter Topology Manifold
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043CoreIncomingBandCoordinates
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261109.SourceActualCapSphereRegularity (SphereTimeModel)
open Geometry.GG41Original Geometry.GG41Product
open P037BandMaps P037BandPoints P037IncomingAuxiliary P037IncomingGeometry
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hn : 0<n) (anchor : Circle)
  (B : GG41OriginalSelection x d n S hn anchor)
local notation "CS" => P037IncomingShort.chartedSpace x d B.gamma B.gamma_pos B.gamma_lt_width.le
local notation "F" => P043RotationIncomingCylinderPosting.toCap x d n S hn anchor B
local notation "L" => P043OriginalIncomingBandParameter.coordinate x d n S hn anchor B
local notation "R" => radialDiffeomorph x d B.gamma B.gamma_pos B.gamma_lt_width.le
local notation "F0" => incomingCapCylinder x d n hn S anchor B

theorem toCap_band (q : UnitS3×BandOffset B.gamma) : letI := CS;
    F (q.1,2+q.2.val)=incomingCapPoint x d n hn S anchor B q := by
  letI := CS
  have hq : 2+q.2.val<2+B.gamma := by
    have h := (BandOffset_bounds B.gamma B.gamma_pos q.2).2
    linarith only [h]
  rw [P043RotationIncomingCylinderPosting.toCap_value x d n S hn anchor B _ hq]
  apply congrArg (tailPoint x d)
  refine Prod.ext (by rfl) ?_
  apply Subtype.ext
  change 2-(2+q.2.val)= -q.2.val
  ring

theorem toCap_eq_old (p : UnitS3×ℝ) (hp : letI := CS;p∈(L).source) :
    letI := CS;F p=(F0).symm p := by
  letI := CS
  have hb := hp
  rw [P043OriginalIncomingBandParameter.coordinate_source] at hb
  let q : UnitS3×BandOffset B.gamma := (p.1,⟨p.2-2,by
    change B.gamma/3<p.2-2 ∧ p.2-2<2*B.gamma/3
    constructor <;> linarith [hb.1,hb.2]⟩)
  have he : (q.1,2+q.2.val)=p := by
    refine Prod.ext (by rfl) ?_
    change 2+(p.2-2)=p.2
    ring
  have hc : incomingCapPoint x d n hn S anchor B q∈(F0).source := by
    rw [incomingCapCylinder_source]
    exact ⟨q,rfl⟩
  rw [←he,toCap_band]
  have hi := (F0).left_inv hc
  rw [incomingCapCylinder_value] at hi
  exact hi.symm

theorem toCap_coordinate (p : UnitS3×ℝ) (hp : letI := CS;p∈(L).source) :
    letI := CS;F p=(R).symm (L p) := by
  letI := CS
  rw [toCap_eq_old x d n S hn anchor B p hp]
  change (F0).symm p=(R).symm (R ((F0).symm p))
  exact ((R).symm_apply_apply _).symm

theorem coordinate_toCap_mem (p : UnitS3×ℝ) (hp : letI := CS;p∈(L).source) :
    letI := CS;p∈(F).source := by
  letI := CS
  rw [P043RotationIncomingCylinderPosting.toCap_source]
  have hb := hp
  rw [P043OriginalIncomingBandParameter.coordinate_source] at hb
  have hg : 0<B.gamma := B.gamma_pos
  change p.2<2+B.gamma
  linarith [hb.2]

theorem coordinate_forward (p : UnitS3×ℝ) (hp : letI := CS;p∈(L).source) :
    letI := CS;R (F p)=L p := by
  letI := CS
  rw [toCap_coordinate x d n S hn anchor B p hp,Diffeomorph.apply_symm_apply]

theorem forward_derivative (p : UnitS3×ℝ) (hp : letI := CS;p∈(L).source)
    (v : Model 3×ℝ) : letI := CS;
    mfderiv (𝓡 4) (𝓡 4) R (F p) (mfderiv SphereTimeModel (𝓡 4) F p v)=
      mfderiv SphereTimeModel (𝓡 4) L p v := by
  letI := CS
  have he : (R ∘ F)=ᶠ[𝓝 p] L := by
    filter_upwards [(L).open_source.mem_nhds hp] with y hy
    exact coordinate_forward x d n S hn anchor B y hy
  have hd := he.mfderiv_eq (I:=SphereTimeModel) (I':=𝓡 4)
  have hc := mfderiv_comp p ((R).contMDiff.mdifferentiable (by simp) (F p))
    ((F).mdifferentiableAt (by simp) (coordinate_toCap_mem x d n S hn anchor B p hp))
  exact congrArg (fun T : (Model 3×ℝ)→L[ℝ]E4=>T v) (hc.symm.trans hd)

theorem inverse_coordinate (z : E4) (hz : letI := CS;z∈(L).target) :
    letI := CS;(F).symm ((R).symm z)=(L).symm z := by
  letI := CS
  have hp := (L).map_target hz
  have hmem := coordinate_toCap_mem x d n S hn anchor B ((L).symm z) hp
  have he := (toCap_coordinate x d n S hn anchor B ((L).symm z) hp).trans
    (congrArg (fun y : E4=>(R).symm y) ((L).right_inv hz))
  exact (congrArg (fun y : ActualIncomingNativeCap x d=>(F).symm y) he).symm.trans
    ((F).left_inv hmem)

theorem inverse_coordinate_mem (z : E4) (hz : letI := CS;z∈(L).target) :
    letI := CS;(R).symm z∈(F).target := by
  letI := CS
  have hp := (L).map_target hz
  have hmem := coordinate_toCap_mem x d n S hn anchor B ((L).symm z) hp
  have he := (toCap_coordinate x d n S hn anchor B ((L).symm z) hp).trans
    (congrArg (fun y : E4=>(R).symm y) ((L).right_inv hz))
  exact (congrArg (fun y : ActualIncomingNativeCap x d=>y∈(F).target) he).mp
    ((F).map_source hmem)

theorem inverse_derivative (z : E4) (hz : letI := CS;z∈(L).target) (v : E4) : letI := CS;
    mfderiv (𝓡 4) SphereTimeModel (F).symm ((R).symm z)
      (mfderiv (𝓡 4) (𝓡 4) (R).symm z v)=mfderiv (𝓡 4) SphereTimeModel (L).symm z v := by
  letI := CS
  have he : ((F).symm ∘ (R).symm)=ᶠ[𝓝 z] (L).symm := by
    filter_upwards [(L).open_target.mem_nhds hz] with y hy
    exact inverse_coordinate x d n S hn anchor B y hy
  have hd := he.mfderiv_eq (I:=𝓡 4) (I':=SphereTimeModel)
  have hc := mfderiv_comp z
    ((F).symm.mdifferentiableAt (by simp) (inverse_coordinate_mem x d n S hn anchor B z hz))
    ((R).symm.contMDiff.mdifferentiable (by simp) z)
  exact congrArg (fun T : E4→L[ℝ](Model 3×ℝ)=>T v) (hc.symm.trans hd)

#print axioms toCap_coordinate
#print axioms forward_derivative
#print axioms inverse_coordinate
#print axioms inverse_derivative
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043CoreIncomingBandCoordinates

end
end SourceAssemblyPart7

/-! Original helper P043CoreOpenExtension; exact post-import bytes follow. -/
section SourceAssemblyPart8

/-! Zero extension of an actual compactly supported core through an open
posting with full source. Smoothness uses the actual input compact support. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 300000
set_option maxRecDepth 8192
open Set Function Filter Bundle Manifold
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043CoreOpenExtension
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open P037OriginalFlat P037NativeAtlas P043RotationNativeCoordinates NativeInvariantSmoothing
universe u v w r w' r'
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) {n : ℕ} [NeZero n]
  (S : ASDSetup.Raw.{u} d.disk n x.omega)
  (hS : S.GeometryConditions) (hAb : AbelianBoundary S) (anchor : Circle)
  {M N : Type v} [TopologicalSpace M] [T2Space M] [TopologicalSpace N] [T2Space N]
  {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type r} [TopologicalSpace H] [ChartedSpace H M]
  {E' : Type w'} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type r'} [TopologicalSpace H'] [ChartedSpace H' N]
  (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ E' H')
  {m : ℕ} {ι κ : Type v}
  (C : ι→PartialDiffeomorph I 𝓘(ℝ,NativeE m) M (NativeE m) ∞)
  (covers : ∀p : M,∃i,p∈(C i).source)
  (D : κ→PartialDiffeomorph J 𝓘(ℝ,NativeE m) N (NativeE m) ∞)
  (newcovers : ∀p : N,∃i,p∈(D i).source)
  (F : PartialDiffeomorph J I N M ∞) (htarget : F.target=univ)
  {q : ℕ} (s : OrderedCore x d S hS hAb anchor I C covers q)
local notation "V" => InitialFibre x d S hS hAb anchor
local instance : NormedAddCommGroup V := P043InitialFibreInstances.normed x d S hS hAb anchor
local instance : InnerProductSpace ℝ V := P043InitialFibreInstances.inner x d S hS hAb anchor

def indicator (p : N) : ℝ := by
  classical
  exact if p∈F.source then 1 else 0

def family := P043RotationPartialCopy.family x d S hS hAb anchor I J C covers D F s
  (indicator I J F)

def support (K : Set M) : Set N := F.symm '' K

include htarget in
theorem support_compact (K : Set M) (hK : IsCompact K) : IsCompact (support I J F K) := by
  apply hK.image_of_continuousOn
  exact F.symm.toOpenPartialHomeomorph.continuousOn.mono (by
    change K ⊆ F.target
    rw [htarget]
    exact subset_univ K)

include htarget in
theorem support_subset (K : Set M) : support I J F K⊆F.source := by
  rintro _ ⟨p,hp,rfl⟩
  exact F.symm.map_source (by
    change p∈F.target
    rw [htarget]
    exact mem_univ p)

variable (K : Set M) (hK : IsCompact K)
  (hzero : ∀i z,z∈(C i).target→(C i).symm z∉K→s.val i z=0)

include hzero in
theorem family_zero (j : κ) (z : NativeE m)
    (hp : (D j).symm z∉support I J F K) :
    family x d S hS hAb anchor I J C covers D F s j z=0 := by
  classical
  by_cases hz : z∈(D j).target
  · rw [family,P043RotationPartialCopy.family_read _ _ _ _ _ _ _ _ _ _ _ _ _ _ j z hz]
    by_cases hu : (D j).symm z∈F.source
    · have hnK : F ((D j).symm z)∉K := by
        intro hk
        exact hp ⟨_,hk,F.left_inv hu⟩
      have ht := P043RotationPartialCopy.tangent_zero_outside x d S hS hAb anchor I C covers
        s K hzero (F ((D j).symm z)) hnK
      apply ContinuousMultilinearMap.ext
      intro v
      change indicator I J F ((D j).symm z) •
        tangent x d S hS hAb anchor I C covers s (F ((D j).symm z))
          (fun a=>mfderiv J I F ((D j).symm z)
            (mfderiv 𝓘(ℝ,NativeE m) J (D j).symm z (v a)))=0
      rw [ht]
      exact smul_zero _
    · apply ContinuousMultilinearMap.ext
      intro v
      change indicator I J F ((D j).symm z) • _=(0 : V)
      rw [indicator,if_neg hu]
      exact zero_smul ℝ _
  · simp only [family,P043RotationPartialCopy.family,if_neg hz]

include htarget hK hzero in
theorem family_smooth (j : κ) :
    ContDiffOn ℝ ∞ (family x d S hS hAb anchor I J C covers D F s j) (D j).target := by
  intro z hz
  by_cases hp : (D j).symm z∈F.source
  · obtain ⟨i,hi⟩ := covers (F ((D j).symm z))
    let R := P043RotationPartialCopy.chartMap I J C D F i j
    have hr : z∈R.source := ⟨hz,hp,hi⟩
    have hR : ContDiffOn ℝ ∞ R R.source := R.contMDiffOn_toFun.contDiffOn
    have hD : ContDiffOn ℝ ∞ (fderiv ℝ R) R.source := by
      intro y hy
      exact ((hR.contDiffAt (R.open_source.mem_nhds hy)).fderiv_right (by simp)).contDiffWithinAt
    have hfield : ContDiffOn ℝ ∞ (s.val i∘R) R.source :=
      (NativeCompactCore.core_smooth s i).comp hR (fun y hy=>(C i).map_source hy.2.2)
    have hh := orderedPullback_smooth m q V R.source (s.val i∘R) (fderiv ℝ R) hfield hD
    have he : family x d S hS hAb anchor I J C covers D F s j=ᶠ[𝓝 z]
        (fun y=>(s.val i (R y)).compContinuousLinearMap (fun _=>fderiv ℝ R y)) := by
      filter_upwards [R.open_source.mem_nhds hr] with y hy
      rw [family,P043RotationPartialCopy.family_read _ _ _ _ _ _ _ _ _ _ _ _ _ _ j y hy.1]
      apply ContinuousMultilinearMap.ext
      intro v
      rw [P043RotationPartialCopy.localField_chart x d S hS hAb anchor I J C covers D F s
        (indicator I J F) i j y hy v]
      have hsource : (D j).symm y∈F.source := hy.2.1
      have hind : indicator I J F ((D j).symm y)=(1 : ℝ) := by
        classical
        change (if (D j).symm y∈F.source then (1 : ℝ) else 0)=1
        exact if_pos hsource
      exact (congrArg (fun c : ℝ =>
        c • (s.val i (R y)) (fun a=>fderiv ℝ R y (v a))) hind).trans
        (one_smul ℝ _)
    exact ((hh.contDiffAt (R.open_source.mem_nhds hr)).congr_of_eventuallyEq he).contDiffWithinAt
  · have hk : (D j).symm z∉support I J F K :=
      fun h=>hp (support_subset I J F htarget K h)
    have hclosed := (support_compact I J F htarget K hK).isClosed
    have hcont := (D j).symm.toOpenPartialHomeomorph.continuousOn.continuousAt
      ((D j).open_target.mem_nhds hz)
    have hn := hcont.preimage_mem_nhds (hclosed.isOpen_compl.mem_nhds hk)
    have he : family x d S hS hAb anchor I J C covers D F s j=ᶠ[𝓝 z] (fun _=>0) := by
      filter_upwards [hn] with y hy
      exact family_zero x d S hS hAb anchor I J C covers D F s K hzero j y hy
    exact (contDiffAt_const.congr_of_eventuallyEq he).contDiffWithinAt

def core : OrderedCore x d S hS hAb anchor J D newcovers q := by
  let K := (NativeCompactCore.core_compactlySupported s).choose
  have hK := (NativeCompactCore.core_compactlySupported s).choose_spec.1
  have hzero := (NativeCompactCore.core_compactlySupported s).choose_spec.2
  exact ofCovariant x d S hS hAb anchor J D newcovers
    (family x d S hS hAb anchor I J C covers D F s)
    (family_smooth x d S hS hAb anchor I J C covers D F htarget s K hK hzero)
    (P043RotationPartialCopy.family_covariant x d S hS hAb anchor I J C covers D F s
      (indicator I J F)) (support I J F K) (support_compact I J F htarget K hK)
    (fun j z _ hp=>family_zero x d S hS hAb anchor I J C covers D F s K hzero j z hp)
    (fun _ _ hz=>if_neg hz)

theorem core_read (j : κ) (z : NativeE m) :
    (core x d S hS hAb anchor I J C covers D newcovers F htarget s).val j z=
      family x d S hS hAb anchor I J C covers D F s j z := rfl


def linear : OrderedCore x d S hS hAb anchor I C covers q→ₗ[ℝ]
    OrderedCore x d S hS hAb anchor J D newcovers q where
  toFun s := core x d S hS hAb anchor I J C covers D newcovers F htarget s
  map_add' s t := by
    apply Subtype.ext
    funext j z
    apply ContinuousMultilinearMap.ext
    intro v
    classical
    by_cases hz : z∈(D j).target
    · simp only [core_read,NativeCompactCore.add_apply,family,P043RotationPartialCopy.family,if_pos hz,
        P043RotationPartialCopy.localField,P043RotationPartialCopy.pointTensor,tangent,
        ContinuousMultilinearMap.smul_apply,ContinuousMultilinearMap.compContinuousLinearMap_apply,
        NativeCompactCore.add_apply,ContinuousMultilinearMap.add_apply,smul_add]
      let p := F ((D j).symm z)
      let i : ι := (covers p).choose
      let slots : Fin q→NativeE m := fun a=>
        mfderiv I 𝓘(ℝ,NativeE m) (C i) p
          (mfderiv J I F ((D j).symm z)
            (mfderiv 𝓘(ℝ,NativeE m) J (D j).symm z (v a)))
      change indicator I J F ((D j).symm z) •
          ((s.val i (C i p)) slots+(t.val i (C i p)) slots)=
        indicator I J F ((D j).symm z) • (s.val i (C i p)) slots+
          indicator I J F ((D j).symm z) • (t.val i (C i p)) slots
      exact smul_add _ _ _
    · simp only [core_read,NativeCompactCore.add_apply,family,P043RotationPartialCopy.family,if_neg hz,
        ContinuousMultilinearMap.zero_apply,add_zero]
  map_smul' c s := by
    apply Subtype.ext
    funext j z
    apply ContinuousMultilinearMap.ext
    intro v
    classical
    by_cases hz : z∈(D j).target
    · simp only [core_read,NativeCompactCore.smul_apply,family,P043RotationPartialCopy.family,if_pos hz,
        P043RotationPartialCopy.localField,P043RotationPartialCopy.pointTensor,tangent,
        ContinuousMultilinearMap.smul_apply,ContinuousMultilinearMap.compContinuousLinearMap_apply,
        NativeCompactCore.smul_apply,RingHom.id_apply]
      let p := F ((D j).symm z)
      let i : ι := (covers p).choose
      let slots : Fin q→NativeE m := fun a=>
        mfderiv I 𝓘(ℝ,NativeE m) (C i) p
          (mfderiv J I F ((D j).symm z)
            (mfderiv 𝓘(ℝ,NativeE m) J (D j).symm z (v a)))
      change indicator I J F ((D j).symm z) •
          (c • (s.val i (C i p)) slots)=
        c • (indicator I J F ((D j).symm z) • (s.val i (C i p)) slots)
      exact smul_comm _ _ _
    · simp only [core_read,NativeCompactCore.smul_apply,family,P043RotationPartialCopy.family,if_neg hz,
        ContinuousMultilinearMap.zero_apply,smul_zero,RingHom.id_apply]

#print axioms core
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043CoreOpenExtension

end
end SourceAssemblyPart8

/-! Original helper P043CoreOpenExtensionRead; exact post-import bytes follow. -/
section SourceAssemblyPart9

/-! Exact tangent readback of the compact-core open extension. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 300000
set_option maxRecDepth 8192
open Set Function Filter Bundle Manifold
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043CoreOpenExtension
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open P037OriginalFlat P037NativeAtlas P043RotationNativeCoordinates NativeInvariantSmoothing
universe u v w r w' r'
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) {n : ℕ} [NeZero n]
  (S : ASDSetup.Raw.{u} d.disk n x.omega)
  (hS : S.GeometryConditions) (hAb : AbelianBoundary S) (anchor : Circle)
  {M N : Type v} [TopologicalSpace M] [T2Space M] [TopologicalSpace N] [T2Space N]
  {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type r} [TopologicalSpace H] [ChartedSpace H M]
  {E' : Type w'} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type r'} [TopologicalSpace H'] [ChartedSpace H' N]
  (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ E' H')
  {m : ℕ} {ι κ : Type v}
  (C : ι→PartialDiffeomorph I 𝓘(ℝ,NativeE m) M (NativeE m) ∞)
  (covers : ∀p : M,∃i,p∈(C i).source)
  (D : κ→PartialDiffeomorph J 𝓘(ℝ,NativeE m) N (NativeE m) ∞)
  (newcovers : ∀p : N,∃i,p∈(D i).source)
  (F : PartialDiffeomorph J I N M ∞) (htarget : F.target=univ)
  {q : ℕ} (s : OrderedCore x d S hS hAb anchor I C covers q)
local notation "V" => InitialFibre x d S hS hAb anchor
local instance : NormedAddCommGroup V := P043InitialFibreInstances.normed x d S hS hAb anchor
local instance : InnerProductSpace ℝ V := P043InitialFibreInstances.inner x d S hS hAb anchor


theorem tangent_read_all (p : N) (v : Fin q→E') :
    tangent x d S hS hAb anchor J D newcovers
      (core x d S hS hAb anchor I J C covers D newcovers F htarget s) p v=
      indicator I J F p • tangent x d S hS hAb anchor I C covers s (F p)
        (fun k=>mfderiv J I F p (v k)) := by
  obtain ⟨j,hj⟩ := newcovers p
  rw [tangent_at_chart x d S hS hAb anchor J D newcovers _ j p hj v,
    core_read,family,
    P043RotationPartialCopy.family_read x d S hS hAb anchor I J C covers D F s
      (indicator I J F) j (D j p) ((D j).map_source hj)]
  change indicator I J F ((D j).symm (D j p)) •
    tangent x d S hS hAb anchor I C covers s (F ((D j).symm (D j p)))
      (fun k=>mfderiv J I F ((D j).symm (D j p))
        (mfderiv 𝓘(ℝ,NativeE m) J (D j).symm (D j p)
          (mfderiv J 𝓘(ℝ,NativeE m) (D j) p (v k))))=_
  have hp : (D j).symm (D j p)=p := (D j).left_inv hj
  have hv : (fun k=>mfderiv 𝓘(ℝ,NativeE m) J (D j).symm (D j p)
      (mfderiv J 𝓘(ℝ,NativeE m) (D j) p (v k)))=v := by
    funext k
    exact P037MetricGluing.partial_right_tangent 𝓘(ℝ,NativeE m) J (D j).symm p hj (v k)
  exact (congrArg (fun y : N=>indicator I J F y •
    tangent x d S hS hAb anchor I C covers s (F y)
      (fun k=>mfderiv J I F y
        (mfderiv 𝓘(ℝ,NativeE m) J (D j).symm (D j p)
          (mfderiv J 𝓘(ℝ,NativeE m) (D j) p (v k))))) hp).trans
    (congrArg (fun u : Fin q→E'=>indicator I J F p •
      tangent x d S hS hAb anchor I C covers s (F p)
        (fun k=>mfderiv J I F p (u k))) hv)

theorem tangent_read (p : N) (hp : p∈F.source) (v : Fin q→E') :
    tangent x d S hS hAb anchor J D newcovers
      (core x d S hS hAb anchor I J C covers D newcovers F htarget s) p v=
      tangent x d S hS hAb anchor I C covers s (F p)
        (fun k=>mfderiv J I F p (v k)) := by
  rw [tangent_read_all x d S hS hAb anchor I J C covers D newcovers F htarget s p v,
    indicator,if_pos hp,one_smul]

theorem tangent_zero (p : N) (hp : p∉F.source) (v : Fin q→E') :
    tangent x d S hS hAb anchor J D newcovers
      (core x d S hS hAb anchor I J C covers D newcovers F htarget s) p v=0 := by
  rw [tangent_read_all x d S hS hAb anchor I J C covers D newcovers F htarget s p v,
    indicator,if_neg hp,zero_smul]

theorem tangent_posting_read (p : M) (v : Fin q→E) :
    tangent x d S hS hAb anchor J D newcovers
      (core x d S hS hAb anchor I J C covers D newcovers F htarget s) (F.symm p)
      (fun k=>mfderiv I J F.symm p (v k))=
      tangent x d S hS hAb anchor I C covers s p v := by
  have hp : p∈F.target := by rw [htarget]; exact mem_univ p
  have h := tangent_read x d S hS hAb anchor I J C covers D newcovers F htarget s
    (F.symm p) (F.map_target hp) (fun k=>mfderiv I J F.symm p (v k))
  have hv : (fun k=>mfderiv J I F (F.symm p) (mfderiv I J F.symm p (v k)))=v := by
    funext k
    exact P037MetricGluing.partial_right_tangent J I F p hp (v k)
  exact h.trans ((congrArg (fun y : M=>tangent x d S hS hAb anchor I C covers s y
    (fun k=>mfderiv J I F (F.symm p) (mfderiv I J F.symm p (v k))))
      (F.right_inv hp)).trans
    (congrArg (fun u : Fin q→E=>tangent x d S hS hAb anchor I C covers s p u) hv))

#print axioms tangent_read
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043CoreOpenExtension

end
end SourceAssemblyPart9

/-! Original helper P043CoreOpenExtensionSigned; exact post-import bytes follow. -/
section SourceAssemblyPart10

/-! The original signed finite law survives compact-core zero extension
through an equivariant open posting. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 280000
set_option synthInstance.maxHeartbeats 300000
set_option maxRecDepth 8192
open Set Function Filter Bundle Manifold
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043CoreOpenExtension
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open P037OriginalFlat P037NativeAtlas P043RotationNativeCoordinates NativeInvariantSmoothing
universe u v w r w' r'
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) {n : ℕ} [NeZero n]
  (S : ASDSetup.Raw.{u} d.disk n x.omega)
  (hS : S.GeometryConditions) (hAb : AbelianBoundary S) (anchor : Circle)
  (D26 : GG26Data x d S hS hAb anchor)
  {M N : Type v} [TopologicalSpace M] [T2Space M] [TopologicalSpace N] [T2Space N]
  {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type r} [TopologicalSpace H] [ChartedSpace H M]
  {E' : Type w'} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type r'} [TopologicalSpace H'] [ChartedSpace H' N]
  (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ E' H')
  {m : ℕ} {ι κ : Type v}
  (C : ι→PartialDiffeomorph I 𝓘(ℝ,NativeE m) M (NativeE m) ∞)
  (covers : ∀p : M,∃i,p∈(C i).source)
  (D : κ→PartialDiffeomorph J 𝓘(ℝ,NativeE m) N (NativeE m) ∞)
  (newcovers : ∀p : N,∃i,p∈(D i).source)
  (F : PartialDiffeomorph J I N M ∞) (htarget : F.target=univ)
  (base : ZMod n→Diffeomorph I I M M ∞)
  (newbase : ZMod n→Diffeomorph J J N N ∞)
  (hsource : ∀k p,newbase k p∈F.source↔p∈F.source)
  (hF : ∀k p,p∈F.source→F (newbase k p)=base k (F p))
  {q : ℕ} (s : OrderedCore x d S hS hAb anchor I C covers q)
  (hs : OrderedSigned x d S hS hAb anchor D26 I C covers base s)
local notation "V" => InitialFibre x d S hS hAb anchor
local instance : NormedAddCommGroup V := P043InitialFibreInstances.normed x d S hS hAb anchor
local instance : InnerProductSpace ℝ V := P043InitialFibreInstances.inner x d S hS hAb anchor

include hsource hF hs in
theorem family_signed (k : ZMod n) (i j : κ) (z : NativeE m)
    (hz : z∈(globalDeckChange J D newbase k i j).source) (v : Fin q→NativeE m) :
    family x d S hS hAb anchor I J C covers D F s j (globalDeckChange J D newbase k i j z)
      (fun a=>fderiv ℝ (globalDeckChange J D newbase k i j) z (v a))=
    signedTransport x d S hS hAb anchor D26 k
      (family x d S hS hAb anchor I J C covers D F s i z v) := by
  classical
  let G := globalDeckChange J D newbase k i j
  have hp := P043RotationPartialCopy.inverse_deck J D newbase k i j z hz
  have hd := P043RotationPartialCopy.inverse_deck_derivative J D newbase k i j z hz
  have hv : (fun a=>mfderiv 𝓘(ℝ,NativeE m) J (D j).symm (G z) (fderiv ℝ G z (v a)))=
      (fun a=>mfderiv J J (newbase k) ((D i).symm z)
        (mfderiv 𝓘(ℝ,NativeE m) J (D i).symm z (v a))) := by
    funext a
    exact congrArg (fun L=>L (v a)) hd
  have hi : indicator I J F (newbase k ((D i).symm z))=indicator I J F ((D i).symm z) := by
    simp only [indicator,hsource]
  have hzj : G z∈(D j).target := (D j).map_source hz.2
  rw [family,P043RotationPartialCopy.family_read x d S hS hAb anchor I J C covers D F s
    (indicator I J F) j (G z) hzj,
    P043RotationPartialCopy.family_read x d S hS hAb anchor I J C covers D F s
    (indicator I J F) i z hz.1.1]
  change indicator I J F ((D j).symm (G z)) •
    P043RotationPartialCopy.pointTensor x d S hS hAb anchor I J C covers F s ((D j).symm (G z))
      (fun a=>mfderiv 𝓘(ℝ,NativeE m) J (D j).symm (G z) (fderiv ℝ G z (v a)))=_
  rw [hv,hp,hi]
  by_cases hu : (D i).symm z∈F.source
  · rw [P043RotationPartialCopy.pointTensor_signed x d S hS hAb anchor D26 I J C covers F
      base newbase (fun k _ hp=>(hsource k _).mpr hp) hF s hs k ((D i).symm z) hu]
    exact (map_smul (signedTransport x d S hS hAb anchor D26 k) _ _).symm
  · simp only [indicator,if_neg hu,P043RotationPartialCopy.localField,
      ContinuousMultilinearMap.smul_apply,zero_smul,map_zero]

include hsource hF hs in
theorem core_signed : OrderedSigned x d S hS hAb anchor D26 J D newcovers newbase
    (core x d S hS hAb anchor I J C covers D newcovers F htarget s) :=
  family_signed x d S hS hAb anchor D26 I J C covers D F base newbase hsource hF s hs

#print axioms core_signed
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043CoreOpenExtension

end
end SourceAssemblyPart10

/-! Original helper P043CoreOutgoingBandCoordinates; exact post-import bytes follow. -/
section SourceAssemblyPart11

/-! The true full outgoing short-tail posting restricts to the preserved
original band map. Its inverse agrees with the actual normalized cap
parameter, with equality of the differentiated coordinate maps. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 280000
set_option maxRecDepth 8192
open Set Function Filter Topology Manifold
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043CoreOutgoingBandCoordinates
attribute [local instance] KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationOutgoingCapParameter.instTopologicalSpaceActualTwoCapAttachmentCompletion_p043RotationOutgoingCapParameter
open Geometry.GG02.OriginalWeight809 Geometry.GG02.Reentry983 Geometry.GG02.Reentry1002
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open SourceCapFilledChartedSpace
open Geometry.GG41Original Geometry.GG41Product Geometry.GG02 Geometry.GG02.Outgoing809
open GG40OutgoingAuxiliary Geometry.GG40OutgoingAuxiliary
open P037BandMaps P037BandPoints P037Postings P037NativeCapArrows
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hn : 0<n) (hS : S.GeometryConditions)
  (anchor : Circle) (B : GG41OriginalSelection x d n S hn anchor)
local instance : ChartedSpace BoundaryCoord (OutgoingBoundary x d n) :=
  outgoingBoundaryChartedSpace x d n (NeZero.pos n)
local instance : ChartedSpace (EuclideanHalfSpace 4) (CapFilledCarrier x d n) :=
  capFilledChartedSpace x d n (NeZero.pos n)
local notation "CS" => P037OutgoingAtlas.chartedSpace x d n hn S anchor B
local notation "F" => P043RotationOutgoingCylinderPosting.toCap x d n hn S anchor B hS
local notation "F0" => outgoingCapCylinder x d n hn S anchor B hS
local notation "post" => outgoingCapPosting x d n hn S anchor B hS
local notation "Y" => OutgoingBoundary x d n
local notation "J" => OutgoingNativeProductModel

theorem toCap_band (q : Y×BandOffset B.gamma) : letI := CS;
    F (q.1,2+q.2.val)=outgoingCapPoint x d n hn S anchor B q := by
  letI := CS
  have hq : 2+q.2.val<2+B.gamma := by
    have h := (BandOffset_bounds B.gamma B.gamma_pos q.2).2
    linarith only [h]
  rw [P043RotationOutgoingCylinderPosting.toCap_value x d n hn S anchor B hS _ hq]
  apply congrArg (actualGG40SignedTailPosting x d n hn S anchor B)
  refine Prod.ext (by rfl) ?_
  apply Subtype.ext
  change 2-(2+q.2.val)= -q.2.val
  ring

theorem toCap_eq_old (p : Y×ℝ) (hp : letI := CS;p∈(F0).target) :
    letI := CS;F p=(F0).symm p := by
  letI := CS
  have hb := hp
  rw [outgoingCapCylinder_target] at hb
  let q : Y×BandOffset B.gamma := (p.1,⟨p.2-2,by
    change B.gamma/3<p.2-2 ∧ p.2-2<2*B.gamma/3
    constructor <;> linarith [hb.1,hb.2]⟩)
  have he : (q.1,2+q.2.val)=p := by
    refine Prod.ext (by rfl) ?_
    change 2+(p.2-2)=p.2
    ring
  have hc : outgoingCapPoint x d n hn S anchor B q∈(F0).source := by
    rw [outgoingCapCylinder_source]
    exact ⟨q,rfl⟩
  rw [←he,toCap_band]
  have hi := (F0).left_inv hc
  rw [outgoingCapCylinder_value] at hi
  exact hi.symm

variable (c : actual962FullPiece x d n)
local notation "L" => P043OriginalOutgoingBandParameter.coordinate x d n S hn hS anchor B c
local notation "R" => P043RotationOutgoingCapParameter.parameter x d n hn S anchor B hS c
local notation "ip" => outgoingParameter x d n hn S c

theorem coordinate_toCap_mem (p : Y×ℝ) (hp : letI := CS;p∈(L).source) :
    letI := CS;p∈(F).source := by
  letI := CS
  rw [P043RotationOutgoingCylinderPosting.toCap_source]
  have hb : p∈(F0).target := hp.1
  rw [outgoingCapCylinder_target] at hb
  have hg : 0<B.gamma := B.gamma_pos
  change p.2<2+B.gamma
  linarith [hb.2]

theorem toCap_coordinate (p : Y×ℝ) (hp : letI := CS;p∈(L).source) :
    letI := CS;F p=R (L p) := by
  letI := CS
  rw [toCap_eq_old x d n S hn hS anchor B p hp.1,
    P043RotationOutgoingCapParameter.parameter_value]
  change (F0).symm p=post (ip ((ip).symm ((post).symm ((F0).symm p))))
  exact ((congrArg (fun y => post y) ((ip).right_inv hp.2.2)).trans
    ((post).right_inv hp.2.1)).symm

theorem inverse_coordinate (z : E4) (hz : letI := CS;z∈(L).target) :
    letI := CS;(F).symm (R z)=(L).symm z := by
  letI := CS
  have hp := (L).map_target hz
  have hmem := coordinate_toCap_mem x d n S hn hS anchor B c ((L).symm z) hp
  have he := (toCap_coordinate x d n S hn hS anchor B c ((L).symm z) hp).trans
    (congrArg (fun y : E4 => R y) ((L).right_inv hz))
  exact (congrArg (fun y => (F).symm y) he).symm.trans ((F).left_inv hmem)

theorem inverse_coordinate_mem (z : E4) (hz : letI := CS;z∈(L).target) :
    letI := CS;R z∈(F).target := by
  letI := CS
  have hp := (L).map_target hz
  have hmem := coordinate_toCap_mem x d n S hn hS anchor B c ((L).symm z) hp
  have he := (toCap_coordinate x d n S hn hS anchor B c ((L).symm z) hp).trans
    (congrArg (fun y : E4 => R y) ((L).right_inv hz))
  exact (congrArg (fun y => y∈(F).target) he).mp ((F).map_source hmem)

theorem parameter_mem (z : E4) (hz : letI := CS;z∈(L).target) :
    letI := CS;z∈(R).source := by
  letI := CS
  have hd := P043OriginalOutgoingBandParameter.coordinate_domain x d n S hn hS anchor B c
    ((L).symm z) ((L).map_target hz)
  have hd' : z∈(outgoing809NormalizedChart x d n S hn c).domain :=
    (congrArg (fun y : E4 => y∈(outgoing809NormalizedChart x d n S hn c).domain)
      ((L).right_inv hz)).mp hd
  exact P043RotationOutgoingCapParameter.parameter_source x d n hn S anchor B hS c z hd' 

theorem band_target_of_parameter (z : E4)
    (hz : z∈(outgoing809NormalizedChart x d n S hn c).domain)
    (hp : letI := CS;R z∈(F).target)
    (hb : letI := CS;((F).symm (R z)).2∈Ioo (2+B.gamma/3) (2+2*B.gamma/3)) :
    letI := CS;z∈(L).target := by
  letI := CS
  have hz0 : z∈(ip).source := by rwa [outgoingParameter_source]
  have hi : ip z∈(post).source := by rw [outgoingCapPosting_source];exact mem_univ _
  have ho : (F).symm (R z)∈(F0).target := by rwa [outgoingCapCylinder_target]
  have he : (F0).symm ((F).symm (R z))=R z :=
    (toCap_eq_old x d n S hn hS anchor B _ ho).symm.trans ((F).right_inv hp)
  have hv : R z=post (ip z) :=
    P043RotationOutgoingCapParameter.parameter_value x d n hn S anchor B hS c z
  have hpost : (post).symm (R z)=ip z :=
    (congrArg (fun y => (post).symm y) hv).trans ((post).left_inv hi)
  have hpL : (F).symm (R z)∈(L).source := by
    refine ⟨ho,?_,?_⟩
    · exact (congrArg (fun y => y∈(post).target) (he.trans hv).symm).mp
        ((post).map_source hi)
    · exact (congrArg (fun y => y∈(ip).target)
        ((congrArg (fun y => (post).symm y) he).trans hpost).symm).mp
        ((ip).map_source hz0)
  have hread : L ((F).symm (R z))=z := by
    change (ip).symm ((post).symm ((F0).symm ((F).symm (R z))))=z
    exact (congrArg (fun y => (ip).symm y)
      ((congrArg (fun y => (post).symm y) he).trans hpost)).trans ((ip).left_inv hz0)
  exact (congrArg (fun y : E4 => y∈(L).target) hread).mp ((L).map_source hpL)

theorem coordinate_forward (p : Y×ℝ) (hp : letI := CS;p∈(L).source) :
    letI := CS;(R).symm (F p)=L p := by
  letI := CS
  rw [toCap_coordinate x d n S hn hS anchor B c p hp]
  exact (R).left_inv (parameter_mem x d n S hn hS anchor B c _ ((L).map_source hp))

theorem forward_derivative (p : Y×ℝ) (hp : letI := CS;p∈(L).source) (v : BoundaryCoord×ℝ) :
    letI := CS;
    mfderiv (𝓡 4) (𝓡 4) (R).symm (F p) (mfderiv J (𝓡 4) F p v)=mfderiv J (𝓡 4) L p v := by
  letI := CS
  have hR : F p∈(R).target := by
    rw [toCap_coordinate x d n S hn hS anchor B c p hp]
    exact (R).map_source (parameter_mem x d n S hn hS anchor B c _ ((L).map_source hp))
  have he : ((R).symm ∘ F)=ᶠ[𝓝 p] L := by
    filter_upwards [(L).open_source.mem_nhds hp] with y hy
    exact coordinate_forward x d n S hn hS anchor B c y hy
  have hd := he.mfderiv_eq (I:=J) (I':=𝓡 4)
  have hc := mfderiv_comp p ((R).symm.mdifferentiableAt (by simp) hR)
    ((F).mdifferentiableAt (by simp) (coordinate_toCap_mem x d n S hn hS anchor B c p hp))
  exact congrArg (fun T : (BoundaryCoord×ℝ)→L[ℝ]E4 => T v) (hc.symm.trans hd)

theorem toCap_derivative (p : Y×ℝ) (hp : letI := CS;p∈(L).source) (v : BoundaryCoord×ℝ) :
    letI := CS;
    mfderiv (𝓡 4) (𝓡 4) R (L p) (mfderiv J (𝓡 4) L p v)=mfderiv J (𝓡 4) F p v := by
  letI := CS
  have he : (R ∘ L)=ᶠ[𝓝 p] F := by
    filter_upwards [(L).open_source.mem_nhds hp] with y hy
    exact (toCap_coordinate x d n S hn hS anchor B c y hy).symm
  have hd := he.mfderiv_eq (I:=J) (I':=𝓡 4)
  have hc := mfderiv_comp p
    ((R).mdifferentiableAt (by simp) (parameter_mem x d n S hn hS anchor B c _ ((L).map_source hp)))
    ((L).mdifferentiableAt (by simp) hp)
  exact congrArg (fun T : (BoundaryCoord×ℝ)→L[ℝ]E4 => T v) (hc.symm.trans hd)

theorem inverse_derivative (z : E4) (hz : letI := CS;z∈(L).target) (v : E4) : letI := CS;
    mfderiv (𝓡 4) J (F).symm (R z) (mfderiv (𝓡 4) (𝓡 4) R z v)=
      mfderiv (𝓡 4) J (L).symm z v := by
  letI := CS
  have he : ((F).symm ∘ R)=ᶠ[𝓝 z] (L).symm := by
    filter_upwards [(L).open_target.mem_nhds hz] with y hy
    exact inverse_coordinate x d n S hn hS anchor B c y hy
  have hd := he.mfderiv_eq (I:=𝓡 4) (I':=J)
  have hc := mfderiv_comp z
    ((F).symm.mdifferentiableAt (by simp) (inverse_coordinate_mem x d n S hn hS anchor B c z hz))
    ((R).mdifferentiableAt (by simp) (parameter_mem x d n S hn hS anchor B c z hz))
  exact congrArg (fun T : E4→L[ℝ](BoundaryCoord×ℝ) => T v) (hc.symm.trans hd)

#print axioms toCap_coordinate
#print axioms forward_derivative
#print axioms inverse_coordinate
#print axioms inverse_derivative
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043CoreOutgoingBandCoordinates

end
end SourceAssemblyPart11

