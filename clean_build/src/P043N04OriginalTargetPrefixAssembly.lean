import P043RotationNoncap
import P043RotationOrdinarySmooth
import P053N12RawTargetOriginalNativePhysicalAlternating
import P043AlternatingTwoProjection
import P043RotationOriginalSourceBase
import P043N04HodgeAssembly
import P043RotationSelectedTarget
import P043RotationCanonicalFullGlue
import P043RotationSameCutoff
import P043RotationCanonicalTargetLinearity

set_option linter.unusedSectionVars false
set_option maxErrors 1

/-! N04 original physical target assembly. Each complete original helper body
is retained in its own closed section; public namespaces are unchanged. -/

/-! Preserved helper module: P043RotationOriginalAlternation. -/
section P043N04OriginalTargetAssemblyPart1


/-! The actual original alternating core retains every ordered tangent
slot under the genuine retained and ordinary SOURCE copies. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 350000
set_option maxRecDepth 8192
open Set Function Bundle Manifold
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationOriginalAlternation
open Geometry.GG02 Geometry.GG02.NormalizedFamily809 Geometry.GG02.Reentry983
open Geometry.GG02.Reentry984 Geometry.GG06.Rescue809 Geometry.GG02.OriginalFrame809
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects ASDAdjoint ASDGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001 SourceActualCapAttachment
open KnotHolonomy.P002I02 KnotHolonomy.P036OriginalNativePhysicalCore
open P026Ordinary P026NoncapBundle NativeTargetJets
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega)
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
variable (Ra : NativeAlternatingTensorData (originalNativeAtlas S) (OriginalNativeColour S)
    (originalNativeAdjoint S) 2)
  (R2 : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
    (originalNativeAdjoint S) 2)
  (s : OriginalAlternatingCore S Ra)

def trueTwo (i : Index x d n S) (z : E4) : E4 [⋀^Fin 2]→L[ℝ]AdjointModel := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.completion.ambientT2
  rcases i with ⟨p,a⟩ | ⟨q,a⟩
  · let L := retained950NativeGauge (retained984Weight x d n S p a.val)
    exact (s.val (.inl p) (L.symm z)).compContinuousLinearMap L.symm.toContinuousLinearMap
  · let p := ordinaryPoint x d S q a z
    exact (actualOriginalFrame S.bundle p).symm.toContinuousLinearEquiv.toContinuousLinearMap.compContinuousAlternatingMap
      ((physicalAlternating S Ra s p).compContinuousLinearMap
        (mfderiv (𝓡 4) (𝓡 4) (ordinaryPoint x d S q a) z))

theorem trueTwo_ordered (i : Index x d n S) (z : E4) :
    (trueTwo x d n S Ra s i z).toContinuousMultilinearMap=
      P043RotationNoncap.ordered x d n S R2 (alternatingCoreToOrdered Ra R2 s) i z := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.completion.ambientT2
  rcases i with ⟨p,a⟩ | ⟨q,a⟩
  · rfl
  · apply ContinuousMultilinearMap.ext
    intro v
    change (actualOriginalFrame S.bundle (ordinaryPoint x d S q a z)).symm
      (physicalAlternating S Ra s (ordinaryPoint x d S q a z)
        (fun j=>mfderiv (𝓡 4) (𝓡 4) (ordinaryPoint x d S q a) z (v j))) =
      (actualOriginalFrame S.bundle (ordinaryPoint x d S q a z)).symm
      (physicalTensor S R2 (alternatingCoreToOrdered Ra R2 s) (ordinaryPoint x d S q a z)
        (fun j=>mfderiv (𝓡 4) (𝓡 4) (ordinaryPoint x d S q a) z (v j)))
    rw [physicalTensor_orderedAlternating] <;> rfl

def two (i : Index x d n S) (z : E4) : E4 [⋀^Fin 2]→L[ℝ]AdjointModel :=
  P043AlternatingTwoProjection.continuousLinear
    (P043RotationNoncap.ordered x d n S R2 (alternatingCoreToOrdered Ra R2 s) i z)

theorem two_eq_true (i : Index x d n S) (z : E4) :
    two x d n S Ra R2 s i z=trueTwo x d n S Ra s i z := by
  change P043AlternatingTwoProjection.project
    (P043RotationNoncap.ordered x d n S R2 (alternatingCoreToOrdered Ra R2 s) i z)=_
  rw [←trueTwo_ordered x d n S Ra R2 s i z]
  exact P043AlternatingTwoProjection.project_alternating _

theorem two_all_slots (i : Index x d n S) (z : E4) (v : Fin 2→E4) :
    two x d n S Ra R2 s i z v=
      P043RotationNoncap.ordered x d n S R2 (alternatingCoreToOrdered Ra R2 s) i z v := by
  rw [two_eq_true]
  exact congrArg (fun T : NativeOrdered 4 2 AdjointModel=>T v)
    (trueTwo_ordered x d n S Ra R2 s i z)

variable (hn : 0<n) (β : ℝ)
theorem ordered_smooth {r : ℕ}
    (R : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
      (originalNativeAdjoint S) r) (t : OriginalCore S r R) (i : Index x d n S) :
    ContDiffOn ℝ ∞ (P043RotationNoncap.ordered x d n S R t i)
      (normalized809Family x d n S hn β (.inr (.inr i))).domain := by
  rcases i with ⟨p,a⟩ | ⟨q,a⟩
  · exact P043RotationRetained.ordered_smooth x d n S hn β p a R t
  · exact P043RotationOrdinary.ordered_smooth x d n S R t q a β

theorem two_smooth (i : Index x d n S) :
    ContDiffOn ℝ ∞ (two x d n S Ra R2 s i)
      (normalized809Family x d n S hn β (.inr (.inr i))).domain :=
  (P043AlternatingTwoProjection.continuousLinear (E:=E4) (V:=AdjointModel)).contDiff.comp_contDiffOn
    (ordered_smooth x d n S hn β R2 (alternatingCoreToOrdered Ra R2 s) i)

#print axioms two_all_slots
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationOriginalAlternation

end
end P043N04OriginalTargetAssemblyPart1

/-! Preserved helper module: P043RotationOriginalTargetSource. -/
section P043N04OriginalTargetAssemblyPart2


/-! Rank zero and genuine alternating rank two in the unchanged original
retained SOURCE. All coefficient and tangent copies are the actual ones. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000
set_option synthInstance.maxHeartbeats 120000
set_option maxRecDepth 8192
open Set Function Bundle Manifold
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationOriginalTargetSource
open Geometry.GG02 Geometry.GG02.NormalizedFamily809 Geometry.GG06.Rescue809
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects ASDAdjoint ASDGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001
open KnotHolonomy.P002I02 KnotHolonomy.P036OriginalNativePhysicalCore
open P037OriginalSourceSections P037PairedNative GG28Construction
open P026FullBundle P026FullFamilyGroupoid NativeTargetJets
open P043RotationOriginalSource
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega)
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
variable (hn : 0<n) (β : ℝ) (D : Family x d n S hn β)
  (hD : ∀ {i j : P026NoncapBundle.Index x d n S}
    (A : Arrow x d n S hn β (.inr (.inr i)) (.inr (.inr j))) z,
    D.E A z=A.noncap.transition z)

include hD in
theorem ordered_covariant {r : ℕ}
    (R : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
      (originalNativeAdjoint S) r) (s : OriginalCore S r R)
    (i j : AllRetainedIndex x d n S)
    (A : Arrow x d n S hn β (allRetainedIndex x d n S i) (allRetainedIndex x d n S j))
    (z : E4) (hz : z∈A.base.source) (v : Fin r→E4) :
    P043RotationNoncap.ordered x d n S R s (noncapIndex x d n S j) (A.base z)
      (fun k=>fderiv ℝ A.base z (v k))=
      D.E A z (P043RotationNoncap.ordered x d n S R s (noncapIndex x d n S i) z v) := by
  rcases i with ⟨ii,⟨i,hi⟩⟩
  rcases j with ⟨jj,⟨j,hj⟩⟩
  subst ii
  subst jj
  simp only [noncapIndex_mk]
  exact (P043RotationNoncap.ordered_covariant x d n S R s A.noncap z hz v).trans
    (congrArg (fun L : AdjointModel≃ₗᵢ[ℝ]AdjointModel=>
      L (P043RotationNoncap.ordered x d n S R s i z v)) (hD A z).symm)

variable (R0 : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
    (originalNativeAdjoint S) 0)
  (Ra : NativeAlternatingTensorData (originalNativeAtlas S) (OriginalNativeColour S)
    (originalNativeAdjoint S) 2)
  (R2 : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
    (originalNativeAdjoint S) 2)
  (s0 : OriginalCore S 0 R0) (s2 : OriginalAlternatingCore S Ra)

def scalar (i : AllRetainedIndex x d n S) (z : E4) : AdjointModel :=
  P043RotationNoncap.ordered x d n S R0 s0 (noncapIndex x d n S i) z 0

def two (i : AllRetainedIndex x d n S) (z : E4) : E4 [⋀^Fin 2]→L[ℝ]AdjointModel :=
  P043RotationOriginalAlternation.two x d n S Ra R2 s2 (noncapIndex x d n S i) z

theorem two_all_slots (i : AllRetainedIndex x d n S) (z : E4) (v : Fin 2→E4) :
    two x d n S Ra R2 s2 i z v=
      P043RotationNoncap.ordered x d n S R2 (alternatingCoreToOrdered Ra R2 s2)
        (noncapIndex x d n S i) z v :=
  P043RotationOriginalAlternation.two_all_slots x d n S Ra R2 s2 _ z v

include hD in
theorem scalar_covariant (i j : AllRetainedIndex x d n S)
    (A : Arrow x d n S hn β (allRetainedIndex x d n S i) (allRetainedIndex x d n S j))
    (z : E4) (hz : z∈A.base.source) :
    scalar x d n S R0 s0 j (A.base z)=D.E A z (scalar x d n S R0 s0 i z) := by
  have h := ordered_covariant x d n S hn β D hD R0 s0 i j A z hz 0
  have he : (fun k : Fin 0=>fderiv ℝ A.base z ((0 : Fin 0→E4) k))=0 := by
    funext k
    exact k.elim0
  rw [he] at h
  exact h

include hD in
theorem two_covariant (i j : AllRetainedIndex x d n S)
    (A : Arrow x d n S hn β (allRetainedIndex x d n S i) (allRetainedIndex x d n S j))
    (z : E4) (hz : z∈A.base.source) (v : Fin 2→E4) :
    two x d n S Ra R2 s2 j (A.base z) (fun k=>fderiv ℝ A.base z (v k))=
      D.E A z (two x d n S Ra R2 s2 i z v) := by
  rw [two_all_slots,two_all_slots]
  exact ordered_covariant x d n S hn β D hD R2 (alternatingCoreToOrdered Ra R2 s2)
    i j A z hz v

theorem scalar_smooth (i : AllRetainedIndex x d n S) :
    ContDiffOn ℝ ∞ (scalar x d n S R0 s0 i)
      (normalized809Family x d n S hn β (allRetainedIndex x d n S i)).domain := by
  have h := P043RotationOriginalAlternation.ordered_smooth x d n S hn β R0 s0
    (noncapIndex x d n S i)
  have he : allRetainedIndex x d n S i=.inr (.inr (noncapIndex x d n S i)) :=
    noncapIndex_read x d n S i
  rw [he]
  exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0=>E4) AdjointModel 0).contDiff.comp_contDiffOn h

theorem two_smooth (i : AllRetainedIndex x d n S) :
    ContDiffOn ℝ ∞ (two x d n S Ra R2 s2 i)
      (normalized809Family x d n S hn β (allRetainedIndex x d n S i)).domain := by
  have he : allRetainedIndex x d n S i=.inr (.inr (noncapIndex x d n S i)) :=
    noncapIndex_read x d n S i
  rw [he]
  exact P043RotationOriginalAlternation.two_smooth x d n S Ra R2 s2 hn β _

def sourceSectionFamily : AllRetainedSourceSection x d n S hn β D where
  scalar := scalar x d n S R0 s0
  one := fun _ _=>0
  two := two x d n S Ra R2 s2
  scalar_compatible := scalar_covariant x d n S hn β D hD R0 s0
  one_compatible := by intro i j A z hz v; exact (map_zero _).symm
  two_compatible := two_covariant x d n S hn β D hD Ra R2 s2

#print axioms sourceSectionFamily
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationOriginalTargetSource

end
end P043N04OriginalTargetAssemblyPart2

/-! Preserved helper module: P043RotationOriginalTargetSourceLinearity. -/
section P043N04OriginalTargetAssemblyPart3


/-! Linearity of the unchanged original scalar and true two-form SOURCE. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000
set_option synthInstance.maxHeartbeats 120000
set_option maxRecDepth 8192
open Set Function Bundle Manifold
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationOriginalTargetSource
open Geometry.GG02 Geometry.GG02.NormalizedFamily809 Geometry.GG06.Rescue809
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects ASDAdjoint ASDGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001
open KnotHolonomy.P002I02 KnotHolonomy.P036OriginalNativePhysicalCore
open P037OriginalSourceSections P037PairedNative GG28Construction
open P026FullBundle P026FullFamilyGroupoid NativeTargetJets
open P043RotationOriginalSource
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega)
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
variable (hn : 0<n) (β : ℝ) (D : Family x d n S hn β)
  (hD : ∀ {i j : P026NoncapBundle.Index x d n S}
    (A : Arrow x d n S hn β (.inr (.inr i)) (.inr (.inr j))) z,
    D.E A z=A.noncap.transition z)

variable (R0 : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
    (originalNativeAdjoint S) 0)
  (Ra : NativeAlternatingTensorData (originalNativeAtlas S) (OriginalNativeColour S)
    (originalNativeAdjoint S) 2)
  (R2 : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
    (originalNativeAdjoint S) 2)

theorem alternatingOrdered_add (s t : OriginalAlternatingCore S Ra) :
    alternatingCoreToOrdered Ra R2 (s+t)=alternatingCoreToOrdered Ra R2 s+alternatingCoreToOrdered Ra R2 t := by
  apply Subtype.ext
  funext i z
  apply ContinuousMultilinearMap.ext
  intro v
  rfl

theorem alternatingOrdered_smul (c : ℝ) (s : OriginalAlternatingCore S Ra) :
    alternatingCoreToOrdered Ra R2 (c•s)=c•alternatingCoreToOrdered Ra R2 s := by
  apply Subtype.ext
  funext i z
  apply ContinuousMultilinearMap.ext
  intro v
  rfl

theorem scalar_add (s t : OriginalCore S 0 R0) (i : AllRetainedIndex x d n S) (z : E4) :
    scalar x d n S R0 (s+t) i z=scalar x d n S R0 s i z+scalar x d n S R0 t i z := by
  unfold scalar
  rw [P043RotationNoncap.ordered_add] <;> rfl

theorem scalar_smul (c : ℝ) (s : OriginalCore S 0 R0) (i : AllRetainedIndex x d n S) (z : E4) :
    scalar x d n S R0 (c•s) i z=c•scalar x d n S R0 s i z := by
  unfold scalar
  rw [P043RotationNoncap.ordered_smul] <;> rfl

theorem two_add (s t : OriginalAlternatingCore S Ra) (i : AllRetainedIndex x d n S) (z : E4) :
    two x d n S Ra R2 (s+t) i z=two x d n S Ra R2 s i z+two x d n S Ra R2 t i z := by
  apply ContinuousAlternatingMap.ext
  intro v
  simp only [ContinuousAlternatingMap.add_apply,two_all_slots,
    alternatingOrdered_add,P043RotationNoncap.ordered_add,Pi.add_apply,ContinuousMultilinearMap.add_apply]

theorem two_smul (c : ℝ) (s : OriginalAlternatingCore S Ra) (i : AllRetainedIndex x d n S) (z : E4) :
    two x d n S Ra R2 (c•s) i z=c•two x d n S Ra R2 s i z := by
  apply ContinuousAlternatingMap.ext
  intro v
  simp only [ContinuousAlternatingMap.smul_apply,two_all_slots,
    alternatingOrdered_smul,P043RotationNoncap.ordered_smul,Pi.smul_apply,ContinuousMultilinearMap.smul_apply]

theorem source_scalar_read (s0 : OriginalCore S 0 R0) (s2 : OriginalAlternatingCore S Ra)
    (i : AllRetainedIndex x d n S) (z : E4) :
    (sourceSectionFamily x d n S hn β D hD R0 Ra R2 s0 s2).scalar i z=scalar x d n S R0 s0 i z := rfl

theorem source_two_read (s0 : OriginalCore S 0 R0) (s2 : OriginalAlternatingCore S Ra)
    (i : AllRetainedIndex x d n S) (z : E4) :
    (sourceSectionFamily x d n S hn β D hD R0 Ra R2 s0 s2).two i z=two x d n S Ra R2 s2 i z := rfl

#print axioms two_add
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationOriginalTargetSource

end
end P043N04OriginalTargetAssemblyPart3

/-! Preserved helper module: P043OriginalSourceSelfDual. -/
section P043N04OriginalTargetAssemblyPart4


/-! The actual original Hodge-fixed target produces self-dual SOURCE
forms on every unchanged retained normalized chart, with its exact same-Q
prescribed source tensor. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 240000
set_option maxRecDepth 8192
open Set Function Bundle Manifold
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043OriginalSourceSelfDual
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects ASDAdjoint ASDGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001 SourceActualCapAttachment
open Geometry.GG02 Geometry.GG02.NormalizedFamily809 Geometry.GG06.Rescue809
open Geometry.GG02.OriginalFrame809 Geometry.GG02.Reentry983 Geometry.GG02.Reentry984
open KnotHolonomy.P002I02 KnotHolonomy.P036OriginalNativePhysicalCore
open KnotHolonomy.P036OriginalNativeHodgeData
open P026Ordinary P026NoncapBundle P037Hodge P037BandFields P037PairedSourceMetric
open P037OriginalSourceSections P043RotationOriginalSource
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hn : 0<n) (anchor : Circle) (w : P037SameWitness.Paired x d n S hn anchor)
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
variable (Ra : NativeAlternatingTensorData (originalNativeAtlas S) (OriginalNativeColour S)
    (originalNativeAdjoint S) 2)
  (R2 : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
    (originalNativeAdjoint S) 2)
  (s : SelfDualCore S hS Ra)

private theorem source_domain (j : Normalized809Index x d n S) (z : E4)
    (hz : z∈(normalized809Family x d n S hn w.Q.D7.charts.beta j).domain) :
    z∈(P037PairedNative.atlas x d n S hn anchor w j).native.domain
      (0 : Fin (w.Q.D7.charts.finite.size+1)) := hz

theorem noncap_selfDual (i : P026NoncapBundle.Index x d n S) (z : E4)
    (hz : z∈(normalized809Family x d n S hn w.Q.D7.charts.beta (.inr (.inr i))).domain) :
    calibratedHodge nativeBasis
      (sourceTensor x d n S hn anchor w hS (.inr (.inr i)) z) 1
      (P043RotationOriginalAlternation.two x d n S Ra R2 s.val i z)=
        P043RotationOriginalAlternation.two x d n S Ra R2 s.val i z := by
  rw [P043RotationOriginalAlternation.two_eq_true]
  rcases i with ⟨p,a⟩ | ⟨q,a⟩
  · let j : Normalized809Index x d n S := .inr (.inr (.inl ⟨p,a⟩))
    let D7 := P037PairedNative.atlas x d n S hn anchor w j
    let D8 := P037PairedNative.metric x d n S hn anchor w hS j
    let ii : D7.native.Chart := (0 : Fin (w.Q.D7.charts.finite.size+1))
    let L := (retained950NativeGauge (retained984Weight x d n S p a.val)).symm
    have h0 : z∈D7.native.domain ii := source_domain x d n S hn anchor w j z hz
    have hi : D7.charts.finite.index ii=j := rfl
    have hs0 : L z∈(originalNativeAtlas S).domain (.inl p) :=
      P043RotationRetained.gauge_mapsTo x d n S hn w.Q.D7.charts.beta p a hz
    exact P043OriginalNormalHodge.selfDual x d n S hS hn w.B.g D7 D8 ii p a hi z h0
      (s.val.val (.inl p) (L z)) (s.property (.inl p) (L z) hs0)
  · letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.completion.ambientT2
    let j : Normalized809Index x d n S := .inr (.inr (.inr ⟨q,a⟩))
    let D7 := P037PairedNative.atlas x d n S hn anchor w j
    let D8 := P037PairedNative.metric x d n S hn anchor w hS j
    let ii : D7.native.Chart := (0 : Fin (w.Q.D7.charts.finite.size+1))
    have h0 : z∈D7.native.domain ii := source_domain x d n S hn anchor w j z hz
    have hi : D7.charts.finite.index ii=j := rfl
    have hraw := (P043OrdinaryMetricReadback.domain_read x d n S hn D7 ii q a hi z h0).1
    let A := physicalAlternating S Ra s.val (ordinaryPoint x d S q a z)
    have hA := physicalAlternating_selfDual S hS Ra R2 s (ordinaryPoint x d S q a z)
    have he : P043RotationOriginalAlternation.trueTwo x d n S Ra s.val (.inr ⟨q,a⟩) z=
        P043OriginalOrdinaryHodge.pull x d n S q a z hraw A := by
      apply ContinuousAlternatingMap.ext
      intro v
      change (actualOriginalFrame S.bundle (ordinaryPoint x d S q a z)).symm
        (A (fun k=>mfderiv (𝓡 4) (𝓡 4) (ordinaryPoint x d S q a) z (v k)))=
        (actualOriginalFrame S.bundle (ordinaryPoint x d S q a z)).symm
          (A (fun k=>P030ExactHodge.ordinaryOriginalTangent x d n S q a z hraw (v k)))
      apply congrArg (actualOriginalFrame S.bundle (ordinaryPoint x d S q a z)).symm
      apply congrArg A
      funext k
      exact (P043OriginalOrdinaryHodge.tangent_read x d n S q a z hraw (v k)).symm
    rw [he]
    exact P043OriginalOrdinaryHodge.selfDual x d n S q a z hraw hn D7 w.B.g D8 ii hi h0 A hA

theorem allRetained_selfDual (i : AllRetainedIndex x d n S) (z : E4)
    (hz : z∈(normalized809Family x d n S hn w.Q.D7.charts.beta (allRetainedIndex x d n S i)).domain) :
    calibratedHodge nativeBasis
      (sourceTensor x d n S hn anchor w hS (allRetainedIndex x d n S i) z) 1
      (P043RotationOriginalTargetSource.two x d n S Ra R2 s.val i z)=
        P043RotationOriginalTargetSource.two x d n S Ra R2 s.val i z := by
  rcases i with ⟨ii,⟨j,hj⟩⟩
  subst ii
  simp only [P043RotationOriginalTargetSource.two,noncapIndex_mk]
  exact noncap_selfDual x d n S hS hn anchor w Ra R2 s j z hz


#print axioms noncap_selfDual
#print axioms allRetained_selfDual
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043OriginalSourceSelfDual

end
end P043N04OriginalTargetAssemblyPart4


-- The original first four closed sections end here. Every declaration must pass
-- strict compilation and the same axiom gates before this prefix is reused.
