import K036CapSquareReads
import K036TargetReadbacks
import NeckPieces
import OrdinaryStar
import CapSupport
import K036PhysicalMixed
import RetainRead
import CanonicalOutput
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option debug.skipKernelTC false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2150000
set_option maxRecDepth 9600
open Set Function Filter Topology
open scoped ContDiff
namespace Knot036.SelectedOutput
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open Geometry.GG02.NormalizedFamily809 GG28Construction
open P026FullBundle P026FullFamilyGroupoid P026SelectedFamilyBundle
open P037OriginalSourceSections
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001


open Geometry.GG02 P037BandFields P037PairedSourceMetric P037Hodge P030ExactHodge
open ASDCharacteristicNumbers ASDNormalConventions P026OriginalContext
open P043RotationFullOrderedSection
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega)
  (hS : S.GeometryConditions) (hAb : EndpointIndexContracts.AbelianBoundary S)
  (anchor : Circle) (hn : 0<n) (w : P037SameWitness.Paired x d n S hn anchor)
  (pos : PositiveNormalConvention S) (hR : ReductionEndCondition S.bundle S.normalReduction)
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion

local notation "QF" => P037PairedNative.originalCoefficientFamily x d n S hn anchor w hS hAb pos hR

open KnotHolonomy.P002I02 KnotHolonomy.P036OriginalNativePhysicalCore
open KnotHolonomy.ContractRevision20261110.SourceActualIncomingUnknotCollar001
open P043RotationIncomingInverseSupport
variable {r : ℕ} (v : P043RotationFullOrderedSection.Data (P037PairedNative.originalCoefficientFamily x d n S hn anchor w hS hAb pos hR) r)


open Geometry.GG02.Reentry983 Geometry.GG06.Rescue809 Geometry.GG02.OriginalFrame809 GG08Reentry1032
open SourceActualCapAttachment P026Ordinary Manifold
open scoped Manifold
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open P043RotationPhysicalCutoff
variable (R : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
    (originalNativeAdjoint S) r)
local notation "s₀" => retain x d n S hS hAb anchor hn w pos hR v R
local notation "χ" => fC x d n S hn anchor w.B
local notation "β₁" => w.B.D.charts.beta


open P043OriginalCanonicalPhysicalRead SourceActualTwoCapDivisor001
open Geometry.GG26CanonicalFibre P037PairedNative P026FullOriginalRead
local notation "chartR" => normalized809Family x d n S hn w.Q.D7.charts.beta
local notation "readR" => actualPhysicalFibreRead x d n S hn anchor hS hAb hR
variable [NeZero n] {i : Normalized809Index x d n S}
  (q : capAttachmentOriginalPiece x d S.completion)
  (a : (retained949RegularChart x d n S q).domain)
  (A : Arrow x d n S hn w.Q.D7.charts.beta i (.inr (.inr (.inr ⟨q,a⟩))))
  (z : E4) (hz : z ∈ A.base.source)
local notation "weight" => χ ((chartR i).projection z)
local notation "ord" => ordinaryPoint x d S q a

include hz in
private theorem retained_arrow (u : Fin r → E4) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.completion.ambientT2
    (readR) i z ((ord) (A.base z)) ((weight) • v.value i z u) =
      physicalTensor S R (s₀) ((ord) (A.base z))
        (fun l => mfderiv (𝓡 4) (𝓡 4) ((ord) ∘ A.base) z (u l)) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.completion.ambientT2
  let j : P026NoncapBundle.Index x d n S := .inr ⟨q,a⟩
  let y := A.base z
  let t : Fin r → E4 := fun l => fderiv ℝ A.base z (u l)
  have hc := originalCoefficientFamily_physical x d n S hn anchor w hS hAb pos hR
    A z hz (arrow_regular x d n S anchor hn w q a A z hz) ((ord) y)
    (arrow_original_lift x d n S anchor hn w q a A z hz) ((weight) • v.value i z u)
  have hβ := P043RotationCompactOriginal.same_beta x d n S hn anchor w
  have hy : y ∈ (normalized809Family x d n S hn β₁ (.inr (.inr j))).domain :=
    (congrArg (fun β => y ∈ (normalized809Family x d n S hn β (.inr (.inr j))).domain) hβ).mp
      (A.target (A.base.map_source hz))
  have hp : (normalized809Family x d n S hn β₁ (.inr (.inr j))).projection y =
      (chartR i).projection z :=
    (congrArg (fun β => (normalized809Family x d n S hn β (.inr (.inr j))).projection y) hβ.symm).trans
      (A.projection z hz)
  have h₀ := noncap_read x d n S hS hAb anchor hn w pos hR v R j y hy t
  have h₁ := P043RotationOrdinary.ordered_slots x d n S R (s₀) q a y t
  have h₂ := v.covariant A z hz u
  have h₃ := congrArg₂ (fun b : ActualTwoCapAttachment x d S.completion => fun z : AdjointModel => χ b • z)
    hp h₂
  have h₄ := h₁.symm.trans (h₀.trans h₃)
  have h₅ := map_smul ((QF).E A z) (weight) (v.value i z u)
  have hPhysical := (LinearIsometryEquiv.eq_symm_apply
    (actualOriginalFrame S.bundle ((ord) y))).mp (h₅.trans h₄.symm)
  have hModel := @P026GG29Physical.originalModelRead_ordinary x d n S hn hS hAb anchor hR
    q a y ((ord) y) (((QF).E A z) ((weight) • v.value i z u))
  have hComp := point_comp_derivative x d n S anchor hn w q a A z hz
  have hRead := congrArg (fun L : E4 →L[ℝ] E4 =>
      physicalTensor S R (s₀) ((ord) y) (fun l => L (u l))) hComp
  k036_done hc.symm.trans (hModel.trans (hPhysical.trans hRead.symm))

include hz in
private theorem retained_local (P₀ : E4 → Complement S.completion)
    (U : Set E4) (hU : IsOpen U) (hzU : z ∈ U)
    (hP : ∀ y ∈ U, OriginalLift x d n S ((chartR i).projection y) (P₀ y))
    (u : Fin r → E4) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.completion.ambientT2
    (readR) i z (P₀ z) ((weight) • v.value i z u) =
      physicalTensor S R (s₀) (P₀ z) (fun l => mfderiv (𝓡 4) (𝓡 4) P₀ z (u l)) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.completion.ambientT2
  have he : ((ord) ∘ A.base) =ᶠ[𝓝 z] P₀ := by
    filter_upwards [A.base.open_source.mem_nhds hz,hU.mem_nhds hzU] with y hy hyU
    exact originalLift_unique x d n S (arrow_original_lift x d n S anchor hn w q a A y hy) (hP y hyU)
  have hd := he.mfderiv_eq (I:=𝓡 4) (I':=𝓡 4)
  have hp : (ord) (A.base z) = P₀ z := he.eq_of_nhds
  have hc := retained_arrow x d n S hS hAb anchor hn w pos hR v R q a A z hz u
  have hRead := congrArg (fun L : E4 →L[ℝ] E4 =>
      physicalTensor S R (s₀) ((ord) (A.base z)) (fun l => L (u l))) hd
  have hPoint := congrArg (fun p : Complement S.completion =>
      (readR) i z p ((weight) • v.value i z u) =
        physicalTensor S R (s₀) p (fun l => mfderiv (𝓡 4) (𝓡 4) P₀ z (u l))) hp
  exact Eq.mp hPoint (hc.trans hRead)

theorem retained_lift (P₀ : E4 → Complement S.completion)
    (U : Set E4) (hU : IsOpen U) (hzU : z ∈ U) (hzD : z ∈ (chartR i).domain)
    (hP : ∀ y ∈ U, OriginalLift x d n S ((chartR i).projection y) (P₀ y))
    (hpiece : (P₀ z).val ∈ capAttachmentOriginalPiece x d S.completion)
    (hbeta : (P₀ z).val ∈ SourceTruncatedCollarGluing.cutOpen S.completion (1+w.Q.D7.charts.beta))
    (u : Fin r → E4) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.completion.ambientT2
    (readR) i z (P₀ z) ((weight) • v.value i z u) =
      physicalTensor S R (s₀) (P₀ z) (fun l => mfderiv (𝓡 4) (𝓡 4) P₀ z (u l)) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.completion.ambientT2
  have hcov := P043OrdinaryPhysicalCoverage.regular_coverage
    x d n S w.Q.D7.charts.beta (P₀ z) hpiece hbeta
  let q' := hcov.choose
  have ha := hcov.choose_spec
  let a' := ha.choose
  have hw := ha.choose_spec
  let y := hw.choose
  have hy := hw.choose_spec.1
  have hpoint := hw.choose_spec.2
  have h₀ := hP z hzU
  let p₀ := Exists.choose h₀
  have hp₀ := (Exists.choose_spec h₀).1
  have hproj₀ := (Exists.choose_spec h₀).2
  have h₁ := P043OrdinaryPhysicalCoverage.point_projection
    x d n S w.Q.D7.charts.beta q' a' y hy
  let p₁ := h₁.choose
  have hp₁ := h₁.choose_spec.1
  have hproj₁ := h₁.choose_spec.2
  have hp : p₀ = p₁ := Subtype.ext (hp₀.trans (hp₁.trans (congrArg Subtype.val hpoint)).symm)
  have hproj : (chartR i).projection z =
      (retained809OrdinaryNormalizedChart x d n S w.Q.D7.charts.beta q' a').projection y :=
    hproj₀.symm.trans ((congrArg
      (KnotHolonomy.ContractRevision20261109.SourceOpenCollarGluing.rightInclusion
        (actualTwoCapOverlap x d S.completion)) hp).trans hproj₁.symm)
  have hGex := normalized_native_lift w.Q.D7.charts w.Q.g w.Q.D5
    i (.inr (.inr (.inr ⟨q',a'⟩))) z y hzD hy hproj
  let G := hGex.choose
  have hG := hGex.choose_spec.1
  exact retained_local x d n S hS hAb anchor hn w pos hR v R q' a' G z hG P₀ U hU hzU hP u

#print axioms retained_lift
end Knot036.SelectedOutput
end
