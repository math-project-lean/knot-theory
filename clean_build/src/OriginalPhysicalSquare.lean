import OriginalSamples

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option debug.skipKernelTC false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2600000
set_option maxRecDepth 10000

open Set Function Filter Topology Manifold
open scoped ContDiff Manifold Topology

namespace Knot036.SelectedOutput
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint ASDCharacteristicNumbers
open KnotHolonomy.FullContracts20261013.ASDNormalConventions
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001 SourceActualCapAttachment
open Geometry.GG02 Geometry.GG02.NormalizedFamily809 Geometry.GG26CanonicalFibre
open Geometry.GG02.Reentry983 Geometry.GG06.Rescue809 Geometry.GG02.OriginalFrame809
open P037SameWitness P037PairedNative P037OriginalSourceSections
open KnotHolonomy.P002I02 KnotHolonomy.P036OriginalNativePhysicalCore
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry P026Ordinary

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
  (S : ASDSetup.Raw.{u} d.disk n x.omega)
  (hS : S.GeometryConditions) (hAb : EndpointIndexContracts.AbelianBoundary S)
  (anchor : Circle) (hn : 0 < n) (w : P037SameWitness.Paired x d n S hn anchor)
  (pos : PositiveNormalConvention S) (hR : ReductionEndCondition S.bundle S.normalReduction)
  (R0 : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
    (originalNativeAdjoint S) 0)
  (Ra : NativeAlternatingTensorData (originalNativeAtlas S) (OriginalNativeColour S)
    (originalNativeAdjoint S) 2)
  (R2 : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
    (originalNativeAdjoint S) 2)

local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion

local notation "weightA" => P043RotationPhysicalCutoff.fA x d n S hn anchor w.B
local notation "weightC" => P043RotationPhysicalCutoff.fC x d n S hn anchor w.B
local notation "cutA" => tsupport (P043RotationPhysicalCutoff.thetaA x d n S hn anchor w.B)
local notation "charts" => normalized809Family x d n S hn w.Q.D7.charts.beta
local notation "closedOf" a =>
  P043RotationCompactOriginalTarget.core x d n S hS hAb anchor hn w pos hR R0 Ra R2 (a).1 (a).2
local notation "returnOf" a =>
  fromClosed x d n S hS hAb anchor hn w pos hR (closedOf a) R0 Ra R2
local notation "ord₂" => NativeTargetJets.alternatingCoreToOrdered Ra R2


private theorem original_noncap_square (a : Analytic.A07.targetCore S hS R0 Ra)
    (j : P026NoncapBundle.Index x d n S) (z : E4)
    (hz : z ∈ ((charts) (.inr (.inr j))).domain) :
    (∀ v : Fin 0 → E4,
      P043RotationNoncap.ordered x d n S R0 (returnOf a).1 j z v =
        (weightC (((charts) (.inr (.inr j))).projection z))^2 •
          P043RotationNoncap.ordered x d n S R0 a.1 j z v) ∧
    (∀ v : Fin 2 → E4,
      P043RotationNoncap.ordered x d n S R2 ((ord₂) (returnOf a).2.val) j z v =
        (weightC (((charts) (.inr (.inr j))).projection z))^2 •
          P043RotationNoncap.ordered x d n S R2 ((ord₂) a.2.val) j z v) := by
  let c := weightC (((charts) (.inr (.inr j))).projection z)
  have hSample (v : Fin 2 → E4) :
      sampleA x d n S hS R0 Ra R2 (returnOf a).1 (returnOf a).2 j z v =
        c^2 • sampleA x d n S hS R0 Ra R2 a.1 a.2 j z v := by
    have hRetain := retained_sample x d n S hS hAb anchor hn w pos hR R0 Ra R2 (closedOf a) j z hz v
    have hOriginal := original_sample x d n S hS hAb anchor hn w pos hR R0 Ra R2 a.1 a.2 j z hz v
    have hs := hRetain.trans (congrArg (fun t : AdjointModel × AdjointModel => c • t) hOriginal)
    simpa only [smul_smul, pow_two] using hs
  constructor
  · intro v
    have hv : v = Fin.elim0 := funext fun i => Fin.elim0 i
    rw [hv]
    k036_done congrArg Prod.fst (hSample (fun _ => 0))
  · intro v
    k036_done congrArg Prod.snd (hSample v)


set_option maxHeartbeats 3500000 in
private theorem original_square_at_chart
    (q : capAttachmentOriginalPiece x d S.completion)
    (a : (retained949RegularChart x d n S q).domain) (z : E4)
    (hz : z ∈ (retained809OrdinaryNormalizedChart x d n S w.Q.D7.charts.beta q a).domain)
    {r : ℕ} (R : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
      (originalNativeAdjoint S) r) (s t : OriginalCore S r R)
    (hOrdered : ∀ v : Fin r → E4,
      P043RotationNoncap.ordered x d n S R s (.inr ⟨q,a⟩) z v =
        (weightC (((charts) (.inr (.inr (.inr ⟨q,a⟩)))).projection z))^2 •
          P043RotationNoncap.ordered x d n S R t (.inr ⟨q,a⟩) z v) :
    let p := ordinaryPoint x d S q a z
    physicalTensor S R s p = (weightA p.val)^2 • physicalTensor S R t p := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.completion.ambientT2
  let p := ordinaryPoint x d S q a z
  let L := P043RotationOrdinaryParameter.tangent x d n S q a w.Q.D7.charts.beta z hz
  let E := actualOriginalFrame S.bundle p
  let j : P026NoncapBundle.Index x d n S := .inr ⟨q,a⟩
  let c := weightC (((charts) (.inr (.inr j))).projection z)
  have hProjection := P043OrdinaryPhysicalCoverage.point_projection
    x d n S w.Q.D7.charts.beta q a z hz
  let q0 : capAttachmentOriginalPiece x d S.completion := hProjection.choose
  have hq0 : q0.val = p.val := hProjection.choose_spec.1
  have hproj := hProjection.choose_spec.2
  have hc : c = weightA p.val :=
    (congrArg (weightC) hproj).trans
      ((P043RotationPhysicalCutoff.original_f_read x d n S hn anchor w.B q0).symm.trans
        (congrArg (weightA) hq0))
  apply ContinuousMultilinearMap.ext
  intro v
  change physicalTensor S R s p v = (weightA p.val)^2 • physicalTensor S R t p v
  let input : Fin r → E4 := fun k => L.symm (v k)
  let slots : Fin r → E4 := fun k =>
    mfderiv (𝓡 4) (𝓡 4) (ordinaryPoint x d S q a) z (input k)
  have hSlots : slots = v := by
    funext k
    exact (P043RotationOrdinaryParameter.tangent_value x d n S q a w.Q.D7.charts.beta z hz
      (L.symm (v k))).symm.trans (L.apply_symm_apply (v k))
  have hs := P043RotationOrdinary.ordered_slots x d n S R s q a z input
  have ht := P043RotationOrdinary.ordered_slots x d n S R t q a z input
  have hs' := hs.trans (congrArg (fun u : Fin r → E4 => E.symm (physicalTensor S R s p u)) hSlots)
  have ht' := ht.trans (congrArg (fun u : Fin r → E4 => E.symm (physicalTensor S R t p u)) hSlots)
  have hRight := congrArg₂ (fun a : ℝ => fun b : AdjointModel => a^2 • b) hc ht'
  have hFrame := map_smul E.symm ((weightA p.val)^2) (physicalTensor S R t p v)
  exact E.symm.injective (hs'.symm.trans ((hOrdered input).trans (hRight.trans hFrame.symm)))


set_option maxHeartbeats 3500000 in
theorem original_physical_square (a : Analytic.A07.targetCore S hS R0 Ra) (p : Complement S.completion) :
    physicalTensor S R0 (returnOf a).1 p = (weightA p.val)^2 • physicalTensor S R0 a.1 p ∧
    physicalTensor S R2 ((ord₂) (returnOf a).2.val) p =
      (weightA p.val)^2 • physicalTensor S R2 ((ord₂) a.2.val) p := by
  by_cases hp : p.val ∈ cutA
  · have hpB := P043RotationTensorInverseFactory.support_region x d n S hn anchor w.B p hp
    have hpQ : p.val ∈ KnotHolonomy.ContractRevision20261109.SourceTruncatedCollarGluing.cutOpen
        S.completion (1 + w.Q.D7.charts.beta) := by
      have hβ := P043RotationCompactOriginal.same_beta x d n S hn anchor w
      exact Eq.mpr (congrArg (fun β : ℝ =>
        p.val ∈ KnotHolonomy.ContractRevision20261109.SourceTruncatedCollarGluing.cutOpen
          S.completion (1 + β)) hβ) hpB.2
    have hCoverage := P043OrdinaryPhysicalCoverage.regular_coverage
      x d n S w.Q.D7.charts.beta p hpB.1 hpQ
    let q : capAttachmentOriginalPiece x d S.completion := hCoverage.choose
    have hCenter := hCoverage.choose_spec
    let center : (retained949RegularChart x d n S q).domain := hCenter.choose
    have hCoord := hCenter.choose_spec
    let z : E4 := hCoord.choose
    have hz : z ∈ (retained809OrdinaryNormalizedChart x d n S w.Q.D7.charts.beta q center).domain :=
      hCoord.choose_spec.1
    have hPoint : ordinaryPoint x d S q center z = p := hCoord.choose_spec.2
    let j : P026NoncapBundle.Index x d n S := .inr ⟨q,center⟩
    have hChart := original_noncap_square x d n S hS hAb anchor hn w pos hR R0 Ra R2 a j z hz
    have hScalar := original_square_at_chart x d n S anchor hn w q center z hz R0
      (returnOf a).1 a.1 hChart.1
    have hTwo := original_square_at_chart x d n S anchor hn w q center z hz R2
      ((ord₂) (returnOf a).2.val) ((ord₂) a.2.val) hChart.2
    let resultAt : Complement S.completion → Prop := fun y =>
      physicalTensor S R0 (returnOf a).1 y = (weightA y.val)^2 • physicalTensor S R0 a.1 y ∧
      physicalTensor S R2 ((ord₂) (returnOf a).2.val) y =
        (weightA y.val)^2 • physicalTensor S R2 ((ord₂) a.2.val) y
    exact Eq.mp (congrArg resultAt hPoint) (And.intro hScalar hTwo)
  · have hWeight : weightA p.val = 0 := by
      change P043RotationPhysicalCutoff.entryF
        (P043RotationPhysicalCutoff.thetaA x d n S hn anchor w.B p.val) = 0
      exact (congrArg P043RotationPhysicalCutoff.entryF
        (image_eq_zero_of_notMem_tsupport hp)).trans P043RotationPhysicalCutoff.entryF_zero
    have h0 := outside x d n S hS hAb anchor hn w pos hR
      (scalarData x d n S hS hAb anchor hn w pos hR (closedOf a)) R0 p hp
    have h2 := outside x d n S hS hAb anchor hn w pos hR
      (twoData x d n S hS hAb anchor hn w pos hR (closedOf a)) R2 p hp
    have hRead0 := scalar_fromClosed x d n S hS hAb anchor hn w pos hR (closedOf a) R0 Ra R2
    have hRead2 := two_fromClosed x d n S hS hAb anchor hn w pos hR (closedOf a) R0 Ra R2
    have hBack0 := (congrArg (fun s : OriginalCore S 0 R0 => physicalTensor S R0 s p) hRead0).trans h0
    have hBack2 := (congrArg (fun s : OriginalCore S 2 R2 => physicalTensor S R2 s p) hRead2).trans h2
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    have he : (weightA p.val)^2 = 0 := (congrArg (fun c : ℝ => c^2) hWeight).trans (by norm_num)
    constructor
    · refine hBack0.trans ?_
      apply ContinuousMultilinearMap.ext
      intro v
      exact ((congrArg (fun c : ℝ => c • physicalTensor S R0 a.1 p v) he).trans
        (zero_smul ℝ (physicalTensor S R0 a.1 p v))).symm
    · refine hBack2.trans ?_
      apply ContinuousMultilinearMap.ext
      intro v
      exact ((congrArg (fun c : ℝ => c • physicalTensor S R2 ((ord₂) a.2.val) p v) he).trans
        (zero_smul ℝ (physicalTensor S R2 ((ord₂) a.2.val) p v))).symm

#print axioms original_physical_square
end Knot036.SelectedOutput
end
