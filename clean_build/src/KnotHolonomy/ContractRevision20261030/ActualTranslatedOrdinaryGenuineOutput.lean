import KnotHolonomy.ContractRevision20261030.ActualHighZeroJetLocalForcing
import KnotHolonomy.ContractRevision20261030.ActualReferencePairSmoothPhysicalOutput
import KnotHolonomy.ContractRevision20261030.ActualTranslatedOrdinaryAEPullback
import KnotHolonomy.ContractRevision20261030.ActualTranslatedOrdinaryOutputRows
import KnotHolonomy.ContractRevision20261030.ActualGenuineCoreLocalForcing

/-!
SOURCE_ONLY. No Lean/native execution or recursive axiom inspection.

The intended high-lift caller needs only a genuine smooth target y.
The original target-core witnesses are therefore retained literally,
including their complete finite-jet arrays and the actual alternating
self-dual two-form.  The SAME smooth pair value gives the physical
reference output; the original physical AE identity is then transported
to the actual ordinary end chart.

This does not assume that two physical representatives agree pointwise.
It does not replace y by arbitrary smooth forcing, add an unknown high
norm of the pair, or build a new all-completed-target translation theory.
The estimates of these exact core jets use their equal original target
classes in the following quantitative consumer.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold BigOperators

namespace KnotHolonomy.ContractRevision20261030.ActualTranslatedOrdinaryGenuineOutput
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint
open KnotHolonomy.FullContracts20261013.CovariantSobolev (SmoothTensor)
open KnotHolonomy.ContractRevision20261020
open NativeCovariantCalculus NativeTensorTraceLast NativeWeakCurvatureConstruction
open PositiveWeightSupply NativeEndReferenceCalculus
open KnotHolonomy.ContractRevision20261021.CovariantSobolev
open KnotHolonomy.ContractRevision20261021.FaithfulCompletion (OriginalTensorSobolevModule)
open KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev
open KnotHolonomy.ContractRevision20261021.ASDDomains
open KnotHolonomy.ContractRevision20261021.BracketGraphTerm
open KnotHolonomy.ContractRevision20261030
open ActualRegularBackgroundDifference ActualOriginalLowerClosure ActualReferencePairClosure
open ActualAuxiliaryTargetH0Linear ActualHighZeroJetLocalForcing ActualCanonicalH0PhysicalReadout
open ActualBackgroundBracketInterior ActualGenuineTargetRangeApproximation ActualGenuineCoreLocalForcing
open ActualReferencePairSmoothPhysicalOutput ActualTranslatedOrdinaryAEPullback
open ActualTranslatedOrdinaryOutputRows ActualTranslatedOrdinaryTensorReadout

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega) (hS : S.GeometryConditions)
local instance : MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)
local instance : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩
local instance : FiberBundle AdjointModel (Fiber S.bundle) := S.adjoint.fiberBundle
local instance : VectorBundle ℝ AdjointModel (Fiber S.bundle) := S.adjoint.vectorBundle
local instance : ContMDiffVectorBundle ∞ AdjointModel (Fiber S.bundle) (𝓡 4) :=
  S.adjoint.smoothBundle

/-- The complete original scalar and genuine SD core jets, rather than
only their zero jets, belong to the SAME selected target y. -/
theorem actualGenuineTarget_exists_same_core_parts
    (y : actualGraphTarget S) (hy : y ∈ actualGenuineHighTargetCore S) :
    ∃ (b0 : OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference.val.val S.nativeAdjoint 0 (S.order-1))
      (b2 : OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference.val.val S.nativeAdjoint 2 (S.order-1)),
      actualTargetScalarPart S y = actualBracketCoreElement S 0 (S.order-1) b0 ∧
      actualTargetTwoPart S y = actualBracketCoreElement S 2 (S.order-1) b2 ∧
      ∃ F : ASDClosedGraph.TwoForm S.bundle,
        ∀ p, b2.val.val p = (F p).toContinuousMultilinearMap ∧
          ASDGeometry.hodgeAt S.completion S.metricData.metric p (F p) = F p := by
  change y.val ∈ KnotHolonomy.ContractRevision20261021.ASDLinearization.TargetCoreSet
    S.bundle S.adjoint S.atlas S.metricData.metric S.measure S.reference S.nativeAdjoint S.order at hy
  obtain ⟨b0,b2,F,hvalue,hF⟩ := hy
  refine ⟨b0,b2,?_,?_,F,hF⟩
  · apply Subtype.ext
    change y.val.ofLp.1 = _
    rw [hvalue]
    rfl
  · apply Subtype.ext
    change y.val.ofLp.2 = _
    rw [hvalue]
    rfl

variable {reducible : Bool → Prop} {delta : Bool → ℝ}
  (hphi : KnotHolonomy.ContractRevision20261020.ASDDomains.RegularEndRescalingCondition
    S.bundle S.atlas reducible delta S.weight)

include hS hphi in
/-- Genuine output supplies its own original smooth forcing tensors.
Every shift uses the SAME selected y, complete finite-jet classes,
physical volume, scalar minus and SD2 normalization. -/
theorem actualReferencePairSmooth_genuine_translated_output
    (side : Bool) (anchor : endSource (G := S.completion) side)
    (q : ASDGeometry.Complement S.completion) (z0 : Model 4)
    (Q : Set (Model 4)) (hQ : IsCompact Q)
    (hsub : Q ⊆ chartDomain AdjointModel (V := Fiber S.bundle) q)
    (hend : ∀ z ∈ Q, ((extChartAt (𝓡 4) q).symm z).val ∈ actualEndOpen S.completion side)
    (ht : ∀ z ∈ Q, 1 < actualAttachedTime disk ((extChartAt (𝓡 4) q).symm z).val)
    (D0 : actualGraphSource S →L[ℝ] actualGraphTarget S)
    (hD0 : actualGraphRealizes S (fun _ => 0) D0)
    (x : actualReferencePairSpace S D0)
    (y : actualGraphTarget S) (hy : y ∈ actualGenuineHighTargetCore S)
    (hout : actualReferencePairOutput S D0 x = actualHighToBaseTarget S y)
    (T : CovariantTensor S.bundle 1) (hT : SmoothTensor AdjointModel T)
    (hphysical : PhysicalRealization S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint 1 0 (fun _ => 1) (actualReferencePairValue S D0 x) T) :
    ∃ (b0 : OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference.val.val S.nativeAdjoint 0 (S.order-1))
      (b2 : OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference.val.val S.nativeAdjoint 2 (S.order-1)),
      actualTargetScalarPart S y = actualBracketCoreElement S 0 (S.order-1) b0 ∧
      actualTargetTwoPart S y = actualBracketCoreElement S 2 (S.order-1) b2 ∧
      (∃ F : ASDClosedGraph.TwoForm S.bundle,
        ∀ p, b2.val.val p = (F p).toContinuousMultilinearMap ∧
          ASDGeometry.hodgeAt S.completion S.metricData.metric p (F p) = F p) ∧
      ∀ (c : ℝ) (hc : 0 ≤ c), ∀ᵐ z ∂volume.restrict Q, ∀ r out,
        actualTranslatedOrdinaryScalarSourceRows S side anchor c hc q z0
          (nativeTensorTraceLast S.metricData.metric
            (nativeConjugatedFirstTensor S.bundle S.adjoint S.metricData.metric
              S.reference S.nativeAdjoint (fun _ => 0) T hT S.weight))
          (nativeTensorSelfDualOutput S.bundle S.metricData.metric
            (nativeConjugatedFirstTensor S.bundle S.adjoint S.metricData.metric
              S.reference S.nativeAdjoint (fun _ => 0) T hT S.weight)) r out z =
        actualTranslatedOrdinaryScalarSourceRows S side anchor c hc q z0 b0.val.val b2.val.val r out z := by
  obtain ⟨b0,b2,h0,h2,hSD⟩ := actualGenuineTarget_exists_same_core_parts S y hy
  refine ⟨b0,b2,h0,h2,hSD,?_⟩
  have hzero0 : (actualLowerTargetScalarH0Map S (actualHighToBaseTarget S y)).val 0 =
      (actualBracketCoreElement S 0 (S.order-1) b0).val 0 :=
    (actualHighToBaseTarget_H0_zeroJets S y).1.trans
      (congrArg (fun v : OriginalTensorSobolevModule S 0 (S.order-1) => v.val 0) h0)
  have hzero2 : (actualLowerTargetTwoH0Map S (actualHighToBaseTarget S y)).val 0 =
      (actualBracketCoreElement S 2 (S.order-1) b2).val 0 :=
    (actualHighToBaseTarget_H0_zeroJets S y).2.trans
      (congrArg (fun v : OriginalTensorSobolevModule S 2 (S.order-1) => v.val 0) h2)
  have hb0 := actualPhysicalH0_of_zeroJet_eq S 0 (S.order-1)
    (actualLowerTargetScalarH0Map S (actualHighToBaseTarget S y))
    (actualBracketCoreElement S 0 (S.order-1) b0) b0.val.val hzero0
    (originalCore_physical_self S 0 (S.order-1) b0)
  have hb2 := actualPhysicalH0_of_zeroJet_eq S 2 (S.order-1)
    (actualLowerTargetTwoH0Map S (actualHighToBaseTarget S y))
    (actualBracketCoreElement S 2 (S.order-1) b2) b2.val.val hzero2
    (originalCore_physical_self S 2 (S.order-1) b2)
  have houtput := actualReferencePairSmooth_output_physical S hS hphi D0 hD0 x T hT hphysical
  rw [hout] at houtput
  intro c hc
  have he0 := actualTranslatedOrdinaryTensor_physical_ae S hS side anchor q Q hQ hsub hend ht
    c hc 0 (actualLowerTargetScalarH0Map S (actualHighToBaseTarget S y)) _ b0.val.val houtput.1 hb0
  have he2 := actualTranslatedOrdinaryTensor_physical_ae S hS side anchor q Q hQ hsub hend ht
    c hc 2 (actualLowerTargetTwoH0Map S (actualHighToBaseTarget S y)) _ b2.val.val houtput.2 hb2
  filter_upwards [he0,he2] with z hz0 hz2
  intro r out
  simp only [actualTranslatedOrdinaryScalarSourceRows,actualOrdinaryModelSourceRows,hz0,hz2]

#print axioms actualGenuineTarget_exists_same_core_parts
#print axioms actualReferencePairSmooth_genuine_translated_output
end KnotHolonomy.ContractRevision20261030.ActualTranslatedOrdinaryGenuineOutput
end
