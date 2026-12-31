import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002ActualRefinedNativeCutoffAssembly
import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002GivenReferenceCoreCoverRows
import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002ActualReferenceReverseNaturalityAssembly
import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002ActualReferenceReverseCoreAssembly
import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002ActualTargetReturnAssembly
import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002ActualReferenceTargetAssembly
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherActualCoverZeroIdentification
import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002AxisBodyNativeAssembly
import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002ActualCompactLocalCorrectionAssembly
import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002ActualRetainedAxisPacket
import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002ActualRetainedAxisSourceMaps
import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002ActualAffineTargetRead
import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002ActualReferenceForwardAssembly
import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002OrdinaryTargetAssembly
import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002OrdinaryNativePacketRowsAssembly
import KnotHolonomy.ProofExecution20261113.OriginalASDScalarSameAffineHaarChartReadsAndReturnsItsPhysicalL2
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryAffineMeasure
import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002OrdinaryActualRowsAssembly
import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002OrdinaryNativeSolutionAssembly
import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002SameReferenceBodyCommutators
import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002SignedBodyAssembly
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryActualCutoffPhysicalSupport
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryActualReadIdentification
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherFullAxisSignedCoefficientExtension
import Pro002V004.OriginalActualCutoffLocalSlot
import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002ActualRetainedAxisWindowMonotonicity
import Pro002V004.OriginalGivenNativeBodyAndHigherTools
import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002GivenEndNonempty
import Pro002V004.OriginalRetainedBodyCompactReferenceEstimate
import Pro002V004.OriginalActualBodyLowAssemblyUnit04

-- Resolve original declarations across the separately scoped source units.
open KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm
open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholmPRO002ActualPartition

/- Preserved exact proof unit: KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002ActualBodyLocalSlotAssembly -/
section ActualBodyLowUnit6
/- Original component: new_full_cylinder/src/KnotHolonomy/ProofExecution20261113/OriginalASDMeasuredPRO002ActualAxisLocalSlot.lean
   SHA-256: e61c54cdfb58b514c9a27d09fa7047aedb41c2fadd2ac4403e398259fefc56d7 -/
section IsolatedActualAxisLocalSlot
noncomputable section
open Set Function Filter MeasureTheory Manifold Bundle ContinuousLinearMap
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalASDLinearizationToNativeFredholm OriginalASDDataToCoulombQuotient
open OriginalASDSelectedSourceUsesItsActualFrames
open OriginalASDRegularSourcePRO002NativeBodyFullRankRead
open OriginalASDRegularSourcePRO002NativeBodyPeriodicRead
open OriginalASDRegularSourcePRO002BodyFirstGraphEquivalence
open OriginalASDRegularSourcePRO002NativeBodySupportAndWeakJets
open OriginalASDRegularSourcePRO002ActualPeriodicFirstCommutator
open OriginalASDRegularSourcePRO002OrdinaryAxisRetainedGeometry
open OriginalASDRegularSourcePRO002RealizationDifferentialRows
open OriginalASDRegularSourcePRO002HigherFullAxisAffineMetricRows
open OriginalASDRegularSourcePRO002HigherFullAxisSignedPrincipal
open OriginalASDRegularSourcePRO002HigherFullAxisSignedCoefficientExtension
open OriginalASDRegularSourcePRO002OrdinaryActualPartitionLeftEstimates
open OriginalASDRegularSourcePRO002OrdinaryCompactHilbertRemainder
open OriginalASDMeasuredPRO002ActualRetainedAxisPacket
open OriginalASDMeasuredPRO002ActualRetainedAxisSourceMaps
open OriginalASDMeasuredPRO002ActualAxisTensorL2Return
open OriginalASDMeasuredPRO002ActualAffineTargetRead
open OriginalASDMeasuredPRO002ActualAxisSourceCoreSpecifications
open OriginalASDMeasuredPRO002ActualRetainedAxisReferenceForward
open OriginalASDMeasuredPRO002ActualNormalizedCoverFirstTensor
open OriginalASDMeasuredPRO002GivenNormalizedCoverNaturality
open OriginalASDMeasuredPRO002ActualNormalizedCoverNullSets
open Pro002V004.OriginalSignedNativeCompactLeftBound
open OriginalASDRegularSourcePRO002HigherActualCoverZeroReturn
open OriginalASDRegularSourcePRO002HigherActualCoverZeroIdentification
open OriginalASDRegularSourcePRO002HigherFullAxisNativeClosure
open OriginalASDMeasuredPRO002ActualFiniteDeckIdentity
open OriginalASDMeasuredPRO002ActualNormalizedReferenceNativeAverage
open OriginalASDMeasuredPRO002ActualAxisTargetFiber
open OriginalASDMeasuredPRO002ActualAffineTargetDeckRead
open OriginalASDMeasuredPRO002ActualAxisTargetProduct
open OriginalASDMeasuredPRO002ActualAxisTargetBothCompositions
open OriginalASDMeasuredPRO002ActualRetainedAxisReferenceReverse
open OriginalASDMeasuredPRO002SameSignedCorrectedBodyPacket
open scoped Topology ContDiff Manifold ENNReal BigOperators
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8192
set_option maxHeartbeats 12000000
set_option synthInstance.maxHeartbeats 300000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002ActualAxisLocalSlot
universe u v
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
abbrev V := Model 4

open OriginalASDMeasuredPRO002ActualRetainedAxisFullPacket
open Pro002V004.OriginalActualCutoffLocalSlot

/-- Invoke the actual retained axis native return, then preserve all of its
original cutoff and sharp rows in the public local carrier universe. -/
theorem same_actual_retained_axis_packet_supplies_the_public_local_rows :
    ∃ delta > (0 : ℝ), delta < 1 / 16 ∧
    ∀ {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
      (S : ASDSetup.Raw.{u} disk nu omega) (hFrame : ActualSourceFrameReads S)
      (hNu : 0 < nu) (hGeom : S.GeometryConditions)
      (hP : Nonempty (ASDGeometry.Complement S.completion)),
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : MeasurableSpace P := borel P
    let mu := S.measure
    let H := Lp (EuclideanSpace ℝ (Fin 12)) 2 mu
    let XT := ASDLinearization.SourceSpace mu 1
    let YT := ASDLinearization.TargetSpace mu 1
    let Core := ASDLinearization.InputCore S.bundle S.adjoint S.atlas S.metricData.metric
      mu S.reference S.nativeAdjoint 1
    let jet := ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric mu
      S.reference.val.val S.nativeAdjoint 1 1
    let nativeRead := fun (y : YT) (q : P) => WithLp.toLp 2
      ((WithLp.ofLp y).1 0 q,(WithLp.ofLp y).2 0 q)
    ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ S.weight →
    ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (fun q => (S.weight q)⁻¹) →
    (∀ q,0 < S.weight q) →
    ∀ (isR : Bool → Prop),
      KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S isR →
    ∀ (endRegion : Bool → Set P), (∀ e,IsOpen (endRegion e)) →
      (∀ e p,p ∈ endRegion e ↔
        ∃ (z : UnitS3 × Completion.PositiveTime)
          (hz : ASDGeometry.openEndMap (d := disk) e z ∉ Set.range (Completion.surfaceMap disk)),
          1 < z.2.val ∧ ASDGeometry.endPoint G e z hz = p) →
    ∀ (SX : Submodule ℝ XT)
      (hSX : (SX : Set XT) = ASDLinearization.SourceSet S.bundle S.adjoint S.atlas
        S.metricData.metric mu S.reference S.nativeAdjoint 1)
      (TY : Submodule ℝ YT)
      (hTY : (TY : Set YT) = ASDLinearization.TargetSet S.bundle S.adjoint S.atlas
        S.metricData.metric mu S.reference S.nativeAdjoint 1)
      (X : Type v) [NormedAddCommGroup X] [NormedSpace ℝ X]
      (IX : X ≃L[ℝ] SX) (IY : H ≃L[ℝ] TY)
      (targetFrame : P → EuclideanSpace ℝ (Fin 12) →ₗᵢ[ℝ] NativePointRows),
      (∀ y : H,nativeRead (IY y) =ᵐ[mu] fun q => targetFrame q (y q)) →
    ∀ (Pref : X →L[ℝ] H),
      ASDLinearization.Realizes S.bundle S.adjoint S.atlas S.metricData.metric
        mu S.reference S.nativeAdjoint 1 S.weight 0 SX TY
        (IY.toContinuousLinearMap.comp (Pref.comp IX.symm.toContinuousLinearMap)) →
    ∀ (chi : P → ℝ),ActualAxisCutoffOnRetainedCell S delta chi →
    ∀ (M : X →L[ℝ] X) (MY Dcut : H →L[ℝ] H) (Jsharp : X →L[ℝ] H),
      (∀ x : X,(fun q => (IX (M x) : XT) 0 q) =ᵐ[mu]
        fun q => chi q • (IX x : XT) 0 q) →
      (∀ (b : Core) (x : X),(IX x : XT) = jet b →
        ∃ bchi : Core,bchi.val.val = (fun q => chi q • b.val.val q) ∧
          (IX (M x) : XT) = jet bchi) →
      IsCompactOperator Jsharp →
      Pref.comp M = MY.comp Pref + Dcut.comp Jsharp →
      (∀ y : H,(fun q => nativeRead (IY (MY y)) q) =ᵐ[mu]
        fun q => chi q • nativeRead (IY y) q) →
    ∀ (Kref : X →L[ℝ] H),IsCompactOperator Kref → Kref.comp M = MY.comp Kref →
    ∀ (value : X →L[ℝ] H) (Bsharp : Set P),
      (∀ x : X,(fun q => value (M x) q) =ᵐ[mu] fun q => chi q • value x q) →
      (∀ y : H,(fun q => MY y q) =ᵐ[mu] fun q => chi q • y q) →
      (∀ x : X,(fun q => Jsharp x q) =ᵐ[mu] Bsharp.indicator (fun q => value x q)) →
    ∃ (Pi : ULift.{v} actualRieszFirstBodyGraph →L[ℝ] ULift.{v} PeriodicBodyL2)
      (Ai Bi : ULift.{v} PeriodicBodyL2 →L[ℝ] ULift.{v} actualRieszFirstBodyGraph)
      (sIn : X →L[ℝ] ULift.{v} actualRieszFirstBodyGraph)
      (sOut : ULift.{v} actualRieszFirstBodyGraph →L[ℝ] X)
      (tIn : H →L[ℝ] ULift.{v} PeriodicBodyL2)
      (tOut : ULift.{v} PeriodicBodyL2 →L[ℝ] H)
      (readL : ULift.{v} actualRieszFirstBodyGraph →L[ℝ] H)
      (readN : ULift.{v} PeriodicBodyL2 →L[ℝ] H)
      (Jh : ULift.{v} actualRieszFirstBodyGraph →L[ℝ] H)
      (Dg : H →L[ℝ] ULift.{v} PeriodicBodyL2),
      LocalRows mu value (Pref+Kref) chi Bsharp Pi sIn sOut tIn tOut readL readN
        Jsharp Jh Dg Dcut ∧
      IsCompactOperator (ContinuousLinearMap.id ℝ (ULift.{v} actualRieszFirstBodyGraph)-Ai.comp Pi) ∧
      IsCompactOperator (ContinuousLinearMap.id ℝ (ULift.{v} PeriodicBodyL2)-Pi.comp Bi) := by
  classical
  obtain ⟨delta,hDelta,hDelta16,hPacket⟩ :=
    same_retained_axis_atoms_supply_the_actual_compact_gluing_packet.{u,v}
  refine ⟨delta,hDelta,hDelta16,?_⟩
  intro K disk nu omega S hFrame hNu hGeom hP G P
  letI := G.ambientT2
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace P := borel P
  intro mu H XT YT Core jet nativeRead hWeight hInverse hPositive isR hRegular
    endRegion hOpen hRegion SX hSX TY hTY X _ _ IX IY targetFrame hTargetFrame
    Pref hPref chi hAxis M MY Dcut Jsharp hMZero hMCore hJsharp hCommutator hMY
    Kref hKref hKLocal value Bsharp hMValue hMYValue hJValue
  obtain ⟨BS,Rnative,R,T,N,Pper,Ai,Bi,_hNative,_hInSource,hRBS,_hMYNT,hNTMY,
      _hHilbert,_hSsquare,_hTsquare,hLeft,hRight,hJc,_hJRc,_hCorrection,
      _hEX,_hEY,hCompX,hCompY⟩ :=
    hPacket S hFrame hNu hGeom hP hWeight hInverse hPositive isR hRegular
      endRegion hOpen hRegion SX hSX TY hTY X IX IY targetFrame hTargetFrame
      Pref hPref chi hAxis M MY Dcut Jsharp hMZero hMCore hJsharp hCommutator hMY
      Kref hKref hKLocal
  let Pi0 := Pper + T.comp (Kref.comp R)
  have hRows := actual_return_and_same_cutoff_rows_make_the_local_slot
    mu value (Pref+Kref) chi Bsharp M MY BS R T N Pi0 Jsharp Dcut
      hMValue hMYValue hRBS hNTMY hLeft hRight hJc hJValue
  let ex : ULift.{v} actualRieszFirstBodyGraph ≃L[ℝ] actualRieszFirstBodyGraph :=
    ContinuousLinearEquiv.ulift
  let ey : ULift.{v} PeriodicBodyL2 ≃L[ℝ] PeriodicBodyL2 := ContinuousLinearEquiv.ulift
  have hLifted := same_local_rows_transport_by_the_given_equivalences
    mu value (Pref+Kref) chi Bsharp Pi0 BS (M.comp R) (T.comp MY) (MY.comp N)
      (value.comp R) N Jsharp (Jsharp.comp R) (T.comp Dcut) Dcut hRows ex ey
  have hDefects := same_two_compact_defects_transport_by_the_given_equivalences
    Pi0 Ai Bi hCompX hCompY ex ey
  refine ⟨ey.symm.toContinuousLinearMap.comp (Pi0.comp ex.toContinuousLinearMap),
    ex.symm.toContinuousLinearMap.comp (Ai.comp ey.toContinuousLinearMap),
    ex.symm.toContinuousLinearMap.comp (Bi.comp ey.toContinuousLinearMap),
    ex.symm.toContinuousLinearMap.comp BS,(M.comp R).comp ex.toContinuousLinearMap,
    ey.symm.toContinuousLinearMap.comp (T.comp MY),(MY.comp N).comp ey.toContinuousLinearMap,
    (value.comp R).comp ex.toContinuousLinearMap,N.comp ey.toContinuousLinearMap,
    (Jsharp.comp R).comp ex.toContinuousLinearMap,ey.symm.toContinuousLinearMap.comp (T.comp Dcut),
    hLifted,hDefects.2.2.1,hDefects.2.2.2⟩

#print axioms same_actual_retained_axis_packet_supplies_the_public_local_rows
end KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002ActualAxisLocalSlot
end -- close the component noncomputable section
end IsolatedActualAxisLocalSlot

/- Original component: new_ordinary_return/src/KnotHolonomy/ProofExecution20261113/OriginalASDMeasuredPRO002ActualOrdinaryLocalSlot.lean
   SHA-256: 143fe0a66ee901aa194784bf013434c345d50474231d458b93aee36cfabf094e -/
section IsolatedActualOrdinaryLocalSlot
noncomputable section
open Set Function Filter MeasureTheory Manifold Bundle ContinuousLinearMap
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalASDLinearizationToNativeFredholm OriginalASDDataToCoulombQuotient
open OriginalASDSelectedSourceUsesItsActualFrames
open OriginalASDRegularSourcePRO002RealizationNativeSubmodules
open OriginalASDRegularSourcePRO002RealizationNativeTargetDimension
open OriginalASDRegularSourcePRO002NativeBodyFullRankRead
open OriginalASDRegularSourcePRO002NativeBodyPeriodicRead
open OriginalASDRegularSourcePRO002BodyFirstGraphEquivalence
open OriginalASDRegularSourcePRO002ActualPeriodicFirstCommutator
open OriginalASDRegularSourcePRO002HigherOrdinaryTwelveCoordinates
open OriginalASDRegularSourcePRO002HigherFullAxisSignedPrincipal
open OriginalASDRegularSourcePRO002HigherFullAxisSignedCoefficientExtension
open OriginalASDRegularSourcePRO002HigherOrdinarySmoothReferenceGain (referenceCovariantMatrix)
open OriginalASDRegularSourcePRO002OrdinaryAnchoredHomRead
open OriginalASDRegularSourcePRO002OrdinaryHomCoordinates
open OriginalASDRegularSourcePRO002OrdinaryAffineHomRead
open OriginalASDRegularSourcePRO002OrdinaryAffineTangentReturn
open OriginalASDRegularSourcePRO002OrdinaryAffineMeasure
open OriginalASDRegularSourcePRO002OrdinaryRestrictedPeriodicRead
open OriginalASDRegularSourcePRO002OrdinaryActualCutoffPhysicalSupport
open OriginalASDRegularSourcePRO002OrdinaryActualReadIdentification
open OriginalASDRegularSourcePRO002OrdinaryActualPartitionLeftEstimates
open OriginalASDRegularSourcePRO002OrdinaryCompactHilbertRemainder
open OriginalASDMeasuredPRO002SignedOrdinaryCompletedRows
open OriginalASDMeasuredPRO002SignedTargetCoordinates
open OriginalASDMeasuredPRO002ActualSignedTargetTensors
open OriginalASDMeasuredPRO002ActualAffineTargetRead
open OriginalASDMeasuredPRO002OrdinaryTensorChartReturn
open OriginalASDMeasuredPRO002ActualOrdinarySignedTargetReturn
open OriginalASDMeasuredPRO002OrdinaryTargetPhysicalRead
open OriginalASDMeasuredPRO002OrdinaryTargetSquareProduct
open OriginalASDMeasuredPRO002OrdinaryTargetCompositions
open OriginalASDMeasuredPRO002OrdinaryTargetReverseIdentification
open OriginalASDMeasuredPRO002OrdinaryActualReferenceForward
open OriginalASDMeasuredPRO002OrdinaryActualReferenceReverse
open OriginalASDMeasuredPRO002OrdinaryActualSourceRoundtrip
open OriginalASDMeasuredPRO002OrdinaryPhysicalSourceRead
open OriginalASDMeasuredPRO002OrdinaryBodyNativeMaps
open OriginalASDMeasuredPRO002ActualRetainedOrdinaryOuterCutoff
open Pro002V004.OriginalSignedNativeCompactLeftBound
open scoped Topology ContDiff Manifold ENNReal BigOperators InnerProductSpace Matrix.Norms.Elementwise
open private color_dimension from
  KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002NativeBodyFullRankRead
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8192
set_option maxHeartbeats 18000000
set_option synthInstance.maxHeartbeats 400000

open OriginalASDMeasuredPRO002ActualRetainedOrdinaryFullPacket
open Pro002V004.OriginalActualCutoffLocalSlot

namespace KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002ActualOrdinaryLocalSlot
universe u v
open OriginalASDRegularSourcePRO002RealizationDifferentialRows
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : NormedAddCommGroup BodyHom := ContinuousLinearMap.toNormedAddCommGroup
local instance : NormedSpace ℝ BodyHom := ContinuousLinearMap.toNormedSpace

/-- The same original ordinary packet supplies the public local rows on
its retained affine cell. All maps, sharp reads, square cutoffs and both
compact defects are transported together to the public carrier universe. -/
theorem same_actual_retained_ordinary_packet_supplies_the_public_local_rows :
    ∃ delta > (0 : ℝ), delta < 1/16 ∧
    ∀ {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
      (S : ASDSetup.Raw.{u} disk nu omega) (hFrame : ActualSourceFrameReads S)
      (hGeom : S.GeometryConditions) (hNu : nu ≠ 0),
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : MeasurableSpace P := borel P
    let mu := S.measure
    let H := Lp (EuclideanSpace ℝ (Fin 12)) 2 mu
    let XT := ASDLinearization.SourceSpace mu 1
    let YT := ASDLinearization.TargetSpace mu 1
    let Core := ASDLinearization.InputCore S.bundle S.adjoint S.atlas S.metricData.metric
      mu S.reference S.nativeAdjoint 1
    let jet := ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric mu
      S.reference.val.val S.nativeAdjoint 1 1
    let nativeRead := fun (y : YT) (q : P) => WithLp.toLp 2
      ((WithLp.ofLp y).1 0 q,(WithLp.ofLp y).2 0 q)
    ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ S.weight → (∀ q,0 < S.weight q) →
    ∀ (anchor : P) (L : Model 4 ≃L[ℝ] Model 4),
    let e := extChartAt (𝓡 4) anchor
    let coord := fun z : Model 4 => e anchor+L z
    let qMap := fun z : Model 4 => e.symm (coord z)
    let dir := fun (z : Model 4) (i : Fin 4) =>
      mfderiv (𝓡 4) (𝓡 4) qMap z (EuclideanSpace.single i (1 : ℝ))
    let gram : Model 4 → Matrix (Fin 4) (Fin 4) ℝ := fun z i j =>
      S.metricData.metric.tensor (qMap z) (dir z i) (dir z j)
    let frameMat : Model 4 → Matrix (Fin 4) (Fin 4) ℝ := fun z i j =>
      (ASDGeometry.tangentCoordinates G (qMap z) (dir z j)).ofLp i
    ∀ (Uhat : Set (Model 4)), IsOpen Uhat → IsCompact (closure Uhat) →
      closure Uhat ⊆ coord ⁻¹' AdjointTensorChartReadout.chartDomain S.bundle S.adjoint anchor →
      closure Uhat ⊆ physicalOpenBox →
      (∀ z ∈ closure Uhat,(gram z).PosDef ∧
        (∀ i j : Fin 4, |(1 : Matrix (Fin 4) (Fin 4) ℝ) i j-(gram z)⁻¹ i j| ≤ delta) ∧
        ASDGeometry.volumeCoefficient G S.metricData.metric (qMap z) * (frameMat z).det =
          Real.sqrt (gram z).det) →
    ∀ (O Kc : Set (Model 4)), IsOpen O → IsCompact (closure O) → closure O ⊆ Uhat →
      IsCompact Kc → Kc ⊆ O →
    ∀ (chi : P → ℝ), ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ chi → tsupport chi ⊆ qMap '' Kc →
    ∀ (SX : Submodule ℝ XT)
      (hSX : (SX : Set XT) = ASDLinearization.SourceSet S.bundle S.adjoint S.atlas
        S.metricData.metric mu S.reference S.nativeAdjoint 1)
      (TY : Submodule ℝ YT)
      (hTY : (TY : Set YT) = ASDLinearization.TargetSet S.bundle S.adjoint S.atlas
        S.metricData.metric mu S.reference S.nativeAdjoint 1)
      (X : Type v) [NormedAddCommGroup X] [NormedSpace ℝ X]
      (IX : X ≃L[ℝ] SX) (IY : H ≃L[ℝ] TY)
      (targetFrame : P → EuclideanSpace ℝ (Fin 12) →ₗᵢ[ℝ] NativePointRows),
      (∀ y : H,nativeRead (IY y) =ᵐ[mu] fun q => targetFrame q (y q)) →
    ∀ (Pref : X →L[ℝ] H),
      ASDLinearization.Realizes S.bundle S.adjoint S.atlas S.metricData.metric
        mu S.reference S.nativeAdjoint 1 S.weight 0 SX TY
        (IY.toContinuousLinearMap.comp (Pref.comp IX.symm.toContinuousLinearMap)) →
    ∀ (M : X →L[ℝ] X) (MY Dcut : H →L[ℝ] H) (Jsharp : X →L[ℝ] H),
      (∀ x : X,(fun q => (IX (M x) : XT) 0 q) =ᵐ[mu]
        fun q => chi q • (IX x : XT) 0 q) →
      (∀ (b : Core) (x : X),(IX x : XT) = jet b →
        ∃ bchi : Core,bchi.val.val = (fun q => chi q • b.val.val q) ∧
          (IX (M x) : XT) = jet bchi) →
      IsCompactOperator Jsharp →
      Pref.comp M = MY.comp Pref+Dcut.comp Jsharp →
      (∀ y : H,nativeRead (IY (MY y)) =ᵐ[mu]
        fun q => chi q • nativeRead (IY y) q) →
    ∀ (Kref : X →L[ℝ] H),IsCompactOperator Kref → Kref.comp M = MY.comp Kref →
    ∀ (value : X →L[ℝ] H) (Bsharp : Set P),
      (∀ x : X,(fun q => value (M x) q) =ᵐ[mu] fun q => chi q • value x q) →
      (∀ y : H,(fun q => MY y q) =ᵐ[mu] fun q => chi q • y q) →
      (∀ x : X,(fun q => Jsharp x q) =ᵐ[mu] Bsharp.indicator (fun q => value x q)) →
    ∃ (Pi : ULift.{v} actualRieszFirstBodyGraph →L[ℝ] ULift.{v} PeriodicBodyL2)
      (Ai Bi : ULift.{v} PeriodicBodyL2 →L[ℝ] ULift.{v} actualRieszFirstBodyGraph)
      (sIn : X →L[ℝ] ULift.{v} actualRieszFirstBodyGraph)
      (sOut : ULift.{v} actualRieszFirstBodyGraph →L[ℝ] X)
      (tIn : H →L[ℝ] ULift.{v} PeriodicBodyL2)
      (tOut : ULift.{v} PeriodicBodyL2 →L[ℝ] H)
      (readL : ULift.{v} actualRieszFirstBodyGraph →L[ℝ] H)
      (readN : ULift.{v} PeriodicBodyL2 →L[ℝ] H)
      (Jh : ULift.{v} actualRieszFirstBodyGraph →L[ℝ] H)
      (Dg : H →L[ℝ] ULift.{v} PeriodicBodyL2),
      LocalRows mu value (Pref+Kref) chi Bsharp Pi sIn sOut tIn tOut readL readN
        Jsharp Jh Dg Dcut ∧
      IsCompactOperator (ContinuousLinearMap.id ℝ (ULift.{v} actualRieszFirstBodyGraph)-Ai.comp Pi) ∧
      IsCompactOperator (ContinuousLinearMap.id ℝ (ULift.{v} PeriodicBodyL2)-Pi.comp Bi) := by
  classical
  obtain ⟨delta,hDelta,hDelta16,hPacket⟩ :=
    same_retained_ordinary_atoms_supply_the_actual_compact_gluing_packet.{u,v}
  refine ⟨delta,hDelta,hDelta16,?_⟩
  intro K disk nu omega S hFrame hGeom hNu G P
  letI := G.ambientT2
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace P := borel P
  intro mu H XT YT Core jet nativeRead hWeight hPositive anchor L e coord qMap dir gram
    frameMat Uhat hUhat hCompactUhat hChartUhat hBoxUhat hCell O Kc hO hCompactO hOUhat
    hKc hKO chi hChi hChiSupport SX hSX TY hTY X _ _ IX IY targetFrame hTargetFrame
    Pref hPref M MY Dcut Jsharp hMZero hMCore hJsharp hCommutator hMY Kref hKref hKLocal
    value Bsharp hMValue hMYValue hJValue
  obtain ⟨BS,Rnative,R,T,N,Pper,Ai,Bi,_hNative,_hInSource,hRBS,_hMYNT,hNTMY,
      _hHilbert,_hSsquare,_hTsquare,hLeft,hRight,hJc,_hJRc,_hCorrection,
      _hEX,_hEY,hCompX,hCompY⟩ :=
    hPacket S hFrame hGeom hNu hWeight hPositive anchor L Uhat hUhat hCompactUhat
      hChartUhat hBoxUhat hCell O Kc hO hCompactO hOUhat hKc hKO chi hChi hChiSupport
      SX hSX TY hTY X IX IY targetFrame hTargetFrame Pref hPref M MY Dcut Jsharp
      hMZero hMCore hJsharp hCommutator hMY Kref hKref hKLocal
  let Pi0 := Pper + T.comp (Kref.comp R)
  have hRows := actual_return_and_same_cutoff_rows_make_the_local_slot
    mu value (Pref+Kref) chi Bsharp M MY BS R T N Pi0 Jsharp Dcut
      hMValue hMYValue hRBS hNTMY hLeft hRight hJc hJValue
  let ex : ULift.{v} actualRieszFirstBodyGraph ≃L[ℝ] actualRieszFirstBodyGraph :=
    ContinuousLinearEquiv.ulift
  let ey : ULift.{v} PeriodicBodyL2 ≃L[ℝ] PeriodicBodyL2 := ContinuousLinearEquiv.ulift
  have hLifted := same_local_rows_transport_by_the_given_equivalences
    mu value (Pref+Kref) chi Bsharp Pi0 BS (M.comp R) (T.comp MY) (MY.comp N)
      (value.comp R) N Jsharp (Jsharp.comp R) (T.comp Dcut) Dcut hRows ex ey
  have hDefects := same_two_compact_defects_transport_by_the_given_equivalences
    Pi0 Ai Bi hCompX hCompY ex ey
  refine ⟨ey.symm.toContinuousLinearMap.comp (Pi0.comp ex.toContinuousLinearMap),
    ex.symm.toContinuousLinearMap.comp (Ai.comp ey.toContinuousLinearMap),
    ex.symm.toContinuousLinearMap.comp (Bi.comp ey.toContinuousLinearMap),
    ex.symm.toContinuousLinearMap.comp BS,(M.comp R).comp ex.toContinuousLinearMap,
    ey.symm.toContinuousLinearMap.comp (T.comp MY),(MY.comp N).comp ey.toContinuousLinearMap,
    (value.comp R).comp ex.toContinuousLinearMap,N.comp ey.toContinuousLinearMap,
    (Jsharp.comp R).comp ex.toContinuousLinearMap,ey.symm.toContinuousLinearMap.comp (T.comp Dcut),
    hLifted,hDefects.2.2.1,hDefects.2.2.2⟩

#print axioms same_actual_retained_ordinary_packet_supplies_the_public_local_rows
end KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002ActualOrdinaryLocalSlot
end
end IsolatedActualOrdinaryLocalSlot

/- Original component: new_full_cylinder/src/KnotHolonomy/ProofExecution20261113/OriginalASDMeasuredPRO002ActualBodyInnerStripEstimate.lean
   SHA-256: e8d2a37d54f7aa0dc53fbee0893c43b0cf8f14ee48f9c69bd8a06651467c24e4 -/
/- The same construction additionally retains its literal end profile; see the profile propagation manifest. -/
section IsolatedActualBodyInnerStripEstimate
noncomputable section
open Set Function Filter MeasureTheory Manifold Bundle ContinuousLinearMap
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalASDSelectedSourceUsesItsActualFrames
open OriginalASDRegularSourcePRO002NativeBodyPeriodicRead
open OriginalASDRegularSourcePRO002OrdinaryAxisRetainedGeometry
open OriginalASDRegularSourcePRO002RealizationDifferentialRows
open OriginalASDRegularSourcePRO002OrdinaryCompactHilbertRemainder
open OriginalASDMeasuredPRO002ActualRetainedAxisCompactLeftBound
open OriginalASDMeasuredPRO002ActualRetainedAxisWindowMonotonicity
open OriginalASDMeasuredPRO002ActualRetainedRefinedNativeCutoffs
open OriginalASDMeasuredPRO002ActualRetainedRefinedNativeCutoffsWithEndProfile
open OriginalASDMeasuredPRO002GivenOrdinaryCompactLeftEstimate
open OriginalASDMeasuredPRO002GivenEndNonempty
open Pro002V004.OriginalRetainedBodyCompactReferenceEstimate
open scoped Topology ContDiff Manifold ENNReal BigOperators Matrix.Norms.Elementwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8192
set_option maxHeartbeats 10000000
set_option synthInstance.maxHeartbeats 300000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002ActualBodyInnerStripEstimate
universe u v

/-- One numerical minimum is chosen before any refinement. The actual axis
and supplied ordinary cells produce one original scalar-square partition,
all native cutoffs, and one reference estimate on both original inner end
strips. The source norm and every original IX/IY/value/frame remain fixed. -/
theorem same_actual_body_partition_controls_both_original_inner_strips :
    ∃ deltaAxis > (0 : ℝ),deltaAxis < 1/16 ∧
    ∀ {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk nu omega) (hFrame : ActualSourceFrameReads S)
    (hNu : 0 < nu) (hGeom : S.GeometryConditions),
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientT2
    letI := G.ambientSecondCountable
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : MeasurableSpace P := borel P
    let mu := S.measure
    let H := Lp (EuclideanSpace ℝ (Fin 12)) 2 mu
    let XT := ASDLinearization.SourceSpace mu 1
    let YT := ASDLinearization.TargetSpace mu 1
    let Core := ASDLinearization.InputCore S.bundle S.adjoint S.atlas S.metricData.metric
      mu S.reference S.nativeAdjoint 1
    let jet := ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric mu
      S.reference.val.val S.nativeAdjoint 1 1
    let nativeRead := fun (y : YT) (p : P) => WithLp.toLp 2
      ((WithLp.ofLp y).1 0 p,(WithLp.ofLp y).2 0 p)
    ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ S.weight → (∀ p,0 < S.weight p) →
    ∀ (SX : Submodule ℝ XT) (TY : Submodule ℝ YT)
      (hSX : (SX : Set XT) = ASDLinearization.SourceSet S.bundle S.adjoint S.atlas
        S.metricData.metric mu S.reference S.nativeAdjoint 1)
      (hTY : (TY : Set YT) = ASDLinearization.TargetSet S.bundle S.adjoint S.atlas
        S.metricData.metric mu S.reference S.nativeAdjoint 1)
      (X : Type v) [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
      (IX : X ≃L[ℝ] SX) (IY : H ≃L[ℝ] TY) (value : X →L[ℝ] H)
      (sourceIndex : CovariantSobolev.JetIndex (n := 4)
        (r := ASDDomains.coefficientDimension) 1 0 ≃ Fin 12)
      (targetFrame : P → EuclideanSpace ℝ (Fin 12) →ₗᵢ[ℝ] NativePointRows),
      Function.Injective value →
      (∀ x : X,(fun p => value x p) =ᵐ[mu] fun p =>
        (WithLp.toLp 2 (fun j : Fin 12 => ((IX x : XT) 0 p) (sourceIndex.symm j)) :
          EuclideanSpace ℝ (Fin 12))) →
      (∀ y : H,nativeRead (IY y) =ᵐ[mu] fun p => targetFrame p (y p)) →
    ∀ (isR : Bool → Prop),
      KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S isR →
    ∀ (endRegion : Bool → Set P) (r : Bool → P → ℝ),
      (∀ e,IsOpen (endRegion e)) →
      (∀ e p,p ∈ endRegion e ↔
        ∃ (z : UnitS3 × Completion.PositiveTime)
          (hz : ASDGeometry.openEndMap (d := disk) e z ∉ Set.range (Completion.surfaceMap disk)),
          1 < z.2.val ∧ ASDGeometry.endPoint G e z hz = p) →
      (∀ (e : Bool) (z : UnitS3 × Completion.PositiveTime)
        (hz : ASDGeometry.openEndMap (d := disk) e z ∉ Set.range (Completion.surfaceMap disk)),
        1 < z.2.val → r e (ASDGeometry.endPoint G e z hz) = z.2.val) →
    Disjoint (endRegion false) (endRegion true) →
    ∀ (Pref : X →L[ℝ] H),
      ASDLinearization.Realizes S.bundle S.adjoint S.atlas S.metricData.metric
        mu S.reference S.nativeAdjoint 1 S.weight 0 SX TY
        (IY.toContinuousLinearMap.comp (Pref.comp IX.symm.toContinuousLinearMap)) →
    ∃ deltaOrdinary > (0 : ℝ),
    ∀ (delta : ℝ),0 < delta → delta ≤ deltaAxis → delta ≤ deltaOrdinary →
    ∀ (L : P → Model 4 ≃L[ℝ] Model 4) (Uhat : P → Set (Model 4)),
      (∀ a : P,
        let c := extChartAt (𝓡 4) a
        let coord := fun z : Model 4 => c a+L a z
        let qMap := fun z : Model 4 => c.symm (coord z)
        let dir := fun (z : Model 4) (i : Fin 4) =>
          mfderiv (𝓡 4) (𝓡 4) qMap z (EuclideanSpace.single i 1)
        let gram : Model 4 → Matrix (Fin 4) (Fin 4) ℝ := fun z i j =>
          S.metricData.metric.tensor (qMap z) (dir z i) (dir z j)
        IsOpen (Uhat a) ∧ (0 : Model 4) ∈ Uhat a ∧ IsCompact (closure (Uhat a)) ∧
        closure (Uhat a) ⊆ coord ⁻¹' AdjointTensorChartReadout.chartDomain S.bundle S.adjoint a ∧
        closure (Uhat a) ⊆ physicalOpenBox ∧
        (∀ z ∈ Uhat a,coord z ∈ c.target) ∧
        ∀ z ∈ closure (Uhat a),(gram z).PosDef ∧ ‖gram z-1‖ < delta ∧
          ASDGeometry.volumeCoefficient S.completion S.metricData.metric (qMap z) *
            Matrix.det (fun i j : Fin 4 =>
              (ASDGeometry.tangentCoordinates S.completion (qMap z) (dir z j)).ofLp i) =
                Real.sqrt (Matrix.det (gram z))) →
    ∃ (q : ℕ) (V : Fin q → Set P) (chi : (Fin q ⊕ Bool) → P → ℝ),
      (∀ j : Fin q,IsOpen (V j) ∧ IsCompact (closure ((fun p : P => p.val) '' V j))) ∧
      (∀ p : P,(∃ j : Fin q,p ∈ V j) ∨ p ∈ endRegion false ∨ p ∈ endRegion true) ∧
      (∀ i : Fin q ⊕ Bool,ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (chi i) ∧
        ∀ p : P,0 ≤ chi i p ∧ chi i p ≤ 1) ∧
      (∀ p : P,∑ i : Fin q ⊕ Bool,(chi i p)^2 = 1) ∧
      (∀ j : Fin q,tsupport (chi (.inl j)) ⊆ V j) ∧
      (∀ e : Bool,tsupport (chi (.inr e)) ⊆ endRegion e) ∧
      (∀ e p,p ∈ endRegion e → (3 : ℝ) ≤ r e p →
        chi (.inr e) p = 1 ∧ ∀ i : Fin q ⊕ Bool,i ≠ .inr e → chi i p = 0) ∧
      (∀ i : Fin q ⊕ Bool,ASDDomains.OrbifoldScalar S.bundle S.atlas (chi i)) ∧
      (∀ j : Fin q,
        ActualAxisCutoffOnRetainedCell S delta (chi (.inl j)) ∨
        ∃ (a : P) (O Kc : Set (Model 4)),
          IsOpen O ∧ IsCompact (closure O) ∧ closure O ⊆ Uhat a ∧
          IsCompact Kc ∧ Kc ⊆ O ∧ HasCompactSupport (chi (.inl j)) ∧
          tsupport (chi (.inl j)) ⊆
            (fun z : Model 4 => (extChartAt (𝓡 4) a).symm
              ((extChartAt (𝓡 4) a) a+L a z)) '' Kc) ∧
      (∀ e p,chi (.inr e) p ≠ 0 → p ∈ endRegion e ∧ 2 ≤ r e p) ∧
      (∀ (e : Bool) (p : P),p ∈ endRegion e →
        chi (.inr e) p = Real.sin ((Real.pi/2)*Real.smoothTransition (r e p-2))) ∧
    ∃ (B : Set P) (M : (Fin q ⊕ Bool) → X →L[ℝ] X)
      (MY Dcut : (Fin q ⊕ Bool) → H →L[ℝ] H)
      (Jsharp : (Fin q ⊕ Bool) → X →L[ℝ] H),
      MeasurableSet B ∧ IsCompact (closure ((fun p : P => p.val) '' B)) ∧
      (∀ (i : Fin q ⊕ Bool) (x : X),(fun p => value (M i x) p) =ᵐ[mu]
        fun p => chi i p • value x p) ∧
      (∀ (i : Fin q ⊕ Bool) (x : X),(fun p => (IX (M i x) : XT) 0 p) =ᵐ[mu]
        fun p => chi i p • (IX x : XT) 0 p) ∧
      (∀ (i : Fin q ⊕ Bool) (b : Core) (x : X),(IX x : XT) = jet b →
        ∃ bchi : Core,bchi.val.val = (fun p => chi i p • b.val.val p) ∧
          (IX (M i x) : XT) = jet bchi) ∧
      (∀ (i : Fin q ⊕ Bool) (y : H),(fun p => MY i y p) =ᵐ[mu]
        fun p => chi i p • y p) ∧
      (∀ (i : Fin q ⊕ Bool) (y : H),nativeRead (IY (MY i y)) =ᵐ[mu]
        fun p => chi i p • nativeRead (IY y) p) ∧
      (∑ i : Fin q ⊕ Bool,(M i).comp (M i)) = ContinuousLinearMap.id ℝ X ∧
      (∑ i : Fin q ⊕ Bool,(MY i).comp (MY i)) = ContinuousLinearMap.id ℝ H ∧
      (∀ i : Fin q ⊕ Bool,IsCompactOperator (Jsharp i) ∧
        (∀ x : X,(fun p => Jsharp i x p) =ᵐ[mu] B.indicator (fun p => value x p)) ∧
        Pref.comp (M i) = (MY i).comp Pref+(Dcut i).comp (Jsharp i)) ∧
      (∀ j : Fin q,SameOrdinaryCutoffHilbertLeftBounds Pref Pref (M (.inl j))) ∧
      ∃ Cg : ℝ,0 < Cg ∧ ∀ (e : Bool) (x : X),
        (∀ᵐ p ∂mu,value x p ≠ 0 → p ∈ endRegion e ∧ r e p < 2) →
        ‖x‖ ≤ Cg * (‖Pref x‖+‖value x‖) := by
  classical
  obtain ⟨deltaAxis,hDeltaAxis,hDeltaAxis16,hAxisLeft⟩ :=
    same_retained_axis_atoms_have_the_original_compact_Hilbert_left_bound.{u,v}
  refine ⟨deltaAxis,hDeltaAxis,hDeltaAxis16,?_⟩
  intro K disk nu omega S hFrame hNu hGeom G P
  letI := G.ambientT2
  letI := G.ambientSecondCountable
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace P := borel P
  letI : BorelSpace P := ⟨rfl⟩
  intro mu H XT YT Core jet nativeRead hWeight hPositive SX TY hSX hTY X _ _ _
    IX IY value sourceIndex targetFrame hInjective hValue hTargetFrame isR hRegular
    endRegion r hOpen hRegion hR hDisjoint Pref hPref
  obtain ⟨_hEnd,_hPositive,_hWeight,hInverse,_hOrders⟩ :=
    OriginalASDRegularSourcePRO002Realizations.regular_source_has_the_actual_all_order_weight_and_reciprocal_bounds
      S hGeom isR hRegular endRegion hOpen hRegion
  have hP : Nonempty P :=
    (same_given_actual_end_charts_supply_points_in_the_original_complement
      S hGeom endRegion r hOpen hRegion hR).1
  obtain ⟨deltaOrdinary,hDeltaOrdinary,hOrdinaryLeft⟩ :=
    same_given_ordinary_cell_has_the_original_uncut_compact_Hilbert_left_bound
      S hGeom hWeight hPositive
  refine ⟨deltaOrdinary,hDeltaOrdinary,?_⟩
  intro delta hDelta hAxisWindow hOrdinaryWindow L Uhat hOrdinaryCells
  have hDelta16 : delta < 1/16 := lt_of_le_of_lt hAxisWindow hDeltaAxis16
  have hCells : ∀ a : P,IsOpen (Uhat a) ∧ (0 : Model 4) ∈ Uhat a ∧
      ∀ z ∈ Uhat a,(extChartAt (𝓡 4) a) a+L a z ∈ (extChartAt (𝓡 4) a).target := by
    intro a
    exact ⟨(hOrdinaryCells a).1,(hOrdinaryCells a).2.1,
      (hOrdinaryCells a).2.2.2.2.2.1⟩
  obtain ⟨q,V,chi,hV,hCover,hChi,hSquare,hBody,hEnd,hTail,hOrb,hKinds,hEndStart,hEndProfile,
      B,M,MY,Dcut,Jsharp,hB,hBC,hM,hNativeZero,hMCore,hMY,hNativeTarget,hMapSum,hYMapSum,hSharp⟩ :=
    same_refined_physical_partition_preserves_its_original_end_profile_and_native_maps
      S hFrame hNu hGeom delta hDelta hDelta16 hWeight hPositive
      SX TY hSX hTY X IX IY value sourceIndex targetFrame hInjective hValue hTargetFrame
      isR hRegular endRegion r hOpen hRegion hR Pref hPref L Uhat hCells
  have hLocal (j : Fin q) : SameOrdinaryCutoffHilbertLeftBounds Pref Pref (M (.inl j)) := by
    rcases hKinds j with hAxis | hOrdinary
    · have hAxisLarge := same_retained_axis_cutoff_obeys_every_larger_inverse_bound
        S delta deltaAxis hAxisWindow (chi (.inl j)) hAxis
      exact hAxisLeft S hFrame hNu hGeom hP hWeight hInverse hPositive isR hRegular
        endRegion hOpen hRegion SX hSX TY hTY X IX IY targetFrame hTargetFrame
        Pref hPref (chi (.inl j)) hAxisLarge (M (.inl j)) (MY (.inl j))
        (Dcut (.inl j)) (Jsharp (.inl j)) (hNativeZero (.inl j)) (hMCore (.inl j))
        (hSharp (.inl j)).1 (hSharp (.inl j)).2.2
    · obtain ⟨a,O,Kc,hO,hCompactO,hOUhat,hKc,hKO,_hCompactChi,hChiSupport⟩ := hOrdinary
      obtain ⟨hUhat,_hZero,hCompactUhat,hChartUhat,hBoxUhat,_hTarget,hGram⟩ := hOrdinaryCells a
      have hGramLeft := fun z hz =>
        And.intro (hGram z hz).1 (And.intro
          (lt_of_lt_of_le (hGram z hz).2.1 hOrdinaryWindow) (hGram z hz).2.2)
      exact hOrdinaryLeft a (L a) (Uhat a) hUhat hCompactUhat hChartUhat hBoxUhat hGramLeft
        O Kc hO hCompactO hOUhat hKc hKO (chi (.inl j)) (hChi (.inl j)).1 hChiSupport
        SX TY X IX IY Pref hPref (M (.inl j)) (MY (.inl j)) (Dcut (.inl j))
        (Jsharp (.inl j)) (hMCore (.inl j)) (hSharp (.inl j)).1 (hSharp (.inl j)).2.2
  have hSum (x : X) : ∑ i : Fin q ⊕ Bool,M i (M i x) = x := by
    have h := congrArg (fun T : X →L[ℝ] X => T x) hMapSum
    simpa only [ContinuousLinearMap.sum_apply,ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply] using h
  have hStrip := same_retained_body_compact_bounds_control_both_original_inner_strips
    mu q endRegion r chi hDisjoint hEndStart Pref value hInjective M hM hSum hLocal
  exact ⟨q,V,chi,hV,hCover,hChi,hSquare,hBody,hEnd,hTail,hOrb,hKinds,hEndStart,hEndProfile,
    B,M,MY,Dcut,Jsharp,hB,hBC,hM,hNativeZero,hMCore,hMY,hNativeTarget,hMapSum,hYMapSum,
    hSharp,hLocal,hStrip⟩

#print axioms same_actual_body_partition_controls_both_original_inner_strips
end KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002ActualBodyInnerStripEstimate
end -- close the component noncomputable section
end IsolatedActualBodyInnerStripEstimate

/- Original component: new_ordinary_return/src/KnotHolonomy/ProofExecution20261113/OriginalASDMeasuredPRO002ActualBodyLocalSlots.lean
   SHA-256: 9a88212e4a485d595f80381c92b5edf7ffe570990897c61c1dfec4c41bd9f655 -/
section IsolatedActualBodyLocalSlots
noncomputable section
open Set Function Filter MeasureTheory Manifold Bundle ContinuousLinearMap
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalASDSelectedSourceUsesItsActualFrames
open OriginalASDRegularSourcePRO002NativeBodyPeriodicRead
open OriginalASDRegularSourcePRO002BodyFirstGraphEquivalence
open OriginalASDRegularSourcePRO002ActualPeriodicFirstCommutator
open OriginalASDRegularSourcePRO002OrdinaryAxisRetainedGeometry
open OriginalASDRegularSourcePRO002RealizationDifferentialRows
open OriginalASDMeasuredPRO002ActualAxisLocalSlot
open OriginalASDMeasuredPRO002ActualOrdinaryLocalSlot
open OriginalASDMeasuredPRO002ActualRegularReferenceDifferenceCutoff
open OriginalASDMeasuredPRO002ActualRetainedAxisWindowMonotonicity
open OriginalASDMeasuredPRO002GivenEndNonempty
open Pro002V004.OriginalActualCutoffLocalSlot
open scoped Topology ContDiff Manifold ENNReal BigOperators Matrix.Norms.Elementwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8192
set_option maxHeartbeats 12000000
set_option synthInstance.maxHeartbeats 300000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002ActualBodyLocalSlots
open OriginalASDRegularSourcePRO002OrdinaryCompactHilbertRemainder
universe u v
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

/-- Choose the common numerical packet threshold before the ordinary
family or its finite refinement. Every retained body atom then supplies
actual local rows on the same public carriers. The original partition,
native multipliers and sharp factors are inputs from its already proved
native construction. Locality of the frozen/reference difference is
derived from the original realizations; no local inverse or local row is
assumed. The final operator in every local row is exactly the supplied P0. -/
theorem same_retained_body_family_supplies_all_actual_local_rows :
    ∃ deltaBody > (0 : ℝ),deltaBody < 1/16 ∧
    ∀ {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
      (S : ASDSetup.Raw.{u} disk nu omega) (hFrame : ActualSourceFrameReads S)
      (hNu : 0 < nu) (hGeom : S.GeometryConditions),
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : MeasurableSpace P := borel P
    let mu := S.measure
    let H := Lp (EuclideanSpace ℝ (Fin 12)) 2 mu
    let XT := ASDLinearization.SourceSpace mu 1
    let YT := ASDLinearization.TargetSpace mu 1
    let Core := ASDLinearization.InputCore S.bundle S.adjoint S.atlas S.metricData.metric
      mu S.reference S.nativeAdjoint 1
    let jet := ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric mu
      S.reference.val.val S.nativeAdjoint 1 1
    let nativeRead := fun (y : YT) (p : P) => WithLp.toLp 2
      ((WithLp.ofLp y).1 0 p,(WithLp.ofLp y).2 0 p)
    ∀ (isR : Bool → Prop),
      KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S isR →
    ∀ (endRegion : Bool → Set P) (r : Bool → P → ℝ),
      (∀ e,IsOpen (endRegion e)) →
      (∀ e p,p ∈ endRegion e ↔
        ∃ (z : UnitS3 × Completion.PositiveTime)
          (hz : ASDGeometry.openEndMap (d := disk) e z ∉ Set.range (Completion.surfaceMap disk)),
          1 < z.2.val ∧ ASDGeometry.endPoint G e z hz = p) →
      (∀ (e : Bool) (z : UnitS3 × Completion.PositiveTime)
        (hz : ASDGeometry.openEndMap (d := disk) e z ∉ Set.range (Completion.surfaceMap disk)),
        1 < z.2.val → r e (ASDGeometry.endPoint G e z hz) = z.2.val) →
    ∀ (SX : Submodule ℝ XT) (TY : Submodule ℝ YT)
      (hSX : (SX : Set XT) = ASDLinearization.SourceSet S.bundle S.adjoint S.atlas
        S.metricData.metric mu S.reference S.nativeAdjoint 1)
      (hTY : (TY : Set YT) = ASDLinearization.TargetSet S.bundle S.adjoint S.atlas
        S.metricData.metric mu S.reference S.nativeAdjoint 1)
      (X : Type v) [NormedAddCommGroup X] [NormedSpace ℝ X]
      (IX : X ≃L[ℝ] SX) (IY : H ≃L[ℝ] TY)
      (targetFrame : P → EuclideanSpace ℝ (Fin 12) →ₗᵢ[ℝ] NativePointRows),
      (∀ y : H,nativeRead (IY y) =ᵐ[mu] fun p => targetFrame p (y p)) →
    ∀ (a : ASDAdjoint.CovariantTensor S.bundle 1)
      (aHigher : ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric
        mu S.reference.val.val S.nativeAdjoint 1 S.order),
      ASDDomains.PhysicalRealization S.bundle S.adjoint S.atlas S.metricData.metric
        mu S.reference.val.val S.nativeAdjoint 1 S.order S.weight aHigher a →
    ∀ (freeze : P → ℝ),ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ freeze →
      (∀ p,0 ≤ freeze p ∧ freeze p ≤ 1) →
    ∀ (P0 Pref Kref : X →L[ℝ] H),
      ASDLinearization.Realizes S.bundle S.adjoint S.atlas S.metricData.metric
        mu S.reference S.nativeAdjoint 1 S.weight (fun p => freeze p • a p) SX TY
        (IY.toContinuousLinearMap.comp (P0.comp IX.symm.toContinuousLinearMap)) →
      ASDLinearization.Realizes S.bundle S.adjoint S.atlas S.metricData.metric
        mu S.reference S.nativeAdjoint 1 S.weight 0 SX TY
        (IY.toContinuousLinearMap.comp (Pref.comp IX.symm.toContinuousLinearMap)) →
      Kref = P0-Pref → IsCompactOperator Kref →
    ∀ (delta : ℝ),0 < delta → delta ≤ deltaBody →
    ∀ (L : P → Model 4 ≃L[ℝ] Model 4) (Uhat : P → Set (Model 4)),
      (∀ anchor : P,
        let e := extChartAt (𝓡 4) anchor
        let coord := fun z : Model 4 => e anchor+L anchor z
        let qMap := fun z : Model 4 => e.symm (coord z)
        let dir := fun (z : Model 4) (i : Fin 4) =>
          mfderiv (𝓡 4) (𝓡 4) qMap z (EuclideanSpace.single i (1 : ℝ))
        let gram : Model 4 → Matrix (Fin 4) (Fin 4) ℝ := fun z i j =>
          S.metricData.metric.tensor (qMap z) (dir z i) (dir z j)
        IsOpen (Uhat anchor) ∧ IsCompact (closure (Uhat anchor)) ∧
        closure (Uhat anchor) ⊆
          coord ⁻¹' AdjointTensorChartReadout.chartDomain S.bundle S.adjoint anchor ∧
        closure (Uhat anchor) ⊆ physicalOpenBox ∧
        ∀ z ∈ closure (Uhat anchor),(gram z).PosDef ∧
          (∀ i j : Fin 4, |(1 : Matrix (Fin 4) (Fin 4) ℝ) i j-(gram z)⁻¹ i j| ≤ delta) ∧
          ASDGeometry.volumeCoefficient G S.metricData.metric (qMap z) *
            Matrix.det (fun i j : Fin 4 =>
              (ASDGeometry.tangentCoordinates G (qMap z) (dir z j)).ofLp i) =
                Real.sqrt (gram z).det) →
    ∀ (q : ℕ) (chi : (Fin q ⊕ Bool) → P → ℝ),
      (∀ i : Fin q ⊕ Bool,ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (chi i)) →
      (∀ j : Fin q,
        ActualAxisCutoffOnRetainedCell S delta (chi (.inl j)) ∨
        ∃ (anchor : P) (O Kc : Set (Model 4)),
          IsOpen O ∧ IsCompact (closure O) ∧ closure O ⊆ Uhat anchor ∧
          IsCompact Kc ∧ Kc ⊆ O ∧ HasCompactSupport (chi (.inl j)) ∧
          tsupport (chi (.inl j)) ⊆
            (fun z : Model 4 => (extChartAt (𝓡 4) anchor).symm
              ((extChartAt (𝓡 4) anchor) anchor+L anchor z)) '' Kc) →
    ∀ (Bsharp : Set P) (value : X →L[ℝ] H)
      (M : (Fin q ⊕ Bool) → X →L[ℝ] X)
      (MY Dcut : (Fin q ⊕ Bool) → H →L[ℝ] H)
      (Jsharp : (Fin q ⊕ Bool) → X →L[ℝ] H),
      (∀ (i : Fin q ⊕ Bool) (x : X),(fun p => value (M i x) p) =ᵐ[mu]
        fun p => chi i p • value x p) →
      (∀ (i : Fin q ⊕ Bool) (x : X),(fun p => (IX (M i x) : XT) 0 p) =ᵐ[mu]
        fun p => chi i p • (IX x : XT) 0 p) →
      (∀ (i : Fin q ⊕ Bool) (b : Core) (x : X),(IX x : XT) = jet b →
        ∃ bchi : Core,bchi.val.val = (fun p => chi i p • b.val.val p) ∧
          (IX (M i x) : XT) = jet bchi) →
      (∀ (i : Fin q ⊕ Bool) (y : H),(fun p => MY i y p) =ᵐ[mu]
        fun p => chi i p • y p) →
      (∀ (i : Fin q ⊕ Bool) (y : H),nativeRead (IY (MY i y)) =ᵐ[mu]
        fun p => chi i p • nativeRead (IY y) p) →
      (∀ i : Fin q ⊕ Bool,IsCompactOperator (Jsharp i) ∧
        (∀ x : X,(fun p => Jsharp i x p) =ᵐ[mu] Bsharp.indicator (fun p => value x p)) ∧
        Pref.comp (M i) = (MY i).comp Pref+(Dcut i).comp (Jsharp i)) →
    ∃ (Pi : Fin q → ULift.{v} actualRieszFirstBodyGraph →L[ℝ] ULift.{v} PeriodicBodyL2)
      (Ai Bi : Fin q → ULift.{v} PeriodicBodyL2 →L[ℝ] ULift.{v} actualRieszFirstBodyGraph)
      (sIn : Fin q → X →L[ℝ] ULift.{v} actualRieszFirstBodyGraph)
      (sOut : Fin q → ULift.{v} actualRieszFirstBodyGraph →L[ℝ] X)
      (tIn : Fin q → H →L[ℝ] ULift.{v} PeriodicBodyL2)
      (tOut : Fin q → ULift.{v} PeriodicBodyL2 →L[ℝ] H)
      (readL : Fin q → ULift.{v} actualRieszFirstBodyGraph →L[ℝ] H)
      (readN : Fin q → ULift.{v} PeriodicBodyL2 →L[ℝ] H)
      (Jh : Fin q → ULift.{v} actualRieszFirstBodyGraph →L[ℝ] H)
      (Dg : Fin q → H →L[ℝ] ULift.{v} PeriodicBodyL2),
      (∀ j : Fin q,LocalRows mu value P0 (chi (.inl j)) Bsharp
        (Pi j) (sIn j) (sOut j) (tIn j) (tOut j) (readL j) (readN j)
        (Jsharp (.inl j)) (Jh j) (Dg j) (Dcut (.inl j))) ∧
      (∀ j : Fin q,IsCompactOperator
        (ContinuousLinearMap.id ℝ (ULift.{v} actualRieszFirstBodyGraph)-(Ai j).comp (Pi j))) ∧
      (∀ j : Fin q,IsCompactOperator
        (ContinuousLinearMap.id ℝ (ULift.{v} PeriodicBodyL2)-(Pi j).comp (Bi j))) := by
  classical
  obtain ⟨deltaAxis,hDeltaAxis,hDeltaAxis16,hAxis⟩ :=
    same_actual_retained_axis_packet_supplies_the_public_local_rows.{u,v}
  obtain ⟨deltaOrdinary,hDeltaOrdinary,_hDeltaOrdinary16,hOrdinary⟩ :=
    same_actual_retained_ordinary_packet_supplies_the_public_local_rows.{u,v}
  let deltaBody := min deltaAxis deltaOrdinary
  refine ⟨deltaBody,lt_min hDeltaAxis hDeltaOrdinary,
    lt_of_le_of_lt (min_le_left _ _) hDeltaAxis16,?_⟩
  intro K disk nu omega S hFrame hNu hGeom G P
  letI := G.ambientT2
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace P := borel P
  intro mu H XT YT Core jet nativeRead isR hRegular endRegion r hOpen hRegion hR
    SX TY hSX hTY X _ _ IX IY targetFrame hTargetFrame a aHigher ha freeze hFreeze hBounds
    P0 Pref Kref hP0 hPref hKref hKCompact delta _hDelta hDeltaBody L Uhat hCells
    q chi hChi hKinds Bsharp value M MY Dcut Jsharp hMValue hMZero hMCore hMYValue hMYNative hSharp
  have hDeltaA : delta ≤ deltaAxis := hDeltaBody.trans (min_le_left _ _)
  have hDeltaO : delta ≤ deltaOrdinary := hDeltaBody.trans (min_le_right _ _)
  obtain ⟨_hEnd,hPositive,hWeight,hInverse,_hOrders⟩ :=
    OriginalASDRegularSourcePRO002Realizations.regular_source_has_the_actual_all_order_weight_and_reciprocal_bounds
      S hGeom isR hRegular endRegion hOpen hRegion
  have hP : Nonempty P :=
    (same_given_actual_end_charts_supply_points_in_the_original_complement
      S hGeom endRegion r hOpen hRegion hR).1
  have hTotal : Pref+Kref = P0 := by
    rw [hKref]
    abel
  have hLocal (j : Fin q) : Kref.comp (M (.inl j)) = (MY (.inl j)).comp Kref := by
    rw [hKref]
    exact same_regular_source_proves_the_given_frozen_reference_cutoff_locality
      S hGeom isR hRegular endRegion hOpen hRegion SX TY hSX hTY X IX IY
        targetFrame hTargetFrame a aHigher ha freeze hFreeze hBounds P0 Pref hP0 hPref
        (chi (.inl j)) (hChi (.inl j)) (M (.inl j)) (MY (.inl j))
        (hMCore (.inl j)) (hMYNative (.inl j))
  have hEach (j : Fin q) :
      ∃ (Pi : ULift.{v} actualRieszFirstBodyGraph →L[ℝ] ULift.{v} PeriodicBodyL2)
        (Ai Bi : ULift.{v} PeriodicBodyL2 →L[ℝ] ULift.{v} actualRieszFirstBodyGraph)
        (sIn : X →L[ℝ] ULift.{v} actualRieszFirstBodyGraph)
        (sOut : ULift.{v} actualRieszFirstBodyGraph →L[ℝ] X)
        (tIn : H →L[ℝ] ULift.{v} PeriodicBodyL2)
        (tOut : ULift.{v} PeriodicBodyL2 →L[ℝ] H)
        (readL : ULift.{v} actualRieszFirstBodyGraph →L[ℝ] H)
        (readN : ULift.{v} PeriodicBodyL2 →L[ℝ] H)
        (Jh : ULift.{v} actualRieszFirstBodyGraph →L[ℝ] H)
        (Dg : H →L[ℝ] ULift.{v} PeriodicBodyL2),
        LocalRows mu value P0 (chi (.inl j)) Bsharp Pi sIn sOut tIn tOut readL readN
          (Jsharp (.inl j)) Jh Dg (Dcut (.inl j)) ∧
        IsCompactOperator (ContinuousLinearMap.id ℝ (ULift.{v} actualRieszFirstBodyGraph)-Ai.comp Pi) ∧
        IsCompactOperator (ContinuousLinearMap.id ℝ (ULift.{v} PeriodicBodyL2)-Pi.comp Bi) := by
    rcases hKinds j with hAxisKind | hOrdinaryKind
    · have hAxisCell := same_retained_axis_cutoff_obeys_every_larger_inverse_bound
        S delta deltaAxis hDeltaA (chi (.inl j)) hAxisKind
      have h := hAxis S hFrame hNu hGeom hP hWeight hInverse hPositive isR hRegular
        endRegion hOpen hRegion SX hSX TY hTY X IX IY targetFrame hTargetFrame
        Pref hPref (chi (.inl j)) hAxisCell (M (.inl j)) (MY (.inl j))
        (Dcut (.inl j)) (Jsharp (.inl j)) (hMZero (.inl j)) (hMCore (.inl j))
        (hSharp (.inl j)).1 (hSharp (.inl j)).2.2 (hMYNative (.inl j))
        Kref hKCompact (hLocal j) value Bsharp (hMValue (.inl j)) (hMYValue (.inl j))
        (hSharp (.inl j)).2.1
      simpa only [hTotal] using h
    · obtain ⟨anchor,O,Kc,hO,hCompactO,hOUhat,hKc,hKO,_hCompactChi,hChiSupport⟩ := hOrdinaryKind
      obtain ⟨hUhat,hCompactUhat,hChartUhat,hBoxUhat,hGram⟩ := hCells anchor
      have hCell := fun z hz => And.intro (hGram z hz).1
        (And.intro (fun i k => ((hGram z hz).2.1 i k).trans hDeltaO) (hGram z hz).2.2)
      have h := hOrdinary S hFrame hGeom (Nat.ne_of_gt hNu) hWeight hPositive
        anchor (L anchor) (Uhat anchor) hUhat hCompactUhat hChartUhat hBoxUhat hCell
        O Kc hO hCompactO hOUhat hKc hKO (chi (.inl j)) (hChi (.inl j)) hChiSupport
        SX hSX TY hTY X IX IY targetFrame hTargetFrame Pref hPref
        (M (.inl j)) (MY (.inl j)) (Dcut (.inl j)) (Jsharp (.inl j))
        (hMZero (.inl j)) (hMCore (.inl j)) (hSharp (.inl j)).1 (hSharp (.inl j)).2.2
        (hMYNative (.inl j)) Kref hKCompact (hLocal j) value Bsharp
        (hMValue (.inl j)) (hMYValue (.inl j)) (hSharp (.inl j)).2.1
      simpa only [hTotal] using h
  choose Pi Ai Bi sIn sOut tIn tOut readL readN Jh Dg hRows hLeft hRight using hEach
  exact ⟨Pi,Ai,Bi,sIn,sOut,tIn,tOut,readL,readN,Jh,Dg,hRows,hLeft,hRight⟩

#print axioms same_retained_body_family_supplies_all_actual_local_rows

/-- The once selected common ordinary family is refined exactly once by
the actual native partition provider. The same partition simultaneously
supplies the reference estimate on both original inner strips and all
actual body local rows for the original frozen P0. Both numerical packet
thresholds are incorporated before any family or refinement is supplied. -/
theorem same_actual_body_partition_supplies_both_inner_strip_bounds_and_all_local_rows :
    ∃ deltaAxis > (0 : ℝ),deltaAxis < 1/16 ∧
    ∀ {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk nu omega) (hFrame : ActualSourceFrameReads S)
    (hNu : 0 < nu) (hGeom : S.GeometryConditions),
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientT2
    letI := G.ambientSecondCountable
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : MeasurableSpace P := borel P
    let mu := S.measure
    let H := Lp (EuclideanSpace ℝ (Fin 12)) 2 mu
    let XT := ASDLinearization.SourceSpace mu 1
    let YT := ASDLinearization.TargetSpace mu 1
    let Core := ASDLinearization.InputCore S.bundle S.adjoint S.atlas S.metricData.metric
      mu S.reference S.nativeAdjoint 1
    let jet := ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric mu
      S.reference.val.val S.nativeAdjoint 1 1
    let nativeRead := fun (y : YT) (p : P) => WithLp.toLp 2
      ((WithLp.ofLp y).1 0 p,(WithLp.ofLp y).2 0 p)
    ∀ (SX : Submodule ℝ XT) (TY : Submodule ℝ YT)
      (hSX : (SX : Set XT) = ASDLinearization.SourceSet S.bundle S.adjoint S.atlas
        S.metricData.metric mu S.reference S.nativeAdjoint 1)
      (hTY : (TY : Set YT) = ASDLinearization.TargetSet S.bundle S.adjoint S.atlas
        S.metricData.metric mu S.reference S.nativeAdjoint 1)
      (X : Type v) [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
      (IX : X ≃L[ℝ] SX) (IY : H ≃L[ℝ] TY) (value : X →L[ℝ] H)
      (sourceIndex : CovariantSobolev.JetIndex (n := 4)
        (r := ASDDomains.coefficientDimension) 1 0 ≃ Fin 12)
      (targetFrame : P → EuclideanSpace ℝ (Fin 12) →ₗᵢ[ℝ] NativePointRows),
      Function.Injective value →
      (∀ x : X,(fun p => value x p) =ᵐ[mu] fun p =>
        (WithLp.toLp 2 (fun j : Fin 12 => ((IX x : XT) 0 p) (sourceIndex.symm j)) :
          EuclideanSpace ℝ (Fin 12))) →
      (∀ y : H,nativeRead (IY y) =ᵐ[mu] fun p => targetFrame p (y p)) →
    ∀ (isR : Bool → Prop),
      KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S isR →
    ∀ (endRegion : Bool → Set P) (r : Bool → P → ℝ),
      (∀ e,IsOpen (endRegion e)) →
      (∀ e p,p ∈ endRegion e ↔
        ∃ (z : UnitS3 × Completion.PositiveTime)
          (hz : ASDGeometry.openEndMap (d := disk) e z ∉ Set.range (Completion.surfaceMap disk)),
          1 < z.2.val ∧ ASDGeometry.endPoint G e z hz = p) →
      (∀ (e : Bool) (z : UnitS3 × Completion.PositiveTime)
        (hz : ASDGeometry.openEndMap (d := disk) e z ∉ Set.range (Completion.surfaceMap disk)),
        1 < z.2.val → r e (ASDGeometry.endPoint G e z hz) = z.2.val) →
    Disjoint (endRegion false) (endRegion true) →
    ∀ (a : ASDAdjoint.CovariantTensor S.bundle 1)
      (aHigher : ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric
        mu S.reference.val.val S.nativeAdjoint 1 S.order),
      ASDDomains.PhysicalRealization S.bundle S.adjoint S.atlas S.metricData.metric
        mu S.reference.val.val S.nativeAdjoint 1 S.order S.weight aHigher a →
    ∀ (freeze : P → ℝ),ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ freeze →
      (∀ p,0 ≤ freeze p ∧ freeze p ≤ 1) →
    ∀ (P0 Pref Kref : X →L[ℝ] H),
      ASDLinearization.Realizes S.bundle S.adjoint S.atlas S.metricData.metric
        mu S.reference S.nativeAdjoint 1 S.weight (fun p => freeze p • a p) SX TY
        (IY.toContinuousLinearMap.comp (P0.comp IX.symm.toContinuousLinearMap)) →
      ASDLinearization.Realizes S.bundle S.adjoint S.atlas S.metricData.metric
        mu S.reference S.nativeAdjoint 1 S.weight 0 SX TY
        (IY.toContinuousLinearMap.comp (Pref.comp IX.symm.toContinuousLinearMap)) →
      Kref = P0-Pref → IsCompactOperator Kref →
    ∃ deltaOrdinary > (0 : ℝ),
    ∀ (delta : ℝ),0 < delta → delta ≤ deltaAxis → delta ≤ deltaOrdinary →
    ∀ (L : P → Model 4 ≃L[ℝ] Model 4) (Uhat : P → Set (Model 4)),
      (∀ a : P,
        let c := extChartAt (𝓡 4) a
        let coord := fun z : Model 4 => c a+L a z
        let qMap := fun z : Model 4 => c.symm (coord z)
        let dir := fun (z : Model 4) (i : Fin 4) =>
          mfderiv (𝓡 4) (𝓡 4) qMap z (EuclideanSpace.single i 1)
        let gram : Model 4 → Matrix (Fin 4) (Fin 4) ℝ := fun z i j =>
          S.metricData.metric.tensor (qMap z) (dir z i) (dir z j)
        IsOpen (Uhat a) ∧ (0 : Model 4) ∈ Uhat a ∧ IsCompact (closure (Uhat a)) ∧
        closure (Uhat a) ⊆ coord ⁻¹' AdjointTensorChartReadout.chartDomain S.bundle S.adjoint a ∧
        closure (Uhat a) ⊆ physicalOpenBox ∧
        (∀ z ∈ Uhat a,coord z ∈ c.target) ∧
        ∀ z ∈ closure (Uhat a),(gram z).PosDef ∧ ‖gram z-1‖ < delta ∧
          (∀ i j : Fin 4, |(1 : Matrix (Fin 4) (Fin 4) ℝ) i j-(gram z)⁻¹ i j| ≤ delta) ∧
          ASDGeometry.volumeCoefficient S.completion S.metricData.metric (qMap z) *
            Matrix.det (fun i j : Fin 4 =>
              (ASDGeometry.tangentCoordinates S.completion (qMap z) (dir z j)).ofLp i) =
                Real.sqrt (Matrix.det (gram z))) →
    ∃ (q : ℕ) (V : Fin q → Set P) (chi : (Fin q ⊕ Bool) → P → ℝ),
      (∀ j : Fin q,IsOpen (V j) ∧ IsCompact (closure ((fun p : P => p.val) '' V j))) ∧
      (∀ p : P,(∃ j : Fin q,p ∈ V j) ∨ p ∈ endRegion false ∨ p ∈ endRegion true) ∧
      (∀ i : Fin q ⊕ Bool,ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (chi i) ∧
        ∀ p : P,0 ≤ chi i p ∧ chi i p ≤ 1) ∧
      (∀ p : P,∑ i : Fin q ⊕ Bool,(chi i p)^2 = 1) ∧
      (∀ j : Fin q,tsupport (chi (.inl j)) ⊆ V j) ∧
      (∀ e : Bool,tsupport (chi (.inr e)) ⊆ endRegion e) ∧
      (∀ e p,p ∈ endRegion e → (3 : ℝ) ≤ r e p →
        chi (.inr e) p = 1 ∧ ∀ i : Fin q ⊕ Bool,i ≠ .inr e → chi i p = 0) ∧
      (∀ i : Fin q ⊕ Bool,ASDDomains.OrbifoldScalar S.bundle S.atlas (chi i)) ∧
      (∀ j : Fin q,
        ActualAxisCutoffOnRetainedCell S delta (chi (.inl j)) ∨
        ∃ (a : P) (O Kc : Set (Model 4)),
          IsOpen O ∧ IsCompact (closure O) ∧ closure O ⊆ Uhat a ∧
          IsCompact Kc ∧ Kc ⊆ O ∧ HasCompactSupport (chi (.inl j)) ∧
          tsupport (chi (.inl j)) ⊆
            (fun z : Model 4 => (extChartAt (𝓡 4) a).symm
              ((extChartAt (𝓡 4) a) a+L a z)) '' Kc) ∧
      (∀ e p,chi (.inr e) p ≠ 0 → p ∈ endRegion e ∧ 2 ≤ r e p) ∧
      (∀ (e : Bool) (p : P),p ∈ endRegion e →
        chi (.inr e) p = Real.sin ((Real.pi/2)*Real.smoothTransition (r e p-2))) ∧
    ∃ (B : Set P) (M : (Fin q ⊕ Bool) → X →L[ℝ] X)
      (MY Dcut : (Fin q ⊕ Bool) → H →L[ℝ] H)
      (Jsharp : (Fin q ⊕ Bool) → X →L[ℝ] H),
      MeasurableSet B ∧ IsCompact (closure ((fun p : P => p.val) '' B)) ∧
      (∀ (i : Fin q ⊕ Bool) (x : X),(fun p => value (M i x) p) =ᵐ[mu]
        fun p => chi i p • value x p) ∧
      (∀ (i : Fin q ⊕ Bool) (x : X),(fun p => (IX (M i x) : XT) 0 p) =ᵐ[mu]
        fun p => chi i p • (IX x : XT) 0 p) ∧
      (∀ (i : Fin q ⊕ Bool) (b : Core) (x : X),(IX x : XT) = jet b →
        ∃ bchi : Core,bchi.val.val = (fun p => chi i p • b.val.val p) ∧
          (IX (M i x) : XT) = jet bchi) ∧
      (∀ (i : Fin q ⊕ Bool) (y : H),(fun p => MY i y p) =ᵐ[mu]
        fun p => chi i p • y p) ∧
      (∀ (i : Fin q ⊕ Bool) (y : H),nativeRead (IY (MY i y)) =ᵐ[mu]
        fun p => chi i p • nativeRead (IY y) p) ∧
      (∑ i : Fin q ⊕ Bool,(M i).comp (M i)) = ContinuousLinearMap.id ℝ X ∧
      (∑ i : Fin q ⊕ Bool,(MY i).comp (MY i)) = ContinuousLinearMap.id ℝ H ∧
      (∀ i : Fin q ⊕ Bool,IsCompactOperator (Jsharp i) ∧
        (∀ x : X,(fun p => Jsharp i x p) =ᵐ[mu] B.indicator (fun p => value x p)) ∧
        Pref.comp (M i) = (MY i).comp Pref+(Dcut i).comp (Jsharp i)) ∧
      (∀ j : Fin q,SameOrdinaryCutoffHilbertLeftBounds Pref Pref (M (.inl j))) ∧
      ∃ Cg : ℝ,0 < Cg ∧ (∀ (e : Bool) (x : X),
        (∀ᵐ p ∂mu,value x p ≠ 0 → p ∈ endRegion e ∧ r e p < 2) →
        ‖x‖ ≤ Cg * (‖Pref x‖+‖value x‖)) ∧
    ∃ (Pi : Fin q → ULift.{v} actualRieszFirstBodyGraph →L[ℝ] ULift.{v} PeriodicBodyL2)
      (Ai Bi : Fin q → ULift.{v} PeriodicBodyL2 →L[ℝ] ULift.{v} actualRieszFirstBodyGraph)
      (sIn : Fin q → X →L[ℝ] ULift.{v} actualRieszFirstBodyGraph)
      (sOut : Fin q → ULift.{v} actualRieszFirstBodyGraph →L[ℝ] X)
      (tIn : Fin q → H →L[ℝ] ULift.{v} PeriodicBodyL2)
      (tOut : Fin q → ULift.{v} PeriodicBodyL2 →L[ℝ] H)
      (readL : Fin q → ULift.{v} actualRieszFirstBodyGraph →L[ℝ] H)
      (readN : Fin q → ULift.{v} PeriodicBodyL2 →L[ℝ] H)
      (Jh : Fin q → ULift.{v} actualRieszFirstBodyGraph →L[ℝ] H)
      (Dg : Fin q → H →L[ℝ] ULift.{v} PeriodicBodyL2),
      (∀ j : Fin q,LocalRows mu value P0 (chi (.inl j)) B
        (Pi j) (sIn j) (sOut j) (tIn j) (tOut j) (readL j) (readN j)
        (Jsharp (.inl j)) (Jh j) (Dg j) (Dcut (.inl j))) ∧
      (∀ j : Fin q,IsCompactOperator
        (ContinuousLinearMap.id ℝ (ULift.{v} actualRieszFirstBodyGraph)-(Ai j).comp (Pi j))) ∧
      (∀ j : Fin q,IsCompactOperator
        (ContinuousLinearMap.id ℝ (ULift.{v} PeriodicBodyL2)-(Pi j).comp (Bi j))) := by
  classical
  obtain ⟨deltaLeft,hDeltaLeft,hDeltaLeft16,hBody⟩ :=
    OriginalASDMeasuredPRO002ActualBodyInnerStripEstimate.same_actual_body_partition_controls_both_original_inner_strips.{u,v}
  obtain ⟨deltaPacket,hDeltaPacket,_hDeltaPacket16,hPackets⟩ :=
    same_retained_body_family_supplies_all_actual_local_rows.{u,v}
  let deltaAxis := min deltaLeft deltaPacket
  refine ⟨deltaAxis,lt_min hDeltaLeft hDeltaPacket,
    lt_of_le_of_lt (min_le_left _ _) hDeltaLeft16,?_⟩
  intro K disk nu omega S hFrame hNu hGeom G P
  letI := G.ambientT2
  letI := G.ambientSecondCountable
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace P := borel P
  intro mu H XT YT Core jet nativeRead SX TY hSX hTY X _ _ _
    IX IY value sourceIndex targetFrame hInjective hValue hTargetFrame isR hRegular
    endRegion r hOpen hRegion hR hDisjoint a aHigher ha freeze hFreeze hBounds
    P0 Pref Kref hP0 hPref hKref hKCompact
  obtain ⟨_hEnd,hPositive,hWeight,_hInverse,_hOrders⟩ :=
    OriginalASDRegularSourcePRO002Realizations.regular_source_has_the_actual_all_order_weight_and_reciprocal_bounds
      S hGeom isR hRegular endRegion hOpen hRegion
  obtain ⟨deltaOrdinary,hDeltaOrdinary,hPartition⟩ :=
    hBody S hFrame hNu hGeom hWeight hPositive SX TY hSX hTY X IX IY value sourceIndex
      targetFrame hInjective hValue hTargetFrame isR hRegular endRegion r
      hOpen hRegion hR hDisjoint Pref hPref
  refine ⟨deltaOrdinary,hDeltaOrdinary,?_⟩
  intro delta hDelta hDeltaAxis hDeltaOrdinaryWindow L Uhat hCells
  have hDeltaLeftWindow : delta ≤ deltaLeft := hDeltaAxis.trans (min_le_left _ _)
  have hDeltaPacketWindow : delta ≤ deltaPacket := hDeltaAxis.trans (min_le_right _ _)
  obtain ⟨q,V,chi,hV,hCover,hChi,hSquare,hBodySupport,hEndSupport,hTail,hOrb,hKinds,hEndStart,hEndProfile,
      B,M,MY,Dcut,Jsharp,hB,hBC,hMValue,hMZero,hMCore,hMYValue,hMYNative,hMapSum,hYMapSum,
      hSharp,hLocal,Cg,hCg,hStrip⟩ :=
    hPartition delta hDelta hDeltaLeftWindow hDeltaOrdinaryWindow L Uhat (by
      intro anchor
      obtain ⟨hU,hZero,hCompact,hChart,hBox,hTarget,hGram⟩ := hCells anchor
      exact ⟨hU,hZero,hCompact,hChart,hBox,hTarget,
        fun z hz => ⟨(hGram z hz).1,(hGram z hz).2.1,(hGram z hz).2.2.2⟩⟩)
  obtain ⟨Pi,Ai,Bi,sIn,sOut,tIn,tOut,readL,readN,Jh,Dg,hRows,hLeftDefect,hRightDefect⟩ :=
    hPackets S hFrame hNu hGeom isR hRegular endRegion r hOpen hRegion hR
      SX TY hSX hTY X IX IY targetFrame hTargetFrame a aHigher ha freeze hFreeze hBounds
      P0 Pref Kref hP0 hPref hKref hKCompact delta hDelta hDeltaPacketWindow L Uhat (by
        intro anchor
        obtain ⟨hU,_hZero,hCompact,hChart,hBox,_hTarget,hGram⟩ := hCells anchor
        exact ⟨hU,hCompact,hChart,hBox,
          fun z hz => ⟨(hGram z hz).1,(hGram z hz).2.2.1,(hGram z hz).2.2.2⟩⟩)
      q chi (fun i => (hChi i).1) hKinds B value M MY Dcut Jsharp
        hMValue hMZero hMCore hMYValue hMYNative hSharp
  exact ⟨q,V,chi,hV,hCover,hChi,hSquare,hBodySupport,hEndSupport,hTail,hOrb,hKinds,hEndStart,hEndProfile,
    B,M,MY,Dcut,Jsharp,hB,hBC,hMValue,hMZero,hMCore,hMYValue,hMYNative,hMapSum,hYMapSum,
    hSharp,hLocal,Cg,hCg,hStrip,Pi,Ai,Bi,sIn,sOut,tIn,tOut,readL,readN,Jh,Dg,
    hRows,hLeftDefect,hRightDefect⟩

#print axioms same_actual_body_partition_supplies_both_inner_strip_bounds_and_all_local_rows
end KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002ActualBodyLocalSlots
end
end IsolatedActualBodyLocalSlots
end ActualBodyLowUnit6
