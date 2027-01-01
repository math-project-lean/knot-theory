import KnotHolonomy.ContractRevision20261020.PositiveWeightNativeTensorCommutatorAllJets
import KnotHolonomy.ContractRevision20261020.PositiveWeightNativeTensorCommutatorLp
import KnotHolonomy.ContractRevision20261020.PositiveWeightNativeJetLpTransport
import KnotHolonomy.ContractRevision20261020.NativeOriginalCoreGraphSequence

/-!
Every original jet of the actual tensor commutator is measurable from the
same original jets of its factors. The proof follows the verified literal
same-reference derivative rule, with exact rank and slot transports.
Smoothness alone is never silently identified with moving-frame measurability.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 150000
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold BigOperators ENNReal

namespace KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 CovariantSobolev
open NativeOriginalCoreGraphSequence
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
universe u

variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
  (E : ASDSectors.FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E)
  (g : ASDGeometry.Metric G) (Aref : ASDConfiguration.SmoothSU2Connection E)
  (Dref : ASDAdjoint.NativeAdjointConnection E J Aref.val.val)

local instance nativeCommutatorJetMeasurableSpace : MeasurableSpace (ASDGeometry.Complement G) :=
  borel (ASDGeometry.Complement G)
variable (mu : ASDGeometry.VolumeMeasure G)

theorem nativeTensorCommutator_weightedJet_aestronglyMeasurable (j : ℕ) :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    ∀ {p r : ℕ} (a : ASDAdjoint.CovariantTensor E p) (b : ASDAdjoint.CovariantTensor E r)
      (ha : SmoothTensor ASDAdjoint.AdjointModel a)
      (hb : SmoothTensor ASDAdjoint.AdjointModel b),
    (∀ i : ℕ, i ≤ j → AEStronglyMeasurable (weightedJet ASDAdjoint.AdjointModel
      g Dref.val ASDDomains.coefficientBasis (fun _ => 1) a i) mu) →
    (∀ i : ℕ, i ≤ j → AEStronglyMeasurable (weightedJet ASDAdjoint.AdjointModel
      g Dref.val ASDDomains.coefficientBasis (fun _ => 1) b i) mu) →
    AEStronglyMeasurable (weightedJet ASDAdjoint.AdjointModel g Dref.val
      ASDDomains.coefficientBasis (fun _ => 1) (nativeTensorCommutator E a b) j) mu := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  induction j with
  | zero =>
      intro p r a b ha hb hma hmb
      rw [nativeWeightedJet_order_zero E J g Aref Dref]
      apply nativeTensorCommutator_aestronglyMeasurable E J g mu a b
      · simpa only [nativeWeightedJet_order_zero] using hma 0 le_rfl
      · simpa only [nativeWeightedJet_order_zero] using hmb 0 le_rfl
  | succ j ih =>
      intro p r a b ha hb hma hmb
      let da := nativeCovariantTensor ASDAdjoint.AdjointModel g Dref.val a ha
      let db := nativeCovariantTensor ASDAdjoint.AdjointModel g Dref.val b hb
      have hda : SmoothTensor ASDAdjoint.AdjointModel da :=
        nativeCovariantTensor_smooth ASDAdjoint.AdjointModel ASDDomains.coefficientBasis
          g Dref.val Dref.property.1 a ha
      have hdb : SmoothTensor ASDAdjoint.AdjointModel db :=
        nativeCovariantTensor_smooth ASDAdjoint.AdjointModel ASDDomains.coefficientBasis
          g Dref.val Dref.property.1 b hb
      have hmda (i : ℕ) (hi : i ≤ j) : AEStronglyMeasurable
          (weightedJet ASDAdjoint.AdjointModel g Dref.val ASDDomains.coefficientBasis
            (fun _ => 1) da i) mu :=
        (nativeWeightedJet_nativeCovariantTensor_aestronglyMeasurable_iff
          ASDAdjoint.AdjointModel ASDDomains.coefficientBasis g Dref.val mu (fun _ => 1)
          Dref.property.1 a ha i).mpr (hma (i+1) (by omega))
      have hmdb (i : ℕ) (hi : i ≤ j) : AEStronglyMeasurable
          (weightedJet ASDAdjoint.AdjointModel g Dref.val ASDDomains.coefficientBasis
            (fun _ => 1) db i) mu :=
        (nativeWeightedJet_nativeCovariantTensor_aestronglyMeasurable_iff
          ASDAdjoint.AdjointModel ASDDomains.coefficientBasis g Dref.val mu (fun _ => 1)
          Dref.property.1 b hb i).mpr (hmb (i+1) (by omega))
      have hleft := ih da b hda hb hmda (fun i hi => hmb i (by omega))
      have hright := ih a db ha hdb (fun i hi => hma i (by omega)) hmdb
      let left := nativeTensorReindex (nativeCommLeftDerivativeReindex p r)
        (nativeTensorCommutator E da b)
      let right := nativeTensorReindex (nativeCommRightDerivativeReindex p r)
        (nativeTensorCommutator E a db)
      have hleftSmooth : SmoothTensor ASDAdjoint.AdjointModel left :=
        nativeTensorReindex_smooth ASDAdjoint.AdjointModel _ _
          (nativeTensorCommutator_smooth E J da b hda hb)
      have hrightSmooth : SmoothTensor ASDAdjoint.AdjointModel right :=
        nativeTensorReindex_smooth ASDAdjoint.AdjointModel _ _
          (nativeTensorCommutator_smooth E J a db ha hdb)
      apply (nativeWeightedJet_nativeCovariantTensor_aestronglyMeasurable_iff
        ASDAdjoint.AdjointModel ASDDomains.coefficientBasis g Dref.val mu (fun _ => 1)
        Dref.property.1 (nativeTensorCommutator E a b)
        (nativeTensorCommutator_smooth E J a b ha hb) j).mp
      rw [nativeTensorCommutator_covariantTensor_eq_reindex E J g Aref Dref a b ha hb]
      change AEStronglyMeasurable (weightedJet ASDAdjoint.AdjointModel g Dref.val
        ASDDomains.coefficientBasis (fun _ => 1) (fun q => left q+right q) j) mu
      rw [weightedJet_add_of_smoothTensor ASDAdjoint.AdjointModel g Dref.val
        ASDDomains.coefficientBasis (fun _ => 1) Dref.property.1
        left right hleftSmooth hrightSmooth j]
      exact (nativeWeightedJet_reindex_aestronglyMeasurable ASDAdjoint.AdjointModel
        ASDDomains.coefficientBasis g Dref.val mu (fun _ => 1)
        (nativeCommLeftDerivativeReindex p r) (nativeTensorCommutator E da b) j hleft).add
        (nativeWeightedJet_reindex_aestronglyMeasurable ASDAdjoint.AdjointModel
          ASDDomains.coefficientBasis g Dref.val mu (fun _ => 1)
          (nativeCommRightDerivativeReindex p r) (nativeTensorCommutator E a db) j hright)

end KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
