import PD081057PhysicalCompactCapV2
import PD081057OneCycleAllSupportsV2
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set CategoryTheory DifferentialGeometry.Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD08Reentry1057
open PD04 PD05 PD06 GC01 GC02 DG01 DG01.RationalCap PD07Reentry1056
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
local notation "B" => actualBoundary x d n hn
local notation "Y" => ActualAuxiliaryDouble x d n hn
local notation "F" => range (inclusion (B) true)

/-- A genuine physical Hc cap receiver: ONE original PD06 orientation tuple and
ONE absolute class are used at every compact stage and every original signed hull. -/
theorem actual_physical_compact_cap_one_cycle :
    letI := actualBoundaryChartedSpace x d n hn
    letI := censusCapT2 (actualGC01Data x d n hn)
    ∃ (Gen : ActualDoubleGenerator x d n hn → OpenPartialHomeomorph (Y) DoubleCoordinates)
      (law : ProducedGeneratorOrientationLaws x d n hn Gen (actualGC01Data x d n hn).atlas)
      (i : (Y) → ActualDoubleGenerator x d n hn),
      let a := fun q : (Y) => convertChartModel tangentNormalSplit4.symm (signedNativePointChart (Gen (i q))
        (actualDoubleGeneratorCalibration x d n hn (i q) (Gen (i q) q)) (law.2.1 _ _))
      ∃ (ac : ∀ q,q ∈ (a q).source) (v : AbsoluteH (Y) 4),
        ∃ (c : (awQChains (TopCat.of (Y))).X 4)
          (hc : (awQChains (TopCat.of (Y))).d 4 3 c = 0),
          (awQChains (TopCat.of (Y))).homologyπ 4
            ((awQChains (TopCat.of (Y))).moduleCatCyclesMk c 3 (by simp) hc) = v ∧
        let z := (absoluteRestriction (Y) 4 (F)).hom v
        positiveReadback 4 (trueFourPointOrientation a ac) ((absoluteToUnivSupport (Y) 4).hom.hom v) ∧
        positiveReadback 4 (trueFourPointOrientation a ac) z ∧
        ∃ Φ : compactSupportCohomology (TopCat.of (Y)) coeff 2 →ₗ[ℚ] (awQChains (TopCat.of (Y))).homology 2,
          (∀ (K : CompactSupportIndex (TopCat.of (Y))) (c : SupportStage (TopCat.of (Y)) coeff 2 K),
            Φ (compactSupportOf (TopCat.of (Y)) coeff 2 K c) =
              capH24 (supportPair K.val) c (absoluteRestriction (Y) 4 K.val v)) ∧
          ∀ (K : CompactSupportIndex (TopCat.of (Y))), K.val ⊆ (F) →
            ∀ O : Set (Y), IsOpen O → K.val ⊆ O →
              ∃ H : SignedHullAt 4 (F) (trueFourPointOrientation a ac) K.val,
                H.C ⊆ O ∧ ∀ c : SupportStage (TopCat.of (Y)) coeff 2 K,
                  Φ (compactSupportOf (TopCat.of (Y)) coeff 2 K c) = capH24 (supportPair K.val) c H.restrict := by
  dsimp only
  let := actualBoundaryChartedSpace x d n hn
  let := censusCapT2 (actualGC01Data x d n hn)
  obtain ⟨Gen,law,i,ac,v,hv,hF,Φ,rep,hulls⟩ := actual_physical_compact_cap x d n hn
  obtain ⟨c,hc,hcv,_⟩ := actual_one_cycle_all_supports (TopCat.of (Y)) v
  exact ⟨Gen,law,i,ac,v,c,hc,hcv,hv,hF,Φ,rep,hulls⟩

end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD08Reentry1057
