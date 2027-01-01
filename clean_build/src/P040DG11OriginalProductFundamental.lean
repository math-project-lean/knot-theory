import P040DG11PositiveAbsoluteProduct
import P040OriginalWholeProductClass
import P040OriginalProjectionNormalization

universe uRaw36

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
set_option maxRecDepth 8000
open Set CategoryTheory CategoryTheory.Limits
open scoped TensorProduct Simplicial
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P040DG11
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open DG01 DG01.RationalCap DG07 P040DG06 P040DG06Glue P040DG06Product
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
variable (raw : ASDSetup.Raw.{uRaw36} d.disk n x.omega)
local notation "Y" => doubleTop x d n hn
local instance : T2Space Y := GC01.actualAuxiliaryDouble_hausdorff x d n hn

/-- The exact original SC24 fundamental representative, with unchanged
orientation, has the original PD11 positive point value. -/
theorem originalFundamentalChain_positive (p : Y) :
    (PD06.absoluteRestriction Y 4 {p}).hom
      (absoluteCycleClass Y 3 (originalFundamentalChain x d n hn)
        (originalFundamentalChain_closed x d n hn)) =
      PD05.primitivePointOrientation 4 PD04.literalFourClass
        (originalPositiveChart x d n hn) (originalPositiveChart_mem x d n hn) p := by
  change (PD06.absoluteRestriction Y 4 {p}).hom
    (Absolute.relCy4 Y (originalFundamentalChain x d n hn)
      (originalFundamentalChain_closed x d n hn)) = _
  rw [originalFundamentalChain_class]
  exact (originalPositiveChart_same_fundamental x d n hn) ⟨p,mem_univ p⟩

include raw in
/-- The actual (4,4) shuffle of the same two PD11 fundamental chains is
positive at every ordered point of the original auxiliary double product. -/
theorem originalFundamentalShuffle_positive (p q : Y) :
    (PD06.absoluteRestriction (Y × Y) 8 {(p,q)}).hom
      (absoluteShuffleClass44 Y Y (originalFundamentalChain x d n hn)
        (originalFundamentalChain x d n hn) (originalFundamentalChain_closed x d n hn)
        (originalFundamentalChain_closed x d n hn)) =
      originalWholeProductOrientation x d n hn (p,q) := by
  exact absoluteShuffle_positive44 Y (originalPositiveChart x d n hn)
    (originalPositiveChart_mem x d n hn) (originalTubeBoxGeometry x d n hn raw)
    (originalFundamentalChain x d n hn) (originalFundamentalChain x d n hn)
    (originalFundamentalChain_closed x d n hn) (originalFundamentalChain_closed x d n hn)
    (originalFundamentalChain_positive x d n hn) (originalFundamentalChain_positive x d n hn) p q

/-- No product class is fitted to the cap: point uniqueness identifies
the actual shuffle with the independently fixed original positive mu8. -/
theorem originalFundamentalShuffle_class :
    absoluteShuffleClass44 Y Y (originalFundamentalChain x d n hn)
      (originalFundamentalChain x d n hn) (originalFundamentalChain_closed x d n hn)
      (originalFundamentalChain_closed x d n hn) = originalWholeProductClass x d n hn raw := by
  apply originalWholeProductClass_eq_of_positive x d n hn raw
  intro z
  exact originalFundamentalShuffle_positive x d n hn raw z.1 z.2

#print axioms originalFundamentalShuffle_class
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P040DG11
