import P040DG11OriginalAmbientPairing

universe uRaw36

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
set_option maxRecDepth 8000
open Set CategoryTheory CategoryTheory.Limits
open scoped TensorProduct
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P040DG11
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open DG01 DG01.RationalCap DG07 P040DG03 P040DG06 P040DG06Product TE03.PureAW

theorem rationalPairEvaluation_absolute (Y : TopCat.{0}) (K : Set Y)
    (a : (dualQ (PD05.supportPair K)).X 4)
    (ha : ((dualQ (PD05.supportPair K)).d 4 5).hom a = 0)
    (c : (awQChains Y).X 4) (hc : ((awQChains Y).d 4 3).hom c = 0) :
    rationalPairEvaluation (PD05.supportPair K) a ha
      ((PD06.absoluteRestriction Y 4 K).hom (absoluteCycleClass Y 3 c hc)) =
      ((pairπ (PD05.supportPair K) 4 ≫ a).hom c).down := by
  rw [absoluteCycleClass_restrict]
  exact rationalPairEvaluation_cycle (PD05.supportPair K) a ha
    (((qSubsetπ Kᶜ).f 4).hom c) (absolute_cycle_relative Y Kᶜ 3 c hc)

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
variable (raw : ASDSetup.Raw.{uRaw36} d.disk n x.omega)
local notation "Y" => doubleTop x d n hn
local notation "P" => originalAmbientDiagonalPair x d n hn
local notation "u" => originalAmbientThomCochain x d n hn raw
local notation "hu" => originalAmbientThomCochain_closed x d n hn raw
local instance : T2Space Y := GC01.actualAuxiliaryDouble_hausdorff x d n hn

/-- Actual capped representatives of the genuine original PD11 inverse.
The explicit cochain normalization preserves their original classes. -/
def originalDualCapChain (A : OriginalH2 x d n hn) : (awQChains Y).X 2 :=
  (rationalAWChains Y 2 2 (normalizedTwo _ (originalInverseCochain x d n hn A))).hom
    (originalFundamentalChain x d n hn)

theorem originalDualCapChain_closed (A : OriginalH2 x d n hn) :
    ((awQChains Y).d 2 1).hom (originalDualCapChain x d n hn A) = 0 :=
  Absolute.cap22_cycle Y _
    (normalizedTwo_closed _ _ (originalInverseCochain_closed x d n hn A))
    _ (originalFundamentalChain_closed x d n hn)

theorem originalDualCapChain_class (A : OriginalH2 x d n hn) :
    absoluteCycleClass Y 1 (originalDualCapChain x d n hn A)
      (originalDualCapChain_closed x d n hn A) = A := by
  change Absolute.capped Y (normalizedTwo _ (originalInverseCochain x d n hn A))
    (normalizedTwo_closed _ _ (originalInverseCochain_closed x d n hn A))
    (originalFundamentalChain x d n hn) (originalFundamentalChain_closed x d n hn) = A
  rw [←Absolute.capH24_representatives,normalizedTwo_class,originalFundamentalChain_class]
  exact originalInverseCochain_cap x d n hn A

theorem originalAmbientThom_dualCapClasses (A B : OriginalH2 x d n hn) :
    (originalAmbientThomEvaluation x d n hn raw
      ((PD06.absoluteRestriction (Y × Y) 4 (actualDiagonal (X:=Y))).hom
        (absoluteShuffleClass22 Y Y (originalDualCapChain x d n hn A)
          (originalDualCapChain x d n hn B) (originalDualCapChain_closed x d n hn A)
          (originalDualCapChain_closed x d n hn B))) : ℂ) =
      originalIntersectionPairing x d n hn A B := by
  rw [originalAmbientThomEvaluation_kronecker]
  change (rationalPairEvaluation P u hu ((PD06.absoluteRestriction (Y × Y) 4
    (actualDiagonal (X:=Y))).hom (absoluteCycleClass (actualProduct Y Y) 3
      (actualShuffleBidegree Y Y 2 2
        (originalDualCapChain x d n hn A ⊗ₜ[ℚ] originalDualCapChain x d n hn B)) _)) : ℂ) = _
  have h := rationalPairEvaluation_absolute (actualProduct Y Y) (actualDiagonal (X:=Y)) u hu
    (actualShuffleBidegree Y Y 2 2
      (originalDualCapChain x d n hn A ⊗ₜ[ℚ] originalDualCapChain x d n hn B))
    (shuffle_absolute_cycle22 Y Y _ _ (originalDualCapChain_closed x d n hn A)
      (originalDualCapChain_closed x d n hn B))
  exact (congrArg (fun q : ℚ => (q : ℂ)) h).trans
    (originalAmbientThom_cappedShuffle x d n hn raw A B)

/-- The ambient diagonal Thom evaluator gives the independently defined
original intersection pairing on every two actual closed two-cycles. -/
theorem originalAmbientThom_pairing
    (c e : (awQChains Y).X 2)
    (hc : ((awQChains Y).d 2 1).hom c = 0) (he : ((awQChains Y).d 2 1).hom e = 0) :
    (originalAmbientThomEvaluation x d n hn raw
      ((PD06.absoluteRestriction (Y × Y) 4 (actualDiagonal (X:=Y))).hom
        (absoluteShuffleClass22 Y Y c e hc he)) : ℂ) =
      originalIntersectionPairing x d n hn
        (absoluteCycleClass Y 1 c hc) (absoluteCycleClass Y 1 e he) := by
  let A := absoluteCycleClass Y 1 c hc
  let B := absoluteCycleClass Y 1 e he
  have h₁ := absoluteShuffleClass22_left Y Y (originalDualCapChain x d n hn A) c
    (originalDualCapChain x d n hn B) (originalDualCapChain_closed x d n hn A) hc
    (originalDualCapChain_closed x d n hn B) (originalDualCapChain_class x d n hn A)
  have h₂ := absoluteShuffleClass22_right Y Y c (originalDualCapChain x d n hn B) e hc
    (originalDualCapChain_closed x d n hn B) he (originalDualCapChain_class x d n hn B)
  have h := originalAmbientThom_dualCapClasses x d n hn raw A B
  rw [h₁,h₂] at h
  exact h

#print axioms originalDualCapChain_class
#print axioms originalAmbientThom_pairing
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P040DG11
