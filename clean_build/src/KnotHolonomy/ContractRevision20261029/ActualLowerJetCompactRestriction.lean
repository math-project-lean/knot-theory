import KnotHolonomy.ContractRevision20261029.ActualCompactSlabRellich

/-! The whole localized lower-order ORIGINAL jet is compact in its
actual finite L2 product norm. This is the compact interior error-space
supplier for the first reference Fredholm estimate; it does not assert
an end coercive estimate, a first Fredholm theorem, or an index formula. -/

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory
open scoped Topology Manifold ENNReal

namespace KnotHolonomy.ContractRevision20261029.ActualLowerJetCompactRestriction
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ContractRevision20261021.CovariantSobolev
open KnotHolonomy.ContractRevision20261020.NativeTimeSlabCover
open KnotHolonomy.ContractRevision20261029.ActualCanonicalCoverLinear
open KnotHolonomy.ContractRevision20261029.ActualPhysicalJetRestriction
open KnotHolonomy.ContractRevision20261029.ActualOrdinaryPatchRellich
open KnotHolonomy.ContractRevision20261029.ActualCompactSlabRellich

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega)
local instance : MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)
local instance : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩

def actualLowerJetRestrict (degree m : ℕ) (V : Set (ASDGeometry.Complement S.completion)) :
    ActualSobolev S degree (m+1) →L[ℝ]
      JetL2 (n := 4) (r := KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientDimension)
        (S.measure.restrict V) degree m :=
  (PiLp.continuousLinearEquiv 2 ℝ
    (fun j : Fin (m+1) => Lp (ActualJetValue degree (m+1) j.castSucc) 2
      (S.measure.restrict V))).symm.toContinuousLinearMap ∘L
      ContinuousLinearMap.pi (fun j : Fin (m+1) =>
        actualPhysicalJetRestrict S degree (m+1) j.castSucc V)

theorem actualLowerJetRestrict_ae (degree m : ℕ)
    (V : Set (ASDGeometry.Complement S.completion))
    (v : ActualSobolev S degree (m+1)) (j : Fin (m+1)) :
    ((actualLowerJetRestrict S degree m V v).ofLp j : ASDGeometry.Complement S.completion → _)
      =ᵐ[S.measure.restrict V] (v.val j.castSucc) :=
  actualPhysicalJetRestrict_ae S degree (m+1) j.castSucc V v

theorem actualLowerJetRestrict_ambientCompact_isCompact
    (hS : S.GeometryConditions) (C : Set (Completion.Ambient d)) (hC : IsCompact C)
    (degree m : ℕ) :
    IsCompactOperator (actualLowerJetRestrict S degree m (Subtype.val ⁻¹' C)) := by
  exact (isCompactOperator_finite_pi
    (fun j : Fin (m+1) => actualPhysicalJetRestrict S degree (m+1) j.castSucc
      (Subtype.val ⁻¹' C))
    (fun j => actualPhysicalJet_ambientCompact_isCompact S hS C hC degree (m+1)
      j.castSucc (by have hj := j.isLt; simp only [Fin.val_castSucc]; omega))).clm_comp
    (PiLp.continuousLinearEquiv 2 ℝ
      (fun j : Fin (m+1) => Lp (ActualJetValue degree (m+1) j.castSucc) 2
        (S.measure.restrict (Subtype.val ⁻¹' C)))).symm.toContinuousLinearMap

theorem actualLowerJetRestrict_timeSlab_isCompact
    (hS : S.GeometryConditions) (n degree m : ℕ) :
    IsCompactOperator (actualLowerJetRestrict S degree m (actualTimeSlab S.completion n)) := by
  exact (isCompactOperator_finite_pi
    (fun j : Fin (m+1) => actualPhysicalJetRestrict S degree (m+1) j.castSucc
      (actualTimeSlab S.completion n))
    (fun j => actualPhysicalJet_timeSlab_isCompact S hS n degree (m+1)
      j.castSucc (by have hj := j.isLt; simp only [Fin.val_castSucc]; omega))).clm_comp
    (PiLp.continuousLinearEquiv 2 ℝ
      (fun j : Fin (m+1) => Lp (ActualJetValue degree (m+1) j.castSucc) 2
        (S.measure.restrict (actualTimeSlab S.completion n)))).symm.toContinuousLinearMap

#print axioms actualLowerJetRestrict_ae
#print axioms actualLowerJetRestrict_ambientCompact_isCompact
#print axioms actualLowerJetRestrict_timeSlab_isCompact

end KnotHolonomy.ContractRevision20261029.ActualLowerJetCompactRestriction
end
