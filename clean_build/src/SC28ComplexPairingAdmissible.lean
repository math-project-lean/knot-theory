import SC28ComplexPairingFundamental
import SC28ComplexPairingCupNaturality
import P029ActualSC28Consumer

universe uRaw36

/-! The arbitrary-complex scalar theorem transported through the actual
AD06 inclusion and its explicit split-cone coboundaries. This ends at the
literal SC22 integration cup on SC25's same original fundamental cycle. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 12000
set_option maxHeartbeats 1600000
open CategoryTheory CategoryTheory.Limits
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC28ComplexPairing
open SC01 SC20Actual SC22 SC24 DG01
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
variable (raw : KnotHolonomy.FullContracts20261013.ASDSetup.Raw.{uRaw36} d.disk n x.omega)
local instance : ∀ k, AddCommGroup (Erel x d n hn k) := relativeGroups x d n hn
local instance : ∀ k, Module ℂ (Erel x d n hn k) := relativeMods x d n hn

theorem admissibleProjection_square (k : ℕ) :
    relProjection (filledSmoothBoundaryPair x d n hn) k ≫ (AD06.relativeMap x d n hn).f k =
      (SSet.chainComplexMap (filledSmoothBoundaryInclusion x d n hn).right rationalCoeff).f k ≫
        relProjection (TopPair.toSSetPair.obj (actualCapPair x d n hn)) k := by
  exact (congrArg (fun g => g.f k) (AD06.original_quotient x d n hn)).symm

theorem ordinaryFirstCup_pullback
    (A B : QValueCochain (actualCapPair x d n hn) 2) :
    (AD06.relativeMap x d n hn).f 4 ≫
      firstAWCup (TopPair.toSSetPair.obj (actualCapPair x d n hn)) 2 2 A
        (relativeForget (TopPair.toSSetPair.obj (actualCapPair x d n hn)) 2 B) =
    firstAWCup (filledSmoothBoundaryPair x d n hn) 2 2
      ((AD06.relativeMap x d n hn).f 2 ≫ A)
      (relativeForget (filledSmoothBoundaryPair x d n hn) 2
        ((AD06.relativeMap x d n hn).f 2 ≫ B)) :=
  firstCup_pullback (filledSmoothBoundaryInclusion x d n hn).right
    (AD06.relativeMap x d n hn) (admissibleProjection_square x d n hn) 2 2 A B

theorem integrationCup_ordinary_evaluation
    (a b : Erel x d n hn 2) (ha : dRel x d n hn 2 a = 0) (hb : dRel x d n hn 2 b = 0) :
    (firstIntegrationCup x d n hn 2 2 a b.val).hom
      (SC25.admissibleFundamentalChain x d n hn raw) =
    (firstAWCup (filledSmoothBoundaryPair x d n hn) 2 2
      ((AD06.relativeMap x d n hn).f 2 ≫ P029Ordinary.relativeRepresentative x d n hn raw 2 a)
      (relativeForget (filledSmoothBoundaryPair x d n hn) 2
        ((AD06.relativeMap x d n hn).f 2 ≫ P029Ordinary.relativeRepresentative x d n hn raw 2 b))).hom
      (SC25.admissibleFundamentalChain x d n hn raw) := by
  let A := P029Global.relativeIntegralLinear x d n hn 2 a
  let B := P029Global.relativeIntegralLinear x d n hn 2 b
  let A' := P029Ordinary.relativeRepresentative x d n hn raw 2 a
  let B' := P029Ordinary.relativeRepresentative x d n hn raw 2 b
  have hA := P022DR04.relative_inverse_coboundary x d n hn raw complexCoeff 1 A
    (P029Ordinary.relativeIntegral_closed x d n hn 2 a ha)
  have hB := P022DR04.relative_inverse_coboundary x d n hn raw complexCoeff 1 B
    (P029Ordinary.relativeIntegral_closed x d n hn 2 b hb)
  change A - (AD06.relativeMap x d n hn).f 2 ≫ A' =
    (AD06.relativeAdmissible x d n hn).d 2 1 ≫ _ at hA
  change B - (AD06.relativeMap x d n hn).f 2 ≫ B' =
    (AD06.relativeAdmissible x d n hn).d 2 1 ≫ _ at hB
  have h := firstCup_evaluation_cohomologous (filledSmoothBoundaryPair x d n hn)
    A ((AD06.relativeMap x d n hn).f 2 ≫ A') B ((AD06.relativeMap x d n hn).f 2 ≫ B')
    (P022DR04.relative_pullback_closed x d n hn complexCoeff 2 A'
      (P029Ordinary.relativeRepresentative_closed x d n hn raw 2 a ha))
    (P029Ordinary.relativeIntegral_closed x d n hn 2 b hb) _ _ hA hB
    (SC25.admissibleFundamentalChain x d n hn raw)
    (SC25.admissibleFundamentalChain_closed x d n hn raw)
  unfold firstIntegrationCup
  rw [← relativeIntegration_forget x d n hn 2 b]
  exact h

theorem ordinary_form_scalar_pairing
    (a b : Erel x d n hn 2) (ha : dRel x d n hn 2 a = 0) (hb : dRel x d n hn 2 b = 0) :
    SC28.Q_Z x d n hn
      (SC28.D_Z x d n hn (ordinaryClass x d n hn
        (P029Ordinary.relativeRepresentative x d n hn raw 2 a)
        (P029Ordinary.relativeRepresentative_closed x d n hn raw 2 a ha)))
      (SC28.D_Z x d n hn (ordinaryClass x d n hn
        (P029Ordinary.relativeRepresentative x d n hn raw 2 b)
        (P029Ordinary.relativeRepresentative_closed x d n hn raw 2 b hb))) =
    (firstIntegrationCup x d n hn 2 2 a b.val).hom
      (SC25.admissibleFundamentalChain x d n hn raw) := by
  let A := P029Ordinary.relativeRepresentative x d n hn raw 2 a
  let B := P029Ordinary.relativeRepresentative x d n hn raw 2 b
  have hA := P029Ordinary.relativeRepresentative_closed x d n hn raw 2 a ha
  have hB := P029Ordinary.relativeRepresentative_closed x d n hn raw 2 b hb
  have h₁ := ordinary_scalar_pairing x d n hn A B hA hB
  have h₂ := originalFundamental_admissible_evaluation x d n hn raw
    (firstAWCup (TopPair.toSSetPair.obj (actualCapPair x d n hn)) 2 2 A
      (relativeForget (TopPair.toSSetPair.obj (actualCapPair x d n hn)) 2 B))
    (firstCup_closed (TopPair.toSSetPair.obj (actualCapPair x d n hn)) A B hA hB)
  have h₃ := ConcreteCategory.congr_hom (ordinaryFirstCup_pullback x d n hn A B)
    (SC25.admissibleFundamentalChain x d n hn raw)
  exact h₁.trans (h₂.trans (h₃.trans (integrationCup_ordinary_evaluation x d n hn raw a b ha hb).symm))

theorem actual_DR04_scalar_pairing
    (a b : Cycles (dRel x d n hn) 2) :
    SC28.Q_Z x d n hn
      (SC28.D_Z x d n hn ((actualDR04Data x d n hn raw).DR_rel 2
        ((Boundaries (dRel x d n hn) (dRel_sq x d n hn) 2).mkQ a)))
      (SC28.D_Z x d n hn ((actualDR04Data x d n hn raw).DR_rel 2
        ((Boundaries (dRel x d n hn) (dRel_sq x d n hn) 2).mkQ b))) =
    (firstIntegrationCup x d n hn 2 2 a.val b.val.val).hom
      (SC25.admissibleFundamentalChain x d n hn raw) := by
  have hA := (SC28.actualDR04_relative_forward x d n hn raw 2
    ((Boundaries (dRel x d n hn) (dRel_sq x d n hn) 2).mkQ a)).trans
      (P029Ordinary.relativeH_mk x d n hn raw 2 a)
  have hB := (SC28.actualDR04_relative_forward x d n hn raw 2
    ((Boundaries (dRel x d n hn) (dRel_sq x d n hn) 2).mkQ b)).trans
      (P029Ordinary.relativeH_mk x d n hn raw 2 b)
  exact (congrArg₂ (fun A B : SC28.RelativeSingularCohomology x d n hn =>
    SC28.Q_Z x d n hn (SC28.D_Z x d n hn A) (SC28.D_Z x d n hn B)) hA hB).trans
      (ordinary_form_scalar_pairing x d n hn raw a.val b.val a.property b.property)

end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC28ComplexPairing
