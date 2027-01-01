import SC28ComplexPairingScalar
import SC24FirstCup
import P029SC28ActualRelativeTerm

/-! Identification with the literal SC24 product and the actual P029
ordinary-cohomology target.  All cochain and fundamental-cycle maps are
those of the original pair, with no replacement pairing. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 12000
set_option maxHeartbeats 1600000
open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct BigOperators Simplicial

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC28ComplexPairing
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open DG01 CurrentCoefficients P029SC28.ComplexCap
attribute [local instance] complexRatModule complexRatTower

theorem cupValue_originalCup (P : TopPair.{0}) (a b : QValueCochain P 2)
    (z : (rationalRel P).X 4) :
    cupValue P z a b =
      (SC24.relativeAWCup (TopPair.toSSetPair.obj P) 2 2 a
        (SC20Actual.relativeForget (TopPair.toSSetPair.obj P) 2 b)).hom z := by
  obtain ⟨f, hf⟩ := relative_finite_representation P z
  change (cupChain P a b) z = _
  rw [← hf]
  simp only [Finsupp.sum, map_sum, map_smul]
  apply Finset.sum_congr rfl
  intro s hs
  congr 1
  rw [cupChain_apply, cupValue_generator]
  have h := SC24.relativeAWCup_simplex (TopPair.toSSetPair.obj P) 2 2 a
    (SC20Actual.relativeForget (TopPair.toSSetPair.obj P) 2 b) s
  exact h.symm

theorem firstCupValue_originalCup (P : TopPair.{0}) (a b : QValueCochain P 2)
    (z : (rationalRel P).X 4) :
    cupValue P z (conjugateCochain P 2 a) b =
      (SC24.firstAWCup (TopPair.toSSetPair.obj P) 2 2 a
        (SC20Actual.relativeForget (TopPair.toSSetPair.obj P) 2 b)).hom z := by
  exact cupValue_originalCup P (conjugateCochain P 2 a) b z

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)

def ordinaryClass (a : QValueCochain (actualCapPair x d n hn) 2)
    (ha : (rationalRel (actualCapPair x d n hn)).d 3 2 ≫ a = 0) :
    SC28.RelativeSingularCohomology x d n hn :=
  P022Homological.cochainClass
    (P022Homological.coefficientDualComplex ℂ SC20Actual.complexCoeff
      (AD06.relativeOrdinary x d n hn)) 2 a ha

theorem ordinaryClass_extended (a : QValueCochain (actualCapPair x d n hn) 2)
    (ha : (rationalRel (actualCapPair x d n hn)).d 3 2 ≫ a = 0) :
    (P029SC28.CoefficientBridge.originalRelativeCohomologyIso x d n hn 2).hom.hom
      (ordinaryClass x d n hn a ha) =
      relCoclass (actualCapPair x d n hn) (extendValue _ 2 a) (extendValue_closed _ a ha) := by
  unfold ordinaryClass
  rw [P029SC28.CoefficientBridge.originalRelativeCohomologyIso_class]
  unfold P022Homological.cochainClass relCoclass
  congr 1
  apply (dualC (actualCapPair x d n hn)).moduleCat_iCycles_injective 2
  simp only [HomologicalComplex.iCycles_moduleCatCyclesMk]
  have h := ConcreteCategory.congr_hom
    (P022Homological.cochainCyclesToCategorical_i (dualC (actualCapPair x d n hn)) 2)
    (⟨(extendValue (actualCapPair x d n hn) 2 a), extendValue_closed _ a ha⟩ :
      P022Homological.cochainCycleSpace (dualC (actualCapPair x d n hn)) 2)
  exact h

theorem capValue_SC28 (a : QValueCochain (actualCapPair x d n hn) 2)
    (ha : (rationalRel (actualCapPair x d n hn)).d 3 2 ≫ a = 0) :
    capValue x d n hn a ha = SC28.D_Z x d n hn (ordinaryClass x d n hn a ha) := by
  rw [capValue_actual]
  change P029SC28.Actual.complexD_Z x d n hn _ =
    P029SC28.Actual.complexD_Z x d n hn
      ((P029SC28.CoefficientBridge.originalRelativeCohomologyIso x d n hn 2).hom.hom
        (ordinaryClass x d n hn a ha))
  rw [ordinaryClass_extended]

theorem ordinary_scalar_pairing (a b : QValueCochain (actualCapPair x d n hn) 2)
    (ha : (rationalRel (actualCapPair x d n hn)).d 3 2 ≫ a = 0)
    (hb : (rationalRel (actualCapPair x d n hn)).d 3 2 ≫ b = 0) :
    SC28.Q_Z x d n hn
      (SC28.D_Z x d n hn (ordinaryClass x d n hn a ha))
      (SC28.D_Z x d n hn (ordinaryClass x d n hn b hb)) =
      (SC24.firstAWCup (TopPair.toSSetPair.obj (actualCapPair x d n hn)) 2 2 a
        (SC20Actual.relativeForget (TopPair.toSSetPair.obj (actualCapPair x d n hn)) 2 b)).hom
        (PD12.originalPhysicalCycle x d n hn) := by
  rw [← capValue_SC28, ← capValue_SC28]
  exact (arbitrary_complex_scalar_pairing x d n hn a b ha hb).trans
    (firstCupValue_originalCup _ a b _)

end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC28ComplexPairing
