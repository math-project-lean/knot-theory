import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD12PhysicalScalar
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD12PhysicalCupScalar
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD12PhysicalKronecker
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD12SplitHomology
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD12Deck

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory
open scoped TensorProduct

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open DG01 DG01.RationalCap CurrentCoefficients SC20Actual

/-- Original PD12 on the retained SC20 singular quotient. The physical
cap/cup statements use the new PD11 D_F and its same original [F,B].
The coefficient maps are actual chain/cochain comparisons, and the
Hermitian form is the original physical cup form, not an input pairing. -/
structure PD12Data : Prop where
  carrier_exact (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n) :
    PD12.originalCarrier x d n hn = actualSC20Current x d n hn
  relative_chain_exact (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n) :
    PD12.originalRelativeChainIso x d n hn = tensorPairChainIso (originalBoundarySimplicialPair x d n hn)
  quotient_square (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n) :
    complexifyChain.map ((originalBoundarySimplicialPair x d n hn).chainComplexπ rationalCoeff) ≫
      (PD12.originalRelativeChainIso x d n hn).hom =
    (tensorSSetActualNat.app (originalBoundarySimplicialPair x d n hn).right).hom ≫
      (originalBoundarySimplicialPair x d n hn).chainComplexπ ccCoeff
  admissible_square (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n) :
    complexifyChain.map (PD12.originalCarrier x d n hn).relativeComparison ≫
      (PD12.originalRelativeChainIso x d n hn).hom =
    (PD12.originalCarrier x d n hn).smoothRelativeComplex.hom ≫
      SSetPair.chainComplexMap (filledSmoothBoundaryInclusion x d n hn) ccCoeff
  relative_homology_inverse (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n) (q : ℕ) :
    (PD12.originalRelativeHomologyIso x d n hn q).hom ≫
      (PD12.originalRelativeHomologyIso x d n hn q).inv = 𝟙 _ ∧
    (PD12.originalRelativeHomologyIso x d n hn q).inv ≫
      (PD12.originalRelativeHomologyIso x d n hn q).hom = 𝟙 _
  ordinary_homology_inverse (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n q : ℕ) :
    (PD12.originalOrdinaryHomologyIso x d n q).hom ≫
      (PD12.originalOrdinaryHomologyIso x d n q).inv = 𝟙 _ ∧
    (PD12.originalOrdinaryHomologyIso x d n q).inv ≫
      (PD12.originalOrdinaryHomologyIso x d n q).hom = 𝟙 _
  relative_degree_splits (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n) (q : ℕ) :
    Nonempty (PD12.RationalDegreeSplitData (filledRelativeQChains x d n hn) q)
  ordinary_degree_splits (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n q : ℕ) :
    Nonempty (PD12.RationalDegreeSplitData (awQChains (capTop x d n)) q)
  cochain_closed (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n) (q : ℕ)
      (a : QComplexCochain (filledRelativeQChains x d n hn) q) :
    ((actualFilledRelativeComplexChains x d n hn).sc q).f ≫
      PD12.originalRelativeCochainEquiv x d n hn q a = 0 ↔
    ((filledRelativeQChains x d n hn).sc q).f ≫ a = 0
  cochain_differential (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n) (q : ℕ)
      (a : QComplexCochain (filledRelativeQChains x d n hn) q) :
    PD12.originalRelativeCochainEquiv x d n hn (q+1)
      ((filledRelativeQChains x d n hn).d (q+1) q ≫ a) =
    (actualFilledRelativeComplexChains x d n hn).d (q+1) q ≫
      PD12.originalRelativeCochainEquiv x d n hn q a
  kronecker_scalar (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n) (q : ℕ)
      (a : QComplexCochain (filledRelativeQChains x d n hn) q)
      (ha : ((filledRelativeQChains x d n hn).sc q).f ≫ a = 0) (c : ℂ)
      (z : (filledRelativeQChains x d n hn).homology q) :
    chainKronecker ((actualFilledRelativeComplexChains x d n hn).sc q)
      (PD12.originalRelativeCochainEquiv x d n hn q a)
      (tensorCochain_closed (PD12.originalRelativeChainIso x d n hn) q a ha)
      ((PD12.originalRelativeHomologyIso x d n hn q).hom (c ⊗ₜ[ℚ] z)) =
    c • (show complexCoefficient from chainKronecker ((filledRelativeQChains x d n hn).sc q) a ha z)
  physical_class_scalar (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n) (c : ℂ) :
    ((PD12.complexPairChains (actualCapPair x d n hn)).homologyπ 4).hom
      (PD12.originalComplexFundamentalCycle x d n hn c) =
    (PD12.originalRelativeHomologyIso x d n hn 4).hom.hom
      (c ⊗ₜ[ℚ] PD11.originalRelativeFundamentalClass x d n hn)
  physical_cap_chain (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
      (a : (relQ (actualCapPair x d n hn)).X 2 ⟶ coeff)
      (ha : (relQ (actualCapPair x d n hn)).d 3 2 ≫ a = 0) (c : ℂ) :
    ((actualComplexChains.obj (capTop x d n)).iCycles 2).hom
      (PD12.originalPhysicalScalarCapCycle x d n hn a ha c) =
    (PD12.complexRelativeAWChains (actualCapPair x d n hn) 2 2
      (PD12.extendRelativeRationalCochain (actualCapPair x d n hn) 2 a)).hom
      (((PD12.complexPairChains (actualCapPair x d n hn)).iCycles 4).hom
        (PD12.originalComplexFundamentalCycle x d n hn c))
  DF_scalar (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
      (a : (relQ (actualCapPair x d n hn)).X 2 ⟶ coeff)
      (ha : (relQ (actualCapPair x d n hn)).d 3 2 ≫ a = 0) (c : ℂ) :
    ((actualComplexChains.obj (capTop x d n)).homologyπ 2).hom
      (PD12.originalPhysicalScalarCapCycle x d n hn a ha c) =
    (PD12.originalOrdinaryHomologyIso x d n 2).hom.hom
      (c ⊗ₜ[ℚ] PD11.originalPhysicalDuality x d n hn (relCoclass (actualCapPair x d n hn) a ha))
  cup_scalar (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
      (a b : (relQ (actualCapPair x d n hn)).X 2 ⟶ coeff)
      (ha : (relQ (actualCapPair x d n hn)).d 3 2 ≫ a = 0)
      (hb : (relQ (actualCapPair x d n hn)).d 3 2 ≫ b = 0) (c : ℂ) :
    (chainKronecker ((PD12.complexPairChains (actualCapPair x d n hn)).sc 4)
      (PD12.complexRelativeCup22 (actualCapPair x d n hn) a b)
      (PD12.complexRelativeCup22_closed _ a b ha hb)).hom
        ((PD12.originalRelativeHomologyIso x d n hn 4).hom.hom
          (c ⊗ₜ[ℚ] PD11.originalRelativeFundamentalClass x d n hn)) =
    c • (ULift.up (PD12.originalPhysicalCupPairing x d n hn
      (relCoclass (actualCapPair x d n hn) a ha)
      (relCoclass (actualCapPair x d n hn) b hb) : ℂ) : complexCoefficient)
  native_physical_pairing (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
      (A B : (dualQ (actualCapPair x d n hn)).homology 2) :
    kroneckerH2 (awQChains (capTop x d n))
      ((forgetCapH2 x d n hn).hom ((PD12.originalCapRelativeValue x d n hn).hom B))
      (PD11.originalPhysicalDuality x d n hn A) =
        (PD12.originalPhysicalCupPairing x d n hn A B : ℂ)
  hermitian_first_slot (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n) (a b : ℂ)
      (A B : (dualQ (actualCapPair x d n hn)).homology 2) :
    PD12.originalPhysicalHermitian x d n hn (a ⊗ₜ[ℚ] A) (b ⊗ₜ[ℚ] B) =
      star a * b * kroneckerH2 (awQChains (capTop x d n))
        ((forgetCapH2 x d n hn).hom ((PD12.originalCapRelativeValue x d n hn).hom B))
        (PD11.originalPhysicalDuality x d n hn A)
  extension_value_square (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n) :
    extendRationalH2 x d n hn ≫ PD12.originalDoubleAbsoluteValue x d n hn =
      PD12.originalCapRelativeValue x d n hn ≫ capExtensionH2 x d n hn
  positive_deck_scalar (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n) (q : ℕ)
      (z : complexify.obj ((rationalH q).obj (TopCat.of (Filled x d n)))) :
    PD12.originalComplexDeck x d n hn q ((PD12.originalOrdinaryHomologyIso x d n q).hom z) =
      (PD12.originalOrdinaryHomologyIso x d n q).hom
        (complexify.map (PD12.originalRationalDeck x d n hn q) z)
  conjugation_involutive (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n q : ℕ)
      (z : (complexH q).obj (TopCat.of (Filled x d n))) :
    PD12.originalConjugation x d n q (PD12.originalConjugation x d n q z) = z
  positive_deck_conjugation (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n) (q : ℕ)
      (z : (complexH q).obj (TopCat.of (Filled x d n))) :
    PD12.originalComplexDeck x d n hn q (PD12.originalConjugation x d n q z) =
      PD12.originalConjugation x d n q (PD12.originalComplexDeck x d n hn q z)
  eta_conjugation (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n) (q : ℕ) (η : ℂ)
      (z : (complexH q).obj (TopCat.of (Filled x d n)))
      (hz : PD12.originalComplexDeck x d n hn q z = η • z) :
    PD12.originalComplexDeck x d n hn q (PD12.originalConjugation x d n q z) =
      star η • PD12.originalConjugation x d n q z

namespace PD12
theorem actual : PD12Data := by
  constructor
  · exact originalCarrier_exact
  · exact originalRelativeChainIso_exact
  · exact originalQuotientSquare
  · exact originalAdmissibleSquare
  · intro x d n hn q
    exact ⟨originalRelativeHomology_left x d n hn q,originalRelativeHomology_right x d n hn q⟩
  · intro x d n q
    exact ⟨(originalOrdinaryHomologyIso x d n q).hom_inv_id,
      (originalOrdinaryHomologyIso x d n q).inv_hom_id⟩
  · intro x d n hn q
    exact ⟨originalRelativeDegreeSplit x d n hn q⟩
  · intro x d n q
    exact ⟨originalOrdinaryDegreeSplit x d n q⟩
  · exact originalRelativeCochain_closed_iff
  · exact originalRelativeCochain_d
  · exact originalKroneckerScalar
  · exact originalComplexFundamentalCycle_class
  · exact originalPhysicalScalarCapCycle_chain
  · exact originalPhysicalScalarCap_naturality
  · exact originalPhysicalCupScalar
  · exact originalPhysicalCupPairing_native
  · exact originalPhysicalHermitian_native
  · exact originalExtensionValueSquare
  · exact originalDeck_extension
  · exact originalConjugation_involutive
  · exact originalDeck_conjugation
  · exact originalConjugation_eta

#print axioms actual
#print axioms originalPhysicalScalarCap_naturality
#print axioms originalPhysicalCupScalar
#print axioms originalPhysicalHermitian_native
end PD12
end KnotHolonomy.ContractRevision20261117.SourceForward0306
