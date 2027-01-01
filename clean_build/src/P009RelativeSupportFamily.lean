import P009RelativeFull
import P009SupportSums

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set CategoryTheory CategoryTheory.Limits
open scoped Simplicial BigOperators

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P009Relative
open SC20Actual AD02Reentry1015 AD03Reentry1023 AD05H1051 AD05T1059
open P009Applications P009SupportedPacket

variable {Y : Type} [TopologicalSpace Y]
variable (K : (Singular (Y:=Y)).Subcomplex) (hK : AffineClosed K)
variable (P : SubdivisionPacket K hK) (A : SmallApproximationPacket K hK P)
variable {J : Type} (t : Finset J) (B : J → Set Y)
variable {m : ℕ} (U : Fin m → Set Y)

/-- This target kills exactly the sum of the original support-chain images. -/
def supportFamilyRelativeAugmentation :
    relativeTotal U (supportFamilySpecies_le K t B) ⟶
      (fullPair (supportFamilySpecies_le K t B)).chainComplex rationalCoeff :=
  relativeFullAugmentation U (supportFamilySpecies_le K t B)

include A in
theorem supportFamily_relative_quasiIso (hU : ∀ i, IsOpen (U i)) (hcov : ⋃ i, U i = univ) :
    QuasiIso (supportFamilyRelativeAugmentation K t B U) :=
  relativeFullAugmentation_quasiIso U (supportFamilySpecies_le K t B)
    (supportFamily_affineClosed K hK t B) hK
    (subdivisionPacket _ (supportFamily_affineClosed K hK t B)) P
    (supportFamilySmallPacket K hK t B) A hU hcov

theorem supportFamily_quotient_denominator (q : ℕ) :
    ((fullInclusion (supportFamilySpecies_le K t B)).f q).hom.range =
      ⨆ j : {j // j ∈ t},
        ((fullInclusion (show supported K (B j.val) ≤ K from inf_le_left)).f q).hom.range :=
  supportFamily_chain_image K t B q

include A in
theorem supportFamily_relative_cycle_lift
    (hU : ∀ i, IsOpen (U i)) (hcov : ⋃ i, U i = univ)
    (q : ℕ) (c : ((fullPair (supportFamilySpecies_le K t B)).chainComplex rationalCoeff).X q)
    (hc : (((fullPair (supportFamilySpecies_le K t B)).chainComplex rationalCoeff).d q (q-1)).hom c = 0) :
    ∃ z : (relativeTotal U (supportFamilySpecies_le K t B)).X q,
      ((relativeTotal U (supportFamilySpecies_le K t B)).d q (q-1)).hom z = 0 ∧
      ∃ b : ((fullPair (supportFamilySpecies_le K t B)).chainComplex rationalCoeff).X (q+1),
        c - ((supportFamilyRelativeAugmentation K t B U).f q).hom z =
          (((fullPair (supportFamilySpecies_le K t B)).chainComplex rationalCoeff).d (q+1) q).hom b := by
  letI := supportFamily_relative_quasiIso K hK P A t B U hU hcov
  exact P009Bridge.cycle_lift_of_quasiIso (supportFamilyRelativeAugmentation K t B U) q c hc

include A in
theorem supportFamily_relative_filling_lift
    (hU : ∀ i, IsOpen (U i)) (hcov : ⋃ i, U i = univ)
    (q : ℕ) (z : (relativeTotal U (supportFamilySpecies_le K t B)).X q)
    (hz : ((relativeTotal U (supportFamilySpecies_le K t B)).d q (q-1)).hom z = 0)
    (b : ((fullPair (supportFamilySpecies_le K t B)).chainComplex rationalCoeff).X (q+1))
    (hb : (((fullPair (supportFamilySpecies_le K t B)).chainComplex rationalCoeff).d (q+1) q).hom b =
      ((supportFamilyRelativeAugmentation K t B U).f q).hom z) :
    ∃ a : (relativeTotal U (supportFamilySpecies_le K t B)).X (q+1),
      ((relativeTotal U (supportFamilySpecies_le K t B)).d (q+1) q).hom a = z := by
  letI := supportFamily_relative_quasiIso K hK P A t B U hU hcov
  exact P009Bridge.filling_lift_of_quasiIso (supportFamilyRelativeAugmentation K t B U) q z hz b hb

#print axioms supportFamily_relative_quasiIso
#print axioms supportFamily_quotient_denominator
#print axioms supportFamily_relative_cycle_lift
#print axioms supportFamily_relative_filling_lift

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P009Relative
