import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD12ValueNaturality
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD09RationalUCTEvaluation

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory CategoryTheory.Limits

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD12
open DG01 DG01.RationalCap

/-- The rational UCT evaluation, followed by the actual coefficient
inclusion, is exactly the retained DG01 homological Kronecker pairing.
The proof reads both maps on the SAME original cocycle and cycle. -/
theorem originalKronecker_rationalUCT (K : DG01.qChains)
    (A : (K.linearYonedaObj ℚ coeff).homology 2) (Z : K.homology 2) :
    DG01.kroneckerH2 K ((originalValueHomologyMap K 2).hom A) Z =
      (PD09.rationalUCT K 2 A Z : ℂ) := by
  obtain ⟨a,ha,rfl⟩ :=
    (K.linearYonedaObj ℚ coeff).exists_homologyπ_moduleCatCyclesMk_eq 3 (by simp) A
  obtain ⟨z,hz,rfl⟩ := K.exists_homologyπ_moduleCatCyclesMk_eq 1 (by simp) Z
  have hA := HomologicalComplex.homologyMap_homologyπ_moduleCatCyclesMk
    (originalValueCochainMap K) a 3 (by simp) ha
  have haC : ((DG01.dualC K).d 2 3).hom (a ≫ originalRationalValueCast) = 0 := by
    change K.d 3 2 ≫ (a ≫ originalRationalValueCast) = 0
    change K.d 3 2 ≫ a = 0 at ha
    rw [←Category.assoc,ha,zero_comp]
  change (originalValueHomologyMap K 2).hom
      (((K.linearYonedaObj ℚ coeff).homologyπ 2).hom
        ((K.linearYonedaObj ℚ coeff).moduleCatCyclesMk a 3 (by simp) ha)) =
    DG01.coclass K (a ≫ originalRationalValueCast) haC at hA
  rw [hA]
  change DG01.kroneckerH2 K (DG01.coclass K (a ≫ originalRationalValueCast) haC)
      (DG01.cyclass K z hz) = _
  rw [DG01.kroneckerH2_onReps]
  have hup : (ComplexShape.up ℕ).next 2 = 3 := by simp
  have hdown : (ComplexShape.down ℕ).next 2 = 1 := by simp
  have ha' : ((K.linearYonedaObj ℚ coeff).d 2 ((ComplexShape.up ℕ).next 2)).hom a = 0 := by
    rw [hup]
    exact ha
  have hz' : (K.d 2 ((ComplexShape.down ℕ).next 2)).hom z = 0 := by
    rw [hdown]
    exact hz
  have hu := PD09.rationalUCT_on_representatives K 2 a ha' z hz'
  simp only [hup,hdown] at hu
  exact (congrArg (fun r : ℚ => (r : ℂ)) hu).symm

#print axioms originalKronecker_rationalUCT
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD12
