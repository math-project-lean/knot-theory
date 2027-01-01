import P029SC28ComplexCapLinear
import P029SC28ComplexCapNaturality

/-! Actual D_Z on all complex relative singular cohomology classes.  Its
fundamental class is the original PD11/PD12 physical class, and the cap map
is the exact original complex AW operation, now descended to cohomology. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option warningAsError false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 12000
set_option maxHeartbeats 1600000
open CategoryTheory
open scoped TensorProduct
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P029SC28.Actual
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open DG01 CurrentCoefficients ComplexCap

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)

abbrev ComplexRelativeCohomology := (dualC (actualCapPair x d n hn)).homology 2

/-- Original relative fundamental class, with scalar exactly one. -/
def originalFundamental : (relC (actualCapPair x d n hn)).homology 4 :=
  ((relC (actualCapPair x d n hn)).homologyπ 4).hom
    (PD12.originalComplexFundamentalCycle x d n hn 1)

/-- The genuine physical cap at the original [F,B], on arbitrary complex
relative cohomology.  No de Rham map is used in its definition. -/
def complexD_Z : ComplexRelativeCohomology x d n hn →ₗ[ℂ] Homological x d n :=
  capH24Linear (actualCapPair x d n hn) (originalFundamental x d n hn)

theorem complexD_Z_original_cap (A : ComplexRelativeCohomology x d n hn) :
    complexD_Z x d n hn A =
      capH24 (actualCapPair x d n hn) A (originalFundamental x d n hn) := rfl

theorem originalFundamental_scalar : originalFundamental x d n hn =
    (PD12.originalRelativeHomologyIso x d n hn 4).hom.hom
      (1 ⊗ₜ[ℚ] PD11.originalRelativeFundamentalClass x d n hn) :=
  PD12.originalComplexFundamentalCycle_class x d n hn 1

theorem relative_cycle_closed (P : TopPair.{0}) (z : (relC P).cycles 4) :
    ((relC P).d 4 3).hom (((relC P).iCycles 4).hom z) = 0 :=
  ConcreteCategory.congr_hom ((relC P).iCycles_d 4 3) z

theorem relCy4_of_cycle (P : TopPair.{0}) (z : (relC P).cycles 4) :
    relCy4 P (((relC P).iCycles 4).hom z) (relative_cycle_closed P z) =
      ((relC P).homologyπ 4).hom z := by
  unfold relCy4
  congr 1
  apply (relC P).moduleCat_iCycles_injective 4
  simp only [HomologicalComplex.iCycles_moduleCatCyclesMk]

theorem complexD_Z_representative
    (a : (dualC (actualCapPair x d n hn)).X 2)
    (ha : ((dualC (actualCapPair x d n hn)).d 2 3).hom a = 0) :
    complexD_Z x d n hn (relCoclass (actualCapPair x d n hn) a ha) =
      capped (actualCapPair x d n hn) a ha
        (((relC (actualCapPair x d n hn)).iCycles 4).hom
          (PD12.originalComplexFundamentalCycle x d n hn 1))
        (relative_cycle_closed _ _) := by
  change capH24 _ _ (originalFundamental x d n hn) = _
  unfold originalFundamental
  rw [← relCy4_of_cycle]
  exact capH24_representatives _ _ _ _ _

theorem extended_rational_closed (P : TopPair.{0})
    (a : (DG01.RationalCap.relQ P).X 2 ⟶ DG01.coeff)
    (ha : (DG01.RationalCap.relQ P).d 3 2 ≫ a = 0) :
    (relC P).d 3 2 ≫ PD12.extendRelativeRationalCochain P 2 a = 0 := by
  have ha' : (DG01.RationalCap.relQ P).d 3 2 ≫
      (a ≫ PD12.originalRationalValueCast ≫ PD12.originalValueLift) = 0 := by
    rw [← Category.assoc, ha, Limits.zero_comp]
  have h := tensorCochain_coboundary (tensorPairChainIso (TopPair.toSSetPair.obj P)) 2
    (a ≫ PD12.originalRationalValueCast ≫ PD12.originalValueLift)
  rw [ha', PD12.originalValue_tensor_cochain] at h
  exact h.symm.trans (tensorCochainEquiv_zero (tensorPairChainIso (TopPair.toSSetPair.obj P)) 3)

theorem complexD_Z_rational_native
    (a : (DG01.RationalCap.relQ (actualCapPair x d n hn)).X 2 ⟶ DG01.coeff)
    (ha : (DG01.RationalCap.relQ (actualCapPair x d n hn)).d 3 2 ≫ a = 0) :
    complexD_Z x d n hn
      (relCoclass (actualCapPair x d n hn) (PD12.extendRelativeRationalCochain _ 2 a)
        (extended_rational_closed _ a ha)) =
      (PD12.originalOrdinaryHomologyIso x d n 2).hom.hom
        (1 ⊗ₜ[ℚ] PD11.originalPhysicalDuality x d n hn
          (DG01.RationalCap.relCoclass (actualCapPair x d n hn) a ha)) := by
  rw [complexD_Z_representative]
  rw [← PD12.originalPhysicalScalarCap_naturality x d n hn a ha 1]
  unfold capped ComplexCap.cyclass
  congr 1
  apply (awCChains (actualCapPair x d n hn).right).moduleCat_iCycles_injective 2
  rw [HomologicalComplex.iCycles_moduleCatCyclesMk]
  exact (PD12.originalPhysicalScalarCapCycle_chain x d n hn a ha 1).symm

theorem scalar_PD_tmul (c : ℂ) (A : RationalRelative x d n hn) :
    P029SC28.D_Z x d n hn (c ⊗ₜ[ℚ] A) =
      (PD12.originalOrdinaryHomologyIso x d n 2).hom.hom
        (c ⊗ₜ[ℚ] PD11.originalPhysicalDuality x d n hn A) := rfl

theorem complexD_Z_agrees_original_PD
    (a : (DG01.RationalCap.relQ (actualCapPair x d n hn)).X 2 ⟶ DG01.coeff)
    (ha : (DG01.RationalCap.relQ (actualCapPair x d n hn)).d 3 2 ≫ a = 0) :
    complexD_Z x d n hn
      (relCoclass (actualCapPair x d n hn) (PD12.extendRelativeRationalCochain _ 2 a)
        (extended_rational_closed _ a ha)) =
      P029SC28.D_Z x d n hn
        (1 ⊗ₜ[ℚ] DG01.RationalCap.relCoclass (actualCapPair x d n hn) a ha) := by
  rw [scalar_PD_tmul]
  exact complexD_Z_rational_native x d n hn a ha

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P029SC28.Actual

