import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD11
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD12AW
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD12ValueNaturality
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD09RationalUCTEvaluation

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD12
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open DG01 DG01.RationalCap CurrentCoefficients

/-- Relative cup is the literal front/back AW map, followed by the
original quotient-forgetting evaluation in its second slot. -/
def relativeCup22 (P : TopPair.{0})
    (a b : (relQ P).X 2 ⟶ coeff) : (relQ P).X 4 ⟶ coeff :=
  relativeAWChains P 2 2 a ≫ pairπ P 2 ≫ b

theorem relativeCup22_closed (P : TopPair.{0})
    (a b : (relQ P).X 2 ⟶ coeff)
    (ha : (relQ P).d 3 2 ≫ a = 0) (hb : (relQ P).d 3 2 ≫ b = 0) :
    (relQ P).d 5 4 ≫ relativeCup22 P a b = 0 := by
  unfold relativeCup22
  rw [←Category.assoc,relLeibniz22,ha,relAW_zero,zero_add,Category.assoc]
  rw [←Category.assoc ((awQChains P.right).d 3 2),pairπ_boundary,Category.assoc,hb,comp_zero,comp_zero]

/-- The scalar cup square uses the same relative quotient and the same
native AW faces in both coefficient categories. -/
theorem actualTensor_relativeCup22 (P : TopPair.{0})
    (a b : (relQ P).X 2 ⟶ coeff) :
    (tensorPairChainIso (complexPair P)).hom.f 4 ≫
      (complexRelativeAWChains P 2 2 (extendRelativeRationalCochain P 2 a) ≫
        complexPairπ P 2 ≫ extendRelativeRationalCochain P 2 b) =
      complexify.map (relativeCup22 P a b) ≫ complexUnitIso.hom := by
  rw [extendRelativeRationalCochain_π,←Category.assoc,actualTensor_relativeAW P 2 2 a]
  rw [Category.assoc,extendRationalCochain_compare P.right 2 (pairπ P 2 ≫ b)]
  simp only [relativeCup22,Functor.map_comp,Category.assoc]

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)

/-- The pairing is fixed by the original relative fundamental class,
the actual relative cap, and the actual rational homological Kronecker
map. There is no arbitrary bilinear form parameter. -/
def originalPhysicalCupPairing :
    (dualQ (actualCapPair x d n hn)).homology 2 →ₗ[ℚ]
      (dualQ (actualCapPair x d n hn)).homology 2 →ₗ[ℚ] ℚ where
  toFun A :=
    { toFun := fun B => PD09.rationalUCT (awQChains (capTop x d n)) 2
        ((HomologicalComplex.homologyMap (forgetQ (actualCapPair x d n hn)) 2).hom B)
        (PD11.originalPhysicalCapLinear x d n hn A)
      map_add' B C := by simp only [map_add,LinearMap.add_apply]
      map_smul' c B := by simp only [map_smul,LinearMap.smul_apply,RingHom.id_apply] }
  map_add' A B := by
    ext C
    simp only [map_add,LinearMap.coe_mk,AddHom.coe_mk,LinearMap.add_apply]
  map_smul' c A := by
    ext C
    simp only [map_smul,LinearMap.coe_mk,AddHom.coe_mk,LinearMap.smul_apply,RingHom.id_apply]

theorem originalPhysicalCupPairing_cap
    (A B : (dualQ (actualCapPair x d n hn)).homology 2) :
    originalPhysicalCupPairing x d n hn A B =
      PD09.rationalUCT (awQChains (capTop x d n)) 2
        ((HomologicalComplex.homologyMap (forgetQ (actualCapPair x d n hn)) 2).hom B)
        (capH24 (actualCapPair x d n hn) A (PD11.originalRelativeFundamentalClass x d n hn)) := rfl

private theorem physicalCycle_exists :
    ∃ (z : (relQ (actualCapPair x d n hn)).X 4)
      (hz : ((relQ (actualCapPair x d n hn)).d 4 3).hom z = 0),
      relCy4 (actualCapPair x d n hn) z hz = PD11.originalRelativeFundamentalClass x d n hn :=
  (relQ (actualCapPair x d n hn)).exists_homologyπ_moduleCatCyclesMk_eq 3 (by simp)
    (PD11.originalRelativeFundamentalClass x d n hn)

/-- A representative of the already fixed physical relative class. -/
def originalPhysicalCycle := (physicalCycle_exists x d n hn).choose

theorem originalPhysicalCycle_closed :
    ((relQ (actualCapPair x d n hn)).d 4 3).hom (originalPhysicalCycle x d n hn) = 0 :=
  (physicalCycle_exists x d n hn).choose_spec.choose

theorem originalPhysicalCycle_class :
    relCy4 (actualCapPair x d n hn) (originalPhysicalCycle x d n hn)
      (originalPhysicalCycle_closed x d n hn) = PD11.originalRelativeFundamentalClass x d n hn :=
  (physicalCycle_exists x d n hn).choose_spec.choose_spec

/-- On literal cocycle representatives, the physical form evaluates the
original relative cup on this very same physical [F,B] representative. -/
theorem originalPhysicalCupPairing_representatives
    (a b : (relQ (actualCapPair x d n hn)).X 2 ⟶ coeff)
    (ha : (relQ (actualCapPair x d n hn)).d 3 2 ≫ a = 0)
    (hb : (relQ (actualCapPair x d n hn)).d 3 2 ≫ b = 0) :
    originalPhysicalCupPairing x d n hn
      (relCoclass (actualCapPair x d n hn) a ha)
      (relCoclass (actualCapPair x d n hn) b hb) =
      ((relativeCup22 (actualCapPair x d n hn) a b).hom (originalPhysicalCycle x d n hn)).down := by
  let P := actualCapPair x d n hn
  let z := originalPhysicalCycle x d n hn
  have hz := originalPhysicalCycle_closed x d n hn
  have hB := HomologicalComplex.homologyMap_homologyπ_moduleCatCyclesMk (forgetQ P) b 3 (by simp) hb
  have hb0 : (awQChains P.right).d 3 2 ≫ (pairπ P 2 ≫ b) = 0 := by
    rw [←Category.assoc,pairπ_boundary,Category.assoc,hb,comp_zero]
  have hB' : (HomologicalComplex.homologyMap (forgetQ P) 2).hom (relCoclass P b hb) =
      Absolute.relCoclass P.right (pairπ P 2 ≫ b) hb0 := hB
  rw [originalPhysicalCupPairing_cap,←originalPhysicalCycle_class,capH24_representatives]
  change PD09.rationalUCT (awQChains P.right) 2
    ((HomologicalComplex.homologyMap (forgetQ P) 2).hom (relCoclass P b hb))
    (capped P a ha z hz) = _
  rw [hB']
  change PD09.rationalUCT (awQChains P.right) 2
    (((awQChains P.right).linearYonedaObj ℚ coeff).homologyπ 2
      (((awQChains P.right).linearYonedaObj ℚ coeff).moduleCatCyclesMk
        (pairπ P 2 ≫ b) 3 (by simp) _))
    ((awQChains P.right).homologyπ 2
      ((awQChains P.right).moduleCatCyclesMk (relativeAWChains P 2 2 a z) 1 (by simp)
        (cap22_cycle P a ha z hz))) = _
  have hup : (ComplexShape.up ℕ).next 2 = 3 := by simp
  have hdown : (ComplexShape.down ℕ).next 2 = 1 := by simp
  have hb1 : (((awQChains P.right).linearYonedaObj ℚ coeff).d 2
      ((ComplexShape.up ℕ).next 2)).hom (pairπ P 2 ≫ b) = 0 := by
    rw [hup]
    exact hb0
  have hz1 : ((awQChains P.right).d 2 ((ComplexShape.down ℕ).next 2)).hom
      (relativeAWChains P 2 2 a z) = 0 := by
    rw [hdown]
    exact cap22_cycle P a ha z hz
  have hu := PD09.rationalUCT_on_representatives (awQChains P.right) 2 (pairπ P 2 ≫ b) hb1
    (relativeAWChains P 2 2 a z) hz1
  simp only [hup,hdown] at hu
  convert hu using 1
  rfl

/-- The original cup form is extended by conjugating the first scalar
factor only. Its underlying spaces are the literal original H²(F,B). -/
def originalPhysicalHermitian :=
  firstHermitianTensor (originalPhysicalCupPairing x d n hn)

theorem originalPhysicalHermitian_tmul (a b : ℂ)
    (A B : (dualQ (actualCapPair x d n hn)).homology 2) :
    originalPhysicalHermitian x d n hn (a ⊗ₜ[ℚ] A) (b ⊗ₜ[ℚ] B) =
      star a * b * (originalPhysicalCupPairing x d n hn A B : ℂ) :=
  firstHermitianTensor_tmul (originalPhysicalCupPairing x d n hn) a b A B

#print axioms relativeCup22_closed
#print axioms actualTensor_relativeCup22
#print axioms originalPhysicalCupPairing
#print axioms originalPhysicalCupPairing_representatives
#print axioms originalPhysicalHermitian_tmul
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD12
