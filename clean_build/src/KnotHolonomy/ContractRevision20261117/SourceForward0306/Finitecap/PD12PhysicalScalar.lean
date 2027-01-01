import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD12PhysicalPairing
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD12TensorCycle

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

/-- The output chain is computed by the actual complex relative AW map
on the actual coefficient extension of the input relative chain. -/
def relativeCapScalarChain (P : TopPair.{0}) (a : (relQ P).X 2 ⟶ coeff)
    (c : ℂ) (z : (relQ P).X 4) : (actualComplexChains.obj P.right).X 2 :=
  (complexRelativeAWChains P 2 2 (extendRelativeRationalCochain P 2 a)).hom
    (((tensorPairChainIso (complexPair P)).hom.f 4).hom (c ⊗ₜ[ℚ] z))

theorem relativeCapScalarChain_readback (P : TopPair.{0}) (a : (relQ P).X 2 ⟶ coeff)
    (c : ℂ) (z : (relQ P).X 4) :
    relativeCapScalarChain P a c z =
      (((actualTensorChainNatIso.app P.right).hom.f 2).hom
        (c ⊗ₜ[ℚ] (relativeAWChains P 2 2 a).hom z)) := by
  have h := ConcreteCategory.congr_hom (actualTensor_relativeAW P 2 2 a) (c ⊗ₜ[ℚ] z)
  change relativeCapScalarChain P a c z =
    (((actualTensorChainNatIso.app P.right).hom.f 2).hom
      ((complexify.map (relativeAWChains P 2 2 a)).hom (c ⊗ₜ[ℚ] z))) at h
  simpa only [complexify_map_tmul] using h

def rationalCapCycle (P : TopPair.{0}) (a : (relQ P).X 2 ⟶ coeff)
    (ha : (relQ P).d 3 2 ≫ a = 0) (z : (relQ P).X 4)
    (hz : ((relQ P).d 4 3).hom z = 0) : (awQChains P.right).cycles 2 :=
  (awQChains P.right).moduleCatCyclesMk ((relativeAWChains P 2 2 a).hom z) 1 (by simp)
    (cap22_cycle P a ha z hz)

theorem rationalCapCycle_i (P : TopPair.{0}) (a : (relQ P).X 2 ⟶ coeff)
    (ha : (relQ P).d 3 2 ≫ a = 0) (z : (relQ P).X 4)
    (hz : ((relQ P).d 4 3).hom z = 0) :
    ((awQChains P.right).iCycles 2).hom (rationalCapCycle P a ha z hz) =
      (relativeAWChains P 2 2 a).hom z := by
  exact HomologicalComplex.iCycles_moduleCatCyclesMk (awQChains P.right) 2
    ((relativeAWChains P 2 2 a).hom z) 1 (by simp) (cap22_cycle P a ha z hz)

theorem relativeCapScalarChain_closed (P : TopPair.{0}) (a : (relQ P).X 2 ⟶ coeff)
    (ha : (relQ P).d 3 2 ≫ a = 0) (c : ℂ) (z : (relQ P).X 4)
    (hz : ((relQ P).d 4 3).hom z = 0) :
    ((actualComplexChains.obj P.right).d 2 1).hom (relativeCapScalarChain P a c z) = 0 := by
  let w := tensorCycleAlong (actualTensorChainNatIso.app P.right) 2 c (rationalCapCycle P a ha z hz)
  have hi := tensorCycleAlong_i (actualTensorChainNatIso.app P.right) 2 c (rationalCapCycle P a ha z hz)
  change ((actualComplexChains.obj P.right).iCycles 2).hom w =
    ((actualTensorChainNatIso.app P.right).hom.f 2).hom
      (c ⊗ₜ[ℚ] ((awQChains P.right).iCycles 2).hom (rationalCapCycle P a ha z hz)) at hi
  rw [rationalCapCycle_i P a ha z hz,←relativeCapScalarChain_readback P a c z] at hi
  have hd := ConcreteCategory.congr_hom ((actualComplexChains.obj P.right).iCycles_d 2 1) w
  change ((actualComplexChains.obj P.right).d 2 1).hom
    (((actualComplexChains.obj P.right).iCycles 2).hom w) = 0 at hd
  exact (congrArg ((actualComplexChains.obj P.right).d 2 1).hom hi).symm.trans hd

/-- The cycle stores the literal complex AW output chain. -/
def relativeCapScalarCycle (P : TopPair.{0}) (a : (relQ P).X 2 ⟶ coeff)
    (ha : (relQ P).d 3 2 ≫ a = 0) (c : ℂ) (z : (relQ P).X 4)
    (hz : ((relQ P).d 4 3).hom z = 0) : (actualComplexChains.obj P.right).cycles 2 :=
  (actualComplexChains.obj P.right).moduleCatCyclesMk (relativeCapScalarChain P a c z) 1 (by simp)
    (relativeCapScalarChain_closed P a ha c z hz)

theorem relativeCapScalarCycle_i (P : TopPair.{0}) (a : (relQ P).X 2 ⟶ coeff)
    (ha : (relQ P).d 3 2 ≫ a = 0) (c : ℂ) (z : (relQ P).X 4)
    (hz : ((relQ P).d 4 3).hom z = 0) :
    ((actualComplexChains.obj P.right).iCycles 2).hom (relativeCapScalarCycle P a ha c z hz) =
      relativeCapScalarChain P a c z := by
  exact HomologicalComplex.iCycles_moduleCatCyclesMk (actualComplexChains.obj P.right) 2
    (relativeCapScalarChain P a c z) 1 (by simp) (relativeCapScalarChain_closed P a ha c z hz)

/-- Scalar extension commutes on homology because both sides are represented
by the same actual complex AW chain, not by a chosen rank isomorphism. -/
theorem relativeCapScalarCycle_class (P : TopPair.{0}) (a : (relQ P).X 2 ⟶ coeff)
    (ha : (relQ P).d 3 2 ≫ a = 0) (c : ℂ) (z : (relQ P).X 4)
    (hz : ((relQ P).d 4 3).hom z = 0) :
    ((actualComplexChains.obj P.right).homologyπ 2).hom (relativeCapScalarCycle P a ha c z hz) =
      (HomologicalComplex.homologyMap (actualTensorChainNatIso.app P.right).hom 2).hom
        (((tensorHomologyNat 2).app (awQChains P.right)).inv.hom (c ⊗ₜ[ℚ] capped P a ha z hz)) := by
  apply Eq.symm
  apply tensorHomology_representative (actualTensorChainNatIso.app P.right) 2 c
    (rationalCapCycle P a ha z hz) (relativeCapScalarCycle P a ha c z hz)
  change ((actualComplexChains.obj P.right).iCycles 2).hom (relativeCapScalarCycle P a ha c z hz) =
    ((actualTensorChainNatIso.app P.right).hom.f 2).hom
      (c ⊗ₜ[ℚ] ((awQChains P.right).iCycles 2).hom (rationalCapCycle P a ha z hz))
  rw [relativeCapScalarCycle_i P a ha c z hz,rationalCapCycle_i P a ha z hz,
    relativeCapScalarChain_readback P a c z]

theorem relativeCapScalarCycle_native_class (P : TopPair.{0}) (a : (relQ P).X 2 ⟶ coeff)
    (ha : (relQ P).d 3 2 ≫ a = 0) (c : ℂ) (z : (relQ P).X 4)
    (hz : ((relQ P).d 4 3).hom z = 0) :
    ((actualComplexChains.obj P.right).homologyπ 2).hom (relativeCapScalarCycle P a ha c z hz) =
      (tensorSingularHomologyIso P.right 2).hom.hom (c ⊗ₜ[ℚ] capped P a ha z hz) :=
  (relativeCapScalarCycle_class P a ha c z hz).trans
    (ConcreteCategory.congr_hom (actualTensorChain_homology P.right 2) (c ⊗ₜ[ℚ] capped P a ha z hz))

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)

def originalPhysicalRationalCycle : (relQ (actualCapPair x d n hn)).cycles 4 :=
  (relQ (actualCapPair x d n hn)).moduleCatCyclesMk (originalPhysicalCycle x d n hn) 3 (by simp)
    (originalPhysicalCycle_closed x d n hn)

theorem originalPhysicalRationalCycle_i :
    ((relQ (actualCapPair x d n hn)).iCycles 4).hom (originalPhysicalRationalCycle x d n hn) =
      originalPhysicalCycle x d n hn := by
  exact HomologicalComplex.iCycles_moduleCatCyclesMk (relQ (actualCapPair x d n hn)) 4
    (originalPhysicalCycle x d n hn) 3 (by simp) (originalPhysicalCycle_closed x d n hn)

theorem originalPhysicalRationalCycle_class :
    ((relQ (actualCapPair x d n hn)).homologyπ 4).hom (originalPhysicalRationalCycle x d n hn) =
      PD11.originalRelativeFundamentalClass x d n hn :=
  originalPhysicalCycle_class x d n hn

def originalComplexFundamentalCycle (c : ℂ) : (complexPairChains (actualCapPair x d n hn)).cycles 4 :=
  tensorCycleAlong (originalRelativeChainIso x d n hn) 4 c (originalPhysicalRationalCycle x d n hn)

theorem originalComplexFundamentalCycle_class (c : ℂ) :
    ((complexPairChains (actualCapPair x d n hn)).homologyπ 4).hom
      (originalComplexFundamentalCycle x d n hn c) =
    (originalRelativeHomologyIso x d n hn 4).hom.hom
      (c ⊗ₜ[ℚ] PD11.originalRelativeFundamentalClass x d n hn) := by
  have h := tensorCycleAlong_π (originalRelativeChainIso x d n hn) 4 c
    (originalPhysicalRationalCycle x d n hn)
  change _ = (originalRelativeHomologyIso x d n hn 4).hom.hom
    (c ⊗ₜ[ℚ] ((relQ (actualCapPair x d n hn)).homologyπ 4).hom
      (originalPhysicalRationalCycle x d n hn)) at h
  rw [originalPhysicalRationalCycle_class] at h
  exact h

def originalPhysicalScalarCapCycle
    (a : (relQ (actualCapPair x d n hn)).X 2 ⟶ coeff)
    (ha : (relQ (actualCapPair x d n hn)).d 3 2 ≫ a = 0) (c : ℂ) :
    (actualComplexChains.obj (capTop x d n)).cycles 2 :=
  relativeCapScalarCycle (actualCapPair x d n hn) a ha c
    (originalPhysicalCycle x d n hn) (originalPhysicalCycle_closed x d n hn)

/-- Literal chain cap by the actual complexified physical relative class. -/
theorem originalPhysicalScalarCapCycle_chain
    (a : (relQ (actualCapPair x d n hn)).X 2 ⟶ coeff)
    (ha : (relQ (actualCapPair x d n hn)).d 3 2 ≫ a = 0) (c : ℂ) :
    ((actualComplexChains.obj (capTop x d n)).iCycles 2).hom
      (originalPhysicalScalarCapCycle x d n hn a ha c) =
    (complexRelativeAWChains (actualCapPair x d n hn) 2 2
      (extendRelativeRationalCochain (actualCapPair x d n hn) 2 a)).hom
      (((complexPairChains (actualCapPair x d n hn)).iCycles 4).hom
        (originalComplexFundamentalCycle x d n hn c)) := by
  have h := tensorCycleAlong_i (originalRelativeChainIso x d n hn) 4 c
    (originalPhysicalRationalCycle x d n hn)
  change ((complexPairChains (actualCapPair x d n hn)).iCycles 4).hom
      (originalComplexFundamentalCycle x d n hn c) =
    ((originalRelativeChainIso x d n hn).hom.f 4).hom
      (c ⊗ₜ[ℚ] ((relQ (actualCapPair x d n hn)).iCycles 4).hom
        (originalPhysicalRationalCycle x d n hn)) at h
  rw [originalPhysicalRationalCycle_i x d n hn] at h
  exact (relativeCapScalarCycle_i (actualCapPair x d n hn) a ha c
    (originalPhysicalCycle x d n hn) (originalPhysicalCycle_closed x d n hn)).trans
      (congrArg (complexRelativeAWChains (actualCapPair x d n hn) 2 2
        (extendRelativeRationalCochain (actualCapPair x d n hn) 2 a)).hom h.symm)

/-- D_F scalar naturality on actual singular homology. The result cycle
is the actual complex AW cap displayed in the preceding theorem. -/
theorem originalPhysicalScalarCap_naturality
    (a : (relQ (actualCapPair x d n hn)).X 2 ⟶ coeff)
    (ha : (relQ (actualCapPair x d n hn)).d 3 2 ≫ a = 0) (c : ℂ) :
    ((actualComplexChains.obj (capTop x d n)).homologyπ 2).hom
      (originalPhysicalScalarCapCycle x d n hn a ha c) =
    (originalOrdinaryHomologyIso x d n 2).hom.hom
      (c ⊗ₜ[ℚ] PD11.originalPhysicalDuality x d n hn (relCoclass (actualCapPair x d n hn) a ha)) := by
  let P := actualCapPair x d n hn
  have hcap : capped P a ha (originalPhysicalCycle x d n hn) (originalPhysicalCycle_closed x d n hn) =
      PD11.originalPhysicalDuality x d n hn (relCoclass P a ha) := by
    calc
      _ = capH24 P (relCoclass P a ha) (relCy4 P (originalPhysicalCycle x d n hn)
          (originalPhysicalCycle_closed x d n hn)) := (capH24_representatives _ _ _ _ _).symm
      _ = _ := by rw [originalPhysicalCycle_class]; rfl
  exact (relativeCapScalarCycle_native_class P a ha c (originalPhysicalCycle x d n hn)
    (originalPhysicalCycle_closed x d n hn)).trans
      (congrArg (fun w => (tensorSingularHomologyIso P.right 2).hom.hom (c ⊗ₜ[ℚ] w)) hcap)

#print axioms originalComplexFundamentalCycle_class
#print axioms originalPhysicalScalarCapCycle_chain
#print axioms originalPhysicalScalarCap_naturality
#print axioms relativeCapScalarChain_closed
#print axioms relativeCapScalarCycle_class
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD12
