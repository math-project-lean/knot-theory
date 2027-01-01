import SC28ComplexPairingApproximation

/-! The actual complex cap as a linear map on closed value cochains,
with the same PD11/PD12 fundamental class and rational cap readback. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 12000
set_option maxHeartbeats 1600000
open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct BigOperators

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC28ComplexPairing
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open DG01 CurrentCoefficients P029SC28.ComplexCap
attribute [local instance] complexRatModule complexRatTower

def valueDelta (P : TopPair.{0}) : QValueCochain P 2 →ₗ[ℂ] QValueCochain P 3 where
  toFun a := (rationalRel P).d 3 2 ≫ a
  map_add' a b := by simp only [Preadditive.comp_add]
  map_smul' c a := by ext v; rfl

def valueCycles (P : TopPair.{0}) : Submodule ℂ (QValueCochain P 2) :=
  LinearMap.ker (valueDelta P)

def valueCycle (P : TopPair.{0}) (a : QValueCochain P 2)
    (ha : (rationalRel P).d 3 2 ≫ a = 0) : valueCycles P := ⟨a, ha⟩

def valueCycleLinear (P : TopPair.{0}) : valueCycles P →ₗ[ℂ] (dualC P).cycles 2 where
  toFun a := (dualC P).moduleCatCyclesMk (extendValue P 2 a.val) 3 (by simp)
    (extendValue_closed P a.val a.property)
  map_add' a b := by
    apply (dualC P).moduleCat_iCycles_injective 2
    simp only [map_add, HomologicalComplex.iCycles_moduleCatCyclesMk]
    exact map_add (extendValue P 2) a.val b.val
  map_smul' c a := by
    apply (dualC P).moduleCat_iCycles_injective 2
    simp only [map_smul, HomologicalComplex.iCycles_moduleCatCyclesMk]
    exact map_smul (extendValue P 2) c a.val

def valueClassLinear (P : TopPair.{0}) : valueCycles P →ₗ[ℂ] (dualC P).homology 2 :=
  ((dualC P).homologyπ 2).hom.comp (valueCycleLinear P)

theorem valueClassLinear_apply (P : TopPair.{0}) (a : QValueCochain P 2)
    (ha : (rationalRel P).d 3 2 ≫ a = 0) :
    valueClassLinear P (valueCycle P a ha) =
      relCoclass P (extendValue P 2 a) (extendValue_closed P a ha) := rfl

theorem castRational_closed (P : TopPair.{0})
    (a : (rationalRel P).X 2 ⟶ DG01.coeff)
    (ha : (rationalRel P).d 3 2 ≫ a = 0) :
    (rationalRel P).d 3 2 ≫ castRational P 2 a = 0 := by
  change (rationalRel P).d 3 2 ≫ (a ≫ PD12.originalRationalValueCast) = 0
  rw [← Category.assoc, ha, zero_comp]

theorem valueCycle_partial (P : TopPair.{0}) (a : QValueCochain P 2)
    (ha : (rationalRel P).d 3 2 ≫ a = 0) (S : Finset ScalarIndex) :
    valueCycle P (partialCochain P 2 a S) (partialCochain_closed P a ha S) =
      ∑ i ∈ S, scalarBasis i • valueCycle P (castRational P 2 (rationalCoordinate P 2 a i))
        (castRational_closed P _ (rationalCoordinate_closed P a ha i)) := by
  apply Subtype.ext
  change (valueCycles P).subtype
    (valueCycle P (partialCochain P 2 a S) (partialCochain_closed P a ha S)) =
    (valueCycles P).subtype (∑ i ∈ S, scalarBasis i • valueCycle P
      (castRational P 2 (rationalCoordinate P 2 a i))
      (castRational_closed P _ (rationalCoordinate_closed P a ha i)))
  rw [map_sum]
  simp only [map_smul]
  exact partialCochain_sum P 2 a S

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)

def capValueLinear : valueCycles (actualCapPair x d n hn) →ₗ[ℂ] P029SC28.Homological x d n :=
  (P029SC28.Actual.complexD_Z x d n hn).comp (valueClassLinear (actualCapPair x d n hn))

def capValue (a : QValueCochain (actualCapPair x d n hn) 2)
    (ha : (rationalRel (actualCapPair x d n hn)).d 3 2 ≫ a = 0) : P029SC28.Homological x d n :=
  capValueLinear x d n hn (valueCycle _ a ha)

theorem capValue_actual (a : QValueCochain (actualCapPair x d n hn) 2)
    (ha : (rationalRel (actualCapPair x d n hn)).d 3 2 ≫ a = 0) :
    capValue x d n hn a ha = P029SC28.Actual.complexD_Z x d n hn
      (relCoclass (actualCapPair x d n hn) (extendValue _ 2 a) (extendValue_closed _ a ha)) := rfl

theorem originalFundamental_chain :
    ((relC (actualCapPair x d n hn)).iCycles 4).hom
      (PD12.originalComplexFundamentalCycle x d n hn 1) =
      embedRelative (actualCapPair x d n hn) 4 (PD12.originalPhysicalCycle x d n hn) := by
  have h := PD12.tensorCycleAlong_i (PD12.originalRelativeChainIso x d n hn) 4 1
    (PD12.originalPhysicalRationalCycle x d n hn)
  change ((relC (actualCapPair x d n hn)).iCycles 4).hom
    (PD12.originalComplexFundamentalCycle x d n hn 1) =
    ((PD12.originalRelativeChainIso x d n hn).hom.f 4).hom
      (1 ⊗ₜ[ℚ] ((rationalRel (actualCapPair x d n hn)).iCycles 4).hom
        (PD12.originalPhysicalRationalCycle x d n hn)) at h
  rw [PD12.originalPhysicalRationalCycle_i] at h
  exact h

theorem capValue_of_capAt_eq
    (a b : QValueCochain (actualCapPair x d n hn) 2)
    (ha : (rationalRel (actualCapPair x d n hn)).d 3 2 ≫ a = 0)
    (hb : (rationalRel (actualCapPair x d n hn)).d 3 2 ≫ b = 0)
    (h : capAt (actualCapPair x d n hn) (PD12.originalPhysicalCycle x d n hn) a =
      capAt (actualCapPair x d n hn) (PD12.originalPhysicalCycle x d n hn) b) :
    capValue x d n hn a ha = capValue x d n hn b hb := by
  rw [capValue_actual, capValue_actual, P029SC28.Actual.complexD_Z_representative,
    P029SC28.Actual.complexD_Z_representative]
  unfold capped P029SC28.ComplexCap.cyclass
  congr 1
  apply (awCChains (actualCapPair x d n hn).right).moduleCat_iCycles_injective 2
  simp only [HomologicalComplex.iCycles_moduleCatCyclesMk]
  rw [originalFundamental_chain]
  exact h

theorem capValue_castRational
    (a : (rationalRel (actualCapPair x d n hn)).X 2 ⟶ DG01.coeff)
    (ha : (rationalRel (actualCapPair x d n hn)).d 3 2 ≫ a = 0) :
    capValue x d n hn (castRational _ 2 a) (castRational_closed _ a ha) =
      P029SC28.D_Z x d n hn
        (1 ⊗ₜ[ℚ] DG01.RationalCap.relCoclass (actualCapPair x d n hn) a ha) := by
  rw [capValue_actual]
  have hclass : relCoclass (actualCapPair x d n hn)
      (extendValue _ 2 (castRational _ 2 a))
      (extendValue_closed _ _ (castRational_closed _ a ha)) =
      relCoclass (actualCapPair x d n hn) (PD12.extendRelativeRationalCochain _ 2 a)
        (P029SC28.Actual.extended_rational_closed _ a ha) := by
    unfold relCoclass
    congr 1
    apply (dualC (actualCapPair x d n hn)).moduleCat_iCycles_injective 2
    simp only [HomologicalComplex.iCycles_moduleCatCyclesMk]
    exact extendValue_cast _ 2 a
  exact (congrArg (P029SC28.Actual.complexD_Z x d n hn) hclass).trans
    (P029SC28.Actual.complexD_Z_agrees_original_PD x d n hn a ha)

theorem capValue_partial (a : QValueCochain (actualCapPair x d n hn) 2)
    (ha : (rationalRel (actualCapPair x d n hn)).d 3 2 ≫ a = 0) (S : Finset ScalarIndex) :
    capValue x d n hn (partialCochain _ 2 a S) (partialCochain_closed _ a ha S) =
      ∑ i ∈ S, scalarBasis i • P029SC28.D_Z x d n hn
        (1 ⊗ₜ[ℚ] DG01.RationalCap.relCoclass (actualCapPair x d n hn)
          (rationalCoordinate _ 2 a i) (rationalCoordinate_closed _ a ha i)) := by
  change capValueLinear x d n hn (valueCycle (actualCapPair x d n hn)
    (partialCochain _ 2 a S) (partialCochain_closed _ a ha S)) = _
  rw [valueCycle_partial (actualCapPair x d n hn) a ha S, map_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [map_smul]
  exact congrArg (fun v => scalarBasis i • v) (capValue_castRational x d n hn _
    (rationalCoordinate_closed _ a ha i))

end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC28ComplexPairing
