import SC28ComplexPairingCoordinates
import SC28ComplexPairingSimplexSpan
import P029SC28CoefficientBridge
import P029SC28ActualComplexD

/-! The finite dependence of the exact complex AW cap on a fixed rational
chain.  Scalar extension is the original PD12 map on the original quotient. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 12000
set_option maxHeartbeats 1600000
open CategoryTheory CategoryTheory.Limits
open scoped Simplicial TensorProduct BigOperators

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC28ComplexPairing
open DG01 CurrentCoefficients P029SC28.ComplexCap

local instance complexRatModule (V : ModuleCat.{0} ℂ) : Module ℚ V :=
  Module.compHom V (algebraMap ℚ ℂ)
local instance complexRatTower (V : ModuleCat.{0} ℂ) : IsScalarTower ℚ ℂ V :=
  IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)

abbrev rationalRel (P : TopPair.{0}) := DG01.RationalCap.relQ P
abbrev rationalπ (P : TopPair.{0}) (k : ℕ) := DG01.RationalCap.pairπ P k
abbrev QValueCochain (P : TopPair.{0}) (k : ℕ) :=
  (rationalRel P).X k ⟶ SC20Actual.complexCoeff

def extendValue (P : TopPair.{0}) (k : ℕ) :
    QValueCochain P k ≃ₗ[ℂ] ((relC P).X k ⟶ ccCoeff) :=
  P029SC28.CoefficientBridge.scalarCochainEquiv (tensorPairChainIso (TopPair.toSSetPair.obj P)) k

def embedRelative (P : TopPair.{0}) (k : ℕ) :
    (rationalRel P).X k →ₗ[ℚ] (relC P).X k :=
  (((tensorPairChainIso (TopPair.toSSetPair.obj P)).hom.f k).hom.restrictScalars ℚ).comp
    (TensorProduct.mk ℚ ℂ ((rationalRel P).X k) 1)

def embedAbsolute (X : TopCat.{0}) (k : ℕ) :
    (DG01.RationalCap.awQChains X).X k →ₗ[ℚ] (awCChains X).X k :=
  (((actualTensorChainNatIso.app X).hom.f k).hom.restrictScalars ℚ).comp
    (TensorProduct.mk ℚ ℂ ((DG01.RationalCap.awQChains X).X k) 1)

theorem extendValue_apply (P : TopPair.{0}) (k : ℕ)
    (a : QValueCochain P k) (z : (rationalRel P).X k) :
    (extendValue P k a).hom (embedRelative P k z) = ULift.up (a.hom z) := by
  change tensorCochain _ k (a ≫ PD12.originalValueLift)
    (((tensorPairChainIso (TopPair.toSSetPair.obj P)).hom.f k).hom (1 ⊗ₜ[ℚ] z)) = _
  have h := tensorCochain_on_pure_tensor
    (tensorPairChainIso (TopPair.toSSetPair.obj P)) k (a ≫ PD12.originalValueLift) 1 z
  change (tensorCochain _ k (a ≫ PD12.originalValueLift)).hom
    (((tensorPairChainIso (TopPair.toSSetPair.obj P)).hom.f k).hom (1 ⊗ₜ[ℚ] z)) =
      (1 : ℂ) • (ULift.up (a.hom z) : ccCoeff) at h
  simpa only [one_smul] using h

theorem embedRelative_projection (P : TopPair.{0}) (k : ℕ)
    (z : (DG01.RationalCap.awQChains P.right).X k) :
    embedRelative P k ((rationalπ P k).hom z) =
      (pairπ P k).hom (embedAbsolute P.right k z) := by
  have h := ConcreteCategory.congr_hom (PD12.tensorPairDegree_π P k) (1 ⊗ₜ[ℚ] z)
  change ((tensorPairChainIso (TopPair.toSSetPair.obj P)).hom.f k).hom
    ((complexify.map (rationalπ P k)).hom (1 ⊗ₜ[ℚ] z)) =
      (pairπ P k).hom (((actualTensorChainNatIso.app P.right).hom.f k).hom (1 ⊗ₜ[ℚ] z)) at h
  rw [complexify_map_tmul] at h
  exact h

def qGenerator (X : TopCat.{0}) (k : ℕ) (s : simplex X k) :
    (DG01.RationalCap.awQChains X).X k :=
  (TopCat.toSSet.obj X).ιChainComplex (R := DG01.coeff) s (ULift.up 1)

def cGenerator (X : TopCat.{0}) (k : ℕ) (s : simplex X k) : (awCChains X).X k :=
  (TopCat.toSSet.obj X).ιChainComplex (R := ccCoeff) s (ULift.up 1)

theorem embedAbsolute_generator (X : TopCat.{0}) (k : ℕ) (s : simplex X k) :
    embedAbsolute X k (qGenerator X k s) = cGenerator X k s := by
  change ((actualTensorChainNatIso.app X).hom.f k).hom
    (1 ⊗ₜ[ℚ] ((TopCat.toSSet.obj X).ιChainComplex (R := DG01.coeff) s).hom (ULift.up 1)) =
      ((TopCat.toSSet.obj X).ιChainComplex (R := ccCoeff) s).hom (ULift.up 1)
  have h := ConcreteCategory.congr_hom (actualTensorChainNatIso_simplex X s)
    (1 ⊗ₜ[ℚ] (ULift.up (1 : ℚ)))
  change ((actualTensorChainNatIso.app X).hom.f k).hom
    ((complexify.map ((TopCat.toSSet.obj X).ιChainComplex (R := DG01.coeff) s)).hom
      (1 ⊗ₜ[ℚ] (ULift.up (1 : ℚ)))) =
    ((TopCat.toSSet.obj X).ιChainComplex (R := ccCoeff) s).hom
      (complexUnitIso.hom.hom (1 ⊗ₜ[ℚ] (ULift.up (1 : ℚ)))) at h
  rw [complexify_map_tmul, complexUnitIso_one] at h
  simpa only [ULift.down_up, Rat.cast_one] using h

theorem cGenerator_coefficient (X : TopCat.{0}) (k : ℕ) (s : simplex X k) (c : ℂ) :
    (TopCat.toSSet.obj X).ιChainComplex (R := ccCoeff) s (ULift.up c) =
      c • cGenerator X k s := by
  have hc : (ULift.up c : ccCoeff) = c • (ULift.up (1 : ℂ)) := by
    ext
    simp
  rw [hc]
  exact map_smul _ c (ULift.up (1 : ℂ))

def capAt (P : TopPair.{0}) (z : (rationalRel P).X 4) :
    QValueCochain P 2 →ₗ[ℂ] (awCChains P.right).X 2 where
  toFun a := (relativeAW P 2 2 (extendValue P 2 a)).hom (embedRelative P 4 z)
  map_add' a b := by
    rw [map_add, relAW_add]
    rfl
  map_smul' c a := by
    rw [map_smul, relAW_smul]
    rfl

def capChain (P : TopPair.{0}) (a : QValueCochain P 2) :
    (rationalRel P).X 4 →ₗ[ℚ] (awCChains P.right).X 2 :=
  ((relativeAW P 2 2 (extendValue P 2 a)).hom.restrictScalars ℚ).comp (embedRelative P 4)

theorem capChain_apply (P : TopPair.{0}) (a : QValueCochain P 2)
    (z : (rationalRel P).X 4) : capChain P a z = capAt P z a := rfl

theorem capAt_generator (P : TopPair.{0}) (a : QValueCochain P 2)
    (s : simplex P.right 4) :
    capAt P ((rationalπ P 4).hom (qGenerator P.right 4 s)) a =
      a.hom ((rationalπ P 2).hom (qGenerator P.right 2 (DG01.awFaces P.right 2 2 s).1)) •
        cGenerator P.right 2 (DG01.awFaces P.right 2 2 s).2 := by
  change (relativeAW P 2 2 (extendValue P 2 a)).hom
    (embedRelative P 4 ((rationalπ P 4).hom (qGenerator P.right 4 s))) = _
  rw [embedRelative_projection, embedAbsolute_generator]
  have hπ := ConcreteCategory.congr_hom (relativeAW_π P 2 2 (extendValue P 2 a))
    (cGenerator P.right 4 s)
  change (relativeAW P 2 2 (extendValue P 2 a)).hom
    ((pairπ P 4).hom (cGenerator P.right 4 s)) =
    (complexAW P.right 2 2 (pairπ P 2 ≫ extendValue P 2 a)).hom
    (cGenerator P.right 4 s) at hπ
  refine hπ.trans ?_
  have hs := ConcreteCategory.congr_hom
    (complexAW_simplex P.right 2 2 (pairπ P 2 ≫ extendValue P 2 a) s) (ULift.up (1 : ℂ))
  change (complexAW P.right 2 2 (pairπ P 2 ≫ extendValue P 2 a)).hom
    (cGenerator P.right 4 s) = (TopCat.toSSet.obj P.right).ιChainComplex
    (R := ccCoeff) (DG01.awFaces P.right 2 2 s).2
      ((extendValue P 2 a).hom ((pairπ P 2).hom
        (cGenerator P.right 2 (DG01.awFaces P.right 2 2 s).1))) at hs
  refine hs.trans ?_
  have hemb := (embedRelative_projection P 2
    (qGenerator P.right 2 (DG01.awFaces P.right 2 2 s).1)).trans
      (congrArg (pairπ P 2).hom
        (embedAbsolute_generator P.right 2 (DG01.awFaces P.right 2 2 s).1))
  have hfront := (congrArg (extendValue P 2 a).hom hemb).symm.trans
    (extendValue_apply P 2 a
      ((rationalπ P 2).hom (qGenerator P.right 2 (DG01.awFaces P.right 2 2 s).1)))
  exact (congrArg ((TopCat.toSSet.obj P.right).ιChainComplex
    (R := ccCoeff) (DG01.awFaces P.right 2 2 s).2).hom hfront).trans
      (cGenerator_coefficient _ _ _ _)

theorem extendValue_closed (P : TopPair.{0}) (a : QValueCochain P 2)
    (ha : (rationalRel P).d 3 2 ≫ a = 0) :
    (relC P).d 3 2 ≫ extendValue P 2 a = 0 := by
  have h := P029SC28.CoefficientBridge.scalarCochain_d
    (tensorPairChainIso (TopPair.toSSetPair.obj P)) 2 a
  rw [ha, map_zero] at h
  exact h.symm

end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC28ComplexPairing
