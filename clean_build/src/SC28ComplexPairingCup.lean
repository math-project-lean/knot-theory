import SC28ComplexPairingCochains

/-! Literal relative-left / absolute-right AW cup evaluation on the
original scalar extension of a rational relative chain. -/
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
open DG01 CurrentCoefficients P029SC28.ComplexCap
attribute [local instance] complexRatModule complexRatTower

def valueDown : ccCoeff →ₗ[ℂ] ℂ where
  toFun := ULift.down
  map_add' := fun _ _ => rfl
  map_smul' := fun _ _ => rfl

def evaluateCochain (P : TopPair.{0}) (v : (awCChains P.right).X 2) :
    QValueCochain P 2 →ₗ[ℂ] ℂ where
  toFun b := ((extendValue P 2 b).hom ((pairπ P 2).hom v)).down
  map_add' a b := by rw [map_add]; rfl
  map_smul' c a := by rw [map_smul]; rfl

def cupBilinear (P : TopPair.{0}) (z : (rationalRel P).X 4) :
    QValueCochain P 2 →ₗ[ℂ] QValueCochain P 2 →ₗ[ℂ] ℂ where
  toFun a := evaluateCochain P (capAt P z a)
  map_add' a b := by
    ext c
    change ((extendValue P 2 c).hom ((pairπ P 2).hom (capAt P z (a+b)))).down = _
    rw [map_add, map_add, map_add]
    rfl
  map_smul' c a := by
    ext b
    change ((extendValue P 2 b).hom ((pairπ P 2).hom (capAt P z (c • a)))).down = _
    rw [map_smul, map_smul, map_smul]
    rfl

def cupValue (P : TopPair.{0}) (z : (rationalRel P).X 4)
    (a b : QValueCochain P 2) : ℂ := cupBilinear P z a b

def cupChain (P : TopPair.{0}) (a b : QValueCochain P 2) :
    (rationalRel P).X 4 →ₗ[ℚ] ℂ :=
  (((valueDown.comp (extendValue P 2 b).hom).comp (pairπ P 2).hom).restrictScalars ℚ).comp
    (capChain P a)

theorem cupChain_apply (P : TopPair.{0}) (a b : QValueCochain P 2)
    (z : (rationalRel P).X 4) : cupChain P a b z = cupValue P z a b := rfl

def frontTest (P : TopPair.{0}) (s : simplex P.right 4) : (rationalRel P).X 2 :=
  (rationalπ P 2).hom (qGenerator P.right 2 (awFaces P.right 2 2 s).1)
def backTest (P : TopPair.{0}) (s : simplex P.right 4) : (rationalRel P).X 2 :=
  (rationalπ P 2).hom (qGenerator P.right 2 (awFaces P.right 2 2 s).2)

theorem cupValue_generator (P : TopPair.{0}) (a b : QValueCochain P 2)
    (s : simplex P.right 4) :
    cupValue P ((rationalπ P 4).hom (qGenerator P.right 4 s)) a b =
      a.hom (frontTest P s) * b.hom (backTest P s) := by
  change ((extendValue P 2 b).hom ((pairπ P 2).hom
    (capAt P ((rationalπ P 4).hom (qGenerator P.right 4 s)) a))).down = _
  rw [capAt_generator, map_smul, map_smul]
  have hemb := (embedRelative_projection P 2
    (qGenerator P.right 2 (awFaces P.right 2 2 s).2)).trans
      (congrArg (pairπ P 2).hom
        (embedAbsolute_generator P.right 2 (awFaces P.right 2 2 s).2))
  have hback := (congrArg (extendValue P 2 b).hom hemb).symm.trans
    (extendValue_apply P 2 b (backTest P s))
  rw [hback]
  rfl

theorem cupValue_castRational (P : TopPair.{0}) (z : (rationalRel P).X 4)
    (a b : (rationalRel P).X 2 ⟶ DG01.coeff) :
    cupValue P z (castRational P 2 a) (castRational P 2 b) =
      (((PD12.relativeCup22 P a b).hom z).down : ℂ) := by
  have h := ConcreteCategory.congr_hom (PD12.actualTensor_relativeCup22 P a b) (1 ⊗ₜ[ℚ] z)
  change (PD12.extendRelativeRationalCochain P 2 b).hom
    ((pairπ P 2).hom ((relativeAW P 2 2 (PD12.extendRelativeRationalCochain P 2 a)).hom
      (((tensorPairChainIso (TopPair.toSSetPair.obj P)).hom.f 4).hom (1 ⊗ₜ[ℚ] z)))) =
    complexUnitIso.hom.hom ((complexify.map (PD12.relativeCup22 P a b)).hom (1 ⊗ₜ[ℚ] z)) at h
  rw [complexify_map_tmul, complexUnitIso_one] at h
  change ((extendValue P 2 (castRational P 2 b)).hom ((pairπ P 2).hom
    ((relativeAW P 2 2 (extendValue P 2 (castRational P 2 a))).hom
      (embedRelative P 4 z)))).down = _
  rw [extendValue_cast, extendValue_cast]
  exact congrArg ULift.down h

end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC28ComplexPairing
