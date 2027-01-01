import SC28ComplexPairingFiniteCap

/-! Closed rational coordinate cocycles and finite reconstruction on the
same relative chain quotient.  Each coordinate is obtained by a fixed
linear map on scalar values; no cocycle is assumed to be rational. -/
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

def rationalCoordinate (P : TopPair.{0}) (k : ℕ) (a : QValueCochain P k)
    (i : ScalarIndex) : (rationalRel P).X k ⟶ DG01.coeff :=
  ModuleCat.ofHom
    { toFun := fun v => ULift.up (scalarCoordinate i (a.hom v))
      map_add' := by intro v w; ext; simp
      map_smul' := by intro c v; ext; simp }

def castRational (P : TopPair.{0}) (k : ℕ)
    (a : (rationalRel P).X k ⟶ DG01.coeff) : QValueCochain P k :=
  a ≫ PD12.originalRationalValueCast

def partialCochain (P : TopPair.{0}) (k : ℕ) (a : QValueCochain P k)
    (S : Finset ScalarIndex) : QValueCochain P k :=
  ModuleCat.ofHom (partialMap a.hom S)

theorem partialCochain_value (P : TopPair.{0}) (k : ℕ) (a : QValueCochain P k)
    (S : Finset ScalarIndex) (v : (rationalRel P).X k) :
    (partialCochain P k a S).hom v = scalarPart S (a.hom v) := rfl

theorem partialCochain_sum (P : TopPair.{0}) (k : ℕ) (a : QValueCochain P k)
    (S : Finset ScalarIndex) :
    partialCochain P k a S =
      ∑ i ∈ S, scalarBasis i • castRational P k (rationalCoordinate P k a i) := by
  apply ModuleCat.hom_ext
  ext v
  simp only [ModuleCat.hom_sum, ModuleCat.hom_smul, LinearMap.sum_apply, LinearMap.smul_apply]
  change (∑ i ∈ S, scalarCoordinate i (a.hom v) • scalarBasis i) =
    ∑ i ∈ S, scalarBasis i • ((scalarCoordinate i (a.hom v) : ℚ) : ℂ)
  apply Finset.sum_congr rfl
  intro i hi
  simp only [Algebra.smul_def, smul_eq_mul]
  exact mul_comm _ _

theorem rationalCoordinate_closed (P : TopPair.{0}) (a : QValueCochain P 2)
    (ha : (rationalRel P).d 3 2 ≫ a = 0) (i : ScalarIndex) :
    (rationalRel P).d 3 2 ≫ rationalCoordinate P 2 a i = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro v
  have h := ConcreteCategory.congr_hom ha v
  change a.hom (((rationalRel P).d 3 2).hom v) = 0 at h
  change ULift.up (scalarCoordinate i (a.hom (((rationalRel P).d 3 2).hom v))) = (0 : DG01.coeff)
  rw [h, map_zero]
  rfl

theorem partialCochain_closed (P : TopPair.{0}) (a : QValueCochain P 2)
    (ha : (rationalRel P).d 3 2 ≫ a = 0) (S : Finset ScalarIndex) :
    (rationalRel P).d 3 2 ≫ partialCochain P 2 a S = 0 := by
  apply ModuleCat.hom_ext
  ext v
  have h := ConcreteCategory.congr_hom ha v
  change a.hom (((rationalRel P).d 3 2).hom v) = 0 at h
  change scalarPart S (a.hom (((rationalRel P).d 3 2).hom v)) = 0
  rw [h, map_zero]

theorem extendValue_cast (P : TopPair.{0}) (k : ℕ)
    (a : (rationalRel P).X k ⟶ DG01.coeff) :
    extendValue P k (castRational P k a) = PD12.extendRelativeRationalCochain P k a := by
  change tensorCochain (tensorPairChainIso (TopPair.toSSetPair.obj P)) k
    ((a ≫ PD12.originalRationalValueCast) ≫ PD12.originalValueLift) = _
  simpa only [Category.assoc] using PD12.originalValue_tensor_cochain P k a

def conjugateCochain (P : TopPair.{0}) (k : ℕ) (a : QValueCochain P k) : QValueCochain P k :=
  ModuleCat.ofHom
    { toFun := fun v => star (a.hom v)
      map_add' := by intro v w; simp
      map_smul' := by
        intro c v
        rw [map_smul]
        simp [Algebra.smul_def, mul_comm] }

theorem conjugateCochain_value (P : TopPair.{0}) (k : ℕ) (a : QValueCochain P k)
    (v : (rationalRel P).X k) : (conjugateCochain P k a).hom v = star (a.hom v) := rfl

theorem conjugateCochain_closed (P : TopPair.{0}) (a : QValueCochain P 2)
    (ha : (rationalRel P).d 3 2 ≫ a = 0) :
    (rationalRel P).d 3 2 ≫ conjugateCochain P 2 a = 0 := by
  apply ModuleCat.hom_ext
  ext v
  have h := ConcreteCategory.congr_hom ha v
  change a.hom (((rationalRel P).d 3 2).hom v) = 0 at h
  change star (a.hom (((rationalRel P).d 3 2).hom v)) = (0 : ℂ)
  rw [h, star_zero]

theorem conjugateCochain_partial (P : TopPair.{0}) (k : ℕ) (a : QValueCochain P k)
    (S : Finset ScalarIndex) :
    conjugateCochain P k (partialCochain P k a S) =
      ∑ i ∈ S, star (scalarBasis i) • castRational P k (rationalCoordinate P k a i) := by
  apply ModuleCat.hom_ext
  ext v
  simp only [ModuleCat.hom_sum, ModuleCat.hom_smul, LinearMap.sum_apply, LinearMap.smul_apply]
  change star (∑ i ∈ S, scalarCoordinate i (a.hom v) • scalarBasis i) =
    ∑ i ∈ S, star (scalarBasis i) • ((scalarCoordinate i (a.hom v) : ℚ) : ℂ)
  rw [star_sum]
  apply Finset.sum_congr rfl
  intro i hi
  simp [Algebra.smul_def, mul_comm]

end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC28ComplexPairing
