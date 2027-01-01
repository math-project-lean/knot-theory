import SC24NativeProductAdmissibility
import SC24TopCup

/-! An actual ordinary representative may be corrected by extending its
native cone primitive.  This is only a cochain extension; no unsupported
continuous smoothing or cochain support extension is asserted. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
open CategoryTheory CategoryTheory.Preadditive CategoryTheory.Limits
open scoped Simplicial
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.OX07
open SC24 SC20Actual SC22
variable {M : Type} [TopologicalSpace M] (N : NativeAtlasData M)

abbrev ordinarySSet : SSet.{0} := TopCat.toSSet.obj (TopCat.of M)

def nativeInclusion : nativeSSet N ⟶ ordinarySSet (M := M) :=
  (AD01Reentry1013.nativeSingular N).ι

def extendCochain (k : ℕ) (b : Cochain (nativeSSet N) k) :
    Cochain (ordinarySSet (M := M)) k := by
  classical
  exact cochainOfValues _ k (fun s =>
    if hs : s ∈ (AD01Reentry1013.nativeSingular N).obj (Opposite.op ⦋k⦌) then
      simplexValue (nativeSSet N) k b ⟨s,hs⟩ else 0)

theorem extendCochain_restrict (k : ℕ) (b : Cochain (nativeSSet N) k) :
    cochainPullback (nativeInclusion N) k (extendCochain N k b) = b := by
  apply SC28ComplexPairing.cochain_ext_simplex _ k
  intro s
  rw [simplexValue_pullback]
  change simplexValue _ k (cochainOfValues _ k _) s.val = _
  unfold simplexValue
  erw [cochainOfValues_generator]
  simp only [dif_pos s.property]
  rfl

theorem restrict_cochainD (k : ℕ) (a : Cochain (ordinarySSet (M := M)) k) :
    cochainPullback (nativeInclusion N) (k+1) (cochainD _ k a) =
      cochainD (nativeSSet N) k (cochainPullback (nativeInclusion N) k a) := by
  change (SSet.chainComplexMap (nativeInclusion N) rationalCoeff).f (k+1) ≫
    ((ordinarySSet (M := M)).chainComplex rationalCoeff).d (k+1) k ≫ a = _
  rw [← Category.assoc,(SSet.chainComplexMap (nativeInclusion N) rationalCoeff).comm]
  rfl

theorem cochainD_squared (S : SSet.{0}) (k : ℕ) (b : Cochain S k) :
    cochainD S (k+1) (cochainD S k b) = 0 := by
  change (S.chainComplex rationalCoeff).d (k+2) (k+1) ≫
    (S.chainComplex rationalCoeff).d (k+1) k ≫ b = 0
  rw [← Category.assoc,(S.chainComplex rationalCoeff).d_comp_d,zero_comp]

def correctedOrdinaryCochain (k : ℕ) (a : Cochain (ordinarySSet (M := M)) (k+1))
    (b : Cochain (nativeSSet N) k) : Cochain (ordinarySSet (M := M)) (k+1) :=
  a + cochainD _ k (extendCochain N k b)

theorem correctedOrdinaryCochain_closed (k : ℕ)
    (a : Cochain (ordinarySSet (M := M)) (k+1))
    (ha : cochainD _ (k+1) a = 0) (b : Cochain (nativeSSet N) k) :
    cochainD _ (k+1) (correctedOrdinaryCochain N k a b) = 0 := by
  change _ ≫ (a + cochainD _ k (extendCochain N k b)) = 0
  rw [comp_add]
  change cochainD _ (k+1) a + cochainD _ (k+1)
    (cochainD _ k (extendCochain N k b)) = 0
  rw [ha,cochainD_squared,add_zero]

theorem correctedOrdinaryCochain_restrict (k : ℕ)
    (a : Cochain (ordinarySSet (M := M)) (k+1)) (b : Cochain (nativeSSet N) k)
    (u : Cochain (nativeSSet N) (k+1))
    (hb : cochainD (nativeSSet N) k b = u - cochainPullback (nativeInclusion N) (k+1) a) :
    cochainPullback (nativeInclusion N) (k+1) (correctedOrdinaryCochain N k a b) = u := by
  change _ ≫ (a + cochainD _ k (extendCochain N k b)) = u
  rw [comp_add]
  change cochainPullback (nativeInclusion N) (k+1) a +
    cochainPullback (nativeInclusion N) (k+1) (cochainD _ k (extendCochain N k b)) = u
  rw [restrict_cochainD,extendCochain_restrict,hb]
  abel

theorem topCup_restrict (p : Fin 5)
    (a : Cochain (ordinarySSet (M := M)) p.val)
    (b : Cochain (ordinarySSet (M := M)) (4-p.val)) :
    cochainPullback (nativeInclusion N) 4 (topAbsoluteCup _ p a b) =
      topAbsoluteCup (nativeSSet N) p
        (cochainPullback (nativeInclusion N) p.val a)
        (cochainPullback (nativeInclusion N) (4-p.val) b) := by
  apply SC28ComplexPairing.cochain_ext_simplex _ 4
  intro s
  rw [simplexValue_pullback,topAbsoluteCup_simplex,topAbsoluteCup_simplex,
    simplexValue_pullback,simplexValue_pullback]
  rfl

end KnotHolonomy.ContractRevision20261117.SourceForward0306.OX07
