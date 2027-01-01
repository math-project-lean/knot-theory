import DG07ActualClassConsumer
import DG07OriginalDiagonalOutput

universe uRaw36

/-! The actual DG06 normalized Thom-cap output is evaluated against the
actual supported PD inverse cross cochain. The equality is derived by
ordinary Kronecker naturality and the tube homotopy; it is not an input. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
open CategoryTheory CategoryTheory.Limits
open scoped Simplicial
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DG07
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open DG01 DG01.RationalCap SC20Actual SC22 SC24

theorem tubeCross_pullback {Y : TopCat.{0}} (T : Set (Y × Y))
    (a b : Cochain (TopCat.toSSet.obj Y) 2) :
    cochainPullback (tubePairMap T) 4 (actualCrossCup (TopCat.toSSet.obj Y) 2 2 a b) =
      awCup (TopCat.toSSet.obj (TopCat.of T)) 2 2
        (cochainPullback (TopCat.toSSet.map (tubeFirst T)) 2 a)
        (cochainPullback (TopCat.toSSet.map (tubeSecond T)) 2 b) := by
  apply SC28ComplexPairing.cochain_ext_simplex _ 4
  intro s
  rw [simplexValue_pullback]
  change simplexValue (productSSet (TopCat.toSSet.obj Y)) 4 _
    ((TopCat.toSSet.map (tubeFirst T)).app _ s,
      (TopCat.toSSet.map (tubeSecond T)).app _ s) = _
  refine (actualCrossCup_simplex (TopCat.toSSet.obj Y) 2 2 a b
    ((TopCat.toSSet.map (tubeFirst T)).app _ s)
    ((TopCat.toSSet.map (tubeSecond T)).app _ s)).trans ?_
  rw [awCup_simplex (TopCat.toSSet.obj (TopCat.of T)) 2 2
    (cochainPullback (TopCat.toSSet.map (tubeFirst T)) 2 a)
    (cochainPullback (TopCat.toSSet.map (tubeSecond T)) 2 b) s,
    simplexValue_pullback,simplexValue_pullback,front_natural,back_natural]

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
variable (raw : KnotHolonomy.FullContracts20261013.ASDSetup.Raw.{uRaw36} d.disk n x.omega)

def actualDG06CapChain (D6 : OriginalDG06DiagonalOutput x d n hn) :
    (awQChains (TopCat.of D6.tube)).X 4 :=
  tubeThomCap D6.tube D6.thom D6.product_representative

def actualDG06ProductCapChain (D6 : OriginalDG06DiagonalOutput x d n hn) :
    ((productSSet (originalDoubleSSet x d n hn)).chainComplex rationalCoeff).X 4 :=
  ((SSet.chainComplexMap (tubePairMap D6.tube) rationalCoeff).f 4).hom
    (actualDG06CapChain x d n hn D6)

theorem actualDG06_projection_cup (D6 : OriginalDG06DiagonalOutput x d n hn)
    (A B : OriginalH2 x d n hn) :
    (awCup (originalDoubleSSet x d n hn) 2 2
      (originalInverseValue x d n hn A) (originalInverseValue x d n hn B)).hom
      (((qPush (tubeFirst D6.tube)).f 4).hom (actualDG06CapChain x d n hn D6)) =
    (awCup (originalDoubleSSet x d n hn) 2 2
      (originalInverseValue x d n hn A) (originalInverseValue x d n hn B)).hom
      (originalFundamentalChain x d n hn) := by
  let z := (originalDoubleChains x d n hn).moduleCatCyclesMk
    (((qPush (tubeFirst D6.tube)).f 4).hom (actualDG06CapChain x d n hn D6)) 3 (by simp)
    (projectedCycle_closed (tubeFirst D6.tube) _ D6.cap_closed)
  have hz : ((originalDoubleChains x d n hn).homologyπ 4).hom z =
      ((originalDoubleChains x d n hn).homologyπ 4).hom
        (originalFundamentalCycle x d n hn) :=
    D6.projection_normalization.trans (originalFundamentalCycle_class x d n hn).symm
  have h := closedValue_cycle_equiv (originalDoubleSSet x d n hn)
    (awCup (originalDoubleSSet x d n hn) 2 2
      (originalInverseValue x d n hn A) (originalInverseValue x d n hn B))
    (finiteCup_closed _ (2 : Fin 5) (2 : Fin 5) _ _
      (originalInverseValue_closed x d n hn A) (originalInverseValue_closed x d n hn B))
    z (originalFundamentalCycle x d n hn) hz
  simpa only [z, HomologicalComplex.iCycles_moduleCatCyclesMk, originalFundamentalChain] using h

/-- The concrete normalized diagonal cap, with its original Thom cocycle
and product support representative, evaluates to the independently defined
original intersection form on every actual H2 class. -/
theorem actual_normalized_diagonal_pairing (D6 : OriginalDG06DiagonalOutput x d n hn)
    (A B : OriginalH2 x d n hn) :
    (originalClassCrossCup x d n hn A B).hom
      (actualDG06ProductCapChain x d n hn D6) = originalIntersectionPairing x d n hn A B := by
  let a := originalInverseValue x d n hn A
  let b := originalInverseValue x d n hn B
  change (cochainPullback (tubePairMap D6.tube) 4
    (actualCrossCup (originalDoubleSSet x d n hn) 2 2 a b)).hom
      (actualDG06CapChain x d n hn D6) = _
  rw [tubeCross_pullback]
  rw [← cupPullbacks_homotopy_on_cycle D6.normal_path a b
    (originalInverseValue_closed x d n hn A) (originalInverseValue_closed x d n hn B)
    (actualDG06CapChain x d n hn D6) D6.cap_closed]
  rw [← awCup_natural (TopCat.toSSet.map (tubeFirst D6.tube)) 2 2 a b]
  change (awCup (originalDoubleSSet x d n hn) 2 2 a b).hom
    (((qPush (tubeFirst D6.tube)).f 4).hom (actualDG06CapChain x d n hn D6)) = _
  exact (actualDG06_projection_cup x d n hn D6 A B).trans
    (originalIntersectionPairing_cup x d n hn A B).symm

include raw in
/-- Material SC24 application at the SAME normalized DG06 diagonal.
The support union and its actual radial support witness are exposed with
the scalar comparison; no independent diagonal class is substituted. -/
theorem consumeActualSC24WithOriginalDG06 (D6 : OriginalDG06DiagonalOutput x d n hn)
    (A B : OriginalH2 x d n hn) :
    (originalClassCrossCup x d n hn A B).hom
        (actualDG06ProductCapChain x d n hn D6) = originalIntersectionPairing x d n hn A B ∧
    (originalClassCrossCup x d n hn A B).hom
        (actualDG06ProductCapChain x d n hn D6) =
      (originalClassCrossCup x d n hn A B).hom
        ((shuffleOperator (originalDoubleSSet x d n hn) 4).hom
          (originalFundamentalChain x d n hn)) ∧
    (originalPhysicalSupport x d n hn A).val ×ˢ (originalPhysicalSupport x d n hn B).val ⊆
      (originalPairSupport x d n hn A B).val ×ˢ (originalPairSupport x d n hn A B).val ∧
    (fun p : doubleTop x d n hn => (p,p)) '' (originalPairSupport x d n hn A B).val ⊆
        interior (originalDiagonalSupport x d n hn D6 A B).val ∧
      (originalDiagonalSupport x d n hn D6 A B).val ⊆ D6.tube := by
  have hp := actual_normalized_diagonal_pairing x d n hn D6 A B
  have hs := consumeActualSC24OnAllH2 x d n hn raw A B
  exact ⟨hp, hp.trans hs.symm, originalPairSupport_product x d n hn A B,
    (originalDiagonalSupport_spec x d n hn D6 A B).1,
    (originalDiagonalSupport_spec x d n hn D6 A B).2⟩

end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG07
