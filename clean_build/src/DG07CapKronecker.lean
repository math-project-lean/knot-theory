import DG07SupportedInverseCochains
import DG07CrossDiagonal

/-! Exact Kronecker readback for the actual original cap and the original
closed-double inverse classes.  The pairing is independently defined by
PD inverse and Kronecker evaluation, not by a diagonal evaluation. -/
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

def rationalValueCochain (Y : TopCat.{0}) (k : ℕ)
    (a : (awQChains Y).X k ⟶ DG01.coeff) : Cochain (TopCat.toSSet.obj Y) k :=
  a ≫ PD12.originalRationalValueCast

theorem rationalValueCochain_closed (Y : TopCat.{0}) (k : ℕ)
    (a : (awQChains Y).X k ⟶ DG01.coeff)
    (ha : (awQChains Y).d (k+1) k ≫ a = 0) :
    cochainD (TopCat.toSSet.obj Y) k (rationalValueCochain Y k a) = 0 := by
  change (awQChains Y).d (k+1) k ≫ a ≫ PD12.originalRationalValueCast = 0
  rw [← Category.assoc, ha, zero_comp]

theorem rationalAW_cup (Y : TopCat.{0})
    (a b : (awQChains Y).X 2 ⟶ DG01.coeff) :
    rationalAWChains Y 2 2 a ≫ rationalValueCochain Y 2 b =
      awCup (TopCat.toSSet.obj Y) 2 2
        (rationalValueCochain Y 2 a) (rationalValueCochain Y 2 b) := by
  apply (TopCat.toSSet.obj Y).chainComplex_hom_ext
  intro s
  rw [← Category.assoc]
  change ((TopCat.toSSet.obj Y).ιChainComplex s ≫ rationalAWChains Y 2 2 a) ≫ _ = _
  rw [rationalAWChains, SSet.ιChainComplex, Sigma.ι_desc]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro r
  have hr : r = r.down • (ULift.up (1 : ℚ) : DG01.coeff) := by ext; simp
  rw [hr, map_smul, map_smul]
  congr 1
  change (rationalValueCochain Y 2 b).hom
      (((TopCat.toSSet.obj Y).ιChainComplex (R := DG01.coeff) (awFaces Y 2 2 s).2).hom
        (a.hom (((TopCat.toSSet.obj Y).ιChainComplex (R := DG01.coeff) (awFaces Y 2 2 s).1).hom
          (ULift.up (1 : ℚ))))) = _
  have hs (q : DG01.coeff) : q = q.down • (ULift.up (1 : ℚ) : DG01.coeff) := by ext; simp
  rw [hs (a.hom _), map_smul, map_smul]
  change _ = simplexValue (TopCat.toSSet.obj Y) 4
    (awCup (TopCat.toSSet.obj Y) 2 2 (rationalValueCochain Y 2 a)
      (rationalValueCochain Y 2 b)) s
  calc
    _ = simplexValue (TopCat.toSSet.obj Y) 2 (rationalValueCochain Y 2 a)
          (front (TopCat.toSSet.obj Y) 2 2 s) *
        simplexValue (TopCat.toSSet.obj Y) 2 (rationalValueCochain Y 2 b)
          (back (TopCat.toSSet.obj Y) 2 2 s) := by rfl
    _ = _ := (awCup_simplex (TopCat.toSSet.obj Y) 2 2
      (rationalValueCochain Y 2 a) (rationalValueCochain Y 2 b) s).symm

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)

def originalInverseValue (A : OriginalH2 x d n hn) :
    Cochain (originalDoubleSSet x d n hn) 2 :=
  rationalValueCochain _ 2 (originalInverseCochain x d n hn A)

theorem originalInverseValue_closed (A : OriginalH2 x d n hn) :
    cochainD (originalDoubleSSet x d n hn) 2 (originalInverseValue x d n hn A) = 0 :=
  rationalValueCochain_closed _ 2 _ (originalInverseCochain_closed x d n hn A)

def originalInverseValueClass (A : OriginalH2 x d n hn) :
    (dualC (awQChains (doubleTop x d n hn))).homology 2 :=
  coclass _ (originalInverseValue x d n hn A) (originalInverseValue_closed x d n hn A)

/-- The original cap-inverse / Kronecker pairing on all actual H2 classes. -/
def originalIntersectionPairing (A B : OriginalH2 x d n hn) : ℂ :=
  kroneckerH2 (awQChains (doubleTop x d n hn)) (originalInverseValueClass x d n hn B) A

theorem originalFundamentalChain_class :
    Absolute.relCy4 (doubleTop x d n hn) (originalFundamentalChain x d n hn)
      (originalFundamentalChain_closed x d n hn) =
      PD11.originalDoubleFundamentalClass x d n hn := by
  unfold Absolute.relCy4
  rw [← originalFundamentalCycle_class x d n hn]
  congr 1
  apply (originalDoubleChains x d n hn).moduleCat_iCycles_injective 4
  rw [HomologicalComplex.iCycles_moduleCatCyclesMk]
  rfl

theorem originalIntersectionPairing_cup (A B : OriginalH2 x d n hn) :
    originalIntersectionPairing x d n hn A B =
      (awCup (originalDoubleSSet x d n hn) 2 2
        (originalInverseValue x d n hn A) (originalInverseValue x d n hn B)).hom
        (originalFundamentalChain x d n hn) := by
  have hcap := originalInverseCochain_cap x d n hn A
  rw [← originalFundamentalChain_class x d n hn,
    Absolute.capH24_representatives] at hcap
  unfold originalIntersectionPairing originalInverseValueClass
  conv_lhs => rw [← hcap]
  unfold Absolute.capped
  rw [kroneckerH2_onReps]
  have h := ConcreteCategory.congr_hom
    (rationalAW_cup (doubleTop x d n hn)
      (originalInverseCochain x d n hn A) (originalInverseCochain x d n hn B))
    (originalFundamentalChain x d n hn)
  exact h

end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG07
