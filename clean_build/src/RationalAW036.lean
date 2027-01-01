import ClosedCapSquare
import OrdinarySlots
import IncomingReadPair
import BallSign036
import PointSplit036
import TwoLinear036
import Period036
import TwoOrientation036

noncomputable section
set_option quotPrecheck false
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2200000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology CategoryTheory CategoryTheory.Limits
open scoped Topology Simplicial ContDiff
namespace Knot036.Pairing
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open SC20Actual AD01Reentry1013 AD01Reentry1014 AD02Reentry1015 AD03Reentry1023 P009Relative
open Knot036.Chains OX07 SC24 SC22R1 SC25
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ContractRevision20261110.SourceOriginalRationalAWCap001
open DifferentialGeometry.Topology
open scoped Manifold
open P040DG11 P040OriginalX DG01.RationalCap
local instance (X : SSet.{0}) (i : ℕ) : AddCommGroup (SC20Actual.Cochain X i) :=
  inferInstanceAs (AddCommGroup (((X.chainComplex rationalCoeff).X i) ⟶ complexCoeff))

theorem aw_cap_read (X : TopCat.{0}) (a : (awQChains X).X 2 ⟶ DG01.coeff)
    (b : Cs (TopCat.toSSet.obj X) 2) (z : CC (TopCat.toSSet.obj X) 4) :
    (awCup (TopCat.toSSet.obj X) 2 2
      (fromRat (S := TopCat.toSSet.obj X) (n := 2) a) b).hom z =
      b.hom ((rationalAWChains X 2 2 a).hom z) := by
  let S : SSet.{0} := TopCat.toSSet.obj X
  let basis (k : ℕ) (t : S.obj (Opposite.op ⦋k⦌)) : CC S k :=
    (S.ιChainComplex (R := DG01.coeff) t).hom (ULift.up (1 : ℚ))
  have hEq : awCup S 2 2 (fromRat (S := S) (n := 2) a) b =
      rationalAWChains X 2 2 a ≫ b := by
    apply SC28ComplexPairing.cochain_ext_simplex S (2 + 2)
    intro s
    let sf := SC24.front S 2 2 s
    let sb := SC24.back S 2 2 s
    let r : DG01.coeff := a.hom (basis 2 sf)
    have hr : r = r.down • (ULift.up (1 : ℚ) : DG01.coeff) := by
      apply ULift.ext
      simp
    have hCap : S.ιChainComplex (R := DG01.coeff) s ≫ rationalAWChains X 2 2 a =
        S.ιChainComplex (R := DG01.coeff) sf ≫ a ≫
          S.ιChainComplex (R := DG01.coeff) sb := by
      first
      | exact rationalAWChains_onSimplex X 2 2 a s
      | simp only [rationalAWChains, SSet.ιChainComplex, Sigma.ι_desc] <;> rfl
    have hAt := ConcreteCategory.congr_hom hCap (ULift.up (1 : ℚ))
    change (rationalAWChains X 2 2 a).hom (basis 4 s) =
      (S.ιChainComplex (R := DG01.coeff) sb).hom r at hAt
    rw [SC24.awCup_simplex]
    calc
      _ = (r.down : ℂ) * (show ℂ from b.hom (basis 2 sb)) := rfl
      _ = b.hom ((S.ιChainComplex (R := DG01.coeff) sb).hom
          (r.down • (ULift.up (1 : ℚ) : DG01.coeff))) := by
        rw [map_smul,map_smul]
        exact (Rat.smul_def r.down (show ℂ from b.hom (basis 2 sb))).symm
      _ = b.hom ((S.ιChainComplex (R := DG01.coeff) sb).hom r) :=
        congrArg (fun v : DG01.coeff =>
          b.hom ((S.ιChainComplex (R := DG01.coeff) sb).hom v)) hr.symm
      _ = _ := congrArg (fun v : CC S 2 => b.hom v) hAt.symm
  exact congrArg (fun q : Cs S 4 => q.hom z) hEq

#print axioms aw_cap_read
end Knot036.Pairing
end
