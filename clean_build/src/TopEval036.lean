import OutgoingRetainedCross
import OffEvaluation036
import MapEvaluation036
import NativeComparison036
import BoxEvaluation036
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
namespace Knot036.Box
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open SC20Actual AD01Reentry1013 AD01Reentry1014 AD02Reentry1015 AD03Reentry1023 P009Relative
open Knot036.Chains OX07 SC24 SC22R1 SC25
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ContractRevision20261110.SourceOriginalRationalAWCap001
open DifferentialGeometry.Topology
open scoped Manifold

variable {M : Type} [TopologicalSpace M] {N : NativeAtlasData M} 
variable (I : OX04Input N) (D : OX04DRInput N I)
    (d4 : N.dimension = 4) (t : Ch M 4)
local instance (X : SSet.{0}) (i : ℕ) : AddCommGroup (SC20Actual.Cochain X i) :=
  inferInstanceAs (AddCommGroup (((X.chainComplex rationalCoeff).X i) ⟶ complexCoeff))

include d4 in
theorem closed_four (a : InvariantForm N 4) : OX07.Closed N a := by
  intro i z hz
  let w := extDerivWithin (a.coefficient i) (N.domain i) z
  ext x
  apply w.toAlternatingMap.map_linearDependent
  intro h
  have hh := h.fintype_card_le_finrank
  simp [NativeAtlasData.Model,NativeE,finrank_euclideanSpace,d4] at hh

def asCochain (a : InvariantForm N 4) : SC20Actual.Cochain (ordinarySSet (M:=M)) 4 :=
  ordinaryDRCochain N I D 4 a (closed_four d4 a)

theorem asCochain_read (a : InvariantForm N 4) :
    cochainPullback (nativeInclusion N) 4 (asCochain I D d4 a) = integration N I 4 a :=
  ordinaryDRCochain_restrict N I D 4 a (closed_four d4 a)

theorem asCochain_face (a : InvariantForm N 4) (c : Ch M 5) :
    (asCochain I D d4 a).hom (face M 4 c) = 0 := by
  have he : cochainD _ 4 (asCochain I D d4 a) = 0 :=
    ordinaryDRCochain_closed N I D 4 a (closed_four d4 a)
  exact ConcreteCategory.congr_hom he c

def topEval (a : InvariantForm N 4) : ℝ := ((asCochain I D d4 a).hom t).re

theorem topEval_off (a : InvariantForm N 4) (U : Set M)
    (hz : ∀ i z, z ∈ N.domain i → N.projection i z ∈ U → a.coefficient i z = 0)
    (ht : t ∈ lifted N 4) (hu : t ∈ onSet U 4) : topEval I D d4 t a = 0 := by
  unfold topEval
  rw [off_evaluation I a _ (asCochain_read I D d4 a) U hz t ht hu]
  rfl

open MeasureTheory
theorem topEval_multiple (i : N.Chart) (b : N.Model) (L : IF01.Coordinates 4 →L[ℝ] N.Model)
    (hm : MapsTo (fun y => b + L y) (Icc 0 1) (N.domain i)) (m : ℤ)
    (a : InvariantForm N 4) (U : Set M)
    (hz : ∀ i z, z ∈ N.domain i → N.projection i z ∈ U → a.coefficient i z = 0)
    (c : Ch M 5)
    (hu : boxChain N i b L hm - m • t - face M 4 c ∈ onSet U 4)
    (ht : boxChain N i b L hm - m • t - face M 4 c ∈ lifted N 4) :
    (m : ℝ) * topEval I D d4 t a =
      (∫ y in Icc (0 : IF01.Coordinates 4) 1,
        formOnBox N i b L a y (Pi.basisFun ℝ (Fin 4))).re := by
  have HH := off_evaluation I a _ (asCochain_read I D d4 a) U hz _ ht hu
  rw [map_sub,map_sub,asCochain_face,sub_zero,map_zsmul,sub_eq_zero,
    box_evaluation N i b L hm I a _ (asCochain_read I D d4 a)] at HH
  rw [HH]
  change _ = Complex.reCLM (m • _)
  rw [map_zsmul,zsmul_eq_mul]
  rfl

#print axioms closed_four
#print axioms asCochain
#print axioms asCochain_read
#print axioms asCochain_face
#print axioms topEval
#print axioms topEval_off
#print axioms topEval_multiple
end Knot036.Box
end
