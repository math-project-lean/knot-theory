import P013ActualLocalToGlobal
import P013LocalContraction

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

open Set Function CategoryTheory Opposite Manifold
open scoped Topology ContDiff Manifold Simplicial

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P013PointReceiver
open GC01 SC20Actual SC22 SC22R1 P013Actual P013SmoothPrism
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapFilledChartedSpace

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
variable (S : range (inclusion (actualBoundary x d n hn) true) → Set (ActualAuxiliaryDouble x d n hn))
  (a : Finset (range (inclusion (actualBoundary x d n hn) true)))
  (J : Set (range (inclusion (actualBoundary x d n hn) true)))

/-- Lift the original local constant simplex into exactly the chosen local
SC20 preimage species, at the same local point. -/
def localSmoothPoint0 (y : DR03.selectedLocal x d n hn S a J) :
    (selectedAdmissiblePair x d n hn S a J).right _⦋0⦌ :=
  ⟨DR03.point0 (TopCat.of (DR03.selectedLocal x d n hn S a J)) y,by
    let := capFilledChartedSpace x d n hn
    change hasSmoothNeighborhood (𝓡∂ 4) (op ⦋0⦌)
      ((TopCat.toSSet.map (DR03.localIntoCap x d n hn S a J)).app (op ⦋0⦌)
        (DR03.point0 (TopCat.of (DR03.selectedLocal x d n hn S a J)) y))
    rw [DR03.point0_push]
    exact constantSmooth x d n hn ((DR03.localIntoCap x d n hn S a J).hom y) 0⟩

theorem localSmoothPoint0_intoCap (y : (DR03.selectedLocal x d n hn S a J)) :
    (selectedIntoCapAdmissible x d n hn S a J).right.app (op ⦋0⦌)
        (localSmoothPoint0 x d n hn S a J y) =
      DR03.smoothPoint0 x d n hn (DR03.localIntoCap x d n hn S a J y) := by
  apply Subtype.ext
  rfl

def localUnit0 (y : (DR03.selectedLocal x d n hn S a J)) :
    ((selectedAdmissiblePair x d n hn S a J).right.chainComplex rationalCoeff).X 0 :=
  DR03.unit0 _ (localSmoothPoint0 x d n hn S a J y)

def localRelativeUnit0 (y : (DR03.selectedLocal x d n hn S a J)) :
    ((selectedAdmissiblePair x d n hn S a J).chainComplex rationalCoeff).X 0 :=
  (((selectedAdmissiblePair x d n hn S a J).chainComplexπ rationalCoeff).f 0).hom
    (localUnit0 x d n hn S a J y)

/-- The actual admissible inclusion sends the local rational unit to the
original global absoluteSimplexChain at the same filled point. -/
theorem localUnit0_intoCap (y : (DR03.selectedLocal x d n hn S a J)) :
    ((SSet.chainComplexMap (selectedIntoCapAdmissible x d n hn S a J).right rationalCoeff).f 0).hom
      (localUnit0 x d n hn S a J y) =
    absoluteSimplexChain x d n hn 0
      (DR03.smoothPoint0 x d n hn (DR03.localIntoCap x d n hn S a J y)) := by
  change ((SSet.chainComplexMap (selectedIntoCapAdmissible x d n hn S a J).right rationalCoeff).f 0).hom
      (DR03.unit0 _ (localSmoothPoint0 x d n hn S a J y)) = DR03.unit0 _ _
  rw [DR03.unit0_push,localSmoothPoint0_intoCap]

theorem localUnit0_forget (y : (DR03.selectedLocal x d n hn S a J)) :
    ((SSet.chainComplexMap (selectedAdmissibleInclusion x d n hn S a J).right rationalCoeff).f 0).hom
      (localUnit0 x d n hn S a J y) =
    DR03.unit0 (TopCat.toSSet.obj (TopCat.of (DR03.selectedLocal x d n hn S a J))) (DR03.point0 (TopCat.of (DR03.selectedLocal x d n hn S a J)) y) := by
  change ((SSet.chainComplexMap _ rationalCoeff).f 0).hom
    (DR03.unit0 _ _) = DR03.unit0 _ _
  rw [DR03.unit0_push]
  rfl

/-- The local relative unit is compared through the literal original π. -/
theorem localRelativeUnit0_forget (y : (DR03.selectedLocal x d n hn S a J)) :
    ((selectedRelativeComparison x d n hn S a J).f 0).hom
      (localRelativeUnit0 x d n hn S a J y) =
    (((selectedOrdinaryPair x d n hn S a J).chainComplexπ rationalCoeff).f 0).hom
      (DR03.unit0 (TopCat.toSSet.obj (TopCat.of (DR03.selectedLocal x d n hn S a J))) (DR03.point0 (TopCat.of (DR03.selectedLocal x d n hn S a J)) y)) := by
  have h := congrArg (fun f => f.f 0) (selectedComparison_quotient x d n hn S a J)
  have hv := ConcreteCategory.congr_hom h (localUnit0 x d n hn S a J y)
  simpa only [HomologicalComplex.comp_f,ModuleCat.comp_apply,localRelativeUnit0,
    localUnit0_forget] using hv.symm

/-- Original SC22 evaluates the literal pushed local unit to the same
constant coefficient. No alternative representative or cap is used. -/
theorem localUnit0_constantReadback (y : (DR03.selectedLocal x d n hn S a J)) (c : ℂ) :
    ((actualSC22Data x d n hn).absolute 0 (constantZeroForm x d n hn c)).hom
      (((SSet.chainComplexMap (selectedIntoCapAdmissible x d n hn S a J).right rationalCoeff).f 0).hom
        (localUnit0 x d n hn S a J y)) = c := by
  rw [localUnit0_intoCap]
  exact (actualSC22Data x d n hn).dr03.constantReadback _ c

variable (b : DR03.selectedLocal x d n hn S a J)
  (H : (ContinuousMap.id (DR03.selectedLocal x d n hn S a J)).Homotopy
    (ContinuousMap.const (DR03.selectedLocal x d n hn S a J) b))
  (hE : ∀ (t : unitInterval) (y : DR03.selectedLocal x d n hn S a J),
    y ∈ selectedFace x d n hn S a J → H (t,y) ∈ selectedFace x d n hn S a J)
  (he : letI := capFilledChartedSpace x d n hn
    ChartPrismExtension (𝓡∂ 4) (DR03.localIntoCap x d n hn S a J).hom H.toContinuousMap)
  (hb : b ∈ selectedFace x d n hn S a J)

include hb in
/-- The actual same-H relative prism fills the original local degree-zero
unit after its literal admissible quotient projection. -/
theorem localRelativeUnit0_boundary (y : (DR03.selectedLocal x d n hn S a J)) :
    (((selectedAdmissiblePair x d n hn S a J).chainComplex rationalCoeff).d 1 0).hom
      (((P013Local.admissibleRelative x d n hn (selectedFace x d n hn S a J)
          (DR03.localIntoCap x d n hn S a J).hom b H hE he).hom 0 1).hom
        (localRelativeUnit0 x d n hn S a J y)) =
      localRelativeUnit0 x d n hn S a J y :=
  ConcreteCategory.congr_hom (P013Local.boundary_degreeZero x d n hn
    (selectedFace x d n hn S a J) (DR03.localIntoCap x d n hn S a J).hom b H hE he hb)
    (localRelativeUnit0 x d n hn S a J y)

include hb in
/-- The same endpoint map vanishes on this exact projected unit. -/
theorem localRelativeUnit0_endpoint_zero (y : (DR03.selectedLocal x d n hn S a J)) :
    ((SSetPair.chainComplexMap (P013Local.admissibleEnd x d n hn
        (selectedFace x d n hn S a J) (DR03.localIntoCap x d n hn S a J).hom b H hE)
      rationalCoeff).f 0).hom
      (localRelativeUnit0 x d n hn S a J y) = 0 := by
  rw [P013Local.admissibleEndpoint_zero x d n hn (selectedFace x d n hn S a J)
    (DR03.localIntoCap x d n hn S a J).hom b H hE hb]
  rfl

#print axioms localSmoothPoint0
#print axioms localUnit0_intoCap
#print axioms localRelativeUnit0_forget
#print axioms localUnit0_constantReadback
#print axioms localRelativeUnit0_boundary
#print axioms localRelativeUnit0_endpoint_zero
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P013PointReceiver
