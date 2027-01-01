import KnotHolonomy.ContractRevision20261029.ActualSelfDualMetricDualJet
import KnotHolonomy.ContractRevision20261029.ActualSelfDualContractionInjectivity

/-!
SOURCE_ONLY: not elaborated or kernel checked.

The one contraction identity needed to reconstruct a genuine self-dual
target in the original metric-dual row tests. The original Hodge formula
is evaluated in its verified metric frame; the finite cancellation is
then transported to the actual vectors. No smoothness or orthogonality
of the vectors is required.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold BigOperators Matrix

namespace KnotHolonomy.ContractRevision20261030.ActualSelfDualWedgeContraction
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 CovariantSobolev
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ContractRevision20261020.NativeMetricCoordinates
open KnotHolonomy.ContractRevision20261020.NativeTwoSlotAlgebra
open KnotHolonomy.ContractRevision20261029.ActualSelfDualMetricDualPairing
open KnotHolonomy.ContractRevision20261029.ActualSelfDualMetricDualJet

variable {K : Representative} {disk : ImmersedDisk K}
  (G : Completion.Geometry disk) (g : ASDGeometry.Metric G)
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

/-- The complementary-pair Hodge term vanishes when the first wedge
vector is used again as a contraction vector. -/
theorem actualMetricDualWedge_hodge_contraction
    (q : ASDGeometry.Complement G)
    (v w z : TangentSpace (𝓡 4) q) (xi : W) :
    ASDGeometry.hodgeAt G g q (actualMetricDualWedge G g q v w xi) ![v,z] = 0 := by
  letI := G.ambientCharts; letI := G.ambientManifold
  let e := metricFrame g q
  let x := fun i => (actualMetricBasis g q).repr v i
  let y := fun i => (actualMetricBasis g q).repr w i
  let A := actualMetricDualWedge G g q v w xi
  let H := ASDGeometry.hodgeAt G g q A
  let sigma := nativeOrientationSign G q
  have hpair (a : TangentSpace (𝓡 4) q) (i : Fin 4) :
      g.tensor q a (e i) = (actualMetricBasis g q).repr a i := by
    rw [g.symmetric]
    exact actualMetricFrame_pairing_eq_repr g q a i
  have hA (i j : Fin 4) : A ![e i,e j] = (x i*y j-x j*y i) • xi := by
    simp only [A,actualMetricDualWedge,ContinuousAlternatingMap.smulRight_apply,
      realCovectorWedge_apply,Matrix.cons_val_zero,Matrix.cons_val_one,hpair,x,y]
    congr 1
    ring
  have hc (k : Fin 6) : H ![e (ASDGeometry.pairFirst k),e (ASDGeometry.pairSecond k)] =
      (sigma *
        (x (ASDGeometry.pairFirst (ASDGeometry.complementaryPair k)) *
          y (ASDGeometry.pairSecond (ASDGeometry.complementaryPair k)) -
         x (ASDGeometry.pairSecond (ASDGeometry.complementaryPair k)) *
          y (ASDGeometry.pairFirst (ASDGeometry.complementaryPair k)))) • xi := by
    have hh := congrFun (nativeHodgeAt_metricCoefficients G g q A) k
    change H ![e (ASDGeometry.pairFirst k),e (ASDGeometry.pairSecond k)] =
      sigma • A ![e (ASDGeometry.pairFirst (ASDGeometry.complementaryPair k)),
        e (ASDGeometry.pairSecond (ASDGeometry.complementaryPair k))] at hh
    rw [hA,smul_smul] at hh
    exact hh
  have h01 : H ![e 0,e 1] = (sigma*(x 2*y 3-x 3*y 2)) • xi := by
    simpa [ASDGeometry.pairFirst,ASDGeometry.pairSecond,ASDGeometry.complementaryPair] using hc 0
  have h02 : H ![e 0,e 2] = (sigma*(x 3*y 1-x 1*y 3)) • xi := by
    simpa [ASDGeometry.pairFirst,ASDGeometry.pairSecond,ASDGeometry.complementaryPair] using hc 1
  have h03 : H ![e 0,e 3] = (sigma*(x 1*y 2-x 2*y 1)) • xi := by
    simpa [ASDGeometry.pairFirst,ASDGeometry.pairSecond,ASDGeometry.complementaryPair] using hc 2
  have h23 : H ![e 2,e 3] = (sigma*(x 0*y 1-x 1*y 0)) • xi := by
    simpa [ASDGeometry.pairFirst,ASDGeometry.pairSecond,ASDGeometry.complementaryPair] using hc 3
  have h31 : H ![e 3,e 1] = (sigma*(x 0*y 2-x 2*y 0)) • xi := by
    simpa [ASDGeometry.pairFirst,ASDGeometry.pairSecond,ASDGeometry.complementaryPair] using hc 4
  have h12 : H ![e 1,e 2] = (sigma*(x 0*y 3-x 3*y 0)) • xi := by
    simpa [ASDGeometry.pairFirst,ASDGeometry.pairSecond,ASDGeometry.complementaryPair] using hc 5
  have h10 := actualTwoForm_swap H (e 0) (e 1)
  have h20 := actualTwoForm_swap H (e 0) (e 2)
  have h30 := actualTwoForm_swap H (e 0) (e 3)
  have h32 := actualTwoForm_swap H (e 2) (e 3)
  have h13 := actualTwoForm_swap H (e 3) (e 1)
  have h21 := actualTwoForm_swap H (e 1) (e 2)
  have hcontract (i : Fin 4) : (∑ j : Fin 4, x j • H ![e j,e i]) = 0 := by
    fin_cases i <;>
      simp [Fin.sum_univ_succ,actualTwoForm_same,h10,h20,h30,h32,h13,h21,
        h01,h02,h03,h23,h31,h12,smul_smul,smul_neg] <;> module
  have hv : (∑ i : Fin 4, x i • e i) = v := by
    simpa only [x,e,actualMetricBasis_apply] using (actualMetricBasis g q).sum_repr v
  have hve (i : Fin 4) : H ![v,e i] = 0 := by
    change H.toContinuousMultilinearMap.toMultilinearMap ![v,e i] = 0
    rw [←hv,←twoSlotLinear_apply _ _ H.toContinuousMultilinearMap.toMultilinearMap]
    simp only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,
      twoSlotLinear_apply]
    change (∑ j : Fin 4, x j • H ![e j,e i]) = 0
    exact hcontract i
  have hz : (∑ i : Fin 4, (actualMetricBasis g q).repr z i • e i) = z := by
    simpa only [e,actualMetricBasis_apply] using (actualMetricBasis g q).sum_repr z
  change H.toContinuousMultilinearMap.toMultilinearMap ![v,z] = 0
  rw [←hz,←twoSlotLinear_apply _ _ H.toContinuousMultilinearMap.toMultilinearMap]
  simp only [map_sum,map_smul,twoSlotLinear_apply]
  change (∑ i : Fin 4, (actualMetricBasis g q).repr z i • H ![v,e i]) = 0
  simp only [hve,smul_zero,Finset.sum_const_zero]

/-- The exact Gram expression for one original self-dual metric-dual row. -/
theorem actualSelfDualMetricDualWedge_contraction
    (q : ASDGeometry.Complement G)
    (v w z : TangentSpace (𝓡 4) q) (xi : W) :
    actualSelfDualMetricDualWedge G g q v w xi ![v,z] =
      ((g.tensor q v v*g.tensor q w z - g.tensor q v z*g.tensor q w v)/2) • xi := by
  rw [actualSelfDualMetricDualWedge,ContinuousAlternatingMap.smul_apply,
    ContinuousAlternatingMap.add_apply,actualMetricDualWedge_hodge_contraction,
    add_zero]
  simp only [actualMetricDualWedge,ContinuousAlternatingMap.smulRight_apply,
    realCovectorWedge_apply,Matrix.cons_val_zero,Matrix.cons_val_one,smul_smul]
  congr 1
  ring

#print axioms actualMetricDualWedge_hodge_contraction
#print axioms actualSelfDualMetricDualWedge_contraction
end KnotHolonomy.ContractRevision20261030.ActualSelfDualWedgeContraction
end
