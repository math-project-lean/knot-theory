import KnotHolonomy.ContractRevision20261020.NativeFixedChartHodge
import KnotHolonomy.ContractRevision20261020.NativeSmoothTensorChartFormula

/-!
SOURCE ONLY. Smoothness of the SAME original physical Hodge two-form is
derived from its actual fixed-chart coefficient matrix and all sixteen
alternating entries. The actual preferred frame is not differentiated:
the accepted frame-independent formula is read in each genuine fixed chart.

There is no output-smoothness premise, old/new coefficient Lp equivalence,
new Raw condition or all-order/core conclusion in this module. This supplies
the physical output regularity needed for the subsequent first covariant
derivative adapter.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold BigOperators Matrix

namespace KnotHolonomy.ContractRevision20261021.ActualHodgeSmoothTensor
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.FullContracts20261013.CovariantSobolev
open KnotHolonomy.FullContracts20261013.CovariantWeakSobolev
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus

/-- The original 01,02,03,23,31,12 ordering, including its 31 sign. -/
def pairEntryWeight (i j : Fin 4) (l : Fin 6) : ℝ :=
  (if i = ASDGeometry.pairFirst l ∧ j = ASDGeometry.pairSecond l then 1 else 0) -
    (if i = ASDGeometry.pairSecond l ∧ j = ASDGeometry.pairFirst l then 1 else 0)

section Alternating
variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
  [AddCommGroup W] [Module ℝ W] [TopologicalSpace W]

/-- All sixteen entries are exact linear combinations of the six physical
pair evaluations. No chosen representatives or analytic premise occurs. -/
theorem actualTwoForm_pairExpansion (A : V [⋀^Fin 2]→L[ℝ] W)
    (e : Fin 4 → V) (i j : Fin 4) :
    A ![e i, e j] =
      ∑ l : Fin 6, pairEntryWeight i j l • actualTwoFormFrameCoefficient A e l := by
  have h10 := actualTwoForm_swap A (e 0) (e 1)
  have h20 := actualTwoForm_swap A (e 0) (e 2)
  have h30 := actualTwoForm_swap A (e 0) (e 3)
  have h32 := actualTwoForm_swap A (e 2) (e 3)
  have h13 := actualTwoForm_swap A (e 3) (e 1)
  have h21 := actualTwoForm_swap A (e 1) (e 2)
  fin_cases i <;> fin_cases j <;>
    simp [pairEntryWeight, ASDGeometry.pairFirst, ASDGeometry.pairSecond,
      actualTwoFormFrameCoefficient, Fin.sum_univ_succ, actualTwoForm_same,
      h10, h20, h30, h32, h13, h21]
end Alternating

universe u
variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
  (E : ASDSectors.FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E)
  {r : ℕ} (b : Module.Basis (Fin r) ℝ ASDAdjoint.AdjointModel)
include b

/-- The same all-entry identity inside the actual bundle trivialization. -/
theorem actualTwoForm_tensorCoefficient_pairExpansion
    (F : ASDClosedGraph.TwoForm E) (a : ASDGeometry.Complement G) (z : Model 4) :
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    ∀ (hz : z ∈ chartDomain ASDAdjoint.AdjointModel (V := ASDAdjoint.Fiber E) a)
      (index : Fin 2 → Fin 4) (out : Fin r),
      tensorCoefficient ASDAdjoint.AdjointModel b
          (fun x => (F x).toContinuousMultilinearMap) a index out z =
        ∑ l : Fin 6, pairEntryWeight (index 0) (index 1) l *
          tensorCoefficient ASDAdjoint.AdjointModel b
            (fun x => (F x).toContinuousMultilinearMap)
            a ![ASDGeometry.pairFirst l, ASDGeometry.pairSecond l] out z := by
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  intro hz index out
  let x := (extChartAt (𝓡 4) a).symm z
  let e := trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) a
  let L : ASDAdjoint.Fiber E x →ₗ[ℝ] ℝ :=
    (b.coord out).comp (e.continuousLinearEquivAt ℝ x hz.2).toLinearMap
  have hcoeff (index : Fin 2 → Fin 4) :
      tensorCoefficient ASDAdjoint.AdjointModel b
        (fun y => (F y).toContinuousMultilinearMap) a index out z =
        L ((F x) ![chartFrame a z (index 0), chartFrame a z (index 1)]) := by
    have hargs : (fun j : Fin 2 => chartFrame a z (index j)) =
        ![chartFrame a z (index 0), chartFrame a z (index 1)] := by
      funext j
      fin_cases j <;> rfl
    unfold tensorCoefficient
    change b.repr (e ⟨x, (F x) (fun j => chartFrame a z (index j))⟩).2 out = _
    rw [hargs]
    rfl
  simp_rw [hcoeff]
  change L ((F x) ![chartFrame a z (index 0), chartFrame a z (index 1)]) =
    ∑ l : Fin 6, pairEntryWeight (index 0) (index 1) l *
      L (actualTwoFormFrameCoefficient (F x) (chartFrame a z) l)
  have h := congrArg L
    (actualTwoForm_pairExpansion (F x) (chartFrame a z) (index 0) (index 1))
  simpa only [map_sum, map_smul, smul_eq_mul] using h

/-- The original physical Hodge operator preserves actual smooth tensors.
Its output smoothness is derived in every genuine chart. This is independent
of the E21 global coefficient selection and does not infer any Lp membership. -/
theorem actualHodge_smoothTensor (g : ASDGeometry.Metric G)
    (F : ASDClosedGraph.TwoForm E) :
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    SmoothTensor ASDAdjoint.AdjointModel (fun x => (F x).toContinuousMultilinearMap) →
      SmoothTensor ASDAdjoint.AdjointModel
        (fun x => (ASDGeometry.hodgeAt G g x (F x)).toContinuousMultilinearMap) := by
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  intro hF
  apply (nativeSmoothTensor_iff_scalarCoefficients ASDAdjoint.AdjointModel b _).mpr
  intro a index out
  have hpair (k : Fin 6) : ContDiffOn ℝ ∞
      (tensorCoefficient ASDAdjoint.AdjointModel b
        (fun x => (ASDGeometry.hodgeAt G g x (F x)).toContinuousMultilinearMap)
        a ![ASDGeometry.pairFirst k, ASDGeometry.pairSecond k] out)
      (chartDomain ASDAdjoint.AdjointModel (V := ASDAdjoint.Fiber E) a) := by
    have hsum : ContDiffOn ℝ ∞
        (fun z => ∑ l : Fin 6, nativeChartHodgeCoefficient G g a z k l *
          tensorCoefficient ASDAdjoint.AdjointModel b
            (fun x => (F x).toContinuousMultilinearMap)
            a ![ASDGeometry.pairFirst l, ASDGeometry.pairSecond l] out z)
        (chartDomain ASDAdjoint.AdjointModel (V := ASDAdjoint.Fiber E) a) := by
      apply ContDiffOn.sum
      intro l _
      exact ((nativeChartHodgeCoefficient_contDiffOn G g a k l).mono inter_subset_left).mul
        (nativeSmoothTensorCoefficient_contDiffOn ASDAdjoint.AdjointModel b _ hF
          a ![ASDGeometry.pairFirst l, ASDGeometry.pairSecond l] out)
    apply hsum.congr
    intro z hz
    exact nativeHodgeAt_tensorCoefficient G g E J b F a z hz k out
  have hsum : ContDiffOn ℝ ∞
      (fun z => ∑ l : Fin 6, pairEntryWeight (index 0) (index 1) l *
        tensorCoefficient ASDAdjoint.AdjointModel b
          (fun x => (ASDGeometry.hodgeAt G g x (F x)).toContinuousMultilinearMap)
          a ![ASDGeometry.pairFirst l, ASDGeometry.pairSecond l] out z)
      (chartDomain ASDAdjoint.AdjointModel (V := ASDAdjoint.Fiber E) a) := by
    apply ContDiffOn.sum
    intro l _
    exact contDiffOn_const.mul (hpair l)
  apply hsum.congr
  intro z hz
  exact actualTwoForm_tensorCoefficient_pairExpansion E J b
    (fun x => ASDGeometry.hodgeAt G g x (F x)) a z hz index out

#print axioms actualTwoForm_pairExpansion
#print axioms actualTwoForm_tensorCoefficient_pairExpansion
#print axioms actualHodge_smoothTensor
end KnotHolonomy.ContractRevision20261021.ActualHodgeSmoothTensor
