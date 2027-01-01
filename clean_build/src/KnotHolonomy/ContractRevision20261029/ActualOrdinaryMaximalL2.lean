import KnotHolonomy.ContractRevision20261029.ActualOrdinaryCoulombCoefficients
import KnotHolonomy.ContractRevision20261029.ActualSignedEndNormalSourceL2

/-! SAME signed original maximal-field value and its full scalar / two-form
source in an ordinary chart. Their actual frozen scalar coefficients
are locally L2 before any weak derivative or H1 is supplied. Both the
source sign and its doubled selfdual readout are retained. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold BigOperators Matrix

namespace KnotHolonomy.ContractRevision20261029.ActualOrdinaryMaximalL2
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SingularAnalysis SU2OneForm FixedCone
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint CovariantSobolev CovariantWeakSobolev
open KnotHolonomy.ContractRevision20261020 NativeCovariantCalculus NativeEndParameterGeometry
open KnotHolonomy.ContractRevision20261021
open ActualSupportedEndSuspension ActualSupportedEndSource ActualRoughEndNormalL2
open ActualSignedEndNormalSourceL2 ActualOrdinaryCoulombCoefficients

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega)

def actualOrdinaryFrozenScalarValue (q : ASDGeometry.Complement S.completion) (z0 : Model 4)
    (T : CovariantTensor S.bundle 1) (j : Fin 4)
    (out : Fin ASDDomains.coefficientDimension) (z : Model 4) : ℝ := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  exact ∑ i : Fin 4, nativeFrozenChartFrameMatrix S.completion S.metricData.metric q z0 i j *
    tensorCoefficient AdjointModel ASDDomains.coefficientBasis T q (fun _ => i) out z

def actualOrdinaryScalarSourceRows (q : ASDGeometry.Complement S.completion) (z0 : Model 4)
    (b : CovariantTensor S.bundle 0) (B : CovariantTensor S.bundle 2)
    (r : Fin 4) (out : Fin ASDDomains.coefficientDimension) (z : Model 4) : ℝ := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  let P := nativeFrozenChartFrameMatrix S.completion S.metricData.metric q z0
  exact Fin.cases (-(tensorCoefficient AdjointModel ASDDomains.coefficientBasis b q Fin.elim0 out z))
    (fun k => 2 * ∑ i : Fin 4, ∑ j : Fin 4,
      (P i (ASDGeometry.pairFirst (Fin.castLE (by decide : 3 ≤ 6) k)) *
        P j (ASDGeometry.pairSecond (Fin.castLE (by decide : 3 ≤ 6) k))) *
      tensorCoefficient AdjointModel ASDDomains.coefficientBasis B q ![i,j] out z) r

theorem actualSignedBoundarySuspension_ordinary_locallyL2 (hS : S.GeometryConditions)
    (q : ASDGeometry.Complement S.completion) (z0 : Model 4) (c : ℝ) (hc : c*c=1)
    (circle0 : Circle) (side : Bool) (anchor : physicalEndOpen S.completion side)
    (u : H (ASDGeometry.endKnot (K := K) side) (nu : ℝ))
    (chi : ℝ → ℝ) (hchi : Continuous chi) (hcompact : HasCompactSupport chi)
    (j : Fin 4) (out : Fin ASDDomains.coefficientDimension) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
    LocallyL2 (chartDomain AdjointModel (V := Fiber S.bundle) q)
      (actualOrdinaryFrozenScalarValue S q z0
        (actualSignedBoundarySuspension S c circle0 side anchor u chi) j out) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  obtain ⟨hm,hLp⟩ := actualSignedBoundaryInput_measurable_memLp S hS c hc side u chi hchi hcompact
  have h := actualRoughEnd_chartCoefficient_locallyL2 S hS circle0 side anchor _ hm hLp
  intro P hP hPQ
  unfold actualOrdinaryFrozenScalarValue
  apply memLp_finsetSum
  intro i _
  exact (h q (fun _ => i) out P hP hPQ).const_mul _

theorem actualSignedEndSource_ordinary_rows_locallyL2 (hS : S.GeometryConditions)
    (q : ASDGeometry.Complement S.completion) (z0 : Model 4) (c : ℝ) (hc : c*c=1)
    (circle0 : Circle) (side : Bool) (anchor : physicalEndOpen S.completion side)
    (u w : H (ASDGeometry.endKnot (K := K) side) (nu : ℝ)) (chi chiTime : ℝ → ℝ)
    (hchi : ∀ t, HasDerivAt chi (chiTime t) t) (hchiTime : Continuous chiTime)
    (hcompact : HasCompactSupport chi) (r : Fin 4) (out : Fin ASDDomains.coefficientDimension) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
    LocallyL2 (chartDomain AdjointModel (V := Fiber S.bundle) q)
      (actualOrdinaryScalarSourceRows S q z0
        (actualSignedEndScalarSource S c side anchor u w chi chiTime)
        (actualSignedEndTwoSource S c circle0 side anchor u w chi chiTime) r out) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  have h := actualSignedEndSource_chartCoefficients_locallyL2 S hS c hc circle0 side anchor
    u w chi chiTime hchi hchiTime hcompact
  intro P hP hPQ
  unfold actualOrdinaryScalarSourceRows
  refine Fin.cases ?_ (fun k => ?_) r
  · exact (h.1 q Fin.elim0 out P hP hPQ).neg
  · apply MemLp.const_mul
    apply memLp_finsetSum
    intro i _
    apply memLp_finsetSum
    intro j _
    exact (h.2 q ![i,j] out P hP hPQ).const_mul _

#print axioms actualSignedBoundarySuspension_ordinary_locallyL2
#print axioms actualSignedEndSource_ordinary_rows_locallyL2
end KnotHolonomy.ContractRevision20261029.ActualOrdinaryMaximalL2
end
