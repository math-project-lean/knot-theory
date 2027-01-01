import KnotHolonomy.ContractRevision20261030.ActualOrdinaryFrozenGram
import KnotHolonomy.ContractRevision20261030.ActualOrdinaryTargetDualRows
import KnotHolonomy.ContractRevision20261030.ActualH0OrdinaryReadoutPhysical
import KnotHolonomy.ContractRevision20261029.ActualOrdinaryRowSourcePairing

/-!
SOURCE_ONLY: not elaborated or kernel checked.

The actual ordinary dual scalars are smooth inverse-Gram multiples of
the already available original scalar/SD H0 source rows. The factor two
is already present in those source rows and is not inserted a second
time. Their local L2 and same-physical AE identity follow without a new
tensor evaluation map or any rough regularity assumption.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold BigOperators Matrix InnerProductSpace

namespace KnotHolonomy.ContractRevision20261030.ActualOrdinaryDualScalarL2
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint
open KnotHolonomy.ContractRevision20261020
open NativeCovariantCalculus NativeAdjointChartIsometry NativeMetricTraceBasis NativeMetricCoordinates
open KnotHolonomy.ContractRevision20261021.ASDDomains
open KnotHolonomy.ContractRevision20261021.FaithfulCompletion
open KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev
open KnotHolonomy.ContractRevision20261021.ActualNormalPrincipalReadout
open KnotHolonomy.ContractRevision20261029
open ActualOrdinaryDualRowTests ActualOrdinaryPhysicalTensorInverse ActualOrdinaryPhysicalFourRows
open ActualOrdinaryRowSourcePairing ActualOrdinaryMaximalL2
open KnotHolonomy.ContractRevision20261030
open ActualSelfDualGramRows ActualOrdinaryFrozenGram ActualOrdinaryTargetDualRows
open ActualH0OrdinaryReadouts ActualH0OrdinaryReadoutPhysical

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega) (hS : S.GeometryConditions)
local instance : MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)
local instance : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩
local instance : FiberBundle AdjointModel (Fiber S.bundle) := S.adjoint.fiberBundle
local instance : VectorBundle ℝ AdjointModel (Fiber S.bundle) := S.adjoint.vectorBundle
local instance : ContMDiffVectorBundle ∞ AdjointModel (Fiber S.bundle) (𝓡 4) := S.adjoint.smoothBundle

def actualOrdinaryDualScalarCoefficient
    (q : ASDGeometry.Complement S.completion) (z0 : Model 4)
    (i j : Fin 3) (z : Model 4) : ℝ :=
  (actualOrdinaryFrozenGram S q z0 z 0 0)⁻¹ *
    actualOrdinaryFrozenInverseGram S q z0 z i.succ j.succ

theorem actualOrdinaryDualScalarCoefficient_contDiffOn
    (q : ASDGeometry.Complement S.completion) (z0 : Model 4)
    (hz0 : z0 ∈ (extChartAt (𝓡 4) q).target) (i j : Fin 3) :
    ContDiffOn ℝ ∞ (actualOrdinaryDualScalarCoefficient S q z0 i j)
      (extChartAt (𝓡 4) q).target :=
  ((actualOrdinaryFrozenGram_contDiffOn S q z0 0 0).inv
    (fun z hz => (actualOrdinaryFrozenGram_zero_pos S q z0 hz0 z hz).ne')).mul
      (actualOrdinaryFrozenInverseGram_contDiffOn S q z0 i.succ j.succ)

def actualH0OrdinaryDualScalar
    (q : ASDGeometry.Complement S.completion) (z0 : Model 4)
    (v0 : OriginalTensorSobolevModule S 0 0) (v2 : OriginalTensorSobolevModule S 2 0)
    (r : Fin 4) (out : Fin ASDDomains.coefficientDimension) (z : Model 4) : ℝ :=
  Fin.cases (actualH0OrdinarySourceRows S hS q z0 v0 v2 0 out z)
    (fun i => ∑ j : Fin 3, actualOrdinaryDualScalarCoefficient S q z0 i j z *
      actualH0OrdinarySourceRows S hS q z0 v0 v2 j.succ out z) r

include hS in
theorem actualH0OrdinaryDualScalar_locallyL2
    (q : ASDGeometry.Complement S.completion) (z0 : Model 4)
    (hz0 : z0 ∈ (extChartAt (𝓡 4) q).target)
    (v0 : OriginalTensorSobolevModule S 0 0) (v2 : OriginalTensorSobolevModule S 2 0)
    (r : Fin 4) (out : Fin ASDDomains.coefficientDimension) :
    LocallyL2 (chartDomain AdjointModel (V := Fiber S.bundle) q)
      (actualH0OrdinaryDualScalar S hS q z0 v0 v2 r out) := by
  refine Fin.cases ?_ (fun i => ?_) r
  · exact actualH0OrdinarySourceRows_locallyL2 S hS q z0 v0 v2 0 out
  · intro P hP hPU
    change MemLp (fun z => ∑ j : Fin 3,
      actualOrdinaryDualScalarCoefficient S q z0 i j z *
        actualH0OrdinarySourceRows S hS q z0 v0 v2 j.succ out z) 2 (volume.restrict P)
    apply memLp_finsetSum
    intro j _
    exact nativeCompactContinuous_mul_memLp P hP _ _
      (actualH0OrdinarySourceRows_locallyL2 S hS q z0 v0 v2 j.succ out P hP hPU)
      (((actualOrdinaryDualScalarCoefficient_contDiffOn S q z0 hz0 i j).continuousOn).mono
        (fun z hz => (hPU hz).1))

/-- The literal dual Gram readout in terms of the original doubled SD
source rows. Alternation removes the j=0 contraction internally. -/
theorem actualOrdinaryTargetDualCoordinates_repr
    (q : ASDGeometry.Complement S.completion) (z0 : Model 4)
    (hz0 : z0 ∈ (extChartAt (𝓡 4) q).target) (z : Model 4)
    (hz : z ∈ chartDomain AdjointModel (V := Fiber S.bundle) q)
    (p0 : Fiber S.bundle ((extChartAt (𝓡 4) q).symm z))
    (F : TangentSpace (𝓡 4) ((extChartAt (𝓡 4) q).symm z) [⋀^Fin 2]→L[ℝ]
      Fiber S.bundle ((extChartAt (𝓡 4) q).symm z))
    (r : Fin 4) (out : Fin ASDDomains.coefficientDimension) :
    ASDDomains.coefficientBasis.repr
      (actualOrdinaryTargetDualCoordinates S q z0 hz0 z hz p0 F r) out =
      Fin.cases
        (ASDDomains.coefficientBasis.repr (actualOrdinarySourceFourRows S q z0 z hz p0 F 0) out)
        (fun i => ∑ j : Fin 3, actualOrdinaryDualScalarCoefficient S q z0 i j z *
          ASDDomains.coefficientBasis.repr
            (actualOrdinarySourceFourRows S q z0 z hz p0 F j.succ) out) r := by
  let x := (extChartAt (𝓡 4) q).symm z
  let b := actualOrdinaryFrozenPhysicalBasis S q z0 hz0 z hz.1
  let I := chartIsometry S.bundle S.adjoint q x hz.2
  have hgram := actualOrdinaryFrozenGram_physical S q z0 hz0 z hz.1
  have ha : S.metricData.metric.tensor x (b 0) (b 0) =
      actualOrdinaryFrozenGram S q z0 z 0 0 := by
    simpa only [LinearMap.BilinForm.toMatrix_apply,actualMetricBilinear,
      LinearMap.mk₂_apply,x,b] using
      congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ => M 0 0) hgram
  have hrow (j : Fin 3) : actualOrdinarySourceFourRows S q z0 z hz p0 F j.succ =
      I ((2 : ℝ) • F ![b 0,b j.succ]) := by
    fin_cases j <;>
      simp only [actualOrdinarySourceFourRows,Fin.cases_succ,b,
        actualOrdinaryFrozenPhysicalBasis_apply,fourRowLowIndex,
        ASDGeometry.pairFirst,ASDGeometry.pairSecond] <;> rfl
  refine Fin.cases rfl (fun i => ?_) r
  change ASDDomains.coefficientBasis.repr
    (I (actualSelfDualGramRowCoefficient S.completion S.metricData.metric x b F i)) out =
      ∑ j : Fin 3, actualOrdinaryDualScalarCoefficient S q z0 i j z *
        ASDDomains.coefficientBasis.repr
          (actualOrdinarySourceFourRows S q z0 z hz p0 F j.succ) out
  have hg : (actualMetricBilinear S.metricData.metric x).toMatrix b =
      actualOrdinaryFrozenGram S q z0 z := hgram
  rw [actualSelfDualGramRowCoefficient,ha,hg,
    actualOrdinaryFrozenGram_inverse S q z0 hz0 z hz.1]
  unfold nativeCoefficientMatrixAction
  rw [Fin.sum_univ_succ]
  dsimp only
  have hzF : F ![b 0,b 0] = 0 :=
    F.map_eq_zero_of_eq ![b 0,b 0] (i := 0) (j := 1) rfl (by decide)
  rw [hzF]
  simp only [smul_zero,zero_add,map_smul,map_sum,
    hrow,actualOrdinaryDualScalarCoefficient,Finsupp.smul_apply,Finsupp.finsetSum_apply,
    smul_eq_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

include hS in
/-- Every actual physical representative yields the same local dual
scalars almost everywhere. The actual target will supply these witnesses. -/
theorem actualH0OrdinaryDualScalar_physical_ae
    (q : ASDGeometry.Complement S.completion) (z0 : Model 4)
    (hz0 : z0 ∈ (extChartAt (𝓡 4) q).target)
    (v0 : OriginalTensorSobolevModule S 0 0) (v2 : OriginalTensorSobolevModule S 2 0)
    (A : CovariantTensor S.bundle 0) (F : ASDClosedGraph.TwoForm S.bundle)
    (hA : PhysicalRealization S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint 0 0 (fun _ => 1) v0 A)
    (hF : PhysicalRealization S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint 2 0 (fun _ => 1) v2
      (fun x => (F x).toContinuousMultilinearMap)) :
    ∀ᵐ z ∂(volume : Measure (Model 4)),
      ∀ hz : z ∈ chartDomain AdjointModel (V := Fiber S.bundle) q,
        ∀ (r : Fin 4) (out : Fin ASDDomains.coefficientDimension),
          actualH0OrdinaryDualScalar S hS q z0 v0 v2 r out z =
            ASDDomains.coefficientBasis.repr
              (actualOrdinaryTargetDualCoordinates S q z0 hz0 z hz
                (A ((extChartAt (𝓡 4) q).symm z) Fin.elim0)
                (F ((extChartAt (𝓡 4) q).symm z)) r) out := by
  have he := actualH0OrdinarySourceRows_physical_ae S hS q z0 v0 v2 A
    (fun x => (F x).toContinuousMultilinearMap) hA hF
  filter_upwards [he] with z hzrow
  intro hz r out
  rw [actualOrdinaryTargetDualCoordinates_repr S q z0 hz0 z hz]
  refine Fin.cases ?_ (fun i => ?_) r
  · exact (hzrow hz 0 out).trans
      (actualOrdinarySourceFourRows_repr S q z0 z hz A
        (fun x => (F x).toContinuousMultilinearMap)
        (F ((extChartAt (𝓡 4) q).symm z)) rfl 0 out).symm
  · simp only [actualH0OrdinaryDualScalar,Fin.cases_succ]
    apply Finset.sum_congr rfl
    intro j _
    rw [hzrow hz j.succ out,
      actualOrdinarySourceFourRows_repr S q z0 z hz A
        (fun x => (F x).toContinuousMultilinearMap)
        (F ((extChartAt (𝓡 4) q).symm z)) rfl j.succ out]

#print axioms actualOrdinaryDualScalarCoefficient_contDiffOn
#print axioms actualH0OrdinaryDualScalar_locallyL2
#print axioms actualOrdinaryTargetDualCoordinates_repr
#print axioms actualH0OrdinaryDualScalar_physical_ae
end KnotHolonomy.ContractRevision20261030.ActualOrdinaryDualScalarL2
end
