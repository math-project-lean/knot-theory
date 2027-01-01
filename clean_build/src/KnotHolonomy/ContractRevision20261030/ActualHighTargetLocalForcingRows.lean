import KnotHolonomy.ContractRevision20261030.ActualHighZeroJetLocalForcing
import KnotHolonomy.ContractRevision20261030.ActualH0OrdinaryReadouts
import KnotHolonomy.ContractRevision20261030.ActualH0NormalReadouts

/-!
SOURCE_ONLY: no elaboration or kernel check has been performed.

The actual high target y supplies every ell <= m-1 for the SAME H0
forcing readout of J y. These are precisely the original minus scalar
row and doubled self-dual rows in the existing fixed frames. Only finite
constant linear combinations of the existing canonical coefficients
are used. No weighted-log or connection correction is included in the
forcing, and no regularity of an unknown pair value is assumed.

The target is still actualGraphTarget, so its genuine Y2 membership is
retained. The rank-two component is not an arbitrary new target.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold BigOperators ENNReal Matrix

namespace KnotHolonomy.ContractRevision20261030.ActualHighTargetLocalForcingRows
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint
open KnotHolonomy.ContractRevision20261020
open NativeCovariantCalculus NativeMetricCoordinates NativeModelScalarCoordinates
open NativeModelCovariantPartials
open KnotHolonomy.ContractRevision20261021.CovariantSobolev
open KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev
open KnotHolonomy.ContractRevision20261021.ASDDomains
open KnotHolonomy.ContractRevision20261021.FaithfulCompletion
open KnotHolonomy.ContractRevision20261021.OriginalCanonicalCoverLp
open KnotHolonomy.ContractRevision20261021.OriginalCanonicalCoverWeakPartials
open KnotHolonomy.ContractRevision20261021.ActualNormalPrincipalReadout
open KnotHolonomy.ContractRevision20261029
open ActualCanonicalChartLinear ActualFrozenTwoTensorTrace
open ActualOrdinaryMaximalL2 ActualNormalFourSourceL2
open ActualNormalPhysicalFourRowDictionary ActualNormalDualRowTests
open KnotHolonomy.ContractRevision20261030
open ActualRegularBackgroundDifference ActualOriginalLowerClosure ActualAuxiliaryTargetH0Linear
open ActualH0OrdinaryReadouts ActualH0NormalReadouts ActualHighZeroJetLocalForcing

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega) (hS : S.GeometryConditions)
local instance : MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)
local instance : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩
local instance : FiberBundle AdjointModel (Fiber S.bundle) := S.adjoint.fiberBundle
local instance : VectorBundle ℝ AdjointModel (Fiber S.bundle) := S.adjoint.vectorBundle
local instance : ContMDiffVectorBundle ∞ AdjointModel (Fiber S.bundle) (𝓡 4) := S.adjoint.smoothBundle

/-- The original ordinary forcing of J y has exactly the high target
order; the scalar sign and factor 2 in the self-dual rows are retained. -/
theorem actualHighTarget_ordinary_source_localFourier
    (q : ASDGeometry.Complement S.completion) (z0 : Model 4)
    (y : actualGraphTarget S) (ell : ℕ) (hell : ell ≤ S.order-1)
    (r : Fin 4) (out : Fin coefficientDimension) :
    nativeLocalFourierSobolev (chartDomain AdjointModel (V := Fiber S.bundle) q)
      (actualH0OrdinarySourceRows S hS q z0
        (actualLowerTargetScalarH0Map S (actualHighToBaseTarget S y))
        (actualLowerTargetTwoH0Map S (actualHighToBaseTarget S y)) r out) (ell : ℝ) := by
  let v0 := actualLowerTargetScalarH0Map S (actualHighToBaseTarget S y)
  let v2 := actualLowerTargetTwoH0Map S (actualHighToBaseTarget S y)
  let U : Set (Model 4) := chartDomain AdjointModel (V := Fiber S.bundle) q
  let P := nativeFrozenChartFrameMatrix S.completion S.metricData.metric q z0
  have hU : IsOpen U := nativeWeakChartDomain_isOpen AdjointModel (V := Fiber S.bundle) q
  have hzero := actualHighToBaseTarget_H0_zeroJets S y
  have h0 := actualCanonicalH0_chart_localFourier_of_zeroJet S hS q 0 (S.order-1)
    v0 (actualTargetScalarPart S y) hzero.1 ell hell Fin.elim0 out
  have h2 (i j : Fin 4) := actualCanonicalH0_chart_localFourier_of_zeroJet S hS q 2 (S.order-1)
    v2 (actualTargetTwoPart S y) hzero.2 ell hell ![i,j] out
  refine Fin.cases ?_ (fun k => ?_) r
  · exact nativeLocalFourierSobolev_neg h0
  · change nativeLocalFourierSobolev U (fun z => 2 * ∑ i : Fin 4, ∑ j : Fin 4,
      (P i (ASDGeometry.pairFirst (Fin.castLE (by decide : 3 ≤ 6) k)) *
        P j (ASDGeometry.pairSecond (Fin.castLE (by decide : 3 ≤ 6) k))) *
      actualCanonicalChartScalar S hS q 2 0 0 ![i,j] out v2 z) (ell : ℝ)
    apply nativeLocalFourierSobolev_mul_contDiffOn hU ?_ contDiffOn_const
    apply nativeLocalFourierSobolev_finsetSum
    intro i
    apply nativeLocalFourierSobolev_finsetSum
    intro j
    exact nativeLocalFourierSobolev_mul_contDiffOn hU (h2 i j) contDiffOn_const

/-- Fixed normal vectors introduce only the original constant matrix
coefficients. No smoothness or high regularity of the tensor is used. -/
private theorem normalTwoCoefficient_fixedFrame
    (s : Completion.Surface disk) (z0 : Model 4)
    (B : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Model 4) AdjointModel)
    (z : Model 4) (i j : Fin 4) (out : Fin coefficientDimension) :
    coefficientBasis.repr (B z ![normalFrozenCoverFrame S s z0 i,
      normalFrozenCoverFrame S s z0 j]) out =
      ∑ a : Fin 4, ∑ b : Fin 4,
        (nativeNormalFrozenFrameMatrix S s z0 a i * nativeNormalFrozenFrameMatrix S s z0 b j) *
          nativeModelScalarTensorCoefficient coefficientBasis B ![a,b] out z := by
  have he := twoTensor_fixed_coordinates (B z) (EuclideanSpace.basisFun (Fin 4) ℝ)
    (nativeNormalFrozenFrameMatrix S s z0) i j
  change B z ![normalFrozenCoverFrame S s z0 i,normalFrozenCoverFrame S s z0 j] = _ at he
  rw [he]
  simp only [map_sum,map_smul,Finsupp.finsetSum_apply,Finsupp.smul_apply,smul_eq_mul]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  have harg : (fun t : Fin 2 => EuclideanSpace.basisFun (Fin 4) ℝ (![a,b] t)) =
      ![EuclideanSpace.basisFun (Fin 4) ℝ a,EuclideanSpace.basisFun (Fin 4) ℝ b] := by
    funext t
    fin_cases t <;> rfl
  simp only [nativeModelScalarTensorCoefficient,actualModelTensorCoefficient,harg]

/-- The SAME original normal H0 forcing of J y has all target orders on
the full cover, including compact subsets crossing the normal axis. -/
theorem actualHighTarget_normal_source_localFourier
    (q0 : ASDGeometry.Complement S.completion) (s : Completion.Surface disk) (z0 : Model 4)
    (y : actualGraphTarget S) (ell : ℕ) (hell : ell ≤ S.order-1)
    (r : Fin 4) (out : Fin coefficientDimension) :
    nativeLocalFourierSobolev
      (ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
      (actualH0NormalSourceRows S hS s z0
        (actualLowerTargetScalarH0Map S (actualHighToBaseTarget S y))
        (actualLowerTargetTwoH0Map S (actualHighToBaseTarget S y)) r out) (ell : ℝ) := by
  let v0 := actualLowerTargetScalarH0Map S (actualHighToBaseTarget S y)
  let v2 := actualLowerTargetTwoH0Map S (actualHighToBaseTarget S y)
  let U : Set (Model 4) := ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart
  let P := nativeNormalFrozenFrameMatrix S s z0
  have hU : IsOpen U := ASDGeometry.uniformizingSource_isOpen S.completion nu (S.atlas.charts s).chart
  have hzero := actualHighToBaseTarget_H0_zeroJets S y
  have h0 := actualCanonicalH0_cover_localFourier_of_zeroJet S hS q0 s 0 (S.order-1)
    v0 (actualTargetScalarPart S y) hzero.1 ell hell Fin.elim0 out
  have h2 (i j : Fin 4) := actualCanonicalH0_cover_localFourier_of_zeroJet S hS q0 s 2 (S.order-1)
    v2 (actualTargetTwoPart S y) hzero.2 ell hell ![i,j] out
  refine Fin.cases ?_ (fun k => ?_) r
  · have hrows : actualH0NormalSourceRows S hS s z0 v0 v2 0 out =
        -canonicalCoverScalarCoefficient S hS s 0 0 v0 0 Fin.elim0 out := by
      funext z
      simp only [actualH0NormalSourceRows,actualNormalTensorSourceRows,Fin.cases_zero,
        canonicalCoverScalarCoefficient,nativeModelScalarTensorCoefficient,actualModelTensorCoefficient,
        map_neg,Finsupp.neg_apply,Pi.neg_apply]
      exact congrArg (fun args : Fin 0 → Model 4 =>
        -(coefficientBasis.repr (canonicalCoverTensor S hS s 0 0 v0 0 z args)) out)
        (Subsingleton.elim _ _)
    change nativeLocalFourierSobolev U (actualH0NormalSourceRows S hS s z0 v0 v2 0 out) (ell : ℝ)
    rw [hrows]
    exact nativeLocalFourierSobolev_neg h0
  · have hrows : actualH0NormalSourceRows S hS s z0 v0 v2 k.succ out =
        fun z => 2 * ∑ i : Fin 4, ∑ j : Fin 4,
          (P i (ASDGeometry.pairFirst (fourRowLowIndex k)) *
            P j (ASDGeometry.pairSecond (fourRowLowIndex k))) *
          canonicalCoverScalarCoefficient S hS s 2 0 v2 0 ![i,j] out z := by
      funext z
      simp only [actualH0NormalSourceRows,actualNormalTensorSourceRows,Fin.cases_succ,
        map_smul,Finsupp.smul_apply,smul_eq_mul]
      exact congrArg (fun t : ℝ => 2*t)
        (normalTwoCoefficient_fixedFrame S s z0 (canonicalCoverTensor S hS s 2 0 v2 0) z
          (ASDGeometry.pairFirst (fourRowLowIndex k))
          (ASDGeometry.pairSecond (fourRowLowIndex k)) out)
    change nativeLocalFourierSobolev U (actualH0NormalSourceRows S hS s z0 v0 v2 k.succ out) (ell : ℝ)
    rw [hrows]
    apply nativeLocalFourierSobolev_mul_contDiffOn hU ?_ contDiffOn_const
    apply nativeLocalFourierSobolev_finsetSum
    intro i
    apply nativeLocalFourierSobolev_finsetSum
    intro j
    exact nativeLocalFourierSobolev_mul_contDiffOn hU (h2 i j) contDiffOn_const

#print axioms actualHighTarget_ordinary_source_localFourier
#print axioms actualHighTarget_normal_source_localFourier
end KnotHolonomy.ContractRevision20261030.ActualHighTargetLocalForcingRows
end
