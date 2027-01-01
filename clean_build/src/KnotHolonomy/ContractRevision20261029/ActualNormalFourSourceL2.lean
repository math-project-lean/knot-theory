import KnotHolonomy.ContractRevision20261029.ActualNormalDualRowTests
import KnotHolonomy.ContractRevision20261029.ActualSignedEndNormalSourceL2

/-! Actual scalarized four-row source for the normal Coulomb equation.
The original scalar and rank-two sources are read separately in the SAME
frozen frame, with minus scalar and doubled selfdual values. Their local
L2 is supplied from the original boundary carrier, including the axis. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold BigOperators Matrix InnerProductSpace ENNReal

namespace KnotHolonomy.ContractRevision20261029.ActualNormalFourSourceL2
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SingularAnalysis SU2OneForm FixedCone
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint CovariantWeakSobolev
open KnotHolonomy.ContractRevision20261020
open NativeCovariantCalculus NativeCanonicalNormalTensor NativeEndParameterGeometry
open KnotHolonomy.ContractRevision20261021.ActualNormalPrincipalReadout
open ActualNormalPhysicalFourRowDictionary ActualNormalDualRowTests
open ActualSignedEndNormalSourceL2 ActualSupportedEndSource

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega)

local instance modelTensorNormedAddCommGroup (p : ℕ) :
    NormedAddCommGroup (ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel) :=
  ContinuousMultilinearMap.normedAddCommGroup
local instance modelTensorNormedSpace (p : ℕ) :
    NormedSpace ℝ (ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel) :=
  ContinuousMultilinearMap.normedSpace

def actualNormalTensorSourceRows (s : Completion.Surface disk) (z0 : Model 4)
    (b : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 0 => Model 4) AdjointModel)
    (B : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Model 4) AdjointModel)
    (r : Fin 4) (z : Model 4) : AdjointModel :=
  Fin.cases (-(b z ![])) (fun k => (2 : ℝ) • B z
    ![normalFrozenCoverFrame S s z0 (ASDGeometry.pairFirst (fourRowLowIndex k)),
      normalFrozenCoverFrame S s z0 (ASDGeometry.pairSecond (fourRowLowIndex k))]) r

theorem actualNormalTensorSourceRows_memLp (s : Completion.Surface disk) (z0 : Model 4)
    (b : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 0 => Model 4) AdjointModel)
    (B : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Model 4) AdjointModel)
    (μ : Measure (Model 4)) (hb : MemLp b 2 μ) (hB : MemLp B 2 μ) (r : Fin 4) :
    MemLp (actualNormalTensorSourceRows S s z0 b B r) 2 μ := by
  refine Fin.cases ?_ (fun k => ?_) r
  · exact ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 => Model 4) AdjointModel
      ![]).comp_memLp' hb).neg
  · exact ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => Model 4) AdjointModel
      ![normalFrozenCoverFrame S s z0 (ASDGeometry.pairFirst (fourRowLowIndex k)),
        normalFrozenCoverFrame S s z0 (ASDGeometry.pairSecond (fourRowLowIndex k))]).comp_memLp' hB).const_smul (2 : ℝ)

theorem actualNormalTensorSourceRows_physical (s : Completion.Surface disk) (z0 : Model 4)
    (b : CovariantTensor S.bundle 0) (B : ASDClosedGraph.TwoForm S.bundle)
    (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart) (r : Fin 4) :
    actualNormalTensorSourceRows S s z0 (nativeNormalTensorPullback S s b)
      (nativeNormalTensorPullback S s (fun q => (B q).toContinuousMultilinearMap)) r z.val =
      actualNormalSourceFourRows S s z0 z
        (b (coverPoint nu (S.atlas.charts s).chart z) ![])
        (B (coverPoint nu (S.atlas.charts s).chart z)) r := by
  refine Fin.cases ?_ (fun k => ?_) r
  · simp only [actualNormalTensorSourceRows,actualNormalSourceFourRows,Fin.cases_zero,
      nativeNormalTensorPullback_offAxis]
    congr 2
    congr 1
    funext i
    exact Fin.elim0 i
  · simp only [actualNormalTensorSourceRows,actualNormalSourceFourRows,Fin.cases_succ,
      nativeNormalTensorPullback_offAxis,map_smul]
    congr 2
    apply congrArg (B (coverPoint nu (S.atlas.charts s).chart z))
    funext i
    fin_cases i <;> rfl

def actualSignedEndNormalFourSource (s : Completion.Surface disk) (z0 : Model 4)
    (c : ℝ) (circle0 : Circle) (side : Bool) (anchor : physicalEndOpen S.completion side)
    (u w : H (ASDGeometry.endKnot (K := K) side) (nu : ℝ)) (chi chiTime : ℝ → ℝ)
    (r : Fin 4) (z : Model 4) : AdjointModel :=
  actualNormalTensorSourceRows S s z0
    (nativeNormalTensorPullback S s (actualSignedEndScalarSource S c side anchor u w chi chiTime))
    (nativeNormalTensorPullback S s (actualSignedEndTwoSource S c circle0 side anchor u w chi chiTime)) r z

theorem actualSignedEndNormalFourSource_compact_memLp (hS : S.GeometryConditions)
    (s : Completion.Surface disk) (z0 : Model 4) (c : ℝ) (hc : c*c=1)
    (circle0 : Circle) (side : Bool) (anchor : physicalEndOpen S.completion side)
    (u w : H (ASDGeometry.endKnot (K := K) side) (nu : ℝ))
    (chi chiTime : ℝ → ℝ) (hchi : ∀ t, HasDerivAt chi (chiTime t) t)
    (hchiTime : Continuous chiTime) (hsupp : HasCompactSupport chi)
    (P : Set (Model 4)) (hP : IsCompact P)
    (hsub : P ⊆ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
    (r : Fin 4) :
    MemLp (actualSignedEndNormalFourSource S s z0 c circle0 side anchor u w chi chiTime r)
      2 (volume.restrict P) := by
  have h := actualSignedEndSource_normal_compact_memLp S hS s c hc circle0 side anchor
    u w chi chiTime hchi hchiTime hsupp P hP hsub
  exact actualNormalTensorSourceRows_memLp S s z0 _ _ _ h.1 h.2 r

theorem actualSignedEndNormalFourSource_scalar_locallyL2 (hS : S.GeometryConditions)
    (s : Completion.Surface disk) (z0 : Model 4) (c : ℝ) (hc : c*c=1)
    (circle0 : Circle) (side : Bool) (anchor : physicalEndOpen S.completion side)
    (u w : H (ASDGeometry.endKnot (K := K) side) (nu : ℝ))
    (chi chiTime : ℝ → ℝ) (hchi : ∀ t, HasDerivAt chi (chiTime t) t)
    (hchiTime : Continuous chiTime) (hsupp : HasCompactSupport chi)
    (U : Set (Model 4))
    (hU : U ⊆ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
    (r : Fin 4) (out : Fin ASDDomains.coefficientDimension) :
    LocallyL2 U (fun z => ASDDomains.coefficientBasis.repr
      (actualSignedEndNormalFourSource S s z0 c circle0 side anchor u w chi chiTime r z) out) := by
  intro P hP hPU
  exact (ASDDomains.coefficientBasis.coord out).toContinuousLinearMap.comp_memLp'
    (actualSignedEndNormalFourSource_compact_memLp S hS s z0 c hc circle0 side anchor
      u w chi chiTime hchi hchiTime hsupp P hP (hPU.trans hU) r)

#print axioms actualNormalTensorSourceRows_physical
#print axioms actualSignedEndNormalFourSource_compact_memLp
#print axioms actualSignedEndNormalFourSource_scalar_locallyL2
end KnotHolonomy.ContractRevision20261029.ActualNormalFourSourceL2
end
