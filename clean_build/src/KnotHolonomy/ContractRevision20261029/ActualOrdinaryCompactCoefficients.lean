import KnotHolonomy.ContractRevision20261029.ActualOrdinaryRowTestModels
import KnotHolonomy.ContractRevision20261029.ActualOrdinaryCompactIntegral

/-! Genuine compact coordinate extensions of original compact physical
tests. No arbitrary off-chart value of a partial-equivalence inverse is
treated as a valid coefficient. On the entire original common chart the
extension is exactly the original coefficient, with its true derivative. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter
open scoped Topology ContDiff Manifold BigOperators

namespace KnotHolonomy.ContractRevision20261029.ActualOrdinaryCompactCoefficients
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint CovariantSobolev CovariantWeakSobolev
open KnotHolonomy.ContractRevision20261020 NativeCovariantCalculus NativeAdjointChartIsometry
open KnotHolonomy.ContractRevision20261029
open ActualOrdinaryChartCoefficients ActualOrdinaryIntrinsicPairing ActualOrdinaryCurvaturePolynomial
open ActualOrdinaryRowTestModels ActualOrdinaryCompactIntegral

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega)
local instance : FiberBundle AdjointModel (Fiber S.bundle) := S.adjoint.fiberBundle
local instance : VectorBundle ℝ AdjointModel (Fiber S.bundle) := S.adjoint.vectorBundle
local instance : ContMDiffVectorBundle ∞ AdjointModel (Fiber S.bundle) (𝓡 4) := S.adjoint.smoothBundle

def actualOrdinaryCompactCoefficient {p : ℕ} (q : ASDGeometry.Complement S.completion)
    (P : Set (Model 4)) (T : CovariantTensor S.bundle p) (index : Fin p → Fin 4) : Model 4 → AdjointModel :=
  P.indicator (ordinaryTensorCoefficient S q T index)

theorem actualOrdinaryCompactCoefficient_tsupport {p : ℕ}
    (q : ASDGeometry.Complement S.completion) (P : Set (Model 4)) (hP : IsClosed P)
    (T : CovariantTensor S.bundle p) (index : Fin p → Fin 4) :
    tsupport (actualOrdinaryCompactCoefficient S q P T index) ⊆ P := by
  apply closure_minimal ?_ hP
  intro z hz
  by_contra hzP
  exact hz (Set.indicator_of_notMem hzP _)

theorem actualOrdinaryCompactCoefficient_eq {p : ℕ}
    (q : ASDGeometry.Complement S.completion) (P : Set (Model 4))
    (hPQ : P ⊆ chartDomain AdjointModel (V := Fiber S.bundle) q)
    (T : CovariantTensor S.bundle p)
    (hTC : ∀ x ∉ (extChartAt (𝓡 4) q).symm '' P, T x = 0)
    (index : Fin p → Fin 4) (z : Model 4)
    (hz : z ∈ chartDomain AdjointModel (V := Fiber S.bundle) q) :
    actualOrdinaryCompactCoefficient S q P T index z = ordinaryTensorCoefficient S q T index z := by
  by_cases hzP : z ∈ P
  · exact Set.indicator_of_mem hzP _
  · rw [actualOrdinaryCompactCoefficient,Set.indicator_of_notMem hzP]
    have hx : (extChartAt (𝓡 4) q).symm z ∉ (extChartAt (𝓡 4) q).symm '' P :=
      fun h => hzP ((ordinaryChart_symm_mem_image S.completion q P (fun _ hy => (hPQ hy).1) z hz.1).mp h)
    rw [ordinaryTensorCoefficient_isometry S q T index z hz,hTC _ hx]
    change (0 : AdjointModel) = chartIsometry S.bundle S.adjoint q ((extChartAt (𝓡 4) q).symm z) hz.2 0
    exact (map_zero _).symm

theorem actualOrdinaryCompactCoefficient_germ {p : ℕ}
    (q : ASDGeometry.Complement S.completion) (P : Set (Model 4))
    (hPQ : P ⊆ chartDomain AdjointModel (V := Fiber S.bundle) q)
    (T : CovariantTensor S.bundle p)
    (hTC : ∀ x ∉ (extChartAt (𝓡 4) q).symm '' P, T x = 0)
    (index : Fin p → Fin 4) (z : Model 4)
    (hz : z ∈ chartDomain AdjointModel (V := Fiber S.bundle) q) :
    actualOrdinaryCompactCoefficient S q P T index =ᶠ[𝓝 z] ordinaryTensorCoefficient S q T index := by
  filter_upwards [(nativeWeakChartDomain_isOpen (n := 4) AdjointModel (V := Fiber S.bundle) q).mem_nhds hz] with y hy
  exact actualOrdinaryCompactCoefficient_eq S q P hPQ T hTC index y hy

theorem actualOrdinaryCompactCoefficient_fderiv {p : ℕ}
    (q : ASDGeometry.Complement S.completion) (P : Set (Model 4))
    (hPQ : P ⊆ chartDomain AdjointModel (V := Fiber S.bundle) q)
    (T : CovariantTensor S.bundle p)
    (hTC : ∀ x ∉ (extChartAt (𝓡 4) q).symm '' P, T x = 0)
    (index : Fin p → Fin 4) (z : Model 4)
    (hz : z ∈ chartDomain AdjointModel (V := Fiber S.bundle) q) :
    fderiv ℝ (actualOrdinaryCompactCoefficient S q P T index) z =
      fderiv ℝ (ordinaryTensorCoefficient S q T index) z :=
  (actualOrdinaryCompactCoefficient_germ S q P hPQ T hTC index z hz).fderiv_eq

theorem actualOrdinaryCompactCoefficient_smooth_compact {p : ℕ}
    (q : ASDGeometry.Complement S.completion) (P : Set (Model 4)) (hP : IsCompact P)
    (hPQ : P ⊆ chartDomain AdjointModel (V := Fiber S.bundle) q)
    (T : CovariantTensor S.bundle p)
    (hT : SmoothTensor AdjointModel T)
    (hTC : ∀ x ∉ (extChartAt (𝓡 4) q).symm '' P, T x = 0)
    (index : Fin p → Fin 4) :
    ContDiff ℝ ∞ (actualOrdinaryCompactCoefficient S q P T index) ∧
      HasCompactSupport (actualOrdinaryCompactCoefficient S q P T index) ∧
      tsupport (actualOrdinaryCompactCoefficient S q P T index) ⊆ P := by
  have hs := actualOrdinaryCompactCoefficient_tsupport S q P hP.isClosed T index
  refine ⟨?_,hP.of_isClosed_subset (isClosed_tsupport _) hs,hs⟩
  apply contDiff_of_contDiffOn_tsupport _ _
    (nativeWeakChartDomain_isOpen (n := 4) AdjointModel (V := Fiber S.bundle) q) _ (hs.trans hPQ)
  apply (ordinaryTensorCoefficient_contDiffOn S q T index hT).congr
  intro z hz
  exact actualOrdinaryCompactCoefficient_eq S q P hPQ T hTC index z hz

#print axioms actualOrdinaryCompactCoefficient_eq
#print axioms actualOrdinaryCompactCoefficient_fderiv
#print axioms actualOrdinaryCompactCoefficient_smooth_compact
end KnotHolonomy.ContractRevision20261029.ActualOrdinaryCompactCoefficients
end
