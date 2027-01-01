import KnotHolonomy.ContractRevision20261030.ActualCanonicalChartL2Map
import KnotHolonomy.ContractRevision20261021.FaithfulCompletion

/-!
SOURCE_ONLY: not elaborated or kernel checked.

Finite compact-test combinations of the SAME canonical scalar readouts
are continuous on the original H0 (or higher original) carrier. The
test functions may contain fixed principal, lower, or frozen-frame
coefficients. This is used only for taking original core weak rows to
the closed pair, without choosing new physical fields.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold BigOperators ENNReal

namespace KnotHolonomy.ContractRevision20261030.ActualCanonicalChartFiniteTests
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ContractRevision20261021.CovariantSobolev
open KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev
open KnotHolonomy.ContractRevision20261021.ASDDomains
open KnotHolonomy.ContractRevision20261029.ActualCanonicalCoverLinear
open KnotHolonomy.ContractRevision20261029.ActualCanonicalChartLinear
open KnotHolonomy.ContractRevision20261030.ActualCanonicalChartL2Map

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
local instance : MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)
local instance : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩
local instance : FiberBundle AdjointModel (Fiber S.bundle) := S.adjoint.fiberBundle
local instance : VectorBundle ℝ AdjointModel (Fiber S.bundle) := S.adjoint.vectorBundle
local instance : ContMDiffVectorBundle ∞ AdjointModel (Fiber S.bundle) (𝓡 4) := S.adjoint.smoothBundle

theorem actualCanonicalChart_testPairing_integrable
    (q : ASDGeometry.Complement S.completion) (degree k : ℕ) (j : Fin (k+1))
    (index : Fin (tensorRank degree j.val) → Fin 4) (out : Fin coefficientDimension)
    (P : Set (Model 4)) (hP : IsCompact P)
    (hPU : P ⊆ chartDomain AdjointModel (V := Fiber S.bundle) q)
    (test : Model 4 → ℝ) (htest : ContinuousOn test P)
    (hsupport : ∀ z, z ∉ P → test z = 0) (v : ActualSobolev S degree k) :
    Integrable (fun z => actualCanonicalChartScalar S hS q degree k j index out v z*test z) := by
  exact nativeLocalL2_testPairing_integrable
    (chartDomain AdjointModel (V := Fiber S.bundle) q) _
    (fun C hC hCU => actualCanonicalChartScalar_memLp S hS q degree k j index out C hC hCU v)
    P hP hPU test htest hsupport

theorem actualCanonicalChart_finite_testPairing_continuous
    {ι : Type*} [Fintype ι]
    (q : ASDGeometry.Complement S.completion) (degree k : ℕ) (j : Fin (k+1))
    (index : ι → Fin (tensorRank degree j.val) → Fin 4) (out : ι → Fin coefficientDimension)
    (P : Set (Model 4)) (hP : IsCompact P)
    (hPU : P ⊆ chartDomain AdjointModel (V := Fiber S.bundle) q)
    (test : ι → Model 4 → ℝ) (htest : ∀ i, ContinuousOn (test i) P)
    (hsupport : ∀ i z, z ∉ P → test i z = 0) :
    Continuous (fun v : ActualSobolev S degree k =>
      ∫ z, ∑ i, actualCanonicalChartScalar S hS q degree k j (index i) (out i) v z*test i z) := by
  have he : (fun v : ActualSobolev S degree k =>
      ∫ z, ∑ i, actualCanonicalChartScalar S hS q degree k j (index i) (out i) v z*test i z) =
      (fun v : ActualSobolev S degree k =>
        ∑ i, ∫ z, actualCanonicalChartScalar S hS q degree k j (index i) (out i) v z*test i z) := by
    funext v
    exact integral_finsetSum Finset.univ (fun i _ =>
      actualCanonicalChart_testPairing_integrable S hS q degree k j (index i) (out i)
        P hP hPU (test i) (htest i) (hsupport i) v)
  rw [he]
  exact continuous_finset_sum Finset.univ (fun i _ =>
    actualCanonicalChart_testPairing_continuous S hS q degree k j (index i) (out i)
      P hP hPU (test i) (htest i) (hsupport i))

#print axioms actualCanonicalChart_testPairing_integrable
#print axioms actualCanonicalChart_finite_testPairing_continuous
end KnotHolonomy.ContractRevision20261030.ActualCanonicalChartFiniteTests
end
