import KnotHolonomy.ContractRevision20261021.RoughNormalCoverMeasurability
import KnotHolonomy.ContractRevision20261021.MetricNormalCoverLp

/-!
Actual compact full-cover L2 for every order of one E21 weak tensor family.
The measurable lift is now DERIVED from that same family's original local
weak scalar conditions, and its energy is controlled by its NEW global
coefficient vector. No old-vector membership and no global core-density
premise enter this bridge. Full weak transformation and smoothing remain
separate obligations.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold ENNReal

namespace KnotHolonomy.ContractRevision20261021.WeakJetNormalCoverLp
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint
open KnotHolonomy.ContractRevision20261021.CovariantSobolev
open KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev
open KnotHolonomy.ContractRevision20261021.RoughNormalCoverMeasurability
open KnotHolonomy.ContractRevision20261021.MetricNormalCoverLp
open KnotHolonomy.ContractRevision20261020.NativeCanonicalNormalTensor

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)

local instance : MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)
local instance : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩

include hS in
/-- The full normal-cover compact L2 conclusion for the SAME rough
actual tensor; its measurable lift is proved, not added as a premise. -/
theorem roughNormalTensor_compact_memLp
    (q₀ : ASDGeometry.Complement S.completion) (s : Completion.Surface d)
    (P : Set (Model 4)) (hP : IsCompact P)
    (hsub : P ⊆ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
    {p : ℕ} (T : CovariantTensor S.bundle p) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
    letI : NormedAddCommGroup
        (ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel) :=
      ContinuousMultilinearMap.normedAddCommGroup
    (∀ a index out, LocallyL2 (chartDomain AdjointModel (V := Fiber S.bundle) a)
      (tensorCoefficient AdjointModel ASDDomains.coefficientBasis T a index out)) →
    MemLp (weightedTensor AdjointModel S.metricData.metric ASDDomains.coefficientBasis
      (fun _ => 1) T) 2 S.measure →
      MemLp (nativeNormalTensorPullback S s T) 2 (volume.restrict P) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  letI : NormedAddCommGroup
      (ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel) :=
    ContinuousMultilinearMap.normedAddCommGroup
  intro hlocal hglobal
  exact actualNormalCoverTensor_compact_memLp S hS q₀ s P hP hsub p T
    (nativeNormalTensorPullback S s T)
    (roughNormalTensor_aestronglyMeasurable S hS s T hlocal).restrict
    (nativeNormalTensorPullback_offAxis S s T) hglobal

include hS in
/-- All levels are from the one original weak family J, with their
unchanged actual derivative relations retained. -/
theorem weakJet_normalTensor_compact_memLp
    (q₀ : ASDGeometry.Complement S.completion) (s : Completion.Surface d)
    (P : Set (Model 4)) (hP : IsCompact P)
    (hsub : P ⊆ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
    (degree k : ℕ) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
    ∀ (J : WeakJetFamily (n := 4) (V := Fiber S.bundle) degree k),
      IsWeakJet AdjointModel S.metricData.metric S.nativeAdjoint.val ASDDomains.coefficientBasis
        S.measure (fun _ => 1) degree k J →
      ∀ j : Fin (k + 1),
        letI : NormedAddCommGroup (ContinuousMultilinearMap ℝ
            (fun _ : Fin (tensorRank degree j.val) => Model 4) AdjointModel) :=
          ContinuousMultilinearMap.normedAddCommGroup
        MemLp (nativeNormalTensorPullback S s (J j)) 2 (volume.restrict P) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  intro J hJ j
  letI : NormedAddCommGroup (ContinuousMultilinearMap ℝ
      (fun _ : Fin (tensorRank degree j.val) => Model 4) AdjointModel) :=
    ContinuousMultilinearMap.normedAddCommGroup
  exact roughNormalTensor_compact_memLp S hS q₀ s P hP hsub (J j)
    (fun a => Fin.cases (hJ.1 a) (fun i => (hJ.2.1 i).2.1 a) j) (hJ.2.2 j)

#print axioms roughNormalTensor_compact_memLp
#print axioms weakJet_normalTensor_compact_memLp

end KnotHolonomy.ContractRevision20261021.WeakJetNormalCoverLp
