import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002OrdinaryTargetAssembly
import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002CompactSmoothNativeReturn
import Mathlib.Topology.Compactness.Lindelof
import Mathlib.Topology.Compactness.SigmaCompact

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open scoped _root_.Topology Manifold ENNReal InnerProductSpace
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 14000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDOrdinaryChartWindowsGiveItsSameCountableCover
universe u

def ExpectedOriginalASDOrdinaryChartWindowsGiveItsSameCountableCover : Prop :=
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    let U := fun anchor : P =>
      let e := extChartAt (𝓡 4) anchor
      e.source ∩ e ⁻¹' (AdjointTensorChartReadout.chartDomain S.bundle S.adjoint anchor)
    (∀ anchor : P, IsOpen (U anchor) ∧ anchor ∈ U anchor) →
    ∃ W : ℕ → Set P,
      (∀ n, IsOpen (W n) ∧ IsSigmaCompact (W n) ∧ (W n = ∅ ∨ ∃ anchor : P, W n = U anchor)) ∧
      ∀ q : P, ∃ n, q ∈ W n


theorem the_actual_asd_ordinary_chart_windows_give_its_same_countable_cover :
    ExpectedOriginalASDOrdinaryChartWindowsGiveItsSameCountableCover.{u} := by
  intro K disk ν omega S G P U hU
  by_cases hP : Nonempty P
  · let : Nonempty P := hP
    let : SecondCountableTopology P := ASDGeometry.complementSecondCountable G
    let : ChartedSpace (Model 4) P := ASDGeometry.complementCharts G
    let : LocallyCompactSpace P := ChartedSpace.locallyCompactSpace (Model 4) P
    have hSigma (anchor : P) : IsSigmaCompact (U anchor) := by
      let : LocallyCompactSpace (U anchor) := (hU anchor).1.locallyCompactSpace
      exact (isSigmaCompact_iff_sigmaCompactSpace (s := U anchor)).2
        sigmaCompactSpace_of_locallyCompact_secondCountable
    have hCover : (univ : Set P) ⊆ ⋃ anchor, U anchor :=
      fun q _ => mem_iUnion.mpr ⟨q, (hU q).2⟩
    obtain ⟨anchors, hCountableCover⟩ :=
      (isLindelof_univ (X := P)).indexed_countable_subcover U (fun q => (hU q).1) hCover
    refine ⟨fun n => U (anchors n), fun n => ⟨(hU (anchors n)).1, hSigma (anchors n),
      Or.inr ⟨anchors n, rfl⟩⟩, ?_⟩
    intro q
    exact mem_iUnion.mp (hCountableCover (mem_univ q))
  · refine ⟨fun _ => ∅, fun _ => ⟨isOpen_empty, isSigmaCompact_empty, Or.inl rfl⟩, ?_⟩
    intro q
    exact (hP ⟨q⟩).elim

end KnotHolonomy.ProofExecution20261113.OriginalASDOrdinaryChartWindowsGiveItsSameCountableCover
