import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002OrdinaryTargetAssembly
import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002CompactSmoothNativeReturn

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalASDMeasuredPRO002OrdinaryTensorChartReturn
open scoped _root_.Topology ContDiff Manifold ENNReal InnerProductSpace
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 14000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDActualChartPulledScalarsGiveCompactTensorTests
universe u
local instance (p : ℕ) : NormedAddCommGroup (TensorModel p) :=
  ContinuousMultilinearMap.normedAddCommGroup
local instance (p : ℕ) : NormedSpace ℝ (TensorModel p) :=
  ContinuousMultilinearMap.normedSpace

def ExpectedOriginalASDActualChartPulledScalarsGiveCompactTensorTests : Prop :=
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    ∀ (anchor : P),
      let e := extChartAt (𝓡 4) anchor
      let V := AdjointTensorChartReadout.chartDomain S.bundle S.adjoint anchor
      let U := e.source ∩ e ⁻¹' V
      IsOpen V ∧ IsOpen U ∧ anchor ∈ U ∧
      ∀ (g : P → ℝ), ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ g →
        HasCompactSupport g → tsupport g ⊆ U →
        ∀ (p : ℕ) (A : TensorModel p),
          let Q := e '' tsupport g
          let θ : Model 4 → TensorModel p :=
            V.indicator (fun z => g (e.symm z) • A)
          IsCompact Q ∧ Q ⊆ V ∧ ContDiff ℝ ∞ θ ∧ tsupport θ ⊆ Q ∧
          (∀ q ∈ U, θ (e q) = g q • A) ∧
          (∀ q ∈ U, q ∉ e.source ∩ e ⁻¹' Q → g q = 0)

/-- A compact physical scalar gives the same coefficient tensor in the
anchored ordinary chart, with its support transported by that chart. -/
theorem the_actual_chart_pulled_scalars_give_compact_tensor_tests :
    ExpectedOriginalASDActualChartPulledScalarsGiveCompactTensorTests.{u} := by
  classical
  intro K disk ν omega S G P
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  intro anchor e V U
  let adjointBase := (trivializationAt ASDAdjoint.AdjointModel
    (ASDAdjoint.Fiber S.bundle) anchor).baseSet
  have hVValue : V = e.target ∩ e.symm ⁻¹' adjointBase :=
    congrFun (AdjointTensorChartReadout.chartDomain_full_value S.bundle S.adjoint) anchor
  have hVTarget : V ⊆ e.target := hVValue ▸ inter_subset_left
  have hVOpen : IsOpen V :=
    AdjointTensorLocalOperator.chartDomain_isOpen S.bundle S.adjoint anchor
  have hSourceOpen : IsOpen e.source := isOpen_extChartAt_source anchor
  have hChart : ContinuousOn e e.source := continuousOn_extChartAt anchor
  have hAnchorSource : anchor ∈ e.source := mem_extChartAt_source anchor
  have hAnchorV : e anchor ∈ V := by
    rw [hVValue]
    refine ⟨e.map_source hAnchorSource, ?_⟩
    change e.symm (e anchor) ∈ adjointBase
    rw [e.left_inv hAnchorSource]
    exact mem_baseSet_trivializationAt ASDAdjoint.AdjointModel
      (ASDAdjoint.Fiber S.bundle) anchor
  refine ⟨hVOpen, hChart.isOpen_inter_preimage hSourceOpen hVOpen,
    ⟨hAnchorSource, hAnchorV⟩, ?_⟩
  intro g hg hCompact hSupport p A Q θ
  have hQCompact : IsCompact Q :=
    hCompact.image_of_continuousOn (hChart.mono fun q hq => (hSupport hq).1)
  have hQSubset : Q ⊆ V := by
    rintro z ⟨q, hq, rfl⟩
    exact (hSupport hq).2
  have hZero (z : Model 4) (hz : z ∉ Q) : θ z = 0 := by
    by_cases hV : z ∈ V
    · change V.indicator (fun w => g (e.symm w) • A) z = 0
      rw [Set.indicator_of_mem hV]
      have hScalarZero : g (e.symm z) = 0 := by
        apply image_eq_zero_of_notMem_tsupport
        intro h
        exact hz ⟨e.symm z, h, e.right_inv (hVTarget hV)⟩
      rw [hScalarZero]
      apply ContinuousMultilinearMap.ext
      intro v
      change (0 : ℝ) • A v = (0 : ASDAdjoint.AdjointModel)
      exact zero_smul ℝ (A v)
    · exact Set.indicator_of_notMem hV _
  have hθSupport : tsupport θ ⊆ Q := by
    apply closure_minimal _ hQCompact.isClosed
    intro z hz
    by_contra hn
    exact hz (hZero z hn)
  have hInverse : ContMDiffOn 𝓘(ℝ, Model 4) (𝓡 4) ∞ e.symm e.target :=
    contMDiffOn_extChartAt_symm anchor
  have hPull : ContDiffOn ℝ ∞ (fun z => g (e.symm z)) V :=
    (hg.comp_contMDiffOn (hInverse.mono hVTarget)).contDiffOn
  have hSmoothOn : ContDiffOn ℝ ∞ θ V := by
    apply (hPull.smul_const A).congr
    intro z hz
    exact Set.indicator_of_mem hz _
  have hSmoothOff : ContDiffOn ℝ ∞ θ Qᶜ := by
    apply (contDiffOn_const : ContDiffOn ℝ ∞ (fun _ : Model 4 => (0 : TensorModel p)) Qᶜ).congr
    exact hZero
  have hSmooth : ContDiff ℝ ∞ θ := by
    apply contDiff_iff_contDiffAt.mpr
    intro z
    by_cases hz : z ∈ V
    · exact hSmoothOn.contDiffAt (hVOpen.mem_nhds hz)
    · exact hSmoothOff.contDiffAt
        (hQCompact.isClosed.isOpen_compl.mem_nhds fun h => hz (hQSubset h))
  refine ⟨hQCompact, hQSubset, hSmooth, hθSupport, ?_, ?_⟩
  · intro q hq
    change V.indicator (fun z => g (e.symm z) • A) (e q) = g q • A
    have hqV : e q ∈ V := hq.2
    rw [Set.indicator_of_mem hqV, e.left_inv hq.1]
  · intro q hq hOutside
    apply image_eq_zero_of_notMem_tsupport
    intro h
    exact hOutside ⟨hq.1, ⟨q, h, rfl⟩⟩

end KnotHolonomy.ProofExecution20261113.OriginalASDActualChartPulledScalarsGiveCompactTensorTests
