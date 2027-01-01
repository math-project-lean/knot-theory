import KnotHolonomy.ContractRevision20261020.NativeRiemannianParameterGram
import KnotHolonomy.ContractRevision20261020.PositiveWeightComplementDifferential
import KnotHolonomy.ContractRevision20261020.NativeConeVolumeDeterminant

/-! The literal original adapted normal chart restricted to the actual
surface complement. Its differential is the original normalChartVector,
and the original cone condition gives its exact metric Gram matrix. -/
noncomputable section
open Set Function Bundle Manifold Filter
open scoped Topology ContDiff Manifold BigOperators Matrix
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.ContractRevision20261020.NativeNormalComplementChart
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 PositiveWeightSupply
open NativeRiemannianParameterGram NativeConeVolumeDeterminant

variable {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d)

def actualNormalComplementChart (C : ASDGeometry.AdaptedNormalChart G)
    (q₀ : ASDGeometry.Complement G) :
    OpenPartialHomeomorph (Model 4) (ASDGeometry.Complement G) :=
  C.chart.trans (G.complementOpen.openPartialHomeomorphSubtypeCoe ⟨q₀⟩).symm

theorem actualNormalComplementChart_source (C : ASDGeometry.AdaptedNormalChart G)
    (q₀ : ASDGeometry.Complement G) :
    (actualNormalComplementChart G C q₀).source =
      C.chart.source ∩ C.chart ⁻¹' (G.complementOpen : Set (Completion.Ambient d)) := by
  simp only [actualNormalComplementChart, OpenPartialHomeomorph.trans_source,
    OpenPartialHomeomorph.symm_source,
    TopologicalSpace.Opens.openPartialHomeomorphSubtypeCoe_target]

theorem mem_actualNormalComplementChart_source (C : ASDGeometry.AdaptedNormalChart G)
    (q₀ : ASDGeometry.Complement G) (z : Model 4) :
    z ∈ (actualNormalComplementChart G C q₀).source ↔
      z ∈ C.chart.source ∧ ¬ (z 2 = 0 ∧ z 3 = 0) := by
  rw [actualNormalComplementChart_source]
  change (z ∈ C.chart.source ∧ C.chart z ∉ range (Completion.surfaceMap d)) ↔ _
  constructor
  · rintro ⟨hz,hn⟩
    exact ⟨hz,fun ha => hn ((C.surface_iff z hz).mpr ha)⟩
  · rintro ⟨hz,hn⟩
    exact ⟨hz,fun ha => hn ((C.surface_iff z hz).mp ha)⟩

theorem actualNormalComplementChart_val (C : ASDGeometry.AdaptedNormalChart G)
    (q₀ : ASDGeometry.Complement G) (z : Model 4)
    (hz : z ∈ (actualNormalComplementChart G C q₀).source) :
    (actualNormalComplementChart G C q₀ z).val = C.chart z := by
  have hz' := hz
  rw [actualNormalComplementChart_source] at hz'
  change (G.complementOpen.openPartialHomeomorphSubtypeCoe ⟨q₀⟩)
    ((G.complementOpen.openPartialHomeomorphSubtypeCoe ⟨q₀⟩).symm (C.chart z)) = C.chart z
  apply (G.complementOpen.openPartialHomeomorphSubtypeCoe ⟨q₀⟩).right_inv
  simpa only [TopologicalSpace.Opens.openPartialHomeomorphSubtypeCoe_target,
    Set.mem_preimage] using hz'.2

theorem actualNormalComplementChart_point (C : ASDGeometry.AdaptedNormalChart G)
    (q₀ : ASDGeometry.Complement G) (z : Model 4)
    (hz : z ∈ C.chart.source) (hn : ¬ (z 2 = 0 ∧ z 3 = 0)) :
    actualNormalComplementChart G C q₀ z = ASDGeometry.normalChartPoint G C z hz hn := by
  apply Subtype.ext
  exact actualNormalComplementChart_val G C q₀ z
    ((mem_actualNormalComplementChart_source G C q₀ z).mpr ⟨hz,hn⟩)

theorem actualNormalComplementChart_contMDiffAt (C : ASDGeometry.AdaptedNormalChart G)
    (q₀ : ASDGeometry.Complement G) (z : Model 4)
    (hz : z ∈ (actualNormalComplementChart G C q₀).source) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ContMDiffAt 𝓘(ℝ,Model 4) (𝓡 4) ∞ (actualNormalComplementChart G C q₀) z := by
  letI := G.ambientCharts; letI := G.ambientManifold
  have hz' := ((mem_actualNormalComplementChart_source G C q₀ z).mp hz).1
  apply (ContMDiffAt.subtypeVal_comp_iff G.complementOpen
    (actualNormalComplementChart G C q₀) z).mp
  apply (C.smooth.contMDiffAt (C.chart.open_source.mem_nhds hz')).congr_of_eventuallyEq
  filter_upwards [(actualNormalComplementChart G C q₀).open_source.mem_nhds hz] with w hw
  exact actualNormalComplementChart_val G C q₀ w hw

theorem actualNormalComplementChart_contMDiffOn (C : ASDGeometry.AdaptedNormalChart G)
    (q₀ : ASDGeometry.Complement G) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ContMDiffOn 𝓘(ℝ,Model 4) (𝓡 4) ∞ (actualNormalComplementChart G C q₀)
      (actualNormalComplementChart G C q₀).source := by
  letI := G.ambientCharts; letI := G.ambientManifold
  exact fun z hz => (actualNormalComplementChart_contMDiffAt G C q₀ z hz).contMDiffWithinAt

theorem actualNormalComplementChart_mfderiv (C : ASDGeometry.AdaptedNormalChart G)
    (q₀ : ASDGeometry.Complement G) (z : Model 4)
    (hz : z ∈ (actualNormalComplementChart G C q₀).source) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    mfderiv 𝓘(ℝ,Model 4) (𝓡 4) (actualNormalComplementChart G C q₀) z =
      (ASDGeometry.inclusionDerivativeInverse G (actualNormalComplementChart G C q₀ z)).comp
        (mfderiv 𝓘(ℝ,Model 4) (𝓡 4) C.chart z) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  let e := actualNormalComplementChart G C q₀
  have he := (actualNormalComplementChart_contMDiffAt G C q₀ z hz).mdifferentiableAt (by simp)
  have hi := (actualComplement_inclusion_contMDiff G (e z)).mdifferentiableAt (by simp)
  have heq : (Subtype.val : ASDGeometry.Complement G → Completion.Ambient d) ∘ e
      =ᶠ[𝓝 z] C.chart := by
    filter_upwards [e.open_source.mem_nhds hz] with w hw
    exact actualNormalComplementChart_val G C q₀ w hw
  have hd := heq.mfderiv_eq (I := 𝓘(ℝ,Model 4)) (I' := 𝓡 4)
  rw [mfderiv_comp z hi he] at hd
  have hinv := actualComplement_inclusion_isInvertible G (e z)
  apply ContinuousLinearMap.ext
  intro v
  have hv := congrArg (fun L => L v) hd
  change (mfderiv (𝓡 4) (𝓡 4)
      (Subtype.val : ASDGeometry.Complement G → Completion.Ambient d) (e z))
      (mfderiv 𝓘(ℝ,Model 4) (𝓡 4) e z v) =
      mfderiv 𝓘(ℝ,Model 4) (𝓡 4) C.chart z v at hv
  exact (hinv.inverse_apply_self _).symm.trans
    (congrArg (ASDGeometry.inclusionDerivativeInverse G (e z)) hv)

/-- The parameter Gram is exactly the original cone Gram. The equality
of the physical base point is used before the original cone condition. -/
theorem actualNormalComplementChart_gram (nu : ℕ)
    (D : ASDGeometry.MetricData G) (hD : ASDGeometry.ConeNormalForm G nu D)
    (q₀ : ASDGeometry.Complement G) (s : Completion.Surface d) (z : Model 4)
    (hz : z ∈ (actualNormalComplementChart G (D.normalCharts s) q₀).source) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    actualParameterGram G D.metric (actualNormalComplementChart G (D.normalCharts s) q₀) z =
      actualConeGram nu (D.surfaceMetrics s) (D.normalConnections s) z := by
  letI := G.ambientCharts; letI := G.ambientManifold
  have hz' := (mem_actualNormalComplementChart_source G (D.normalCharts s) q₀ z).mp hz
  ext i j
  change D.metric.tensor _ (actualParameterTangent G _ z _) (actualParameterTangent G _ z _) = _
  simp only [actualParameterTangent,
    actualNormalComplementChart_mfderiv G (D.normalCharts s) q₀ z hz,
    ContinuousLinearMap.comp_apply]
  have hp := actualNormalComplementChart_point G (D.normalCharts s) q₀ z hz'.1 hz'.2
  rw [hp]
  exact hD.2.2 s z hz'.1 hz'.2 _ _

#print axioms actualNormalComplementChart_mfderiv
#print axioms actualNormalComplementChart_gram

end KnotHolonomy.ContractRevision20261020.NativeNormalComplementChart
