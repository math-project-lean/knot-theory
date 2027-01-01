import KnotHolonomy.P002I02.OriginalNormalChartJacobian

/-! Actual transitions between the original adapted normal chart and the
original preferred complement charts. No replacement atlas is chosen. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false

open Set Function MeasureTheory Manifold
open scoped Topology ENNReal Manifold
namespace KnotHolonomy.P002I02
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
variable (S : ASDSetup.Raw.{u} d nu omega)

/-- The original open inclusion as a partial homeomorphism. The point `a`
only supplies the required nonempty subtype for its total inverse. -/
def originalInclusionPartialHomeomorph (a : ASDGeometry.Complement S.completion) :
    OpenPartialHomeomorph (ASDGeometry.Complement S.completion) (Completion.Ambient d) :=
  S.completion.complementOpen.openPartialHomeomorphSubtypeCoe ⟨a⟩

theorem originalInclusionPartialHomeomorph_apply
    (a q : ASDGeometry.Complement S.completion) :
    originalInclusionPartialHomeomorph S a q = q.val := rfl

theorem originalInclusionPartialHomeomorph_target
    (a : ASDGeometry.Complement S.completion) :
    (originalInclusionPartialHomeomorph S a).target =
      (S.completion.complementOpen : Set (Completion.Ambient d)) := by
  simp [originalInclusionPartialHomeomorph]

/-- The same adapted chart, restricted to the actual complement. -/
def originalNormalRegularChart (s : Completion.Surface d)
    (a : ASDGeometry.Complement S.completion) :
    OpenPartialHomeomorph (Model 4) (ASDGeometry.Complement S.completion) :=
  (S.metricData.normalCharts s).chart.trans (originalInclusionPartialHomeomorph S a).symm

/-- The actual preferred-normal coordinate transition. -/
def originalNormalPreferredTransition (s : Completion.Surface d)
    (a : ASDGeometry.Complement S.completion) : OpenPartialHomeomorph (Model 4) (Model 4) :=
  (originalNormalRegularChart S s a).trans (chartAt (Model 4) a)

theorem originalNormalRegularChart_source_iff (s : Completion.Surface d)
    (a : ASDGeometry.Complement S.completion) (z : Model 4) :
    z ∈ (originalNormalRegularChart S s a).source ↔
      z ∈ (S.metricData.normalCharts s).chart.source ∧ ¬ (z 2 = 0 ∧ z 3 = 0) := by
  change (z ∈ (S.metricData.normalCharts s).chart.source ∧
    (S.metricData.normalCharts s).chart z ∈ (originalInclusionPartialHomeomorph S a).target) ↔ _
  rw [originalInclusionPartialHomeomorph_target]
  constructor
  · rintro ⟨hz, hn⟩
    exact ⟨hz, fun hzero => hn (((S.metricData.normalCharts s).surface_iff z hz).mpr hzero)⟩
  · rintro ⟨hz, hn⟩
    exact ⟨hz, fun haxis => hn (((S.metricData.normalCharts s).surface_iff z hz).mp haxis)⟩

theorem originalNormalRegularChart_eq_point (s : Completion.Surface d)
    (a : ASDGeometry.Complement S.completion) (z : Model 4)
    (hz : z ∈ (S.metricData.normalCharts s).chart.source)
    (hn : ¬ (z 2 = 0 ∧ z 3 = 0)) :
    originalNormalRegularChart S s a z =
      ASDGeometry.normalChartPoint S.completion (S.metricData.normalCharts s) z hz hn := by
  apply Subtype.ext
  have htarget : (S.metricData.normalCharts s).chart z ∈
      (originalInclusionPartialHomeomorph S a).target := by
    rw [originalInclusionPartialHomeomorph_target]
    exact fun haxis => hn (((S.metricData.normalCharts s).surface_iff z hz).mp haxis)
  exact (originalInclusionPartialHomeomorph S a).right_inv htarget

theorem originalNormalPreferredTransition_apply (s : Completion.Surface d)
    (a : ASDGeometry.Complement S.completion) (z : Model 4) :
    originalNormalPreferredTransition S s a z =
      (extChartAt (𝓡 4) a) (originalNormalRegularChart S s a z) := rfl

theorem originalNormalPreferredTransition_source_iff (s : Completion.Surface d)
    (a : ASDGeometry.Complement S.completion) (z : Model 4) :
    z ∈ (originalNormalPreferredTransition S s a).source ↔
      z ∈ (originalNormalRegularChart S s a).source ∧
        originalNormalRegularChart S s a z ∈ (extChartAt (𝓡 4) a).source := by
  simp [originalNormalPreferredTransition]

theorem originalNormalPreferredTransition_point (s : Completion.Surface d)
    (a : ASDGeometry.Complement S.completion) (z : Model 4)
    (hz : z ∈ (S.metricData.normalCharts s).chart.source)
    (hn : ¬ (z 2 = 0 ∧ z 3 = 0)) :
    originalNormalPreferredTransition S s a z =
      (extChartAt (𝓡 4) a)
        (ASDGeometry.normalChartPoint S.completion (S.metricData.normalCharts s) z hz hn) := by
  rw [originalNormalPreferredTransition_apply, originalNormalRegularChart_eq_point S s a z hz hn]

/-- The ORIGINAL preferred charts cover every regular normal-coordinate point. -/
theorem originalNormalPreferredTransition_sources_cover (s : Completion.Surface d) :
    {z : Model 4 | z ∈ (S.metricData.normalCharts s).chart.source ∧ ¬ (z 2 = 0 ∧ z 3 = 0)} ⊆
      ⋃ a : ASDGeometry.Complement S.completion, (originalNormalPreferredTransition S s a).source := by
  intro z hz
  let a := ASDGeometry.normalChartPoint S.completion (S.metricData.normalCharts s) z hz.1 hz.2
  apply mem_iUnion.mpr
  refine ⟨a, (originalNormalPreferredTransition_source_iff S s a z).mpr ⟨?_, ?_⟩⟩
  · exact (originalNormalRegularChart_source_iff S s a z).mpr hz
  · rw [originalNormalRegularChart_eq_point S s a z hz.1 hz.2]
    exact mem_extChartAt_source a

#print axioms originalNormalRegularChart_eq_point
#print axioms originalNormalPreferredTransition_sources_cover
end KnotHolonomy.P002I02
