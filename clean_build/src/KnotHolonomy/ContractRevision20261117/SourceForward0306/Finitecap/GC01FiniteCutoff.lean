import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01ChartTaylor
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
open Set Function Topology Filter
open scoped ContDiff Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01

/-- Actual compact Euclidean cutoff, equal to the given local field near the
specified point. The field is not assumed globally smooth or supported. -/
theorem localFinite_compact_supported_extension
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [HasContDiffBump E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Set E} (hU : IsOpen U) {q : E} (hq : q ∈ U)
    {n : ℕ∞} {g : E → F} (hg : ContDiffOn ℝ (n : WithTop ℕ∞) g U) :
    ∃ v : E → F, ContDiff ℝ (n : WithTop ℕ∞) v ∧ HasCompactSupport v ∧ v =ᶠ[nhds q] g := by
  obtain ⟨r,hr,hrU⟩ := Metric.isOpen_iff.mp hU q hq
  let b : ContDiffBump q := ⟨r/4,r/2,by positivity,by linarith⟩
  have hsupport : tsupport (b : E → ℝ) ⊆ U := by
    rw [b.tsupport_eq]
    intro z hz
    apply hrU
    change dist z q < r
    have hz' : dist z q ≤ r/2 := hz
    linarith
  let v : E → F := fun z => b z • g z
  have hv : ContDiff ℝ (n : WithTop ℕ∞) v := by
    rw [contDiff_iff_contDiffAt]
    intro z
    by_cases hz : z ∈ U
    · exact (b.contDiff (n := n)).contDiffAt.smul ((hg z hz).contDiffAt (hU.mem_nhds hz))
    · have hout : z ∉ tsupport (b : E → ℝ) := fun h => hz (hsupport h)
      have hb0 : ∀ᶠ y in nhds z, b y = 0 := by
        filter_upwards [(isClosed_tsupport (b : E → ℝ)).isOpen_compl.mem_nhds hout] with y hy
        by_contra h
        exact hy (subset_closure h)
      apply (contDiff_const : ContDiff ℝ (n : WithTop ℕ∞) (fun _ : E => (0 : F))).contDiffAt.congr_of_eventuallyEq
      filter_upwards [hb0] with y hy
      change b y • g y = 0
      rw [hy,zero_smul]
  refine ⟨v,hv,b.hasCompactSupport.smul_right,?_⟩
  filter_upwards [b.eventuallyEq_one] with z hz
  change b z • g z = g z
  change b z = (1 : ℝ) at hz
  rw [hz,one_smul]

#print axioms localFinite_compact_supported_extension
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
