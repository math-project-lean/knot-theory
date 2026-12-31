import KnotHolonomy.ProofExecution20261113.MetricVolumeChartRestriction
import KnotHolonomy.FullContracts20261013.ASDSetup
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Dynamics.Ergodic.MeasurePreserving

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 500000
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofExecution20261113
open scoped _root_.Topology ContDiff Manifold ENNReal Classical

namespace KnotHolonomy.ProofExecution20261113.OriginalEveryRegularAffineReadDescendsDirectlyToTheUnmeasuredPhysicalPredicate

universe u

/-- Only the failures inside O are covered by the differentiability hypothesis.
We work with outer measure, since the predicate need not be measurable. -/
private theorem failures_inside_are_null
    (O : Set (Model 4))
    (r : Model 4 → Prop)
    (hr : ∀ᵐ z ∂volume.restrict O, r z) :
    volume {z | z ∈ O ∧ ¬ r z} = 0 := by
  have himp : ∀ᵐ z ∂volume, z ∈ O → r z :=
    ae_imp_of_ae_restrict hr
  apply measure_mono_null _ (ae_iff.mp himp)
  intro z hz
  exact fun h => hz.2 (h hz.1)

/-- A failure in the image has a failing preimage in the differentiability
domain. No inverse of α, and in particular no choice of branch, is used. -/
private theorem image_failures_are_null
    (O : Set (Model 4))
    (α : Model 4 → Model 4)
    (r : Model 4 → Prop)
    (hα : DifferentiableOn ℝ α O)
    (hr : ∀ᵐ z ∂volume.restrict O, r (α z)) :
    volume {y | y ∈ α '' O ∧ ¬ r y} = 0 := by
  let N := {z | z ∈ O ∧ ¬ r (α z)}
  have hNO : N ⊆ O := fun _ hz => hz.1
  have hN : volume N = 0 :=
    failures_inside_are_null O (fun z => r (α z)) hr
  have hαN : volume (α '' N) = 0 :=
    addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero
      (μ := volume) (hα.mono hNO) hN
  apply measure_mono_null _ hαN
  intro y hy
  obtain ⟨z, hz, he⟩ := hy.1
  refine ⟨z, ⟨hz, ?_⟩, he⟩
  rw [he]
  exact hy.2

/-- Convert the null image statement into a restricted statement before
introducing the physical density. Only the image domain is required to
be measurable in this step. -/
private theorem almost_everywhere_in_image
    (O : Set (Model 4))
    (α : Model 4 → Model 4)
    (r : Model 4 → Prop)
    (hα : DifferentiableOn ℝ α O)
    (hH : IsOpen (α '' O))
    (hr : ∀ᵐ z ∂volume.restrict O, r (α z)) :
    ∀ᵐ y ∂volume.restrict (α '' O), r y := by
  apply (ae_restrict_iff' hH.measurableSet).2
  apply ae_iff.mpr
  apply measure_mono_null _ (image_failures_are_null O α r hα hr)
  intro y hy
  have hnot : ¬ (y ∈ α '' O → r y) := hy
  constructor
  · by_contra h
    exact hnot fun hmem => (h hmem).elim
  · exact fun h => hnot fun _ => h

/-- Transfer along the forward chart. Its inverse is evaluated only on
the chart values of points at which the left inverse identity holds. -/
private theorem transfer_through_chart
    {X : Type} [MeasurableSpace X]
    (μ : Measure X)
    (W : Set X)
    (H : Set (Model 4))
    (c : X → Model 4)
    (q : Model 4 → X)
    (ρ : Model 4 → ℝ≥0∞)
    (R : X → Prop)
    (hW : MeasurableSet W)
    (hc : AEMeasurable c (μ.restrict W))
    (hleft : ∀ p ∈ W, q (c p) = p)
    (hmap : Measure.map c (μ.restrict W) = (volume.restrict H).withDensity ρ)
    (hR : ∀ᵐ y ∂volume.restrict H, R (q y)) :
    ∀ᵐ p ∂μ.restrict W, R p := by
  have hweighted : ∀ᵐ y ∂(volume.restrict H).withDensity ρ, R (q y) :=
    hR.filter_mono (withDensity_absolutelyContinuous (volume.restrict H) ρ).ae_le
  have hpushed : ∀ᵐ y ∂Measure.map c (μ.restrict W), R (q y) := by
    rw [hmap]
    exact hweighted
  have hback : ∀ᵐ p ∂μ.restrict W, R (q (c p)) :=
    ae_of_ae_map hc hpushed
  filter_upwards [ae_restrict_mem hW, hback] with p hp h
  rw [hleft p hp] at h
  exact h

/-- One physical neighborhood, with the unchanged volume measure on the
completion. The local predicate is read at the actual inverse chart. -/
private theorem physical_neighborhood
    {K : Representative} {disk : ImmersedDisk K}
    (G : Completion.Geometry disk)
    (g : ASDGeometry.Metric G)
    (μ : ASDGeometry.VolumeMeasure G)
    (hvol : ASDGeometry.MetricVolumeCondition G g μ) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    let P := ASDGeometry.Complement G
    letI : MeasurableSpace P := borel _
    ∀ (a : P) (O : Set (Model 4)) (α : Model 4 → Model 4) (R : P → Prop),
      let c := extChartAt (𝓡 4) a
      let H := α '' O
      let W := c.source ∩ c ⁻¹' H
      DifferentiableOn ℝ α O →
      IsOpen H →
      H ⊆ c.target →
      (∀ᵐ z ∂volume.restrict O, R (c.symm (α z))) →
      IsOpen W ∧ (∀ᵐ p ∂μ.restrict W, R p) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro P
  letI : MeasurableSpace P := borel _
  letI : BorelSpace P := ⟨rfl⟩
  intro a O α R c H W hα hH htarget hr
  have hW : IsOpen W :=
    (continuousOn_extChartAt (I := 𝓡 4) a).isOpen_inter_preimage
      (isOpen_extChartAt_source a) hH
  have hflat : ∀ᵐ y ∂volume.restrict H, R (c.symm y) :=
    almost_everywhere_in_image O α (fun y => R (c.symm y)) hα hH hr
  let ρ := fun y => ENNReal.ofReal (AdjointCoordinateDensity.density G g a y)
  have hmap : Measure.map c (μ.restrict W) = (volume.restrict H).withDensity ρ :=
    MetricVolumeChartRestriction.metricVolume_map_restrict_open
      g a μ hvol H hH htarget
  have hc : AEMeasurable c (μ.restrict W) :=
    (MetricVolumeChartRestriction.chart_aemeasurable_restrict_source a μ).mono_measure
      (Measure.restrict_mono (show W ⊆ c.source from inter_subset_left) le_rfl)
  have hleft : ∀ p ∈ W, c.symm (c p) = p :=
    fun _ hp => c.left_inv hp.1
  exact ⟨hW, transfer_through_chart μ W H c c.symm ρ R
    hW.measurableSet hc hleft hmap hflat⟩

/-- Select a countable subcover before combining the local exceptional
sets. The chosen neighborhoods may extend outside the set being covered. -/
private theorem covered_ae
    {X : Type} [TopologicalSpace X] [SecondCountableTopology X]
    [MeasurableSpace X]
    (μ : Measure X)
    (U : Set X)
    (R : X → Prop)
    (hlocal : ∀ p ∈ U, ∃ W : Set X,
      IsOpen W ∧ p ∈ W ∧ (∀ᵐ x ∂μ.restrict W, R x)) :
    ∀ᵐ p ∂μ.restrict U, R p := by
  have hex : ∀ p, ∃ W : Set X, p ∈ U →
      IsOpen W ∧ p ∈ W ∧ (∀ᵐ x ∂μ.restrict W, R x) := by
    intro p
    by_cases hp : p ∈ U
    · obtain ⟨W, hW⟩ := hlocal p hp
      exact ⟨W, fun _ => hW⟩
    · exact ⟨∅, fun h => (hp h).elim⟩
  choose W hW using hex
  have hnhds : ∀ p ∈ U, W p ∈ 𝓝[U] p := by
    intro p hp
    obtain ⟨ho, hm, _⟩ := hW p hp
    exact mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hm)
  obtain ⟨t, ht, hc, hcov⟩ :=
    TopologicalSpace.countable_cover_nhdsWithin (f := W) (s := U) hnhds
  apply ae_restrict_of_ae_restrict_of_subset hcov
  apply (ae_restrict_biUnion_iff W hc R).2
  intro p hp
  exact (hW p (ht hp)).2.2

/-- Pull back a physical implication along a map between restrictions.
This uses its map equality only in the direction from target to domain. -/
private theorem implication_on_domain
    {X : Type} [MeasurableSpace X]
    (μ : Measure X)
    (D T : Set X)
    (push : X → X)
    (hpush : MeasurePreserving push (μ.restrict D) (μ.restrict T))
    (U : Set X)
    (R : X → Prop)
    (h : ∀ᵐ p ∂μ, p ∈ U → R p) :
    ∀ᵐ p ∂μ, p ∈ D → push p ∈ U → R (push p) := by
  have hT : ∀ᵐ p ∂μ.restrict T, p ∈ U → R p :=
    ae_restrict_of_ae h
  have hmap : ∀ᵐ p ∂Measure.map push (μ.restrict D), p ∈ U → R p := by
    rw [hpush.map_eq]
    exact hT
  have hD : ∀ᵐ p ∂μ.restrict D, push p ∈ U → R (push p) :=
    ae_of_ae_map hpush.aemeasurable hmap
  exact ae_imp_of_ae_restrict hD

/-- Replace the extension by the original function only after the domain
membership is known. Thus neither measurability of D nor measurability of
the original function on the full space is needed. -/
private theorem read_piecewise_on_domain
    {X : Type} [MeasurableSpace X]
    (μ : Measure X)
    (U : Set X)
    (R : X → Prop)
    (h : ∀ᵐ p ∂μ, p ∈ U → R p)
    (D T : Set X)
    (f : X → X) :
    let push : X → X := by classical exact D.piecewise f id
    MeasurePreserving push (μ.restrict D) (μ.restrict T) →
    ∀ᵐ p ∂μ, p ∈ D → f p ∈ U → R (f p) := by
  intro push hpush
  have hdom := implication_on_domain μ D T push hpush U R h
  filter_upwards [hdom] with p hp
  intro hD
  have heq : push p = f p := Set.piecewise_eq_of_mem D f id hD
  rw [← heq]
  exact hp hD

/-- Local regular reads descend to the same physical predicate throughout
U. The last clause retains the actual function on its given domain for
each measure-preserving piecewise extension. -/
theorem every_regular_affine_read_descends_directly_to_the_unmeasured_physical_predicate :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
      (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    letI := G.ambientT2
    letI := G.ambientSecondCountable
    letI := G.ambientCharts
    letI := G.ambientManifold
    let P := ASDGeometry.Complement G
    letI : MeasurableSpace P := borel _
    let μ := S.measure
    S.GeometryConditions →
    ∀ (U : Set P) (R : P → Prop), IsOpen U →
      (∀ p ∈ U, ∃ (a : P) (O : Set (Model 4)) (α : Model 4 → Model 4),
        let c := extChartAt (𝓡 4) a
        IsOpen O ∧ DifferentiableOn ℝ α O ∧ IsOpen (α '' O) ∧
        α '' O ⊆ c.target ∧ p ∈ c.source ∧ c p ∈ α '' O ∧
        (∀ᵐ z ∂volume.restrict O, R (c.symm (α z)))) →
      (∀ᵐ p ∂μ.restrict U, R p) ∧
      (∀ᵐ p ∂μ, p ∈ U → R p) ∧
      ∀ (D T : Set P) (f : P → P),
        let push : P → P := by classical exact D.piecewise f id
        MeasurePreserving push (μ.restrict D) (μ.restrict T) →
        ∀ᵐ p ∂μ, p ∈ D → f p ∈ U → R (f p) := by
  intro K disk ν omega S G
  letI := G.ambientT2
  letI := G.ambientSecondCountable
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro P
  letI : MeasurableSpace P := borel _
  letI : BorelSpace P := ⟨rfl⟩
  intro μ hG U R hU hlocal
  have hnbhd : ∀ p ∈ U, ∃ W : Set P,
      IsOpen W ∧ p ∈ W ∧ (∀ᵐ x ∂μ.restrict W, R x) := by
    intro p hp
    obtain ⟨a, O, α, hread⟩ := hlocal p hp
    let c := extChartAt (𝓡 4) a
    obtain ⟨_, hα, hH, ht, hs, hi, hr⟩ := hread
    obtain ⟨ho, hae⟩ :=
      physical_neighborhood G S.metricData.metric μ hG.volume a O α R hα hH ht hr
    exact ⟨c.source ∩ c ⁻¹' (α '' O), ho, ⟨hs, hi⟩, hae⟩
  have hrestricted : ∀ᵐ p ∂μ.restrict U, R p :=
    covered_ae μ U R hnbhd
  have hphysical : ∀ᵐ p ∂μ, p ∈ U → R p :=
    (ae_restrict_iff' hU.measurableSet).1 hrestricted
  exact ⟨hrestricted, hphysical, read_piecewise_on_domain μ U R hphysical⟩

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
      (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    letI := G.ambientT2
    letI := G.ambientSecondCountable
    letI := G.ambientCharts
    letI := G.ambientManifold
    let P := ASDGeometry.Complement G
    letI : MeasurableSpace P := borel _
    let μ := S.measure
    S.GeometryConditions →
    ∀ (U : Set P) (R : P → Prop), IsOpen U →
      (∀ p ∈ U, ∃ (a : P) (O : Set (Model 4)) (α : Model 4 → Model 4),
        let c := extChartAt (𝓡 4) a
        IsOpen O ∧ DifferentiableOn ℝ α O ∧ IsOpen (α '' O) ∧
        α '' O ⊆ c.target ∧ p ∈ c.source ∧ c p ∈ α '' O ∧
        (∀ᵐ z ∂volume.restrict O, R (c.symm (α z)))) →
      (∀ᵐ p ∂μ.restrict U, R p) ∧
      (∀ᵐ p ∂μ, p ∈ U → R p) ∧
      ∀ (D T : Set P) (f : P → P),
        let push : P → P := by classical exact D.piecewise f id
        MeasurePreserving push (μ.restrict D) (μ.restrict T) →
        ∀ᵐ p ∂μ, p ∈ D → f p ∈ U → R (f p) := every_regular_affine_read_descends_directly_to_the_unmeasured_physical_predicate.{u}

end KnotHolonomy.ProofExecution20261113.OriginalEveryRegularAffineReadDescendsDirectlyToTheUnmeasuredPhysicalPredicate
