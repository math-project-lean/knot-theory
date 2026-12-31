import KnotHolonomy.Dots.Development.FixedConeBridge.ArclengthFullGraphApproximation
import KnotHolonomy.Dots.Development.SingularAnalysis.RegularSourceCutoffGraphLimit
import KnotHolonomy.Dots.Development.SingularAnalysis.RegularSourceCutoffTest
import Mathlib.Topology.Sequences

/-! Actual graph approximation through the removed source axis.  The supplied
logarithmic cutoff theorem is used only on genuine smooth compact functions.
Closedness of the closure then combines those limits with the proved H1 graph
density; it never asserts that an arbitrary H1 function is bounded. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option maxHeartbeats 150000
open Set Function Filter Topology Manifold MeasureTheory Bundle
open scoped Manifold ContDiff InnerProductSpace SchwartzMap
namespace KnotHolonomy.Dots.Development.FixedConeBridge
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Family.KnotTubeMap
open SingularAnalysis SingularAnalysis.FixedCone SU2OneForm SpatialHessian
open KnotHolonomy.Dots.Development.EuclideanDirac
open SphereIntegration ReferenceConnection
attribute [local instance] tubeLongitudeBorel tubeLongitudeBorelSpace
attribute [local instance] nativeTubeSourceBorel nativeTubeSourceBorelSpace

section SourceGraph
variable (K : Representative) {R : ℝ} (hR : R ≤ innerRadius K)
variable (beta : (s : Circle) → TangentSpace (𝓡 1) s →L[ℝ] ℝ)
variable (hbeta : ContMDiff (𝓡 1).tangent 𝓘(ℝ,ℝ) ∞
  (fun z : TangentBundle (𝓡 1) Circle => beta z.proj z.2))

/-- The two genuine quotient classes of a whole-source compact smooth graph. -/
def regularSmoothSourceGraphPoint (F : Source → RealForm)
    (hF : ContMDiff sourceModel 𝓘(ℝ,RealForm) ∞ F) (hc : HasCompactSupport F) :
    WholeRegularSourceL2 K R × WholeRegularSourceL2 K R :=
  ((regularWholeSourceCompactTest_memLp K hR F hF hc).toLp F,
    (regularSourceRows_memLp K hR beta hbeta F hF hc).toLp (regularSourceRows K beta F))

/-- Actual value and full output after the supplied positive-width axis cutoff. -/
def regularAxisGraphPoint (F : Source → RealForm)
    (hF : ContMDiff sourceModel 𝓘(ℝ,RealForm) ∞ F) (hc : HasCompactSupport F) (k : ℕ) :
    WholeRegularSourceL2 K R × WholeRegularSourceL2 K R :=
  (regularSourceCutoffToL2 K R (regularSourceCutoffWidth_pos k) F
      (regularWholeSourceCompactTest_memLp K hR F hF hc),
    regularSourceCutoffOutputToL2 K hR (regularSourceCutoffWidth_pos k) beta hbeta F hF hc)

/-- This set contains only literal cutoff graph pairs of actual smooth compact
functions whose support is inside the chosen radius. It is not an assumed domain. -/
def regularAxisGraphSet : Set (WholeRegularSourceL2 K R × WholeRegularSourceL2 K R) :=
  {w | ∃ (F : Source → RealForm) (hF : ContMDiff sourceModel 𝓘(ℝ,RealForm) ∞ F)
      (hc : HasCompactSupport F),
      tsupport F ⊆ {x : Source | ‖x.2‖ < R} ∧
      ∃ k : ℕ, w = regularAxisGraphPoint K hR beta hbeta F hF hc k}

/-- Each genuine smooth graph pair is in the closure of the actual cutoff pairs. -/
theorem regularSmoothSourceGraphPoint_mem_axis_closure (F : Source → RealForm)
    (hF : ContMDiff sourceModel 𝓘(ℝ,RealForm) ∞ F) (hc : HasCompactSupport F)
    (hs : tsupport F ⊆ {x : Source | ‖x.2‖ < R}) :
    regularSmoothSourceGraphPoint K hR beta hbeta F hF hc ∈
      closure (regularAxisGraphSet K hR beta hbeta) := by
  have ht : Tendsto (fun k => regularAxisGraphPoint K hR beta hbeta F hF hc k)
      atTop (𝓝 (regularSmoothSourceGraphPoint K hR beta hbeta F hF hc)) :=
    regularSourceCutoff_graph_tendsto K hR beta hbeta F hF hc
  exact mem_closure_of_tendsto ht (Eventually.of_forall
    (fun k => ⟨F, hF, hc, hs, k, rfl⟩))

/-- Combining two proved limits uses closedness of a closure. No uniform bound
on the smooth approximants, or boundedness of their H1 limit, is assumed. -/
theorem regular_axis_closure_of_smooth_graph_tendsto
    (F : ℕ → Source → RealForm)
    (hF : ∀ j, ContMDiff sourceModel 𝓘(ℝ,RealForm) ∞ (F j))
    (hc : ∀ j, HasCompactSupport (F j))
    (hs : ∀ j, tsupport (F j) ⊆ {x : Source | ‖x.2‖ < R})
    (U G : WholeRegularSourceL2 K R)
    (ht : Tendsto (fun j => regularSmoothSourceGraphPoint K hR beta hbeta (F j) (hF j) (hc j))
      atTop (𝓝 (U,G))) :
    (U,G) ∈ closure (regularAxisGraphSet K hR beta hbeta) := by
  exact isClosed_closure.mem_of_tendsto ht (Eventually.of_forall
    (fun j => regularSmoothSourceGraphPoint_mem_axis_closure K hR beta hbeta
      (F j) (hF j) (hc j) (hs j)))

/-- A single genuine cutoff graph sequence is recovered from that actual
closure in the original product L2 norm. Its smooth functions and widths are
chosen together; no assertion H1 implies L-infinity is used. -/
theorem exists_regular_axis_graph_sequence (U G : WholeRegularSourceL2 K R)
    (hm : (U,G) ∈ closure (regularAxisGraphSet K hR beta hbeta)) :
    ∃ (F : ℕ → Source → RealForm)
      (hF : ∀ j, ContMDiff sourceModel 𝓘(ℝ,RealForm) ∞ (F j))
      (hc : ∀ j, HasCompactSupport (F j)),
      (∀ j, tsupport (F j) ⊆ {x : Source | ‖x.2‖ < R}) ∧
      ∃ k : ℕ → ℕ,
        Tendsto (fun j => regularAxisGraphPoint K hR beta hbeta (F j) (hF j) (hc j) (k j))
          atTop (𝓝 (U,G)) := by
  obtain ⟨w, hw, ht⟩ := mem_closure_iff_seq_limit.mp hm
  change ∀ j, ∃ (F : Source → RealForm)
    (hF : ContMDiff sourceModel 𝓘(ℝ,RealForm) ∞ F) (hc : HasCompactSupport F),
    tsupport F ⊆ {x : Source | ‖x.2‖ < R} ∧
    ∃ k : ℕ, w j = regularAxisGraphPoint K hR beta hbeta F hF hc k at hw
  choose F hF hc hs k hk using hw
  exact ⟨F,hF,hc,hs,k,ht.congr' (Eventually.of_forall hk)⟩

include hR in
/-- Every point used above is supplied by a genuinely smooth compact test on
the punctured source, with its exact smaller-radius support. -/
theorem regularAxisGraphPoint_test_properties (F : Source → RealForm)
    (hF : ContMDiff sourceModel 𝓘(ℝ,RealForm) ∞ F) (hc : HasCompactSupport F)
    (hs : tsupport F ⊆ {x : Source | ‖x.2‖ < R}) (k : ℕ) :
    ContMDiff sourceModel 𝓘(ℝ,RealForm) ∞ (regularCutoffTest K (regularSourceCutoffWidth k) F) ∧
    HasCompactSupport (regularCutoffTest K (regularSourceCutoffWidth k) F) ∧
    tsupport (regularCutoffTest K (regularSourceCutoffWidth k) F) ⊆
      {x : nativeTubeSourceOpen K | ‖x.1.2‖ < R} :=
  ⟨regularCutoffTest_contMDiff K (regularSourceCutoffWidth_pos k) F hF,
    regularCutoffTest_hasCompactSupport K (regularSourceCutoffWidth_pos k) hR F hc hs,
    regularCutoffTest_tsupport_radius K (regularSourceCutoffWidth k) F hs⟩

end SourceGraph

/-- Actual local H1 density, actual inverse chart transport, the full smooth
longitude term and actual axis cutoffs are combined in one source-graph result.
Deck averaging and native descent are still separate subsequent operations. -/
theorem arclength_H1_mem_axis_graph_closure (K : Representative) (c : Circle) {R : ℝ}
    (hR : R ≤ innerRadius K)
    (beta : (s : Circle) → TangentSpace (𝓡 1) s →L[ℝ] ℝ)
    (hbeta : ContMDiff (𝓡 1).tangent 𝓘(ℝ,ℝ) ∞
      (fun z : TangentBundle (𝓡 1) Circle => beta z.proj z.2))
    (chi : 𝓢(Spatial, ℂ)) (hchi : HasCompactSupport (chi : Spatial → ℂ))
    (hs : tsupport chi ⊆ tubeArclengthSpatialRegion K c R) (v : SpatialH1) :
    let U := regularArclengthExtensionL2 K c R
      (spatialRealRecoveryL2 (schwartzL2Product chi (EuclideanDerivatives.value v)))
    let G := regularArclengthExtensionL2 K c R
      (spatialRealRecoveryL2 (schwartzL2Product chi (spatialH1Operator v) +
        cutoffCommutator chi (EuclideanDerivatives.value v)))
    (U, G + smoothLongitudeMultiplier K R beta hbeta U) ∈
      closure (regularAxisGraphSet K hR beta hbeta) := by
  have ht : tsupport chi ⊆ (tubeArclengthSpatialChart K c).target := by
    intro x hx
    rw [tubeArclengthSpatialChart_target]
    exact (hs hx).1
  obtain ⟨f,hc,hft,hfs,hfg⟩ :=
    exists_arclength_full_compact_graph_sequence K c hR beta hbeta chi hchi ht v
  let F : ℕ → Source → RealForm := fun j => regularArclengthTest K c (f j)
  let hF : ∀ j, ContMDiff sourceModel 𝓘(ℝ,RealForm) ∞ (F j) := fun j =>
    regularArclengthTest_contMDiff K c (f j) (f j).smooth' (hc j) (hft j)
  let hFc : ∀ j, HasCompactSupport (F j) := fun j =>
    regularArclengthTest_hasCompactSupport K c (f j) (hc j) (hft j)
  have hFs : ∀ j, tsupport (F j) ⊆ {x : Source | ‖x.2‖ < R} := fun j =>
    regularArclengthTest_tsupport_radius K c R (f j) (hc j) ((hfs j).trans hs)
  exact regular_axis_closure_of_smooth_graph_tendsto K hR beta hbeta F hF hFc hFs _ _ hfg

end KnotHolonomy.Dots.Development.FixedConeBridge
