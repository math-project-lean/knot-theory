import KnotHolonomy.ContractRevision20261020.NativeChartMeasureTransfer
import KnotHolonomy.ContractRevision20261020.NativeWeakDerivativeUniqueness
import Mathlib.Topology.Compactness.SigmaCompact

/-! Almost-everywhere assertions on every compact part of the ORIGINAL
common charts imply the same assertion for the original global measure.
The measure is exactly the original double restriction used by the local
Lp and curvature limits. Countable compact covers inside each common chart
and a countable subcover of the actual manifold justify both null-set
unions. No measurability assumption on the asserted predicate is needed. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold

namespace KnotHolonomy.ContractRevision20261020.NativeMetricVolume
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013

variable {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d)
  (μ : ASDGeometry.VolumeMeasure G)
local instance nativeCompactGlobalizationMeasurable :
    MeasurableSpace (ASDGeometry.Complement G) := borel (ASDGeometry.Complement G)
local instance nativeCompactGlobalizationBorel :
    BorelSpace (ASDGeometry.Complement G) := ⟨rfl⟩

section Bundle
variable (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : ASDGeometry.Complement G → Type*} [∀ x, NormedAddCommGroup (V x)]
  [∀ x, InnerProductSpace ℝ (V x)] [TopologicalSpace (TotalSpace F V)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V (𝓡 4)]

/-- The literal common chart admits a countable cover by compact subsets
contained in that same chart. This uses its actual open Euclidean domain. -/
theorem actualNativeWeakChart_isSigmaCompact (q : ASDGeometry.Complement G) :
    IsSigmaCompact (CovariantWeakSobolev.chartDomain (n := 4) F (V := V) q) := by
  letI : LocallyCompactSpace
      (CovariantWeakSobolev.chartDomain (n := 4) F (V := V) q) :=
    (NativeCovariantCalculus.nativeWeakChartDomain_isOpen
      (n := 4) F (V := V) q).locallyCompactSpace
  exact isSigmaCompact_iff_sigmaCompactSpace.mpr inferInstance

/-- Globalization for arbitrary predicates under the exact original
double restrictions. In particular no global Lp bound, metric-volume
comparison, or measurable-predicate premise is required. -/
theorem actual_ae_of_compact_nativeChart_restrict
    (P : ASDGeometry.Complement G → Prop)
    (hP : ∀ (q : ASDGeometry.Complement G) (C : Set (Model 4)), IsCompact C →
      C ⊆ CovariantWeakSobolev.chartDomain (n := 4) F (V := V) q →
        ∀ᵐ x ∂((μ.restrict (extChartAt (𝓡 4) q).source).restrict
          ((extChartAt (𝓡 4) q) ⁻¹' C)), P x) : ∀ᵐ x ∂μ, P x := by
  let U (q : ASDGeometry.Complement G) :=
    (extChartAt (𝓡 4) q).source ∩ (trivializationAt F V q).baseSet
  have hlocal (q : ASDGeometry.Complement G) : ∀ᵐ x ∂μ, x ∈ U q → P x := by
    obtain ⟨C, hC, hCcover⟩ := actualNativeWeakChart_isSigmaCompact G F (V := V) q
    have hCsub (j : ℕ) : C j ⊆
        CovariantWeakSobolev.chartDomain (n := 4) F (V := V) q := by
      intro z hz
      rw [← hCcover]
      exact Set.mem_iUnion.mpr ⟨j, hz⟩
    have hN (j : ℕ) : ∀ᵐ x ∂μ, x ∈ (extChartAt (𝓡 4) q).source →
        x ∈ (extChartAt (𝓡 4) q) ⁻¹' C j → P x :=
      ae_imp_of_ae_restrict (ae_imp_of_ae_restrict (hP q (C j) (hC j) (hCsub j)))
    have hall : ∀ᵐ x ∂μ, ∀ j : ℕ, x ∈ (extChartAt (𝓡 4) q).source →
        x ∈ (extChartAt (𝓡 4) q) ⁻¹' C j → P x := (ae_all_iff).mpr hN
    filter_upwards [hall] with x hx
    intro hxU
    have hxchart : (extChartAt (𝓡 4) q) x ∈
        CovariantWeakSobolev.chartDomain (n := 4) F (V := V) q := by
      refine ⟨(extChartAt (𝓡 4) q).map_source hxU.1, ?_⟩
      change (extChartAt (𝓡 4) q).symm ((extChartAt (𝓡 4) q) x) ∈
        (trivializationAt F V q).baseSet
      simpa only [(extChartAt (𝓡 4) q).left_inv hxU.1] using hxU.2
    have hxcover : (extChartAt (𝓡 4) q) x ∈ ⋃ j, C j := by
      rw [hCcover]
      exact hxchart
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hxcover
    exact hx j hxU.1 hj
  have hUopen (q : ASDGeometry.Complement G) : IsOpen (U q) :=
    (isOpen_extChartAt_source q).inter (trivializationAt F V q).open_baseSet
  obtain ⟨T, hTcount, hTcover⟩ := TopologicalSpace.isOpen_iUnion_countable U hUopen
  have hcover : (⋃ q, U q) = univ := by
    apply Set.eq_univ_of_forall
    intro x
    exact Set.mem_iUnion.mpr
      ⟨x, mem_extChartAt_source x, mem_baseSet_trivializationAt F V x⟩
  have hall : ∀ᵐ x ∂μ, ∀ q ∈ T, x ∈ U q → P x :=
    (ae_ball_iff hTcount).mpr (fun q _ => hlocal q)
  filter_upwards [hall] with x hx
  have hxcover : x ∈ ⋃ q ∈ T, U q := by
    rw [hTcover, hcover]
    trivial
  obtain ⟨q, hqT, hqx⟩ := Set.mem_iUnion₂.mp hxcover
  exact hx q hqT hqx

/-- The compact common-chart restrictions characterize global almost-
everywhere truth for the SAME arbitrary predicate and original measure. -/
theorem actual_ae_iff_compact_nativeChart_restrict
    (P : ASDGeometry.Complement G → Prop) :
    (∀ᵐ x ∂μ, P x) ↔
      ∀ (q : ASDGeometry.Complement G) (C : Set (Model 4)), IsCompact C →
        C ⊆ CovariantWeakSobolev.chartDomain (n := 4) F (V := V) q →
          ∀ᵐ x ∂((μ.restrict (extChartAt (𝓡 4) q).source).restrict
            ((extChartAt (𝓡 4) q) ⁻¹' C)), P x := by
  constructor
  · intro hP q C _ _
    exact ae_restrict_of_ae (ae_restrict_of_ae hP)
  · exact actual_ae_of_compact_nativeChart_restrict G μ F (V := V) P

end Bundle

universe u

/-- Specialization to the original adjoint bundle, retaining the exact
same double restriction and the original chosen bundle charts. -/
theorem actualAdjoint_ae_of_compact_nativeChart_restrict
    (E : ASDSectors.FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E)
    (P : ASDGeometry.Complement G → Prop) :
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    (∀ (q : ASDGeometry.Complement G) (C : Set (Model 4)), IsCompact C →
      C ⊆ CovariantWeakSobolev.chartDomain (n := 4) ASDAdjoint.AdjointModel
        (V := ASDAdjoint.Fiber E) q →
        ∀ᵐ x ∂((μ.restrict (extChartAt (𝓡 4) q).source).restrict
          ((extChartAt (𝓡 4) q) ⁻¹' C)), P x) → ∀ᵐ x ∂μ, P x := by
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  exact actual_ae_of_compact_nativeChart_restrict G μ ASDAdjoint.AdjointModel
    (V := ASDAdjoint.Fiber E) P

end KnotHolonomy.ContractRevision20261020.NativeMetricVolume
