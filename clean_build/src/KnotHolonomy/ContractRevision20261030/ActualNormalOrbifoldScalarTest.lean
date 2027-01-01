import KnotHolonomy.ContractRevision20261029.ActualNormalPhysicalTests
import KnotHolonomy.ContractRevision20261029.NativeNormalOffAxisTest
import KnotHolonomy.ContractRevision20261021.OrbifoldScalarPartition
import KnotHolonomy.ContractRevision20261020.NativeNormalCoverScalarGradient

/-! The canonical lift of an actual ambient orbifold scalar is a smooth
compact full-cover test, including the original axis.  The scalar is the
one constructed by the existing ambient orbifold partition. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Bundle Manifold MeasureTheory
open scoped Topology Manifold ContDiff BigOperators

namespace KnotHolonomy.ContractRevision20261030.ActualNormalOrbifoldScalarTest
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDGeometry ASDAdjoint
open KnotHolonomy.ContractRevision20261020.NativeNormalCoverSections
open KnotHolonomy.ContractRevision20261020.NativeNormalCoverScalarGradient
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ContractRevision20261020.PositiveWeightSupply
open KnotHolonomy.ContractRevision20261021.OrbifoldScalarPartition
open KnotHolonomy.ContractRevision20261029.ActualNormalPhysicalTests
open KnotHolonomy.ContractRevision20261029.NativeNormalOffAxisTest
open KnotHolonomy.ContractRevision20261029.SmoothPartialChartTest

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega) (s : Completion.Surface disk)

def actualNormalOrbifoldScalarTest (f : Completion.Ambient disk → ℝ) : Model 4 → ℝ :=
  normalAmbientScalarTest S.completion (S.atlas.charts s).chart f ∘
    normalUniformizingCoordinates nu

theorem actualNormalOrbifoldScalarTest_eq (f : Completion.Ambient disk → ℝ)
    (z : Model 4)
    (hz : z ∈ uniformizingSource S.completion nu (S.atlas.charts s).chart) :
    actualNormalOrbifoldScalarTest S s f z =
      f (uniformizingMap S.completion nu (S.atlas.charts s).chart z) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  exact partialChartTest_eq (S.atlas.charts s).chart.chart f
    (normalUniformizingCoordinates nu z) hz

theorem actualNormalOrbifoldScalarTest_offAxis_eq (f : Completion.Ambient disk → ℝ)
    (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart) :
    actualNormalOrbifoldScalarTest S s f z.val =
      f (coverPoint nu (S.atlas.charts s).chart z).val :=
  actualNormalOrbifoldScalarTest_eq S s f z.val z.property.1

theorem actualNormalOrbifoldScalarTest_properties (f : Completion.Ambient disk → ℝ)
    (hf : AmbientOrbifoldSmooth S.bundle S.atlas f)
    (hc : HasCompactSupport f) (hs : tsupport f ⊆ (S.atlas.charts s).chart.chart.target) :
    ContDiff ℝ ∞ (actualNormalOrbifoldScalarTest S s f) ∧
      HasCompactSupport (actualNormalOrbifoldScalarTest S s f) ∧
      tsupport (actualNormalOrbifoldScalarTest S s f) ⊆
        uniformizingSource S.completion nu (S.atlas.charts s).chart := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  obtain ⟨_, hcompact, hsource⟩ :=
    normalAmbientScalarTest_properties S.completion (S.atlas.charts s).chart f hf.1 hc hs
  have hsub : tsupport (actualNormalOrbifoldScalarTest S s f) ⊆
      uniformizingSource S.completion nu (S.atlas.charts s).chart :=
    (normalTestPullback_tsupport_subset nu _).trans (preimage_mono hsource)
  refine ⟨?_, normalTestPullback_hasCompactSupport nu _ hcompact, hsub⟩
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz : z ∈ uniformizingSource S.completion nu (S.atlas.charts s).chart
  · have he : actualNormalOrbifoldScalarTest S s f =ᶠ[𝓝 z]
        fun y => f (uniformizingMap S.completion nu (S.atlas.charts s).chart y) := by
      filter_upwards [(S.atlas.charts s).uniformizing_open.mem_nhds hz] with y hy
      exact actualNormalOrbifoldScalarTest_eq S s f y hy
    exact ((hf.2 s).contDiffAt ((S.atlas.charts s).uniformizing_open.mem_nhds hz)).congr_of_eventuallyEq he
  · have hn : z ∉ tsupport (actualNormalOrbifoldScalarTest S s f) := fun ht => hz (hsub ht)
    exact contDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.mp hn)

theorem actualNormalOrbifoldScalarTest_fderiv (f : Completion.Ambient disk → ℝ)
    (hf : AmbientOrbifoldSmooth S.bundle S.atlas f)
    (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart) (v : Model 4) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    fderiv ℝ (actualNormalOrbifoldScalarTest S s f) z.val v =
      mvfderiv (𝓡 4) (fun q : Complement S.completion => f q.val)
        (coverPoint nu (S.atlas.charts s).chart z)
        (coverTangent nu (S.atlas.charts s).chart z v) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  exact actualCover_scalarExtension_fderiv S.bundle (S.atlas.charts s)
    (fun q : Complement S.completion => f q.val) (actualNormalOrbifoldScalarTest S s f)
    (actualNormalOrbifoldScalarTest_offAxis_eq S s f) z v
    ((hf.1.comp (actualComplement_inclusion_contMDiff S.completion)).contMDiffAt.mdifferentiableAt (by simp))

#print axioms actualNormalOrbifoldScalarTest_properties
#print axioms actualNormalOrbifoldScalarTest_fderiv
end KnotHolonomy.ContractRevision20261030.ActualNormalOrbifoldScalarTest
end
