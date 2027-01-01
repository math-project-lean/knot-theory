import KnotHolonomy.ContractRevision20261030.ActualAllFiniteLocalSmoothRepresentative
import KnotHolonomy.ContractRevision20261030.ActualCanonicalH0CoverPhysical
import KnotHolonomy.ContractRevision20261021.SmoothNormalCoverTransport
import KnotHolonomy.ContractRevision20261020.NativeOriginalComplementAnchor

/-!
SOURCE_ONLY: no matching elaboration/kernel receipt exists.

The full normal representative of the SAME original H0 tensor. The local
Fourier premises are the remaining analytic outputs for a genuine smooth
forcing solution or a homogeneous kernel solution; they are not new final
contract inputs. Every finite order may use a different smaller patch.

Once the same physical tensor has its ordinary SmoothTensor representative,
the existing compact normal AE transport identifies this full smooth lift
with its physical pullback off the axis. The already proved native deck
theorem then gives the literal full-axis OrbifoldSmoothTensor condition.
No axis pointwise identity is imposed on a raw L2 representative.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter MeasureTheory
open scoped Topology ContDiff Manifold BigOperators

namespace KnotHolonomy.ContractRevision20261030.ActualH0NormalSmoothRepresentative
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ContractRevision20261020.NativeModelTensorCoefficients
open KnotHolonomy.ContractRevision20261020.NativeFixedChartTensorAssembly
open KnotHolonomy.ContractRevision20261020.NativeCanonicalNormalTensor
open KnotHolonomy.ContractRevision20261020.NativeOrbifoldTensorDeck
open KnotHolonomy.ContractRevision20261020.NativeOriginalComplementAnchor
open KnotHolonomy.ContractRevision20261021.CovariantSobolev
open KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev
open KnotHolonomy.ContractRevision20261021.ASDDomains
open KnotHolonomy.ContractRevision20261021.FaithfulCompletion
open KnotHolonomy.ContractRevision20261021.OriginalCanonicalCoverLp
open KnotHolonomy.ContractRevision20261021.OriginalCanonicalCoverWeakPartials
open KnotHolonomy.ContractRevision20261021.SmoothNormalCoverTransport
open KnotHolonomy.ContractRevision20261029.ActualCanonicalCoverLinear
open KnotHolonomy.ContractRevision20261030.ActualCanonicalH0CoverPhysical
open KnotHolonomy.ContractRevision20261030.ActualAllFiniteLocalSmoothRepresentative

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
local instance : MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)
local instance : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩

/-- One actual multilinear full-cover representative, obtained by finite
reconstruction of the smooth representatives of its own coefficients. -/
theorem actualCanonicalH0_normal_exists_smooth
    (s : Completion.Surface d) (p : ℕ) (v : OriginalTensorSobolevModule S p 0)
    (hlocal : ∀ (index : Fin p → Fin 4) (out : Fin coefficientDimension),
      ∀ x ∈ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart,
      ∀ k : ℕ, ∃ Q : Set (Model 4), IsOpen Q ∧ x ∈ Q ∧
        Q ⊆ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart ∧
        nativeLocalFourierSobolev Q
          (canonicalCoverScalarCoefficient S hS s p 0 v 0 index out) (2*(k : ℝ)+3)) :
    ∃ F : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel,
      ContDiffOn ℝ ∞ F
        (ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart) ∧
      canonicalCoverTensor S hS s p 0 v 0 =ᵐ[
        volume.restrict (ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)] F := by
  classical
  let U := ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart
  choose c hc hAE using fun index out => actualLocalFourier_allFinite_exists_smooth U
    (canonicalCoverScalarCoefficient S hS s p 0 v 0 index out) (hlocal index out)
  let F := nativeScalarChartModel AdjointModel coefficientBasis c
  have hF : ContDiffOn ℝ ∞ F U := by
    apply actualModelTensorFromCoefficients_contDiffOn U
      (fun z index => ∑ out, c index out z • coefficientBasis out)
    intro index
    exact ContDiffOn.sum (fun out _ => (hc index out).smul contDiffOn_const)
  refine ⟨F,hF,?_⟩
  have hall : ∀ᵐ z ∂volume.restrict U, ∀ index out,
      canonicalCoverScalarCoefficient S hS s p 0 v 0 index out z = c index out z :=
    ae_all_iff.mpr (fun index => ae_all_iff.mpr (fun out => hAE index out))
  filter_upwards [hall] with z hz
  apply actualModelTensor_ext_basis
  intro index
  apply coefficientBasis.repr.injective
  ext out
  change canonicalCoverScalarCoefficient S hS s p 0 v 0 index out z =
    coefficientBasis.repr
      (nativeScalarChartModel AdjointModel coefficientBasis c z
        (fun j => EuclideanSpace.basisFun (Fin 4) ℝ (index j))) out
  rw [nativeScalarChartModel_coefficient]
  exact hz index out

/-- The AE identification is upgraded only on the open off-axis domain,
where BOTH representatives are continuous. The actual deck law then
extends to the full normal domain by the existing native theorem. -/
theorem actualCanonicalH0_normal_smooth_implies_orbifold
    (p : ℕ) (v : OriginalTensorSobolevModule S p 0)
    (T : CovariantTensor S.bundle p)
    (hT : letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
      letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle
      letI := S.adjoint.smoothBundle; SmoothTensor AdjointModel T)
    (hphysical : PhysicalRealization S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint p 0 (fun _ => 1) v T)
    (hlocal : ∀ (s : Completion.Surface d) (index : Fin p → Fin 4)
      (out : Fin coefficientDimension),
      ∀ x ∈ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart,
      ∀ k : ℕ, ∃ Q : Set (Model 4), IsOpen Q ∧ x ∈ Q ∧
        Q ⊆ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart ∧
        nativeLocalFourierSobolev Q
          (canonicalCoverScalarCoefficient S hS s p 0 v 0 index out) (2*(k : ℝ)+3)) :
    OrbifoldSmoothTensor S.bundle S.atlas p T := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  intro s
  obtain ⟨F,hF,hAE⟩ := actualCanonicalH0_normal_exists_smooth S hS s p v (hlocal s)
  apply actualOrbifoldSmoothTensorInChart_of_smooth_pullback S.bundle (S.atlas.charts s) T F hF
  intro z a
  let O := OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart
  have hO : IsOpen O := (S.atlas.charts s).offAxis_open
  obtain ⟨P,hP,hzP,hPO⟩ := exists_compact_between isCompact_singleton hO
    (singleton_subset_iff.mpr z.property)
  have hzInt : z.val ∈ interior P := hzP (mem_singleton z.val)
  have hPU : P ⊆ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart :=
    fun x hx => (hPO hx).1
  have hsame : F =ᵐ[volume.restrict P] nativeNormalTensorPullback S s T := by
    have hAE_P : canonicalCoverTensor S hS s p 0 v 0 =ᵐ[volume.restrict P] F :=
      ae_restrict_of_ae_restrict_of_subset hPU hAE
    have hphysical_P := actualCanonicalH0_cover_eq_physical_ae S hS
      (nativeOriginalComplementAnchor S.completion) s P hP hPU p v T hphysical
    filter_upwards [hAE_P,hphysical_P] with x hx hp
    exact hx.symm.trans hp
  have hpoint := Measure.eqOn_open_of_ae_eq
    (ae_restrict_of_ae_restrict_of_subset interior_subset hsame) isOpen_interior
    (hF.continuousOn.mono (interior_subset.trans hPU))
    ((nativeNormalTensorPullback_contDiffOn_offAxis S s T hT).continuousOn.mono
      (interior_subset.trans hPO))
  have he := congrArg (fun A => A a) (hpoint hzInt)
  exact he.trans (nativeNormalTensorPullback_offAxis S s T z a)

#print axioms actualCanonicalH0_normal_exists_smooth
#print axioms actualCanonicalH0_normal_smooth_implies_orbifold
end KnotHolonomy.ContractRevision20261030.ActualH0NormalSmoothRepresentative
end
