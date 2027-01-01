import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Geometry.Manifold.MFDeriv.Basic
import Mathlib.Topology.IsLocalHomeomorph
import KnotHolonomy.ContractRevision20261025.NativeActualNormalNormalizationBundle
import Mathlib.LinearAlgebra.Prod
import KnotHolonomy.ContractRevision20261025.NativeActualNormalQuotientBundle
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Geometry.Manifold.VectorBundle.Tangent
import Mathlib.Geometry.Manifold.VectorBundle.Pullback
import Mathlib.Geometry.Manifold.VectorBundle.Hom

/-! Exact prerequisite composition: boundaryless chart IFT, the same actual
normal representative, the actual closed zero-image restriction, and the
constructed diagonal tangent transport. All four frozen post-import bodies
are byte-identical below. This assembly adds no map, flow, derivative,
tubular conclusion or prescribed-end/cone agreement. Fresh whole-source and
all-owned strict gates remain mandatory. -/

/- Frozen source body 01: KnotHolonomy.ContractRevision20261025.NativeBoundarylessChartInverseFunction -/
section

/-!
The inverse function theorem in genuine boundaryless manifold charts.

The Banach inverse function theorem is applied only to the actual map
written in the preferred source and target charts. Its derivative is the
actual manifold derivative represented in those same model spaces. The
source chart is restricted to the preimage of the target chart's source
before the local inverse is transported back to the manifolds.

For a specified set S, the resulting open partial homeomorphism sources
are united to give an open W containing S on which the same map is a
local homeomorphism. No compactness or closedness of S is required.

The intended geometric source model is (real Model 2) times (real Model 2),
with its canonical product norm, and the target model is real Model 4.
Only normed MODEL spaces occur here: no norm is installed on a manifold,
its tangent spaces, or the actual normal quotient fibers. The casts used
below are exactly the chart-representation casts in HasMFDerivAt.

This supplies a conditional inverse-function step for an already given
actual map and actual invertible derivatives. It does not construct the
ambient normal map, a local addition, its zero-section derivative, a
closed zero-section image, a tubular map, or prescribed-end behavior.
-/

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open Set Function Topology
open scoped Topology ContDiff Manifold

run_cmd do
  let env ← Lean.getEnv
  for name in #[
    `KnotHolonomy.ContractRevision20261025.NativeBoundarylessChartInverseFunction.exists_openPartialHomeomorph_of_chart_IFT,
    `KnotHolonomy.ContractRevision20261025.NativeBoundarylessChartInverseFunction.exists_openPartialHomeomorph_of_hasMFDerivAt_equiv,
    `KnotHolonomy.ContractRevision20261025.NativeBoundarylessChartInverseFunction.exists_openPartialHomeomorph_of_mfderiv_isInvertible,
    `KnotHolonomy.ContractRevision20261025.NativeBoundarylessChartInverseFunction.exists_open_localHomeomorph_neighborhood,
    `KnotHolonomy.ContractRevision20261025.NativeBoundarylessChartInverseFunction.exists_open_localHomeomorph_neighborhood_within,
    `KnotHolonomy.ContractRevision20261025.NativeBoundarylessChartInverseFunction.exists_open_localHomeomorph_neighborhood_of_contMDiffOn
  ] do
    if env.contains name then
      throwError "Boundaryless chart inverse-function declaration already has an owner: {name}"

namespace KnotHolonomy.ContractRevision20261025.NativeBoundarylessChartInverseFunction

section ChartIFT

variable {E E' M M' : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [TopologicalSpace M] [TopologicalSpace M']

/-- Transport the actual model-space inverse function theorem through
two given charts. The preimage restriction is essential: it guarantees
that the target chart's inverse is used on actual values of f inside
that chart, rather than on arbitrary total-map values outside its source. -/
theorem exists_openPartialHomeomorph_of_chart_IFT
    (c : OpenPartialHomeomorph M E) (d : OpenPartialHomeomorph M' E')
    {f : M → M'} {a : M} (ha : a ∈ c.source) (hfa : f a ∈ d.source)
    (hcont : ContinuousAt f a)
    (hf : ContDiffAt ℝ ∞ (d ∘ f ∘ c.symm) (c a))
    (A : E ≃L[ℝ] E')
    (hf' : HasFDerivAt (d ∘ f ∘ c.symm) (A : E →L[ℝ] E') (c a)) :
    ∃ e : OpenPartialHomeomorph M M',
      a ∈ e.source ∧ Set.EqOn f e e.source := by
  let e := hf.toOpenPartialHomeomorph (d ∘ f ∘ c.symm) hf' (by simp)
  have hae : c a ∈ e.source := hf.mem_toOpenPartialHomeomorph_source hf' (by simp)
  have ha_preimage : a ∈ interior (f ⁻¹' d.source) :=
    mem_interior_iff_mem_nhds.mpr
      (hcont.preimage_mem_nhds (d.open_source.mem_nhds hfa))
  refine ⟨((c.restr (f ⁻¹' d.source)).trans e).trans d.symm,
    ⟨⟨⟨ha, ha_preimage⟩, hae⟩, ?_⟩, ?_⟩
  · change d (f (c.symm (c a))) ∈ d.target
    rw [c.left_inv ha]
    exact d.map_source hfa
  · intro y hy
    have hyc : y ∈ c.source := hy.1.1.1
    have hyf : f y ∈ d.source :=
      (interior_subset : interior (f ⁻¹' d.source) ⊆ f ⁻¹' d.source) hy.1.1.2
    change f y = d.symm (d (f (c.symm (c y))))
    rw [c.left_inv hyc, d.left_inv hyf]

end ChartIFT

section ManifoldIFT

variable {E E' H H' M M' : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [TopologicalSpace H] [TopologicalSpace H']
  (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ E' H')
  [I.Boundaryless] [J.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M]
  [TopologicalSpace M'] [ChartedSpace H' M']

/-- An actual continuous linear equivalence representing the manifold
derivative gives a genuine local open partial homeomorphism. Boundaryless
models turn the within-range calculus into ordinary model-space calculus. -/
theorem exists_openPartialHomeomorph_of_hasMFDerivAt_equiv
    {f : M → M'} {a : M} (hf : ContMDiffAt I J ∞ f a)
    (L : TangentSpace I a ≃L[ℝ] TangentSpace J (f a))
    (hf' : HasMFDerivAt I J f a
      (L : TangentSpace I a →L[ℝ] TangentSpace J (f a))) :
    ∃ e : OpenPartialHomeomorph M M',
      a ∈ e.source ∧ Set.EqOn f e e.source := by
  let c : OpenPartialHomeomorph M E :=
    (chartAt H a).trans I.toHomeomorph.toOpenPartialHomeomorph
  let d : OpenPartialHomeomorph M' E' :=
    (chartAt H' (f a)).trans J.toHomeomorph.toOpenPartialHomeomorph
  have hac : a ∈ c.source := ⟨mem_chart_source H a, trivial⟩
  have hafd : f a ∈ d.source := ⟨mem_chart_source H' (f a), trivial⟩
  let A : E ≃L[ℝ] E' :=
    ((tangentSpaceCastModel I a).symm.trans L).trans
      (tangentSpaceCastModel J (f a))
  have hA : (A : E →L[ℝ] E') =
      (tangentSpaceCastModel J (f a)).toContinuousLinearMap ∘L
        L.toContinuousLinearMap ∘L
        (tangentSpaceCastModel I a).symm.toContinuousLinearMap := by
    ext v
    rfl
  have hchart : ContDiffAt ℝ ∞ (d ∘ f ∘ c.symm) (c a) := by
    change ContDiffAt ℝ ∞
      (extChartAt J (f a) ∘ f ∘ (extChartAt I a).symm) (extChartAt I a a)
    simpa only [ModelWithCorners.range_eq_univ, contDiffWithinAt_univ]
      using (contMDiffAt_iff.mp hf).2
  have hchart' : HasFDerivAt (d ∘ f ∘ c.symm)
      (A : E →L[ℝ] E') (c a) := by
    rw [hA]
    change HasFDerivAt (writtenInExtChartAt I J a f)
      ((tangentSpaceCastModel J (f a)).toContinuousLinearMap ∘L
        L.toContinuousLinearMap ∘L
        (tangentSpaceCastModel I a).symm.toContinuousLinearMap)
      (extChartAt I a a)
    simpa only [ModelWithCorners.range_eq_univ, hasFDerivWithinAt_univ] using hf'.2
  exact exists_openPartialHomeomorph_of_chart_IFT c d hac hafd hf'.1 hchart A hchart'

/-- Use the actual mfderiv, without a separately supplied coordinate
derivative or compatibility hypothesis. The linear equivalence is chosen
from IsInvertible and transported only through the definition's casts. -/
theorem exists_openPartialHomeomorph_of_mfderiv_isInvertible
    {f : M → M'} {a : M} (hf : ContMDiffAt I J ∞ f a)
    (hfinv : (mfderiv I J f a).IsInvertible) :
    ∃ e : OpenPartialHomeomorph M M',
      a ∈ e.source ∧ Set.EqOn f e e.source := by
  obtain ⟨L, hL⟩ := hfinv
  have hfL : HasMFDerivAt I J f a
      (L : TangentSpace I a →L[ℝ] TangentSpace J (f a)) := by
    rw [hL]
    exact (hf.mdifferentiableAt (by simp)).hasMFDerivAt
  exact exists_openPartialHomeomorph_of_hasMFDerivAt_equiv I J hf L hfL

/-- Unite the genuinely constructed inverse-function neighborhoods of all
points of S. S may be arbitrary and noncompact; neither closedness nor
local-homeomorphism on a previously supplied neighborhood is an input. -/
theorem exists_open_localHomeomorph_neighborhood
    {f : M → M'} (S : Set M)
    (hf : ∀ a ∈ S, ContMDiffAt I J ∞ f a)
    (hfinv : ∀ a ∈ S, (mfderiv I J f a).IsInvertible) :
    ∃ W : Set M, IsOpen W ∧ S ⊆ W ∧ IsLocalHomeomorphOn f W := by
  classical
  choose e hcenter hagree using
    (fun a : S => exists_openPartialHomeomorph_of_mfderiv_isInvertible I J
      (hf a a.property) (hfinv a a.property))
  refine ⟨⋃ a : S, (e a).source, isOpen_iUnion (fun a => (e a).open_source), ?_, ?_⟩
  · intro a ha
    exact mem_iUnion.mpr ⟨⟨a, ha⟩, hcenter ⟨a, ha⟩⟩
  · apply IsLocalHomeomorphOn.mk f _
    intro x hx
    obtain ⟨a, ha⟩ := mem_iUnion.mp hx
    exact ⟨e a, ha, hagree a⟩

/-- A future actual ambient map may only have verified geometry on an
open U. The inverse-function neighborhood can remain inside that same U. -/
theorem exists_open_localHomeomorph_neighborhood_within
    {f : M → M'} (S U : Set M) (hU : IsOpen U) (hSU : S ⊆ U)
    (hf : ∀ a ∈ S, ContMDiffAt I J ∞ f a)
    (hfinv : ∀ a ∈ S, (mfderiv I J f a).IsInvertible) :
    ∃ W : Set M, IsOpen W ∧ S ⊆ W ∧ W ⊆ U ∧ IsLocalHomeomorphOn f W := by
  obtain ⟨W, hW, hSW, hlocal⟩ :=
    exists_open_localHomeomorph_neighborhood I J S hf hfinv
  exact ⟨W ∩ U, hW.inter hU, fun _ hx => ⟨hSW hx, hSU hx⟩,
    inter_subset_right, hlocal.mono inter_subset_left⟩

/-- The same statement directly from smoothness on the actual open
domain U, with invertibility required only along S. -/
theorem exists_open_localHomeomorph_neighborhood_of_contMDiffOn
    {f : M → M'} (S U : Set M) (hU : IsOpen U) (hSU : S ⊆ U)
    (hf : ContMDiffOn I J ∞ f U)
    (hfinv : ∀ a ∈ S, (mfderiv I J f a).IsInvertible) :
    ∃ W : Set M, IsOpen W ∧ S ⊆ W ∧ W ⊆ U ∧ IsLocalHomeomorphOn f W := by
  exact exists_open_localHomeomorph_neighborhood_within I J S U hU hSU
    (fun a ha => hf.contMDiffAt (hU.mem_nhds (hSU ha))) hfinv

end ManifoldIFT

end KnotHolonomy.ContractRevision20261025.NativeBoundarylessChartInverseFunction
end
end

/- Frozen source body 02: KnotHolonomy.ContractRevision20261025.NativeActualNormalRepresentativeCoordinates -/
section

/-!
Local coordinates of the SAME metric-orthogonal representative of the SAME
actual normal tangent quotient.  The chosen ambient metric is always the
existing givenAmbientBackgroundMetric G.  An arbitrary original adapted
chart is used only to express its representative in fixed Euclidean models.

The tangential coefficients are the already supplied inverse Gram solve.
Consequently the two representative columns, and their assembled CLM, are
smooth on the actual open axis domain.  Applying the actual chart Jacobian
gives a smooth expression in a fixed actual ambient chart.  The exact formula
below identifies those coordinates with the original representative, rather
than choosing an unrelated normal complement.

The actual surface derivative and that representative also give a pointwise
linear equivalence from surface tangent times actual quotient to ambient
tangent.  No norm or alternative topology is installed on any tangent or
quotient.  This does not claim that this LE is already the derivative of a
constructed ambient map.  A global ambient local addition/spray, its zero
value and vertical derivative, actual total-map smoothness, neighborhood
injectivity and prescribed-end/cone agreement remain separate obligations.

Only the existing qualified normalization bundle is a candidate dependency.
The unqualified 112/26/closed-zero successors are neither imported nor used
as authority.  This fresh source is outside the fixed Source016 cut.
-/

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open Set Function Filter Manifold
open scoped Topology ContDiff Manifold Matrix
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDGeometry ASDNormalConventions
open KnotHolonomy.ContractRevision20261025.NativeActualSurfaceCoordinateDerivative
open KnotHolonomy.ContractRevision20261025.NativeActualNormalQuotientMetric
open KnotHolonomy.ContractRevision20261025.NativeActualNormalQuotientCoordinates
open KnotHolonomy.ContractRevision20261025.NativeActualNormalGram
open KnotHolonomy.ContractRevision20261025.NativeActualNormalGramSmooth
open KnotHolonomy.ContractRevision20261025.NativeActualNormalGramNormalizer
open KnotHolonomy.ContractRevision20261025.NativeNormalCurvatureTensor

run_cmd do
  let env ← Lean.getEnv
  for name in #[
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalRepresentativeCoordinates.actualRepresentative_basis_formula,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalRepresentativeCoordinates.axisProjectionCoefficient,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalRepresentativeCoordinates.axisProjectionCoefficient_contDiffOn,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalRepresentativeCoordinates.axisRepresentativeColumn,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalRepresentativeCoordinates.axisRepresentativeColumn_contDiffOn,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalRepresentativeCoordinates.axisRepresentativeMap,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalRepresentativeCoordinates.axisRepresentativeMap_apply,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalRepresentativeCoordinates.axisRepresentativeMap_basis,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalRepresentativeCoordinates.axisRepresentativeMap_contDiffOn,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalRepresentativeCoordinates.axisRepresentativeColumn_eq_actual,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalRepresentativeCoordinates.axisRepresentativeMap_eq_actual,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalRepresentativeCoordinates.fixedAmbientRepresentativeCoordinates,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalRepresentativeCoordinates.fixedAmbientRepresentativeCoordinates_contDiffAt,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalRepresentativeCoordinates.fixedAmbientRepresentativeCoordinates_apply_actual,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalRepresentativeCoordinates.actualSurfaceNormalSum,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalRepresentativeCoordinates.actualSurfaceNormalSum_apply,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalRepresentativeCoordinates.actualSurfaceNormalSum_class,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalRepresentativeCoordinates.actualSurfaceNormalSum_bijective,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalRepresentativeCoordinates.actualSurfaceNormalEquiv,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalRepresentativeCoordinates.actualSurfaceNormalEquiv_apply,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalRepresentativeCoordinates.actualSurfaceNormalEquiv_symm_normal
  ] do
    if env.contains name then
      throwError "Actual normal representative-coordinate declaration already has an owner: {name}"

namespace KnotHolonomy.ContractRevision20261025.NativeActualNormalRepresentativeCoordinates

variable {K : Representative} {d : ImmersedDisk K}

/-- The existing representative, with its original normal class, expressed
using the same metric projection and actual tangent basis. -/
theorem actualRepresentative_basis_formula (G : Completion.Geometry d)
    (C : AdaptedNormalChart G) (p : Completion.Surface d)
    (hp : Completion.surfaceMap d p ∈ C.chart.target) (j : Fin 2) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    actualNormalQuotientRepresentative G p (chartNormalQuotientBasis G C p hp j) =
      chartNormalFrame G C p j -
        ∑ i : Fin 2,
          ((tangentBlock G C p hp)⁻¹ *ᵥ (fun k => crossBlock G C p hp k j)) i •
            (surfaceTangentBasis G C p hp i :
              TangentSpace (𝓡 4) (Completion.surfaceMap d p)) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  rw [chartNormalQuotientBasis_eq_original]
  change quotientOrthogonalRepresentative (actualAmbientMetricBilin G p)
    (actualAmbientMetricBilin_positive G p) (actualSurfaceTangentRange G p)
      ((actualSurfaceTangentRange G p).mkQ (chartNormalFrame G C p j)) = _
  rw [quotientRepresentative_mkQ]
  congr 1
  rw [projection_basis_expansion (actualAmbientMetricBilin G p)
    (actualAmbientMetricBilin_positive G p) (surfaceTangentBasis G C p hp)]
  rw [projection_coefficients (actualAmbientMetricBilin G p)
    (actualAmbientMetricBilin_positive G p) (actualAmbientMetricBilin_symmetric G p)
    (surfaceTangentBasis G C p hp)]
  rw [← tangentBlock_eq_tangentGram G C p hp, ← crossBlock_column G C p hp j]

/-- The original tangential Gram solve, with no choice of a surface preimage. -/
def axisProjectionCoefficient (G : Completion.Geometry d) (C : AdaptedNormalChart G)
    (x : Model 2) (i j : Fin 2) : ℝ :=
  ((axisTangentBlock G C x)⁻¹ *ᵥ (fun k => axisCrossBlock G C x k j)) i

theorem axisProjectionCoefficient_contDiffOn (G : Completion.Geometry d)
    (C : AdaptedNormalChart G) (i j : Fin 2) :
    ContDiffOn ℝ ∞ (fun x => axisProjectionCoefficient G C x i j)
      (actualChartAxisDomain G C) := by
  change ContDiffOn ℝ ∞ (fun x =>
    ∑ k : Fin 2, (axisTangentBlock G C x)⁻¹ i k * axisCrossBlock G C x k j)
      (actualChartAxisDomain G C)
  apply ContDiffOn.sum
  intro k _
  exact (axisTangentInverse_contDiffOn G C i k).mul
    (axisCrossBlock_contDiffOn G C k j)

/-- A fixed-model vector; the geometric representative is obtained by applying
the SAME chart differential, as proved below. -/
def axisRepresentativeColumn (G : Completion.Geometry d) (C : AdaptedNormalChart G)
    (j : Fin 2) (x : Model 2) : Model 4 :=
  EuclideanSpace.basisFun (Fin 4) ℝ ⟨j.val + 2, by omega⟩ -
    ∑ i : Fin 2, axisProjectionCoefficient G C x i j •
      EuclideanSpace.basisFun (Fin 4) ℝ ⟨i.val, by omega⟩

theorem axisRepresentativeColumn_contDiffOn (G : Completion.Geometry d)
    (C : AdaptedNormalChart G) (j : Fin 2) :
    ContDiffOn ℝ ∞ (axisRepresentativeColumn G C j) (actualChartAxisDomain G C) := by
  apply contDiffOn_const.sub
  apply ContDiffOn.sum
  intro i _
  exact (axisProjectionCoefficient_contDiffOn G C i j).smul_const
    (EuclideanSpace.basisFun (Fin 4) ℝ ⟨i.val, by omega⟩)

/-- The two smooth coordinate columns assembled into an original model CLM. -/
def axisRepresentativeMap (G : Completion.Geometry d) (C : AdaptedNormalChart G)
    (x : Model 2) : Model 2 →L[ℝ] Model 4 :=
  ∑ j : Fin 2, (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => ℝ) j).smulRight
    (axisRepresentativeColumn G C j x)

theorem axisRepresentativeMap_apply (G : Completion.Geometry d)
    (C : AdaptedNormalChart G) (x v : Model 2) :
    axisRepresentativeMap G C x v =
      ∑ j : Fin 2, v j • axisRepresentativeColumn G C j x := by
  simp only [axisRepresentativeMap, ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.smulRight_apply, PiLp.proj_apply]

theorem axisRepresentativeMap_basis (G : Completion.Geometry d)
    (C : AdaptedNormalChart G) (x : Model 2) (j : Fin 2) :
    axisRepresentativeMap G C x (EuclideanSpace.basisFun (Fin 2) ℝ j) =
      axisRepresentativeColumn G C j x := by
  rw [axisRepresentativeMap_apply]
  fin_cases j <;> simp [Fin.sum_univ_two, EuclideanSpace.basisFun_apply]

theorem axisRepresentativeMap_contDiffOn (G : Completion.Geometry d)
    (C : AdaptedNormalChart G) :
    ContDiffOn ℝ ∞ (axisRepresentativeMap G C) (actualChartAxisDomain G C) := by
  apply ContDiffOn.sum
  intro j _
  exact contDiffOn_const.smulRight (axisRepresentativeColumn_contDiffOn G C j)

/-- Exact agreement at each actual surface point, not merely an isomorphic
abstract normal space or an independently selected representative. -/
theorem axisRepresentativeColumn_eq_actual (G : Completion.Geometry d)
    (C : AdaptedNormalChart G) (x : Model 2) (p : Completion.Surface d)
    (hp : Completion.surfaceMap d p ∈ C.chart.target)
    (hc : surfaceCoordinates G C p = axisCoordinates x) (j : Fin 2) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    chartDifferentialEquiv G C p hp (axisRepresentativeColumn G C j x) =
      actualNormalQuotientRepresentative G p (chartNormalQuotientBasis G C p hp j) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  have hA := axisTangentBlock_eq_tangentBlock G C x p hp hc
  have hB := axisCrossBlock_eq_crossBlock G C x p hp hc
  rw [actualRepresentative_basis_formula]
  change chartDifferentialEquiv G C p hp
    (EuclideanSpace.basisFun (Fin 4) ℝ ⟨j.val + 2, by omega⟩ -
      ∑ i : Fin 2,
        ((axisTangentBlock G C x)⁻¹ *ᵥ (fun k => axisCrossBlock G C x k j)) i •
          EuclideanSpace.basisFun (Fin 4) ℝ ⟨i.val, by omega⟩) = _
  simp only [map_sub, map_sum, map_smul]
  rw [hA, hB]
  apply congrArg₂ (fun u v : TangentSpace (𝓡 4) (Completion.surfaceMap d p) => u - v)
  · rfl
  · apply Finset.sum_congr rfl
    intro i _
    rw [surfaceTangentBasis_coe]
    rfl

theorem axisRepresentativeMap_eq_actual (G : Completion.Geometry d)
    (C : AdaptedNormalChart G) (x : Model 2) (p : Completion.Surface d)
    (hp : Completion.surfaceMap d p ∈ C.chart.target)
    (hc : surfaceCoordinates G C p = axisCoordinates x) (v : Model 2) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    chartDifferentialEquiv G C p hp (axisRepresentativeMap G C x v) =
      actualNormalQuotientRepresentative G p (chartNormalQuotientEquiv G C p hp v) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  have h : (chartDifferentialEquiv G C p hp).toLinearMap.comp
      (axisRepresentativeMap G C x).toLinearMap =
      (actualNormalQuotientRepresentative G p).comp
        (chartNormalQuotientEquiv G C p hp).toLinearMap := by
    apply (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.ext
    intro j
    change chartDifferentialEquiv G C p hp
      (axisRepresentativeMap G C x (EuclideanSpace.basisFun (Fin 2) ℝ j)) = _
    rw [axisRepresentativeMap_basis]
    exact axisRepresentativeColumn_eq_actual G C x p hp hc j
  exact congrArg (fun L : Model 2 →ₗ[ℝ]
    TangentSpace (𝓡 4) (Completion.surfaceMap d p) => L v) h

/-- Coordinates in one FIXED actual ambient chart a; a does not vary when
this function is differentiated. -/
def fixedAmbientRepresentativeCoordinates (G : Completion.Geometry d)
    (C : AdaptedNormalChart G) (a : Completion.Ambient d) (x : Model 2) :
    Model 2 →L[ℝ] Model 4 := by
  letI := G.ambientCharts
  exact (fderiv ℝ ((extChartAt (𝓡 4) a) ∘ C.chart) (axisCoordinates x)).comp
    (axisRepresentativeMap G C x)

/-- Smoothness uses only the actual chart Jacobian and the proved inverse-Gram
coefficients.  There is no regularity assumption on a chosen surface preimage. -/
theorem fixedAmbientRepresentativeCoordinates_contDiffAt (G : Completion.Geometry d)
    (C : AdaptedNormalChart G) (x : Model 2)
    (hx : x ∈ actualChartAxisDomain G C) :
    ContDiffAt ℝ ∞
      (fixedAmbientRepresentativeCoordinates G C (C.chart (axisCoordinates x))) x := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  let a := C.chart (axisCoordinates x)
  let e := extChartAt (𝓡 4) a
  let q : Model 4 → Model 4 := e ∘ C.chart
  have hC : ContMDiffAt 𝓘(ℝ, Model 4) (𝓡 4) ∞ C.chart (axisCoordinates x) :=
    C.smooth.contMDiffAt (C.chart.open_source.mem_nhds hx)
  have hq : ContDiffAt ℝ ∞ q (axisCoordinates x) :=
    ((contMDiffAt_extChartAt (I := 𝓡 4) (x := a)).comp (axisCoordinates x) hC).contDiffAt
  have hJ : ContDiffAt ℝ ∞ (fderiv ℝ q) (axisCoordinates x) :=
    hq.fderiv_right (m := ∞) (by simp)
  have ha : ContDiffAt ℝ ∞ axisCoordinates x :=
    axisInclusion.contDiff.contDiffAt
  have hJa : ContDiffAt ℝ ∞ (fun y => fderiv ℝ q (axisCoordinates y)) x :=
    hJ.comp x ha
  have hL : ContDiffAt ℝ ∞ (axisRepresentativeMap G C) x :=
    (axisRepresentativeMap_contDiffOn G C).contDiffAt
      ((actualChartAxisDomain_isOpen G C).mem_nhds hx)
  exact hJa.clm_comp hL

/-- The fixed-chart expression is the genuine ambient-chart differential of
the original representative.  Canonical model tangent casts are explicit. -/
theorem fixedAmbientRepresentativeCoordinates_apply_actual (G : Completion.Geometry d)
    (C : AdaptedNormalChart G) (p : Completion.Surface d)
    (hp : Completion.surfaceMap d p ∈ C.chart.target) (v : Model 2) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    fixedAmbientRepresentativeCoordinates G C (Completion.surfaceMap d p)
        (baseCoordinates (surfaceCoordinates G C p)) v =
      NormedSpace.fromTangentSpace (𝕜 := ℝ)
        (extChartAt (𝓡 4) (Completion.surfaceMap d p) (Completion.surfaceMap d p))
        (mfderiv (𝓡 4) 𝓘(ℝ, Model 4)
          (extChartAt (𝓡 4) (Completion.surfaceMap d p)) (Completion.surfaceMap d p)
          (actualNormalQuotientRepresentative G p (chartNormalQuotientEquiv G C p hp v))) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  let z := surfaceCoordinates G C p
  let x := baseCoordinates z
  let e := extChartAt (𝓡 4) (Completion.surfaceMap d p)
  have hz : axisCoordinates x = z := surfaceCoordinates_axis_base G C p hp
  have hpoint : C.chart z = Completion.surfaceMap d p := C.chart.right_inv hp
  have hC : MDifferentiableAt 𝓘(ℝ, Model 4) (𝓡 4) C.chart z :=
    (C.smooth.contMDiffAt (C.chart.open_source.mem_nhds (C.chart.map_target hp))).mdifferentiableAt
      (by simp)
  have hE : MDifferentiableAt (𝓡 4) 𝓘(ℝ, Model 4) e (C.chart z) := by
    rw [hpoint]
    exact (contMDiffAt_extChartAt (I := 𝓡 4) (n := ∞)
      (x := Completion.surfaceMap d p)).mdifferentiableAt (by simp)
  have hJ : fderiv ℝ (e ∘ C.chart) z =
      (mfderiv (𝓡 4) 𝓘(ℝ, Model 4) e (C.chart z)).comp
        (mfderiv 𝓘(ℝ, Model 4) (𝓡 4) C.chart z) := by
    calc
      fderiv ℝ (e ∘ C.chart) z =
          mfderiv 𝓘(ℝ, Model 4) 𝓘(ℝ, Model 4) (e ∘ C.chart) z := by
        apply ContinuousLinearMap.ext
        intro u
        rw [mfderiv_eq_fderiv]
        rfl
      _ = _ := mfderiv_comp z hE hC
  have hrep := axisRepresentativeMap_eq_actual G C x p hp hz.symm v
  change fderiv ℝ (e ∘ C.chart) (axisCoordinates x) (axisRepresentativeMap G C x v) =
    mfderiv (𝓡 4) 𝓘(ℝ, Model 4) e (Completion.surfaceMap d p)
      (actualNormalQuotientRepresentative G p (chartNormalQuotientEquiv G C p hp v))
  rw [← hrep, chartDifferentialEquiv_apply, hz, hJ]
  change mfderiv (𝓡 4) 𝓘(ℝ, Model 4) e (C.chart z)
      (mfderiv 𝓘(ℝ, Model 4) (𝓡 4) C.chart z (axisRepresentativeMap G C x v)) =
    mfderiv (𝓡 4) 𝓘(ℝ, Model 4) e (Completion.surfaceMap d p)
      (mfderiv 𝓘(ℝ, Model 4) (𝓡 4) C.chart z (axisRepresentativeMap G C x v))
  rw [hpoint]

/-- The actual algebraic candidate for the derivative of a future normal
ambient map at the zero section. No such map is postulated here. -/
def actualSurfaceNormalSum (G : Completion.Geometry d) (p : Completion.Surface d) :
    letI := G.ambientCharts
    letI := G.surfaceCharts
    TangentSpace (𝓡 2) p × ActualNormalQuotient G p →ₗ[ℝ]
      TangentSpace (𝓡 4) (Completion.surfaceMap d p) := by
  letI := G.ambientCharts
  letI := G.surfaceCharts
  exact (mfderiv (𝓡 2) (𝓡 4) (Completion.surfaceMap d) p).toLinearMap.coprod
    (actualNormalQuotientRepresentative G p)

theorem actualSurfaceNormalSum_apply (G : Completion.Geometry d) (p : Completion.Surface d) :
    letI := G.ambientCharts
    letI := G.surfaceCharts
    ∀ w : TangentSpace (𝓡 2) p × ActualNormalQuotient G p,
      actualSurfaceNormalSum G p w =
        mfderiv (𝓡 2) (𝓡 4) (Completion.surfaceMap d) p w.1 +
          actualNormalQuotientRepresentative G p w.2 := by
  letI := G.ambientCharts
  letI := G.surfaceCharts
  intro w
  rfl

theorem actualSurfaceNormalSum_class (G : Completion.Geometry d) (p : Completion.Surface d) :
    letI := G.ambientCharts
    letI := G.surfaceCharts
    ∀ w : TangentSpace (𝓡 2) p × ActualNormalQuotient G p,
      (actualSurfaceTangentRange G p).mkQ (actualSurfaceNormalSum G p w) = w.2 := by
  letI := G.ambientCharts
  letI := G.surfaceCharts
  intro w
  have hz : (actualSurfaceTangentRange G p).mkQ
      (mfderiv (𝓡 2) (𝓡 4) (Completion.surfaceMap d) p w.1) = 0 :=
    (Submodule.Quotient.mk_eq_zero (actualSurfaceTangentRange G p)).mpr ⟨w.1, rfl⟩
  rw [actualSurfaceNormalSum_apply, map_add, hz,
    actualNormalQuotientRepresentative_class, zero_add]

/-- Injectivity uses the original immersion; surjectivity uses the original
quotient class equation. Neither is a desired tube or complement assumption. -/
theorem actualSurfaceNormalSum_bijective (G : Completion.Geometry d)
    (p : Completion.Surface d) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    Bijective (actualSurfaceNormalSum G p) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  have hD : Injective (mfderiv (𝓡 2) (𝓡 4) (Completion.surfaceMap d) p) :=
    G.surfaceEmbedding.isImmersion.mfderiv_injective (by simp) p
  constructor
  · intro u v h
    have hq : u.2 = v.2 := by
      simpa only [actualSurfaceNormalSum_class] using
        congrArg (actualSurfaceTangentRange G p).mkQ h
    have ht : mfderiv (𝓡 2) (𝓡 4) (Completion.surfaceMap d) p u.1 =
        mfderiv (𝓡 2) (𝓡 4) (Completion.surfaceMap d) p v.1 := by
      rw [actualSurfaceNormalSum_apply, actualSurfaceNormalSum_apply, hq] at h
      exact add_right_cancel h
    exact Prod.ext (hD ht) hq
  · intro w
    have hm : w - actualNormalQuotientRepresentative G p
        ((actualSurfaceTangentRange G p).mkQ w) ∈ actualSurfaceTangentRange G p := by
      apply (Submodule.Quotient.mk_eq_zero (actualSurfaceTangentRange G p)).mp
      change (actualSurfaceTangentRange G p).mkQ
        (w - actualNormalQuotientRepresentative G p
          ((actualSurfaceTangentRange G p).mkQ w)) = 0
      rw [map_sub, actualNormalQuotientRepresentative_class, sub_self]
    rcases hm with ⟨v, hv⟩
    change mfderiv (𝓡 2) (𝓡 4) (Completion.surfaceMap d) p v =
      w - actualNormalQuotientRepresentative G p ((actualSurfaceTangentRange G p).mkQ w) at hv
    refine ⟨(v, (actualSurfaceTangentRange G p).mkQ w), ?_⟩
    rw [actualSurfaceNormalSum_apply]
    change mfderiv (𝓡 2) (𝓡 4) (Completion.surfaceMap d) p v +
      actualNormalQuotientRepresentative G p ((actualSurfaceTangentRange G p).mkQ w) = w
    rw [hv]
    exact sub_add_cancel _ _

/-- A pointwise LE on the ORIGINAL carriers. Continuous/smooth total-space
transport, and identification with an actual future derivative, are distinct. -/
def actualSurfaceNormalEquiv (G : Completion.Geometry d) (p : Completion.Surface d) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    (TangentSpace (𝓡 2) p × ActualNormalQuotient G p) ≃ₗ[ℝ]
      TangentSpace (𝓡 4) (Completion.surfaceMap d p) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  exact LinearEquiv.ofBijective (actualSurfaceNormalSum G p)
    (actualSurfaceNormalSum_bijective G p)

theorem actualSurfaceNormalEquiv_apply (G : Completion.Geometry d) (p : Completion.Surface d) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    ∀ w : TangentSpace (𝓡 2) p × ActualNormalQuotient G p,
      actualSurfaceNormalEquiv G p w =
        mfderiv (𝓡 2) (𝓡 4) (Completion.surfaceMap d) p w.1 +
          actualNormalQuotientRepresentative G p w.2 := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  intro w
  rfl

theorem actualSurfaceNormalEquiv_symm_normal (G : Completion.Geometry d)
    (p : Completion.Surface d) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    ∀ w : TangentSpace (𝓡 4) (Completion.surfaceMap d p),
      ((actualSurfaceNormalEquiv G p).symm w).2 =
        (actualSurfaceTangentRange G p).mkQ w := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  intro w
  have h := actualSurfaceNormalSum_class G p ((actualSurfaceNormalEquiv G p).symm w)
  change (actualSurfaceTangentRange G p).mkQ
      (actualSurfaceNormalEquiv G p ((actualSurfaceNormalEquiv G p).symm w)) =
    ((actualSurfaceNormalEquiv G p).symm w).2 at h
  rw [LinearEquiv.apply_symm_apply] at h
  exact h.symm

end KnotHolonomy.ContractRevision20261025.NativeActualNormalRepresentativeCoordinates

end
end

/- Frozen source body 03: KnotHolonomy.ContractRevision20261025.NativeActualNormalClosedZeroSection -/
section

/-!
The actual zero-section image of the original normal quotient bundle.

The zero section identifies the same completed surface with its actual image
in the constructed quotient total-space topology. Composing that inverse
homeomorphism with the original surfaceMap gives a closed embedding into the
original ambient space, by exactly G.surfaceEmbedding and G.surfaceClosed.

A future map out of the actual total space has this same closed-embedding
restriction if it has the original zero-section values. That last statement
does not construct the future map, prove any local invertibility away from
the zero section, or assert a tube, end comparison, or cone tensor identity.
No closedness of the zero image in the source space is assumed or required.
The imported original-quotient bundle is an unqualified research dependency;
this successor remains blocked until that dependency is genuinely qualified.
-/

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open Set Function Bundle Topology
open scoped Topology ContDiff Manifold
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ContractRevision20261025.NativeActualNormalQuotientMetric
open KnotHolonomy.ContractRevision20261025.NativeActualNormalQuotientBundle

run_cmd do
  let env ← Lean.getEnv
  for name in #[
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalClosedZeroSection.actualNormalZeroImage,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalClosedZeroSection.actualNormalZeroImageHomeomorph,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalClosedZeroSection.actualNormalZeroImageHomeomorph_symm_proj,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalClosedZeroSection.actualNormalZeroAmbientMap,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalClosedZeroSection.actualNormalZeroAmbientMap_eq_surfaceProjection,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalClosedZeroSection.actualNormalZeroAmbientMap_range,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalClosedZeroSection.actualNormalZeroAmbientMap_isClosedEmbedding,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalClosedZeroSection.actualNormalZeroRestriction_eq,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalClosedZeroSection.actualNormalZeroRestriction_isClosedEmbedding
  ] do
    if env.contains name then
      throwError "Actual normal closed-zero-section declaration already has an owner: {name}"

namespace KnotHolonomy.ContractRevision20261025.NativeActualNormalClosedZeroSection

variable {K : Representative} {d : ImmersedDisk K}

/-- The literal range of the original quotient bundle's zero section. -/
def actualNormalZeroImage (G : Completion.Geometry d) : Set (ActualNormalTotalSpace G) :=
  range (Bundle.zeroSection (Model 2) (ActualNormalQuotient G))

/-- Its topology is the subtype topology of exactly actualNormalTotalTopology. -/
def actualNormalZeroImageHomeomorph (G : Completion.Geometry d) :
    letI := actualNormalTotalTopology G
    Completion.Surface d ≃ₜ actualNormalZeroImage G := by
  letI := actualNormalTotalTopology G
  exact (actualNormalZeroSection_isEmbedding G).toHomeomorph

/-- The inverse is the actual base projection on that actual range. -/
theorem actualNormalZeroImageHomeomorph_symm_proj (G : Completion.Geometry d)
    (q : actualNormalZeroImage G) :
    letI := actualNormalTotalTopology G
    (actualNormalZeroImageHomeomorph G).symm q = q.val.proj := by
  letI := actualNormalTotalTopology G
  have h := congrArg (fun r : actualNormalZeroImage G => r.val.proj)
    ((actualNormalZeroImageHomeomorph G).apply_symm_apply q)
  change (actualNormalZeroImageHomeomorph G).symm q = q.val.proj at h
  exact h

/-- The original surface map, parametrized by the actual zero-section image. -/
def actualNormalZeroAmbientMap (G : Completion.Geometry d) :
    actualNormalZeroImage G → Completion.Ambient d := by
  letI := actualNormalTotalTopology G
  exact Completion.surfaceMap d ∘ (actualNormalZeroImageHomeomorph G).symm

theorem actualNormalZeroAmbientMap_eq_surfaceProjection (G : Completion.Geometry d)
    (q : actualNormalZeroImage G) :
    actualNormalZeroAmbientMap G q = Completion.surfaceMap d q.val.proj := by
  letI := actualNormalTotalTopology G
  change Completion.surfaceMap d ((actualNormalZeroImageHomeomorph G).symm q) = _
  rw [actualNormalZeroImageHomeomorph_symm_proj]

/-- Its image is exactly the original surface image in the same ambient space. -/
theorem actualNormalZeroAmbientMap_range (G : Completion.Geometry d) :
    range (actualNormalZeroAmbientMap G) = range (Completion.surfaceMap d) := by
  letI := actualNormalTotalTopology G
  ext y
  constructor
  · rintro ⟨q, rfl⟩
    exact ⟨(actualNormalZeroImageHomeomorph G).symm q, rfl⟩
  · rintro ⟨p, rfl⟩
    refine ⟨actualNormalZeroImageHomeomorph G p, ?_⟩
    change Completion.surfaceMap d
      ((actualNormalZeroImageHomeomorph G).symm (actualNormalZeroImageHomeomorph G p)) = _
    rw [Homeomorph.symm_apply_apply]

/-- Closed embedding follows from the original Geometry fields alone.
The zero image is not required to be closed in the quotient total space. -/
theorem actualNormalZeroAmbientMap_isClosedEmbedding (G : Completion.Geometry d) :
    letI := actualNormalTotalTopology G
    IsClosedEmbedding (actualNormalZeroAmbientMap G) := by
  letI := G.ambientCharts
  letI := G.surfaceCharts
  letI := actualNormalTotalTopology G
  have hi : IsClosedEmbedding (Completion.surfaceMap d) :=
    ⟨G.surfaceEmbedding.isEmbedding, G.surfaceClosed⟩
  change IsClosedEmbedding
    (Completion.surfaceMap d ∘ (actualNormalZeroImageHomeomorph G).symm)
  exact hi.comp (actualNormalZeroImageHomeomorph G).symm.isClosedEmbedding

/-- Exact restriction identification, conditional only on the future map's
literal zero-section values; no ambient map is produced by this theorem. -/
theorem actualNormalZeroRestriction_eq (G : Completion.Geometry d)
    (F : ActualNormalTotalSpace G → Completion.Ambient d)
    (hF : ∀ p : Completion.Surface d,
      F (Bundle.zeroSection (Model 2) (ActualNormalQuotient G) p) =
        Completion.surfaceMap d p) :
    (actualNormalZeroImage G).domRestrict F = actualNormalZeroAmbientMap G := by
  funext q
  change F q.val = actualNormalZeroAmbientMap G q
  rw [actualNormalZeroAmbientMap_eq_surfaceProjection]
  obtain ⟨p, hp⟩ := q.property
  rw [← hp]
  exact hF p

/-- This is the exact closed-restriction input of the noncompact shrinking
lemma, once the actual future map's zero-section values have been proved. -/
theorem actualNormalZeroRestriction_isClosedEmbedding (G : Completion.Geometry d)
    (F : ActualNormalTotalSpace G → Completion.Ambient d)
    (hF : ∀ p : Completion.Surface d,
      F (Bundle.zeroSection (Model 2) (ActualNormalQuotient G) p) =
        Completion.surfaceMap d p) :
    letI := actualNormalTotalTopology G
    IsClosedEmbedding ((actualNormalZeroImage G).domRestrict F) := by
  letI := actualNormalTotalTopology G
  rw [actualNormalZeroRestriction_eq G F hF]
  exact actualNormalZeroAmbientMap_isClosedEmbedding G

end KnotHolonomy.ContractRevision20261025.NativeActualNormalClosedZeroSection

end
end

/- Frozen source body 04: KnotHolonomy.ContractRevision20261025.NativeActualDiagonalTangentTransport -/
section

/-!
An actual smooth, parameter-linear tangent transport on the SAME completed
ambient manifold.  Its value K(p,x) is a continuous linear map T_p M -> T_x M,
and K(p,p) is the original tangent identity.  K is a smooth section of the
Hom bundle of the two ordinary tangent pullbacks over M x M.

The construction supplies K; it does not assume a local addition, a flow,
an ambient map on the normal bundle, or a tubular neighborhood.  Near (a,a)
the local section is the inverse tangent trivialization at x composed with
the SAME trivialization at p.  Off the closed diagonal it is zero.  The
diagonal singleton constraint and the off-diagonal unconstrained fibers
are convex, so the pinned smooth convex-section theorem glues those local
sections while retaining the identity at EVERY diagonal point.

For the actual ambient manifold, Hausdorffness and second countability are
the original G fields.  Finite-dimensional chart local compactness supplies
sigma compactness, including for the product.  No tangent norm, alternative
tangent topology, metric, normal complement, orientation, or end convention
is installed.  Only the canonical fixed Hom-model norm is used.  In general
K(p,x) need not be invertible away from the diagonal.  Its application as a
parameterized vector field and the time-one flow/zero-derivative argument
remain separate subsequent obligations.

This fresh research source is outside the fixed Source016 checkpoint cut.
It has no unqualified candidate dependency.
-/

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open Set Function Filter Bundle Manifold
open scoped Topology ContDiff Manifold Bundle
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism

run_cmd do
  let env ← Lean.getEnv
  for name in #[
    `KnotHolonomy.ContractRevision20261025.NativeActualDiagonalTangentTransport.firstProjection,
    `KnotHolonomy.ContractRevision20261025.NativeActualDiagonalTangentTransport.secondProjection,
    `KnotHolonomy.ContractRevision20261025.NativeActualDiagonalTangentTransport.firstTangentPullback,
    `KnotHolonomy.ContractRevision20261025.NativeActualDiagonalTangentTransport.secondTangentPullback,
    `KnotHolonomy.ContractRevision20261025.NativeActualDiagonalTangentTransport.firstTangentPullbackAddCommGroup,
    `KnotHolonomy.ContractRevision20261025.NativeActualDiagonalTangentTransport.secondTangentPullbackAddCommGroup,
    `KnotHolonomy.ContractRevision20261025.NativeActualDiagonalTangentTransport.firstTangentPullbackIsTopologicalAddGroup,
    `KnotHolonomy.ContractRevision20261025.NativeActualDiagonalTangentTransport.secondTangentPullbackIsTopologicalAddGroup,
    `KnotHolonomy.ContractRevision20261025.NativeActualDiagonalTangentTransport.firstTangentPullbackContinuousSMul,
    `KnotHolonomy.ContractRevision20261025.NativeActualDiagonalTangentTransport.secondTangentPullbackContinuousSMul,
    `KnotHolonomy.ContractRevision20261025.NativeActualDiagonalTangentTransport.TangentTransportFiber,
    `KnotHolonomy.ContractRevision20261025.NativeActualDiagonalTangentTransport.diagonalIdentity,
    `KnotHolonomy.ContractRevision20261025.NativeActualDiagonalTangentTransport.diagonalConstraint,
    `KnotHolonomy.ContractRevision20261025.NativeActualDiagonalTangentTransport.diagonalConstraint_convex,
    `KnotHolonomy.ContractRevision20261025.NativeActualDiagonalTangentTransport.pairedTrivialization,
    `KnotHolonomy.ContractRevision20261025.NativeActualDiagonalTangentTransport.pairedTrivialization_baseSet,
    `KnotHolonomy.ContractRevision20261025.NativeActualDiagonalTangentTransport.pullback_forward_apply,
    `KnotHolonomy.ContractRevision20261025.NativeActualDiagonalTangentTransport.pullback_inverse_apply,
    `KnotHolonomy.ContractRevision20261025.NativeActualDiagonalTangentTransport.localTransport,
    `KnotHolonomy.ContractRevision20261025.NativeActualDiagonalTangentTransport.localTransport_apply,
    `KnotHolonomy.ContractRevision20261025.NativeActualDiagonalTangentTransport.localTransport_contMDiffOn,
    `KnotHolonomy.ContractRevision20261025.NativeActualDiagonalTangentTransport.localTransport_diagonal,
    `KnotHolonomy.ContractRevision20261025.NativeActualDiagonalTangentTransport.localTransport_mem_constraint,
    `KnotHolonomy.ContractRevision20261025.NativeActualDiagonalTangentTransport.exists_local_constraint_section,
    `KnotHolonomy.ContractRevision20261025.NativeActualDiagonalTangentTransport.exists_diagonal_tangent_transport,
    `KnotHolonomy.ContractRevision20261025.NativeActualDiagonalTangentTransport.ambientProduct_topological_requirements,
    `KnotHolonomy.ContractRevision20261025.NativeActualDiagonalTangentTransport.actualTangentTransportSection,
    `KnotHolonomy.ContractRevision20261025.NativeActualDiagonalTangentTransport.actualTangentTransport,
    `KnotHolonomy.ContractRevision20261025.NativeActualDiagonalTangentTransport.actualTangentTransport_contMDiff,
    `KnotHolonomy.ContractRevision20261025.NativeActualDiagonalTangentTransport.actualTangentTransport_diagonal,
    `KnotHolonomy.ContractRevision20261025.NativeActualDiagonalTangentTransport.actualTangentTransport_diagonal_apply,
    `KnotHolonomy.ContractRevision20261025.NativeActualDiagonalTangentTransport.actualTangentTransport_zero,
    `KnotHolonomy.ContractRevision20261025.NativeActualDiagonalTangentTransport.actualTangentTransport_smul
  ] do
    if env.contains name then
      throwError "Actual diagonal tangent-transport declaration already has an owner: {name}"

namespace KnotHolonomy.ContractRevision20261025.NativeActualDiagonalTangentTransport

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Model 4) M]
  [IsManifold (𝓡 4) ∞ M]

/-- The first actual base projection, bundled only to use the canonical
smooth pullback instances. -/
abbrev firstProjection : C^∞⟮(𝓡 4).prod (𝓡 4), M × M; 𝓡 4, M⟯ :=
  ContMDiffMap.fst

/-- The second actual base projection. -/
abbrev secondProjection : C^∞⟮(𝓡 4).prod (𝓡 4), M × M; 𝓡 4, M⟯ :=
  ContMDiffMap.snd

/-- The original tangent fiber at the first component. -/
abbrev firstTangentPullback : M × M → Type _ :=
  (firstProjection (M := M)) *ᵖ (TangentSpace (𝓡 4) : M → Type _)

/-- The original tangent fiber at the second component. -/
abbrev secondTangentPullback : M × M → Type _ :=
  (secondProjection (M := M)) *ᵖ (TangentSpace (𝓡 4) : M → Type _)

/- The pinned pullback construction registers only the fiber topology,
AddCommMonoid and Module.  Expose the missing group/continuity facts from
exactly the original tangent fiber.  All six values are canonical
inferInstanceAs aliases; no fiber norm, topology or global instance changes. -/
local instance firstTangentPullbackAddCommGroup (z : M × M) :
    AddCommGroup (firstTangentPullback z) :=
  inferInstanceAs (AddCommGroup (TangentSpace (𝓡 4) z.1))

local instance secondTangentPullbackAddCommGroup (z : M × M) :
    AddCommGroup (secondTangentPullback z) :=
  inferInstanceAs (AddCommGroup (TangentSpace (𝓡 4) z.2))

local instance firstTangentPullbackIsTopologicalAddGroup (z : M × M) :
    IsTopologicalAddGroup (firstTangentPullback z) :=
  inferInstanceAs (IsTopologicalAddGroup (TangentSpace (𝓡 4) z.1))

local instance secondTangentPullbackIsTopologicalAddGroup (z : M × M) :
    IsTopologicalAddGroup (secondTangentPullback z) :=
  inferInstanceAs (IsTopologicalAddGroup (TangentSpace (𝓡 4) z.2))

local instance firstTangentPullbackContinuousSMul (z : M × M) :
    ContinuousSMul ℝ (firstTangentPullback z) :=
  inferInstanceAs (ContinuousSMul ℝ (TangentSpace (𝓡 4) z.1))

local instance secondTangentPullbackContinuousSMul (z : M × M) :
    ContinuousSMul ℝ (secondTangentPullback z) :=
  inferInstanceAs (ContinuousSMul ℝ (TangentSpace (𝓡 4) z.2))

/-- Continuous linear maps between the two ACTUAL tangent fibers, with the
standard Hom-bundle topology and fixed model Model 4 ->L Model 4. -/
abbrev TangentTransportFiber (z : M × M) : Type _ :=
  firstTangentPullback z →L[ℝ] secondTangentPullback z

/-- Only equality of the two base points is used to transport the identity. -/
def diagonalIdentity (p x : M) (h : p = x) :
    TangentTransportFiber (M := M) (p, x) := by
  subst x
  exact ContinuousLinearMap.id ℝ (TangentSpace (𝓡 4) p)

open scoped Classical in
/-- Exactly the identity on the diagonal; no condition off the diagonal. -/
def diagonalConstraint (z : M × M) : Set (TangentTransportFiber z) :=
  if h : z.1 = z.2 then {diagonalIdentity z.1 z.2 h} else univ

theorem diagonalConstraint_convex (z : M × M) :
    Convex ℝ (diagonalConstraint z) := by
  classical
  by_cases h : z.1 = z.2
  · rw [diagonalConstraint, dif_pos h]
    exact convex_singleton _
  · rw [diagonalConstraint, dif_neg h]
    exact convex_univ

/-- Hom trivialization obtained from the SAME tangent chart at a on both
factors.  The standard Hom and pullback instances determine this value. -/
abbrev pairedTrivialization (a : M) :
    Trivialization (Model 4 →L[ℝ] Model 4)
      (π (Model 4 →L[ℝ] Model 4) (TangentTransportFiber (M := M))) :=
  trivializationAt (Model 4 →L[ℝ] Model 4) (TangentTransportFiber (M := M)) (a, a)

theorem pairedTrivialization_baseSet (a : M) :
    (pairedTrivialization a).baseSet =
      (trivializationAt (Model 4) (TangentSpace (𝓡 4) : M → Type _) a).baseSet ×ˢ
        (trivializationAt (Model 4) (TangentSpace (𝓡 4) : M → Type _) a).baseSet :=
  rfl

/-- Pullback forward coordinates are those of the original tangent
trivialization, at the literal projected point. -/
theorem pullback_forward_apply
    (e : Trivialization (Model 4) (π (Model 4) (TangentSpace (𝓡 4) : M → Type _)))
    [MemTrivializationAtlas e]
    (f : C^∞⟮(𝓡 4).prod (𝓡 4), M × M; 𝓡 4, M⟯)
    (z : M × M) (hz : f z ∈ e.baseSet) (v : TangentSpace (𝓡 4) (f z)) :
    (e.pullback f).continuousLinearMapAt ℝ z v = e.continuousLinearMapAt ℝ (f z) v := by
  rw [(e.pullback f).continuousLinearMapAt_apply_of_mem (R := ℝ) hz,
    e.continuousLinearMapAt_apply_of_mem (R := ℝ) hz]
  rfl

/-- The inverse also uses the original tangent trivialization; the only
dependent cast in the pullback is at the identical base point. -/
theorem pullback_inverse_apply
    (e : Trivialization (Model 4) (π (Model 4) (TangentSpace (𝓡 4) : M → Type _)))
    [MemTrivializationAtlas e]
    (f : C^∞⟮(𝓡 4).prod (𝓡 4), M × M; 𝓡 4, M⟯)
    (z : M × M) (hz : f z ∈ e.baseSet) (v : Model 4) :
    (e.pullback f).symmL ℝ z v = e.symmL ℝ (f z) v := by
  rw [(e.pullback f).symmL_apply hz, (e.pullback f).symm_apply hz]
  change e.symm (f z) v = e.symmL ℝ (f z) v
  exact (e.symmL_apply hz v).symm

/-- Constant identity in the paired Hom coordinates. -/
def localTransport (a : M) (z : M × M) : TangentTransportFiber z :=
  (pairedTrivialization a).symmL ℝ z (ContinuousLinearMap.id ℝ (Model 4))

/-- This local section is literally inverse_x composed with forward_p in
one and the same tangent trivialization. -/
theorem localTransport_apply (a p x : M)
    (hp : p ∈ (trivializationAt (Model 4) (TangentSpace (𝓡 4) : M → Type _) a).baseSet)
    (hx : x ∈ (trivializationAt (Model 4) (TangentSpace (𝓡 4) : M → Type _) a).baseSet)
    (v : TangentSpace (𝓡 4) p) :
    localTransport a (p, x) v =
      (trivializationAt (Model 4) (TangentSpace (𝓡 4) : M → Type _) a).symmL ℝ x
        ((trivializationAt (Model 4) (TangentSpace (𝓡 4) : M → Type _) a).continuousLinearMapAt ℝ p v) := by
  let e := trivializationAt (Model 4) (TangentSpace (𝓡 4) : M → Type _) a
  have hz : (p, x) ∈ (pairedTrivialization a).baseSet := ⟨hp, hx⟩
  change (pairedTrivialization a).symmL ℝ (p, x)
      (ContinuousLinearMap.id ℝ (Model 4)) v = _
  rw [(pairedTrivialization a).symmL_apply hz]
  change (Bundle.Pretrivialization.continuousLinearMap (RingHom.id ℝ)
    (e.pullback (firstProjection (M := M)))
    (e.pullback (secondProjection (M := M)))).symm (p, x)
      (ContinuousLinearMap.id ℝ (Model 4)) v = _
  rw [Bundle.Pretrivialization.continuousLinearMap_symm_apply'
    (RingHom.id ℝ) (e.pullback (firstProjection (M := M)))
    (e.pullback (secondProjection (M := M))) ⟨hp, hx⟩]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply]
  rw [pullback_inverse_apply e (secondProjection (M := M)) (p, x) hx,
    pullback_forward_apply e (firstProjection (M := M)) (p, x) hp]
  rfl

theorem localTransport_contMDiffOn (a : M) :
    ContMDiffOn ((𝓡 4).prod (𝓡 4))
      (((𝓡 4).prod (𝓡 4)).prod 𝓘(ℝ, Model 4 →L[ℝ] Model 4)) ∞
      (fun z : M × M => TotalSpace.mk' (E := TangentTransportFiber (M := M))
        (Model 4 →L[ℝ] Model 4) z (localTransport a z))
      (pairedTrivialization a).baseSet := by
  apply (pairedTrivialization a).contMDiffOn_section_baseSet_iff.mpr
  have hc : ContMDiffOn ((𝓡 4).prod (𝓡 4))
      𝓘(ℝ, Model 4 →L[ℝ] Model 4) ∞
      (fun _ : M × M => ContinuousLinearMap.id ℝ (Model 4))
      (pairedTrivialization a).baseSet := contMDiffOn_const
  refine hc.congr ?_
  intro z hz
  rw [← (pairedTrivialization a).continuousLinearMapAt_apply_of_mem (R := ℝ) hz]
  exact (pairedTrivialization a).continuousLinearMapAt_symmL hz
    (ContinuousLinearMap.id ℝ (Model 4))

theorem localTransport_diagonal (a p : M)
    (hp : p ∈ (trivializationAt (Model 4) (TangentSpace (𝓡 4) : M → Type _) a).baseSet) :
    localTransport a (p, p) = ContinuousLinearMap.id ℝ (TangentSpace (𝓡 4) p) := by
  ext v
  rw [localTransport_apply a p p hp hp]
  exact (trivializationAt (Model 4) (TangentSpace (𝓡 4) : M → Type _) a).symmL_continuousLinearMapAt hp v

theorem localTransport_mem_constraint (a : M) (z : M × M)
    (hz : z ∈ (pairedTrivialization a).baseSet) :
    localTransport a z ∈ diagonalConstraint z := by
  classical
  rcases z with ⟨p, x⟩
  by_cases h : p = x
  · subst x
    rw [diagonalConstraint, dif_pos rfl, mem_singleton_iff]
    change localTransport a (p, p) = ContinuousLinearMap.id ℝ (TangentSpace (𝓡 4) p)
    exact localTransport_diagonal a p hz.1
  · rw [diagonalConstraint, dif_neg h]
    exact mem_univ _

/-- Local supply at every pair: the paired chart near a diagonal point,
and zero on the open complement of the diagonal elsewhere. -/
theorem exists_local_constraint_section [T2Space M] (z : M × M) :
    ∃ U ∈ 𝓝 z, ∃ s : (y : M × M) → TangentTransportFiber y,
      ContMDiffOn ((𝓡 4).prod (𝓡 4))
        (((𝓡 4).prod (𝓡 4)).prod 𝓘(ℝ, Model 4 →L[ℝ] Model 4)) ∞
        (fun y => TotalSpace.mk' (E := TangentTransportFiber (M := M))
          (Model 4 →L[ℝ] Model 4) y (s y)) U ∧
      ∀ y ∈ U, s y ∈ diagonalConstraint y := by
  classical
  rcases z with ⟨p, x⟩
  by_cases h : p = x
  · subst x
    refine ⟨(pairedTrivialization p).baseSet,
      (pairedTrivialization p).open_baseSet.mem_nhds
        (mem_baseSet_trivializationAt (Model 4 →L[ℝ] Model 4)
          (TangentTransportFiber (M := M)) (p, p)),
      localTransport p, localTransport_contMDiffOn p, ?_⟩
    exact fun y hy => localTransport_mem_constraint p y hy
  · refine ⟨{y : M × M | y.1 ≠ y.2},
      (isOpen_ne_fun continuous_fst continuous_snd).mem_nhds h,
      fun _ => 0, ?_, ?_⟩
    · exact (Bundle.contMDiff_zeroSection ℝ (TangentTransportFiber (M := M))).contMDiffOn
    · intro y hy
      rw [diagonalConstraint, dif_neg hy]
      exact mem_univ _

/-- The global transport is CONSTRUCTED from local actual tangent charts.
There is no transport, local-addition, metric or tubular-map assumption. -/
theorem exists_diagonal_tangent_transport [T2Space M] [SecondCountableTopology M] :
    ∃ s : Cₛ^∞⟮(𝓡 4).prod (𝓡 4);
        (Model 4 →L[ℝ] Model 4), TangentTransportFiber (M := M)⟯,
      ∀ p : M, s (p, p) = ContinuousLinearMap.id ℝ (TangentSpace (𝓡 4) p) := by
  letI : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (Model 4) M
  letI : SigmaCompactSpace M := inferInstance
  letI : SigmaCompactSpace (M × M) := inferInstance
  obtain ⟨s, hs⟩ := exists_contMDiffSection_forall_mem_convex_of_local
    ((𝓡 4).prod (𝓡 4)) (n := (⊤ : ℕ∞))
    (TangentTransportFiber (M := M)) diagonalConstraint diagonalConstraint_convex
    exists_local_constraint_section
  refine ⟨s, fun p => ?_⟩
  have hp := hs (p, p)
  rw [diagonalConstraint, dif_pos rfl, mem_singleton_iff] at hp
  exact hp

variable {K : Representative} {d : ImmersedDisk K}

/-- All topological requirements used in the convex gluing theorem follow
from the SAME given geometry, including for its product. -/
theorem ambientProduct_topological_requirements (G : Completion.Geometry d) :
    letI : TopologicalSpace (Completion.Ambient d) :=
      (fun {t : TopologicalSpace (Completion.Ambient d)}
        (_ : @T2Space (Completion.Ambient d) t) => t) G.ambientT2
    T2Space (Completion.Ambient d × Completion.Ambient d) ∧
      SigmaCompactSpace (Completion.Ambient d × Completion.Ambient d) ∧
      ParacompactSpace (Completion.Ambient d × Completion.Ambient d) := by
  letI : TopologicalSpace (Completion.Ambient d) :=
    (fun {t : TopologicalSpace (Completion.Ambient d)}
      (_ : @T2Space (Completion.Ambient d) t) => t) G.ambientT2
  letI := G.ambientT2
  letI := G.ambientSecondCountable
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : LocallyCompactSpace (Completion.Ambient d) :=
    ChartedSpace.locallyCompactSpace (Model 4) (Completion.Ambient d)
  exact ⟨inferInstance, inferInstance, inferInstance⟩

/-- A chosen global smooth section of the actual tangent Hom bundle. -/
def actualTangentTransportSection (G : Completion.Geometry d) :
    letI : TopologicalSpace (Completion.Ambient d) :=
      (fun {t : TopologicalSpace (Completion.Ambient d)}
        (_ : @T2Space (Completion.Ambient d) t) => t) G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    Cₛ^∞⟮(𝓡 4).prod (𝓡 4); (Model 4 →L[ℝ] Model 4),
      TangentTransportFiber (M := Completion.Ambient d)⟯ := by
  letI : TopologicalSpace (Completion.Ambient d) :=
    (fun {t : TopologicalSpace (Completion.Ambient d)}
      (_ : @T2Space (Completion.Ambient d) t) => t) G.ambientT2
  letI := G.ambientT2
  letI := G.ambientSecondCountable
  letI := G.ambientCharts
  letI := G.ambientManifold
  exact Classical.choose (exists_diagonal_tangent_transport (M := Completion.Ambient d))

/-- K(p,x) is a continuous linear map between the original tangent fibers. -/
def actualTangentTransport (G : Completion.Geometry d) (p x : Completion.Ambient d) :
    letI := G.ambientCharts
    TangentSpace (𝓡 4) p →L[ℝ] TangentSpace (𝓡 4) x := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  exact actualTangentTransportSection G (p, x)

theorem actualTangentTransport_contMDiff (G : Completion.Geometry d) :
    letI : TopologicalSpace (Completion.Ambient d) :=
      (fun {t : TopologicalSpace (Completion.Ambient d)}
        (_ : @T2Space (Completion.Ambient d) t) => t) G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    ContMDiff ((𝓡 4).prod (𝓡 4))
      (((𝓡 4).prod (𝓡 4)).prod 𝓘(ℝ, Model 4 →L[ℝ] Model 4)) ∞
      (fun z : Completion.Ambient d × Completion.Ambient d =>
        TotalSpace.mk' (E := TangentTransportFiber (M := Completion.Ambient d))
          (Model 4 →L[ℝ] Model 4) z
          (actualTangentTransport G z.1 z.2)) := by
  letI : TopologicalSpace (Completion.Ambient d) :=
    (fun {t : TopologicalSpace (Completion.Ambient d)}
      (_ : @T2Space (Completion.Ambient d) t) => t) G.ambientT2
  letI := G.ambientCharts
  letI := G.ambientManifold
  exact (actualTangentTransportSection G).contMDiff

theorem actualTangentTransport_diagonal (G : Completion.Geometry d)
    (p : Completion.Ambient d) :
    letI := G.ambientCharts
    actualTangentTransport G p p =
      ContinuousLinearMap.id ℝ (TangentSpace (𝓡 4) p) := by
  letI := G.ambientT2
  letI := G.ambientSecondCountable
  letI := G.ambientCharts
  letI := G.ambientManifold
  exact Classical.choose_spec
    (exists_diagonal_tangent_transport (M := Completion.Ambient d)) p

theorem actualTangentTransport_diagonal_apply (G : Completion.Geometry d)
    (p : Completion.Ambient d) :
    letI := G.ambientCharts
    ∀ v : TangentSpace (𝓡 4) p, actualTangentTransport G p p v = v := by
  letI := G.ambientCharts
  intro v
  rw [actualTangentTransport_diagonal G p]
  rfl

theorem actualTangentTransport_zero (G : Completion.Geometry d)
    (p x : Completion.Ambient d) :
    letI := G.ambientCharts
    actualTangentTransport G p x 0 = 0 := by
  letI := G.ambientCharts
  exact map_zero (actualTangentTransport G p x)

theorem actualTangentTransport_smul (G : Completion.Geometry d)
    (p x : Completion.Ambient d) (c : ℝ) :
    letI := G.ambientCharts
    ∀ v : TangentSpace (𝓡 4) p,
      actualTangentTransport G p x (c • v) = c • actualTangentTransport G p x v := by
  letI := G.ambientCharts
  intro v
  exact map_smul (actualTangentTransport G p x) c v

end KnotHolonomy.ContractRevision20261025.NativeActualDiagonalTangentTransport
end
end
