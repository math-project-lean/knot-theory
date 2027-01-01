import KnotHolonomy.ContractRevision20261025.NativeActualNormalNormalizationBundle
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Topology.Algebra.Support
import Mathlib.Geometry.Manifold.VectorBundle.Basic

/-! Exact composition of the given-G compatible connection, actual surface
transition coefficients, and smooth normal bundle core. The three frozen
post-import bodies below are unchanged. Original quotient fibers are
identified by an explicit linear equivalence; no prior quotient-total-space
topology, tubular map, off-axis fiber-linearity or prescribed-end matching
is supplied by this assembly. All generated-owner and strict gates remain. -/

/- Frozen source body 01: KnotHolonomy.ContractRevision20261025.NativeActualCompatibleNormalConnectionBundle -/
section

/-! Exact five-body composition for the SAME actual given geometry:
original oriented SO(2) transitions, their scalar derivative cocycle,
the actual partition-weighted local forms, genuine cutoff extension,
and covering positive restricted charts with whole-Model2 compatible
connections. Every post-import body below is byte-identical.
The literal cone tensor equality and simultaneous Raw remain open.
Fresh whole-source and all-owned native checks remain mandatory. -/

/- Exact original body 01: KnotHolonomy.ContractRevision20261025.NativeActualPositiveNormalTransition -/
section

/-!
The sign of the ORIGINAL normal transition is forced by the ORIGINAL
surface-first ambient orientation convention.  The calculation uses the
actual target chart's ambient basis. Its first two columns are the actual
surface differential, while its last two coordinates of the source chart's
normal vectors are exactly the existing derivative-defined normal transition.
Thus tangent components disappear in the actual alternating four-form.

No positive transition determinant, metric orthogonality, normal connection,
chosen orientation on a replacement normal plane, or full Raw is assumed.
The final metric consumer states its two actual Euclidean-pairing premises
explicitly; the separate normalized-chart supplier must supply them.
-/

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open Set Function Filter Manifold
open scoped Topology ContDiff Manifold InnerProductSpace
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDGeometry ASDNormalConventions
open KnotHolonomy.ContractRevision20261025.NativeGivenGeometryAdaptedCharts
open KnotHolonomy.ContractRevision20261025.NativeActualSurfaceCoordinateDerivative
open KnotHolonomy.ContractRevision20261025.NativeActualNormalQuotientMetric
open KnotHolonomy.ContractRevision20261025.NativeActualNormalQuotientCoordinates
open KnotHolonomy.ContractRevision20261025.NativeAdaptedChartOrientationOperations

run_cmd do
  let env ← Lean.getEnv
  for name in #[
    `KnotHolonomy.ContractRevision20261025.NativeActualPositiveNormalTransition.basis_det_first_two,
    `KnotHolonomy.ContractRevision20261025.NativeActualPositiveNormalTransition.alternating_four_first_two,
    `KnotHolonomy.ContractRevision20261025.NativeActualPositiveNormalTransition.twoForm_smul_first,
    `KnotHolonomy.ContractRevision20261025.NativeActualPositiveNormalTransition.chartAmbientBasis_repr_apply,
    `KnotHolonomy.ContractRevision20261025.NativeActualPositiveNormalTransition.chartAmbientBasis_normal_transition_coordinates,
    `KnotHolonomy.ContractRevision20261025.NativeActualPositiveNormalTransition.normalOrientationForm_transition_basis,
    `KnotHolonomy.ContractRevision20261025.NativeActualPositiveNormalTransition.normalOrientationForm_original_transition,
    `KnotHolonomy.ContractRevision20261025.NativeActualPositiveNormalTransition.normalTransition_signed_determinant_positive,
    `KnotHolonomy.ContractRevision20261025.NativeActualPositiveNormalTransition.positiveOrthogonal_of_inner_signed_positive,
    `KnotHolonomy.ContractRevision20261025.NativeActualPositiveNormalTransition.normalTransition_positiveOrthogonal_of_actual_pairing
  ] do
    if env.contains name then
      throwError "Actual positive-normal-transition declaration already has an owner: {name}"

namespace KnotHolonomy.ContractRevision20261025.NativeActualPositiveNormalTransition

section Algebra
variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- The first two unchanged basis columns eliminate every tangential entry
of the last two columns, with the original signed column order. -/
theorem basis_det_first_two (b : Module.Basis (Fin 4) ℝ V) (u v : V) :
    b.det ![b 0, b 1, u, v] =
      b.repr u 2 * b.repr v 3 - b.repr u 3 * b.repr v 2 := by
  classical
  simp [Module.Basis.det_apply, Module.Basis.toMatrix_apply,
    Matrix.det_succ_column_zero, Matrix.submatrix_apply, Fin.sum_univ_succ]
  <;> ring

variable [TopologicalSpace V]

theorem alternating_four_first_two
    (A : ContinuousAlternatingMap ℝ V ℝ (Fin 4))
    (b : Module.Basis (Fin 4) ℝ V) (u v : V) :
    A ![b 0, b 1, u, v] = A b *
      (b.repr u 2 * b.repr v 3 - b.repr u 3 * b.repr v 2) := by
  have h := congrArg (fun F : V [⋀^Fin 4]→ₗ[ℝ] ℝ => F ![b 0, b 1, u, v])
    (A.toAlternatingMap.eq_smul_basis_det b)
  simpa only [AlternatingMap.smul_apply, smul_eq_mul,
    ContinuousAlternatingMap.coe_toAlternatingMap, basis_det_first_two] using h

theorem twoForm_smul_first
    (A : ContinuousAlternatingMap ℝ V ℝ (Fin 2)) (a : ℝ) (u v : V) :
    A ![a • u, v] = a * A ![u, v] := by
  have h := A.toAlternatingMap.map_update_smul ![u,v] (0 : Fin 2) a u
  have hl : Function.update (![u,v] : Fin 2 → V) 0 (a • u) = ![a • u,v] := by
    funext i
    fin_cases i <;> simp
  have hr : Function.update (![u,v] : Fin 2 → V) 0 u = ![u,v] := by
    funext i
    fin_cases i <;> simp
  rw [hl, hr] at h
  exact h

end Algebra

variable {K : Representative} {d : ImmersedDisk K}

/-- The actual target chart basis records the literal inverse derivative. -/
theorem chartAmbientBasis_repr_apply (G : Completion.Geometry d)
    (D : AdaptedNormalChart G) (p : Completion.Surface d)
    (hpD : Completion.surfaceMap d p ∈ D.chart.target) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ v : TangentSpace (𝓡 4) (Completion.surfaceMap d p), ∀ i : Fin 4,
      (chartAmbientBasis G D p hpD).repr v i =
        ((chartDifferentialEquiv G D p hpD).symm v) i := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro v i
  simp [chartAmbientBasis, Module.Basis.map_repr,
    OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr]

/-- Its actual last two entries are the ORIGINAL quotient transition. -/
theorem chartAmbientBasis_normal_transition_coordinates (G : Completion.Geometry d)
    (C D : AdaptedNormalChart G) (p : Completion.Surface d)
    (hpC : Completion.surfaceMap d p ∈ C.chart.target)
    (hpD : Completion.surfaceMap d p ∈ D.chart.target) (i j : Fin 2) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    (chartAmbientBasis G D p hpD).repr (chartNormalFrame G C p j)
        ⟨i.val + 2, by omega⟩ =
      (normalTransition G C D (baseCoordinates (surfaceCoordinates G C p))
        (EuclideanSpace.basisFun (Fin 2) ℝ j)) i := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  have h := chartNormalQuotientChange_eq_original G C D p hpC hpD
    (EuclideanSpace.basisFun (Fin 2) ℝ j)
  change (chartNormalQuotientEquiv G D p hpD).symm
    ((actualSurfaceTangentRange G p).mkQ
      (chartNormalLinearMap G C p hpC (EuclideanSpace.basisFun (Fin 2) ℝ j))) = _ at h
  rw [chartNormalLinearMap_basis, chartNormalQuotientEquiv_symm_mkQ] at h
  have hi := congrArg (fun w : Model 2 => w i) h
  rw [chartAmbientBasis_repr_apply]
  rw [NativeCanonicalEndChart.original_normalProjection_eq] at hi
  fin_cases i <;>
    simpa [NativeCanonicalEndChart.endNormalCoordinates] using hi

/-- The signed two-by-two normal block, evaluated on the SAME actual
surface-coordinate basis; the first two columns are never reoriented. -/
theorem normalOrientationForm_transition_basis (G : Completion.Geometry d)
    (C D : AdaptedNormalChart G) (p : Completion.Surface d)
    (hpC : Completion.surfaceMap d p ∈ C.chart.target)
    (hpD : Completion.surfaceMap d p ∈ D.chart.target) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    let g := normalTransition G C D (baseCoordinates (surfaceCoordinates G C p))
    let e := EuclideanSpace.basisFun (Fin 2) ℝ
    normalOrientationForm G C p (surfaceCoordinateBasis G D p hpD) =
      ((g (e 0)) 0 * (g (e 1)) 1 - (g (e 0)) 1 * (g (e 1)) 0) *
        normalOrientationForm G D p (surfaceCoordinateBasis G D p hpD) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  dsimp only
  rw [normalOrientationForm_apply, normalOrientationForm_apply,
    ← chartAmbientBasis_frame G D p hpD]
  rw [← chartAmbientBasis_surface G D p hpD (0 : Fin 2),
    ← chartAmbientBasis_surface G D p hpD (1 : Fin 2)]
  change G.ambientOrientation.topForm (Completion.surfaceMap d p)
    ![chartAmbientBasis G D p hpD 0, chartAmbientBasis G D p hpD 1,
      chartNormalFrame G C p 0, chartNormalFrame G C p 1] = _
  rw [alternating_four_first_two (G.ambientOrientation.topForm (Completion.surfaceMap d p))
    (chartAmbientBasis G D p hpD) (chartNormalFrame G C p 0) (chartNormalFrame G C p 1)]
  have h0 (j : Fin 2) :
      (chartAmbientBasis G D p hpD).repr (chartNormalFrame G C p j) 2 =
        (normalTransition G C D (baseCoordinates (surfaceCoordinates G C p))
          (EuclideanSpace.basisFun (Fin 2) ℝ j)) 0 :=
    chartAmbientBasis_normal_transition_coordinates G C D p hpC hpD 0 j
  have h1 (j : Fin 2) :
      (chartAmbientBasis G D p hpD).repr (chartNormalFrame G C p j) 3 =
        (normalTransition G C D (baseCoordinates (surfaceCoordinates G C p))
          (EuclideanSpace.basisFun (Fin 2) ℝ j)) 1 :=
    chartAmbientBasis_normal_transition_coordinates G C D p hpC hpD 1 j
  rw [h0 0, h1 1, h1 0, h0 1]
  exact mul_comm _ _

/-- The full orientation identity on every actual surface tangent pair. -/
theorem normalOrientationForm_original_transition (G : Completion.Geometry d)
    (C D : AdaptedNormalChart G) (p : Completion.Surface d)
    (hpC : Completion.surfaceMap d p ∈ C.chart.target)
    (hpD : Completion.surfaceMap d p ∈ D.chart.target) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    let g := normalTransition G C D (baseCoordinates (surfaceCoordinates G C p))
    let e := EuclideanSpace.basisFun (Fin 2) ℝ
    ∀ v : Fin 2 → TangentSpace (𝓡 2) p,
      normalOrientationForm G C p v =
        ((g (e 0)) 0 * (g (e 1)) 1 - (g (e 0)) 1 * (g (e 1)) 0) *
          normalOrientationForm G D p v := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  dsimp only
  intro v
  have hn : normalOrientationForm G D p (surfaceCoordinateBasis G D p hpD) ≠ 0 := by
    rw [normalOrientationForm_apply]
    exact chartAmbientFrame_topForm_ne_zero G D p hpD
  rw [twoForm_ratio_formula (normalOrientationForm G C p)
    (normalOrientationForm G D p) (surfaceCoordinateBasis G D p hpD) hn v,
    normalOrientationForm_transition_basis G C D p hpC hpD]
  field_simp [hn]
  <;> ring

/-- The original positive chart convention forces the SIGNED determinant
of the original derivative-defined normal transition to be positive. -/
theorem normalTransition_signed_determinant_positive (G : Completion.Geometry d)
    (C D : AdaptedNormalChart G)
    (hC : PositiveNormalChartCondition G C) (hD : PositiveNormalChartCondition G D)
    (p : Completion.Surface d)
    (hpC : Completion.surfaceMap d p ∈ C.chart.target)
    (hpD : Completion.surfaceMap d p ∈ D.chart.target) :
    let g := normalTransition G C D (baseCoordinates (surfaceCoordinates G C p))
    let e := EuclideanSpace.basisFun (Fin 2) ℝ
    0 < (g (e 0)) 0 * (g (e 1)) 1 - (g (e 0)) 1 * (g (e 1)) 0 := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  let b := surfaceCoordinateBasis G D p hpD
  let B := G.surfaceOrientation.topForm p
  let beta : ℝ := B b
  have hb : (![b 0,b 1] : Fin 2 → TangentSpace (𝓡 2) p) = b := by
    funext i
    fin_cases i <;> rfl
  have hbeta : beta ≠ 0 := surfaceCoordinateBasis_topForm_ne_zero G D p hpD
  let v : Fin 2 → TangentSpace (𝓡 2) p := ![beta • b 0, b 1]
  have hv : 0 < G.surfaceOrientation.topForm p v := by
    change 0 < B ![beta • b 0,b 1]
    rw [twoForm_smul_first, hb]
    exact mul_self_pos.mpr hbeta
  have hc := (positiveNormalChartCondition_iff G C).mp hC p hpC v hv
  have hd := (positiveNormalChartCondition_iff G D).mp hD p hpD v hv
  rw [normalOrientationForm_original_transition G C D p hpC hpD v] at hc
  exact (mul_pos_iff_of_pos_right hd).mp hc

/-- The original explicit signed-area condition follows from inner-product
preservation and the proved positive sign; no choice of absolute determinant. -/
theorem positiveOrthogonal_of_inner_signed_positive (g : Model 2 →L[ℝ] Model 2)
    (hg : ∀ v w, inner ℝ (g v) (g w) = inner ℝ v w)
    (hd : let e := EuclideanSpace.basisFun (Fin 2) ℝ
      0 < (g (e 0)) 0 * (g (e 1)) 1 - (g (e 0)) 1 * (g (e 1)) 0) :
    PositiveOrthogonal g := by
  refine ⟨hg, ?_⟩
  let e := EuclideanSpace.basisFun (Fin 2) ℝ
  have h00 : (g (e 0)) 0 * (g (e 0)) 0 + (g (e 0)) 1 * (g (e 0)) 1 = 1 := by
    have h := hg (e 0) (e 0)
    rw [NativePositiveNormalTransition.inner_coordinates,
      NativePositiveNormalTransition.inner_coordinates] at h
    simpa [e] using h
  have h11 : (g (e 1)) 0 * (g (e 1)) 0 + (g (e 1)) 1 * (g (e 1)) 1 = 1 := by
    have h := hg (e 1) (e 1)
    rw [NativePositiveNormalTransition.inner_coordinates,
      NativePositiveNormalTransition.inner_coordinates] at h
    simpa [e] using h
  have h01 : (g (e 0)) 0 * (g (e 1)) 0 + (g (e 0)) 1 * (g (e 1)) 1 = 0 := by
    simpa [NativePositiveNormalTransition.inner_coordinates, e] using hg (e 0) (e 1)
  have hs : ((g (e 0)) 0 * (g (e 1)) 1 - (g (e 0)) 1 * (g (e 1)) 0)^2 = 1 := by
    calc
      _ = ((g (e 0)) 0 * (g (e 0)) 0 + (g (e 0)) 1 * (g (e 0)) 1) *
          ((g (e 1)) 0 * (g (e 1)) 0 + (g (e 1)) 1 * (g (e 1)) 1) -
          ((g (e 0)) 0 * (g (e 1)) 0 + (g (e 0)) 1 * (g (e 1)) 1)^2 := by ring
      _ = 1 := by rw [h00, h11, h01]; norm_num
  rcases (sq_eq_one_iff).mp hs with h | h
  · exact h
  · dsimp only at hd
    linarith

/-- Exact consumer for the actual normalized metrics. Its Euclidean pairing
premises concern the SAME original chart quotient, not replacement forms. -/
theorem normalTransition_positiveOrthogonal_of_actual_pairing
    (G : Completion.Geometry d) (C D : AdaptedNormalChart G)
    (hC : PositiveNormalChartCondition G C) (hD : PositiveNormalChartCondition G D)
    (p : Completion.Surface d)
    (hpC : Completion.surfaceMap d p ∈ C.chart.target)
    (hpD : Completion.surfaceMap d p ∈ D.chart.target)
    (hMC : ∀ u v, chartNormalQuotientMetric G C p hpC u v = inner ℝ u v)
    (hMD : ∀ u v, chartNormalQuotientMetric G D p hpD u v = inner ℝ u v) :
    PositiveOrthogonal
      (normalTransition G C D (baseCoordinates (surfaceCoordinates G C p))) := by
  apply positiveOrthogonal_of_inner_signed_positive
  · intro u v
    rw [← hMD, ← hMC]
    exact chartNormalQuotientMetric_original_transition G C D p hpC hpD u v
  · exact normalTransition_signed_determinant_positive G C D hC hD p hpC hpD

end KnotHolonomy.ContractRevision20261025.NativeActualPositiveNormalTransition

/-! The preceding exact sign calculation is now consumed by the actually
constructed normalized chart family. These theorems have only the original
given G and actual overlap as inputs. The normal-connection derivative law,
global Model2 connection extension, and joint Raw still remain separate. -/

open KnotHolonomy.ContractRevision20261025.NativeActualNormalizedNormalCharts

run_cmd do
  let env ← Lean.getEnv
  for name in #[
    `KnotHolonomy.ContractRevision20261025.NativeActualPositiveNormalTransition.axis_overlap_surface_point,
    `KnotHolonomy.ContractRevision20261025.NativeActualPositiveNormalTransition.givenNormalizedNormalCharts_transition_positiveOrthogonal_at_surface,
    `KnotHolonomy.ContractRevision20261025.NativeActualPositiveNormalTransition.givenNormalizedNormalCharts_transition_positiveOrthogonal,
    `KnotHolonomy.ContractRevision20261025.NativeActualPositiveNormalTransition.givenNormalizedNormalCharts_transition_commutes_quarterTurn,
    `KnotHolonomy.ContractRevision20261025.NativeActualPositiveNormalTransition.exists_given_positive_normal_atlas
  ] do
    if env.contains name then
      throwError "Actual normalized transition consumer already has an owner: {name}"

namespace KnotHolonomy.ContractRevision20261025.NativeActualPositiveNormalTransition

variable {K : Representative} {d : ImmersedDisk K}

/-- Every original axis overlap represents an actual surface point with the
same original source coordinate x. No replacement base point is introduced. -/
theorem axis_overlap_surface_point (G : Completion.Geometry d)
    (C D : AdaptedNormalChart G) (x : Model 2)
    (hx : axisCoordinates x ∈ C.chart.source)
    (hxy : C.chart (axisCoordinates x) ∈ D.chart.target) :
    ∃ p : Completion.Surface d,
      Completion.surfaceMap d p = C.chart (axisCoordinates x) ∧
      Completion.surfaceMap d p ∈ C.chart.target ∧
      Completion.surfaceMap d p ∈ D.chart.target ∧
      baseCoordinates (surfaceCoordinates G C p) = x := by
  have hz : (axisCoordinates x) 2 = 0 ∧ (axisCoordinates x) 3 = 0 := by
    simp [NativeNormalMeridianPaths.axis_formula, EuclideanSpace.basisFun_apply]
  rcases (C.surface_iff (axisCoordinates x) hx).mpr hz with ⟨p, hp⟩
  have hpC : Completion.surfaceMap d p ∈ C.chart.target := by
    rw [hp]
    exact C.chart.map_source hx
  have hpD : Completion.surfaceMap d p ∈ D.chart.target := by rwa [hp]
  have hc : surfaceCoordinates G C p = axisCoordinates x := by
    change C.chart.symm (Completion.surfaceMap d p) = axisCoordinates x
    rw [hp, C.chart.left_inv hx]
  refine ⟨p, hp, hpC, hpD, ?_⟩
  rw [hc]
  apply PiLp.ext
  intro i
  fin_cases i <;>
    simp [NativeNormalMeridianPaths.base_formula, NativeNormalMeridianPaths.axis_formula,
      EuclideanSpace.basisFun_apply]

/-- The two actual normalized metrics supply every premise of the preceding
consumer, for the same G and surface point. -/
theorem givenNormalizedNormalCharts_transition_positiveOrthogonal_at_surface
    (G : Completion.Geometry d) (s t p : Completion.Surface d)
    (hpS : Completion.surfaceMap d p ∈ (givenNormalizedNormalCharts G s).chart.target)
    (hpT : Completion.surfaceMap d p ∈ (givenNormalizedNormalCharts G t).chart.target) :
    PositiveOrthogonal
      (normalTransition G (givenNormalizedNormalCharts G s) (givenNormalizedNormalCharts G t)
        (baseCoordinates (surfaceCoordinates G (givenNormalizedNormalCharts G s) p))) :=
  normalTransition_positiveOrthogonal_of_actual_pairing G
    (givenNormalizedNormalCharts G s) (givenNormalizedNormalCharts G t)
    (givenNormalizedNormalCharts_positive G s) (givenNormalizedNormalCharts_positive G t)
    p hpS hpT
    (givenNormalizedNormalCharts_quotientMetric G s p hpS)
    (givenNormalizedNormalCharts_quotientMetric G t p hpT)

/-- The exact original PositiveOrthogonal condition on every ORIGINAL
normal chart overlap. There is no Euclidean-pairing or determinant premise. -/
theorem givenNormalizedNormalCharts_transition_positiveOrthogonal
    (G : Completion.Geometry d) (s t : Completion.Surface d) (x : Model 2)
    (hx : axisCoordinates x ∈ (givenNormalizedNormalCharts G s).chart.source)
    (hxy : (givenNormalizedNormalCharts G s).chart (axisCoordinates x) ∈
      (givenNormalizedNormalCharts G t).chart.target) :
    PositiveOrthogonal
      (normalTransition G (givenNormalizedNormalCharts G s) (givenNormalizedNormalCharts G t) x) := by
  obtain ⟨p, _, hpS, hpT, hbase⟩ := axis_overlap_surface_point G
    (givenNormalizedNormalCharts G s) (givenNormalizedNormalCharts G t) x hx hxy
  have h := givenNormalizedNormalCharts_transition_positiveOrthogonal_at_surface G s t p hpS hpT
  rwa [hbase] at h

/-- The original quarter-turn commutation, needed in the original plus-sign
connection law, now follows for the actually constructed chart family. -/
theorem givenNormalizedNormalCharts_transition_commutes_quarterTurn
    (G : Completion.Geometry d) (s t : Completion.Surface d) (x : Model 2)
    (hx : axisCoordinates x ∈ (givenNormalizedNormalCharts G s).chart.source)
    (hxy : (givenNormalizedNormalCharts G s).chart (axisCoordinates x) ∈
      (givenNormalizedNormalCharts G t).chart.target) (v : Model 2) :
    normalTransition G (givenNormalizedNormalCharts G s) (givenNormalizedNormalCharts G t) x
        (normalQuarterTurn v) =
      normalQuarterTurn
        (normalTransition G (givenNormalizedNormalCharts G s) (givenNormalizedNormalCharts G t) x v) :=
  NativePositiveNormalTransition.positive_commutes_quarterTurn _
    (givenNormalizedNormalCharts_transition_positiveOrthogonal G s t x hx hxy) v

/-- A positive normal atlas with the original SO(2) condition exists for
every given G. This does not supply the separate normal connection or Raw. -/
theorem exists_given_positive_normal_atlas (G : Completion.Geometry d) :
    ∃ C : Completion.Surface d → AdaptedNormalChart G,
      (∀ s, Completion.surfaceMap d s ∈ (C s).chart.target) ∧
      (∀ s, PositiveNormalChartCondition G (C s)) ∧
      ∀ s t x, axisCoordinates x ∈ (C s).chart.source →
        (C s).chart (axisCoordinates x) ∈ (C t).chart.target →
        PositiveOrthogonal (normalTransition G (C s) (C t) x) :=
  ⟨givenNormalizedNormalCharts G, givenNormalizedNormalCharts_cover G,
    givenNormalizedNormalCharts_positive G,
    givenNormalizedNormalCharts_transition_positiveOrthogonal G⟩

end KnotHolonomy.ContractRevision20261025.NativeActualPositiveNormalTransition

end
end

/- Exact original body 02: KnotHolonomy.ContractRevision20261025.NativeActualNormalConnectionCocycle -/
section

/-!
The actual normal-transition cocycle and its scalar infinitesimal rate.

The three original normal blocks are first identified with changes of the
same actual tangent-quotient bases at one surface point. Their composition
law and its derivative are therefore consequences of the original charts,
not input transition data. The scalar rate is exactly
  kappa(g,x)(v) = inner ((Dg x v) e0) (g x e1).
For the actually constructed positive normalized chart family, its original
SO(2) transitions imply Dg(v)w = kappa(v) g(Jw) and the exact plus-sign
cocycle kappa_CE = kappa_CD + pullback(b_CD,kappa_DE).

This is a local supplier for the original connection construction. No
compatible connection is assumed. A partition-of-unity construction,
actual chart shrinking and a whole-Model2 smooth extension remain separate.
No tubular chart, ConeNormalForm or joint Raw conclusion is claimed.
-/

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open Set Function Filter
open scoped Topology ContDiff InnerProductSpace
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDGeometry ASDNormalConventions
open KnotHolonomy.ContractRevision20261025.NativeActualSurfaceCoordinateDerivative
open KnotHolonomy.ContractRevision20261025.NativeActualNormalQuotientCoordinates
open KnotHolonomy.ContractRevision20261025.NativeActualNormalizedNormalCharts
open KnotHolonomy.ContractRevision20261025.NativeActualPositiveNormalTransition
open KnotHolonomy.ContractRevision20261025.NativePositiveNormalTransition
open KnotHolonomy.ContractRevision20261025.NativeNormalCurvatureTensor

run_cmd do
  let env ← Lean.getEnv
  for name in #[
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalConnectionCocycle.quotientChange_cocycle,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalConnectionCocycle.normalTransition_cocycle_at_surface,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalConnectionCocycle.baseTransition_at_surface,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalConnectionCocycle.baseTransition_overlap_coordinates,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalConnectionCocycle.baseTransition_overlap_source,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalConnectionCocycle.baseTransition_overlap_point,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalConnectionCocycle.baseTransition_cocycle,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalConnectionCocycle.normalTransition_cocycle,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalConnectionCocycle.normalTransition_cocycle_eventually,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalConnectionCocycle.fderiv_evaluation_apply,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalConnectionCocycle.normalTransition_derivative_cocycle,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalConnectionCocycle.scalarRotationRate,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalConnectionCocycle.scalarRotationRate_apply,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalConnectionCocycle.scalarRotationRate_contDiffAt,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalConnectionCocycle.positive_frame_decomposition,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalConnectionCocycle.positive_derivative_inner,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalConnectionCocycle.positive_derivative_rate,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalConnectionCocycle.quarterTurn_basis_zero,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalConnectionCocycle.actualTransitionRate,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalConnectionCocycle.actualTransitionRate_apply,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalConnectionCocycle.actualTransitionRate_contDiffAt,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalConnectionCocycle.givenNormalized_rate_derivative,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalConnectionCocycle.givenNormalized_rate_cocycle_apply,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalConnectionCocycle.givenNormalized_rate_cocycle
  ] do
    if env.contains name then
      throwError "Actual connection cocycle declaration already has an owner: {name}"

namespace KnotHolonomy.ContractRevision20261025.NativeActualNormalConnectionCocycle

variable {K : Representative} {d : ImmersedDisk K}
local notation "e" => EuclideanSpace.basisFun (Fin 2) ℝ
local notation "J" => normalQuarterTurn

/-- Three bases of the same actual quotient have their literal change-of-basis
cocycle, in the original C-to-D-to-E order. -/
theorem quotientChange_cocycle (G : Completion.Geometry d)
    (C D E : AdaptedNormalChart G) (p : Completion.Surface d)
    (hpC : Completion.surfaceMap d p ∈ C.chart.target)
    (hpD : Completion.surfaceMap d p ∈ D.chart.target)
    (hpE : Completion.surfaceMap d p ∈ E.chart.target) (w : Model 2) :
    chartNormalQuotientChange G C E p hpC hpE w =
      chartNormalQuotientChange G D E p hpD hpE
        (chartNormalQuotientChange G C D p hpC hpD w) := by
  change (chartNormalQuotientEquiv G E p hpE).symm
      ((chartNormalQuotientEquiv G C p hpC) w) =
    (chartNormalQuotientEquiv G E p hpE).symm
      ((chartNormalQuotientEquiv G D p hpD)
        ((chartNormalQuotientEquiv G D p hpD).symm
          ((chartNormalQuotientEquiv G C p hpC) w)))
  rw [LinearEquiv.apply_symm_apply]

theorem normalTransition_cocycle_at_surface (G : Completion.Geometry d)
    (C D E : AdaptedNormalChart G) (p : Completion.Surface d)
    (hpC : Completion.surfaceMap d p ∈ C.chart.target)
    (hpD : Completion.surfaceMap d p ∈ D.chart.target)
    (hpE : Completion.surfaceMap d p ∈ E.chart.target) (w : Model 2) :
    normalTransition G C E (baseCoordinates (surfaceCoordinates G C p)) w =
      normalTransition G D E (baseCoordinates (surfaceCoordinates G D p))
        (normalTransition G C D (baseCoordinates (surfaceCoordinates G C p)) w) := by
  rw [← chartNormalQuotientChange_eq_original G C E p hpC hpE w,
    ← chartNormalQuotientChange_eq_original G D E p hpD hpE,
    ← chartNormalQuotientChange_eq_original G C D p hpC hpD w]
  exact quotientChange_cocycle G C D E p hpC hpD hpE w

theorem baseTransition_at_surface (G : Completion.Geometry d)
    (C D : AdaptedNormalChart G) (p : Completion.Surface d)
    (hpC : Completion.surfaceMap d p ∈ C.chart.target) :
    baseTransition G C D (baseCoordinates (surfaceCoordinates G C p)) =
      baseCoordinates (surfaceCoordinates G D p) := by
  change baseCoordinates (D.chart.symm (C.chart
    (axisCoordinates (baseCoordinates (surfaceCoordinates G C p))))) = _
  rw [surfaceCoordinates_axis_base G C p hpC]
  change baseCoordinates (D.chart.symm
    (C.chart (C.chart.symm (Completion.surfaceMap d p)))) = _
  rw [C.chart.right_inv hpC]
  rfl

/-- The target coordinate is the same actual surface point on the actual
axis, not a new independently selected base point. -/
theorem baseTransition_overlap_coordinates (G : Completion.Geometry d)
    (C D : AdaptedNormalChart G) (x : Model 2)
    (hx : axisCoordinates x ∈ C.chart.source)
    (hxy : C.chart (axisCoordinates x) ∈ D.chart.target) :
    axisCoordinates (baseTransition G C D x) = D.chart.symm (C.chart (axisCoordinates x)) := by
  obtain ⟨p, hp, hpC, hpD, hbase⟩ := axis_overlap_surface_point G C D x hx hxy
  have hb : baseTransition G C D x = baseCoordinates (surfaceCoordinates G D p) := by
    rw [← hbase]
    exact baseTransition_at_surface G C D p hpC
  rw [hb, surfaceCoordinates_axis_base G D p hpD]
  change D.chart.symm (Completion.surfaceMap d p) = _
  rw [hp]

theorem baseTransition_overlap_source (G : Completion.Geometry d)
    (C D : AdaptedNormalChart G) (x : Model 2)
    (hx : axisCoordinates x ∈ C.chart.source)
    (hxy : C.chart (axisCoordinates x) ∈ D.chart.target) :
    axisCoordinates (baseTransition G C D x) ∈ D.chart.source := by
  rw [baseTransition_overlap_coordinates G C D x hx hxy]
  exact D.chart.map_target hxy

theorem baseTransition_overlap_point (G : Completion.Geometry d)
    (C D : AdaptedNormalChart G) (x : Model 2)
    (hx : axisCoordinates x ∈ C.chart.source)
    (hxy : C.chart (axisCoordinates x) ∈ D.chart.target) :
    D.chart (axisCoordinates (baseTransition G C D x)) = C.chart (axisCoordinates x) := by
  rw [baseTransition_overlap_coordinates G C D x hx hxy, D.chart.right_inv hxy]

theorem baseTransition_cocycle (G : Completion.Geometry d)
    (C D E : AdaptedNormalChart G) (x : Model 2)
    (hx : axisCoordinates x ∈ C.chart.source)
    (hxy : C.chart (axisCoordinates x) ∈ D.chart.target) :
    baseTransition G C E x = baseTransition G D E (baseTransition G C D x) := by
  change baseCoordinates (E.chart.symm (C.chart (axisCoordinates x))) =
    baseCoordinates (E.chart.symm (D.chart (axisCoordinates (baseTransition G C D x))))
  rw [baseTransition_overlap_point G C D x hx hxy]

theorem normalTransition_cocycle (G : Completion.Geometry d)
    (C D E : AdaptedNormalChart G) (x : Model 2)
    (hx : axisCoordinates x ∈ C.chart.source)
    (hxy : C.chart (axisCoordinates x) ∈ D.chart.target)
    (hxz : C.chart (axisCoordinates x) ∈ E.chart.target) (w : Model 2) :
    normalTransition G C E x w =
      normalTransition G D E (baseTransition G C D x) (normalTransition G C D x w) := by
  obtain ⟨p, hp, hpC, hpD, hbase⟩ := axis_overlap_surface_point G C D x hx hxy
  have hpE : Completion.surfaceMap d p ∈ E.chart.target := by rwa [hp]
  have hb : baseTransition G C D x = baseCoordinates (surfaceCoordinates G D p) := by
    rw [← hbase]
    exact baseTransition_at_surface G C D p hpC
  have h := normalTransition_cocycle_at_surface G C D E p hpC hpD hpE w
  rw [hbase, ← hb] at h
  exact h

theorem normalTransition_cocycle_eventually (G : Completion.Geometry d)
    (C D E : AdaptedNormalChart G) (x : Model 2)
    (hx : axisCoordinates x ∈ C.chart.source)
    (hxy : C.chart (axisCoordinates x) ∈ D.chart.target)
    (hxz : C.chart (axisCoordinates x) ∈ E.chart.target) :
    normalTransition G C E =ᶠ[𝓝 x]
      (fun y => (normalTransition G D E (baseTransition G C D y)).comp
        (normalTransition G C D y)) := by
  filter_upwards [transition_overlap_eventually G C D x hx hxy,
    transition_overlap_eventually G C E x hx hxz] with y hyD hyE
  apply ContinuousLinearMap.ext
  intro w
  exact normalTransition_cocycle G C D E y hyD.1 hyD.2 hyE.2 w

theorem fderiv_evaluation_apply (g : Model 2 → Model 2 →L[ℝ] Model 2)
    (x v w : Model 2) (hg : DifferentiableAt ℝ g x) :
    fderiv ℝ (fun y => g y w) x v = (fderiv ℝ g x v) w := by
  have h := congrArg (fun L : Model 2 →L[ℝ] Model 2 => L v)
    (hg.hasFDerivAt.clm_apply (hasFDerivAt_const w x)).fderiv
  simpa only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    zero_apply, map_zero, zero_add] using h

/-- Differentiate the actual germ equality. No derivative cocycle is assumed. -/
theorem normalTransition_derivative_cocycle (G : Completion.Geometry d)
    (C D E : AdaptedNormalChart G) (x : Model 2)
    (hx : axisCoordinates x ∈ C.chart.source)
    (hxy : C.chart (axisCoordinates x) ∈ D.chart.target)
    (hxz : C.chart (axisCoordinates x) ∈ E.chart.target) (v w : Model 2) :
    (fderiv ℝ (normalTransition G C E) x v) w =
      normalTransition G D E (baseTransition G C D x)
        ((fderiv ℝ (normalTransition G C D) x v) w) +
      (fderiv ℝ (normalTransition G D E) (baseTransition G C D x)
        (fderiv ℝ (baseTransition G C D) x v)) (normalTransition G C D x w) := by
  let b := baseTransition G C D
  let g := normalTransition G C D
  let h := normalTransition G D E
  let k := normalTransition G C E
  have hxD := baseTransition_overlap_source G C D x hx hxy
  have hDE : D.chart (axisCoordinates (b x)) ∈ E.chart.target := by
    change D.chart (axisCoordinates (baseTransition G C D x)) ∈ E.chart.target
    rw [baseTransition_overlap_point G C D x hx hxy]
    exact hxz
  have hb : DifferentiableAt ℝ b x := (baseTransition_smoothAt G C D x hx hxy).differentiableAt (by simp)
  have hg : DifferentiableAt ℝ g x := (normalTransition_smoothAt G C D x hx hxy).differentiableAt (by simp)
  have hh : DifferentiableAt ℝ h (b x) := (normalTransition_smoothAt G D E (b x) hxD hDE).differentiableAt (by simp)
  have hk : DifferentiableAt ℝ k x := (normalTransition_smoothAt G C E x hx hxz).differentiableAt (by simp)
  have he : (fun y => k y w) =ᶠ[𝓝 x] (fun y => h (b y) (g y w)) := by
    filter_upwards [normalTransition_cocycle_eventually G C D E x hx hxy hxz] with y hy
    exact congrArg (fun L : Model 2 →L[ℝ] Model 2 => L w) hy
  have hef : fderiv ℝ (fun y => k y w) x =
      fderiv ℝ (fun y => h (b y) (g y w)) x := he.fderiv_eq
  have hr := (hh.hasFDerivAt.comp x hb.hasFDerivAt).clm_apply
    (hg.hasFDerivAt.clm_apply (hasFDerivAt_const w x))
  have heval : fderiv ℝ (fun y => h (b y) (g y w)) x v =
      h (b x) ((fderiv ℝ g x v) w) +
        (fderiv ℝ h (b x) (fderiv ℝ b x v)) (g x w) := by
    have hr' := congrArg (fun L : Model 2 →L[ℝ] Model 2 => L v) hr.fderiv
    simpa only [Function.comp_def, add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.flip_apply, zero_apply, map_zero, zero_add] using hr'
  calc
    (fderiv ℝ k x v) w = fderiv ℝ (fun y => k y w) x v :=
      (fderiv_evaluation_apply k x v w hk).symm
    _ = fderiv ℝ (fun y => h (b y) (g y w)) x v := congrArg (fun L => L v) hef
    _ = _ := heval

/-- Exact scalar infinitesimal rotation, linear in the source direction. -/
def scalarRotationRate (g : Model 2 → Model 2 →L[ℝ] Model 2) (x : Model 2) :
    Model 2 →L[ℝ] ℝ :=
  (innerSL ℝ (g x (e 1))).comp
    ((ContinuousLinearMap.apply ℝ (Model 2) (e 0)).comp (fderiv ℝ g x))

theorem scalarRotationRate_apply (g : Model 2 → Model 2 →L[ℝ] Model 2)
    (x v : Model 2) :
    scalarRotationRate g x v = inner ℝ ((fderiv ℝ g x v) (e 0)) (g x (e 1)) := by
  change inner ℝ (g x (e 1)) ((fderiv ℝ g x v) (e 0)) = _
  exact real_inner_comm _ _

theorem scalarRotationRate_contDiffAt (g : Model 2 → Model 2 →L[ℝ] Model 2)
    (x : Model 2) (hg : ContDiffAt ℝ ∞ g x) :
    ContDiffAt ℝ ∞ (scalarRotationRate g) x := by
  have hc : ContDiffAt ℝ ∞ (fun y => g y (e 1)) x := hg.clm_apply contDiffAt_const
  have hi : ContDiffAt ℝ ∞ (fun y => innerSL ℝ (g y (e 1))) x :=
    (innerSL ℝ : Model 2 →L[ℝ] (Model 2 →L[ℝ] ℝ)).contDiff.contDiffAt.comp x hc
  have hd := hg.fderiv_right (m := ∞) (by simp)
  have he : ContDiffAt ℝ ∞
      (fun y => (ContinuousLinearMap.apply ℝ (Model 2) (e 0)).comp (fderiv ℝ g y)) x :=
    contDiffAt_const.clm_comp hd
  exact hi.clm_comp he

/-- The two actual orthonormal columns decompose every vector. -/
theorem positive_frame_decomposition (g : Model 2 →L[ℝ] Model 2)
    (hg : PositiveOrthogonal g) (z : Model 2) :
    z = inner ℝ z (g (e 0)) • g (e 0) + inner ℝ z (g (e 1)) • g (e 1) := by
  have hinj : Injective g := by
    apply LinearMap.ker_eq_bot.mp
    apply (Submodule.eq_bot_iff _).mpr
    intro u hu
    change g u = 0 at hu
    have h := hg.1 u u
    rw [hu, inner_zero_left] at h
    exact inner_self_eq_zero.mp h.symm
  have hsurj : Surjective g :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl
      (f := g.toLinearMap)).mp hinj
  obtain ⟨w, rfl⟩ := hsurj z
  rw [hg.1 w (e 0), hg.1 w (e 1)]
  have h0 : inner ℝ w (e 0) = w 0 := by simp [inner_coordinates]
  have h1 : inner ℝ w (e 1) = w 1 := by simp [inner_coordinates]
  rw [h0, h1]
  exact linear_apply_coordinates g w

theorem positive_derivative_inner (g : Model 2 → Model 2 →L[ℝ] Model 2)
    (x : Model 2) (hg : DifferentiableAt ℝ g x)
    (hpos : ∀ᶠ y in 𝓝 x, PositiveOrthogonal (g y)) (v u w : Model 2) :
    inner ℝ ((fderiv ℝ g x v) u) (g x w) +
      inner ℝ (g x u) ((fderiv ℝ g x v) w) = 0 := by
  have he : (fun y => inner ℝ (g y u) (g y w)) =ᶠ[𝓝 x]
      (fun _ : Model 2 => inner ℝ u w) := hpos.mono (fun _ hy => hy.1 u w)
  have hd : fderiv ℝ (fun y => inner ℝ (g y u) (g y w)) x =
      fderiv ℝ (fun _ : Model 2 => inner ℝ u w) x := he.fderiv_eq
  rw [fderiv_const_apply] at hd
  have hv := congrArg (fun L : Model 2 →L[ℝ] ℝ => L v) hd
  have hgu : DifferentiableAt ℝ (fun y => g y u) x :=
    hg.clm_apply (differentiableAt_const u)
  have hgw : DifferentiableAt ℝ (fun y => g y w) x :=
    hg.clm_apply (differentiableAt_const w)
  rw [fderiv_inner_apply ℝ hgu hgw,
    fderiv_evaluation_apply g x v u hg, fderiv_evaluation_apply g x v w hg] at hv
  simpa only [zero_apply, add_comm] using hv

/-- The sign is the original J(e0)=e1 sign: Dg = +kappa gJ. -/
theorem positive_derivative_rate (g : Model 2 → Model 2 →L[ℝ] Model 2)
    (x : Model 2) (hg : DifferentiableAt ℝ g x)
    (hpos : ∀ᶠ y in 𝓝 x, PositiveOrthogonal (g y)) (v w : Model 2) :
    (fderiv ℝ g x v) w = scalarRotationRate g x v • g x (J w) := by
  have hp : PositiveOrthogonal (g x) := hpos.self_of_nhds
  have h00 : inner ℝ ((fderiv ℝ g x v) (e 0)) (g x (e 0)) = 0 := by
    have h := positive_derivative_inner g x hg hpos v (e 0) (e 0)
    rw [real_inner_comm ((fderiv ℝ g x v) (e 0)) (g x (e 0))] at h
    linarith
  have h11 : inner ℝ ((fderiv ℝ g x v) (e 1)) (g x (e 1)) = 0 := by
    have h := positive_derivative_inner g x hg hpos v (e 1) (e 1)
    rw [real_inner_comm ((fderiv ℝ g x v) (e 1)) (g x (e 1))] at h
    linarith
  have h10 : inner ℝ ((fderiv ℝ g x v) (e 1)) (g x (e 0)) =
      -scalarRotationRate g x v := by
    have h := positive_derivative_inner g x hg hpos v (e 1) (e 0)
    rw [real_inner_comm ((fderiv ℝ g x v) (e 0)) (g x (e 1)),
      ← scalarRotationRate_apply] at h
    linarith
  have hcol0 : (fderiv ℝ g x v) (e 0) = scalarRotationRate g x v • g x (e 1) := by
    have h := positive_frame_decomposition (g x) hp ((fderiv ℝ g x v) (e 0))
    simpa only [h00, zero_smul, zero_add, ← scalarRotationRate_apply] using h
  have hcol1 : (fderiv ℝ g x v) (e 1) = -scalarRotationRate g x v • g x (e 0) := by
    have h := positive_frame_decomposition (g x) hp ((fderiv ℝ g x v) (e 1))
    simpa only [h11, zero_smul, add_zero, h10] using h
  calc
    (fderiv ℝ g x v) w = w 0 • (fderiv ℝ g x v) (e 0) +
        w 1 • (fderiv ℝ g x v) (e 1) := linear_apply_coordinates _ w
    _ = w 0 • (scalarRotationRate g x v • g x (e 1)) +
        w 1 • (-scalarRotationRate g x v • g x (e 0)) := by rw [hcol0, hcol1]
    _ = scalarRotationRate g x v •
        (-(w 1) • g x (e 0) + w 0 • g x (e 1)) := by
      simp only [smul_add, smul_smul]
      rw [add_comm]
      congr 1 <;> congr 1 <;> ring
    _ = scalarRotationRate g x v • g x (J w) := by
      rw [linear_apply_coordinates (g x) (J w), quarterTurn_zero_coordinate,
        quarterTurn_one_coordinate]

theorem quarterTurn_basis_zero : J (e 0) = e 1 := by
  apply coordinate_ext
  · simp [quarterTurn_zero_coordinate]
  · simp [quarterTurn_one_coordinate]

/-- No replacement connection: this is the rate of the ORIGINAL derivative
normal block of the two specified actual charts. -/
def actualTransitionRate (G : Completion.Geometry d) (C D : AdaptedNormalChart G)
    (x : Model 2) : Model 2 →L[ℝ] ℝ := scalarRotationRate (normalTransition G C D) x

theorem actualTransitionRate_apply (G : Completion.Geometry d)
    (C D : AdaptedNormalChart G) (x v : Model 2) :
    actualTransitionRate G C D x v =
      inner ℝ ((fderiv ℝ (normalTransition G C D) x v) (e 0))
        (normalTransition G C D x (e 1)) := scalarRotationRate_apply _ _ _

theorem actualTransitionRate_contDiffAt (G : Completion.Geometry d)
    (C D : AdaptedNormalChart G) (x : Model 2)
    (hx : axisCoordinates x ∈ C.chart.source)
    (hxy : C.chart (axisCoordinates x) ∈ D.chart.target) :
    ContDiffAt ℝ ∞ (actualTransitionRate G C D) x :=
  scalarRotationRate_contDiffAt _ x (normalTransition_smoothAt G C D x hx hxy)

/-- Every positivity premise is supplied by the actual normalized family. -/
theorem givenNormalized_rate_derivative (G : Completion.Geometry d)
    (s t : Completion.Surface d) (x : Model 2)
    (hx : axisCoordinates x ∈ (givenNormalizedNormalCharts G s).chart.source)
    (hxy : (givenNormalizedNormalCharts G s).chart (axisCoordinates x) ∈
      (givenNormalizedNormalCharts G t).chart.target) (v w : Model 2) :
    (fderiv ℝ (normalTransition G (givenNormalizedNormalCharts G s)
        (givenNormalizedNormalCharts G t)) x v) w =
      actualTransitionRate G (givenNormalizedNormalCharts G s)
        (givenNormalizedNormalCharts G t) x v •
        normalTransition G (givenNormalizedNormalCharts G s)
          (givenNormalizedNormalCharts G t) x (J w) := by
  apply positive_derivative_rate
  · exact (normalTransition_smoothAt G _ _ x hx hxy).differentiableAt (by simp)
  · filter_upwards [transition_overlap_eventually G _ _ x hx hxy] with y hy
    exact givenNormalizedNormalCharts_transition_positiveOrthogonal G s t y hy.1 hy.2

/-- The original C-to-D-to-E order gives a PLUS pullback on the right. No
normal-connection compatibility law is an input to this cocycle. -/
theorem givenNormalized_rate_cocycle_apply (G : Completion.Geometry d)
    (s t r : Completion.Surface d) (x : Model 2)
    (hx : axisCoordinates x ∈ (givenNormalizedNormalCharts G s).chart.source)
    (hxy : (givenNormalizedNormalCharts G s).chart (axisCoordinates x) ∈
      (givenNormalizedNormalCharts G t).chart.target)
    (hxz : (givenNormalizedNormalCharts G s).chart (axisCoordinates x) ∈
      (givenNormalizedNormalCharts G r).chart.target) (v : Model 2) :
    actualTransitionRate G (givenNormalizedNormalCharts G s)
        (givenNormalizedNormalCharts G r) x v =
      actualTransitionRate G (givenNormalizedNormalCharts G s)
          (givenNormalizedNormalCharts G t) x v +
        actualTransitionRate G (givenNormalizedNormalCharts G t)
          (givenNormalizedNormalCharts G r)
          (baseTransition G (givenNormalizedNormalCharts G s) (givenNormalizedNormalCharts G t) x)
          (fderiv ℝ (baseTransition G (givenNormalizedNormalCharts G s)
            (givenNormalizedNormalCharts G t)) x v) := by
  let C := givenNormalizedNormalCharts G s
  let D := givenNormalizedNormalCharts G t
  let E := givenNormalizedNormalCharts G r
  let b := baseTransition G C D
  have hxD : axisCoordinates (b x) ∈ D.chart.source :=
    baseTransition_overlap_source G C D x hx hxy
  have hDE : D.chart (axisCoordinates (b x)) ∈ E.chart.target := by
    rw [baseTransition_overlap_point G C D x hx hxy]
    exact hxz
  have hCD := givenNormalizedNormalCharts_transition_positiveOrthogonal G s t x hx hxy
  have hCE := givenNormalizedNormalCharts_transition_positiveOrthogonal G s r x hx hxz
  have hderiv : (fderiv ℝ (normalTransition G C E) x v) (e 0) =
      (actualTransitionRate G C D x v + actualTransitionRate G D E (b x)
        (fderiv ℝ b x v)) • normalTransition G C E x (e 1) := by
    rw [normalTransition_derivative_cocycle G C D E x hx hxy hxz]
    rw [givenNormalized_rate_derivative G s t x hx hxy,
      givenNormalized_rate_derivative G t r (b x) hxD hDE]
    rw [← positive_commutes_quarterTurn (normalTransition G C D x) hCD (e 0),
      quarterTurn_basis_zero, map_smul,
      ← normalTransition_cocycle G C D E x hx hxy hxz (e 1), ← add_smul]
  have hunit : inner ℝ (normalTransition G C E x (e 1))
      (normalTransition G C E x (e 1)) = 1 := by
    rw [hCE.1]
    simp [inner_coordinates]
  change actualTransitionRate G C E x v = _
  rw [actualTransitionRate_apply, hderiv, real_inner_smul_left, hunit, mul_one]

theorem givenNormalized_rate_cocycle (G : Completion.Geometry d)
    (s t r : Completion.Surface d) (x : Model 2)
    (hx : axisCoordinates x ∈ (givenNormalizedNormalCharts G s).chart.source)
    (hxy : (givenNormalizedNormalCharts G s).chart (axisCoordinates x) ∈
      (givenNormalizedNormalCharts G t).chart.target)
    (hxz : (givenNormalizedNormalCharts G s).chart (axisCoordinates x) ∈
      (givenNormalizedNormalCharts G r).chart.target) :
    actualTransitionRate G (givenNormalizedNormalCharts G s)
        (givenNormalizedNormalCharts G r) x =
      actualTransitionRate G (givenNormalizedNormalCharts G s)
        (givenNormalizedNormalCharts G t) x +
      (actualTransitionRate G (givenNormalizedNormalCharts G t)
        (givenNormalizedNormalCharts G r)
        (baseTransition G (givenNormalizedNormalCharts G s) (givenNormalizedNormalCharts G t) x)).comp
        (fderiv ℝ (baseTransition G (givenNormalizedNormalCharts G s)
          (givenNormalizedNormalCharts G t)) x) := by
  ext v
  exact givenNormalized_rate_cocycle_apply G s t r x hx hxy hxz v

end KnotHolonomy.ContractRevision20261025.NativeActualNormalConnectionCocycle

end
end

/- Exact original body 03: KnotHolonomy.ContractRevision20261025.NativeActualLocalNormalConnection -/
section

/-!
An actual partition-weighted normal connection on the actual normalized atlas.

The smooth partition is constructed on the SAME given ambient manifold and
is subordinate to the targets of the actual normalized charts. It sums to
one on the original closed embedded surface. At each source coordinate x,
the local form is the finite sum of the actual rates kappa_su weighted at
the actual point C_s(axis x). The original transition cocycle proves the
original plus-sign connection transformation law.

Only smoothness on the actual open axis-source domain is proved. Although
the defining function is total on Model2, its values outside that domain
are not asserted smooth. Actual chart shrinking and cutoff extension are
still required by the original whole-Model2 ConeNormalForm obligation.
No replacement tangent norm, prescribed connection, free transition law,
tubular supplier, cone metric or joint Raw is an input or conclusion.
-/

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open Set Function Filter
open scoped Topology ContDiff Manifold BigOperators
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDGeometry ASDNormalConventions
open KnotHolonomy.ContractRevision20261025.NativeActualNormalizedNormalCharts
open KnotHolonomy.ContractRevision20261025.NativeActualNormalGramNormalizer
open KnotHolonomy.ContractRevision20261025.NativeActualNormalGramSmooth
open KnotHolonomy.ContractRevision20261025.NativeActualPositiveNormalTransition
open KnotHolonomy.ContractRevision20261025.NativeActualNormalConnectionCocycle
open KnotHolonomy.ContractRevision20261025.NativeNormalCurvatureTensor
open KnotHolonomy.ContractRevision20261025.NativeClosedSurfaceNeighborhood

run_cmd do
  let env ← Lean.getEnv
  for name in #[
    `KnotHolonomy.ContractRevision20261025.NativeActualLocalNormalConnection.exists_actualNormalPartition,
    `KnotHolonomy.ContractRevision20261025.NativeActualLocalNormalConnection.actualNormalPartition,
    `KnotHolonomy.ContractRevision20261025.NativeActualLocalNormalConnection.actualNormalPartition_subordinate,
    `KnotHolonomy.ContractRevision20261025.NativeActualLocalNormalConnection.axisPoint,
    `KnotHolonomy.ContractRevision20261025.NativeActualLocalNormalConnection.axisPoint_contMDiffAt,
    `KnotHolonomy.ContractRevision20261025.NativeActualLocalNormalConnection.axisPoint_mem_surface,
    `KnotHolonomy.ContractRevision20261025.NativeActualLocalNormalConnection.partitionWeightAtAxis,
    `KnotHolonomy.ContractRevision20261025.NativeActualLocalNormalConnection.partitionWeightAtAxis_contDiffAt,
    `KnotHolonomy.ContractRevision20261025.NativeActualLocalNormalConnection.partitionActiveIndices,
    `KnotHolonomy.ContractRevision20261025.NativeActualLocalNormalConnection.mem_partitionActiveIndices,
    `KnotHolonomy.ContractRevision20261025.NativeActualLocalNormalConnection.activeIndex_mem_target,
    `KnotHolonomy.ContractRevision20261025.NativeActualLocalNormalConnection.localNormalConnection,
    `KnotHolonomy.ContractRevision20261025.NativeActualLocalNormalConnection.localNormalConnection_apply,
    `KnotHolonomy.ContractRevision20261025.NativeActualLocalNormalConnection.localNormalConnection_contDiffAt,
    `KnotHolonomy.ContractRevision20261025.NativeActualLocalNormalConnection.localNormalConnection_contDiffOn,
    `KnotHolonomy.ContractRevision20261025.NativeActualLocalNormalConnection.localNormalConnection_scalar_transition,
    `KnotHolonomy.ContractRevision20261025.NativeActualLocalNormalConnection.localNormalConnection_original_transition
  ] do
    if env.contains name then
      throwError "Actual partition connection declaration already has an owner: {name}"

namespace KnotHolonomy.ContractRevision20261025.NativeActualLocalNormalConnection

variable {K : Representative} {d : ImmersedDisk K}

/-- The original closed surface and the actual normalized target cover supply
the partition; no connection or desired cocycle certificate is requested. -/
theorem exists_actualNormalPartition (G : Completion.Geometry d) :
    letI := G.ambientCharts
    ∃ rho : SmoothPartitionOfUnity (Completion.Surface d) (𝓡 4)
        (Completion.Ambient d) (range (Completion.surfaceMap d)),
      rho.IsSubordinate (fun s => (givenNormalizedNormalCharts G s).chart.target) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.ambientT2
  letI := ambient_sigmaCompact G
  apply SmoothPartitionOfUnity.exists_isSubordinate (𝓡 4) G.surfaceClosed
    (fun s => (givenNormalizedNormalCharts G s).chart.target)
    (fun s => (givenNormalizedNormalCharts G s).chart.open_target)
  rintro _ ⟨s, rfl⟩
  exact mem_iUnion_of_mem s (givenNormalizedNormalCharts_cover G s)

def actualNormalPartition (G : Completion.Geometry d) :
    letI := G.ambientCharts
    SmoothPartitionOfUnity (Completion.Surface d) (𝓡 4)
      (Completion.Ambient d) (range (Completion.surfaceMap d)) :=
  Classical.choose (exists_actualNormalPartition G)

theorem actualNormalPartition_subordinate (G : Completion.Geometry d) :
    letI := G.ambientCharts
    (actualNormalPartition G).IsSubordinate
      (fun s => (givenNormalizedNormalCharts G s).chart.target) :=
  Classical.choose_spec (exists_actualNormalPartition G)

def axisPoint (G : Completion.Geometry d) (C : AdaptedNormalChart G)
    (x : Model 2) : Completion.Ambient d := C.chart (axisCoordinates x)

theorem axisPoint_contMDiffAt (G : Completion.Geometry d)
    (C : AdaptedNormalChart G) (x : Model 2)
    (hx : axisCoordinates x ∈ C.chart.source) :
    letI := G.ambientCharts
    ContMDiffAt 𝓘(ℝ, Model 2) (𝓡 4) ∞ (axisPoint G C) x := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  have ha : ContMDiffAt 𝓘(ℝ, Model 2) 𝓘(ℝ, Model 4) ∞ axisCoordinates x :=
    contMDiffAt_iff_contDiffAt.mpr axisInclusion.contDiff.contDiffAt
  exact (C.smooth.contMDiffAt (C.chart.open_source.mem_nhds hx)).comp x ha

theorem axisPoint_mem_surface (G : Completion.Geometry d)
    (C : AdaptedNormalChart G) (x : Model 2)
    (hx : axisCoordinates x ∈ C.chart.source) :
    axisPoint G C x ∈ range (Completion.surfaceMap d) := by
  obtain ⟨p, hp, hc⟩ := axis_surface_point_exists G C x hx
  refine ⟨p, ?_⟩
  have h := C.chart.right_inv hp
  rw [hc] at h
  exact h.symm

def partitionWeightAtAxis (G : Completion.Geometry d) (C : AdaptedNormalChart G)
    (t : Completion.Surface d) (x : Model 2) : ℝ :=
  actualNormalPartition G t (axisPoint G C x)

theorem partitionWeightAtAxis_contDiffAt (G : Completion.Geometry d)
    (C : AdaptedNormalChart G) (t : Completion.Surface d) (x : Model 2)
    (hx : axisCoordinates x ∈ C.chart.source) :
    ContDiffAt ℝ ∞ (partitionWeightAtAxis G C t) x := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  exact contMDiffAt_iff_contDiffAt.mp
    ((actualNormalPartition G t).contMDiff.contMDiffAt.comp x
      (axisPoint_contMDiffAt G C x hx))

def partitionActiveIndices (G : Completion.Geometry d) (C : AdaptedNormalChart G)
    (x : Model 2) : Finset (Completion.Surface d) := by
  letI := G.ambientCharts
  exact (actualNormalPartition G).finsupport (axisPoint G C x)

theorem mem_partitionActiveIndices (G : Completion.Geometry d)
    (C : AdaptedNormalChart G) (x : Model 2) (t : Completion.Surface d) :
    t ∈ partitionActiveIndices G C x ↔ partitionWeightAtAxis G C t x ≠ 0 := by
  letI := G.ambientCharts
  exact (actualNormalPartition G).mem_finsupport (axisPoint G C x)

theorem activeIndex_mem_target (G : Completion.Geometry d)
    (C : AdaptedNormalChart G) (x : Model 2) (t : Completion.Surface d)
    (ht : t ∈ partitionActiveIndices G C x) :
    C.chart (axisCoordinates x) ∈ (givenNormalizedNormalCharts G t).chart.target := by
  have hne := (mem_partitionActiveIndices G C x t).mp ht
  exact actualNormalPartition_subordinate G t
    (subset_closure (mem_support.mpr hne))

/-- A total CLM-valued function, whose proved smoothness is only on the actual
axis-source domain. The subsequent cutoff extension must preserve it there. -/
def localNormalConnection (G : Completion.Geometry d) (s : Completion.Surface d)
    (x : Model 2) : Model 2 →L[ℝ] ℝ :=
  ∑ t ∈ partitionActiveIndices G (givenNormalizedNormalCharts G s) x,
    partitionWeightAtAxis G (givenNormalizedNormalCharts G s) t x •
      actualTransitionRate G (givenNormalizedNormalCharts G s)
        (givenNormalizedNormalCharts G t) x

theorem localNormalConnection_apply (G : Completion.Geometry d)
    (s : Completion.Surface d) (x v : Model 2) :
    localNormalConnection G s x v =
      ∑ t ∈ partitionActiveIndices G (givenNormalizedNormalCharts G s) x,
        partitionWeightAtAxis G (givenNormalizedNormalCharts G s) t x *
          actualTransitionRate G (givenNormalizedNormalCharts G s)
            (givenNormalizedNormalCharts G t) x v := by
  classical
  simp only [localNormalConnection, sum_apply, smul_apply, smul_eq_mul]

/-- Local finiteness is used only through the actual continuous axis point
map at x. No continuity of that chart outside its source is needed. -/
theorem localNormalConnection_contDiffAt (G : Completion.Geometry d)
    (s : Completion.Surface d) (x : Model 2)
    (hx : axisCoordinates x ∈ (givenNormalizedNormalCharts G s).chart.source) :
    ContDiffAt ℝ ∞ (localNormalConnection G s) x := by
  classical
  letI := G.ambientCharts
  letI := G.ambientManifold
  let C := givenNormalizedNormalCharts G s
  let rho := actualNormalPartition G
  let p := axisPoint G C x
  let I := rho.fintsupport p
  have hpoint := axisPoint_contMDiffAt G C x hx
  have hfin : ∀ᶠ y in 𝓝 x, rho.finsupport (axisPoint G C y) ⊆ I :=
    hpoint.continuousAt.tendsto.eventually (rho.eventually_finsupport_subset p)
  have heq : localNormalConnection G s =ᶠ[𝓝 x]
      (fun y => ∑ t ∈ I, partitionWeightAtAxis G C t y •
        actualTransitionRate G C (givenNormalizedNormalCharts G t) y) := by
    filter_upwards [hfin] with y hy
    change (∑ t ∈ rho.finsupport (axisPoint G C y), partitionWeightAtAxis G C t y •
      actualTransitionRate G C (givenNormalizedNormalCharts G t) y) = _
    apply Finset.sum_subset hy
    intro t ht hnot
    have hzero : rho t (axisPoint G C y) = 0 := by
      by_contra h
      exact hnot ((rho.mem_finsupport (axisPoint G C y)).mpr h)
    change rho t (axisPoint G C y) • actualTransitionRate G C
      (givenNormalizedNormalCharts G t) y = 0
    rw [hzero, zero_smul]
  have hs : ContDiffAt ℝ ∞
      (fun y => ∑ t ∈ I, partitionWeightAtAxis G C t y •
        actualTransitionRate G C (givenNormalizedNormalCharts G t) y) x := by
    apply ContDiffAt.sum
    intro t ht
    have htarget : C.chart (axisCoordinates x) ∈
        (givenNormalizedNormalCharts G t).chart.target :=
      actualNormalPartition_subordinate G t ((rho.mem_fintsupport_iff p t).mp ht)
    exact (partitionWeightAtAxis_contDiffAt G C t x hx).smul
      (actualTransitionRate_contDiffAt G C (givenNormalizedNormalCharts G t) x hx htarget)
  exact hs.congr_of_eventuallyEq heq

theorem localNormalConnection_contDiffOn (G : Completion.Geometry d)
    (s : Completion.Surface d) :
    ContDiffOn ℝ ∞ (localNormalConnection G s)
      (actualChartAxisDomain G (givenNormalizedNormalCharts G s)) := by
  intro x hx
  exact (localNormalConnection_contDiffAt G s x hx).contDiffWithinAt

/-- The finite index set and all weights are evaluated at the same actual
ambient point on both sides of the original chart overlap. -/
theorem localNormalConnection_scalar_transition (G : Completion.Geometry d)
    (s t : Completion.Surface d) (x : Model 2)
    (hx : axisCoordinates x ∈ (givenNormalizedNormalCharts G s).chart.source)
    (hxy : (givenNormalizedNormalCharts G s).chart (axisCoordinates x) ∈
      (givenNormalizedNormalCharts G t).chart.target) (v : Model 2) :
    localNormalConnection G s x v =
      actualTransitionRate G (givenNormalizedNormalCharts G s)
          (givenNormalizedNormalCharts G t) x v +
        localNormalConnection G t
          (baseTransition G (givenNormalizedNormalCharts G s) (givenNormalizedNormalCharts G t) x)
          (fderiv ℝ (baseTransition G (givenNormalizedNormalCharts G s)
            (givenNormalizedNormalCharts G t)) x v) := by
  classical
  letI := G.ambientCharts
  let C := givenNormalizedNormalCharts G s
  let D := givenNormalizedNormalCharts G t
  let b := baseTransition G C D
  let I := partitionActiveIndices G C x
  have hpoint : axisPoint G D (b x) = axisPoint G C x :=
    baseTransition_overlap_point G C D x hx hxy
  have hindices : partitionActiveIndices G D (b x) = I := by
    change (actualNormalPartition G).finsupport (axisPoint G D (b x)) =
      (actualNormalPartition G).finsupport (axisPoint G C x)
    rw [hpoint]
  have hweight (r : Completion.Surface d) :
      partitionWeightAtAxis G D r (b x) = partitionWeightAtAxis G C r x := by
    change actualNormalPartition G r (axisPoint G D (b x)) =
      actualNormalPartition G r (axisPoint G C x)
    rw [hpoint]
  have htarget : localNormalConnection G t (b x) (fderiv ℝ b x v) =
      ∑ r ∈ I, partitionWeightAtAxis G C r x *
        actualTransitionRate G D (givenNormalizedNormalCharts G r) (b x)
          (fderiv ℝ b x v) := by
    rw [localNormalConnection_apply, hindices]
    apply Finset.sum_congr rfl
    intro r hr
    rw [hweight]
  have hsum : (∑ r ∈ I, partitionWeightAtAxis G C r x) = 1 :=
    (actualNormalPartition G).sum_finsupport (axisPoint G C x)
      (axisPoint_mem_surface G C x hx)
  change localNormalConnection G s x v = actualTransitionRate G C D x v +
    localNormalConnection G t (b x) (fderiv ℝ b x v)
  rw [htarget]
  calc
    localNormalConnection G s x v = ∑ r ∈ I, partitionWeightAtAxis G C r x *
        (actualTransitionRate G C D x v +
          actualTransitionRate G D (givenNormalizedNormalCharts G r) (b x)
            (fderiv ℝ b x v)) := by
      rw [localNormalConnection_apply]
      apply Finset.sum_congr rfl
      intro r hr
      rw [givenNormalized_rate_cocycle_apply G s t r x hx hxy
        (activeIndex_mem_target G C x r hr) v]
    _ = (∑ r ∈ I, partitionWeightAtAxis G C r x) * actualTransitionRate G C D x v +
        ∑ r ∈ I, partitionWeightAtAxis G C r x *
          actualTransitionRate G D (givenNormalizedNormalCharts G r) (b x)
            (fderiv ℝ b x v) := by
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro r hr
      ring
    _ = _ := by rw [hsum, one_mul]

/-- The complete original algebraic normal-connection law on every actual
overlap. Whole-Model2 smoothness is deliberately not asserted here. -/
theorem localNormalConnection_original_transition (G : Completion.Geometry d)
    (s t : Completion.Surface d) (x : Model 2)
    (hx : axisCoordinates x ∈ (givenNormalizedNormalCharts G s).chart.source)
    (hxy : (givenNormalizedNormalCharts G s).chart (axisCoordinates x) ∈
      (givenNormalizedNormalCharts G t).chart.target) :
    let g := normalTransition G (givenNormalizedNormalCharts G s) (givenNormalizedNormalCharts G t)
    let b := baseTransition G (givenNormalizedNormalCharts G s) (givenNormalizedNormalCharts G t)
    PositiveOrthogonal (g x) ∧ ∀ v w : Model 2,
      (fderiv ℝ g x v) w + localNormalConnection G t (b x) (fderiv ℝ b x v) •
          normalQuarterTurn (g x w) =
        localNormalConnection G s x v • g x (normalQuarterTurn w) := by
  refine ⟨givenNormalizedNormalCharts_transition_positiveOrthogonal G s t x hx hxy, ?_⟩
  intro v w
  rw [givenNormalized_rate_derivative G s t x hx hxy,
    ← givenNormalizedNormalCharts_transition_commutes_quarterTurn G s t x hx hxy w,
    ← add_smul, ← localNormalConnection_scalar_transition G s t x hx hxy v]

end KnotHolonomy.ContractRevision20261025.NativeActualLocalNormalConnection

end
end

/- Exact original body 04: KnotHolonomy.ContractRevision20261025.NativeNormalConnectionCutoffExtension -/
section

/-!
A constructive local-to-global extension for the ORIGINAL Model 2 connection
forms, followed by an actual open restriction of an original adapted chart.

The extension uses a genuine smooth bump whose topological support is contained
in the given open domain. It equals the given local form on a smaller positive
radius ball and is smooth on all of the original Model 2. No extension is an
input, and the existing Euclidean norm and continuous-linear-map space are used.

The chart restriction is the qualified restrOpen operation on the SAME G and
C. It retains the center surface point, whole surface equation, original
normal frame, original positive condition, and both actual transition functions
and their derivatives. Only the open domains shrink. Thus local connection
values can later be replaced by these global functions on the smaller overlap.

This source does not construct the weighted local connection forms, prove their
plus-sign compatibility law, produce a normal connection or joint Raw, or claim
the full 03.06 or any numbered 6-10 contract complete.
-/

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open Set Function Filter Manifold
open scoped Topology ContDiff Manifold
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDGeometry ASDNormalConventions
open KnotHolonomy.ContractRevision20261025.NativeAdaptedChartOrientationOperations

run_cmd do
  let env ← Lean.getEnv
  for name in #[
    `KnotHolonomy.ContractRevision20261025.NativeNormalConnectionCutoffExtension.exists_model2_bump_one_on_ball,
    `KnotHolonomy.ContractRevision20261025.NativeNormalConnectionCutoffExtension.cutoffOneForm,
    `KnotHolonomy.ContractRevision20261025.NativeNormalConnectionCutoffExtension.cutoffOneForm_contDiff,
    `KnotHolonomy.ContractRevision20261025.NativeNormalConnectionCutoffExtension.cutoffOneForm_tsupport_subset,
    `KnotHolonomy.ContractRevision20261025.NativeNormalConnectionCutoffExtension.cutoffOneForm_hasCompactSupport,
    `KnotHolonomy.ContractRevision20261025.NativeNormalConnectionCutoffExtension.cutoffOneForm_eqOn,
    `KnotHolonomy.ContractRevision20261025.NativeNormalConnectionCutoffExtension.exists_global_model2_oneForm_extension,
    `KnotHolonomy.ContractRevision20261025.NativeNormalConnectionCutoffExtension.baseBallDomain,
    `KnotHolonomy.ContractRevision20261025.NativeNormalConnectionCutoffExtension.baseBallDomain_isOpen,
    `KnotHolonomy.ContractRevision20261025.NativeNormalConnectionCutoffExtension.baseBallRestrictedChart,
    `KnotHolonomy.ContractRevision20261025.NativeNormalConnectionCutoffExtension.baseBallRestrictedChart_source,
    `KnotHolonomy.ContractRevision20261025.NativeNormalConnectionCutoffExtension.baseBallRestrictedChart_target,
    `KnotHolonomy.ContractRevision20261025.NativeNormalConnectionCutoffExtension.baseBallRestrictedChart_apply,
    `KnotHolonomy.ContractRevision20261025.NativeNormalConnectionCutoffExtension.baseBallRestrictedChart_symm_apply,
    `KnotHolonomy.ContractRevision20261025.NativeNormalConnectionCutoffExtension.baseBallRestrictedChart_frame,
    `KnotHolonomy.ContractRevision20261025.NativeNormalConnectionCutoffExtension.baseBallRestrictedChart_positive,
    `KnotHolonomy.ContractRevision20261025.NativeNormalConnectionCutoffExtension.baseBallRestrictedChart_cover_center,
    `KnotHolonomy.ContractRevision20261025.NativeNormalConnectionCutoffExtension.baseBallRestrictedChart_axis_source_iff,
    `KnotHolonomy.ContractRevision20261025.NativeNormalConnectionCutoffExtension.baseTransition_baseBallRestrictedChart,
    `KnotHolonomy.ContractRevision20261025.NativeNormalConnectionCutoffExtension.normalTransition_baseBallRestrictedChart,
    `KnotHolonomy.ContractRevision20261025.NativeNormalConnectionCutoffExtension.baseTransition_derivative_baseBallRestrictedChart,
    `KnotHolonomy.ContractRevision20261025.NativeNormalConnectionCutoffExtension.normalTransition_derivative_baseBallRestrictedChart,
    `KnotHolonomy.ContractRevision20261025.NativeNormalConnectionCutoffExtension.extended_forms_equal_on_restricted_overlap,
    `KnotHolonomy.ContractRevision20261025.NativeNormalConnectionCutoffExtension.exists_global_extension_on_baseBallRestrictedChart
  ] do
    if env.contains name then
      throwError "Normal connection cutoff extension declaration already has an owner: {name}"

namespace KnotHolonomy.ContractRevision20261025.NativeNormalConnectionCutoffExtension

/-- A genuine smooth bump, equal to one on a smaller ball, with its entire
topological support inside the given open set. -/
theorem exists_model2_bump_one_on_ball (U : Set (Model 2)) (hU : IsOpen U)
    (x : Model 2) (hx : x ∈ U) :
    ∃ (r : ℝ) (χ : Model 2 → ℝ), 0 < r ∧ Metric.ball x r ⊆ U ∧
      ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ U ∧
      EqOn χ (fun _ => 1) (Metric.ball x r) := by
  obtain ⟨ε, hε, hclosed⟩ : ∃ ε, 0 < ε ∧ Metric.closedBall x ε ⊆ U :=
    Metric.nhds_basis_closedBall.mem_iff.1 (hU.mem_nhds hx)
  let χ : ContDiffBump x := {
    rIn := ε / 2
    rOut := ε
    rIn_pos := half_pos hε
    rIn_lt_rOut := half_lt_self hε
  }
  refine ⟨ε / 2, χ, half_pos hε, ?_, χ.contDiff, χ.hasCompactSupport, ?_, ?_⟩
  · exact (Metric.ball_subset_ball (half_lt_self hε).le).trans
      (Metric.ball_subset_closedBall.trans hclosed)
  · rw [χ.tsupport_eq]
    exact hclosed
  · intro y hy
    exact χ.one_of_mem_closedBall (Metric.ball_subset_closedBall hy)

/-- Multiply the same CLM-valued local one-form by the real bump. -/
def cutoffOneForm (χ : Model 2 → ℝ)
    (f : Model 2 → Model 2 →L[ℝ] ℝ) : Model 2 → Model 2 →L[ℝ] ℝ :=
  fun y => χ y • f y

/-- Outside the open domain the bump is zero on a neighborhood, so no
regularity of the arbitrary original total function f there is needed. -/
theorem cutoffOneForm_contDiff (U : Set (Model 2)) (hU : IsOpen U)
    (χ : Model 2 → ℝ) (hχ : ContDiff ℝ ∞ χ) (hsupport : tsupport χ ⊆ U)
    (f : Model 2 → Model 2 →L[ℝ] ℝ) (hf : ContDiffOn ℝ ∞ f U) :
    ContDiff ℝ ∞ (cutoffOneForm χ f) := by
  rw [contDiff_iff_contDiffAt]
  intro y
  by_cases hy : y ∈ U
  · exact hχ.contDiffAt.smul (hf.contDiffAt (hU.mem_nhds hy))
  · have hyχ : y ∉ tsupport χ := fun h => hy (hsupport h)
    have hz : χ =ᶠ[𝓝 y] 0 := notMem_tsupport_iff_eventuallyEq.mp hyχ
    have he : cutoffOneForm χ f =ᶠ[𝓝 y] (fun _ => 0) := by
      filter_upwards [hz] with z hz
      change χ z • f z = 0
      rw [show χ z = 0 from hz, zero_smul]
    exact (contDiffAt_const : ContDiffAt ℝ ∞
      (fun _ : Model 2 => (0 : Model 2 →L[ℝ] ℝ)) y).congr_of_eventuallyEq he

theorem cutoffOneForm_tsupport_subset (χ : Model 2 → ℝ)
    (f : Model 2 → Model 2 →L[ℝ] ℝ) :
    tsupport (cutoffOneForm χ f) ⊆ tsupport χ :=
  tsupport_smul_subset_left χ f

theorem cutoffOneForm_hasCompactSupport (χ : Model 2 → ℝ)
    (f : Model 2 → Model 2 →L[ℝ] ℝ) (hχ : HasCompactSupport χ) :
    HasCompactSupport (cutoffOneForm χ f) :=
  hχ.smul_right

theorem cutoffOneForm_eqOn (χ : Model 2 → ℝ)
    (f : Model 2 → Model 2 →L[ℝ] ℝ) (V : Set (Model 2))
    (hχ : EqOn χ (fun _ => 1) V) : EqOn (cutoffOneForm χ f) f V := by
  intro y hy
  change χ y • f y = f y
  rw [hχ hy, one_smul]

/-- The global Model 2 extension required by the original normalConnections
field, with equality on an explicitly smaller positive-radius ball. -/
theorem exists_global_model2_oneForm_extension (U : Set (Model 2)) (hU : IsOpen U)
    (x : Model 2) (hx : x ∈ U) (f : Model 2 → Model 2 →L[ℝ] ℝ)
    (hf : ContDiffOn ℝ ∞ f U) :
    ∃ (r : ℝ) (A : Model 2 → Model 2 →L[ℝ] ℝ),
      0 < r ∧ Metric.ball x r ⊆ U ∧ ContDiff ℝ ∞ A ∧
      EqOn A f (Metric.ball x r) ∧ HasCompactSupport A ∧ tsupport A ⊆ U := by
  obtain ⟨r, χ, hr, hball, hχ, hcompact, hsupport, hone⟩ :=
    exists_model2_bump_one_on_ball U hU x hx
  exact ⟨r, cutoffOneForm χ f, hr, hball,
    cutoffOneForm_contDiff U hU χ hχ hsupport f hf,
    cutoffOneForm_eqOn χ f (Metric.ball x r) hone,
    cutoffOneForm_hasCompactSupport χ f hcompact,
    (cutoffOneForm_tsupport_subset χ f).trans hsupport⟩

variable {K : Representative} {d : ImmersedDisk K}

/-- The original base coordinates, with no change of norm or chart map. -/
def baseBallDomain (x : Model 2) (r : ℝ) : Set (Model 4) :=
  baseCoordinates ⁻¹' Metric.ball x r

theorem baseBallDomain_isOpen (x : Model 2) (r : ℝ) :
    IsOpen (baseBallDomain x r) := by
  apply Metric.isOpen_ball.preimage
  exact NativeNormalAngularCartan.baseProjection.continuous.congr
    NativeNormalAngularCartan.baseProjection_apply

/-- Reuse the qualified actual open restriction; no alternate chart model. -/
def baseBallRestrictedChart (G : Completion.Geometry d) (C : AdaptedNormalChart G)
    (x : Model 2) (r : ℝ) : AdaptedNormalChart G :=
  restrictNormalChart G C (baseBallDomain x r) (baseBallDomain_isOpen x r)

theorem baseBallRestrictedChart_source (G : Completion.Geometry d)
    (C : AdaptedNormalChart G) (x : Model 2) (r : ℝ) :
    (baseBallRestrictedChart G C x r).chart.source =
      C.chart.source ∩ baseCoordinates ⁻¹' Metric.ball x r := rfl

theorem baseBallRestrictedChart_target (G : Completion.Geometry d)
    (C : AdaptedNormalChart G) (x : Model 2) (r : ℝ) :
    (baseBallRestrictedChart G C x r).chart.target = C.chart.target ∩
      (fun q => baseCoordinates (C.chart.symm q)) ⁻¹' Metric.ball x r := rfl

theorem baseBallRestrictedChart_apply (G : Completion.Geometry d)
    (C : AdaptedNormalChart G) (x : Model 2) (r : ℝ) (z : Model 4) :
    (baseBallRestrictedChart G C x r).chart z = C.chart z := rfl

theorem baseBallRestrictedChart_symm_apply (G : Completion.Geometry d)
    (C : AdaptedNormalChart G) (x : Model 2) (r : ℝ) (q : Completion.Ambient d) :
    (baseBallRestrictedChart G C x r).chart.symm q = C.chart.symm q := rfl

theorem baseBallRestrictedChart_frame (G : Completion.Geometry d)
    (C : AdaptedNormalChart G) (x : Model 2) (r : ℝ)
    (p : Completion.Surface d) (i : Fin 2) :
    letI := G.ambientCharts
    chartNormalFrame G (baseBallRestrictedChart G C x r) p i =
      chartNormalFrame G C p i := rfl

theorem baseBallRestrictedChart_positive (G : Completion.Geometry d)
    (C : AdaptedNormalChart G) (x : Model 2) (r : ℝ)
    (hC : PositiveNormalChartCondition G C) :
    PositiveNormalChartCondition G (baseBallRestrictedChart G C x r) :=
  restrictNormalChart_positive G C (baseBallDomain x r) (baseBallDomain_isOpen x r) hC

theorem baseBallRestrictedChart_cover_center (G : Completion.Geometry d)
    (C : AdaptedNormalChart G) (p : Completion.Surface d)
    (hp : Completion.surfaceMap d p ∈ C.chart.target) (r : ℝ) (hr : 0 < r) :
    Completion.surfaceMap d p ∈ (baseBallRestrictedChart G C
      (baseCoordinates (C.chart.symm (Completion.surfaceMap d p))) r).chart.target :=
  ⟨hp, Metric.mem_ball_self hr⟩

theorem baseBallRestrictedChart_axis_source_iff (G : Completion.Geometry d)
    (C : AdaptedNormalChart G) (x : Model 2) (r : ℝ) (y : Model 2) :
    axisCoordinates y ∈ (baseBallRestrictedChart G C x r).chart.source ↔
      axisCoordinates y ∈ C.chart.source ∧ y ∈ Metric.ball x r := by
  have hy : baseCoordinates (axisCoordinates y) = y := by
    apply PiLp.ext
    intro i
    fin_cases i <;> simp [NativeNormalMeridianPaths.base_formula,
      NativeNormalMeridianPaths.axis_formula, EuclideanSpace.basisFun_apply]
  change (axisCoordinates y ∈ C.chart.source ∧
    baseCoordinates (axisCoordinates y) ∈ Metric.ball x r) ↔ _
  rw [hy]

/-- Both globally defined transition functions retain their original maps. -/
theorem baseTransition_baseBallRestrictedChart (G : Completion.Geometry d)
    (C D : AdaptedNormalChart G) (x y : Model 2) (r s : ℝ) :
    baseTransition G (baseBallRestrictedChart G C x r) (baseBallRestrictedChart G D y s) =
      baseTransition G C D := rfl

theorem normalTransition_baseBallRestrictedChart (G : Completion.Geometry d)
    (C D : AdaptedNormalChart G) (x y : Model 2) (r s : ℝ) :
    normalTransition G (baseBallRestrictedChart G C x r) (baseBallRestrictedChart G D y s) =
      normalTransition G C D := rfl

theorem baseTransition_derivative_baseBallRestrictedChart (G : Completion.Geometry d)
    (C D : AdaptedNormalChart G) (x y : Model 2) (r s : ℝ) :
    fderiv ℝ (baseTransition G
      (baseBallRestrictedChart G C x r) (baseBallRestrictedChart G D y s)) =
      fderiv ℝ (baseTransition G C D) := rfl

theorem normalTransition_derivative_baseBallRestrictedChart (G : Completion.Geometry d)
    (C D : AdaptedNormalChart G) (x y : Model 2) (r s : ℝ) :
    fderiv ℝ (normalTransition G
      (baseBallRestrictedChart G C x r) (baseBallRestrictedChart G D y s)) =
      fderiv ℝ (normalTransition G C D) := rfl

/-- The actual restricted overlap puts both connection arguments inside the
two equality balls. No connection equation is assumed or asserted here. -/
theorem extended_forms_equal_on_restricted_overlap (G : Completion.Geometry d)
    (C D : AdaptedNormalChart G) (c e : Model 2) (r s : ℝ)
    (a b A B : Model 2 → Model 2 →L[ℝ] ℝ)
    (hA : EqOn A a (Metric.ball c r)) (hB : EqOn B b (Metric.ball e s))
    (x : Model 2)
    (hx : axisCoordinates x ∈ (baseBallRestrictedChart G C c r).chart.source)
    (hCD : (baseBallRestrictedChart G C c r).chart (axisCoordinates x) ∈
      (baseBallRestrictedChart G D e s).chart.target) :
    A x = a x ∧ B (baseTransition G C D x) = b (baseTransition G C D x) := by
  constructor
  · exact hA ((baseBallRestrictedChart_axis_source_iff G C c r x).mp hx).2
  · exact hB hCD.2

/-- At any retained actual surface center, the local smooth form has a global
extension agreeing at every base coordinate in the smaller actual chart. -/
theorem exists_global_extension_on_baseBallRestrictedChart (G : Completion.Geometry d)
    (C : AdaptedNormalChart G) (p : Completion.Surface d)
    (hp : Completion.surfaceMap d p ∈ C.chart.target)
    (U : Set (Model 2)) (hU : IsOpen U)
    (hx : baseCoordinates (C.chart.symm (Completion.surfaceMap d p)) ∈ U)
    (f : Model 2 → Model 2 →L[ℝ] ℝ) (hf : ContDiffOn ℝ ∞ f U) :
    let x := baseCoordinates (C.chart.symm (Completion.surfaceMap d p))
    ∃ (r : ℝ) (A : Model 2 → Model 2 →L[ℝ] ℝ),
      0 < r ∧ Metric.ball x r ⊆ U ∧ ContDiff ℝ ∞ A ∧
      EqOn A f (Metric.ball x r) ∧ HasCompactSupport A ∧ tsupport A ⊆ U ∧
      Completion.surfaceMap d p ∈ (baseBallRestrictedChart G C x r).chart.target ∧
      ∀ z ∈ (baseBallRestrictedChart G C x r).chart.source,
        A (baseCoordinates z) = f (baseCoordinates z) := by
  let x := baseCoordinates (C.chart.symm (Completion.surfaceMap d p))
  obtain ⟨r, A, hr, hball, hA, heq, hcompact, hsupport⟩ :=
    exists_global_model2_oneForm_extension U hU x hx f hf
  refine ⟨r, A, hr, hball, hA, heq, hcompact, hsupport,
    baseBallRestrictedChart_cover_center G C p hp r hr, ?_⟩
  intro z hz
  exact heq hz.2

end KnotHolonomy.ContractRevision20261025.NativeNormalConnectionCutoffExtension

end
end

/- Exact original body 05: KnotHolonomy.ContractRevision20261025.NativeActualCompatibleNormalConnection -/
section

/-!
Whole-Model2 smooth normal connections for the SAME actual given geometry.

The weighted local form is extended from the genuine axis-source domain at
each chart's actual surface center. The chart is restricted to the smaller
base-coordinate ball on which that extension equals the local form. Every
surface center is retained, the original positive chart condition is retained,
and the ORIGINAL normal/base transition functions and their derivatives are
literally unchanged. Both connection values on each new overlap lie in their
respective equality balls, so the already derived original plus-sign law
passes to the globally smooth forms.

The final MetricData operation retains its actual metric and surfaceMetrics
fields and supplies the new covering positive charts and smooth compatible
connection fields. ProductEndNormalForm is consequently unchanged. The actual
cone tensor equality is NOT proved or assumed. In particular this source does
not construct a tubular map, compatible cone metric, reference connection,
normal reduction, Thom form or joint Raw, and does not assert the full contract.
-/

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open Set Function
open scoped Topology ContDiff Manifold
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDGeometry ASDNormalConventions
open KnotHolonomy.ContractRevision20261025.NativeActualNormalizedNormalCharts
open KnotHolonomy.ContractRevision20261025.NativeActualNormalGramNormalizer
open KnotHolonomy.ContractRevision20261025.NativeActualNormalGramSmooth
open KnotHolonomy.ContractRevision20261025.NativeActualLocalNormalConnection
open KnotHolonomy.ContractRevision20261025.NativeNormalConnectionCutoffExtension

run_cmd do
  let env ← Lean.getEnv
  for name in #[
    `KnotHolonomy.ContractRevision20261025.NativeActualCompatibleNormalConnection.normalConnectionCenter,
    `KnotHolonomy.ContractRevision20261025.NativeActualCompatibleNormalConnection.exists_normalConnectionExtension,
    `KnotHolonomy.ContractRevision20261025.NativeActualCompatibleNormalConnection.normalConnectionExtension,
    `KnotHolonomy.ContractRevision20261025.NativeActualCompatibleNormalConnection.normalConnectionExtension_spec,
    `KnotHolonomy.ContractRevision20261025.NativeActualCompatibleNormalConnection.givenCompatibleNormalCharts,
    `KnotHolonomy.ContractRevision20261025.NativeActualCompatibleNormalConnection.givenCompatibleNormalConnections,
    `KnotHolonomy.ContractRevision20261025.NativeActualCompatibleNormalConnection.givenCompatibleNormalCharts_cover,
    `KnotHolonomy.ContractRevision20261025.NativeActualCompatibleNormalConnection.givenCompatibleNormalCharts_positive,
    `KnotHolonomy.ContractRevision20261025.NativeActualCompatibleNormalConnection.givenCompatibleNormalConnections_contDiff,
    `KnotHolonomy.ContractRevision20261025.NativeActualCompatibleNormalConnection.givenCompatibleNormalConnections_original_transition,
    `KnotHolonomy.ContractRevision20261025.NativeActualCompatibleNormalConnection.withCompatibleNormalConnection,
    `KnotHolonomy.ContractRevision20261025.NativeActualCompatibleNormalConnection.withCompatibleNormalConnection_metric,
    `KnotHolonomy.ContractRevision20261025.NativeActualCompatibleNormalConnection.withCompatibleNormalConnection_surfaceMetrics,
    `KnotHolonomy.ContractRevision20261025.NativeActualCompatibleNormalConnection.withCompatibleNormalConnection_cover_and_smooth,
    `KnotHolonomy.ContractRevision20261025.NativeActualCompatibleNormalConnection.withCompatibleNormalConnection_positive_compatibility,
    `KnotHolonomy.ContractRevision20261025.NativeActualCompatibleNormalConnection.withCompatibleNormalConnection_productEnd_iff
  ] do
    if env.contains name then
      throwError "Actual compatible normal connection declaration already has an owner: {name}"

namespace KnotHolonomy.ContractRevision20261025.NativeActualCompatibleNormalConnection

variable {K : Representative} {d : ImmersedDisk K}

def normalConnectionCenter (G : Completion.Geometry d) (s : Completion.Surface d) :
    Model 2 :=
  baseCoordinates ((givenNormalizedNormalCharts G s).chart.symm (Completion.surfaceMap d s))

/-- The actual given center is in the actual axis-source domain, so the
constructed bump extension applies without any supplied extension or law. -/
theorem exists_normalConnectionExtension (G : Completion.Geometry d)
    (s : Completion.Surface d) :
    ∃ e : ℝ × (Model 2 → Model 2 →L[ℝ] ℝ),
      0 < e.1 ∧
      Metric.ball (normalConnectionCenter G s) e.1 ⊆
        actualChartAxisDomain G (givenNormalizedNormalCharts G s) ∧
      ContDiff ℝ ∞ e.2 ∧
      EqOn e.2 (localNormalConnection G s) (Metric.ball (normalConnectionCenter G s) e.1) ∧
      HasCompactSupport e.2 ∧
      tsupport e.2 ⊆ actualChartAxisDomain G (givenNormalizedNormalCharts G s) := by
  let C := givenNormalizedNormalCharts G s
  have hx : normalConnectionCenter G s ∈ actualChartAxisDomain G C :=
    surfaceBase_mem_axisDomain G C s (givenNormalizedNormalCharts_cover G s)
  obtain ⟨r, A, hr, hball, hA, heq, hcompact, hsupport⟩ :=
    exists_global_model2_oneForm_extension (actualChartAxisDomain G C)
      (actualChartAxisDomain_isOpen G C) (normalConnectionCenter G s) hx
      (localNormalConnection G s) (localNormalConnection_contDiffOn G s)
  exact ⟨(r, A), hr, hball, hA, heq, hcompact, hsupport⟩

def normalConnectionExtension (G : Completion.Geometry d) (s : Completion.Surface d) :
    ℝ × (Model 2 → Model 2 →L[ℝ] ℝ) :=
  Classical.choose (exists_normalConnectionExtension G s)

theorem normalConnectionExtension_spec (G : Completion.Geometry d)
    (s : Completion.Surface d) :
    let e := normalConnectionExtension G s
    0 < e.1 ∧
      Metric.ball (normalConnectionCenter G s) e.1 ⊆
        actualChartAxisDomain G (givenNormalizedNormalCharts G s) ∧
      ContDiff ℝ ∞ e.2 ∧
      EqOn e.2 (localNormalConnection G s) (Metric.ball (normalConnectionCenter G s) e.1) ∧
      HasCompactSupport e.2 ∧
      tsupport e.2 ⊆ actualChartAxisDomain G (givenNormalizedNormalCharts G s) :=
  Classical.choose_spec (exists_normalConnectionExtension G s)

def givenCompatibleNormalCharts (G : Completion.Geometry d) :
    Completion.Surface d → AdaptedNormalChart G :=
  fun s => baseBallRestrictedChart G (givenNormalizedNormalCharts G s)
    (normalConnectionCenter G s) (normalConnectionExtension G s).1

def givenCompatibleNormalConnections (G : Completion.Geometry d) :
    Completion.Surface d → Model 2 → Model 2 →L[ℝ] ℝ :=
  fun s => (normalConnectionExtension G s).2

theorem givenCompatibleNormalCharts_cover (G : Completion.Geometry d)
    (s : Completion.Surface d) :
    Completion.surfaceMap d s ∈ (givenCompatibleNormalCharts G s).chart.target :=
  baseBallRestrictedChart_cover_center G (givenNormalizedNormalCharts G s) s
    (givenNormalizedNormalCharts_cover G s) (normalConnectionExtension G s).1
    (normalConnectionExtension_spec G s).1

theorem givenCompatibleNormalCharts_positive (G : Completion.Geometry d)
    (s : Completion.Surface d) :
    PositiveNormalChartCondition G (givenCompatibleNormalCharts G s) :=
  baseBallRestrictedChart_positive G (givenNormalizedNormalCharts G s)
    (normalConnectionCenter G s) (normalConnectionExtension G s).1
    (givenNormalizedNormalCharts_positive G s)

theorem givenCompatibleNormalConnections_contDiff (G : Completion.Geometry d)
    (s : Completion.Surface d) :
    ContDiff ℝ ∞ (givenCompatibleNormalConnections G s) :=
  (normalConnectionExtension_spec G s).2.2.1

/-- Both arguments of the extended forms are inside their actual equality
balls. The chart maps, g, b and their full derivative functions are unchanged. -/
theorem givenCompatibleNormalConnections_original_transition (G : Completion.Geometry d)
    (s t : Completion.Surface d) (x : Model 2)
    (hx : axisCoordinates x ∈ (givenCompatibleNormalCharts G s).chart.source)
    (hxy : (givenCompatibleNormalCharts G s).chart (axisCoordinates x) ∈
      (givenCompatibleNormalCharts G t).chart.target) :
    let g := normalTransition G (givenCompatibleNormalCharts G s) (givenCompatibleNormalCharts G t)
    let b := baseTransition G (givenCompatibleNormalCharts G s) (givenCompatibleNormalCharts G t)
    PositiveOrthogonal (g x) ∧ ∀ v w : Model 2,
      (fderiv ℝ g x v) w +
        givenCompatibleNormalConnections G t (b x) (fderiv ℝ b x v) •
          normalQuarterTurn (g x w) =
        givenCompatibleNormalConnections G s x v • g x (normalQuarterTurn w) := by
  let C := givenNormalizedNormalCharts G s
  let D := givenNormalizedNormalCharts G t
  let es := normalConnectionExtension G s
  let et := normalConnectionExtension G t
  change axisCoordinates x ∈
    (baseBallRestrictedChart G C (normalConnectionCenter G s) es.1).chart.source at hx
  change (baseBallRestrictedChart G C (normalConnectionCenter G s) es.1).chart
      (axisCoordinates x) ∈
    (baseBallRestrictedChart G D (normalConnectionCenter G t) et.1).chart.target at hxy
  have hxold : axisCoordinates x ∈ C.chart.source :=
    ((baseBallRestrictedChart_axis_source_iff G C (normalConnectionCenter G s) es.1 x).mp hx).1
  have hxyold : C.chart (axisCoordinates x) ∈ D.chart.target := hxy.1
  have hlocal := localNormalConnection_original_transition G s t x hxold hxyold
  have hvalues := extended_forms_equal_on_restricted_overlap G C D
    (normalConnectionCenter G s) (normalConnectionCenter G t) es.1 et.1
    (localNormalConnection G s) (localNormalConnection G t) es.2 et.2
    (normalConnectionExtension_spec G s).2.2.2.1
    (normalConnectionExtension_spec G t).2.2.2.1 x hx hxy
  change PositiveOrthogonal (normalTransition G C D x) ∧ ∀ v w : Model 2,
    (fderiv ℝ (normalTransition G C D) x v) w +
      et.2 (baseTransition G C D x) (fderiv ℝ (baseTransition G C D) x v) •
        normalQuarterTurn (normalTransition G C D x w) =
      es.2 x v • normalTransition G C D x (normalQuarterTurn w)
  refine ⟨hlocal.1, ?_⟩
  intro v w
  rw [hvalues.1, hvalues.2]
  exact hlocal.2 v w

/-- Supply only the actual chart and connection fields. Retain the given
metric and every given base metric; no cone metric agreement is inferred. -/
def withCompatibleNormalConnection (G : Completion.Geometry d) (D : MetricData G) :
    MetricData G where
  metric := D.metric
  normalCharts := givenCompatibleNormalCharts G
  surfaceMetrics := D.surfaceMetrics
  normalConnections := givenCompatibleNormalConnections G

theorem withCompatibleNormalConnection_metric (G : Completion.Geometry d) (D : MetricData G) :
    (withCompatibleNormalConnection G D).metric = D.metric := rfl

theorem withCompatibleNormalConnection_surfaceMetrics (G : Completion.Geometry d)
    (D : MetricData G) :
    (withCompatibleNormalConnection G D).surfaceMetrics = D.surfaceMetrics := rfl

/-- Exactly the covering and whole-Model2 smoothness conjuncts of the original
ConeNormalForm. Its actual tensor-equality conjunct remains a separate task. -/
theorem withCompatibleNormalConnection_cover_and_smooth (G : Completion.Geometry d)
    (D : MetricData G) :
    (∀ s : Completion.Surface d,
      Completion.surfaceMap d s ∈ ((withCompatibleNormalConnection G D).normalCharts s).chart.target) ∧
    (∀ s : Completion.Surface d,
      ContDiff ℝ ∞ ((withCompatibleNormalConnection G D).normalConnections s)) :=
  ⟨givenCompatibleNormalCharts_cover G, givenCompatibleNormalConnections_contDiff G⟩

/-- The original PositiveNormalConvention geometry predicates on the actual
constructed fields. No joint Raw or its remaining GeometryConditions is claimed. -/
theorem withCompatibleNormalConnection_positive_compatibility (G : Completion.Geometry d)
    (D : MetricData G) :
    (∀ s, PositiveNormalChartCondition G ((withCompatibleNormalConnection G D).normalCharts s)) ∧
      NormalConnectionCompatibility G (withCompatibleNormalConnection G D) := by
  refine ⟨givenCompatibleNormalCharts_positive G, ?_⟩
  intro s t x hx hxy
  exact givenCompatibleNormalConnections_original_transition G s t x hx hxy

/-- The literal product-end predicate depends on the retained metric field,
so the operation preserves that same original predicate in both directions. -/
theorem withCompatibleNormalConnection_productEnd_iff (G : Completion.Geometry d)
    (ν : ℕ) (D : MetricData G) :
    ProductEndNormalForm G ν (withCompatibleNormalConnection G D) ↔
      ProductEndNormalForm G ν D := Iff.rfl

end KnotHolonomy.ContractRevision20261025.NativeActualCompatibleNormalConnection

end
end
end

/- Frozen source body 02: KnotHolonomy.ContractRevision20261025.NativeActualNormalBundleTransitions -/
section

/-!
Smooth actual quotient-normal transitions as functions of the SAME surface.

The original normalTransition is already smooth in its actual base coordinate.
The qualified inverse-chart surface coordinates now transport that result to
the original completed surface and the actual target-preimage overlap. This
is the smooth coefficient supplier needed by VectorBundleCore.IsContMDiff (or
by a VectorPrebundle on the actual quotient fibers). It assumes no desired
transition law, orthogonality, tubular map, extra chart cover or tangent norm.

This source constructs neither a new bundle nor a map of a normal neighborhood
to the ambient manifold. Off-axis fiber-linear changes, injectivity on a whole
normal neighborhood and agreement with the prescribed original ends remain
separate construction obligations.
-/

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open Set Function
open scoped Topology ContDiff Manifold
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDGeometry ASDNormalConventions
open KnotHolonomy.ContractRevision20261025.NativeActualSurfaceCoordinateDerivative
open KnotHolonomy.ContractRevision20261025.NativeActualNormalQuotientCoordinates
open KnotHolonomy.ContractRevision20261025.NativeNormalCurvatureTensor

run_cmd do
  let env ← Lean.getEnv
  for name in #[
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalBundleTransitions.surfaceBaseCoordinates_contMDiffAt,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalBundleTransitions.surfaceNormalTransition_contMDiffAt,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalBundleTransitions.surfaceNormalTransition_contMDiffOn
  ] do
    if env.contains name then
      throwError "Actual normal-bundle coefficient declaration already has an owner: {name}"

namespace KnotHolonomy.ContractRevision20261025.NativeActualNormalBundleTransitions

variable {K : Representative} {d : ImmersedDisk K}

/-- The base coordinate is obtained from the same actual inverse chart and
same surface map; it is smooth at every point of its actual domain. -/
theorem surfaceBaseCoordinates_contMDiffAt (G : Completion.Geometry d)
    (C : AdaptedNormalChart G) (p : Completion.Surface d)
    (hp : Completion.surfaceMap d p ∈ C.chart.target) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    ContMDiffAt (𝓡 2) 𝓘(ℝ, Model 2) ∞
      (fun q => baseCoordinates (surfaceCoordinates G C q)) p := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  have hb : ContDiff ℝ ∞ baseCoordinates := by
    have h := NativeNormalAngularCartan.baseProjection.contDiff (n := ∞)
    have he : (⇑NativeNormalAngularCartan.baseProjection : Model 4 → Model 2) =
        baseCoordinates := funext NativeNormalAngularCartan.baseProjection_apply
    rw [he] at h
    exact h
  exact hb.contMDiff.contMDiffAt.comp p (surfaceCoordinates_smoothAt G C p hp)

/-- A smooth coefficient at an actual surface overlap. The coordinate used
by the source chart is proved to lie in the actual source axis, and its actual
image is the same surface point in the target chart. -/
theorem surfaceNormalTransition_contMDiffAt (G : Completion.Geometry d)
    (C D : AdaptedNormalChart G) (p : Completion.Surface d)
    (hpC : Completion.surfaceMap d p ∈ C.chart.target)
    (hpD : Completion.surfaceMap d p ∈ D.chart.target) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    ContMDiffAt (𝓡 2) 𝓘(ℝ, Model 2 →L[ℝ] Model 2) ∞
      (fun q => normalTransition G C D (baseCoordinates (surfaceCoordinates G C q))) p := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  let x := baseCoordinates (surfaceCoordinates G C p)
  have haxis : axisCoordinates x = surfaceCoordinates G C p :=
    surfaceCoordinates_axis_base G C p hpC
  have hx : axisCoordinates x ∈ C.chart.source := by
    rw [haxis]
    exact C.chart.map_target hpC
  have hpoint : C.chart (axisCoordinates x) = Completion.surfaceMap d p := by
    rw [haxis]
    exact C.chart.right_inv hpC
  have hy : C.chart (axisCoordinates x) ∈ D.chart.target := by
    rw [hpoint]
    exact hpD
  have hg : ContMDiffAt 𝓘(ℝ, Model 2) 𝓘(ℝ, Model 2 →L[ℝ] Model 2) ∞
      (normalTransition G C D) x :=
    contMDiffAt_iff_contDiffAt.mpr (normalTransition_smoothAt G C D x hx hy)
  exact ContMDiffAt.comp (I := 𝓡 2) (I' := 𝓘(ℝ, Model 2))
    (I'' := 𝓘(ℝ, Model 2 →L[ℝ] Model 2))
    (f := fun q : Completion.Surface d => baseCoordinates (surfaceCoordinates G C q))
    (g := normalTransition G C D) p hg
    (surfaceBaseCoordinates_contMDiffAt G C p hpC)

/-- Smoothness on the literal intersection of the two original target
preimages, in the exact coefficient carrier required by a smooth bundle core. -/
theorem surfaceNormalTransition_contMDiffOn (G : Completion.Geometry d)
    (C D : AdaptedNormalChart G) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    ContMDiffOn (𝓡 2) 𝓘(ℝ, Model 2 →L[ℝ] Model 2) ∞
      (fun p => normalTransition G C D (baseCoordinates (surfaceCoordinates G C p)))
      (((Completion.surfaceMap d) ⁻¹' C.chart.target) ∩
        ((Completion.surfaceMap d) ⁻¹' D.chart.target)) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  intro p hp
  exact (surfaceNormalTransition_contMDiffAt G C D p hp.1 hp.2).contMDiffWithinAt

end KnotHolonomy.ContractRevision20261025.NativeActualNormalBundleTransitions

end
end

/- Frozen source body 03: KnotHolonomy.ContractRevision20261025.NativeActualNormalBundleCore -/
section

/-!
An actual smooth vector-bundle core from the SAME given normalized normal atlas.

The coefficient at a surface point is the original normalTransition evaluated
at the actual inverse-chart surface base coordinate. Its self and cocycle laws
are obtained from the already defined actual normal quotient equivalences;
the base sets are the literal chart-target preimages and indexAt is the same
surface point. No desired compatibility or new tangent norm is an input.

The core's implementation fiber is explicitly identified with the original
ActualNormalQuotient by the preferred original chart frame. The localTriv
formula below proves that this identification is compatible with every
retained original quotient coordinate. It does not silently identify those
types definitionally, nor assert a pre-existing topology on their total space.
No ambient tubular map, off-axis fiber-linear chart realization, normal
neighborhood injectivity or prescribed-end agreement is constructed here.

The cocycle and surface-coefficient modules are later source candidates; this
leaf remains unexecuted until their actual dependency closure is qualified.
-/

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open Set Function
open scoped Topology ContDiff Manifold
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDGeometry ASDNormalConventions
open KnotHolonomy.ContractRevision20261025.NativeActualSurfaceCoordinateDerivative
open KnotHolonomy.ContractRevision20261025.NativeActualNormalQuotientMetric
open KnotHolonomy.ContractRevision20261025.NativeActualNormalQuotientCoordinates
open KnotHolonomy.ContractRevision20261025.NativeActualNormalizedNormalCharts
open KnotHolonomy.ContractRevision20261025.NativeActualNormalConnectionCocycle
open KnotHolonomy.ContractRevision20261025.NativeActualNormalBundleTransitions

run_cmd do
  let env ← Lean.getEnv
  for name in #[
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalBundleCore.quotientChange_self,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalBundleCore.originalNormalTransition_self_at_surface,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalBundleCore.normalizedBaseSet,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalBundleCore.normalizedBaseSet_isOpen,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalBundleCore.normalizedCoordChange,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalBundleCore.normalizedCoordChange_self,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalBundleCore.normalizedCoordChange_comp,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalBundleCore.normalizedCoordChange_contMDiffOn,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalBundleCore.actualNormalBundleCore,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalBundleCore.actualNormalBundleCore_isContMDiff,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalBundleCore.actualNormalFiberEquiv,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalBundleCore.actualNormalFiberEquiv_apply,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalBundleCore.localTriv_identifies_actual_quotient
  ] do
    if env.contains name then
      throwError "Actual normal bundle-core declaration already has an owner: {name}"

namespace KnotHolonomy.ContractRevision20261025.NativeActualNormalBundleCore

variable {K : Representative} {d : ImmersedDisk K}

/-- Change from an actual quotient basis to itself is the actual identity. -/
theorem quotientChange_self (G : Completion.Geometry d)
    (C : AdaptedNormalChart G) (p : Completion.Surface d)
    (hp : Completion.surfaceMap d p ∈ C.chart.target) (v : Model 2) :
    chartNormalQuotientChange G C C p hp hp v = v := by
  change (chartNormalQuotientEquiv G C p hp).symm
    ((chartNormalQuotientEquiv G C p hp) v) = v
  exact (chartNormalQuotientEquiv G C p hp).symm_apply_apply v

/-- The same identity for the original derivative-defined g_CC, at the actual
surface coordinate. There is no identity assertion outside its domain. -/
theorem originalNormalTransition_self_at_surface (G : Completion.Geometry d)
    (C : AdaptedNormalChart G) (p : Completion.Surface d)
    (hp : Completion.surfaceMap d p ∈ C.chart.target) (v : Model 2) :
    normalTransition G C C (baseCoordinates (surfaceCoordinates G C p)) v = v := by
  rw [← chartNormalQuotientChange_eq_original G C C p hp hp v]
  exact quotientChange_self G C p hp v

def normalizedBaseSet (G : Completion.Geometry d) (s : Completion.Surface d) :
    Set (Completion.Surface d) :=
  (Completion.surfaceMap d) ⁻¹' (givenNormalizedNormalCharts G s).chart.target

theorem normalizedBaseSet_isOpen (G : Completion.Geometry d)
    (s : Completion.Surface d) : IsOpen (normalizedBaseSet G s) :=
  surfaceCoordinates_domain_isOpen G (givenNormalizedNormalCharts G s)

/-- Original source-to-target normal transition as a function of the same
surface point, in exactly the CLM carrier required by VectorBundleCore. -/
def normalizedCoordChange (G : Completion.Geometry d)
    (s t p : Completion.Surface d) : Model 2 →L[ℝ] Model 2 :=
  normalTransition G (givenNormalizedNormalCharts G s)
    (givenNormalizedNormalCharts G t)
    (baseCoordinates (surfaceCoordinates G (givenNormalizedNormalCharts G s) p))

theorem normalizedCoordChange_self (G : Completion.Geometry d)
    (s p : Completion.Surface d) (hp : p ∈ normalizedBaseSet G s) (v : Model 2) :
    normalizedCoordChange G s s p v = v :=
  originalNormalTransition_self_at_surface G (givenNormalizedNormalCharts G s) p hp v

/-- The core uses j-to-k after i-to-j, matching the original transition order.
The actual common surface point supplies each of the three target hypotheses. -/
theorem normalizedCoordChange_comp (G : Completion.Geometry d)
    (s t u p : Completion.Surface d)
    (hp : p ∈ normalizedBaseSet G s ∩ normalizedBaseSet G t ∩ normalizedBaseSet G u)
    (v : Model 2) :
    normalizedCoordChange G t u p (normalizedCoordChange G s t p v) =
      normalizedCoordChange G s u p v :=
  (normalTransition_cocycle_at_surface G (givenNormalizedNormalCharts G s)
    (givenNormalizedNormalCharts G t) (givenNormalizedNormalCharts G u)
    p hp.1.1 hp.1.2 hp.2 v).symm

theorem normalizedCoordChange_contMDiffOn (G : Completion.Geometry d)
    (s t : Completion.Surface d) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    ContMDiffOn (𝓡 2) 𝓘(ℝ, Model 2 →L[ℝ] Model 2) ∞
      (normalizedCoordChange G s t) (normalizedBaseSet G s ∩ normalizedBaseSet G t) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  exact surfaceNormalTransition_contMDiffOn G (givenNormalizedNormalCharts G s)
    (givenNormalizedNormalCharts G t)

/-- An actual core on the original completed surface. Its preferred index at p
is p itself, since the normalized chart indexed by p covers that same point. -/
def actualNormalBundleCore (G : Completion.Geometry d) :
    VectorBundleCore ℝ (Completion.Surface d) (Model 2) (Completion.Surface d) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  exact {
    baseSet := normalizedBaseSet G
    isOpen_baseSet := normalizedBaseSet_isOpen G
    indexAt := id
    mem_baseSet_at := fun p => givenNormalizedNormalCharts_cover G p
    coordChange := normalizedCoordChange G
    coordChange_self := normalizedCoordChange_self G
    continuousOn_coordChange := fun s t =>
      (normalizedCoordChange_contMDiffOn G s t).continuousOn
    coordChange_comp := normalizedCoordChange_comp G
  }

/-- Smoothness of precisely these core coefficients, with G's surface atlas. -/
theorem actualNormalBundleCore_isContMDiff (G : Completion.Geometry d) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    (actualNormalBundleCore G).IsContMDiff (𝓡 2) ∞ := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  exact ⟨fun s t => normalizedCoordChange_contMDiffOn G s t⟩

/-- Explicit linear identification, not a declaration that the implementation
fiber and the original tangent quotient are the same type. -/
def actualNormalFiberEquiv (G : Completion.Geometry d) (p : Completion.Surface d) :
    (actualNormalBundleCore G).Fiber p ≃ₗ[ℝ] ActualNormalQuotient G p := by
  change Model 2 ≃ₗ[ℝ] ActualNormalQuotient G p
  exact chartNormalQuotientEquiv G (givenNormalizedNormalCharts G p) p
    (givenNormalizedNormalCharts_cover G p)

theorem actualNormalFiberEquiv_apply (G : Completion.Geometry d)
    (p : Completion.Surface d) (v : (actualNormalBundleCore G).Fiber p) :
    actualNormalFiberEquiv G p v =
      chartNormalQuotientEquiv G (givenNormalizedNormalCharts G p) p
        (givenNormalizedNormalCharts_cover G p) v := rfl

/-- Every core local coordinate represents exactly the same element of the
actual tangent quotient under the corresponding original chart normal frame. -/
theorem localTriv_identifies_actual_quotient (G : Completion.Geometry d)
    (s p : Completion.Surface d) (hp : p ∈ normalizedBaseSet G s)
    (v : (actualNormalBundleCore G).Fiber p) :
    chartNormalQuotientEquiv G (givenNormalizedNormalCharts G s) p hp
      (((actualNormalBundleCore G).localTriv s)
        (⟨p, v⟩ : (actualNormalBundleCore G).TotalSpace)).2 =
      actualNormalFiberEquiv G p v := by
  change chartNormalQuotientEquiv G (givenNormalizedNormalCharts G s) p hp
    (normalTransition G (givenNormalizedNormalCharts G p)
      (givenNormalizedNormalCharts G s)
      (baseCoordinates (surfaceCoordinates G (givenNormalizedNormalCharts G p) p)) v) =
    chartNormalQuotientEquiv G (givenNormalizedNormalCharts G p) p
      (givenNormalizedNormalCharts_cover G p) v
  rw [← chartNormalQuotientChange_eq_original G (givenNormalizedNormalCharts G p)
    (givenNormalizedNormalCharts G s) p (givenNormalizedNormalCharts_cover G p) hp v]
  change (chartNormalQuotientEquiv G (givenNormalizedNormalCharts G s) p hp)
    ((chartNormalQuotientEquiv G (givenNormalizedNormalCharts G s) p hp).symm
      ((chartNormalQuotientEquiv G (givenNormalizedNormalCharts G p) p
        (givenNormalizedNormalCharts_cover G p)) v)) = _
  exact (chartNormalQuotientEquiv G (givenNormalizedNormalCharts G s) p hp).apply_symm_apply _

end KnotHolonomy.ContractRevision20261025.NativeActualNormalBundleCore

end
end
