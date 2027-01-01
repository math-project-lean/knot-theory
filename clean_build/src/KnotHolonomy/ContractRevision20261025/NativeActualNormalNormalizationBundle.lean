import KnotHolonomy.ContractRevision20261025.NativeActualNormalGeometryBundle
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.Algebra.Module.Submodule.Equiv
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Determinant
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Topology.OpenPartialHomeomorph.Composition

/-! Exact six-body composition: actual pointwise quotient Schur formula,
whole-chart Gram smoothness, positive normalization, actual chart gauge,
actual smooth normalizer supplier and positive normalized covering charts.
Every post-import leaf body below is byte-identical to its frozen source.
Only internal imports and explicit anonymous wrapper closures differ.
No normal connection, tubular atlas, cone/product coherence or joint Raw
completion follows merely from this composition. Full native gates remain. -/

/- Original exact body 01: KnotHolonomy.ContractRevision20261025.NativeActualNormalGram -/
section

/-!
The Schur complement of the SAME chosen ambient metric in an arbitrary
original adapted chart is the already defined actual normal quotient metric.
The tangent block uses the first two actual chart columns, whose span is the
range of the original surface differential. The normal columns are exactly
the original chartNormalFrame. No replacement metric or tangent norm is used.

This is a pointwise algebraic supplier for the subsequent smooth Gram and
oriented orthonormalization construction. No smoothness of a varying inverse,
Euclidean O(2)/SO(2) transition, compatible connection, fiber-linear germ,
global tubular neighborhood, cone gluing or joint Raw output is claimed here.
The sole geometric hypotheses in the final identity are the original G, an
arbitrary actual adapted chart C, and membership of the same surface point in
its actual target. The metric is givenAmbientBackgroundMetric G throughout.
-/

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open Set Function Manifold Matrix
open scoped Topology ContDiff Manifold Matrix
open KnotHolonomy.ContractRevision20261025.NativeActualNormalQuotientMetric

run_cmd do
  let env ← Lean.getEnv
  for name in #[
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalGram.tangentPairings,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalGram.tangentGram,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalGram.tangentGram_apply,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalGram.tangentGram_posDef,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalGram.projection_pairing,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalGram.projection_basis_expansion,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalGram.projection_gram_equation,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalGram.projection_coefficients,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalGram.quotientRepresentative_mkQ,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalGram.projection_metric_pairing,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalGram.quotient_metric_schur,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalGram.surfaceTangentBasis,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalGram.surfaceTangentBasis_coe,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalGram.ambientGram,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalGram.ambientGram_apply,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalGram.tangentBlock,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalGram.crossBlock,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalGram.normalBlock,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalGram.quotientGram,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalGram.tangentBlock_eq_tangentGram,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalGram.crossBlock_column,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalGram.normalBlock_apply,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalGram.quotientGram_apply,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalGram.tangentBlock_posDef,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalGram.tangentBlock_det_pos,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalGram.quotientGram_posDef,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalGram.quotientGram_eq_schur
  ] do
    if env.contains name then
      throwError "Actual normal Gram declaration already has an owner: {name}"

namespace KnotHolonomy.ContractRevision20261025.NativeActualNormalGram

section FiniteGram
variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Pairings with the genuine tangent basis, with the tangent slot first. -/
def tangentPairings (B : LinearMap.BilinForm ℝ V) {W : Submodule ℝ V}
    (b : Module.Basis ι ℝ W) (v : V) : ι → ℝ :=
  fun i => B (b i : V) v

def tangentGram (B : LinearMap.BilinForm ℝ V) {W : Submodule ℝ V}
    (b : Module.Basis ι ℝ W) : Matrix ι ι ℝ :=
  LinearMap.BilinForm.toMatrix b (B.compl₁₂ W.subtype W.subtype)

theorem tangentGram_apply (B : LinearMap.BilinForm ℝ V) {W : Submodule ℝ V}
    (b : Module.Basis ι ℝ W) (i j : ι) :
    tangentGram B b i j = B (b i : V) (b j : V) :=
  LinearMap.BilinForm.toMatrix_apply b (B.compl₁₂ W.subtype W.subtype) i j

/-- Invertibility comes from the original positive metric, not a new premise. -/
theorem tangentGram_posDef
    (B : LinearMap.BilinForm ℝ V) (hpos : ∀ v : V, v ≠ 0 → 0 < B v v)
    (hsymm : ∀ u v : V, B u v = B v u) {W : Submodule ℝ V}
    (b : Module.Basis ι ℝ W) : (tangentGram B b).PosDef := by
  have hs : LinearMap.BilinForm.IsSymm (B.compl₁₂ W.subtype W.subtype) :=
    ⟨fun u v => hsymm (u : V) (v : V)⟩
  apply (LinearMap.BilinForm.posDef_toQuadraticMap_iff_matrix b
    (B.compl₁₂ W.subtype W.subtype) hs).mp
  intro w hw
  change 0 < B (w : V) (w : V)
  exact hpos (w : V) (fun h => hw (Subtype.ext h))

theorem projection_pairing
    (B : LinearMap.BilinForm ℝ V) (hpos : ∀ v : V, v ≠ 0 → 0 < B v v)
    (W : Submodule ℝ V) (v : V) (w : W) :
    B (w : V) (metricTangentialProjection B hpos W v : V) = B (w : V) v := by
  exact congrArg (fun ell : Module.Dual ℝ W => ell w)
    ((restrictedTangentCovectorEquiv B hpos W).apply_symm_apply
      (tangentCovector B W v))

theorem projection_basis_expansion
    (B : LinearMap.BilinForm ℝ V) (hpos : ∀ v : V, v ≠ 0 → 0 < B v v)
    {W : Submodule ℝ V} (b : Module.Basis ι ℝ W) (v : V) :
    (metricTangentialProjection B hpos W v : V) =
      ∑ i, b.equivFun (metricTangentialProjection B hpos W v) i • (b i : V) := by
  have h := congrArg W.subtype
    (b.sum_equivFun (metricTangentialProjection B hpos W v))
  simpa only [map_sum, map_smul, Submodule.subtype_apply] using h.symm

theorem projection_gram_equation
    (B : LinearMap.BilinForm ℝ V) (hpos : ∀ v : V, v ≠ 0 → 0 < B v v)
    {W : Submodule ℝ V} (b : Module.Basis ι ℝ W) (v : V) :
    tangentGram B b *ᵥ b.equivFun (metricTangentialProjection B hpos W v) =
      tangentPairings B b v := by
  funext i
  change (∑ j, tangentGram B b i j *
    b.equivFun (metricTangentialProjection B hpos W v) j) = B (b i : V) v
  simp only [tangentGram_apply]
  rw [← projection_pairing B hpos W v (b i), projection_basis_expansion B hpos b v]
  simp only [map_sum, map_smul, smul_eq_mul, mul_comm]

/-- The actual tangential projection coefficients are the inverse Gram solve. -/
theorem projection_coefficients
    (B : LinearMap.BilinForm ℝ V) (hpos : ∀ v : V, v ≠ 0 → 0 < B v v)
    (hsymm : ∀ u v : V, B u v = B v u) {W : Submodule ℝ V}
    (b : Module.Basis ι ℝ W) (v : V) :
    b.equivFun (metricTangentialProjection B hpos W v) =
      (tangentGram B b)⁻¹ *ᵥ tangentPairings B b v := by
  have hdet : IsUnit (tangentGram B b).det :=
    (Matrix.isUnit_iff_isUnit_det (tangentGram B b)).mp
      (tangentGram_posDef B hpos hsymm b).isUnit
  calc
    b.equivFun (metricTangentialProjection B hpos W v) =
        (tangentGram B b)⁻¹ *ᵥ
          (tangentGram B b *ᵥ b.equivFun (metricTangentialProjection B hpos W v)) := by
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
    _ = (tangentGram B b)⁻¹ *ᵥ tangentPairings B b v := by
      rw [projection_gram_equation]

/-- Identify the previously defined quotient representative with v minus the
same metric tangential projection. Positivity proves uniqueness in the actual
orthogonal complement; no alternate representative is silently selected. -/
theorem quotientRepresentative_mkQ
    (B : LinearMap.BilinForm ℝ V) (hpos : ∀ v : V, v ≠ 0 → 0 < B v v)
    (W : Submodule ℝ V) (v : V) :
    quotientOrthogonalRepresentative B hpos W (W.mkQ v) =
      v - (metricTangentialProjection B hpos W v : V) := by
  let P := metricTangentialProjection B hpos W
  let r := quotientOrthogonalRepresentative B hpos W (W.mkQ v)
  have hpzero : W.mkQ (P v : V) = 0 :=
    (Submodule.Quotient.mk_eq_zero W).mpr (P v).property
  have hclass : W.mkQ (v - (P v : V)) = W.mkQ v := by
    rw [map_sub, hpzero, sub_zero]
  have horth : v - (P v : V) ∈ W.orthogonalBilin B := by
    change ∀ w ∈ W, B w (v - (P v : V)) = 0
    intro w hw
    rw [map_sub, projection_pairing B hpos W v ⟨w, hw⟩, sub_self]
  have hrclass : W.mkQ r = W.mkQ v :=
    quotientOrthogonalRepresentative_class B hpos W (W.mkQ v)
  have hrorth : r ∈ W.orthogonalBilin B :=
    quotientOrthogonalRepresentative_mem B hpos W (W.mkQ v)
  have hdW : r - (v - (P v : V)) ∈ W :=
    (Submodule.Quotient.mk_eq_zero W).mp (by
      change W.mkQ (r - (v - (P v : V))) = 0
      rw [map_sub, hrclass, hclass, sub_self])
  have hdO := (W.orthogonalBilin B).sub_mem hrorth horth
  have hz : r - (v - (P v : V)) = 0 := by
    by_contra hn
    exact (ne_of_gt (hpos _ hn)) (hdO _ hdW)
  exact sub_eq_zero.mp hz

theorem projection_metric_pairing
    (B : LinearMap.BilinForm ℝ V) (hpos : ∀ v : V, v ≠ 0 → 0 < B v v)
    (hsymm : ∀ u v : V, B u v = B v u) {W : Submodule ℝ V}
    (b : Module.Basis ι ℝ W) (u v : V) :
    B u (metricTangentialProjection B hpos W v : V) =
      tangentPairings B b u ⬝ᵥ ((tangentGram B b)⁻¹ *ᵥ tangentPairings B b v) := by
  calc
    B u (metricTangentialProjection B hpos W v : V) =
        ∑ i, b.equivFun (metricTangentialProjection B hpos W v) i * B u (b i : V) := by
      rw [projection_basis_expansion B hpos b v]
      simp only [map_sum, map_smul, smul_eq_mul]
    _ = tangentPairings B b u ⬝ᵥ
        ((tangentGram B b)⁻¹ *ᵥ tangentPairings B b v) := by
      rw [projection_coefficients B hpos hsymm b v]
      change (∑ i, ((tangentGram B b)⁻¹ *ᵥ tangentPairings B b v) i * B u (b i : V)) =
        ∑ i, B (b i : V) u * ((tangentGram B b)⁻¹ *ᵥ tangentPairings B b v) i
      apply Finset.sum_congr rfl
      intro i _
      rw [hsymm u (b i : V)]
      exact mul_comm _ _

/-- Schur's formula for exactly the existing quotientPositiveBilin. -/
theorem quotient_metric_schur
    (B : LinearMap.BilinForm ℝ V) (hpos : ∀ v : V, v ≠ 0 → 0 < B v v)
    (hsymm : ∀ u v : V, B u v = B v u) {W : Submodule ℝ V}
    (b : Module.Basis ι ℝ W) (u v : V) :
    quotientPositiveBilin B hpos W (W.mkQ u) (W.mkQ v) =
      B u v - tangentPairings B b u ⬝ᵥ
        ((tangentGram B b)⁻¹ *ᵥ tangentPairings B b v) := by
  have hor : B (metricTangentialProjection B hpos W u : V)
      (quotientOrthogonalRepresentative B hpos W (W.mkQ v)) = 0 :=
    quotientOrthogonalRepresentative_mem B hpos W (W.mkQ v) _
      (metricTangentialProjection B hpos W u).property
  change B (quotientOrthogonalRepresentative B hpos W (W.mkQ u))
    (quotientOrthogonalRepresentative B hpos W (W.mkQ v)) = _
  calc
    B (quotientOrthogonalRepresentative B hpos W (W.mkQ u))
        (quotientOrthogonalRepresentative B hpos W (W.mkQ v)) =
        B u (quotientOrthogonalRepresentative B hpos W (W.mkQ v)) := by
      rw [quotientRepresentative_mkQ B hpos W u]
      simp only [map_sub, LinearMap.sub_apply, hor, sub_zero]
    _ = B u v - B u (metricTangentialProjection B hpos W v : V) := by
      rw [quotientRepresentative_mkQ B hpos W v, map_sub]
    _ = _ := by rw [projection_metric_pairing B hpos hsymm b u v]

end FiniteGram

open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDGeometry ASDNormalConventions
open KnotHolonomy.ContractRevision20261025.NativeActualSurfaceCoordinateDerivative
open KnotHolonomy.ContractRevision20261025.NativeActualNormalQuotientCoordinates

variable {K : Representative} {d : ImmersedDisk K}

/-- The actual surface-coordinate basis transported into the range of the
actual surface differential. No normal-plane complement is chosen here. -/
def surfaceTangentBasis (G : Completion.Geometry d) (C : AdaptedNormalChart G)
    (p : Completion.Surface d) (hp : Completion.surfaceMap d p ∈ C.chart.target) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    Module.Basis (Fin 2) ℝ (actualSurfaceTangentRange G p) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  let D := (mfderiv (𝓡 2) (𝓡 4) (Completion.surfaceMap d) p).toLinearMap
  have hD : Injective D := G.surfaceEmbedding.isImmersion.mfderiv_injective (by simp) p
  exact (surfaceCoordinateBasis G C p hp).map (LinearEquiv.ofInjective D hD)

theorem surfaceTangentBasis_coe (G : Completion.Geometry d) (C : AdaptedNormalChart G)
    (p : Completion.Surface d) (hp : Completion.surfaceMap d p ∈ C.chart.target) (i : Fin 2) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    (surfaceTangentBasis G C p hp i : TangentSpace (𝓡 4) (Completion.surfaceMap d p)) =
      chartAmbientBasis G C p hp ⟨i.val, by omega⟩ := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  rw [chartAmbientBasis_surface]
  rfl

/-- The chosen original ambient metric on the four actual chart columns. -/
def ambientGram (G : Completion.Geometry d) (C : AdaptedNormalChart G)
    (p : Completion.Surface d) (hp : Completion.surfaceMap d p ∈ C.chart.target) :
    Matrix (Fin 4) (Fin 4) ℝ := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  exact LinearMap.BilinForm.toMatrix (chartAmbientBasis G C p hp)
    (actualAmbientMetricBilin G p)

theorem ambientGram_apply (G : Completion.Geometry d) (C : AdaptedNormalChart G)
    (p : Completion.Surface d) (hp : Completion.surfaceMap d p ∈ C.chart.target)
    (i j : Fin 4) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ambientGram G C p hp i j =
      actualAmbientMetricBilin G p (chartAmbientBasis G C p hp i)
        (chartAmbientBasis G C p hp j) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  exact LinearMap.BilinForm.toMatrix_apply (chartAmbientBasis G C p hp)
    (actualAmbientMetricBilin G p) i j

def tangentBlock (G : Completion.Geometry d) (C : AdaptedNormalChart G)
    (p : Completion.Surface d) (hp : Completion.surfaceMap d p ∈ C.chart.target) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  fun i j => ambientGram G C p hp ⟨i.val, by omega⟩ ⟨j.val, by omega⟩

def crossBlock (G : Completion.Geometry d) (C : AdaptedNormalChart G)
    (p : Completion.Surface d) (hp : Completion.surfaceMap d p ∈ C.chart.target) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  fun i j => ambientGram G C p hp ⟨i.val, by omega⟩ ⟨j.val + 2, by omega⟩

def normalBlock (G : Completion.Geometry d) (C : AdaptedNormalChart G)
    (p : Completion.Surface d) (hp : Completion.surfaceMap d p ∈ C.chart.target) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  fun i j => ambientGram G C p hp ⟨i.val + 2, by omega⟩ ⟨j.val + 2, by omega⟩

/-- Matrix of the already supplied actual quotient metric in the original
two chart-normal coordinates, not a newly declared normal metric. -/
def quotientGram (G : Completion.Geometry d) (C : AdaptedNormalChart G)
    (p : Completion.Surface d) (hp : Completion.surfaceMap d p ∈ C.chart.target) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  LinearMap.BilinForm.toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
    (chartNormalQuotientMetric G C p hp)

theorem tangentBlock_eq_tangentGram
    (G : Completion.Geometry d) (C : AdaptedNormalChart G)
    (p : Completion.Surface d) (hp : Completion.surfaceMap d p ∈ C.chart.target) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    tangentBlock G C p hp =
      tangentGram (actualAmbientMetricBilin G p) (surfaceTangentBasis G C p hp) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  ext i j
  change ambientGram G C p hp ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ = _
  rw [ambientGram_apply, tangentGram_apply,
    surfaceTangentBasis_coe, surfaceTangentBasis_coe]

theorem crossBlock_column (G : Completion.Geometry d) (C : AdaptedNormalChart G)
    (p : Completion.Surface d) (hp : Completion.surfaceMap d p ∈ C.chart.target) (j : Fin 2) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    (fun i => crossBlock G C p hp i j) =
      tangentPairings (actualAmbientMetricBilin G p) (surfaceTangentBasis G C p hp)
        (chartNormalFrame G C p j) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  funext i
  change ambientGram G C p hp ⟨i.val, by omega⟩ ⟨j.val + 2, by omega⟩ =
    actualAmbientMetricBilin G p (surfaceTangentBasis G C p hp i :
      TangentSpace (𝓡 4) (Completion.surfaceMap d p)) (chartNormalFrame G C p j)
  rw [ambientGram_apply, chartAmbientBasis_normal, surfaceTangentBasis_coe]

theorem normalBlock_apply (G : Completion.Geometry d) (C : AdaptedNormalChart G)
    (p : Completion.Surface d) (hp : Completion.surfaceMap d p ∈ C.chart.target)
    (i j : Fin 2) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    normalBlock G C p hp i j =
      actualAmbientMetricBilin G p (chartNormalFrame G C p i) (chartNormalFrame G C p j) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  change ambientGram G C p hp ⟨i.val + 2, by omega⟩ ⟨j.val + 2, by omega⟩ = _
  rw [ambientGram_apply, chartAmbientBasis_normal, chartAmbientBasis_normal]

theorem quotientGram_apply (G : Completion.Geometry d) (C : AdaptedNormalChart G)
    (p : Completion.Surface d) (hp : Completion.surfaceMap d p ∈ C.chart.target)
    (i j : Fin 2) :
    letI := G.ambientCharts
    quotientGram G C p hp i j =
      actualNormalQuotientMetric G p
        ((actualSurfaceTangentRange G p).mkQ (chartNormalFrame G C p i))
        ((actualSurfaceTangentRange G p).mkQ (chartNormalFrame G C p j)) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  rw [quotientGram, LinearMap.BilinForm.toMatrix_apply]
  change actualNormalQuotientMetric G p
    (chartNormalQuotientBasis G C p hp i) (chartNormalQuotientBasis G C p hp j) = _
  rw [chartNormalQuotientBasis_eq_original, chartNormalQuotientBasis_eq_original]

theorem tangentBlock_posDef (G : Completion.Geometry d) (C : AdaptedNormalChart G)
    (p : Completion.Surface d) (hp : Completion.surfaceMap d p ∈ C.chart.target) :
    (tangentBlock G C p hp).PosDef := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  rw [tangentBlock_eq_tangentGram]
  exact tangentGram_posDef (actualAmbientMetricBilin G p)
    (actualAmbientMetricBilin_positive G p) (actualAmbientMetricBilin_symmetric G p)
    (surfaceTangentBasis G C p hp)

theorem tangentBlock_det_pos (G : Completion.Geometry d) (C : AdaptedNormalChart G)
    (p : Completion.Surface d) (hp : Completion.surfaceMap d p ∈ C.chart.target) :
    0 < (tangentBlock G C p hp).det :=
  (tangentBlock_posDef G C p hp).det_pos

theorem quotientGram_posDef (G : Completion.Geometry d) (C : AdaptedNormalChart G)
    (p : Completion.Surface d) (hp : Completion.surfaceMap d p ∈ C.chart.target) :
    (quotientGram G C p hp).PosDef := by
  have hs : LinearMap.BilinForm.IsSymm (chartNormalQuotientMetric G C p hp) :=
    ⟨chartNormalQuotientMetric_symmetric G C p hp⟩
  apply (LinearMap.BilinForm.posDef_toQuadraticMap_iff_matrix
    (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis (chartNormalQuotientMetric G C p hp) hs).mp
  intro v hv
  exact chartNormalQuotientMetric_positive G C p hp v hv

/-- Exact Schur complement of the actual ambient Gram matrix. The inverse
tangent block is justified by tangentBlock_posDef above. The left side is the
pre-existing quotient metric on the actual derivative quotient of the same G. -/
theorem quotientGram_eq_schur (G : Completion.Geometry d) (C : AdaptedNormalChart G)
    (p : Completion.Surface d) (hp : Completion.surfaceMap d p ∈ C.chart.target) :
    quotientGram G C p hp = normalBlock G C p hp -
      (crossBlock G C p hp)ᵀ * (tangentBlock G C p hp)⁻¹ * crossBlock G C p hp := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  ext i j
  rw [quotientGram_apply]
  change quotientPositiveBilin (actualAmbientMetricBilin G p)
    (actualAmbientMetricBilin_positive G p) (actualSurfaceTangentRange G p)
      ((actualSurfaceTangentRange G p).mkQ (chartNormalFrame G C p i))
      ((actualSurfaceTangentRange G p).mkQ (chartNormalFrame G C p j)) = _
  rw [quotient_metric_schur (actualAmbientMetricBilin G p)
    (actualAmbientMetricBilin_positive G p) (actualAmbientMetricBilin_symmetric G p)
    (surfaceTangentBasis G C p hp)]
  rw [← normalBlock_apply G C p hp i j, ← tangentBlock_eq_tangentGram G C p hp,
    ← crossBlock_column G C p hp i, ← crossBlock_column G C p hp j]
  change normalBlock G C p hp i j -
    (fun k => crossBlock G C p hp k i) ⬝ᵥ
      ((tangentBlock G C p hp)⁻¹ *ᵥ (fun k => crossBlock G C p hp k j)) =
    normalBlock G C p hp i j -
      ((crossBlock G C p hp)ᵀ * (tangentBlock G C p hp)⁻¹ * crossBlock G C p hp) i j
  rw [Matrix.mul_mul_apply]
  rfl

end KnotHolonomy.ContractRevision20261025.NativeActualNormalGram

end
end

/- Original exact body 02: KnotHolonomy.ContractRevision20261025.NativeActualNormalGramSmooth -/
section

/-!
Smooth actual ambient Gram coefficients for an arbitrary original adapted
chart and the SAME chosen ambient background metric.  The proof consumes
only the original SmoothMetric.coefficients_smooth field.  It does not attach
an unproved partition-specific quadratic regularity theorem to the chosen
background metric, and it installs no norm on a manifold tangent space.

Locally fix an actual ambient extChart e.  The genuine chain rule gives
dC = d(e.symm) * d(e o C).  Expanding both vectors in the original Euclidean
basis expresses each pulled-back coefficient as a finite double sum of the
original smooth metric coefficients times two actual Jacobian entries.

The resulting whole-chart function agrees with the already defined
ambientGram at every actual surface point in the chart target.  Restriction
to the literal normal-zero axis remains smooth on its actual open domain.
The subsequent Schur-inverse smoothness, actual normalized chart family,
SO(2), compatible normal connection, tubular supplier and joint Raw remain
separate obligations; no desired geometric compatibility is an input.
-/

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open Set Function Filter Manifold
open scoped Topology ContDiff Manifold
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261025.NativeLiteralConePositiveTensor

run_cmd do
  let env ← Lean.getEnv
  for name in #[
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalGramSmooth.model_basis_sum,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalGramSmooth.bilinear_coordinate_expansion,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalGramSmooth.metricPullbackCoefficient,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalGramSmooth.metricPullbackCoefficient_eq_chart,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalGramSmooth.metricPullbackCoefficient_contDiffOn,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalGramSmooth.actualChartAmbientGram,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalGramSmooth.actualChartAmbientGram_contDiffOn,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalGramSmooth.ambientGram_eq_actualChartAmbientGram,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalGramSmooth.actualChartAxisDomain,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalGramSmooth.actualChartAxisDomain_isOpen,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalGramSmooth.actualChartAxisAmbientGram_contDiffOn
  ] do
    if env.contains name then
      throwError "Actual smooth ambient Gram declaration already has an owner: {name}"

namespace KnotHolonomy.ContractRevision20261025.NativeActualNormalGramSmooth

section CoordinateExpansion
variable {n : ℕ}

theorem model_basis_sum (u : Model n) :
    (∑ i : Fin n, u i • EuclideanSpace.basisFun (Fin n) ℝ i) = u := by
  simpa only [EuclideanSpace.basisFun_repr] using
    (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr u

/-- A finite expansion on the original Euclidean source model only. -/
theorem bilinear_coordinate_expansion
    (B : Model n →L[ℝ] Model n →L[ℝ] ℝ) (u v : Model n) :
    B u v = ∑ i : Fin n, ∑ j : Fin n,
      (u i * v j) * B (EuclideanSpace.basisFun (Fin n) ℝ i)
        (EuclideanSpace.basisFun (Fin n) ℝ j) := by
  have hu := congrArg B (model_basis_sum u)
  have hv (i : Fin n) := congrArg
    (B (EuclideanSpace.basisFun (Fin n) ℝ i)) (model_basis_sum v)
  calc
    B u v = ∑ i : Fin n,
        u i * B (EuclideanSpace.basisFun (Fin n) ℝ i) v := by
      have he := congrArg (fun L : Model n →L[ℝ] ℝ => L v) hu
      simpa only [map_sum, map_smul, ContinuousLinearMap.sum_apply,
        ContinuousLinearMap.smul_apply, smul_eq_mul] using he.symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      have he : B (EuclideanSpace.basisFun (Fin n) ℝ i) v =
          ∑ j : Fin n, v j * B (EuclideanSpace.basisFun (Fin n) ℝ i)
            (EuclideanSpace.basisFun (Fin n) ℝ j) := by
        simpa only [map_sum, map_smul, smul_eq_mul] using (hv i).symm
      rw [he, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      exact (mul_assoc _ _ _).symm

end CoordinateExpansion

section SmoothMetricPullback
variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Model n) M]
  [IsManifold (𝓡 n) ∞ M]

/-- The same actual metric on the actual differential columns of a fixed map. -/
def metricPullbackCoefficient (g : SmoothMetric (n := n) M)
    (f : Model n → M) (i j : Fin n) (z : Model n) : ℝ :=
  g.tensor (f z)
    (mfderiv 𝓘(ℝ, Model n) (𝓡 n) f z (EuclideanSpace.basisFun (Fin n) ℝ i))
    (mfderiv 𝓘(ℝ, Model n) (𝓡 n) f z (EuclideanSpace.basisFun (Fin n) ℝ j))

/-- Exact finite coordinate formula at the same point.  The inverse-chart
derivative is the actual one, with its actual local inverse identity. -/
theorem metricPullbackCoefficient_eq_chart
    (g : SmoothMetric (n := n) M) (f : Model n → M)
    (a : M) (z : Model n) (i j : Fin n)
    (hz : f z ∈ (extChartAt (𝓡 n) a).source)
    (hf : MDifferentiableAt 𝓘(ℝ, Model n) (𝓡 n) f z) :
    metricPullbackCoefficient g f i j z =
      ∑ k : Fin n, ∑ l : Fin n,
        ((fderiv ℝ ((extChartAt (𝓡 n) a) ∘ f) z
          (EuclideanSpace.basisFun (Fin n) ℝ i)) k *
         (fderiv ℝ ((extChartAt (𝓡 n) a) ∘ f) z
          (EuclideanSpace.basisFun (Fin n) ℝ j)) l) *
        g.tensor ((extChartAt (𝓡 n) a).symm (extChartAt (𝓡 n) a (f z)))
          (chartFrame a (extChartAt (𝓡 n) a (f z)) k)
          (chartFrame a (extChartAt (𝓡 n) a (f z)) l) := by
  let e := extChartAt (𝓡 n) a
  let D := mfderiv 𝓘(ℝ, Model n) (𝓡 n) f z
  let J := fderiv ℝ (e ∘ f) z
  let L := mfderiv 𝓘(ℝ, Model n) (𝓡 n) e.symm (e (f z))
  have hleft : L.comp (mfderiv (𝓡 n) 𝓘(ℝ, Model n) e (f z)) =
      ContinuousLinearMap.id ℝ (TangentSpace (𝓡 n) (f z)) := by
    simpa only [modelWithCornersSelf_coe, Set.range_id, mfderivWithin_univ] using
      (mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt'
        (I := 𝓡 n) hz)
  have hJ : fderiv ℝ (e ∘ f) z =
      (mfderiv (𝓡 n) 𝓘(ℝ, Model n) e (f z)).comp D := by
    calc
      fderiv ℝ (e ∘ f) z = mfderiv 𝓘(ℝ, Model n) 𝓘(ℝ, Model n) (e ∘ f) z := by
        apply ContinuousLinearMap.ext
        intro u
        rw [mfderiv_eq_fderiv]
        rfl
      _ = _ := mfderiv_comp z
        (mdifferentiableAt_extChartAt (by simpa only [extChartAt_source] using hz)) hf
  have hcomp : L.comp J = D := by
    apply ContinuousLinearMap.ext
    intro u
    change L (fderiv ℝ (e ∘ f) z u) = D u
    rw [hJ]
    exact congrArg (fun H : TangentSpace (𝓡 n) (f z) →L[ℝ]
      TangentSpace (𝓡 n) (f z) => H (D u)) hleft
  let B : Model n →L[ℝ] Model n →L[ℝ] ℝ :=
    finiteDimensionalBilinearPullback (g.tensor (e.symm (e (f z)))) L
  have heval : metricPullbackCoefficient g f i j z =
      B (J (EuclideanSpace.basisFun (Fin n) ℝ i))
        (J (EuclideanSpace.basisFun (Fin n) ℝ j)) := by
    change g.tensor (f z) (D (EuclideanSpace.basisFun (Fin n) ℝ i))
        (D (EuclideanSpace.basisFun (Fin n) ℝ j)) =
      g.tensor (e.symm (e (f z))) (L (J (EuclideanSpace.basisFun (Fin n) ℝ i)))
        (L (J (EuclideanSpace.basisFun (Fin n) ℝ j)))
    rw [e.left_inv hz]
    have hi : L (J (EuclideanSpace.basisFun (Fin n) ℝ i)) =
        D (EuclideanSpace.basisFun (Fin n) ℝ i) :=
      congrArg (fun H : Model n →L[ℝ] TangentSpace (𝓡 n) (f z) =>
        H (EuclideanSpace.basisFun (Fin n) ℝ i)) hcomp
    have hj : L (J (EuclideanSpace.basisFun (Fin n) ℝ j)) =
        D (EuclideanSpace.basisFun (Fin n) ℝ j) :=
      congrArg (fun H : Model n →L[ℝ] TangentSpace (𝓡 n) (f z) =>
        H (EuclideanSpace.basisFun (Fin n) ℝ j)) hcomp
    exact congrArg₂ (fun u v : TangentSpace (𝓡 n) (f z) =>
      g.tensor (f z) u v) hi.symm hj.symm
  rw [heval]
  exact bilinear_coordinate_expansion B
    (J (EuclideanSpace.basisFun (Fin n) ℝ i))
    (J (EuclideanSpace.basisFun (Fin n) ℝ j))

/-- The original coefficient field suffices for arbitrary fixed smooth maps.
Only original scalar coefficients and ordinary fixed-chart Jacobian entries
are differentiated.  No topology or norm on a moving tangent is introduced. -/
theorem metricPullbackCoefficient_contDiffOn
    (g : SmoothMetric (n := n) M) (f : Model n → M)
    (U : Set (Model n)) (hU : IsOpen U)
    (hf : ∀ z ∈ U, ContMDiffAt 𝓘(ℝ, Model n) (𝓡 n) ∞ f z)
    (i j : Fin n) :
    ContDiffOn ℝ ∞ (metricPullbackCoefficient g f i j) U := by
  intro x hx
  let a := f x
  let e := extChartAt (𝓡 n) a
  let q : Model n → Model n := e ∘ f
  let c (k l : Fin n) : Model n → ℝ :=
    fun y => g.tensor (e.symm y) (chartFrame a y k) (chartFrame a y l)
  have hq : ContDiffAt ℝ ∞ q x :=
    ((contMDiffAt_extChartAt (I := 𝓡 n) (x := a)).comp x (hf x hx)).contDiffAt
  have ht : q x ∈ e.target := e.map_source (mem_extChartAt_source (I := 𝓡 n) a)
  have hc (k l : Fin n) : ContDiffAt ℝ ∞ (c k l) (q x) :=
    (g.coefficients_smooth a k l).contDiffAt
      ((isOpen_extChartAt_target (I := 𝓡 n) a).mem_nhds ht)
  have hJ : ContDiffAt ℝ ∞ (fderiv ℝ q) x :=
    hq.fderiv_right (m := ∞) (by simp)
  have hentry (k i : Fin n) : ContDiffAt ℝ ∞
      (fun y => (fderiv ℝ q y (EuclideanSpace.basisFun (Fin n) ℝ i)) k) x := by
    have hv : ContDiffAt ℝ ∞
        (fun y => fderiv ℝ q y (EuclideanSpace.basisFun (Fin n) ℝ i)) x :=
      hJ.clm_apply contDiffAt_const
    have hp : ContDiffAt ℝ ∞ (fun v : Model n => v k)
        (fderiv ℝ q x (EuclideanSpace.basisFun (Fin n) ℝ i)) :=
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n => ℝ) k).contDiff.contDiffAt
    exact hp.comp x hv
  let F : Model n → ℝ := fun y => ∑ k : Fin n, ∑ l : Fin n,
    ((fderiv ℝ q y (EuclideanSpace.basisFun (Fin n) ℝ i)) k *
     (fderiv ℝ q y (EuclideanSpace.basisFun (Fin n) ℝ j)) l) * c k l (q y)
  have hF : ContDiffAt ℝ ∞ F x := by
    apply ContDiffAt.sum
    intro k _
    apply ContDiffAt.sum
    intro l _
    exact ((hentry k i).mul (hentry l j)).mul ((hc k l).comp x hq)
  have he : metricPullbackCoefficient g f i j =ᶠ[𝓝 x] F := by
    filter_upwards [hU.mem_nhds hx,
      (hf x hx).continuousAt.eventually (extChartAt_source_mem_nhds (I := 𝓡 n) a)]
      with y hy hychart
    exact metricPullbackCoefficient_eq_chart g f a y i j hychart
      ((hf y hy).mdifferentiableAt (by simp))
  exact (hF.congr_of_eventuallyEq he).contDiffWithinAt

end SmoothMetricPullback

open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 ASDGeometry ASDNormalConventions
open KnotHolonomy.ContractRevision20261025.NativeGivenGeometryBackgroundMetric
open KnotHolonomy.ContractRevision20261025.NativeActualSurfaceCoordinateDerivative
open KnotHolonomy.ContractRevision20261025.NativeActualNormalQuotientMetric
open KnotHolonomy.ContractRevision20261025.NativeActualNormalGram
open KnotHolonomy.ContractRevision20261025.NativeNormalDiskThom

variable {K : Representative} {d : ImmersedDisk K}

/-- The same chosen background metric on every genuine differential column
of the arbitrary original chart, defined on its whole coordinate model. -/
def actualChartAmbientGram (G : Completion.Geometry d) (C : AdaptedNormalChart G)
    (z : Model 4) : Matrix (Fin 4) (Fin 4) ℝ := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  exact fun i j => metricPullbackCoefficient (givenAmbientBackgroundMetric G) C.chart i j z

theorem actualChartAmbientGram_contDiffOn (G : Completion.Geometry d)
    (C : AdaptedNormalChart G) (i j : Fin 4) :
    ContDiffOn ℝ ∞ (fun z => actualChartAmbientGram G C z i j) C.chart.source := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  exact metricPullbackCoefficient_contDiffOn (givenAmbientBackgroundMetric G) C.chart
    C.chart.source C.chart.open_source
    (fun z hz => C.smooth.contMDiffAt (C.chart.open_source.mem_nhds hz)) i j

/-- Agreement with the pre-existing same-p actual ambientGram.  In particular
this smooth function is not a replacement pointwise form. -/
theorem ambientGram_eq_actualChartAmbientGram (G : Completion.Geometry d)
    (C : AdaptedNormalChart G) (p : Completion.Surface d)
    (hp : Completion.surfaceMap d p ∈ C.chart.target) :
    ambientGram G C p hp =
      actualChartAmbientGram G C (C.chart.symm (Completion.surfaceMap d p)) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  ext i j
  rw [ambientGram_apply, actualAmbientMetricBilin_apply]
  change (givenAmbientBackgroundMetric G).tensor (Completion.surfaceMap d p)
      (mfderiv 𝓘(ℝ, Model 4) (𝓡 4) C.chart
        (C.chart.symm (Completion.surfaceMap d p)) (EuclideanSpace.basisFun (Fin 4) ℝ i))
      (mfderiv 𝓘(ℝ, Model 4) (𝓡 4) C.chart
        (C.chart.symm (Completion.surfaceMap d p)) (EuclideanSpace.basisFun (Fin 4) ℝ j)) =
    (givenAmbientBackgroundMetric G).tensor (C.chart (C.chart.symm (Completion.surfaceMap d p)))
      (mfderiv 𝓘(ℝ, Model 4) (𝓡 4) C.chart
        (C.chart.symm (Completion.surfaceMap d p)) (EuclideanSpace.basisFun (Fin 4) ℝ i))
      (mfderiv 𝓘(ℝ, Model 4) (𝓡 4) C.chart
        (C.chart.symm (Completion.surfaceMap d p)) (EuclideanSpace.basisFun (Fin 4) ℝ j))
  rw [C.chart.right_inv hp]

def actualChartAxisDomain (G : Completion.Geometry d) (C : AdaptedNormalChart G) :
    Set (Model 2) := {x | axisCoordinates x ∈ C.chart.source}

theorem actualChartAxisDomain_isOpen (G : Completion.Geometry d)
    (C : AdaptedNormalChart G) : IsOpen (actualChartAxisDomain G C) :=
  C.chart.open_source.preimage NativeNormalCurvatureTensor.axisInclusion.continuous

/-- Restriction along the literal original tangent axis, on the actual source
preimage.  No global base domain or smoothness outside the source is asserted. -/
theorem actualChartAxisAmbientGram_contDiffOn (G : Completion.Geometry d)
    (C : AdaptedNormalChart G) (i j : Fin 4) :
    ContDiffOn ℝ ∞ (fun x => actualChartAmbientGram G C (axisCoordinates x) i j)
      (actualChartAxisDomain G C) := by
  exact (actualChartAmbientGram_contDiffOn G C i j).comp
    NativeNormalCurvatureTensor.axisInclusion.contDiff.contDiffOn
    (fun x hx => hx)

end KnotHolonomy.ContractRevision20261025.NativeActualNormalGramSmooth

end
end

/- Original exact body 03: KnotHolonomy.ContractRevision20261025.NativePositiveNormalGram -/
section

/-!
Explicit oriented normalization of an actual positive symmetric form on the
original two normal coordinates.  No new norm on a manifold tangent space is
installed.  For a=H00, b=H01 and delta=H11-b^2/a, the actual columns are
e0/sqrt(a) and (e1-(b/a)e0)/sqrt(delta).  Positivity of both denominators is
proved from H, and the determinant is positive with the original order.

The smooth-family statements consume smoothness of three scalar coefficients
on their actual domain; they do not assert that an arbitrary chosen normal
metric has those coefficients smooth.  The separate same-G Gram supplier and
actual chart-gauge construction must supply and consume these hypotheses.
No normal connection, SO(2) atlas, Raw, or full03.06 result is asserted here.
-/

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option maxHeartbeats 500000
open Set Function
open scoped Topology ContDiff InnerProductSpace
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry

run_cmd do
  let env ← Lean.getEnv
  for name in #[
    `KnotHolonomy.ContractRevision20261025.NativePositiveNormalGram.gramFirst,
    `KnotHolonomy.ContractRevision20261025.NativePositiveNormalGram.gramCross,
    `KnotHolonomy.ContractRevision20261025.NativePositiveNormalGram.gramSecond,
    `KnotHolonomy.ContractRevision20261025.NativePositiveNormalGram.gramSchur,
    `KnotHolonomy.ContractRevision20261025.NativePositiveNormalGram.orthogonalSecond,
    `KnotHolonomy.ContractRevision20261025.NativePositiveNormalGram.gramFirst_positive,
    `KnotHolonomy.ContractRevision20261025.NativePositiveNormalGram.orthogonalSecond_ne_zero,
    `KnotHolonomy.ContractRevision20261025.NativePositiveNormalGram.first_orthogonalSecond,
    `KnotHolonomy.ContractRevision20261025.NativePositiveNormalGram.orthogonalSecond_self,
    `KnotHolonomy.ContractRevision20261025.NativePositiveNormalGram.gramSchur_positive,
    `KnotHolonomy.ContractRevision20261025.NativePositiveNormalGram.normalizedFirst,
    `KnotHolonomy.ContractRevision20261025.NativePositiveNormalGram.normalizedSecond,
    `KnotHolonomy.ContractRevision20261025.NativePositiveNormalGram.normalizedFirst_self,
    `KnotHolonomy.ContractRevision20261025.NativePositiveNormalGram.normalizedFirst_second,
    `KnotHolonomy.ContractRevision20261025.NativePositiveNormalGram.normalizedSecond_self,
    `KnotHolonomy.ContractRevision20261025.NativePositiveNormalGram.normalizer,
    `KnotHolonomy.ContractRevision20261025.NativePositiveNormalGram.normalizer_apply,
    `KnotHolonomy.ContractRevision20261025.NativePositiveNormalGram.normalizer_first_basis,
    `KnotHolonomy.ContractRevision20261025.NativePositiveNormalGram.normalizer_second_basis,
    `KnotHolonomy.ContractRevision20261025.NativePositiveNormalGram.normalizer_bilinear,
    `KnotHolonomy.ContractRevision20261025.NativePositiveNormalGram.normalizer_injective,
    `KnotHolonomy.ContractRevision20261025.NativePositiveNormalGram.normalizerEquiv,
    `KnotHolonomy.ContractRevision20261025.NativePositiveNormalGram.normalizerEquiv_apply,
    `KnotHolonomy.ContractRevision20261025.NativePositiveNormalGram.normalizer_det,
    `KnotHolonomy.ContractRevision20261025.NativePositiveNormalGram.normalizer_det_positive,
    `KnotHolonomy.ContractRevision20261025.NativePositiveNormalGram.normalizer_contDiffOn,
    `KnotHolonomy.ContractRevision20261025.NativePositiveNormalGram.normalizer_inverse_contDiffOn] do
    if env.contains name then
      throwError "Positive normal Gram declaration already has an owner: {name}"

namespace KnotHolonomy.ContractRevision20261025.NativePositiveNormalGram

def gramFirst (H : LinearMap.BilinForm ℝ (Model 2)) : ℝ :=
  H (EuclideanSpace.basisFun (Fin 2) ℝ 0) (EuclideanSpace.basisFun (Fin 2) ℝ 0)

def gramCross (H : LinearMap.BilinForm ℝ (Model 2)) : ℝ :=
  H (EuclideanSpace.basisFun (Fin 2) ℝ 0) (EuclideanSpace.basisFun (Fin 2) ℝ 1)

def gramSecond (H : LinearMap.BilinForm ℝ (Model 2)) : ℝ :=
  H (EuclideanSpace.basisFun (Fin 2) ℝ 1) (EuclideanSpace.basisFun (Fin 2) ℝ 1)

def gramSchur (H : LinearMap.BilinForm ℝ (Model 2)) : ℝ :=
  gramSecond H - gramCross H ^ 2 / gramFirst H

def orthogonalSecond (H : LinearMap.BilinForm ℝ (Model 2)) : Model 2 :=
  EuclideanSpace.basisFun (Fin 2) ℝ 1 -
    (gramCross H / gramFirst H) • EuclideanSpace.basisFun (Fin 2) ℝ 0

theorem gramFirst_positive (H : LinearMap.BilinForm ℝ (Model 2))
    (hp : ∀ v : Model 2, v ≠ 0 → 0 < H v v) : 0 < gramFirst H :=
  hp _ ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.ne_zero 0)

theorem orthogonalSecond_ne_zero (H : LinearMap.BilinForm ℝ (Model 2)) :
    orthogonalSecond H ≠ 0 := by
  intro h
  have hi := congrArg (fun v : Model 2 => v 1) h
  simpa [orthogonalSecond, EuclideanSpace.basisFun_apply] using hi

theorem first_orthogonalSecond (H : LinearMap.BilinForm ℝ (Model 2))
    (ha : gramFirst H ≠ 0) :
    H (EuclideanSpace.basisFun (Fin 2) ℝ 0) (orthogonalSecond H) = 0 := by
  simp only [orthogonalSecond, map_sub, map_smul, smul_eq_mul]
  change gramCross H - (gramCross H / gramFirst H) * gramFirst H = 0
  field_simp
  ring

theorem orthogonalSecond_self (H : LinearMap.BilinForm ℝ (Model 2))
    (hs : ∀ u v : Model 2, H u v = H v u) (ha : gramFirst H ≠ 0) :
    H (orthogonalSecond H) (orthogonalSecond H) = gramSchur H := by
  simp only [orthogonalSecond, map_sub, map_smul, LinearMap.sub_apply,
    LinearMap.smul_apply, smul_eq_mul]
  rw [hs (EuclideanSpace.basisFun (Fin 2) ℝ 1) (EuclideanSpace.basisFun (Fin 2) ℝ 0)]
  change gramSecond H - (gramCross H / gramFirst H) * gramCross H -
    (gramCross H / gramFirst H) *
      (gramCross H - (gramCross H / gramFirst H) * gramFirst H) =
        gramSecond H - gramCross H ^ 2 / gramFirst H
  field_simp
  <;> ring

theorem gramSchur_positive (H : LinearMap.BilinForm ℝ (Model 2))
    (hs : ∀ u v : Model 2, H u v = H v u)
    (hp : ∀ v : Model 2, v ≠ 0 → 0 < H v v) : 0 < gramSchur H := by
  rw [← orthogonalSecond_self H hs (ne_of_gt (gramFirst_positive H hp))]
  exact hp _ (orthogonalSecond_ne_zero H)

def normalizedFirst (H : LinearMap.BilinForm ℝ (Model 2)) : Model 2 :=
  (Real.sqrt (gramFirst H))⁻¹ • EuclideanSpace.basisFun (Fin 2) ℝ 0

def normalizedSecond (H : LinearMap.BilinForm ℝ (Model 2)) : Model 2 :=
  (Real.sqrt (gramSchur H))⁻¹ • orthogonalSecond H

theorem normalizedFirst_self (H : LinearMap.BilinForm ℝ (Model 2))
    (hp : ∀ v : Model 2, v ≠ 0 → 0 < H v v) :
    H (normalizedFirst H) (normalizedFirst H) = 1 := by
  have ha := gramFirst_positive H hp
  have hz : Real.sqrt (gramFirst H) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 ha)
  have hsq := Real.sq_sqrt (le_of_lt ha)
  simp only [normalizedFirst, map_smul, LinearMap.smul_apply, smul_eq_mul]
  change (Real.sqrt (gramFirst H))⁻¹ *
    ((Real.sqrt (gramFirst H))⁻¹ * gramFirst H) = 1
  field_simp
  <;> nlinarith

theorem normalizedFirst_second (H : LinearMap.BilinForm ℝ (Model 2))
    (ha : gramFirst H ≠ 0) : H (normalizedFirst H) (normalizedSecond H) = 0 := by
  simp only [normalizedFirst, normalizedSecond, map_smul, LinearMap.smul_apply,
    smul_eq_mul, first_orthogonalSecond H ha, mul_zero]

theorem normalizedSecond_self (H : LinearMap.BilinForm ℝ (Model 2))
    (hs : ∀ u v : Model 2, H u v = H v u)
    (hp : ∀ v : Model 2, v ≠ 0 → 0 < H v v) :
    H (normalizedSecond H) (normalizedSecond H) = 1 := by
  have hd := gramSchur_positive H hs hp
  have hz : Real.sqrt (gramSchur H) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hd)
  have hsq := Real.sq_sqrt (le_of_lt hd)
  simp only [normalizedSecond, map_smul, LinearMap.smul_apply, smul_eq_mul,
    orthogonalSecond_self H hs (ne_of_gt (gramFirst_positive H hp))]
  field_simp
  <;> nlinarith

/-- The explicit two columns as a continuous linear map on the original
Euclidean normal coordinate model. -/
def normalizer (H : LinearMap.BilinForm ℝ (Model 2)) : Model 2 →L[ℝ] Model 2 :=
  (PiLp.proj 2 (fun _ : Fin 2 => ℝ) 0).smulRight (normalizedFirst H) +
    (PiLp.proj 2 (fun _ : Fin 2 => ℝ) 1).smulRight (normalizedSecond H)

theorem normalizer_apply (H : LinearMap.BilinForm ℝ (Model 2)) (v : Model 2) :
    normalizer H v = v 0 • normalizedFirst H + v 1 • normalizedSecond H := rfl

theorem normalizer_first_basis (H : LinearMap.BilinForm ℝ (Model 2)) :
    normalizer H (EuclideanSpace.basisFun (Fin 2) ℝ 0) = normalizedFirst H := by
  simp [normalizer_apply, EuclideanSpace.basisFun_apply]

theorem normalizer_second_basis (H : LinearMap.BilinForm ℝ (Model 2)) :
    normalizer H (EuclideanSpace.basisFun (Fin 2) ℝ 1) = normalizedSecond H := by
  simp [normalizer_apply, EuclideanSpace.basisFun_apply]

theorem normalizer_bilinear (H : LinearMap.BilinForm ℝ (Model 2))
    (hs : ∀ u v : Model 2, H u v = H v u)
    (hp : ∀ v : Model 2, v ≠ 0 → 0 < H v v) (u v : Model 2) :
    H (normalizer H u) (normalizer H v) = inner ℝ u v := by
  have hcross := normalizedFirst_second H (ne_of_gt (gramFirst_positive H hp))
  have hcross' : H (normalizedSecond H) (normalizedFirst H) = 0 :=
    (hs _ _).trans hcross
  simp only [normalizer_apply, map_add, map_smul, LinearMap.add_apply,
    LinearMap.smul_apply, smul_eq_mul, normalizedFirst_self H hp,
    normalizedSecond_self H hs hp, hcross, hcross', mul_one, mul_zero,
    zero_mul, add_zero, zero_add]
  simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]

theorem normalizer_injective (H : LinearMap.BilinForm ℝ (Model 2))
    (hs : ∀ u v : Model 2, H u v = H v u)
    (hp : ∀ v : Model 2, v ≠ 0 → 0 < H v v) : Injective (normalizer H) := by
  apply LinearMap.ker_eq_bot.mp
  apply (Submodule.eq_bot_iff _).mpr
  intro v hv
  have h := normalizer_bilinear H hs hp v v
  change normalizer H v = 0 at hv
  rw [hv, map_zero] at h
  exact inner_self_eq_zero.mp h.symm

def normalizerEquiv (H : LinearMap.BilinForm ℝ (Model 2))
    (hs : ∀ u v : Model 2, H u v = H v u)
    (hp : ∀ v : Model 2, v ≠ 0 → 0 < H v v) : Model 2 ≃L[ℝ] Model 2 :=
  (LinearEquiv.ofBijective (normalizer H).toLinearMap
    ⟨normalizer_injective H hs hp,
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl
        (f := (normalizer H).toLinearMap)).mp (normalizer_injective H hs hp)⟩).toContinuousLinearEquiv

theorem normalizerEquiv_apply (H : LinearMap.BilinForm ℝ (Model 2))
    (hs : ∀ u v : Model 2, H u v = H v u)
    (hp : ∀ v : Model 2, v ≠ 0 → 0 < H v v) (v : Model 2) :
    normalizerEquiv H hs hp v = normalizer H v := rfl

/-- The original ordered determinant is positive, without an absolute value
or a compensating reversal of the normal-orientation convention. -/
theorem normalizer_det (H : LinearMap.BilinForm ℝ (Model 2)) :
    LinearMap.det (normalizer H).toLinearMap =
      (Real.sqrt (gramFirst H))⁻¹ * (Real.sqrt (gramSchur H))⁻¹ := by
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis,
    Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
    EuclideanSpace.basisFun_repr, normalizer_apply, normalizedFirst,
    normalizedSecond, orthogonalSecond, EuclideanSpace.basisFun_apply]

theorem normalizer_det_positive (H : LinearMap.BilinForm ℝ (Model 2))
    (hs : ∀ u v : Model 2, H u v = H v u)
    (hp : ∀ v : Model 2, v ≠ 0 → 0 < H v v) :
    0 < LinearMap.det (normalizer H).toLinearMap := by
  rw [normalizer_det]
  exact mul_pos (inv_pos.mpr (Real.sqrt_pos.2 (gramFirst_positive H hp)))
    (inv_pos.mpr (Real.sqrt_pos.2 (gramSchur_positive H hs hp)))

section SmoothFamily
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Actual scalar coefficient regularity is sufficient. No topology on a
moving tangent or an unproved ordinary moving-chart matrix is used. -/
theorem normalizer_contDiffOn (H : X → LinearMap.BilinForm ℝ (Model 2)) (U : Set X)
    (h00 : ContDiffOn ℝ ∞ (fun x => gramFirst (H x)) U)
    (h01 : ContDiffOn ℝ ∞ (fun x => gramCross (H x)) U)
    (h11 : ContDiffOn ℝ ∞ (fun x => gramSecond (H x)) U)
    (hs : ∀ x ∈ U, ∀ u v : Model 2, H x u v = H x v u)
    (hp : ∀ x ∈ U, ∀ v : Model 2, v ≠ 0 → 0 < H x v v) :
    ContDiffOn ℝ ∞ (fun x => normalizer (H x)) U := by
  have ha : ∀ x ∈ U, gramFirst (H x) ≠ 0 :=
    fun x hx => ne_of_gt (gramFirst_positive (H x) (hp x hx))
  have hd : ContDiffOn ℝ ∞ (fun x => gramSchur (H x)) U :=
    h11.sub ((h01.pow 2).div h00 ha)
  have hdn : ∀ x ∈ U, gramSchur (H x) ≠ 0 :=
    fun x hx => ne_of_gt (gramSchur_positive (H x) (hs x hx) (hp x hx))
  have hsa : ∀ x ∈ U, Real.sqrt (gramFirst (H x)) ≠ 0 :=
    fun x hx => ne_of_gt (Real.sqrt_pos.2 (gramFirst_positive (H x) (hp x hx)))
  have hsd : ∀ x ∈ U, Real.sqrt (gramSchur (H x)) ≠ 0 :=
    fun x hx => ne_of_gt (Real.sqrt_pos.2 (gramSchur_positive (H x) (hs x hx) (hp x hx)))
  have hfirst : ContDiffOn ℝ ∞ (fun x => normalizedFirst (H x)) U :=
    ((h00.sqrt ha).inv hsa).smul_const _
  have hsecond : ContDiffOn ℝ ∞ (fun x => normalizedSecond (H x)) U :=
    ((hd.sqrt hdn).inv hsd).smul
      (contDiffOn_const.sub ((h01.div h00 ha).smul_const _))
  exact ((ContinuousLinearMap.smulRightL ℝ (Model 2) (Model 2)
      (PiLp.proj 2 (fun _ : Fin 2 => ℝ) 0)).contDiff.comp_contDiffOn hfirst).add
    ((ContinuousLinearMap.smulRightL ℝ (Model 2) (Model 2)
      (PiLp.proj 2 (fun _ : Fin 2 => ℝ) 1)).contDiff.comp_contDiffOn hsecond)

/-- The partial inverse is smooth on the same actual positive domain. This
does not require positivity or any arbitrary extension outside that domain. -/
theorem normalizer_inverse_contDiffOn (H : X → LinearMap.BilinForm ℝ (Model 2)) (U : Set X)
    (h00 : ContDiffOn ℝ ∞ (fun x => gramFirst (H x)) U)
    (h01 : ContDiffOn ℝ ∞ (fun x => gramCross (H x)) U)
    (h11 : ContDiffOn ℝ ∞ (fun x => gramSecond (H x)) U)
    (hs : ∀ x ∈ U, ∀ u v : Model 2, H x u v = H x v u)
    (hp : ∀ x ∈ U, ∀ v : Model 2, v ≠ 0 → 0 < H x v v) :
    ContDiffOn ℝ ∞ (fun x => ContinuousLinearMap.inverse (normalizer (H x))) U := by
  intro x hx
  exact (contDiffAt_map_inverse (normalizerEquiv (H x) (hs x hx) (hp x hx))).comp_contDiffWithinAt x
    (normalizer_contDiffOn H U h00 h01 h11 hs hp x hx)

end SmoothFamily
end KnotHolonomy.ContractRevision20261025.NativePositiveNormalGram
end
end

/- Original exact body 04: KnotHolonomy.ContractRevision20261025.NativeActualNormalChartGauge -/
section

/-!
Actual fiber-linear reparametrization of an original adapted chart of the SAME G.

The gauge A is an explicit family of continuous linear equivalences of Model 2.
Its coefficients are assumed smooth only on the stated open base domain U.
No global smoothness of the arbitrarily extended A outside U is required.
The inverse family's smoothness is proved from inversion of continuous linear
maps. The actual four-coordinate maps are (u,v) |-> (u,A(u)v) and its inverse.

The new source is exactly the preimage of the old source inside base^-1(U).
The whole original surface equation, actual normal derivative vectors, quotient
classes, original transition and original orientation sign are retained.

This is a construction lemma conditional on the stated genuine local gauge.
Constructing A from the actual quotient Gram, proving its Euclidean metric
normalization, choosing a compatible normal connection and constructing a
coherent tubular/cone/end atlas are NOT supplied or assumed as conclusions.
In particular this source does not assert SO(2), PositiveNormalConvention,
GeometryConditions, a changed Raw object or the full 03.06 construction.
The physical geometry bundle is an earlier SOURCE-only dependency until the
parent separately performs its unchanged strict qualification and preservation.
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
open KnotHolonomy.ContractRevision20261025.NativeGivenGeometryAdaptedCharts
open KnotHolonomy.ContractRevision20261025.NativeActualSurfaceCoordinateDerivative
open KnotHolonomy.ContractRevision20261025.NativeActualNormalQuotientMetric
open KnotHolonomy.ContractRevision20261025.NativeActualNormalQuotientCoordinates
open KnotHolonomy.ContractRevision20261025.NativeAdaptedChartOrientationOperations
open KnotHolonomy.ContractRevision20261025.NativeNormalDiskThom

run_cmd do
  let env ← Lean.getEnv
  for name in #[
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalChartGauge.baseCoordinates_eq_coordinateSplit_fst,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalChartGauge.coordinateSplit_axisCoordinates,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalChartGauge.coordinateSplit_normalInclusion,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalChartGauge.gaugeDomain,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalChartGauge.gaugeDomain_isOpen,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalChartGauge.fiberGauge,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalChartGauge.coordinateSplit_fiberGauge,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalChartGauge.fiberGauge_base,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalChartGauge.fiberGauge_fixed_axis,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalChartGauge.fiberGauge_axis_add_normal,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalChartGauge.fiberGauge_fixed_of_normal_zero,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalChartGauge.fiberGauge_inverse_left,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalChartGauge.fiberGauge_inverse_right,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalChartGauge.fiberGauge_normal_zero_iff,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalChartGauge.gauge_inverse_contDiffOn,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalChartGauge.fiberGauge_contDiffOn,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalChartGauge.fiberGaugeOpenPartialHomeomorph,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalChartGauge.gaugedNormalChart,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalChartGauge.gaugedNormalChart_source,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalChartGauge.gaugedNormalChart_target,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalChartGauge.gaugedNormalChart_apply_axis,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalChartGauge.gaugedNormalChart_surfaceCoordinates,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalChartGauge.gaugedNormalChart_cover,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalChartGauge.fiberGauge_fderiv_normal,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalChartGauge.gaugedNormalChart_normalLinearMap,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalChartGauge.gaugedNormalChart_frame,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalChartGauge.gaugedNormalChart_quotientEquiv,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalChartGauge.gaugeDeterminant,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalChartGauge.gaugeDeterminant_coordinates,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalChartGauge.gaugedNormalChart_ambient_orientation,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalChartGauge.gaugedNormalChart_positive,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalChartGauge.gaugedNormalChart_baseTransition,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalChartGauge.gaugedNormalChart_normalTransition_at_surface,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalChartGauge.gaugedNormalChart_normalTransition,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalChartGauge.gaugedNormalChart_quotientMetric
  ] do
    if env.contains name then
      throwError "Actual normal chart gauge declaration already has an owner: {name}"

namespace KnotHolonomy.ContractRevision20261025.NativeActualNormalChartGauge

variable {K : Representative} {d : ImmersedDisk K}

theorem baseCoordinates_eq_coordinateSplit_fst (z : Model 4) :
    baseCoordinates z = (coordinateSplit z).1 := by
  change z 0 • EuclideanSpace.basisFun (Fin 2) ℝ 0 +
      z 1 • EuclideanSpace.basisFun (Fin 2) ℝ 1 =
    WithLp.toLp 2 ![z 0,z 1]
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [EuclideanSpace.basisFun_apply]

theorem coordinateSplit_axisCoordinates (x : Model 2) :
    coordinateSplit (axisCoordinates x) = (x,0) := by
  change
    (WithLp.toLp 2 ![(axisCoordinates x) 0,(axisCoordinates x) 1],
      WithLp.toLp 2 ![(axisCoordinates x) 2,(axisCoordinates x) 3]) = (x,0)
  change
    (WithLp.toLp 2 ![(x 0 • EuclideanSpace.basisFun (Fin 4) ℝ 0 +
        x 1 • EuclideanSpace.basisFun (Fin 4) ℝ 1) 0,
      (x 0 • EuclideanSpace.basisFun (Fin 4) ℝ 0 +
        x 1 • EuclideanSpace.basisFun (Fin 4) ℝ 1) 1],
    WithLp.toLp 2 ![(x 0 • EuclideanSpace.basisFun (Fin 4) ℝ 0 +
        x 1 • EuclideanSpace.basisFun (Fin 4) ℝ 1) 2,
      (x 0 • EuclideanSpace.basisFun (Fin 4) ℝ 0 +
        x 1 • EuclideanSpace.basisFun (Fin 4) ℝ 1) 3]) = (x,0)
  apply Prod.ext
  all_goals
    apply PiLp.ext
    intro i
    fin_cases i <;> simp [EuclideanSpace.basisFun_apply]

theorem coordinateSplit_normalInclusion (v : Model 2) :
    coordinateSplit (normalInclusion v) = (0,v) := by
  change
    (WithLp.toLp 2 ![(normalInclusion v) 0,(normalInclusion v) 1],
      WithLp.toLp 2 ![(normalInclusion v) 2,(normalInclusion v) 3]) = (0,v)
  rw [normalInclusion_formula]
  apply Prod.ext
  all_goals
    apply PiLp.ext
    intro i
    fin_cases i <;> simp [EuclideanSpace.basisFun_apply]

/-- Only this open set is used for smoothness; values of A outside it are not
asserted continuous. -/
def gaugeDomain (U : Set (Model 2)) : Set (Model 4) :=
  baseCoordinates ⁻¹' U

theorem gaugeDomain_isOpen (U : Set (Model 2)) (hU : IsOpen U) :
    IsOpen (gaugeDomain U) := by
  have hb : (baseCoordinates : Model 4 → Model 2) =
      fun z => (coordinateSplit z).1 :=
    funext baseCoordinates_eq_coordinateSplit_fst
  change IsOpen (baseCoordinates ⁻¹' U)
  rw [hb]
  exact hU.preimage (continuous_fst.comp coordinateSplit.continuous)

/-- Literal ordered coordinate gauge; no normal bundle or chart is replaced. -/
def fiberGauge (A : Model 2 → Model 2 ≃L[ℝ] Model 2) (z : Model 4) : Model 4 :=
  coordinateSplit.symm ((coordinateSplit z).1,
    A ((coordinateSplit z).1) ((coordinateSplit z).2))

theorem coordinateSplit_fiberGauge (A : Model 2 → Model 2 ≃L[ℝ] Model 2)
    (z : Model 4) :
    coordinateSplit (fiberGauge A z) =
      ((coordinateSplit z).1,A ((coordinateSplit z).1) ((coordinateSplit z).2)) :=
  coordinateSplit.apply_symm_apply _

theorem fiberGauge_base (A : Model 2 → Model 2 ≃L[ℝ] Model 2) (z : Model 4) :
    baseCoordinates (fiberGauge A z) = baseCoordinates z := by
  rw [baseCoordinates_eq_coordinateSplit_fst,baseCoordinates_eq_coordinateSplit_fst,
    coordinateSplit_fiberGauge]

theorem fiberGauge_fixed_axis (A : Model 2 → Model 2 ≃L[ℝ] Model 2)
    (x : Model 2) : fiberGauge A (axisCoordinates x) = axisCoordinates x := by
  apply coordinateSplit.injective
  rw [coordinateSplit_fiberGauge,coordinateSplit_axisCoordinates]
  simp only [map_zero]

theorem fiberGauge_axis_add_normal (A : Model 2 → Model 2 ≃L[ℝ] Model 2)
    (x v : Model 2) :
    fiberGauge A (axisCoordinates x + normalInclusion v) =
      axisCoordinates x + normalInclusion (A x v) := by
  apply coordinateSplit.injective
  rw [coordinateSplit_fiberGauge,map_add,coordinateSplit_axisCoordinates,
    coordinateSplit_normalInclusion,map_add,coordinateSplit_axisCoordinates,
    coordinateSplit_normalInclusion]
  apply Prod.ext <;> simp only [Prod.fst_add,Prod.snd_add,add_zero,zero_add]

theorem fiberGauge_fixed_of_normal_zero (A : Model 2 → Model 2 ≃L[ℝ] Model 2)
    (z : Model 4) (hz : (coordinateSplit z).2 = 0) : fiberGauge A z = z := by
  apply coordinateSplit.injective
  rw [coordinateSplit_fiberGauge,hz,map_zero]
  apply Prod.ext
  · rfl
  · exact hz.symm

theorem fiberGauge_inverse_left (A : Model 2 → Model 2 ≃L[ℝ] Model 2)
    (z : Model 4) : fiberGauge (fun x => (A x).symm) (fiberGauge A z) = z := by
  apply coordinateSplit.injective
  rw [coordinateSplit_fiberGauge,coordinateSplit_fiberGauge]
  simp only [ContinuousLinearEquiv.symm_apply_apply,Prod.mk.eta]

theorem fiberGauge_inverse_right (A : Model 2 → Model 2 ≃L[ℝ] Model 2)
    (z : Model 4) : fiberGauge A (fiberGauge (fun x => (A x).symm) z) = z := by
  apply coordinateSplit.injective
  rw [coordinateSplit_fiberGauge,coordinateSplit_fiberGauge]
  simp only [ContinuousLinearEquiv.apply_symm_apply,Prod.mk.eta]

theorem fiberGauge_normal_zero_iff (A : Model 2 → Model 2 ≃L[ℝ] Model 2)
    (z : Model 4) :
    (fiberGauge A z) 2 = 0 ∧ (fiberGauge A z) 3 = 0 ↔ z 2 = 0 ∧ z 3 = 0 := by
  rw [← coordinateSplit_normal_zero_iff,← coordinateSplit_normal_zero_iff,
    coordinateSplit_fiberGauge]
  exact (A ((coordinateSplit z).1)).map_eq_zero_iff

/-- Inverse coefficients are smooth on the same genuine open base domain;
this is a theorem, rather than a second compatibility input. -/
theorem gauge_inverse_contDiffOn (A : Model 2 → Model 2 ≃L[ℝ] Model 2)
    (U : Set (Model 2))
    (hA : ContDiffOn ℝ ∞ (fun x => (A x : Model 2 →L[ℝ] Model 2)) U) :
    ContDiffOn ℝ ∞ (fun x => ((A x).symm : Model 2 →L[ℝ] Model 2)) U := by
  intro x hx
  have h := (contDiffAt_map_inverse (A x)).comp_contDiffWithinAt x (hA x hx)
  simpa only [Function.comp_def,ContinuousLinearMap.inverse_equiv] using h

theorem fiberGauge_contDiffOn (A : Model 2 → Model 2 ≃L[ℝ] Model 2)
    (U : Set (Model 2))
    (hA : ContDiffOn ℝ ∞ (fun x => (A x : Model 2 →L[ℝ] Model 2)) U) :
    ContDiffOn ℝ ∞ (fiberGauge A) (gaugeDomain U) := by
  have hb : ContDiff ℝ ∞ (fun z : Model 4 => (coordinateSplit z).1) :=
    contDiff_fst.comp coordinateSplit.contDiff
  have hn : ContDiff ℝ ∞ (fun z : Model 4 => (coordinateSplit z).2) :=
    contDiff_snd.comp coordinateSplit.contDiff
  have hmap : MapsTo (fun z : Model 4 => (coordinateSplit z).1)
      (gaugeDomain U) U := by
    intro z hz
    change (coordinateSplit z).1 ∈ U
    rw [← baseCoordinates_eq_coordinateSplit_fst]
    exact hz
  have hcoeff : ContDiffOn ℝ ∞
      (fun z : Model 4 => (A ((coordinateSplit z).1) : Model 2 →L[ℝ] Model 2))
      (gaugeDomain U) := by
    simpa only [Function.comp_def] using hA.comp hb.contDiffOn hmap
  exact coordinateSplit.symm.contDiff.comp_contDiffOn
    (hb.contDiffOn.prodMk (hcoeff.clm_apply hn.contDiffOn))

/-- A genuine open partial homeomorphism on base^-1(U), with the actual
fiber inverse and both continuous directions. -/
def fiberGaugeOpenPartialHomeomorph (A : Model 2 → Model 2 ≃L[ℝ] Model 2)
    (U : Set (Model 2)) (hU : IsOpen U)
    (hA : ContDiffOn ℝ ∞ (fun x => (A x : Model 2 →L[ℝ] Model 2)) U) :
    OpenPartialHomeomorph (Model 4) (Model 4) where
  toFun := fiberGauge A
  invFun := fiberGauge (fun x => (A x).symm)
  source := gaugeDomain U
  target := gaugeDomain U
  map_source' := by
    intro z hz
    change baseCoordinates (fiberGauge A z) ∈ U
    rwa [fiberGauge_base]
  map_target' := by
    intro z hz
    change baseCoordinates (fiberGauge (fun x => (A x).symm) z) ∈ U
    rwa [fiberGauge_base]
  left_inv' := fun _ _ => fiberGauge_inverse_left A _
  right_inv' := fun _ _ => fiberGauge_inverse_right A _
  open_source := gaugeDomain_isOpen U hU
  open_target := gaugeDomain_isOpen U hU
  continuousOn_toFun := (fiberGauge_contDiffOn A U hA).continuousOn
  continuousOn_invFun :=
    (fiberGauge_contDiffOn (fun x => (A x).symm) U
      (gauge_inverse_contDiffOn A U hA)).continuousOn

/-- The actual reparametrized original chart on its maximal legitimate open
composition domain. The SAME G and the SAME whole surface image are used. -/
def gaugedNormalChart (G : Completion.Geometry d) (C : AdaptedNormalChart G)
    (A : Model 2 → Model 2 ≃L[ℝ] Model 2) (U : Set (Model 2)) (hU : IsOpen U)
    (hA : ContDiffOn ℝ ∞ (fun x => (A x : Model 2 →L[ℝ] Model 2)) U) :
    AdaptedNormalChart G := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  let F := fiberGaugeOpenPartialHomeomorph A U hU hA
  have hF : ContMDiffOn 𝓘(ℝ,Model 4) 𝓘(ℝ,Model 4) ∞ F F.source :=
    contMDiffOn_iff_contDiffOn.mpr (fiberGauge_contDiffOn A U hA)
  have hFi : ContMDiffOn 𝓘(ℝ,Model 4) 𝓘(ℝ,Model 4) ∞ F.symm F.target :=
    contMDiffOn_iff_contDiffOn.mpr
      (fiberGauge_contDiffOn (fun x => (A x).symm) U
        (gauge_inverse_contDiffOn A U hA))
  refine {
    chart := F.trans C.chart
    smooth := C.smooth.comp (hF.mono (fun _ hz => hz.1)) (fun _ hz => hz.2)
    smooth_inverse := hFi.comp
      (C.smooth_inverse.mono (fun _ hz => hz.1)) (fun _ hz => hz.2)
    surface_iff := ?_
  }
  intro z hz
  change C.chart (fiberGauge A z) ∈ range (Completion.surfaceMap d) ↔ _
  exact (C.surface_iff (fiberGauge A z) hz.2).trans (fiberGauge_normal_zero_iff A z)

theorem gaugedNormalChart_source (G : Completion.Geometry d) (C : AdaptedNormalChart G)
    (A : Model 2 → Model 2 ≃L[ℝ] Model 2) (U : Set (Model 2)) (hU : IsOpen U)
    (hA : ContDiffOn ℝ ∞ (fun x => (A x : Model 2 →L[ℝ] Model 2)) U) :
    (gaugedNormalChart G C A U hU hA).chart.source =
      gaugeDomain U ∩ fiberGauge A ⁻¹' C.chart.source := rfl

theorem gaugedNormalChart_target (G : Completion.Geometry d) (C : AdaptedNormalChart G)
    (A : Model 2 → Model 2 ≃L[ℝ] Model 2) (U : Set (Model 2)) (hU : IsOpen U)
    (hA : ContDiffOn ℝ ∞ (fun x => (A x : Model 2 →L[ℝ] Model 2)) U) :
    (gaugedNormalChart G C A U hU hA).chart.target =
      C.chart.target ∩ C.chart.symm ⁻¹' gaugeDomain U := rfl

theorem gaugedNormalChart_apply_axis (G : Completion.Geometry d)
    (C : AdaptedNormalChart G) (A : Model 2 → Model 2 ≃L[ℝ] Model 2)
    (U : Set (Model 2)) (hU : IsOpen U)
    (hA : ContDiffOn ℝ ∞ (fun x => (A x : Model 2 →L[ℝ] Model 2)) U) (x : Model 2) :
    (gaugedNormalChart G C A U hU hA).chart (axisCoordinates x) =
      C.chart (axisCoordinates x) := by
  change C.chart (fiberGauge A (axisCoordinates x)) = _
  rw [fiberGauge_fixed_axis]

theorem gaugedNormalChart_surfaceCoordinates (G : Completion.Geometry d)
    (C : AdaptedNormalChart G) (A : Model 2 → Model 2 ≃L[ℝ] Model 2)
    (U : Set (Model 2)) (hU : IsOpen U)
    (hA : ContDiffOn ℝ ∞ (fun x => (A x : Model 2 →L[ℝ] Model 2)) U)
    (p : Completion.Surface d)
    (hp : Completion.surfaceMap d p ∈ C.chart.target) :
    surfaceCoordinates G (gaugedNormalChart G C A U hU hA) p =
      surfaceCoordinates G C p := by
  change fiberGauge (fun x => (A x).symm) (surfaceCoordinates G C p) = _
  exact fiberGauge_fixed_of_normal_zero _ _ (surfaceCoordinates_normal_zero G C p hp)

theorem gaugedNormalChart_cover (G : Completion.Geometry d) (C : AdaptedNormalChart G)
    (A : Model 2 → Model 2 ≃L[ℝ] Model 2) (U : Set (Model 2)) (hU : IsOpen U)
    (hA : ContDiffOn ℝ ∞ (fun x => (A x : Model 2 →L[ℝ] Model 2)) U)
    (p : Completion.Surface d) (hp : Completion.surfaceMap d p ∈ C.chart.target)
    (hbase : baseCoordinates (surfaceCoordinates G C p) ∈ U) :
    Completion.surfaceMap d p ∈ (gaugedNormalChart G C A U hU hA).chart.target :=
  ⟨hp,hbase⟩

/-- The derivative on an actual normal vector is obtained by differentiating
the genuine fiber line. No full overlap germ or target compatibility is assumed. -/
theorem fiberGauge_fderiv_normal (A : Model 2 → Model 2 ≃L[ℝ] Model 2)
    (U : Set (Model 2)) (hU : IsOpen U)
    (hA : ContDiffOn ℝ ∞ (fun x => (A x : Model 2 →L[ℝ] Model 2)) U)
    (x : Model 2) (hx : x ∈ U) (v : Model 2) :
    fderiv ℝ (fiberGauge A) (axisCoordinates x) (normalInclusion v) =
      normalInclusion (A x v) := by
  have haxis : axisCoordinates x ∈ gaugeDomain U := by
    change baseCoordinates (axisCoordinates x) ∈ U
    rw [baseCoordinates_eq_coordinateSplit_fst,coordinateSplit_axisCoordinates]
    exact hx
  have hF : DifferentiableAt ℝ (fiberGauge A) (axisCoordinates x) :=
    ((fiberGauge_contDiffOn A U hA).contDiffAt
      ((gaugeDomain_isOpen U hU).mem_nhds haxis)).differentiableAt (by simp)
  have hL : HasFDerivAt (fun w : Model 2 => axisCoordinates x + normalInclusion w)
      normalInclusion 0 := by
    exact (normalInclusion.hasFDerivAt (x := (0 : Model 2))).const_add (axisCoordinates x)
  have hF0 : HasFDerivAt (fiberGauge A) (fderiv ℝ (fiberGauge A) (axisCoordinates x))
      (axisCoordinates x + normalInclusion (0 : Model 2)) := by
    simpa only [map_zero,add_zero] using hF.hasFDerivAt
  have hcomp := hF0.comp (0 : Model 2) hL
  have heq : (fiberGauge A ∘ (fun w : Model 2 => axisCoordinates x + normalInclusion w)) =
      (fun w => axisCoordinates x + normalInclusion (A x w)) := by
    funext w
    exact fiberGauge_axis_add_normal A x w
  have hR : HasFDerivAt (fun w : Model 2 => axisCoordinates x + normalInclusion (A x w))
      (normalInclusion.comp (A x).toContinuousLinearMap) 0 := by
    exact HasFDerivAt.of_isLittleOTVS <|
      (Asymptotics.IsLittleOTVS.zero _ _).congr_left fun w => by
        simp only [ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe,map_sub,
          add_sub_add_left_eq_sub,sub_self,Pi.zero_apply]
  rw [heq] at hcomp
  have hderiv := hcomp.unique hR
  exact congrArg (fun L : Model 2 →L[ℝ] Model 4 => L v) hderiv

/-- The actual normal derivative of the new chart is the old actual normal
derivative composed with A. The old-chart inverse is used only on its genuine
open inverse germ. -/
theorem gaugedNormalChart_normalLinearMap (G : Completion.Geometry d)
    (C : AdaptedNormalChart G) (A : Model 2 → Model 2 ≃L[ℝ] Model 2)
    (U : Set (Model 2)) (hU : IsOpen U)
    (hA : ContDiffOn ℝ ∞ (fun x => (A x : Model 2 →L[ℝ] Model 2)) U)
    (p : Completion.Surface d)
    (hp : Completion.surfaceMap d p ∈ (gaugedNormalChart G C A U hU hA).chart.target)
    (v : Model 2) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    chartNormalLinearMap G (gaugedNormalChart G C A U hU hA) p hp v =
      chartNormalLinearMap G C p hp.1
        (A (baseCoordinates (surfaceCoordinates G C p)) v) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  let C' := gaugedNormalChart G C A U hU hA
  let z := surfaceCoordinates G C p
  have hz : z ∈ C'.chart.source := by
    have h := C'.chart.map_target hp
    change surfaceCoordinates G C' p ∈ C'.chart.source at h
    rwa [gaugedNormalChart_surfaceCoordinates G C A U hU hA p hp.1] at h
  have he : (fun y => C.chart.symm (C'.chart y)) =ᶠ[𝓝 z] fiberGauge A := by
    filter_upwards [C'.chart.open_source.mem_nhds hz] with y hy
    change C.chart.symm (C.chart (fiberGauge A y)) = fiberGauge A y
    exact C.chart.left_inv hy.2
  have h := chartDifferentialEquiv_transition G C' C p hp hp.1 (normalInclusion v)
  rw [gaugedNormalChart_surfaceCoordinates G C A U hU hA p hp.1] at h
  rw [he.fderiv_eq] at h
  have hderiv : fderiv ℝ (fiberGauge A) z (normalInclusion v) =
      normalInclusion (A (baseCoordinates z) v) := by
    have hzaxis := surfaceCoordinates_axis_base G C p hp.1
    have hbase : baseCoordinates z ∈ U := hp.2
    have hh := fiberGauge_fderiv_normal A U hU hA (baseCoordinates z) hbase v
    rw [hzaxis] at hh
    exact hh
  rw [hderiv] at h
  exact h.symm

theorem gaugedNormalChart_frame (G : Completion.Geometry d) (C : AdaptedNormalChart G)
    (A : Model 2 → Model 2 ≃L[ℝ] Model 2) (U : Set (Model 2)) (hU : IsOpen U)
    (hA : ContDiffOn ℝ ∞ (fun x => (A x : Model 2 →L[ℝ] Model 2)) U)
    (p : Completion.Surface d)
    (hp : Completion.surfaceMap d p ∈ (gaugedNormalChart G C A U hU hA).chart.target)
    (i : Fin 2) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    chartNormalFrame G (gaugedNormalChart G C A U hU hA) p i =
      chartNormalLinearMap G C p hp.1
        (A (baseCoordinates (surfaceCoordinates G C p))
          (EuclideanSpace.basisFun (Fin 2) ℝ i)) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  rw [← chartNormalLinearMap_basis G (gaugedNormalChart G C A U hU hA) p hp i]
  exact gaugedNormalChart_normalLinearMap G C A U hU hA p hp _

theorem gaugedNormalChart_quotientEquiv (G : Completion.Geometry d)
    (C : AdaptedNormalChart G) (A : Model 2 → Model 2 ≃L[ℝ] Model 2)
    (U : Set (Model 2)) (hU : IsOpen U)
    (hA : ContDiffOn ℝ ∞ (fun x => (A x : Model 2 →L[ℝ] Model 2)) U)
    (p : Completion.Surface d)
    (hp : Completion.surfaceMap d p ∈ (gaugedNormalChart G C A U hU hA).chart.target)
    (v : Model 2) :
    chartNormalQuotientEquiv G (gaugedNormalChart G C A U hU hA) p hp v =
      chartNormalQuotientEquiv G C p hp.1
        (A (baseCoordinates (surfaceCoordinates G C p)) v) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  change (actualSurfaceTangentRange G p).mkQ
    (chartNormalLinearMap G (gaugedNormalChart G C A U hU hA) p hp v) =
      (actualSurfaceTangentRange G p).mkQ (chartNormalLinearMap G C p hp.1 _)
  rw [gaugedNormalChart_normalLinearMap]

/-- Ordered determinant in the ORIGINAL two normal coordinates. It is not an
absolute value or an assigned winding. -/
def gaugeDeterminant (A : Model 2 → Model 2 ≃L[ℝ] Model 2) (x : Model 2) : ℝ :=
  (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.det
    (fun i => A x (EuclideanSpace.basisFun (Fin 2) ℝ i))

/-- The same signed determinant as the literal determinant appearing in the
original PositiveOrthogonal definition. -/
theorem gaugeDeterminant_coordinates (A : Model 2 → Model 2 ≃L[ℝ] Model 2)
    (x : Model 2) :
    gaugeDeterminant A x =
      (A x (EuclideanSpace.basisFun (Fin 2) ℝ 0)) 0 *
        (A x (EuclideanSpace.basisFun (Fin 2) ℝ 1)) 1 -
      (A x (EuclideanSpace.basisFun (Fin 2) ℝ 0)) 1 *
        (A x (EuclideanSpace.basisFun (Fin 2) ℝ 1)) 0 := by
  change (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.det _ = _
  rw [Module.Basis.det_apply,Matrix.det_fin_two]
  simp only [Module.Basis.toMatrix_apply,OrthonormalBasis.coe_toBasis_repr_apply,
    EuclideanSpace.basisFun_repr,OrthonormalBasis.coe_toBasis] <;> ring

/-- The old actual ambient top form changes by this positive gauge's exact
signed determinant on the two normal slots, with the original slot order. -/
theorem gaugedNormalChart_ambient_orientation (G : Completion.Geometry d)
    (C : AdaptedNormalChart G) (A : Model 2 → Model 2 ≃L[ℝ] Model 2)
    (U : Set (Model 2)) (hU : IsOpen U)
    (hA : ContDiffOn ℝ ∞ (fun x => (A x : Model 2 →L[ℝ] Model 2)) U)
    (p : Completion.Surface d)
    (hp : Completion.surfaceMap d p ∈ (gaugedNormalChart G C A U hU hA).chart.target) :
    letI := G.ambientCharts
    letI := G.surfaceCharts
    ∀ v : Fin 2 → TangentSpace (𝓡 2) p,
      G.ambientOrientation.topForm (Completion.surfaceMap d p)
        ![mfderiv (𝓡 2) (𝓡 4) (Completion.surfaceMap d) p (v 0),
          mfderiv (𝓡 2) (𝓡 4) (Completion.surfaceMap d) p (v 1),
          chartNormalFrame G (gaugedNormalChart G C A U hU hA) p 0,
          chartNormalFrame G (gaugedNormalChart G C A U hU hA) p 1] =
        G.ambientOrientation.topForm (Completion.surfaceMap d p)
          ![mfderiv (𝓡 2) (𝓡 4) (Completion.surfaceMap d) p (v 0),
            mfderiv (𝓡 2) (𝓡 4) (Completion.surfaceMap d) p (v 1),
            chartNormalFrame G C p 0,chartNormalFrame G C p 1] *
          gaugeDeterminant A (baseCoordinates (surfaceCoordinates G C p)) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  intro v
  let B := G.ambientOrientation.topForm (Completion.surfaceMap d p)
  let s0 := mfderiv (𝓡 2) (𝓡 4) (Completion.surfaceMap d) p (v 0)
  let s1 := mfderiv (𝓡 2) (𝓡 4) (Completion.surfaceMap d) p (v 1)
  let L := chartNormalLinearMap G C p hp.1
  let F : (Model 2) [⋀^Fin 2]→ₗ[ℝ] ℝ :=
    ((B.toAlternatingMap.curryLeft s0).curryLeft s1).compLinearMap L
  let e := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  let x := baseCoordinates (surfaceCoordinates G C p)
  have h := congrArg (fun T : (Model 2) [⋀^Fin 2]→ₗ[ℝ] ℝ =>
    T (fun i => A x (e i))) (F.eq_smul_basis_det e)
  simp only [AlternatingMap.smul_apply,smul_eq_mul] at h
  have hg (i : Fin 2) := gaugedNormalChart_frame G C A U hU hA p hp i
  rw [hg 0,hg 1]
  have ho (i : Fin 2) := chartNormalLinearMap_basis G C p hp.1 i
  rw [← ho 0,← ho 1]
  have hvec (w : Fin 2 → Model 2) :
      F w = B ![s0,s1,L (w 0),L (w 1)] := by
    change B (Matrix.vecCons s0 (Matrix.vecCons s1 (fun i => L (w i)))) = _
    congr 1
    funext i
    fin_cases i <;> rfl
  rw [hvec,hvec] at h
  exact h

/-- Positivity is retained on EVERY original positive surface pair throughout
the new target. The sole sign input is det A > 0 on its explicit local domain. -/
theorem gaugedNormalChart_positive (G : Completion.Geometry d)
    (C : AdaptedNormalChart G) (A : Model 2 → Model 2 ≃L[ℝ] Model 2)
    (U : Set (Model 2)) (hU : IsOpen U)
    (hA : ContDiffOn ℝ ∞ (fun x => (A x : Model 2 →L[ℝ] Model 2)) U)
    (hdet : ∀ x ∈ U, 0 < gaugeDeterminant A x)
    (hC : PositiveNormalChartCondition G C) :
    PositiveNormalChartCondition G (gaugedNormalChart G C A U hU hA) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  intro p hp v hv
  rw [gaugedNormalChart_ambient_orientation G C A U hU hA p hp v]
  exact mul_pos (hC p hp.1 v hv) (hdet _ hp.2)

/-- The actual base transition is unchanged; no off-axis fiber-linearity of
the OLD overlap map is inferred from this local reparametrization. -/
theorem gaugedNormalChart_baseTransition (G : Completion.Geometry d)
    (C D : AdaptedNormalChart G) (A B : Model 2 → Model 2 ≃L[ℝ] Model 2)
    (U V : Set (Model 2)) (hU : IsOpen U) (hV : IsOpen V)
    (hA : ContDiffOn ℝ ∞ (fun x => (A x : Model 2 →L[ℝ] Model 2)) U)
    (hB : ContDiffOn ℝ ∞ (fun x => (B x : Model 2 →L[ℝ] Model 2)) V)
    (x : Model 2) :
    baseTransition G (gaugedNormalChart G C A U hU hA)
      (gaugedNormalChart G D B V hV hB) x = baseTransition G C D x := by
  change baseCoordinates (fiberGauge (fun y => (B y).symm)
    (D.chart.symm (C.chart (fiberGauge A (axisCoordinates x))))) = _
  rw [fiberGauge_base,fiberGauge_fixed_axis]
  rfl

/-- Conjugation is proved for the ORIGINAL derivative-defined transition by
its established identification with the actual normal quotient frames. -/
theorem gaugedNormalChart_normalTransition_at_surface (G : Completion.Geometry d)
    (C D : AdaptedNormalChart G) (A B : Model 2 → Model 2 ≃L[ℝ] Model 2)
    (U V : Set (Model 2)) (hU : IsOpen U) (hV : IsOpen V)
    (hA : ContDiffOn ℝ ∞ (fun x => (A x : Model 2 →L[ℝ] Model 2)) U)
    (hB : ContDiffOn ℝ ∞ (fun x => (B x : Model 2 →L[ℝ] Model 2)) V)
    (p : Completion.Surface d)
    (hpC : Completion.surfaceMap d p ∈ (gaugedNormalChart G C A U hU hA).chart.target)
    (hpD : Completion.surfaceMap d p ∈ (gaugedNormalChart G D B V hV hB).chart.target)
    (v : Model 2) :
    normalTransition G (gaugedNormalChart G C A U hU hA)
      (gaugedNormalChart G D B V hV hB)
      (baseCoordinates (surfaceCoordinates G C p)) v =
        (B (baseCoordinates (surfaceCoordinates G D p))).symm
          (normalTransition G C D (baseCoordinates (surfaceCoordinates G C p))
            (A (baseCoordinates (surfaceCoordinates G C p)) v)) := by
  let C' := gaugedNormalChart G C A U hU hA
  let D' := gaugedNormalChart G D B V hV hB
  have hnew := chartNormalQuotientChange_eq_original G C' D' p hpC hpD v
  rw [gaugedNormalChart_surfaceCoordinates G C A U hU hA p hpC.1] at hnew
  rw [← hnew,← chartNormalQuotientChange_eq_original G C D p hpC.1 hpD.1]
  apply (B (baseCoordinates (surfaceCoordinates G D p))).injective
  rw [ContinuousLinearEquiv.apply_symm_apply]
  apply (chartNormalQuotientEquiv G D p hpD.1).injective
  have hl := gaugedNormalChart_quotientEquiv G D B V hV hB p hpD
    (chartNormalQuotientChange G C' D' p hpC hpD v)
  have hr := gaugedNormalChart_quotientEquiv G C A U hU hA p hpC v
  calc
    _ = chartNormalQuotientEquiv G D' p hpD
        (chartNormalQuotientChange G C' D' p hpC hpD v) := hl.symm
    _ = chartNormalQuotientEquiv G C' p hpC v := by
      exact (chartNormalQuotientEquiv G D' p hpD).apply_symm_apply _
    _ = chartNormalQuotientEquiv G C p hpC.1
        (A (baseCoordinates (surfaceCoordinates G C p)) v) := hr
    _ = _ := by
      exact ((chartNormalQuotientEquiv G D p hpD.1).apply_symm_apply _).symm

/-- Exact original-coordinate formula on the actual overlap:
g_new(x)=B(b_old(x))^-1 o g_old(x) o A(x). -/
theorem gaugedNormalChart_normalTransition (G : Completion.Geometry d)
    (C D : AdaptedNormalChart G) (A B : Model 2 → Model 2 ≃L[ℝ] Model 2)
    (U V : Set (Model 2)) (hU : IsOpen U) (hV : IsOpen V)
    (hA : ContDiffOn ℝ ∞ (fun x => (A x : Model 2 →L[ℝ] Model 2)) U)
    (hB : ContDiffOn ℝ ∞ (fun x => (B x : Model 2 →L[ℝ] Model 2)) V)
    (x : Model 2)
    (hx : axisCoordinates x ∈ (gaugedNormalChart G C A U hU hA).chart.source)
    (hy : (gaugedNormalChart G C A U hU hA).chart (axisCoordinates x) ∈
      (gaugedNormalChart G D B V hV hB).chart.target) (v : Model 2) :
    normalTransition G (gaugedNormalChart G C A U hU hA)
      (gaugedNormalChart G D B V hV hB) x v =
        (B (baseTransition G C D x)).symm (normalTransition G C D x (A x v)) := by
  let C' := gaugedNormalChart G C A U hU hA
  have hnormal : (axisCoordinates x) 2 = 0 ∧ (axisCoordinates x) 3 = 0 := by
    apply (coordinateSplit_normal_zero_iff _).mp
    rw [coordinateSplit_axisCoordinates]
  obtain ⟨p,hp⟩ := (C'.surface_iff (axisCoordinates x) hx).mpr hnormal
  have hpC : Completion.surfaceMap d p ∈ C'.chart.target := by
    rw [hp]
    exact C'.chart.map_source hx
  have hpD : Completion.surfaceMap d p ∈
      (gaugedNormalChart G D B V hV hB).chart.target := by rwa [hp]
  have hcoords : surfaceCoordinates G C p = axisCoordinates x := by
    rw [← gaugedNormalChart_surfaceCoordinates G C A U hU hA p hpC.1]
    change C'.chart.symm (Completion.surfaceMap d p) = _
    rw [hp,C'.chart.left_inv hx]
  have hbase : baseCoordinates (surfaceCoordinates G C p) = x := by
    rw [hcoords,baseCoordinates_eq_coordinateSplit_fst,coordinateSplit_axisCoordinates]
  have hbaseD : baseCoordinates (surfaceCoordinates G D p) = baseTransition G C D x := by
    change baseCoordinates (D.chart.symm (Completion.surfaceMap d p)) = _
    rw [hp,gaugedNormalChart_apply_axis G C A U hU hA x]
    rfl
  have h := gaugedNormalChart_normalTransition_at_surface G C D A B U V hU hV hA hB
    p hpC hpD v
  rwa [hbase,hbaseD] at h

/-- The actual quotient metric of the reparametrized chart is the old actual
quotient metric evaluated on A's genuine columns. Euclidean normalization is
deliberately left for the subsequent Gram construction. -/
theorem gaugedNormalChart_quotientMetric (G : Completion.Geometry d)
    (C : AdaptedNormalChart G) (A : Model 2 → Model 2 ≃L[ℝ] Model 2)
    (U : Set (Model 2)) (hU : IsOpen U)
    (hA : ContDiffOn ℝ ∞ (fun x => (A x : Model 2 →L[ℝ] Model 2)) U)
    (p : Completion.Surface d)
    (hp : Completion.surfaceMap d p ∈ (gaugedNormalChart G C A U hU hA).chart.target)
    (u v : Model 2) :
    chartNormalQuotientMetric G (gaugedNormalChart G C A U hU hA) p hp u v =
      chartNormalQuotientMetric G C p hp.1
        (A (baseCoordinates (surfaceCoordinates G C p)) u)
        (A (baseCoordinates (surfaceCoordinates G C p)) v) := by
  change actualNormalQuotientMetric G p
    (chartNormalQuotientEquiv G (gaugedNormalChart G C A U hU hA) p hp u)
    (chartNormalQuotientEquiv G (gaugedNormalChart G C A U hU hA) p hp v) = _
  rw [gaugedNormalChart_quotientEquiv,gaugedNormalChart_quotientEquiv]
  rfl

end KnotHolonomy.ContractRevision20261025.NativeActualNormalChartGauge

/-!
Finite open-domain adapter. The input N is a TOTAL continuous-linear-map
coefficient function, but invertibility and smoothness are required ONLY on U.
Outside U the auxiliary equivalence is algebraically the identity; no global
smoothness or positive extension is claimed. The actual chart still has the
same retained target C.target intersect C.symm^-1(base^-1(U)).

The preceding 35 declarations and their exact source bytes remain unchanged.
The earlier geometry dependency has since completed the parent's strict native
checks; this appended source itself remains unexecuted and unqualified.
-/

run_cmd do
  let env ← Lean.getEnv
  for name in #[
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalChartGauge.localGaugeEquiv,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalChartGauge.localGaugeEquiv_coe_of_mem,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalChartGauge.localGaugeEquiv_eq_refl_of_not_mem,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalChartGauge.localGaugeEquiv_contDiffOn,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalChartGauge.localGaugeEquiv_inverse_of_mem,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalChartGauge.localGaugeEquiv_determinant,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalChartGauge.locallyGaugedNormalChart,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalChartGauge.locallyGaugedNormalChart_target,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalChartGauge.locallyGaugedNormalChart_cover,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalChartGauge.locallyGaugedNormalChart_positive
  ] do
    if env.contains name then
      throwError "Local gauge adapter declaration already has an owner: {name}"

namespace KnotHolonomy.ContractRevision20261025.NativeActualNormalChartGauge

variable {K : Representative} {d : ImmersedDisk K}

/-- No invertibility is imposed on N outside the actual open base domain. -/
def localGaugeEquiv (N : Model 2 → Model 2 →L[ℝ] Model 2)
    (U : Set (Model 2)) (hInv : ∀ x ∈ U, (N x).IsInvertible)
    (x : Model 2) : Model 2 ≃L[ℝ] Model 2 := by
  classical
  exact if hx : x ∈ U then Classical.choose (hInv x hx)
    else ContinuousLinearEquiv.refl ℝ (Model 2)

/-- The auxiliary total equivalence is exactly the GIVEN N throughout U. -/
theorem localGaugeEquiv_coe_of_mem (N : Model 2 → Model 2 →L[ℝ] Model 2)
    (U : Set (Model 2)) (hInv : ∀ x ∈ U, (N x).IsInvertible)
    (x : Model 2) (hx : x ∈ U) :
    (localGaugeEquiv N U hInv x : Model 2 →L[ℝ] Model 2) = N x := by
  simp only [localGaugeEquiv,dif_pos hx]
  exact Classical.choose_spec (hInv x hx)

/-- This is an algebraic extension statement, with no smoothness assertion at
or beyond the boundary of U. -/
theorem localGaugeEquiv_eq_refl_of_not_mem
    (N : Model 2 → Model 2 →L[ℝ] Model 2)
    (U : Set (Model 2)) (hInv : ∀ x ∈ U, (N x).IsInvertible)
    (x : Model 2) (hx : x ∉ U) :
    localGaugeEquiv N U hInv x = ContinuousLinearEquiv.refl ℝ (Model 2) := by
  simp only [localGaugeEquiv,dif_neg hx]

/-- Smoothness transfers by exact equality on U. It is not a new premise for
an independently chosen family of equivalences. -/
theorem localGaugeEquiv_contDiffOn (N : Model 2 → Model 2 →L[ℝ] Model 2)
    (U : Set (Model 2)) (hInv : ∀ x ∈ U, (N x).IsInvertible)
    (hN : ContDiffOn ℝ ∞ N U) :
    ContDiffOn ℝ ∞ (fun x => (localGaugeEquiv N U hInv x :
      Model 2 →L[ℝ] Model 2)) U :=
  hN.congr (fun x hx => localGaugeEquiv_coe_of_mem N U hInv x hx)

/-- On U the genuine inverse is the same partial-CLM inverse already used by
local smooth normalization. Nothing is claimed about N's inverse outside U. -/
theorem localGaugeEquiv_inverse_of_mem (N : Model 2 → Model 2 →L[ℝ] Model 2)
    (U : Set (Model 2)) (hInv : ∀ x ∈ U, (N x).IsInvertible)
    (x : Model 2) (hx : x ∈ U) :
    ((localGaugeEquiv N U hInv x).symm : Model 2 →L[ℝ] Model 2) =
      ContinuousLinearMap.inverse (N x) := by
  rw [← localGaugeEquiv_coe_of_mem N U hInv x hx,
    ContinuousLinearMap.inverse_equiv]

/-- The determinant input remains the signed determinant of the ACTUAL N in
the original ordered two normal coordinates. -/
theorem localGaugeEquiv_determinant (N : Model 2 → Model 2 →L[ℝ] Model 2)
    (U : Set (Model 2)) (hInv : ∀ x ∈ U, (N x).IsInvertible)
    (x : Model 2) (hx : x ∈ U) :
    gaugeDeterminant (localGaugeEquiv N U hInv) x =
      (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.det
        (fun i => N x (EuclideanSpace.basisFun (Fin 2) ℝ i)) := by
  unfold gaugeDeterminant
  apply congrArg (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.det
  funext i
  exact congrArg (fun L : Model 2 →L[ℝ] Model 2 =>
    L (EuclideanSpace.basisFun (Fin 2) ℝ i))
    (localGaugeEquiv_coe_of_mem N U hInv x hx)

/-- The preceding ACTUAL chart construction now consumes only the given
local smooth CLM and its pointwise invertibility on U. -/
def locallyGaugedNormalChart (G : Completion.Geometry d)
    (C : AdaptedNormalChart G) (N : Model 2 → Model 2 →L[ℝ] Model 2)
    (U : Set (Model 2)) (hU : IsOpen U)
    (hInv : ∀ x ∈ U, (N x).IsInvertible) (hN : ContDiffOn ℝ ∞ N U) :
    AdaptedNormalChart G :=
  gaugedNormalChart G C (localGaugeEquiv N U hInv) U hU
    (localGaugeEquiv_contDiffOn N U hInv hN)

theorem locallyGaugedNormalChart_target (G : Completion.Geometry d)
    (C : AdaptedNormalChart G) (N : Model 2 → Model 2 →L[ℝ] Model 2)
    (U : Set (Model 2)) (hU : IsOpen U)
    (hInv : ∀ x ∈ U, (N x).IsInvertible) (hN : ContDiffOn ℝ ∞ N U) :
    (locallyGaugedNormalChart G C N U hU hInv hN).chart.target =
      C.chart.target ∩ C.chart.symm ⁻¹' gaugeDomain U := rfl

theorem locallyGaugedNormalChart_cover (G : Completion.Geometry d)
    (C : AdaptedNormalChart G) (N : Model 2 → Model 2 →L[ℝ] Model 2)
    (U : Set (Model 2)) (hU : IsOpen U)
    (hInv : ∀ x ∈ U, (N x).IsInvertible) (hN : ContDiffOn ℝ ∞ N U)
    (p : Completion.Surface d) (hp : Completion.surfaceMap d p ∈ C.chart.target)
    (hbase : baseCoordinates (surfaceCoordinates G C p) ∈ U) :
    Completion.surfaceMap d p ∈
      (locallyGaugedNormalChart G C N U hU hInv hN).chart.target :=
  ⟨hp,hbase⟩

/-- The only extra sign input is positivity of the actual local determinant;
there is no positive extension requirement outside U. -/
theorem locallyGaugedNormalChart_positive (G : Completion.Geometry d)
    (C : AdaptedNormalChart G) (N : Model 2 → Model 2 →L[ℝ] Model 2)
    (U : Set (Model 2)) (hU : IsOpen U)
    (hInv : ∀ x ∈ U, (N x).IsInvertible) (hN : ContDiffOn ℝ ∞ N U)
    (hdet : ∀ x ∈ U, 0 <
      (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.det
        (fun i => N x (EuclideanSpace.basisFun (Fin 2) ℝ i)))
    (hC : PositiveNormalChartCondition G C) :
    PositiveNormalChartCondition G (locallyGaugedNormalChart G C N U hU hInv hN) := by
  apply gaugedNormalChart_positive G C (localGaugeEquiv N U hInv) U hU
    (localGaugeEquiv_contDiffOn N U hInv hN)
  · intro x hx
    rw [localGaugeEquiv_determinant N U hInv x hx]
    exact hdet x hx
  · exact hC

end KnotHolonomy.ContractRevision20261025.NativeActualNormalChartGauge
end
end

/- Original exact body 05: KnotHolonomy.ContractRevision20261025.NativeActualNormalGramNormalizer -/
section

/-!
Smooth oriented normalization of the actual quotient normal metric for an
arbitrary original adapted chart C of the SAME given G.  All coefficients
come from the already chosen givenAmbientBackgroundMetric G.

On the actual open axis preimage U, the tangent block A is positive definite.
The ordinary total matrix function H=N-C^T A^{-1} C is smooth on U, by the
explicit 2 by 2 inverse formula.  At every actual surface point its associated
bilinear form is proved equal to the pre-existing chartNormalQuotientMetric.
Pointwise existence of a surface preimage proves positivity and symmetry;
no smooth choice of a surface point, new tangent norm, or compatibility input
is used.  The existing explicit positive normalizer then supplies a smooth
invertible CLM family on precisely U, with positive signed determinant and
the exact original quotient pairing after normalization.

This supplies the actual matrix family required by the separate chart gauge.
It does not itself construct a gauged chart, claim SO(2) overlap, a compatible
normal connection, a tubular neighborhood, cone/product coherence or joint Raw.
-/

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open Set Function
open scoped Topology ContDiff Matrix InnerProductSpace
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDGeometry ASDNormalConventions
open KnotHolonomy.ContractRevision20261025.NativeActualSurfaceCoordinateDerivative
open KnotHolonomy.ContractRevision20261025.NativeActualNormalQuotientCoordinates
open KnotHolonomy.ContractRevision20261025.NativeActualNormalGram
open KnotHolonomy.ContractRevision20261025.NativeActualNormalGramSmooth
open KnotHolonomy.ContractRevision20261025.NativePositiveNormalGram

run_cmd do
  let env ← Lean.getEnv
  for name in #[
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalGramNormalizer.matrix_two_inverse_contDiffOn,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalGramNormalizer.axisTangentBlock,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalGramNormalizer.axisCrossBlock,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalGramNormalizer.axisNormalBlock,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalGramNormalizer.axisQuotientGram,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalGramNormalizer.axisQuotientForm,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalGramNormalizer.axis_surface_point_exists,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalGramNormalizer.surfaceBase_mem_axisDomain,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalGramNormalizer.axisTangentBlock_eq_tangentBlock,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalGramNormalizer.axisCrossBlock_eq_crossBlock,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalGramNormalizer.axisNormalBlock_eq_normalBlock,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalGramNormalizer.axisQuotientGram_eq_quotientGram,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalGramNormalizer.axisQuotientForm_eq_actual,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalGramNormalizer.axisQuotientForm_basis,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalGramNormalizer.axisTangentBlock_det_positive,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalGramNormalizer.axisQuotientForm_symmetric,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalGramNormalizer.axisQuotientForm_positive,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalGramNormalizer.axisTangentBlock_contDiffOn,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalGramNormalizer.axisCrossBlock_contDiffOn,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalGramNormalizer.axisNormalBlock_contDiffOn,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalGramNormalizer.axisTangentInverse_contDiffOn,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalGramNormalizer.axisQuotientGram_contDiffOn,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalGramNormalizer.axisQuotientForm_coeff_contDiffOn,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalGramNormalizer.actualNormalizingMap,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalGramNormalizer.actualNormalizingMap_contDiffOn,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalGramNormalizer.actualNormalizingMap_isInvertible,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalGramNormalizer.actualNormalizingMap_det_positive,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalGramNormalizer.actualNormalizingMap_inverse_contDiffOn,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalGramNormalizer.actualNormalizingMap_pairing,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalGramNormalizer.actualNormalizingMap_actual_pairing
  ] do
    if env.contains name then
      throwError "Actual quotient Gram normalizer declaration already has an owner: {name}"

namespace KnotHolonomy.ContractRevision20261025.NativeActualNormalGramNormalizer

section InverseCoefficients
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Only four original scalar entries and a nonzero determinant are needed.
The inverse is the ordinary existing matrix inverse, with no chosen norm. -/
theorem matrix_two_inverse_contDiffOn
    (A : X → Matrix (Fin 2) (Fin 2) ℝ) (U : Set X)
    (hA : ∀ i j, ContDiffOn ℝ ∞ (fun x => A x i j) U)
    (hne : ∀ x ∈ U, (A x).det ≠ 0) (i j : Fin 2) :
    ContDiffOn ℝ ∞ (fun x => (A x)⁻¹ i j) U := by
  have hd : ContDiffOn ℝ ∞ (fun x => (A x).det) U := by
    simpa only [Matrix.det_fin_two] using
      ((hA 0 0).mul (hA 1 1)).sub ((hA 0 1).mul (hA 1 0))
  have hi : ContDiffOn ℝ ∞ (fun x => ((A x).det)⁻¹) U := hd.inv hne
  fin_cases i <;> fin_cases j
  · simpa [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.adjugate_fin_two,
      smul_eq_mul] using hi.mul (hA 1 1)
  · simpa [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.adjugate_fin_two,
      smul_eq_mul] using hi.mul (hA 0 1).neg
  · simpa [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.adjugate_fin_two,
      smul_eq_mul] using hi.mul (hA 1 0).neg
  · simpa [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.adjugate_fin_two,
      smul_eq_mul] using hi.mul (hA 0 0)

end InverseCoefficients

variable {K : Representative} {d : ImmersedDisk K}

/-- These are literal blocks of the same smooth actual ambient Gram function. -/
def axisTangentBlock (G : Completion.Geometry d) (C : AdaptedNormalChart G)
    (x : Model 2) : Matrix (Fin 2) (Fin 2) ℝ :=
  fun i j => actualChartAmbientGram G C (axisCoordinates x)
    ⟨i.val, by omega⟩ ⟨j.val, by omega⟩

def axisCrossBlock (G : Completion.Geometry d) (C : AdaptedNormalChart G)
    (x : Model 2) : Matrix (Fin 2) (Fin 2) ℝ :=
  fun i j => actualChartAmbientGram G C (axisCoordinates x)
    ⟨i.val, by omega⟩ ⟨j.val + 2, by omega⟩

def axisNormalBlock (G : Completion.Geometry d) (C : AdaptedNormalChart G)
    (x : Model 2) : Matrix (Fin 2) (Fin 2) ℝ :=
  fun i j => actualChartAmbientGram G C (axisCoordinates x)
    ⟨i.val + 2, by omega⟩ ⟨j.val + 2, by omega⟩

/-- The total ordinary Schur expression has no surface-point choice. Its
geometric interpretation and regularity are asserted only on the actual U. -/
def axisQuotientGram (G : Completion.Geometry d) (C : AdaptedNormalChart G)
    (x : Model 2) : Matrix (Fin 2) (Fin 2) ℝ :=
  axisNormalBlock G C x -
    (axisCrossBlock G C x)ᵀ * (axisTangentBlock G C x)⁻¹ * axisCrossBlock G C x

/-- Use the original ordered Euclidean coordinate basis, without replacing
its norm or the already defined actual quotient metric. -/
def axisQuotientForm (G : Completion.Geometry d) (C : AdaptedNormalChart G)
    (x : Model 2) : LinearMap.BilinForm ℝ (Model 2) :=
  Matrix.toBilin (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
    (axisQuotientGram G C x)

/-- This is a pointwise existence argument, not a smooth choice of p. -/
theorem axis_surface_point_exists (G : Completion.Geometry d)
    (C : AdaptedNormalChart G) (x : Model 2)
    (hx : x ∈ actualChartAxisDomain G C) :
    ∃ p : Completion.Surface d,
      Completion.surfaceMap d p ∈ C.chart.target ∧
      C.chart.symm (Completion.surfaceMap d p) = axisCoordinates x := by
  have hz : axisCoordinates x ∈ C.chart.source := hx
  have hs : C.chart (axisCoordinates x) ∈ range (Completion.surfaceMap d) :=
    (C.surface_iff _ hz).mpr (by
      simp [NativeNormalMeridianPaths.axis_formula, EuclideanSpace.basisFun_apply])
  rcases hs with ⟨p, hp⟩
  refine ⟨p, ?_, ?_⟩
  · rw [hp]
    exact C.chart.map_source hz
  · rw [hp, C.chart.left_inv hz]

theorem surfaceBase_mem_axisDomain (G : Completion.Geometry d)
    (C : AdaptedNormalChart G) (p : Completion.Surface d)
    (hp : Completion.surfaceMap d p ∈ C.chart.target) :
    baseCoordinates (surfaceCoordinates G C p) ∈ actualChartAxisDomain G C := by
  change axisCoordinates (baseCoordinates (surfaceCoordinates G C p)) ∈ C.chart.source
  rw [surfaceCoordinates_axis_base G C p hp]
  exact C.chart.map_target hp

theorem axisTangentBlock_eq_tangentBlock (G : Completion.Geometry d)
    (C : AdaptedNormalChart G) (x : Model 2) (p : Completion.Surface d)
    (hp : Completion.surfaceMap d p ∈ C.chart.target)
    (hc : C.chart.symm (Completion.surfaceMap d p) = axisCoordinates x) :
    axisTangentBlock G C x = tangentBlock G C p hp := by
  have he := ambientGram_eq_actualChartAmbientGram G C p hp
  rw [hc] at he
  ext i j
  exact (congrArg (fun A : Matrix (Fin 4) (Fin 4) ℝ =>
    A ⟨i.val, by omega⟩ ⟨j.val, by omega⟩) he).symm

theorem axisCrossBlock_eq_crossBlock (G : Completion.Geometry d)
    (C : AdaptedNormalChart G) (x : Model 2) (p : Completion.Surface d)
    (hp : Completion.surfaceMap d p ∈ C.chart.target)
    (hc : C.chart.symm (Completion.surfaceMap d p) = axisCoordinates x) :
    axisCrossBlock G C x = crossBlock G C p hp := by
  have he := ambientGram_eq_actualChartAmbientGram G C p hp
  rw [hc] at he
  ext i j
  exact (congrArg (fun A : Matrix (Fin 4) (Fin 4) ℝ =>
    A ⟨i.val, by omega⟩ ⟨j.val + 2, by omega⟩) he).symm

theorem axisNormalBlock_eq_normalBlock (G : Completion.Geometry d)
    (C : AdaptedNormalChart G) (x : Model 2) (p : Completion.Surface d)
    (hp : Completion.surfaceMap d p ∈ C.chart.target)
    (hc : C.chart.symm (Completion.surfaceMap d p) = axisCoordinates x) :
    axisNormalBlock G C x = normalBlock G C p hp := by
  have he := ambientGram_eq_actualChartAmbientGram G C p hp
  rw [hc] at he
  ext i j
  exact (congrArg (fun A : Matrix (Fin 4) (Fin 4) ℝ =>
    A ⟨i.val + 2, by omega⟩ ⟨j.val + 2, by omega⟩) he).symm

/-- The Schur expression is the matrix of the pre-existing actual quotient,
with the same cross-block transpose and inverse ordering. -/
theorem axisQuotientGram_eq_quotientGram (G : Completion.Geometry d)
    (C : AdaptedNormalChart G) (x : Model 2) (p : Completion.Surface d)
    (hp : Completion.surfaceMap d p ∈ C.chart.target)
    (hc : C.chart.symm (Completion.surfaceMap d p) = axisCoordinates x) :
    axisQuotientGram G C x = quotientGram G C p hp := by
  unfold axisQuotientGram
  rw [axisNormalBlock_eq_normalBlock G C x p hp hc,
    axisCrossBlock_eq_crossBlock G C x p hp hc,
    axisTangentBlock_eq_tangentBlock G C x p hp hc]
  exact (quotientGram_eq_schur G C p hp).symm

/-- Equality of bilinear forms, not just equality of their diagonal values. -/
theorem axisQuotientForm_eq_actual (G : Completion.Geometry d)
    (C : AdaptedNormalChart G) (x : Model 2) (p : Completion.Surface d)
    (hp : Completion.surfaceMap d p ∈ C.chart.target)
    (hc : C.chart.symm (Completion.surfaceMap d p) = axisCoordinates x) :
    axisQuotientForm G C x = chartNormalQuotientMetric G C p hp := by
  unfold axisQuotientForm
  rw [axisQuotientGram_eq_quotientGram G C x p hp hc]
  exact Matrix.toBilin_toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
    (chartNormalQuotientMetric G C p hp)

theorem axisQuotientForm_basis (G : Completion.Geometry d)
    (C : AdaptedNormalChart G) (x : Model 2) (i j : Fin 2) :
    axisQuotientForm G C x (EuclideanSpace.basisFun (Fin 2) ℝ i)
      (EuclideanSpace.basisFun (Fin 2) ℝ j) = axisQuotientGram G C x i j := by
  have he := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℝ => A i j)
    (LinearMap.BilinForm.toMatrix_toBilin (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
      (axisQuotientGram G C x))
  simpa only [LinearMap.BilinForm.toMatrix_apply, OrthonormalBasis.coe_toBasis,
    axisQuotientForm] using he

theorem axisTangentBlock_det_positive (G : Completion.Geometry d)
    (C : AdaptedNormalChart G) (x : Model 2)
    (hx : x ∈ actualChartAxisDomain G C) :
    0 < (axisTangentBlock G C x).det := by
  rcases axis_surface_point_exists G C x hx with ⟨p, hp, hc⟩
  rw [axisTangentBlock_eq_tangentBlock G C x p hp hc]
  exact tangentBlock_det_pos G C p hp

theorem axisQuotientForm_symmetric (G : Completion.Geometry d)
    (C : AdaptedNormalChart G) (x : Model 2)
    (hx : x ∈ actualChartAxisDomain G C) (u v : Model 2) :
    axisQuotientForm G C x u v = axisQuotientForm G C x v u := by
  rcases axis_surface_point_exists G C x hx with ⟨p, hp, hc⟩
  rw [axisQuotientForm_eq_actual G C x p hp hc]
  exact chartNormalQuotientMetric_symmetric G C p hp u v

theorem axisQuotientForm_positive (G : Completion.Geometry d)
    (C : AdaptedNormalChart G) (x : Model 2)
    (hx : x ∈ actualChartAxisDomain G C) (v : Model 2) (hv : v ≠ 0) :
    0 < axisQuotientForm G C x v v := by
  rcases axis_surface_point_exists G C x hx with ⟨p, hp, hc⟩
  rw [axisQuotientForm_eq_actual G C x p hp hc]
  exact chartNormalQuotientMetric_positive G C p hp v hv

theorem axisTangentBlock_contDiffOn (G : Completion.Geometry d)
    (C : AdaptedNormalChart G) (i j : Fin 2) :
    ContDiffOn ℝ ∞ (fun x => axisTangentBlock G C x i j)
      (actualChartAxisDomain G C) :=
  actualChartAxisAmbientGram_contDiffOn G C ⟨i.val, by omega⟩ ⟨j.val, by omega⟩

theorem axisCrossBlock_contDiffOn (G : Completion.Geometry d)
    (C : AdaptedNormalChart G) (i j : Fin 2) :
    ContDiffOn ℝ ∞ (fun x => axisCrossBlock G C x i j)
      (actualChartAxisDomain G C) :=
  actualChartAxisAmbientGram_contDiffOn G C ⟨i.val, by omega⟩ ⟨j.val + 2, by omega⟩

theorem axisNormalBlock_contDiffOn (G : Completion.Geometry d)
    (C : AdaptedNormalChart G) (i j : Fin 2) :
    ContDiffOn ℝ ∞ (fun x => axisNormalBlock G C x i j)
      (actualChartAxisDomain G C) :=
  actualChartAxisAmbientGram_contDiffOn G C ⟨i.val + 2, by omega⟩ ⟨j.val + 2, by omega⟩

theorem axisTangentInverse_contDiffOn (G : Completion.Geometry d)
    (C : AdaptedNormalChart G) (i j : Fin 2) :
    ContDiffOn ℝ ∞ (fun x => (axisTangentBlock G C x)⁻¹ i j)
      (actualChartAxisDomain G C) :=
  matrix_two_inverse_contDiffOn (axisTangentBlock G C) (actualChartAxisDomain G C)
    (axisTangentBlock_contDiffOn G C)
    (fun x hx => ne_of_gt (axisTangentBlock_det_positive G C x hx)) i j

/-- Every coefficient of the exact same Schur matrix is smooth on U. -/
theorem axisQuotientGram_contDiffOn (G : Completion.Geometry d)
    (C : AdaptedNormalChart G) (i j : Fin 2) :
    ContDiffOn ℝ ∞ (fun x => axisQuotientGram G C x i j)
      (actualChartAxisDomain G C) := by
  change ContDiffOn ℝ ∞ (fun x => axisNormalBlock G C x i j -
    ((axisCrossBlock G C x)ᵀ * (axisTangentBlock G C x)⁻¹ * axisCrossBlock G C x) i j)
      (actualChartAxisDomain G C)
  apply (axisNormalBlock_contDiffOn G C i j).sub
  simp only [Matrix.mul_apply, Matrix.transpose_apply]
  apply ContDiffOn.sum
  intro k _
  apply ContDiffOn.mul
  · apply ContDiffOn.sum
    intro l _
    exact (axisCrossBlock_contDiffOn G C l i).mul
      (axisTangentInverse_contDiffOn G C l k)
  · exact axisCrossBlock_contDiffOn G C k j

theorem axisQuotientForm_coeff_contDiffOn (G : Completion.Geometry d)
    (C : AdaptedNormalChart G) (i j : Fin 2) :
    ContDiffOn ℝ ∞ (fun x => axisQuotientForm G C x
      (EuclideanSpace.basisFun (Fin 2) ℝ i) (EuclideanSpace.basisFun (Fin 2) ℝ j))
      (actualChartAxisDomain G C) :=
  (axisQuotientGram_contDiffOn G C i j).congr
    (fun x _ => axisQuotientForm_basis G C x i j)

/-- The actual explicit CLM family, defined by the same quotient form. -/
def actualNormalizingMap (G : Completion.Geometry d) (C : AdaptedNormalChart G)
    (x : Model 2) : Model 2 →L[ℝ] Model 2 :=
  normalizer (axisQuotientForm G C x)

theorem actualNormalizingMap_contDiffOn (G : Completion.Geometry d)
    (C : AdaptedNormalChart G) :
    ContDiffOn ℝ ∞ (actualNormalizingMap G C) (actualChartAxisDomain G C) :=
  normalizer_contDiffOn (axisQuotientForm G C) (actualChartAxisDomain G C)
    (axisQuotientForm_coeff_contDiffOn G C 0 0)
    (axisQuotientForm_coeff_contDiffOn G C 0 1)
    (axisQuotientForm_coeff_contDiffOn G C 1 1)
    (axisQuotientForm_symmetric G C) (axisQuotientForm_positive G C)

theorem actualNormalizingMap_isInvertible (G : Completion.Geometry d)
    (C : AdaptedNormalChart G) (x : Model 2)
    (hx : x ∈ actualChartAxisDomain G C) :
    (actualNormalizingMap G C x).IsInvertible :=
  ⟨normalizerEquiv (axisQuotientForm G C x)
    (axisQuotientForm_symmetric G C x hx) (axisQuotientForm_positive G C x hx), rfl⟩

theorem actualNormalizingMap_det_positive (G : Completion.Geometry d)
    (C : AdaptedNormalChart G) (x : Model 2)
    (hx : x ∈ actualChartAxisDomain G C) :
    0 < LinearMap.det (actualNormalizingMap G C x).toLinearMap :=
  normalizer_det_positive (axisQuotientForm G C x)
    (axisQuotientForm_symmetric G C x hx) (axisQuotientForm_positive G C x hx)

theorem actualNormalizingMap_inverse_contDiffOn (G : Completion.Geometry d)
    (C : AdaptedNormalChart G) :
    ContDiffOn ℝ ∞ (fun x => ContinuousLinearMap.inverse (actualNormalizingMap G C x))
      (actualChartAxisDomain G C) :=
  normalizer_inverse_contDiffOn (axisQuotientForm G C) (actualChartAxisDomain G C)
    (axisQuotientForm_coeff_contDiffOn G C 0 0)
    (axisQuotientForm_coeff_contDiffOn G C 0 1)
    (axisQuotientForm_coeff_contDiffOn G C 1 1)
    (axisQuotientForm_symmetric G C) (axisQuotientForm_positive G C)

theorem actualNormalizingMap_pairing (G : Completion.Geometry d)
    (C : AdaptedNormalChart G) (x : Model 2)
    (hx : x ∈ actualChartAxisDomain G C) (u v : Model 2) :
    axisQuotientForm G C x (actualNormalizingMap G C x u)
      (actualNormalizingMap G C x v) = inner ℝ u v :=
  normalizer_bilinear (axisQuotientForm G C x)
    (axisQuotientForm_symmetric G C x hx) (axisQuotientForm_positive G C x hx) u v

/-- Exact normalization of the original same-p chart-normal quotient metric.
No chart/source/target/frame or orientation convention is changed here. -/
theorem actualNormalizingMap_actual_pairing (G : Completion.Geometry d)
    (C : AdaptedNormalChart G) (p : Completion.Surface d)
    (hp : Completion.surfaceMap d p ∈ C.chart.target) (u v : Model 2) :
    chartNormalQuotientMetric G C p hp
      (actualNormalizingMap G C (baseCoordinates (surfaceCoordinates G C p)) u)
      (actualNormalizingMap G C (baseCoordinates (surfaceCoordinates G C p)) v) =
        inner ℝ u v := by
  have hx := surfaceBase_mem_axisDomain G C p hp
  have hc : C.chart.symm (Completion.surfaceMap d p) =
      axisCoordinates (baseCoordinates (surfaceCoordinates G C p)) :=
    (surfaceCoordinates_axis_base G C p hp).symm
  rw [← axisQuotientForm_eq_actual G C
    (baseCoordinates (surfaceCoordinates G C p)) p hp hc]
  exact actualNormalizingMap_pairing G C _ hx u v

end KnotHolonomy.ContractRevision20261025.NativeActualNormalGramNormalizer

end
end

/- Original exact body 06: KnotHolonomy.ContractRevision20261025.NativeActualNormalizedNormalCharts -/
section

/-!
Actual normalized adapted charts for the same given completion G.
The already constructed actual quotient Gram family supplies every local
invertibility, smoothness and signed determinant input of the genuine gauge.
The open domain is exactly the original chart's literal axis-source preimage.

Every surface point in the old target stays in the new target.  Original
positive charts stay positive for the same ambient/surface orientations.  At
each such point the new actual quotient metric is exactly the original
Euclidean pairing.  Applying this operation to the existing given positive
chart family supplies a covering positive normalized family over every G.

No smooth extension outside the actual open domain is asserted.  This source
does not claim normal-transition SO(2), a normal connection, whole-Model2
connection smoothness, a common fiber-linear tubular atlas, ConeNormalForm,
ProductEndNormalForm coherence, or a joint Raw construction.
-/

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open Set Function
open scoped Topology ContDiff InnerProductSpace
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDGeometry ASDNormalConventions
open KnotHolonomy.ContractRevision20261025.NativeActualSurfaceCoordinateDerivative
open KnotHolonomy.ContractRevision20261025.NativeActualNormalQuotientCoordinates
open KnotHolonomy.ContractRevision20261025.NativeActualNormalGramSmooth
open KnotHolonomy.ContractRevision20261025.NativeActualNormalGramNormalizer
open KnotHolonomy.ContractRevision20261025.NativeActualNormalChartGauge
open KnotHolonomy.ContractRevision20261025.NativeGivenGeometryPositiveCharts

run_cmd do
  let env ← Lean.getEnv
  for name in #[
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalizedNormalCharts.normalizedNormalChart,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalizedNormalCharts.normalizedNormalChart_target,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalizedNormalCharts.normalizedNormalChart_cover,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalizedNormalCharts.normalizedNormalChart_surface_target_iff,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalizedNormalCharts.normalizedNormalChart_surfaceCoordinates,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalizedNormalCharts.actualNormalizingMap_oriented_columns,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalizedNormalCharts.normalizedNormalChart_positive,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalizedNormalCharts.normalizedNormalChart_quotientMetric,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalizedNormalCharts.normalizedNormalChart_quotientMetric_of_original_target,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalizedNormalCharts.givenNormalizedNormalCharts,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalizedNormalCharts.givenNormalizedNormalCharts_cover,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalizedNormalCharts.givenNormalizedNormalCharts_positive,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalizedNormalCharts.givenNormalizedNormalCharts_quotientMetric
  ] do
    if env.contains name then
      throwError "Actual normalized chart declaration already has an owner: {name}"

namespace KnotHolonomy.ContractRevision20261025.NativeActualNormalizedNormalCharts

variable {K : Representative} {d : ImmersedDisk K}

/-- The same original C genuinely reparametrized by its ACTUAL normalizer. -/
def normalizedNormalChart (G : Completion.Geometry d) (C : AdaptedNormalChart G) :
    AdaptedNormalChart G :=
  locallyGaugedNormalChart G C (actualNormalizingMap G C) (actualChartAxisDomain G C)
    (actualChartAxisDomain_isOpen G C) (actualNormalizingMap_isInvertible G C)
    (actualNormalizingMap_contDiffOn G C)

theorem normalizedNormalChart_target (G : Completion.Geometry d)
    (C : AdaptedNormalChart G) :
    (normalizedNormalChart G C).chart.target =
      C.chart.target ∩ C.chart.symm ⁻¹' gaugeDomain (actualChartAxisDomain G C) := rfl

/-- All old target surface points are retained, not only the center point. -/
theorem normalizedNormalChart_cover (G : Completion.Geometry d)
    (C : AdaptedNormalChart G) (p : Completion.Surface d)
    (hp : Completion.surfaceMap d p ∈ C.chart.target) :
    Completion.surfaceMap d p ∈ (normalizedNormalChart G C).chart.target :=
  locallyGaugedNormalChart_cover G C (actualNormalizingMap G C)
    (actualChartAxisDomain G C) (actualChartAxisDomain_isOpen G C)
    (actualNormalizingMap_isInvertible G C) (actualNormalizingMap_contDiffOn G C)
    p hp (surfaceBase_mem_axisDomain G C p hp)

theorem normalizedNormalChart_surface_target_iff (G : Completion.Geometry d)
    (C : AdaptedNormalChart G) (p : Completion.Surface d) :
    Completion.surfaceMap d p ∈ (normalizedNormalChart G C).chart.target ↔
      Completion.surfaceMap d p ∈ C.chart.target := by
  constructor
  · exact fun hp => hp.1
  · exact normalizedNormalChart_cover G C p

theorem normalizedNormalChart_surfaceCoordinates (G : Completion.Geometry d)
    (C : AdaptedNormalChart G) (p : Completion.Surface d)
    (hp : Completion.surfaceMap d p ∈ C.chart.target) :
    surfaceCoordinates G (normalizedNormalChart G C) p = surfaceCoordinates G C p :=
  gaugedNormalChart_surfaceCoordinates G C
    (localGaugeEquiv (actualNormalizingMap G C) (actualChartAxisDomain G C)
      (actualNormalizingMap_isInvertible G C))
    (actualChartAxisDomain G C) (actualChartAxisDomain_isOpen G C)
    (localGaugeEquiv_contDiffOn (actualNormalizingMap G C) (actualChartAxisDomain G C)
      (actualNormalizingMap_isInvertible G C) (actualNormalizingMap_contDiffOn G C)) p hp

/-- Translate the already proved signed determinant into the gauge's exact
ordered-column convention. No absolute determinant or sign choice is used. -/
theorem actualNormalizingMap_oriented_columns (G : Completion.Geometry d)
    (C : AdaptedNormalChart G) (x : Model 2) (hx : x ∈ actualChartAxisDomain G C) :
    0 < (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.det
      (fun i => actualNormalizingMap G C x (EuclideanSpace.basisFun (Fin 2) ℝ i)) := by
  have he : (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.det
      (fun i => actualNormalizingMap G C x (EuclideanSpace.basisFun (Fin 2) ℝ i)) =
        LinearMap.det (actualNormalizingMap G C x).toLinearMap := by
    have hdet := Module.Basis.det_comp (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
      (actualNormalizingMap G C x).toLinearMap
      (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
    rw [Module.Basis.det_self, mul_one] at hdet
    simpa only [Function.comp_def, OrthonormalBasis.coe_toBasis,
      ContinuousLinearMap.coe_coe] using hdet
  rw [he]
  exact actualNormalizingMap_det_positive G C x hx

theorem normalizedNormalChart_positive (G : Completion.Geometry d)
    (C : AdaptedNormalChart G) (hC : PositiveNormalChartCondition G C) :
    PositiveNormalChartCondition G (normalizedNormalChart G C) :=
  locallyGaugedNormalChart_positive G C (actualNormalizingMap G C)
    (actualChartAxisDomain G C) (actualChartAxisDomain_isOpen G C)
    (actualNormalizingMap_isInvertible G C) (actualNormalizingMap_contDiffOn G C)
    (actualNormalizingMap_oriented_columns G C) hC

/-- Exact pairing in the NEW actual quotient chart, proved from the old
actual quotient and the same normalizing CLM at the same surface point. -/
theorem normalizedNormalChart_quotientMetric (G : Completion.Geometry d)
    (C : AdaptedNormalChart G) (p : Completion.Surface d)
    (hp : Completion.surfaceMap d p ∈ (normalizedNormalChart G C).chart.target)
    (u v : Model 2) :
    chartNormalQuotientMetric G (normalizedNormalChart G C) p hp u v = inner ℝ u v := by
  let N := actualNormalizingMap G C
  let U := actualChartAxisDomain G C
  let A := localGaugeEquiv N U (actualNormalizingMap_isInvertible G C)
  have hA := localGaugeEquiv_contDiffOn N U (actualNormalizingMap_isInvertible G C)
    (actualNormalizingMap_contDiffOn G C)
  have hx : baseCoordinates (surfaceCoordinates G C p) ∈ U := hp.2
  have hmap := localGaugeEquiv_coe_of_mem N U (actualNormalizingMap_isInvertible G C)
    (baseCoordinates (surfaceCoordinates G C p)) hx
  have hu : A (baseCoordinates (surfaceCoordinates G C p)) u =
      N (baseCoordinates (surfaceCoordinates G C p)) u :=
    congrArg (fun L : Model 2 →L[ℝ] Model 2 => L u) hmap
  have hv : A (baseCoordinates (surfaceCoordinates G C p)) v =
      N (baseCoordinates (surfaceCoordinates G C p)) v :=
    congrArg (fun L : Model 2 →L[ℝ] Model 2 => L v) hmap
  calc
    chartNormalQuotientMetric G (normalizedNormalChart G C) p hp u v =
        chartNormalQuotientMetric G C p hp.1
          (A (baseCoordinates (surfaceCoordinates G C p)) u)
          (A (baseCoordinates (surfaceCoordinates G C p)) v) :=
      gaugedNormalChart_quotientMetric G C A U (actualChartAxisDomain_isOpen G C)
        hA p hp u v
    _ = chartNormalQuotientMetric G C p hp.1
          (N (baseCoordinates (surfaceCoordinates G C p)) u)
          (N (baseCoordinates (surfaceCoordinates G C p)) v) :=
      congrArg₂ (fun a b : Model 2 => chartNormalQuotientMetric G C p hp.1 a b) hu hv
    _ = inner ℝ u v := actualNormalizingMap_actual_pairing G C p hp.1 u v

/-- The exact assertion at every original target point, with its new target
membership supplied rather than postulated. -/
theorem normalizedNormalChart_quotientMetric_of_original_target
    (G : Completion.Geometry d) (C : AdaptedNormalChart G)
    (p : Completion.Surface d) (hp : Completion.surfaceMap d p ∈ C.chart.target)
    (u v : Model 2) :
    chartNormalQuotientMetric G (normalizedNormalChart G C) p
      (normalizedNormalChart_cover G C p hp) u v = inner ℝ u v :=
  normalizedNormalChart_quotientMetric G C p (normalizedNormalChart_cover G C p hp) u v

/-- A covering positive normalized family over EVERY original given G. -/
def givenNormalizedNormalCharts (G : Completion.Geometry d) :
    Completion.Surface d → AdaptedNormalChart G :=
  fun p => normalizedNormalChart G (givenPositiveNormalCharts G p)

theorem givenNormalizedNormalCharts_cover (G : Completion.Geometry d)
    (p : Completion.Surface d) :
    Completion.surfaceMap d p ∈ (givenNormalizedNormalCharts G p).chart.target :=
  normalizedNormalChart_cover G (givenPositiveNormalCharts G p) p
    (givenPositiveNormalCharts_cover G p)

theorem givenNormalizedNormalCharts_positive (G : Completion.Geometry d)
    (s : Completion.Surface d) :
    PositiveNormalChartCondition G (givenNormalizedNormalCharts G s) :=
  normalizedNormalChart_positive G (givenPositiveNormalCharts G s)
    (givenPositiveNormalCharts_positive G s)

theorem givenNormalizedNormalCharts_quotientMetric (G : Completion.Geometry d)
    (s p : Completion.Surface d)
    (hp : Completion.surfaceMap d p ∈ (givenNormalizedNormalCharts G s).chart.target)
    (u v : Model 2) :
    chartNormalQuotientMetric G (givenNormalizedNormalCharts G s) p hp u v = inner ℝ u v :=
  normalizedNormalChart_quotientMetric G (givenPositiveNormalCharts G s) p hp u v

end KnotHolonomy.ContractRevision20261025.NativeActualNormalizedNormalCharts

end
end
