import KnotHolonomy.ContractRevision20261026.NativeActualRelativeReductionAngularBundle
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.Multilinear.Curry
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.LinearAlgebra.Determinant
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
Exact three-body assembly of actual unitary determinant-one frame31, joint
regularity13 and the original-B-dependent reduction/angular restriction34.
The original G/E/B, determinant, Hermitian metric, retained longitude, full
end ranges, proof bytes, namespaces, all78 guards and three default option
scopes remain unchanged. This is one fresh owner without standalone wrappers.
The genuine actual112 terminal gate is recorded in the assembly receipt.
Original source creation-time comments and constituent metadata are historical.

No inverse killing-gauge conclusion, ambient reference connection,
ParallelReduction, EndReferenceCondition, or complete Raw output is asserted.
-/

/- Frozen original body 01: KnotHolonomy.ContractRevision20261026.NativeActualSectionUnitaryFrame -/
section

/-!
Actual unitary determinant-one coordinates on the nonzero locus of the
constructed original E-section. The first coordinate is the actual Hermitian
pairing with the normalized section; the second is the original normalized
determinant. Their norm identity constructs the frame, without choosing a new
metric, a new E, or an assumed unitary frame.

Frozen unexecuted candidate. The existing reduction import will be connected to the
actual final owner after its qualification. No reference connection, prescribed
boundary connection, or complete Raw output is asserted by these declarations.
-/

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open Set Function Filter Bundle Manifold Topology
open scoped Topology Manifold ContDiff Bundle BigOperators
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 Completion ASDSectors
open KnotHolonomy.ContractRevision20261026
open NativeActualFramedEndProjectors NativeActualRelativeAmbientSection
open NativeActualSectionNormalSupport NativeActualRelativeNormalReduction

run_cmd do
  let env ← Lean.getEnv
  for name in #[
    `KnotHolonomy.ContractRevision20261026.NativeActualSectionUnitaryFrame.actualNativeDeterminantContraction,
    `KnotHolonomy.ContractRevision20261026.NativeActualSectionUnitaryFrame.actualNativeDeterminantContraction_apply,
    `KnotHolonomy.ContractRevision20261026.NativeActualSectionUnitaryFrame.actualNativeDeterminantCoordinates,
    `KnotHolonomy.ContractRevision20261026.NativeActualSectionUnitaryFrame.actualNativeDeterminantCoordinates_zero,
    `KnotHolonomy.ContractRevision20261026.NativeActualSectionUnitaryFrame.actualNativeDeterminantCoordinates_one,
    `KnotHolonomy.ContractRevision20261026.NativeActualSectionUnitaryFrame.actualNativeDeterminantCoordinates_norm_sq,
    `KnotHolonomy.ContractRevision20261026.NativeActualSectionUnitaryFrame.actualNativeUnitCoordinates,
    `KnotHolonomy.ContractRevision20261026.NativeActualSectionUnitaryFrame.actualNativeUnitCoordinates_apply,
    `KnotHolonomy.ContractRevision20261026.NativeActualSectionUnitaryFrame.actualNativeUnitCoordinates_first,
    `KnotHolonomy.ContractRevision20261026.NativeActualSectionUnitaryFrame.actualNativeUnitFrame,
    `KnotHolonomy.ContractRevision20261026.NativeActualSectionUnitaryFrame.actualNativeUnitFrame_first,
    `KnotHolonomy.ContractRevision20261026.NativeActualSectionUnitaryFrame.actualNativeUnitFrame_inner,
    `KnotHolonomy.ContractRevision20261026.NativeActualSectionUnitaryFrame.actualNativeUnitFrame_second_determinant,
    `KnotHolonomy.ContractRevision20261026.NativeActualSectionUnitaryFrame.actualNativeUnitFrame_determinant_basis,
    `KnotHolonomy.ContractRevision20261026.NativeActualSectionUnitaryFrame.actualNativeUnitFrame_determinant,
    `KnotHolonomy.ContractRevision20261026.NativeActualSectionUnitaryFrame.actualRelativeUnitSection,
    `KnotHolonomy.ContractRevision20261026.NativeActualSectionUnitaryFrame.actualRelativeUnitSection_norm,
    `KnotHolonomy.ContractRevision20261026.NativeActualSectionUnitaryFrame.actualRelativeUnitaryCoordinates,
    `KnotHolonomy.ContractRevision20261026.NativeActualSectionUnitaryFrame.actualRelativeUnitaryFrame,
    `KnotHolonomy.ContractRevision20261026.NativeActualSectionUnitaryFrame.actualRelativeUnitaryFrame_first,
    `KnotHolonomy.ContractRevision20261026.NativeActualSectionUnitaryFrame.actualRelativeUnitaryFrame_inner,
    `KnotHolonomy.ContractRevision20261026.NativeActualSectionUnitaryFrame.actualRelativeUnitaryFrame_determinant_basis,
    `KnotHolonomy.ContractRevision20261026.NativeActualSectionUnitaryFrame.actualRelativeUnitaryFrame_determinant,
    `KnotHolonomy.ContractRevision20261026.NativeActualSectionUnitaryFrame.actualRelativeUnitaryCoordinates_zero,
    `KnotHolonomy.ContractRevision20261026.NativeActualSectionUnitaryFrame.actualRelativeUnitaryCoordinates_one,
    `KnotHolonomy.ContractRevision20261026.NativeActualSectionUnitaryFrame.actualRelativeUnitSection_span,
    `KnotHolonomy.ContractRevision20261026.NativeActualSectionUnitaryFrame.actualRelativeUnitaryFrame_projection,
    `KnotHolonomy.ContractRevision20261026.NativeActualSectionUnitaryFrame.actualRelativeUnitSection_outerEnd,
    `KnotHolonomy.ContractRevision20261026.NativeActualSectionUnitaryFrame.actualRelativeUnitSection_innerEnd,
    `KnotHolonomy.ContractRevision20261026.NativeActualSectionUnitaryFrame.actualRelativeUnitaryFrame_outerEnd,
    `KnotHolonomy.ContractRevision20261026.NativeActualSectionUnitaryFrame.actualRelativeUnitaryFrame_innerEnd
  ] do
    if env.contains name then
      throwError "Actual section unitary frame declaration already has an owner: {name}"

namespace KnotHolonomy.ContractRevision20261026.NativeActualSectionUnitaryFrame

universe u
local notation "IF" => (ModelWithCorners.prod (𝓡 4) 𝓘(ℝ, SU2Model))

section NativeBundle

variable {M : Type} [TopologicalSpace M] [ChartedSpace (Model 4) M]
variable [IsManifold (𝓡 4) ∞ M]
variable (B : NativeSU2Bundle.{u} M)

/-- The second actual determinant slot as a continuous COMPLEX linear map. -/
def actualNativeDeterminantContraction (x : M) (u : B.Fiber x) :
    B.Fiber x →L[ℂ] ℂ :=
  continuousMultilinearCurryFin1 ℂ (B.Fiber x) ℂ
    ((B.determinant x).toContinuousMultilinearMap.curryLeft u)

theorem actualNativeDeterminantContraction_apply (x : M) (u v : B.Fiber x) :
    actualNativeDeterminantContraction B x u v = B.determinant x ![u, v] := by
  change B.determinant x (Fin.cons u (Fin.snoc 0 v)) = B.determinant x ![u, v]
  congr 1
  funext i
  fin_cases i <;> rfl

/-- The literal two scalar coefficients, expressed in the original SU2 model. -/
def actualNativeDeterminantCoordinates (x : M) (u : B.Fiber x) :
    B.Fiber x →L[ℂ] SU2Model :=
  (innerSL ℂ u).smulRight (EuclideanSpace.basisFun (Fin 2) ℂ 0) +
    (actualNativeDeterminantContraction B x u).smulRight
      (EuclideanSpace.basisFun (Fin 2) ℂ 1)

theorem actualNativeDeterminantCoordinates_zero (x : M) (u v : B.Fiber x) :
    actualNativeDeterminantCoordinates B x u v 0 = inner ℂ u v := by
  simp [actualNativeDeterminantCoordinates]

theorem actualNativeDeterminantCoordinates_one (x : M) (u v : B.Fiber x) :
    actualNativeDeterminantCoordinates B x u v 1 = B.determinant x ![u, v] := by
  simp [actualNativeDeterminantCoordinates, actualNativeDeterminantContraction_apply]

/-- The original normalized determinant is exactly what makes this map unitary
when its first vector is unit length. -/
theorem actualNativeDeterminantCoordinates_norm_sq (x : M) (u v : B.Fiber x) :
    ‖actualNativeDeterminantCoordinates B x u v‖ ^ 2 = ‖u‖ ^ 2 * ‖v‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
    actualNativeDeterminantCoordinates_zero, actualNativeDeterminantCoordinates_one,
    B.determinant_normalized]
  ring

/-- The original rank-two bundle and the actual norm identity give a genuine
unitary equivalence. Surjectivity is proved from the actual same complex rank. -/
def actualNativeUnitCoordinates (x : M) (u : B.Fiber x) (hu : ‖u‖ = 1) :
    B.Fiber x ≃ₗᵢ[ℂ] SU2Model := by
  let e := VectorBundle.continuousLinearEquivAt ℂ SU2Model B.Fiber x
  letI : FiniteDimensional ℂ (B.Fiber x) :=
    FiniteDimensional.of_injective e.toLinearMap e.injective
  let f : B.Fiber x →ₗᵢ[ℂ] SU2Model :=
    { toLinearMap := (actualNativeDeterminantCoordinates B x u).toLinearMap
      norm_map' := by
        intro v
        change ‖actualNativeDeterminantCoordinates B x u v‖ = ‖v‖
        apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
        simpa only [hu, one_pow, one_mul] using
          actualNativeDeterminantCoordinates_norm_sq B x u v }
  exact LinearIsometryEquiv.ofSurjective f
    ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      e.toLinearEquiv.finrank_eq).mp f.injective)

theorem actualNativeUnitCoordinates_apply (x : M) (u : B.Fiber x) (hu : ‖u‖ = 1)
    (v : B.Fiber x) :
    actualNativeUnitCoordinates B x u hu v = actualNativeDeterminantCoordinates B x u v :=
  rfl

theorem actualNativeUnitCoordinates_first (x : M) (u : B.Fiber x) (hu : ‖u‖ = 1) :
    actualNativeUnitCoordinates B x u hu u = EuclideanSpace.basisFun (Fin 2) ℂ 0 := by
  rw [actualNativeUnitCoordinates_apply]
  apply PiLp.ext
  intro i
  fin_cases i
  · change actualNativeDeterminantCoordinates B x u u (0 : Fin 2) =
      (EuclideanSpace.basisFun (Fin 2) ℂ 0) 0
    rw [actualNativeDeterminantCoordinates_zero, inner_self_eq_norm_sq_to_K, hu]
    simp
  · change actualNativeDeterminantCoordinates B x u u (1 : Fin 2) =
      (EuclideanSpace.basisFun (Fin 2) ℂ 0) 1
    rw [actualNativeDeterminantCoordinates_one]
    have hz : B.determinant x ![u, u] = 0 :=
      (B.determinant x).map_eq_zero_of_eq ![u, u]
        (i := (0 : Fin 2)) (j := (1 : Fin 2)) rfl (by decide)
    rw [hz]
    simp

/-- The inverse actual coordinate map, not a newly chosen frame. -/
def actualNativeUnitFrame (x : M) (u : B.Fiber x) (hu : ‖u‖ = 1) :
    SU2Model ≃ₗᵢ[ℂ] B.Fiber x :=
  (actualNativeUnitCoordinates B x u hu).symm

theorem actualNativeUnitFrame_first (x : M) (u : B.Fiber x) (hu : ‖u‖ = 1) :
    actualNativeUnitFrame B x u hu (EuclideanSpace.basisFun (Fin 2) ℂ 0) = u := by
  apply (actualNativeUnitCoordinates B x u hu).injective
  change (actualNativeUnitCoordinates B x u hu)
      ((actualNativeUnitCoordinates B x u hu).symm _) = _
  rw [LinearIsometryEquiv.apply_symm_apply, actualNativeUnitCoordinates_first]

theorem actualNativeUnitFrame_inner (x : M) (u : B.Fiber x) (hu : ‖u‖ = 1)
    (v w : SU2Model) :
    inner ℂ (actualNativeUnitFrame B x u hu v) (actualNativeUnitFrame B x u hu w) =
      inner ℂ v w :=
  (actualNativeUnitFrame B x u hu).inner_map_map v w

theorem actualNativeUnitFrame_second_determinant (x : M) (u : B.Fiber x)
    (hu : ‖u‖ = 1) (v : SU2Model) :
    B.determinant x ![u, actualNativeUnitFrame B x u hu v] = v 1 := by
  have h := congrArg (fun z : SU2Model => z 1)
    ((actualNativeUnitCoordinates B x u hu).apply_symm_apply v)
  change actualNativeDeterminantCoordinates B x u
    (actualNativeUnitFrame B x u hu v) 1 = v 1 at h
  exact (actualNativeDeterminantCoordinates_one B x u _).symm.trans h

theorem actualNativeUnitFrame_determinant_basis (x : M) (u : B.Fiber x)
    (hu : ‖u‖ = 1) :
    B.determinant x
      ![actualNativeUnitFrame B x u hu (EuclideanSpace.basisFun (Fin 2) ℂ 0),
        actualNativeUnitFrame B x u hu (EuclideanSpace.basisFun (Fin 2) ℂ 1)] = 1 := by
  rw [actualNativeUnitFrame_first, actualNativeUnitFrame_second_determinant]
  simp

/-- The full determinant pairing, with the original ordered basis and sign. -/
theorem actualNativeUnitFrame_determinant (x : M) (u : B.Fiber x)
    (hu : ‖u‖ = 1) (v w : SU2Model) :
    B.determinant x ![actualNativeUnitFrame B x u hu v,
      actualNativeUnitFrame B x u hu w] = v 0 * w 1 - v 1 * w 0 := by
  let e := (EuclideanSpace.basisFun (Fin 2) ℂ).toBasis
  let A : SU2Model [⋀^Fin 2]→ₗ[ℂ] ℂ :=
    (B.determinant x).toAlternatingMap.compLinearMap
      (actualNativeUnitFrame B x u hu).toLinearEquiv.toLinearMap
  have hA : A e = 1 := by
    change B.determinant x (fun i => actualNativeUnitFrame B x u hu (e i)) = 1
    have he : (fun i => actualNativeUnitFrame B x u hu (e i)) =
        ![actualNativeUnitFrame B x u hu (EuclideanSpace.basisFun (Fin 2) ℂ 0),
          actualNativeUnitFrame B x u hu (EuclideanSpace.basisFun (Fin 2) ℂ 1)] := by
      funext i
      fin_cases i <;> rfl
    rw [he]
    exact actualNativeUnitFrame_determinant_basis B x u hu
  have hdet : A = e.det := by
    simpa only [hA, one_smul] using A.eq_smul_basis_det e
  calc
    B.determinant x ![actualNativeUnitFrame B x u hu v,
      actualNativeUnitFrame B x u hu w] = A ![v, w] := by
        change B.determinant x ![actualNativeUnitFrame B x u hu v,
          actualNativeUnitFrame B x u hu w] =
            B.determinant x (fun i => actualNativeUnitFrame B x u hu (![v, w] i))
        congr 1
        funext i
        fin_cases i <;> rfl
    _ = e.det ![v, w] := congrArg (fun D => D ![v, w]) hdet
    _ = v 0 * w 1 - v 1 * w 0 := by
      rw [Module.Basis.det_apply, Matrix.det_fin_two]
      simp [e, Module.Basis.toMatrix_apply, mul_comm]

end NativeBundle

variable {K : Representative} {d : ImmersedDisk K}

/-- Normalize the actual selected section on its actual nonzero locus. -/
def actualRelativeUnitSection (G : Geometry d) (E : FramedSU2Bundle.{u} d G)
    (x : actualSectionNonzeroDomain G E) : E.AmbientFiber x.val :=
  ((‖actualRelativeAmbientSection G E x.val‖ : ℂ)⁻¹) •
    actualRelativeAmbientSection G E x.val

theorem actualRelativeUnitSection_norm (G : Geometry d) (E : FramedSU2Bundle.{u} d G)
    (x : actualSectionNonzeroDomain G E) : ‖actualRelativeUnitSection G E x‖ = 1 := by
  have hn : ‖actualRelativeAmbientSection G E x.val‖ ≠ 0 :=
    norm_ne_zero_iff.mpr ((actualSectionNonzeroDomain_mem G E x.val).mp x.property)
  simp only [actualRelativeUnitSection, norm_smul, norm_inv, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), inv_mul_cancel₀ hn]

def actualRelativeUnitaryCoordinates (G : Geometry d) (E : FramedSU2Bundle.{u} d G)
    (x : actualSectionNonzeroDomain G E) : E.AmbientFiber x.val ≃ₗᵢ[ℂ] SU2Model := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  exact actualNativeUnitCoordinates E.bundle x.val (actualRelativeUnitSection G E x)
    (actualRelativeUnitSection_norm G E x)

def actualRelativeUnitaryFrame (G : Geometry d) (E : FramedSU2Bundle.{u} d G)
    (x : actualSectionNonzeroDomain G E) : SU2Model ≃ₗᵢ[ℂ] E.AmbientFiber x.val :=
  (actualRelativeUnitaryCoordinates G E x).symm

theorem actualRelativeUnitaryFrame_first (G : Geometry d) (E : FramedSU2Bundle.{u} d G)
    (x : actualSectionNonzeroDomain G E) :
    actualRelativeUnitaryFrame G E x (EuclideanSpace.basisFun (Fin 2) ℂ 0) =
      actualRelativeUnitSection G E x := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  exact actualNativeUnitFrame_first E.bundle x.val (actualRelativeUnitSection G E x)
    (actualRelativeUnitSection_norm G E x)

theorem actualRelativeUnitaryFrame_inner (G : Geometry d) (E : FramedSU2Bundle.{u} d G)
    (x : actualSectionNonzeroDomain G E) (v w : SU2Model) :
    inner ℂ (actualRelativeUnitaryFrame G E x v) (actualRelativeUnitaryFrame G E x w) =
      inner ℂ v w :=
  (actualRelativeUnitaryFrame G E x).inner_map_map v w

theorem actualRelativeUnitaryFrame_determinant_basis (G : Geometry d)
    (E : FramedSU2Bundle.{u} d G) (x : actualSectionNonzeroDomain G E) :
    letI := G.ambientCharts
    E.bundle.determinant x.val
      ![actualRelativeUnitaryFrame G E x (EuclideanSpace.basisFun (Fin 2) ℂ 0),
        actualRelativeUnitaryFrame G E x (EuclideanSpace.basisFun (Fin 2) ℂ 1)] = 1 := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  exact actualNativeUnitFrame_determinant_basis E.bundle x.val
    (actualRelativeUnitSection G E x) (actualRelativeUnitSection_norm G E x)

theorem actualRelativeUnitaryFrame_determinant (G : Geometry d)
    (E : FramedSU2Bundle.{u} d G) (x : actualSectionNonzeroDomain G E)
    (v w : SU2Model) :
    letI := G.ambientCharts
    E.bundle.determinant x.val
      ![actualRelativeUnitaryFrame G E x v, actualRelativeUnitaryFrame G E x w] =
        v 0 * w 1 - v 1 * w 0 := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  exact actualNativeUnitFrame_determinant E.bundle x.val
    (actualRelativeUnitSection G E x) (actualRelativeUnitSection_norm G E x) v w

theorem actualRelativeUnitaryCoordinates_zero (G : Geometry d)
    (E : FramedSU2Bundle.{u} d G) (x : actualSectionNonzeroDomain G E)
    (v : E.AmbientFiber x.val) :
    actualRelativeUnitaryCoordinates G E x v 0 =
      inner ℂ (actualRelativeUnitSection G E x) v := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  exact actualNativeDeterminantCoordinates_zero E.bundle x.val
    (actualRelativeUnitSection G E x) v

theorem actualRelativeUnitaryCoordinates_one (G : Geometry d)
    (E : FramedSU2Bundle.{u} d G) (x : actualSectionNonzeroDomain G E)
    (v : E.AmbientFiber x.val) :
    letI := G.ambientCharts
    actualRelativeUnitaryCoordinates G E x v 1 =
      E.bundle.determinant x.val ![actualRelativeUnitSection G E x, v] := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  exact actualNativeDeterminantCoordinates_one E.bundle x.val
    (actualRelativeUnitSection G E x) v

theorem actualRelativeUnitSection_span (G : Geometry d) (E : FramedSU2Bundle.{u} d G)
    (x : actualSectionNonzeroDomain G E) :
    (ℂ ∙ actualRelativeUnitSection G E x) =
      (ℂ ∙ actualRelativeAmbientSection G E x.val) := by
  have hn : ‖actualRelativeAmbientSection G E x.val‖ ≠ 0 :=
    norm_ne_zero_iff.mpr ((actualSectionNonzeroDomain_mem G E x.val).mp x.property)
  exact Submodule.span_singleton_smul_eq
    (isUnit_iff_ne_zero.mpr (inv_ne_zero (Complex.ofReal_ne_zero.mpr hn))) _

/-- The actual selected normal line becomes the first coordinate of this
constructed frame. There is no unrelated splitting of E in this equality. -/
theorem actualRelativeUnitaryFrame_projection (G : Geometry d)
    (E : FramedSU2Bundle.{u} d G) (x : actualSectionNonzeroDomain G E) (v : SU2Model) :
    actualRelativeAmbientProjector G E x.val (actualRelativeUnitaryFrame G E x v) =
      actualRelativeUnitaryFrame G E x
        ((v 0) • EuclideanSpace.basisFun (Fin 2) ℂ 0) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  change (ℂ ∙ actualRelativeAmbientSection G E x.val).starProjection
      (actualRelativeUnitaryFrame G E x v) = _
  have hprojection :
      (ℂ ∙ actualRelativeAmbientSection G E x.val).starProjection
          (actualRelativeUnitaryFrame G E x v) =
        (ℂ ∙ actualRelativeUnitSection G E x).starProjection
          (actualRelativeUnitaryFrame G E x v) := by
    apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    · exact (actualRelativeUnitSection_span G E x).le
        (Submodule.starProjection_apply_mem
          (ℂ ∙ actualRelativeUnitSection G E x) (actualRelativeUnitaryFrame G E x v))
    · intro y hy
      exact Submodule.starProjection_inner_eq_zero
        (actualRelativeUnitaryFrame G E x v) y
          ((actualRelativeUnitSection_span G E x).ge hy)
  rw [hprojection]
  rw [Submodule.starProjection_unit_singleton ℂ (actualRelativeUnitSection_norm G E x)]
  have hi : inner ℂ (actualRelativeUnitSection G E x)
      (actualRelativeUnitaryFrame G E x v) = v 0 := by
    rw [← actualRelativeUnitaryFrame_first G E x]
    exact (actualRelativeUnitaryFrame_inner G E x
      (EuclideanSpace.basisFun (Fin 2) ℂ 0) v).trans
        (EuclideanSpace.basisFun_inner (ι := Fin 2) (𝕜 := ℂ) v (0 : Fin 2))
  rw [hi, map_smul, actualRelativeUnitaryFrame_first]

theorem actualRelativeUnitSection_outerEnd (G : Geometry d)
    (E : FramedSU2Bundle.{u} d G) (p : UnitS3 × EndTime)
    (hp : outerEnd d p ∈ actualSectionNonzeroDomain G E) :
    letI := G.ambientCharts
    actualRelativeUnitSection G E ⟨outerEnd d p, hp⟩ =
      E.outer.symmL ℂ (outerEnd d p) (EuclideanSpace.basisFun (Fin 2) ℂ 0) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  let f : SU2Model →ₗᵢ[ℂ] E.AmbientFiber (outerEnd d p) :=
    (E.outer.symmL ℂ (outerEnd d p)).toLinearMap.isometryOfInner (E.outer_unitary p)
  have hn : ‖E.outer.symmL ℂ (outerEnd d p)
      (EuclideanSpace.basisFun (Fin 2) ℂ 0)‖ = 1 :=
    (f.norm_map _).trans (by simp)
  change ((‖actualRelativeAmbientSection G E (outerEnd d p)‖ : ℂ)⁻¹) •
    actualRelativeAmbientSection G E (outerEnd d p) = _
  rw [actualRelativeAmbientSection_outerEnd, hn]
  simp

theorem actualRelativeUnitSection_innerEnd (G : Geometry d)
    (E : FramedSU2Bundle.{u} d G) (p : UnitS3 × EndTime)
    (hp : innerEndMap d p ∈ actualSectionNonzeroDomain G E) :
    letI := G.ambientCharts
    actualRelativeUnitSection G E ⟨innerEndMap d p, hp⟩ =
      E.inner.symmL ℂ (innerEndMap d p) (EuclideanSpace.basisFun (Fin 2) ℂ 0) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  let f : SU2Model →ₗᵢ[ℂ] E.AmbientFiber (innerEndMap d p) :=
    (E.inner.symmL ℂ (innerEndMap d p)).toLinearMap.isometryOfInner (E.inner_unitary p)
  have hn : ‖E.inner.symmL ℂ (innerEndMap d p)
      (EuclideanSpace.basisFun (Fin 2) ℂ 0)‖ = 1 :=
    (f.norm_map _).trans (by simp)
  change ((‖actualRelativeAmbientSection G E (innerEndMap d p)‖ : ℂ)⁻¹) •
    actualRelativeAmbientSection G E (innerEndMap d p) = _
  rw [actualRelativeAmbientSection_innerEnd, hn]
  simp

/-- BOTH columns agree with the original outer frame, at every original
nonnegative time. The second column is forced by the actual determinant,
not by a chosen end phase. -/
theorem actualRelativeUnitaryFrame_outerEnd (G : Geometry d)
    (E : FramedSU2Bundle.{u} d G) (p : UnitS3 × EndTime)
    (hp : outerEnd d p ∈ actualSectionNonzeroDomain G E) (v : SU2Model) :
    letI := G.ambientCharts
    actualRelativeUnitaryFrame G E ⟨outerEnd d p, hp⟩ v =
      E.outer.symmL ℂ (outerEnd d p) v := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  have hf : actualRelativeUnitaryCoordinates G E ⟨outerEnd d p, hp⟩
      (E.outer.symmL ℂ (outerEnd d p) v) = v := by
    apply PiLp.ext
    intro i
    fin_cases i
    · change actualRelativeUnitaryCoordinates G E ⟨outerEnd d p, hp⟩
        (E.outer.symmL ℂ (outerEnd d p) v) (0 : Fin 2) = v 0
      rw [actualRelativeUnitaryCoordinates_zero G E,
        actualRelativeUnitSection_outerEnd G E p hp]
      exact (E.outer_unitary p (EuclideanSpace.basisFun (Fin 2) ℂ 0) v).trans
        (EuclideanSpace.basisFun_inner (ι := Fin 2) (𝕜 := ℂ) v (0 : Fin 2))
    · change actualRelativeUnitaryCoordinates G E ⟨outerEnd d p, hp⟩
        (E.outer.symmL ℂ (outerEnd d p) v) (1 : Fin 2) = v 1
      rw [actualRelativeUnitaryCoordinates_one G E,
        actualRelativeUnitSection_outerEnd G E p hp, E.outer_determinant p]
      simp
  apply (actualRelativeUnitaryCoordinates G E ⟨outerEnd d p, hp⟩).injective
  change (actualRelativeUnitaryCoordinates G E ⟨outerEnd d p, hp⟩)
      ((actualRelativeUnitaryCoordinates G E ⟨outerEnd d p, hp⟩).symm v) = _
  exact ((actualRelativeUnitaryCoordinates G E ⟨outerEnd d p, hp⟩).apply_symm_apply v).trans
    hf.symm

theorem actualRelativeUnitaryFrame_innerEnd (G : Geometry d)
    (E : FramedSU2Bundle.{u} d G) (p : UnitS3 × EndTime)
    (hp : innerEndMap d p ∈ actualSectionNonzeroDomain G E) (v : SU2Model) :
    letI := G.ambientCharts
    actualRelativeUnitaryFrame G E ⟨innerEndMap d p, hp⟩ v =
      E.inner.symmL ℂ (innerEndMap d p) v := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  have hf : actualRelativeUnitaryCoordinates G E ⟨innerEndMap d p, hp⟩
      (E.inner.symmL ℂ (innerEndMap d p) v) = v := by
    apply PiLp.ext
    intro i
    fin_cases i
    · change actualRelativeUnitaryCoordinates G E ⟨innerEndMap d p, hp⟩
        (E.inner.symmL ℂ (innerEndMap d p) v) (0 : Fin 2) = v 0
      rw [actualRelativeUnitaryCoordinates_zero G E,
        actualRelativeUnitSection_innerEnd G E p hp]
      exact (E.inner_unitary p (EuclideanSpace.basisFun (Fin 2) ℂ 0) v).trans
        (EuclideanSpace.basisFun_inner (ι := Fin 2) (𝕜 := ℂ) v (0 : Fin 2))
    · change actualRelativeUnitaryCoordinates G E ⟨innerEndMap d p, hp⟩
        (E.inner.symmL ℂ (innerEndMap d p) v) (1 : Fin 2) = v 1
      rw [actualRelativeUnitaryCoordinates_one G E,
        actualRelativeUnitSection_innerEnd G E p hp, E.inner_determinant p]
      simp
  apply (actualRelativeUnitaryCoordinates G E ⟨innerEndMap d p, hp⟩).injective
  change (actualRelativeUnitaryCoordinates G E ⟨innerEndMap d p, hp⟩)
      ((actualRelativeUnitaryCoordinates G E ⟨innerEndMap d p, hp⟩).symm v) = _
  exact ((actualRelativeUnitaryCoordinates G E ⟨innerEndMap d p, hp⟩).apply_symm_apply v).trans
    hf.symm

end KnotHolonomy.ContractRevision20261026.NativeActualSectionUnitaryFrame
end

end

/- Frozen original body 02: KnotHolonomy.ContractRevision20261026.NativeActualSectionUnitaryFrameRegularity -/
section

/-!
Joint regularity of the actual determinant-one unitary frame. All local
coefficients come from the original physical norm, determinant and atlas.
The auxiliary bump below localizes a proof of the supplied determinant's
regularity; it is not the geometric support cutoff.

Frozen, UNEXECUTED candidate. The actual ambient reference connection and its
arbitrary prescribed boundary longitude are separate obligations.
-/

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open Set Function Filter Bundle Manifold Topology
open scoped Topology Manifold ContDiff Bundle BigOperators
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 Completion ASDSectors
open KnotHolonomy.ContractRevision20261025.NativeClosedSurfaceNeighborhood
open KnotHolonomy.ContractRevision20261026
open NativeActualFramedEndProjectors NativeActualRelativeAmbientSection
open NativeActualSectionNormalSupport NativeActualRelativeNormalReduction
open NativeActualSectionUnitaryFrame

run_cmd do
  let env ← Lean.getEnv
  for name in #[
    `KnotHolonomy.ContractRevision20261026.NativeActualSectionUnitaryFrameRegularity.actualNativeSectionWeight,
    `KnotHolonomy.ContractRevision20261026.NativeActualSectionUnitaryFrameRegularity.actualNativeSectionWeight_contMDiff,
    `KnotHolonomy.ContractRevision20261026.NativeActualSectionUnitaryFrameRegularity.actualNativeSectionWeight_norm,
    `KnotHolonomy.ContractRevision20261026.NativeActualSectionUnitaryFrameRegularity.actualNativeFrameDeterminant_contMDiffAt,
    `KnotHolonomy.ContractRevision20261026.NativeActualSectionUnitaryFrameRegularity.actualContMDiffAt_realModelOperator_iff,
    `KnotHolonomy.ContractRevision20261026.NativeActualSectionUnitaryFrameRegularity.actualNativeSectionMatrix,
    `KnotHolonomy.ContractRevision20261026.NativeActualSectionUnitaryFrameRegularity.actualNativeSectionMatrix_contMDiffAt,
    `KnotHolonomy.ContractRevision20261026.NativeActualSectionUnitaryFrameRegularity.actualNativeSectionMatrix_isInvertible,
    `KnotHolonomy.ContractRevision20261026.NativeActualSectionUnitaryFrameRegularity.actualNativeSectionMatrix_inverse_apply,
    `KnotHolonomy.ContractRevision20261026.NativeActualSectionUnitaryFrameRegularity.actualNativeSectionFrame_total_contMDiff,
    `KnotHolonomy.ContractRevision20261026.NativeActualSectionUnitaryFrameRegularity.actualNativeSectionCoordinates_total_contMDiff,
    `KnotHolonomy.ContractRevision20261026.NativeActualSectionUnitaryFrameRegularity.actualRelativeUnitaryFrame_total_contMDiff,
    `KnotHolonomy.ContractRevision20261026.NativeActualSectionUnitaryFrameRegularity.actualRelativeUnitaryCoordinates_total_contMDiff
  ] do
    if env.contains name then
      throwError "Actual section unitary frame declaration already has an owner: {name}"

namespace KnotHolonomy.ContractRevision20261026.NativeActualSectionUnitaryFrameRegularity

universe u
local notation "IF" => (ModelWithCorners.prod (𝓡 4) 𝓘(ℝ, SU2Model))

section NativeBundle

variable {M : Type} [TopologicalSpace M] [ChartedSpace (Model 4) M]
variable [IsManifold (𝓡 4) ∞ M]
variable (B : NativeSU2Bundle.{u} M)
variable (σ : ∀ x : M, B.Fiber x)
variable (hσ : ContMDiff (𝓡 4) IF ∞
  (fun x => (TotalSpace.mk' SU2Model x (σ x) : TotalSpace SU2Model B.Fiber)))
variable (U : TopologicalSpace.Opens M)

/-- The same actual normalization coefficient; no new fiber norm is installed. -/
def actualNativeSectionWeight (q : U) : ℂ := ((‖σ q.val‖ : ℂ)⁻¹)

include hσ in
theorem actualNativeSectionWeight_contMDiff
    (hU : ∀ q : U, σ q.val ≠ 0) :
    ContMDiff (𝓡 4) 𝓘(ℝ, ℂ) ∞ (actualNativeSectionWeight B σ U) := by
  letI : ContMDiffInv₀ 𝓘(ℝ, ℂ) ∞ ℂ :=
    ⟨fun _ hz => (contDiffAt_inv ℝ hz).contMDiffAt⟩
  have hsq : ContMDiff (𝓡 4) 𝓘(ℝ) ∞ (fun q : U => ‖σ q.val‖ ^ 2) :=
    (B.normSquare_smooth.comp hσ).comp
      (contMDiff_subtype_val (I := 𝓡 4) (U := U) (n := ∞))
  have hnorm : ContMDiff (𝓡 4) 𝓘(ℝ) ∞ (fun q : U => ‖σ q.val‖) := by
    intro q
    have hn : ‖σ q.val‖ ^ 2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mpr (hU q))
    have h := (Real.contDiffAt_sqrt hn).contMDiffAt.comp q (hsq q)
    apply h.congr_of_eventuallyEq
    exact Filter.Eventually.of_forall (fun r => (Real.sqrt_sq (norm_nonneg (σ r.val))).symm)
  exact (Complex.ofRealCLM.contMDiff.comp hnorm).inv₀
    (fun q => Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hU q)))

theorem actualNativeSectionWeight_norm
    (hU : ∀ q : U, σ q.val ≠ 0) (q : U) :
    ‖actualNativeSectionWeight B σ U q • σ q.val‖ = 1 := by
  have hn := norm_ne_zero_iff.mpr (hU q)
  simp only [actualNativeSectionWeight, norm_smul, norm_inv, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), inv_mul_cancel₀ hn]

include hσ in
/-- Localize the supplied GLOBAL-section determinant axiom by a genuine smooth
atlas bump, then recover the original unmodified local determinant germ. -/
theorem actualNativeFrameDeterminant_contMDiffAt
    [T2Space M] [NormalSpace M] [SigmaCompactSpace M]
    (e : Trivialization SU2Model
      (TotalSpace.proj : TotalSpace SU2Model B.Fiber → M))
    [e.IsLinear ℂ] [MemTrivializationAtlas e] (x : M) (hx : x ∈ e.baseSet)
    (v : SU2Model) :
    ContMDiffAt (𝓡 4) 𝓘(ℝ, ℂ) ∞
      (fun y => B.determinant y ![σ y, e.symmL ℂ y v]) x := by
  have hd : Disjoint e.baseSetᶜ ({x} : Set M) := by
    apply Set.disjoint_left.mpr
    intro y hy hyx
    exact hy (by simpa only [Set.mem_singleton_iff.mp hyx] using hx)
  obtain ⟨b, hbzero, hbone, hb⟩ :=
    exists_contMDiffMap_zero_one_nhds_of_isClosed (𝓡 4)
      e.open_baseSet.isClosed_compl isClosed_singleton hd (n := (⊤ : ℕ∞))
  have hbsupp : tsupport (b : M → ℝ) ⊆ e.baseSet := by
    intro y hy
    by_contra hout
    have he : (b : M → ℝ) =ᶠ[𝓝 y] (0 : M → ℝ) :=
      hbzero.filter_mono (nhds_le_nhdsSet hout)
    exact (notMem_tsupport_iff_eventuallyEq.mpr he) hy
  have hframe : ContMDiffOn (𝓡 4) IF ∞
      (fun y => (TotalSpace.mk' SU2Model y (e.symmL ℂ y v) :
        TotalSpace SU2Model B.Fiber)) e.baseSet :=
    (actualFrameInverseTotal_contMDiffOn B e).comp
      (contMDiffOn_id.prodMk
        (contMDiffOn_const : ContMDiffOn (𝓡 4) 𝓘(ℝ, SU2Model) ∞
          (fun _ : M => v) e.baseSet)) (fun y hy => hy)
  have hτ : ContMDiff (𝓡 4) IF ∞
      (fun y => (TotalSpace.mk' SU2Model y (b y • e.symmL ℂ y v) :
        TotalSpace SU2Model B.Fiber)) :=
    ContMDiffOn.smul_section_of_tsupport b.contMDiff.contMDiffOn
      e.open_baseSet hbsupp hframe
  have h := (B.determinant_smooth σ (fun y => b y • e.symmL ℂ y v) hσ hτ).contMDiffAt (x := x)
  apply h.congr_of_eventuallyEq
  have hone : ∀ᶠ y in 𝓝 x, b y = 1 :=
    hbone.filter_mono (nhds_le_nhdsSet (Set.mem_singleton x))
  filter_upwards [hone] with y hy
  rw [hy, one_smul]

/-- Finite-dimensional REAL-operator regularity is tested on actual vectors.
This is the manifold version of the pinned continuous/ContDiff CLM criteria. -/
theorem actualContMDiffAt_realModelOperator_iff
    {A : Type*} [TopologicalSpace A] [ChartedSpace (Model 4) A]
    {f : A → SU2Model →L[ℝ] SU2Model} {x : A} :
    ContMDiffAt (𝓡 4) 𝓘(ℝ, SU2Model →L[ℝ] SU2Model) ∞ f x ↔
      ∀ v : SU2Model, ContMDiffAt (𝓡 4) 𝓘(ℝ, SU2Model) ∞ (fun y => f y v) x := by
  simp only [ContMDiffAt, contMDiffWithinAt_iff, continuousWithinAt_clm_apply,
    contDiffWithinAt_clm_apply, forall_and, extChartAt_model_space_eq_id,
    Function.comp_def, PartialEquiv.refl_coe, id]

/-- The coefficient map in an ORIGINAL local bundle chart. Scalars are
restricted to ℝ only for the smooth-manifold calculus; the physical map is
exactly the original complex-linear determinant-coordinate map. -/
def actualNativeSectionMatrix
    (e : Trivialization SU2Model
      (TotalSpace.proj : TotalSpace SU2Model B.Fiber → M)) [e.IsLinear ℂ]
    (q : U) : SU2Model →L[ℝ] SU2Model :=
  ((actualNativeDeterminantCoordinates B q.val
      (actualNativeSectionWeight B σ U q • σ q.val)).comp
    (e.symmL ℂ q.val)).restrictScalars ℝ

include hσ in
theorem actualNativeSectionMatrix_contMDiffAt
    [T2Space M] [NormalSpace M] [SigmaCompactSpace M]
    (hU : ∀ q : U, σ q.val ≠ 0)
    (e : Trivialization SU2Model
      (TotalSpace.proj : TotalSpace SU2Model B.Fiber → M))
    [e.IsLinear ℂ] [MemTrivializationAtlas e] (q : U) (hq : q.val ∈ e.baseSet) :
    ContMDiffAt (𝓡 4) 𝓘(ℝ, SU2Model →L[ℝ] SU2Model) ∞
      (actualNativeSectionMatrix B σ U e) q := by
  letI : ContMDiffSMul 𝓘(ℝ, ℂ) 𝓘(ℝ, SU2Model) ∞ ℂ SU2Model := by
    constructor
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact (contDiff_smul (𝕜 := ℝ) (n := ∞)).contMDiff
  letI : ContMDiffMul 𝓘(ℝ, ℂ) ∞ ℂ := by
    constructor
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact (contDiff_mul (𝕜 := ℝ) (n := ∞)).contMDiff
  apply actualContMDiffAt_realModelOperator_iff.mpr
  intro v
  have hval : ContMDiffAt (𝓡 4) (𝓡 4) ∞ (Subtype.val : U → M) q :=
    (contMDiff_subtype_val (I := 𝓡 4) (U := U) (n := ∞)).contMDiffAt
  have hweight := (actualNativeSectionWeight_contMDiff B σ hσ U hU).contMDiffAt (x := q)
  have hs := hσ.contMDiffAt.comp q hval
  have hcoord : ContMDiffAt (𝓡 4) 𝓘(ℝ, SU2Model) ∞
      (fun r : U => (e (TotalSpace.mk' SU2Model r.val (σ r.val))).2) q :=
    ((e.contMDiffAt_iff (IM := 𝓡 4) (IB := 𝓡 4) (n := ∞)
      (f := fun r : U =>
        (TotalSpace.mk' SU2Model r.val (σ r.val) : TotalSpace SU2Model B.Fiber))
      (x₀ := q) (e.mem_source.mpr hq)).mp hs).2
  have hunit := hweight.smul hcoord
  have hpair := ((actualFrameHermitianPairing_contMDiffOn B e).contMDiffAt
    ((e.open_baseSet.preimage continuous_fst).mem_nhds hq)).comp q
      (hval.prodMk (hunit.prodMk
        (contMDiffAt_const : ContMDiffAt (𝓡 4) 𝓘(ℝ, SU2Model) ∞
          (fun _ : U => v) q)))
  have hmem : ∀ᶠ r : U in 𝓝 q, r.val ∈ e.baseSet :=
    (e.open_baseSet.preimage continuous_subtype_val).mem_nhds hq
  have hinner : ContMDiffAt (𝓡 4) 𝓘(ℝ, ℂ) ∞
      (fun r : U => inner ℂ (actualNativeSectionWeight B σ U r • σ r.val)
        (e.symmL ℂ r.val v)) q := by
    apply hpair.congr_of_eventuallyEq
    filter_upwards [hmem] with r hr
    change inner ℂ (actualNativeSectionWeight B σ U r • σ r.val)
        (e.symmL ℂ r.val v) =
      inner ℂ (e.symmL ℂ r.val
        (actualNativeSectionWeight B σ U r •
          (e (TotalSpace.mk' SU2Model r.val (σ r.val))).2))
        (e.symmL ℂ r.val v)
    have he : e.symmL ℂ r.val
        (e (TotalSpace.mk' SU2Model r.val (σ r.val))).2 = σ r.val := by
      rw [e.symmL_apply hr, e.symm_apply_apply_mk hr]
    rw [map_smul, he]
  have hdet := (actualNativeFrameDeterminant_contMDiffAt B σ hσ e q.val hq v).comp q hval
  have hdetunit : ContMDiffAt (𝓡 4) 𝓘(ℝ, ℂ) ∞
      (fun r : U => B.determinant r.val
        ![actualNativeSectionWeight B σ U r • σ r.val, e.symmL ℂ r.val v]) q := by
    apply (hweight.mul hdet).congr_of_eventuallyEq
    exact Filter.Eventually.of_forall (fun r =>
      (B.determinant r.val).toAlternatingMap.map_vecCons_smul
        ![e.symmL ℂ r.val v] (actualNativeSectionWeight B σ U r) (σ r.val))
  have hout := (hinner.smul
      (contMDiffAt_const : ContMDiffAt (𝓡 4) 𝓘(ℝ, SU2Model) ∞
        (fun _ : U => EuclideanSpace.basisFun (Fin 2) ℂ 0) q)).add
    (hdetunit.smul
      (contMDiffAt_const : ContMDiffAt (𝓡 4) 𝓘(ℝ, SU2Model) ∞
        (fun _ : U => EuclideanSpace.basisFun (Fin 2) ℂ 1) q))
  apply hout.congr_of_eventuallyEq
  exact Filter.Eventually.of_forall (fun r => by
    simp only [actualNativeSectionMatrix, ContinuousLinearMap.coe_restrictScalars',
      ContinuousLinearMap.comp_apply, actualNativeDeterminantCoordinates,
      ContinuousLinearMap.add_apply, ContinuousLinearMap.smulRight_apply,
      innerSL_apply_apply, actualNativeDeterminantContraction_apply,
      Pi.add_apply, Pi.smul_apply]
    rfl)

theorem actualNativeSectionMatrix_isInvertible
    (hU : ∀ q : U, σ q.val ≠ 0)
    (e : Trivialization SU2Model
      (TotalSpace.proj : TotalSpace SU2Model B.Fiber → M)) [e.IsLinear ℂ]
    (q : U) (hq : q.val ∈ e.baseSet) :
    (actualNativeSectionMatrix B σ U e q).IsInvertible := by
  let f := actualNativeUnitCoordinates B q.val
    (actualNativeSectionWeight B σ U q • σ q.val)
    (actualNativeSectionWeight_norm B σ U hU q)
  let a : SU2Model ≃L[ℝ] SU2Model :=
    ((e.continuousLinearEquivAt ℂ q.val hq).symm.trans
      f.toContinuousLinearEquiv).restrictScalars ℝ
  refine ⟨a, ?_⟩
  apply ContinuousLinearMap.ext
  intro v
  change f ((e.continuousLinearEquivAt ℂ q.val hq).symm v) =
    actualNativeDeterminantCoordinates B q.val
      (actualNativeSectionWeight B σ U q • σ q.val) (e.symmL ℂ q.val v)
  rw [e.symm_continuousLinearEquivAt_eq hq]
  rfl

theorem actualNativeSectionMatrix_inverse_apply
    (hU : ∀ q : U, σ q.val ≠ 0)
    (e : Trivialization SU2Model
      (TotalSpace.proj : TotalSpace SU2Model B.Fiber → M)) [e.IsLinear ℂ]
    (q : U) (hq : q.val ∈ e.baseSet) (v : SU2Model) :
    (actualNativeSectionMatrix B σ U e q).inverse v =
      (e (TotalSpace.mk' SU2Model q.val
        (actualNativeUnitFrame B q.val (actualNativeSectionWeight B σ U q • σ q.val)
          (actualNativeSectionWeight_norm B σ U hU q) v))).2 := by
  apply (actualNativeSectionMatrix_isInvertible B σ U hU e q hq).inverse_apply_eq.mpr
  change v = actualNativeDeterminantCoordinates B q.val
    (actualNativeSectionWeight B σ U q • σ q.val)
      (e.symmL ℂ q.val (e (TotalSpace.mk' SU2Model q.val
        (actualNativeUnitFrame B q.val (actualNativeSectionWeight B σ U q • σ q.val)
          (actualNativeSectionWeight_norm B σ U hU q) v))).2)
  rw [e.symmL_apply hq, e.symm_apply_apply_mk hq]
  exact ((actualNativeUnitCoordinates B q.val
    (actualNativeSectionWeight B σ U q • σ q.val)
    (actualNativeSectionWeight_norm B σ U hU q)).apply_symm_apply v).symm

include hσ in
/-- The actual inverse coordinate map is jointly smooth in the canonical
inclusion-pullback bundle, including its varying physical fiber. -/
theorem actualNativeSectionFrame_total_contMDiff
    [T2Space M] [NormalSpace M] [SigmaCompactSpace M]
    (hU : ∀ q : U, σ q.val ≠ 0) :
    let inc : C(U, M) := ⟨Subtype.val, continuous_subtype_val⟩
    letI := FiberBundle.pullback (F := SU2Model) (E := B.Fiber) inc
    letI := FiberBundle.chartedSpace (B := U) (HB := Model 4)
      (F := SU2Model) (E := ((inc : U → M) *ᵖ B.Fiber))
    ContMDiff IF IF ∞
      (fun z : U × SU2Model =>
        (TotalSpace.mk' SU2Model z.1
          (actualNativeUnitFrame B z.1.val
            (actualNativeSectionWeight B σ U z.1 • σ z.1.val)
            (actualNativeSectionWeight_norm B σ U hU z.1) z.2) :
          TotalSpace SU2Model ((inc : U → M) *ᵖ B.Fiber))) := by
  let inc : C(U, M) := ⟨Subtype.val, continuous_subtype_val⟩
  let f : ContMDiffMap (𝓡 4) (𝓡 4) U M ∞ :=
    ⟨Subtype.val, contMDiff_subtype_val (I := 𝓡 4) (U := U) (n := ∞)⟩
  letI := FiberBundle.pullback (F := SU2Model) (E := B.Fiber) inc
  letI := VectorBundle.pullback (𝕜 := ℝ) (F := SU2Model) (E := B.Fiber) inc
  letI : ContMDiffVectorBundle ∞ SU2Model ((inc : U → M) *ᵖ B.Fiber) (𝓡 4) :=
    ContMDiffVectorBundle.pullback SU2Model B.Fiber (𝓡 4) f
  change ContMDiff IF IF ∞
    (fun z : U × SU2Model =>
      (TotalSpace.mk' SU2Model z.1
        (actualNativeUnitFrame B z.1.val
          (actualNativeSectionWeight B σ U z.1 • σ z.1.val)
          (actualNativeSectionWeight_norm B σ U hU z.1) z.2) :
        TotalSpace SU2Model ((inc : U → M) *ᵖ B.Fiber)))
  intro z
  let e := trivializationAt SU2Model B.Fiber z.1.val
  have hx : z.1.val ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt _ _ _
  let ep := e.pullback inc
  letI : MemTrivializationAtlas ep := ⟨⟨e, inferInstance, rfl⟩⟩
  have hL := actualNativeSectionMatrix_contMDiffAt B σ hσ U hU e z.1 hx
  have hLi := ((actualNativeSectionMatrix_isInvertible B σ U hU e z.1 hx).contDiffAt_map_inverse
    (n := ∞)).contMDiffAt.comp z.1 hL
  have hcoord := (hLi.comp z
    (contMDiffAt_fst : ContMDiffAt IF (𝓡 4) ∞
      (Prod.fst : U × SU2Model → U) z)).clm_apply
      (contMDiffAt_snd : ContMDiffAt IF 𝓘(ℝ, SU2Model) ∞
        (Prod.snd : U × SU2Model → SU2Model) z)
  apply (ep.contMDiffAt_iff (IM := IF) (IB := 𝓡 4) (n := ∞)
    (f := fun r : U × SU2Model =>
      (TotalSpace.mk' SU2Model r.1
        (actualNativeUnitFrame B r.1.val
          (actualNativeSectionWeight B σ U r.1 • σ r.1.val)
          (actualNativeSectionWeight_norm B σ U hU r.1) r.2) :
        TotalSpace SU2Model ((inc : U → M) *ᵖ B.Fiber)))
    (x₀ := z) (ep.mem_source.mpr hx)).mpr
  refine ⟨contMDiffAt_fst, ?_⟩
  apply hcoord.congr_of_eventuallyEq
  have hmem : ∀ᶠ r : U × SU2Model in 𝓝 z, r.1.val ∈ e.baseSet :=
    ((e.open_baseSet.preimage continuous_subtype_val).preimage continuous_fst).mem_nhds hx
  filter_upwards [hmem] with r hr
  change (e (TotalSpace.mk' SU2Model r.1.val
      (actualNativeUnitFrame B r.1.val
        (actualNativeSectionWeight B σ U r.1 • σ r.1.val)
        (actualNativeSectionWeight_norm B σ U hU r.1) r.2))).2 =
    (actualNativeSectionMatrix B σ U e r.1).inverse r.2
  exact (actualNativeSectionMatrix_inverse_apply B σ U hU e r.1 hr r.2).symm

include hσ in
/-- Joint smoothness of the forward actual unitary coordinates, using the same
canonical pullback topology as the original NormalReduction contract. -/
theorem actualNativeSectionCoordinates_total_contMDiff
    [T2Space M] [NormalSpace M] [SigmaCompactSpace M]
    (hU : ∀ q : U, σ q.val ≠ 0) :
    let inc : C(U, M) := ⟨Subtype.val, continuous_subtype_val⟩
    letI := FiberBundle.pullback (F := SU2Model) (E := B.Fiber) inc
    letI := FiberBundle.chartedSpace (B := U) (HB := Model 4)
      (F := SU2Model) (E := ((inc : U → M) *ᵖ B.Fiber))
    ContMDiff IF IF ∞
      (fun z : TotalSpace SU2Model ((inc : U → M) *ᵖ B.Fiber) =>
        (z.proj, actualNativeUnitCoordinates B z.proj.val
          (actualNativeSectionWeight B σ U z.proj • σ z.proj.val)
          (actualNativeSectionWeight_norm B σ U hU z.proj) z.snd)) := by
  let inc : C(U, M) := ⟨Subtype.val, continuous_subtype_val⟩
  let f : ContMDiffMap (𝓡 4) (𝓡 4) U M ∞ :=
    ⟨Subtype.val, contMDiff_subtype_val (I := 𝓡 4) (U := U) (n := ∞)⟩
  letI := FiberBundle.pullback (F := SU2Model) (E := B.Fiber) inc
  letI := VectorBundle.pullback (𝕜 := ℝ) (F := SU2Model) (E := B.Fiber) inc
  letI : ContMDiffVectorBundle ∞ SU2Model ((inc : U → M) *ᵖ B.Fiber) (𝓡 4) :=
    ContMDiffVectorBundle.pullback SU2Model B.Fiber (𝓡 4) f
  change ContMDiff IF IF ∞
    (fun z : TotalSpace SU2Model ((inc : U → M) *ᵖ B.Fiber) =>
      (z.proj, actualNativeUnitCoordinates B z.proj.val
        (actualNativeSectionWeight B σ U z.proj • σ z.proj.val)
        (actualNativeSectionWeight_norm B σ U hU z.proj) z.snd))
  intro z
  let e := trivializationAt SU2Model B.Fiber z.proj.val
  have hx : z.proj.val ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt _ _ _
  let ep := e.pullback inc
  letI : MemTrivializationAtlas ep := ⟨⟨e, inferInstance, rfl⟩⟩
  have hbase : ContMDiffAt IF (𝓡 4) ∞
      (TotalSpace.proj : TotalSpace SU2Model ((inc : U → M) *ᵖ B.Fiber) → U) z :=
    (contMDiff_proj (F := SU2Model) (E := ((inc : U → M) *ᵖ B.Fiber))
      (IB := 𝓡 4) (n := ∞)).contMDiffAt
  have hcoord : ContMDiffAt IF 𝓘(ℝ, SU2Model) ∞
      (fun r : TotalSpace SU2Model ((inc : U → M) *ᵖ B.Fiber) => (ep r).2) z :=
    ((ep.contMDiffAt_iff (IM := IF) (IB := 𝓡 4) (n := ∞)
      (f := (id : TotalSpace SU2Model ((inc : U → M) *ᵖ B.Fiber) →
        TotalSpace SU2Model ((inc : U → M) *ᵖ B.Fiber)))
      (x₀ := z) (ep.mem_source.mpr hx)).mp
      (contMDiffAt_id : ContMDiffAt IF IF ∞
        (id : TotalSpace SU2Model ((inc : U → M) *ᵖ B.Fiber) →
          TotalSpace SU2Model ((inc : U → M) *ᵖ B.Fiber)) z)).2
  have hL := (actualNativeSectionMatrix_contMDiffAt B σ hσ U hU e z.proj hx).comp z hbase
  apply hbase.prodMk
  apply (hL.clm_apply hcoord).congr_of_eventuallyEq
  have hmemU : ∀ᶠ r : U in 𝓝 z.proj, r.val ∈ e.baseSet :=
    (e.open_baseSet.preimage continuous_subtype_val).mem_nhds hx
  have hmem := hbase.continuousAt.eventually hmemU
  filter_upwards [hmem] with r hr
  change actualNativeDeterminantCoordinates B r.proj.val
      (actualNativeSectionWeight B σ U r.proj • σ r.proj.val) r.snd =
    actualNativeDeterminantCoordinates B r.proj.val
      (actualNativeSectionWeight B σ U r.proj • σ r.proj.val)
      (e.symmL ℂ r.proj.val (e (TotalSpace.mk' SU2Model r.proj.val r.snd)).2)
  rw [e.symmL_apply hr, e.symm_apply_apply_mk hr]

end NativeBundle

variable {K : Representative} {d : ImmersedDisk K}

/-- G/E-only joint smoothness of the actual selected frame on the actual
section's nonzero locus. The topology is the literal inclusion pullback. -/
theorem actualRelativeUnitaryFrame_total_contMDiff (G : Geometry d)
    (E : FramedSU2Bundle.{u} d G) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := E.bundle.normedFiber
    letI := E.bundle.totalTopology
    letI : ∀ q, TopologicalSpace (E.AmbientFiber q) := fun q => inferInstance
    letI : FiberBundle SU2Model E.AmbientFiber := E.bundle.fiberBundle
    letI := E.bundle.realVectorBundle
    letI := E.bundle.smoothVectorBundle
    letI := FiberBundle.chartedSpace (B := Ambient d) (HB := Model 4)
      (F := SU2Model) (E := E.AmbientFiber)
    let U : TopologicalSpace.Opens (Ambient d) := actualSectionNonzeroDomain G E
    letI : TopologicalSpace U :=
      @instTopologicalSpaceSubtype (Ambient d)
        (fun x => x ∈ (U : Set (Ambient d))) inferInstance
    letI : TopologicalSpace (U × SU2Model) :=
      @instTopologicalSpaceProd U SU2Model inferInstance inferInstance
    let inc : C(U, Ambient d) := ⟨Subtype.val, continuous_subtype_val⟩
    letI := FiberBundle.pullback (F := SU2Model) (E := E.AmbientFiber) inc
    letI := FiberBundle.chartedSpace (B := U) (HB := Model 4)
      (F := SU2Model) (E := ((inc : U → Ambient d) *ᵖ E.AmbientFiber))
    ContMDiff IF IF ∞
      (fun z : U × SU2Model =>
        (TotalSpace.mk' SU2Model z.1 (actualRelativeUnitaryFrame G E z.1 z.2) :
          TotalSpace SU2Model ((inc : U → Ambient d) *ᵖ E.AmbientFiber))) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.ambientT2
  letI := ambient_sigmaCompact G
  letI := ambient_normal G
  letI := E.bundle.normedFiber
  letI := E.bundle.totalTopology
  letI : ∀ q, TopologicalSpace (E.AmbientFiber q) := fun q => inferInstance
  letI : FiberBundle SU2Model E.AmbientFiber := E.bundle.fiberBundle
  letI := E.bundle.realVectorBundle
  letI := E.bundle.smoothVectorBundle
  letI := FiberBundle.chartedSpace (B := Ambient d) (HB := Model 4)
    (F := SU2Model) (E := E.AmbientFiber)
  let U : TopologicalSpace.Opens (Ambient d) := actualSectionNonzeroDomain G E
  letI : TopologicalSpace U :=
    @instTopologicalSpaceSubtype (Ambient d)
      (fun x => x ∈ (U : Set (Ambient d))) inferInstance
  letI : TopologicalSpace (U × SU2Model) :=
    @instTopologicalSpaceProd U SU2Model inferInstance inferInstance
  let inc : C(U, Ambient d) := ⟨Subtype.val, continuous_subtype_val⟩
  letI := FiberBundle.pullback (F := SU2Model) (E := E.AmbientFiber) inc
  letI := FiberBundle.chartedSpace (B := U) (HB := Model 4)
    (F := SU2Model) (E := ((inc : U → Ambient d) *ᵖ E.AmbientFiber))
  exact actualNativeSectionFrame_total_contMDiff E.bundle
    (actualRelativeAmbientSection G E) (actualRelativeAmbientSection_smooth G E)
    (actualSectionNonzeroDomain G E)
    (fun q => (actualSectionNonzeroDomain_mem G E q.val).mp q.property)

theorem actualRelativeUnitaryCoordinates_total_contMDiff (G : Geometry d)
    (E : FramedSU2Bundle.{u} d G) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := E.bundle.normedFiber
    letI := E.bundle.totalTopology
    letI : ∀ q, TopologicalSpace (E.AmbientFiber q) := fun q => inferInstance
    letI : FiberBundle SU2Model E.AmbientFiber := E.bundle.fiberBundle
    letI := E.bundle.realVectorBundle
    letI := E.bundle.smoothVectorBundle
    letI := FiberBundle.chartedSpace (B := Ambient d) (HB := Model 4)
      (F := SU2Model) (E := E.AmbientFiber)
    let U : TopologicalSpace.Opens (Ambient d) := actualSectionNonzeroDomain G E
    letI : TopologicalSpace U :=
      @instTopologicalSpaceSubtype (Ambient d)
        (fun x => x ∈ (U : Set (Ambient d))) inferInstance
    letI : TopologicalSpace (U × SU2Model) :=
      @instTopologicalSpaceProd U SU2Model inferInstance inferInstance
    let inc : C(U, Ambient d) := ⟨Subtype.val, continuous_subtype_val⟩
    letI := FiberBundle.pullback (F := SU2Model) (E := E.AmbientFiber) inc
    letI := FiberBundle.chartedSpace (B := U) (HB := Model 4)
      (F := SU2Model) (E := ((inc : U → Ambient d) *ᵖ E.AmbientFiber))
    ContMDiff IF IF ∞
      (fun z : TotalSpace SU2Model ((inc : U → Ambient d) *ᵖ E.AmbientFiber) =>
        (z.proj, actualRelativeUnitaryCoordinates G E z.proj z.snd)) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.ambientT2
  letI := ambient_sigmaCompact G
  letI := ambient_normal G
  letI := E.bundle.normedFiber
  letI := E.bundle.totalTopology
  letI : ∀ q, TopologicalSpace (E.AmbientFiber q) := fun q => inferInstance
  letI : FiberBundle SU2Model E.AmbientFiber := E.bundle.fiberBundle
  letI := E.bundle.realVectorBundle
  letI := E.bundle.smoothVectorBundle
  letI := FiberBundle.chartedSpace (B := Ambient d) (HB := Model 4)
    (F := SU2Model) (E := E.AmbientFiber)
  let U : TopologicalSpace.Opens (Ambient d) := actualSectionNonzeroDomain G E
  letI : TopologicalSpace U :=
    @instTopologicalSpaceSubtype (Ambient d)
      (fun x => x ∈ (U : Set (Ambient d))) inferInstance
  letI : TopologicalSpace (U × SU2Model) :=
    @instTopologicalSpaceProd U SU2Model inferInstance inferInstance
  let inc : C(U, Ambient d) := ⟨Subtype.val, continuous_subtype_val⟩
  letI := FiberBundle.pullback (F := SU2Model) (E := E.AmbientFiber) inc
  letI := FiberBundle.chartedSpace (B := U) (HB := Model 4)
    (F := SU2Model) (E := ((inc : U → Ambient d) *ᵖ E.AmbientFiber))
  exact actualNativeSectionCoordinates_total_contMDiff E.bundle
    (actualRelativeAmbientSection G E) (actualRelativeAmbientSection_smooth G E)
    (actualSectionNonzeroDomain G E)
    (fun q => (actualSectionNonzeroDomain_mem G E q.val).mp q.property)

end KnotHolonomy.ContractRevision20261026.NativeActualSectionUnitaryFrameRegularity
end

end

/- Frozen original body 03: KnotHolonomy.ContractRevision20261026.NativeActualBoundaryRelativeReduction -/
section

/-!
Actual B-dependent restriction of the constructed physical normal reduction.
The two radii and the full longitude functions are chosen from the ORIGINAL
BoundaryNormalForm witnesses. Their positive minimum with the actual E radius
defines a new open disk in the SAME normal realization. The physical sigma,
projector, original metric, full end-tube map and all original times remain
unchanged. The new cutoff and angular form are explicit new choices.

This file does not construct an ambient SU2 connection or assert its parallel
or end-reference equations. Those require the actual subsequent connection
construction. The parent112 is still a candidate while this file is authored.
-/

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open Set Function Filter Topology Bundle Manifold
open scoped Topology ContDiff Manifold Bundle
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 Completion ASDGeometry ASDNormalConventions ASDSectors
open KnotHolonomy.Dots.Development SphereIntegration SingularAnalysis.FixedCone ReferenceConnection
open KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotTubularNeighborhood
open KnotHolonomy.ContractRevision20261025
open NativeActualNormalQuotientMetric NativeActualNormalQuotientBundle
open NativeNormalAngularCartan NativeConeMetricNormalBounds
open NativeOriginalEndMetricCutoff
open KnotHolonomy.ContractRevision20261026
open NativeActualRelativeNormalSmoothInverse NativeActualRelativeNormalRadius
open NativeActualUniformNormalSupport NativeActualPreferredBaseRestrictedNormalCharts
open NativeActualPreferredConeOverlap NativeActualStrongInnerEndAmbientNeighborhood
open NativeActualFinalConeMetricData NativeActualCutoffAngularForm
open NativeActualFramedEndProjectors NativeActualRelativeAmbientSection
open NativeActualSectionNormalSupport NativeActualRelativeNormalReduction
open NativeActualSectionCutoffAngularForm

run_cmd do
  let env ← Lean.getEnv
  for name in #[
    `KnotHolonomy.ContractRevision20261026.NativeActualBoundaryRelativeReduction.actualBoundaryModelRadius,
    `KnotHolonomy.ContractRevision20261026.NativeActualBoundaryRelativeReduction.actualBoundaryModelLongitude,
    `KnotHolonomy.ContractRevision20261026.NativeActualBoundaryRelativeReduction.actualBoundaryModelData,
    `KnotHolonomy.ContractRevision20261026.NativeActualBoundaryRelativeReduction.actualBoundaryUniformNormalRadius,
    `KnotHolonomy.ContractRevision20261026.NativeActualBoundaryRelativeReduction.actualBoundaryUniformNormalRadius_properties,
    `KnotHolonomy.ContractRevision20261026.NativeActualBoundaryRelativeReduction.actualBoundaryNormalNeighborhood,
    `KnotHolonomy.ContractRevision20261026.NativeActualBoundaryRelativeReduction.actualBoundaryNormalNeighborhood_surface,
    `KnotHolonomy.ContractRevision20261026.NativeActualBoundaryRelativeReduction.actualBoundaryNormalNeighborhood_closure_subset_section,
    `KnotHolonomy.ContractRevision20261026.NativeActualBoundaryRelativeReduction.actualBoundaryNormalNeighborhood_closure_properties,
    `KnotHolonomy.ContractRevision20261026.NativeActualBoundaryRelativeReduction.actualBoundaryNormalNeighborhood_originalEnd,
    `KnotHolonomy.ContractRevision20261026.NativeActualBoundaryRelativeReduction.actualBoundaryNormalNeighborhood_originalEnd_radius,
    `KnotHolonomy.ContractRevision20261026.NativeActualBoundaryRelativeReduction.actualBoundaryRegularMatrix_on_neighborhood,
    `KnotHolonomy.ContractRevision20261026.NativeActualBoundaryRelativeReduction.actualBoundaryNormalReduction,
    `KnotHolonomy.ContractRevision20261026.NativeActualBoundaryRelativeReduction.actualBoundaryNormalReduction_neighborhood,
    `KnotHolonomy.ContractRevision20261026.NativeActualBoundaryRelativeReduction.actualBoundaryNormalReduction_projection,
    `KnotHolonomy.ContractRevision20261026.NativeActualBoundaryRelativeReduction.actualBoundaryNormalReduction_outerEnd,
    `KnotHolonomy.ContractRevision20261026.NativeActualBoundaryRelativeReduction.actualBoundaryNormalReduction_innerEnd,
    `KnotHolonomy.ContractRevision20261026.NativeActualBoundaryRelativeReduction.actualBoundaryAngularCutoffBump,
    `KnotHolonomy.ContractRevision20261026.NativeActualBoundaryRelativeReduction.actualBoundaryAngularCutoff,
    `KnotHolonomy.ContractRevision20261026.NativeActualBoundaryRelativeReduction.actualBoundaryAngularCutoff_properties,
    `KnotHolonomy.ContractRevision20261026.NativeActualBoundaryRelativeReduction.actualBoundaryAngularCutoff_nonzero_lt,
    `KnotHolonomy.ContractRevision20261026.NativeActualBoundaryRelativeReduction.actualBoundaryAngularCutoff_mul_section,
    `KnotHolonomy.ContractRevision20261026.NativeActualBoundaryRelativeReduction.actualBoundaryCutoffAngularForm,
    `KnotHolonomy.ContractRevision20261026.NativeActualBoundaryRelativeReduction.actualBoundaryCutoffAngularForm_apply,
    `KnotHolonomy.ContractRevision20261026.NativeActualBoundaryRelativeReduction.actualBoundaryCutoffAngularForm_nonzero_mem,
    `KnotHolonomy.ContractRevision20261026.NativeActualBoundaryRelativeReduction.actualBoundaryClosedHalfDisk_subset_neighborhood,
    `KnotHolonomy.ContractRevision20261026.NativeActualBoundaryRelativeReduction.actualBoundaryCutoffAngularForm_zero_off_closedDisk,
    `KnotHolonomy.ContractRevision20261026.NativeActualBoundaryRelativeReduction.actualBoundaryCutoffAngularForm_contMDiff,
    `KnotHolonomy.ContractRevision20261026.NativeActualBoundaryRelativeReduction.actualBoundaryCutoffAngularForm_coefficients_contDiffOn,
    `KnotHolonomy.ContractRevision20261026.NativeActualBoundaryRelativeReduction.actualBoundaryCutoffAngularForm_finalChart,
    `KnotHolonomy.ContractRevision20261026.NativeActualBoundaryRelativeReduction.actualBoundaryCutoffAngularAmbientSupport,
    `KnotHolonomy.ContractRevision20261026.NativeActualBoundaryRelativeReduction.actualBoundaryCutoffAngularAmbientSupport_closure,
    `KnotHolonomy.ContractRevision20261026.NativeActualBoundaryRelativeReduction.actualBoundaryAngularModelCondition,
    `KnotHolonomy.ContractRevision20261026.NativeActualBoundaryRelativeReduction.actualBoundaryCutoffAngularForm_originalEnd_scalar
  ] do
    if env.contains name then
      throwError "Actual boundary-relative declaration already has an owner: {name}"

namespace KnotHolonomy.ContractRevision20261026.NativeActualBoundaryRelativeReduction

universe u
variable {K : Representative} {d : ImmersedDisk K}
local notation "IF" => (ModelWithCorners.prod (𝓡 4) 𝓘(ℝ, SU2Model))
local notation "N2" => KnotHolonomy.Family.KnotNormalTwoFrame.E2

section BoundaryData

variable (nu ell : ℕ) (B : ASDReference.BoundaryConnections (K := K))
variable (hB : ASDReference.BoundaryNormalForm nu ell B)

/-- Exact witness radius of the original model representative, separately for
each original side. No new uniform radius is assumed of B. -/
def actualBoundaryModelRadius (side : Bool) : ℝ :=
  (hB side).choose

/-- The full original smooth diagonal longitude function is retained. -/
def actualBoundaryModelLongitude (side : Bool) : Source → ℝ :=
  (hB side).choose_spec.2.2.choose

theorem actualBoundaryModelData (side : Bool) :
    0 < actualBoundaryModelRadius nu ell B hB side ∧
    actualBoundaryModelRadius nu ell B hB side ≤ innerRadius (endKnot (K := K) side) ∧
    ContMDiff sourceModel 𝓘(ℝ, ℝ) ∞ (actualBoundaryModelLongitude nu ell B hB side) ∧
    (∀ x : Source, actualBoundaryModelLongitude nu ell B hB side x =
      actualBoundaryModelLongitude nu ell B hB side (x.1, 0)) ∧
    ∀ (x : nativeTubeSourceOpen (endKnot (K := K) side))
      (hx : ‖x.val.2‖ < actualBoundaryModelRadius nu ell B hB side) (i : Fin 3),
      nativeRegularMatrix (endKnot (K := K) side) nu ell (B side).val x
        (nativeTubeCartesianFrame (endKnot (K := K) side) x i) =
          if i = 0 then actualBoundaryModelLongitude nu ell B hB side x.val •
            BoundaryModel.generator else 0 := by
  exact ⟨(hB side).choose_spec.1, (hB side).choose_spec.2.1,
    (hB side).choose_spec.2.2.choose_spec⟩

end BoundaryData

section Construction

variable (G : Geometry d) (E : FramedSU2Bundle.{u} d G)
variable (nu ell : ℕ) (B : ASDReference.BoundaryConnections (K := K))
variable (hB : ASDReference.BoundaryNormalForm nu ell B)

/-- Explicit NEW radius, below the existing E radius and both ACTUAL original
normal-form radii. Original tubeRadius and the full F_L end identity are not
redefined or narrowed by this support choice. -/
def actualBoundaryUniformNormalRadius : ℝ :=
  min (actualSectionUniformNormalRadius G E / 2)
    (min (actualBoundaryModelRadius nu ell B hB false / 2)
      (actualBoundaryModelRadius nu ell B hB true / 2))

theorem actualBoundaryUniformNormalRadius_properties :
    0 < actualBoundaryUniformNormalRadius G E nu ell B hB ∧
    actualBoundaryUniformNormalRadius G E nu ell B hB ≤
      actualSectionUniformNormalRadius G E / 2 ∧
    (∀ side : Bool, actualBoundaryUniformNormalRadius G E nu ell B hB ≤
      actualBoundaryModelRadius nu ell B hB side / 2) ∧
    actualBoundaryUniformNormalRadius G E nu ell B hB ≤ actualUniformNormalRadius G := by
  have hE := actualSectionUniformNormalRadius_properties G E
  have hi := (actualBoundaryModelData nu ell B hB false).1
  have ho := (actualBoundaryModelData nu ell B hB true).1
  have hleft : actualBoundaryUniformNormalRadius G E nu ell B hB ≤
      actualSectionUniformNormalRadius G E / 2 := min_le_left _ _
  refine ⟨lt_min (half_pos hE.1) (lt_min (half_pos hi) (half_pos ho)), hleft, ?_, ?_⟩
  · intro side
    cases side
    · exact (min_le_right _ _).trans (min_le_left _ _)
    · exact (min_le_right _ _).trans (min_le_right _ _)
  · linarith [hE.2.1, (actualUniformNormalRadius_properties G).1]

def actualBoundaryNormalNeighborhood : TopologicalSpace.Opens (Ambient d) :=
  ⟨actualNormalOpenDiskImage G (actualBoundaryUniformNormalRadius G E nu ell B hB),
    actualNormalOpenDiskImage_isOpen G _⟩

theorem actualBoundaryNormalNeighborhood_surface :
    range (surfaceMap d) ⊆
      (actualBoundaryNormalNeighborhood G E nu ell B hB : Set (Ambient d)) :=
  actualNormalOpenDiskImage_surface_subset G _
    (actualBoundaryUniformNormalRadius_properties G E nu ell B hB).1

theorem actualBoundaryNormalNeighborhood_closure_subset_section :
    closure (actualBoundaryNormalNeighborhood G E nu ell B hB : Set (Ambient d)) ⊆
      (actualSectionNormalNeighborhood G E : Set (Ambient d)) := by
  have h := actualBoundaryUniformNormalRadius_properties G E nu ell B hB
  have hE := actualSectionUniformNormalRadius_properties G E
  have hc : closure (actualNormalOpenDiskImage G
      (actualBoundaryUniformNormalRadius G E nu ell B hB)) ⊆
      actualNormalClosedDiskImage G (actualBoundaryUniformNormalRadius G E nu ell B hB) :=
    closure_minimal (actualNormalOpenDiskImage_subset_closedImage G _)
      (actualNormalClosedDiskImage_isClosed G _ h.2.2.2)
  exact hc.trans (actualClosedDiskImage_subset_larger_open G _ _
    (by linarith [h.2.1, hE.1]) h.2.2.2)

theorem actualBoundaryNormalNeighborhood_closure_properties :
    closure (actualBoundaryNormalNeighborhood G E nu ell B hB : Set (Ambient d)) ⊆
      (actualSectionNonzeroDomain G E : Set (Ambient d)) ∩
        (actualStrongInnerEndAmbientCore G : Set (Ambient d)) ∧
    closure (actualBoundaryNormalNeighborhood G E nu ell B hB : Set (Ambient d)) ⊆
      ⋃ s : Surface d, (actualFinalNormalChart G s).chart.target := by
  have h := (actualBoundaryNormalNeighborhood_closure_subset_section G E nu ell B hB).trans
    subset_closure
  exact ⟨h.trans (actualSectionNormalNeighborhood_closure_subset G E),
    h.trans (actualSectionNormalNeighborhood_closure_subset_finalCharts G E)⟩

/-- The smaller SUPPORT neighborhood contains the literal end parameter for
every original nonnegative time; the full original tube map remains fixed. -/
theorem actualBoundaryNormalNeighborhood_originalEnd (side : Bool) (c : Circle)
    (t : EndTime) (v : N2)
    (hv : ‖v‖ < actualBoundaryUniformNormalRadius G E nu ell B hB) :
    originalEndWithZero d side (tubeMap (endKnot (K := K) side) (c, v), t) ∈
      actualBoundaryNormalNeighborhood G E nu ell B hB :=
  actualNormalOpenDiskImage_originalEnd_mem G side c t v _ hv
    (actualBoundaryUniformNormalRadius_properties G E nu ell B hB).2.2.2

theorem actualBoundaryNormalNeighborhood_originalEnd_radius (side : Bool) (c : Circle)
    (t : EndTime) (v : N2) (hv : ‖v‖ < tubeRadius (endKnot (K := K) side))
    (hp : originalEndWithZero d side (tubeMap (endKnot (K := K) side) (c, v), t) ∈
      actualBoundaryNormalNeighborhood G E nu ell B hB) :
    ‖v‖ < actualBoundaryModelRadius nu ell B hB side := by
  have hr : actualAmbientNormalRadius G
      (originalEndWithZero d side (tubeMap (endKnot (K := K) side) (c, v), t)) <
      actualBoundaryUniformNormalRadius G E nu ell B hB := hp.2
  rw [actualAmbientNormalRadius_originalEnd G side c t v hv] at hr
  have hbound := (actualBoundaryUniformNormalRadius_properties G E nu ell B hB).2.2.1 side
  have hpos := (actualBoundaryModelData nu ell B hB side).1
  linarith

/-- The original model identity is now actually available everywhere on the
end part of the selected neighborhood, with its full retained longitude. -/
theorem actualBoundaryRegularMatrix_on_neighborhood (side : Bool)
    (x : nativeTubeSourceOpen (endKnot (K := K) side)) (t : EndTime)
    (hx : originalEndWithZero d side (tubeMap (endKnot (K := K) side) x.val, t) ∈
      actualBoundaryNormalNeighborhood G E nu ell B hB) (i : Fin 3) :
    nativeRegularMatrix (endKnot (K := K) side) nu ell (B side).val x
      (nativeTubeCartesianFrame (endKnot (K := K) side) x i) =
        if i = 0 then actualBoundaryModelLongitude nu ell B hB side x.val •
          BoundaryModel.generator else 0 := by
  apply (actualBoundaryModelData nu ell B hB side).2.2.2.2 x
  exact actualBoundaryNormalNeighborhood_originalEnd_radius G E nu ell B hB
    side x.val.1 t x.val.2 x.property.1 hx

/-- The same physical projector on the smaller ACTUAL neighborhood. Its
original inclusion-pullback smoothness is supplied by the already constructed
sigma theorem, without replacing that requirement by fiberwise linearity. -/
def actualBoundaryNormalReduction : ASDReference.NormalReduction E := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := E.bundle.normedFiber
  letI := E.bundle.totalTopology
  letI : ∀ q, TopologicalSpace (E.AmbientFiber q) := fun q => inferInstance
  letI : FiberBundle SU2Model E.AmbientFiber := E.bundle.fiberBundle
  letI := E.bundle.realVectorBundle
  letI := E.bundle.smoothVectorBundle
  letI := FiberBundle.chartedSpace (B := Ambient d) (HB := Model 4)
    (F := SU2Model) (E := E.AmbientFiber)
  have hsub : (actualBoundaryNormalNeighborhood G E nu ell B hB : Set (Ambient d)) ⊆
      (actualSectionNormalNeighborhood G E : Set (Ambient d)) :=
    subset_closure.trans (actualBoundaryNormalNeighborhood_closure_subset_section G E nu ell B hB)
  refine {
    neighborhood := actualBoundaryNormalNeighborhood G E nu ell B hB
    contains_surface := actualBoundaryNormalNeighborhood_surface G E nu ell B hB
    projection := fun q => actualRelativeAmbientProjector G E q.val
    idempotent := ?_
    hermitian := ?_
    rank_one := ?_
    smooth := ?_
  }
  · intro q v
    exact (actualRelativeNormalReduction G E).idempotent ⟨q.val, hsub q.property⟩ v
  · intro q v w
    exact (actualRelativeNormalReduction G E).hermitian ⟨q.val, hsub q.property⟩ v w
  · intro q
    exact (actualRelativeNormalReduction G E).rank_one ⟨q.val, hsub q.property⟩
  · have hs := actualRelativeAmbientSection_smooth G E
    change ContMDiff (𝓡 4) IF ∞
      (fun x : Ambient d =>
        (TotalSpace.mk' SU2Model x (actualRelativeAmbientSection G E x) :
          TotalSpace SU2Model E.AmbientFiber)) at hs
    exact actualSectionLineProjection_pullback_contMDiff E.bundle
      (actualRelativeAmbientSection G E) hs (actualBoundaryNormalNeighborhood G E nu ell B hB)
      (fun q => (actualSectionNonzeroDomain_mem G E q.val).mp
        (actualSectionNormalNeighborhood_subset_nonzero G E (hsub q.property)))

theorem actualBoundaryNormalReduction_neighborhood :
    (actualBoundaryNormalReduction G E nu ell B hB).neighborhood =
      actualBoundaryNormalNeighborhood G E nu ell B hB := rfl

theorem actualBoundaryNormalReduction_projection
    (q : (actualBoundaryNormalReduction G E nu ell B hB).neighborhood) :
    (actualBoundaryNormalReduction G E nu ell B hB).projection q =
      actualRelativeAmbientProjector G E q.val := rfl

theorem actualBoundaryNormalReduction_outerEnd (p : UnitS3 × EndTime)
    (hp : outerEnd d p ∈ (actualBoundaryNormalReduction G E nu ell B hB).neighborhood)
    (v : SU2Model) :
    letI := G.ambientCharts
    (actualBoundaryNormalReduction G E nu ell B hB).projection ⟨outerEnd d p, hp⟩
      (E.outer.symmL ℂ (outerEnd d p) v) =
        E.outer.symmL ℂ (outerEnd d p)
          ((v 0) • EuclideanSpace.basisFun (Fin 2) ℂ 0) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  rw [actualBoundaryNormalReduction_projection, actualRelativeAmbientProjector_outerEnd]
  exact actualFramedOuterProjector_originalEnd G E p v

theorem actualBoundaryNormalReduction_innerEnd (p : UnitS3 × EndTime)
    (hp : innerEndMap d p ∈ (actualBoundaryNormalReduction G E nu ell B hB).neighborhood)
    (v : SU2Model) :
    letI := G.ambientCharts
    (actualBoundaryNormalReduction G E nu ell B hB).projection ⟨innerEndMap d p, hp⟩
      (E.inner.symmL ℂ (innerEndMap d p) v) =
        E.inner.symmL ℂ (innerEndMap d p)
          ((v 0) • EuclideanSpace.basisFun (Fin 2) ℂ 0) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  rw [actualBoundaryNormalReduction_projection, actualRelativeAmbientProjector_innerEnd]
  exact actualFramedInnerProjector_originalEnd G E p v

/-- New B-dependent cutoff; the previous E cutoff remains an unchanged
supplier for the actual covector field below. -/
def actualBoundaryAngularCutoffBump : ContDiffBump (0 : ℝ) where
  rIn := actualBoundaryUniformNormalRadius G E nu ell B hB / 4
  rOut := actualBoundaryUniformNormalRadius G E nu ell B hB / 2
  rIn_pos := div_pos (actualBoundaryUniformNormalRadius_properties G E nu ell B hB).1
    (by norm_num)
  rIn_lt_rOut := by
    linarith [(actualBoundaryUniformNormalRadius_properties G E nu ell B hB).1]

def actualBoundaryAngularCutoff : ℝ → ℝ :=
  actualBoundaryAngularCutoffBump G E nu ell B hB

theorem actualBoundaryAngularCutoff_properties :
    ContDiff ℝ ∞ (actualBoundaryAngularCutoff G E nu ell B hB) ∧
    (∀ x : ℝ, 0 ≤ x → x ≤ actualBoundaryUniformNormalRadius G E nu ell B hB / 4 →
      actualBoundaryAngularCutoff G E nu ell B hB x = 1) ∧
    (∀ x : ℝ, actualBoundaryUniformNormalRadius G E nu ell B hB / 2 ≤ x →
      actualBoundaryAngularCutoff G E nu ell B hB x = 0) := by
  refine ⟨(actualBoundaryAngularCutoffBump G E nu ell B hB).contDiff, ?_, ?_⟩
  · intro x hx hxr
    apply (actualBoundaryAngularCutoffBump G E nu ell B hB).one_of_mem_closedBall
    change dist x 0 ≤ actualBoundaryUniformNormalRadius G E nu ell B hB / 4
    simpa only [dist_zero_right, Real.norm_eq_abs, abs_of_nonneg hx] using hxr
  · intro x hx
    apply (actualBoundaryAngularCutoffBump G E nu ell B hB).zero_of_le_dist
    change actualBoundaryUniformNormalRadius G E nu ell B hB / 2 ≤ dist x 0
    have hx0 : 0 ≤ x :=
      (half_pos (actualBoundaryUniformNormalRadius_properties G E nu ell B hB).1).le.trans hx
    simpa only [dist_zero_right, Real.norm_eq_abs, abs_of_nonneg hx0] using hx

theorem actualBoundaryAngularCutoff_nonzero_lt (x : ℝ)
    (hx : actualBoundaryAngularCutoff G E nu ell B hB x ≠ 0) :
    x < actualBoundaryUniformNormalRadius G E nu ell B hB / 2 := by
  by_contra h
  exact hx ((actualBoundaryAngularCutoff_properties G E nu ell B hB).2.2 x (le_of_not_gt h))

theorem actualBoundaryAngularCutoff_mul_section (x : ℝ) (hx : 0 ≤ x) :
    actualBoundaryAngularCutoff G E nu ell B hB x * actualSectionAngularCutoff G E x =
      actualBoundaryAngularCutoff G E nu ell B hB x := by
  by_cases hc : actualBoundaryAngularCutoff G E nu ell B hB x = 0
  · rw [hc, zero_mul]
  · have hsmall := actualBoundaryAngularCutoff_nonzero_lt G E nu ell B hB x hc
    have hbound := (actualBoundaryUniformNormalRadius_properties G E nu ell B hB).2.1
    have hold : actualSectionAngularCutoff G E x = 1 :=
      actualSectionAngularCutoff_one G E x hx (by linarith)
    rw [hold, mul_one]

/-- The literal new angular covector, on the original fixed complement. -/
def actualBoundaryCutoffAngularForm (q : Complement G) :
    letI := G.ambientCharts
    TangentSpace (𝓡 4) q →L[ℝ] ℝ := by
  letI := G.ambientCharts
  exact actualBoundaryAngularCutoff G E nu ell B hB (actualAmbientNormalRadius G q.val) •
    actualSectionCutoffAngularForm G E q

theorem actualBoundaryCutoffAngularForm_apply (q : Complement G) :
    letI := G.ambientCharts
    ∀ v : TangentSpace (𝓡 4) q,
      actualBoundaryCutoffAngularForm G E nu ell B hB q v =
        actualBoundaryAngularCutoff G E nu ell B hB (actualAmbientNormalRadius G q.val) *
          actualSectionCutoffAngularForm G E q v := by
  letI := G.ambientCharts
  intro v
  rfl

theorem actualBoundaryCutoffAngularForm_nonzero_mem (q : Complement G) :
    letI := G.ambientCharts
    actualBoundaryCutoffAngularForm G E nu ell B hB q ≠ 0 →
      q.val ∈ actualNormalOpenDiskImage G
        (actualBoundaryUniformNormalRadius G E nu ell B hB / 2) := by
  letI := G.ambientCharts
  intro hne
  have hold : actualSectionCutoffAngularForm G E q ≠ 0 := by
    intro h
    apply hne
    change actualBoundaryAngularCutoff G E nu ell B hB (actualAmbientNormalRadius G q.val) •
      actualSectionCutoffAngularForm G E q = 0
    rw [h, smul_zero]
  have hcut : actualBoundaryAngularCutoff G E nu ell B hB
      (actualAmbientNormalRadius G q.val) ≠ 0 := by
    intro h
    apply hne
    change actualBoundaryAngularCutoff G E nu ell B hB (actualAmbientNormalRadius G q.val) •
      actualSectionCutoffAngularForm G E q = 0
    rw [h, zero_smul]
  exact ⟨(actualSectionCutoffAngularForm_nonzero_mem G E q hold).1,
    actualBoundaryAngularCutoff_nonzero_lt G E nu ell B hB _ hcut⟩

theorem actualBoundaryClosedHalfDisk_subset_neighborhood :
    actualNormalClosedDiskImage G (actualBoundaryUniformNormalRadius G E nu ell B hB / 2) ⊆
      (actualBoundaryNormalNeighborhood G E nu ell B hB : Set (Ambient d)) := by
  have h := actualBoundaryUniformNormalRadius_properties G E nu ell B hB
  apply actualClosedDiskImage_subset_larger_open G _ _ (half_lt_self h.1)
  linarith [h.1, h.2.2.2]

theorem actualBoundaryCutoffAngularForm_zero_off_closedDisk (q : Complement G)
    (hq : q.val ∉ actualNormalClosedDiskImage G
      (actualBoundaryUniformNormalRadius G E nu ell B hB / 2)) :
    letI := G.ambientCharts
    actualBoundaryCutoffAngularForm G E nu ell B hB q = 0 := by
  letI := G.ambientCharts
  by_contra h
  exact hq ((actualNormalOpenDiskImage_subset_closedImage G _)
    (actualBoundaryCutoffAngularForm_nonzero_mem G E nu ell B hB q h))

/-- Joint smoothness on the entire original tangent bundle: actual radius is
used only inside its domain off the surface, and the outside germ is zero. -/
theorem actualBoundaryCutoffAngularForm_contMDiff :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ContMDiff (𝓡 4).tangent 𝓘(ℝ) ∞
      (fun v : TangentBundle (𝓡 4) (Complement G) =>
        actualBoundaryCutoffAngularForm G E nu ell B hB v.proj v.2) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := actualNormalTotalTopology G
  letI := actualNormalFiberBundle G
  letI := actualNormalVectorBundle G
  letI := actualNormalContMDiffVectorBundle G
  have hproj : ContMDiff (𝓡 4).tangent (𝓡 4) ∞
      (fun v : TangentBundle (𝓡 4) (Complement G) => v.proj) := contMDiff_proj _
  have hbase : ContMDiff (𝓡 4).tangent (𝓡 4) ∞
      (fun v : TangentBundle (𝓡 4) (Complement G) => v.proj.val) :=
    (contMDiff_subtype_val (I := 𝓡 4) (U := G.complementOpen) (n := ∞)).comp hproj
  have hρ := actualBoundaryUniformNormalRadius_properties G E nu ell B hB
  have hhalf : actualBoundaryUniformNormalRadius G E nu ell B hB / 2 ≤
      actualUniformNormalRadius G := by linarith [hρ.1, hρ.2.2.2]
  intro q
  by_cases hq : q.proj.val ∈ actualNormalClosedDiskImage G
      (actualBoundaryUniformNormalRadius G E nu ell B hB / 2)
  · have htarget := actualClosedDiskImage_subset_target G _ hhalf hq
    have hrad := (actualAmbientNormalRadius_contMDiffAt_off_surface G q.proj.val
      htarget q.proj.property).comp q (hbase q)
    have hcut := (actualBoundaryAngularCutoff_properties G E nu ell B hB).1
    have hscalar := hcut.contDiffAt.contMDiffAt.comp q hrad
    have h := hscalar.mul ((actualSectionCutoffAngularForm_contMDiff G E) q)
    have hfun :
        (fun v : TangentBundle (𝓡 4) (Complement G) =>
          actualBoundaryCutoffAngularForm G E nu ell B hB v.proj v.2) =
        (fun v : TangentBundle (𝓡 4) (Complement G) =>
          actualBoundaryAngularCutoff G E nu ell B hB (actualAmbientNormalRadius G v.proj.val) *
            actualSectionCutoffAngularForm G E v.proj v.2) := by
      funext v
      exact actualBoundaryCutoffAngularForm_apply G E nu ell B hB v.proj v.2
    rw [hfun]
    exact h
  · have hclosed := actualNormalClosedDiskImage_isClosed G _ hhalf
    have hnear := hbase.continuous.continuousAt.eventually (hclosed.isOpen_compl.mem_nhds hq)
    apply (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [hnear] with v hv
    exact congrArg (fun A : TangentSpace (𝓡 4) v.proj →L[ℝ] ℝ => A v.2)
      (actualBoundaryCutoffAngularForm_zero_off_closedDisk G E nu ell B hB v.proj hv)

theorem actualBoundaryCutoffAngularForm_coefficients_contDiffOn :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ (q : Complement G) (i : Fin 4),
      ContDiffOn ℝ ∞
        (fun x : Model 4 =>
          actualBoundaryCutoffAngularForm G E nu ell B hB ((extChartAt (𝓡 4) q).symm x)
            (chartFrame q x i)) (extChartAt (𝓡 4) q).target := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro q i
  exact ((actualBoundaryCutoffAngularForm_contMDiff G E nu ell B hB).comp_contMDiffOn
    (BoundaryConeMetric.chartPushVector_contMDiffOn q
      (EuclideanSpace.basisFun (Fin 4) ℝ i))).contDiffOn

theorem actualBoundaryCutoffAngularForm_finalChart (s : Surface d) (z : Model 4)
    (hz : z ∈ (actualFinalNormalChart G s).chart.source)
    (hn : ¬ (z 2 = 0 ∧ z 3 = 0)) (v : Model 4) :
    actualBoundaryCutoffAngularForm G E nu ell B hB
      (normalChartPoint G (actualFinalNormalChart G s) z hz hn)
      (normalChartVector G (actualFinalNormalChart G s) z hz hn v) =
      actualBoundaryAngularCutoff G E nu ell B hB (normalRadius z) *
        (angularCoefficient z v +
          actualRelativeConnectionWholeModel G s (baseCoordinates z) (baseCoordinates v)) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  let C := actualFinalNormalChart G s
  let q := normalChartPoint G C z hz hn
  have hq : q.val ∈ C.chart.target := C.chart.map_source hz
  have hp := actualFinalNormalChart_target_subset_preferred G s hq
  have hrad : actualAmbientNormalRadius G q.val = normalRadius z := by
    have h := actualPreferredChart_ambientRadius G s q.val hp
    change actualAmbientNormalRadius G (C.chart z) =
      normalRadius (C.chart.symm (C.chart z)) at h
    rw [C.chart.left_inv hz] at h
    exact h
  rw [actualBoundaryCutoffAngularForm_apply,
    actualSectionCutoffAngularForm_finalChart G E s z hz hn v, hrad, ← mul_assoc,
    actualBoundaryAngularCutoff_mul_section G E nu ell B hB (normalRadius z)
      (Real.sqrt_nonneg _)]

def actualBoundaryCutoffAngularAmbientSupport : Set (Ambient d) := by
  letI := G.ambientCharts
  exact (Subtype.val : Complement G → Ambient d) ''
    {q | actualBoundaryCutoffAngularForm G E nu ell B hB q ≠ 0}

theorem actualBoundaryCutoffAngularAmbientSupport_closure :
    closure (actualBoundaryCutoffAngularAmbientSupport G E nu ell B hB) ⊆
      actualNormalClosedDiskImage G (actualBoundaryUniformNormalRadius G E nu ell B hB / 2) ∧
    closure (actualBoundaryCutoffAngularAmbientSupport G E nu ell B hB) ⊆
      ((actualBoundaryNormalReduction G E nu ell B hB).neighborhood : Set (Ambient d)) := by
  letI := G.ambientCharts
  have hρ := actualBoundaryUniformNormalRadius_properties G E nu ell B hB
  have hclosed := actualNormalClosedDiskImage_isClosed G
    (actualBoundaryUniformNormalRadius G E nu ell B hB / 2) (by linarith [hρ.1, hρ.2.2.2])
  have hsupp : actualBoundaryCutoffAngularAmbientSupport G E nu ell B hB ⊆
      actualNormalClosedDiskImage G (actualBoundaryUniformNormalRadius G E nu ell B hB / 2) := by
    rintro x ⟨q, hq, rfl⟩
    exact (actualNormalOpenDiskImage_subset_closedImage G _)
      (actualBoundaryCutoffAngularForm_nonzero_mem G E nu ell B hB q hq)
  have hc := closure_minimal hsupp hclosed
  exact ⟨hc, hc.trans (actualBoundaryClosedHalfDisk_subset_neighborhood G E nu ell B hB)⟩

/-- The original all-chart angular contract for the explicit new B-dependent
choice; no boundary longitude term is discarded or substituted here. -/
theorem actualBoundaryAngularModelCondition (hnu : 0 < nu) :
    ASDReference.AngularModelCondition E (actualInnerConeMetricData G nu hnu)
      (actualBoundaryNormalReduction G E nu ell B hB)
      (actualBoundaryAngularCutoff G E nu ell B hB)
      (actualBoundaryCutoffAngularForm G E nu ell B hB) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  have hcut := actualBoundaryAngularCutoff_properties G E nu ell B hB
  have hρ := actualBoundaryUniformNormalRadius_properties G E nu ell B hB
  refine ⟨?_, hcut.1, ?_, ?_, ?_, ?_⟩
  · exact subset_closure.trans
      (actualBoundaryNormalNeighborhood_closure_properties G E nu ell B hB).2
  · exact ⟨actualBoundaryUniformNormalRadius G E nu ell B hB / 4,
      div_pos hρ.1 (by norm_num), hcut.2.1⟩
  · exact ⟨actualBoundaryUniformNormalRadius G E nu ell B hB / 2,
      half_pos hρ.1, hcut.2.2⟩
  · intro q hq
    exact actualBoundaryCutoffAngularForm_zero_off_closedDisk G E nu ell B hB q
      (fun h => hq (actualBoundaryClosedHalfDisk_subset_neighborhood G E nu ell B hB h))
  · intro s z hz hn v
    exact actualBoundaryCutoffAngularForm_finalChart G E nu ell B hB s z hz hn v

/-- Scalar formula on the FULL original tube radius and every original
EndTime, including zero, independent of the new support radius. -/
theorem actualBoundaryCutoffAngularForm_originalEnd_scalar (side : Bool) (c : Circle)
    (t : EndTime) (v : N2) (hv : ‖v‖ < tubeRadius (endKnot (K := K) side))
    (q : Complement G)
    (hq : q.val = originalEndWithZero d side (tubeMap (endKnot (K := K) side) (c, v), t)) :
    letI := G.ambientCharts
    actualBoundaryCutoffAngularForm G E nu ell B hB q =
      actualBoundaryAngularCutoff G E nu ell B hB ‖v‖ • actualSectionCutoffAngularForm G E q := by
  letI := G.ambientCharts
  change actualBoundaryAngularCutoff G E nu ell B hB (actualAmbientNormalRadius G q.val) •
    actualSectionCutoffAngularForm G E q = _
  have hrad : actualAmbientNormalRadius G q.val = ‖v‖ :=
    (congrArg (actualAmbientNormalRadius G) hq).trans
      (actualAmbientNormalRadius_originalEnd G side c t v hv)
  exact congrArg (fun r : ℝ => actualBoundaryAngularCutoff G E nu ell B hB r •
    actualSectionCutoffAngularForm G E q) hrad

end Construction

end KnotHolonomy.ContractRevision20261026.NativeActualBoundaryRelativeReduction
end

end

