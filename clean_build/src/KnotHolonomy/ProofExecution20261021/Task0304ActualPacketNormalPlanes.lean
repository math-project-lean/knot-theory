import KnotHolonomy.ProofExecution20261021.Task0304ActualSameCirclePatchLog
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Tactic

/-!
SOURCE ONLY: this new draft has not been executed in Lean.

The actual tangent plane is the range of the actual manifold differential,
transported only in its vector-space TARGET by NormedSpace.fromTangentSpace.
Its E4 orthogonal complement and canonical starProjection are then actual data.
No global identification of all source tangent spaces with one Plane is used to
claim continuity of a centre-varying manifold differential.

The fixed-chart theorem instead uses i composed with ONE fixed d.symm and proves
its ordinary fderiv family is operator-continuous, injective and has exactly the
actual tangent range. The normal projector is identified with the projector onto
the orthogonal of that fixed-chart range. The private M321 Gram construction is
consumed on that chart target and yields actual operator-continuous normal
projectors. Local chart inversion then yields the global operator field. All of
these are source proof scripts only, with no native elaboration yet.

The original-packet wrapper invokes M309 exactly once, retaining its SAME chosen
cSigma/hM, SAME actual mu and SAME actual F together with the normal-plane facts.
It deliberately does not repeat M309's complete local-log output. No continuity
of the arbitrary pointwise family A, normal orientation, global frame, circle
action, tubular model, exact polar identity, W or Gauss conclusion is asserted.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
universe u

open Set Function
open scoped Manifold ContDiff Topology InnerProductSpace
open KnotHolonomy.Unknotting

namespace KnotHolonomy.ProofExecution20261021.Task0304ActualPacketNormalPlanes

open KnotHolonomy.Geometry SurfaceLocalGeometry
open KnotHolonomy.Handoff20261011.ClassicalGenusComparison
open KnotHolonomy.Handoff20261011.TargetConvention
open KnotHolonomy.Handoff20261011.IntegralSingularLoopClass
open Task0304BallSafeDependentPacket Task0304ActualSameCirclePatchLog
open KnotHolonomy.Unknotting.SphereChart

-- Private M321 fragment, preserved literally inside this actual consumer.
private def firstColumn (A : Plane →L[ℝ] E4) : E4 := A normalVector

private def gramResidual (A : Plane →L[ℝ] E4) : E4 :=
  A tangentVector -
    (⟪firstColumn A, A tangentVector⟫_ℝ / ⟪firstColumn A, firstColumn A⟫_ℝ) • firstColumn A

private def lineProjector (v : E4) : E4 →L[ℝ] E4 :=
  (⟪v,v⟫_ℝ)⁻¹ • InnerProductSpace.rankOne ℝ v v

private def tangentFormula (A : Plane →L[ℝ] E4) : E4 →L[ℝ] E4 :=
  lineProjector (firstColumn A) + lineProjector (gramResidual A)

-- These are literally Mathlib starProjections, with completeness obtained from
-- the ACTUAL finite-dimensional range. No projection is supplied as input.
private def actualTangentProjection (A : Plane →L[ℝ] E4) : E4 →L[ℝ] E4 := by
  letI : CompleteSpace A.toLinearMap.range := FiniteDimensional.complete ℝ A.toLinearMap.range
  exact A.toLinearMap.range.starProjection

private def actualNormalProjection (A : Plane →L[ℝ] E4) : E4 →L[ℝ] E4 := by
  letI : CompleteSpace A.toLinearMap.range := FiniteDimensional.complete ℝ A.toLinearMap.range
  exact (A.toLinearMap.range)ᗮ.starProjection

private theorem lineProjector_apply (v y : E4) :
    lineProjector v y = (⟪v,y⟫_ℝ / ⟪v,v⟫_ℝ) • v := by
  change (⟪v,v⟫_ℝ)⁻¹ • (⟪v,y⟫_ℝ • v) = (⟪v,y⟫_ℝ / ⟪v,v⟫_ℝ) • v
  simp only [smul_smul, div_eq_mul_inv, mul_comm]

private theorem firstColumn_ne_zero (A : Plane →L[ℝ] E4) (hA : Injective A) :
    firstColumn A ≠ 0 := by
  intro hzero
  have h : normalVector = (0 : Plane) := hA (by simpa only [firstColumn, map_zero] using hzero)
  have hbad : (1 : ℝ) = 0 := by
    simpa using congrArg (fun z : Plane => z 0) h
  exact one_ne_zero hbad

private theorem gramResidual_ne_zero (A : Plane →L[ℝ] E4) (hA : Injective A) :
    gramResidual A ≠ 0 := by
  intro hz
  let c : ℝ := ⟪firstColumn A, A tangentVector⟫_ℝ / ⟪firstColumn A, firstColumn A⟫_ℝ
  have hmap : A (tangentVector - c • normalVector) = A 0 := by
    simpa only [gramResidual, firstColumn, c, map_sub, map_smul, map_zero] using hz
  have h := hA hmap
  have hbad : (1 : ℝ) = 0 := by
    simpa using congrArg (fun z : Plane => z 1) h
  exact one_ne_zero hbad

private theorem gramResidual_orthogonal (A : Plane →L[ℝ] E4) (hA : Injective A) :
    ⟪firstColumn A, gramResidual A⟫_ℝ = 0 := by
  have hden : ⟪firstColumn A,firstColumn A⟫_ℝ ≠ 0 :=
    inner_self_ne_zero.mpr (firstColumn_ne_zero A hA)
  dsimp only [gramResidual]
  rw [inner_sub_right, real_inner_smul_right]
  field_simp [hden] <;> ring

private theorem tangentFormula_apply (A : Plane →L[ℝ] E4) (y : E4) :
    tangentFormula A y =
      (⟪firstColumn A,y⟫_ℝ / ⟪firstColumn A,firstColumn A⟫_ℝ) • firstColumn A +
      (⟪gramResidual A,y⟫_ℝ / ⟪gramResidual A,gramResidual A⟫_ℝ) • gramResidual A := by
  simp only [tangentFormula, ContinuousLinearMap.add_apply, lineProjector_apply]

private theorem tangentFormula_eq_actual (A : Plane →L[ℝ] E4) (hA : Injective A) :
    tangentFormula A = actualTangentProjection A := by
  let R : Submodule ℝ E4 := A.toLinearMap.range
  letI : CompleteSpace R := FiniteDimensional.complete ℝ R
  let u : E4 := firstColumn A
  let v : E4 := A tangentVector
  let r : E4 := gramResidual A
  let c : ℝ := ⟪u,v⟫_ℝ / ⟪u,u⟫_ℝ
  have hu : u ∈ R := ⟨normalVector,rfl⟩
  have hv : v ∈ R := ⟨tangentVector,rfl⟩
  have hr : r ∈ R := R.sub_mem hv (R.smul_mem c hu)
  have huu : ⟪u,u⟫_ℝ ≠ 0 := inner_self_ne_zero.mpr (firstColumn_ne_zero A hA)
  have hrr : ⟪r,r⟫_ℝ ≠ 0 := inner_self_ne_zero.mpr (gramResidual_ne_zero A hA)
  have hur : ⟪u,r⟫_ℝ = 0 := gramResidual_orthogonal A hA
  have hru : ⟪r,u⟫_ℝ = 0 := (real_inner_comm u r).trans hur
  have hvsplit : v = r + c • u := by
    dsimp only [r, gramResidual, c, u, v]
    exact (sub_add_cancel _ _).symm
  apply ContinuousLinearMap.ext
  intro y
  change tangentFormula A y = R.starProjection y
  have hformula : tangentFormula A y =
      (⟪u,y⟫_ℝ / ⟪u,u⟫_ℝ) • u + (⟪r,y⟫_ℝ / ⟪r,r⟫_ℝ) • r :=
    tangentFormula_apply A y
  have hmem : tangentFormula A y ∈ R := by
    rw [hformula]
    exact R.add_mem (R.smul_mem _ hu) (R.smul_mem _ hr)
  have hresu : ⟪y - tangentFormula A y,u⟫_ℝ = 0 := by
    rw [hformula]
    simp only [inner_sub_left, inner_add_left, real_inner_smul_left, hru,
      mul_zero, add_zero, real_inner_comm u y]
    field_simp [huu] <;> ring
  have hresr : ⟪y - tangentFormula A y,r⟫_ℝ = 0 := by
    rw [hformula]
    simp only [inner_sub_left, inner_add_left, real_inner_smul_left, hur,
      mul_zero, zero_add, real_inner_comm r y]
    field_simp [hrr] <;> ring
  have hresv : ⟪y - tangentFormula A y,v⟫_ℝ = 0 := by
    rw [hvsplit, inner_add_right, real_inner_smul_right, hresu, hresr]
    ring
  apply Eq.symm
  apply R.eq_starProjection_of_mem_of_inner_eq_zero hmem
  intro w hw
  rcases hw with ⟨z,rfl⟩
  change ⟪y - tangentFormula A y, A z⟫_ℝ = 0
  have hcoords : A z = z 0 • u + z 1 • v := by
    simpa only [map_add, map_smul, u, v, firstColumn] using
      congrArg A (vector_eq_coordinates z)
  rw [hcoords, inner_add_right, real_inner_smul_right, real_inner_smul_right, hresu, hresv]
  ring

private theorem actualNormalProjection_eq_formula (A : Plane →L[ℝ] E4) (hA : Injective A) :
    actualNormalProjection A = ContinuousLinearMap.id ℝ E4 - tangentFormula A := by
  let R : Submodule ℝ E4 := A.toLinearMap.range
  letI : CompleteSpace R := FiniteDimensional.complete ℝ R
  change Rᗮ.starProjection = ContinuousLinearMap.id ℝ E4 - tangentFormula A
  rw [Submodule.starProjection_orthogonal]
  change ContinuousLinearMap.id ℝ E4 - actualTangentProjection A =
    ContinuousLinearMap.id ℝ E4 - tangentFormula A
  rw [tangentFormula_eq_actual A hA]

private theorem actualNormalProjection_apply_formula
    (A : Plane →L[ℝ] E4) (hA : Injective A) (y : E4) :
    actualNormalProjection A y = y -
      ((⟪firstColumn A,y⟫_ℝ / ⟪firstColumn A,firstColumn A⟫_ℝ) • firstColumn A +
       (⟪gramResidual A,y⟫_ℝ / ⟪gramResidual A,gramResidual A⟫_ℝ) • gramResidual A) := by
  rw [actualNormalProjection_eq_formula A hA]
  simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.id_apply, tangentFormula_apply]

private theorem continuous_lineProjector
    {X : Type u} [TopologicalSpace X] (v : X → E4)
    (hv : Continuous v) (hvn : ∀ x, v x ≠ 0) :
    Continuous (fun x => lineProjector (v x)) := by
  have hden : ∀ x, ⟪v x,v x⟫_ℝ ≠ 0 := fun x => inner_self_ne_zero.mpr (hvn x)
  have hinv : Continuous (fun x => (⟪v x,v x⟫_ℝ)⁻¹) :=
    (hv.inner hv).inv₀ hden
  have hrank : Continuous (fun x => InnerProductSpace.rankOne ℝ (v x) (v x)) :=
    ((InnerProductSpace.rankOne ℝ).continuous.comp hv).clm_apply hv
  exact hinv.smul hrank

private theorem continuous_tangentFormula
    {X : Type u} [TopologicalSpace X] (L : X → Plane →L[ℝ] E4)
    (hL : Continuous L) (hInj : ∀ x, Injective (L x)) :
    Continuous (fun x => tangentFormula (L x)) := by
  have hu : Continuous (fun x => firstColumn (L x)) :=
    hL.clm_apply continuous_const
  have hv : Continuous (fun x => L x tangentVector) :=
    hL.clm_apply continuous_const
  have hden : ∀ x, ⟪firstColumn (L x),firstColumn (L x)⟫_ℝ ≠ 0 :=
    fun x => inner_self_ne_zero.mpr (firstColumn_ne_zero (L x) (hInj x))
  have hcoef : Continuous (fun x =>
      ⟪firstColumn (L x),L x tangentVector⟫_ℝ /
        ⟪firstColumn (L x),firstColumn (L x)⟫_ℝ) :=
    (hu.inner hv).div (hu.inner hu) hden
  have hr : Continuous (fun x => gramResidual (L x)) := hv.sub (hcoef.smul hu)
  exact (continuous_lineProjector _ hu (fun x => firstColumn_ne_zero (L x) (hInj x))).add
    (continuous_lineProjector _ hr (fun x => gramResidual_ne_zero (L x) (hInj x)))

/-- The topology on E4 ->L E4 is the actual operator-norm topology. This does
not infer continuous L from a chart-varying manifold derivative. -/
private theorem fixed_chart_normal_projector_continuous
    {X : Type u} [TopologicalSpace X] (L : X → Plane →L[ℝ] E4)
    (hL : Continuous L) (hInj : ∀ x, Injective (L x)) :
    Continuous (fun x => actualNormalProjection (L x)) := by
  have hformula : Continuous (fun x => ContinuousLinearMap.id ℝ E4 - tangentFormula (L x)) :=
    continuous_const.sub (continuous_tangentFormula L hL hInj)
  exact hformula.congr (fun x => (actualNormalProjection_eq_formula (L x) (hInj x)).symm)

-- Fully literal consumer form: actual range-orthogonal starProjection, not an
-- abstract supplied projector or a pointwise-continuous family of functions.
private theorem fixed_chart_actual_starProjection_continuous
    {X : Type u} [TopologicalSpace X] (L : X → Plane →L[ℝ] E4)
    (hL : Continuous L) (hInj : ∀ x, Injective (L x)) :
    Continuous (fun x => (by
      letI : CompleteSpace (L x).toLinearMap.range :=
        FiniteDimensional.complete ℝ (L x).toLinearMap.range
      exact ((L x).toLinearMap.range)ᗮ.starProjection : E4 →L[ℝ] E4)) := by
  change Continuous (fun x => actualNormalProjection (L x))
  exact fixed_chart_normal_projector_continuous L hL hInj


/-- Actual mfderiv with its canonical vector-space target identification. -/
def ambientDifferential (X : Type u) [TopologicalSpace X] [ChartedSpace Plane X]
    (i : X → SphereChart.E4) (p : X) :
    TangentSpace (𝓡 2) p →L[ℝ] SphereChart.E4 :=
  (NormedSpace.fromTangentSpace (𝕜 := ℝ) (i p)).toContinuousLinearMap.comp
    (mfderiv (𝓡 2) 𝓘(ℝ,SphereChart.E4) i p)

/-- The range of the actual differential, not an independently supplied plane. -/
def tangentPlane (X : Type u) [TopologicalSpace X] [ChartedSpace Plane X]
    (i : X → SphereChart.E4) (p : X) : Submodule ℝ SphereChart.E4 :=
  (ambientDifferential X i p).range

/-- The actual ambient-E4 normal plane. It is not the normal inside a sphere tangent. -/
def normalPlane (X : Type u) [TopologicalSpace X] [ChartedSpace Plane X]
    (i : X → SphereChart.E4) (p : X) : Submodule ℝ SphereChart.E4 :=
  (tangentPlane X i p)ᗮ

/-- Canonical orthogonal tangent projection in the fixed actual ambient E4. -/
def tangentProjector (X : Type u) [TopologicalSpace X] [ChartedSpace Plane X]
    (i : X → SphereChart.E4) (p : X) : SphereChart.E4 →L[ℝ] SphereChart.E4 :=
  (tangentPlane X i p).starProjection

/-- Canonical orthogonal normal projection in the fixed actual ambient E4. -/
def normalProjector (X : Type u) [TopologicalSpace X] [ChartedSpace Plane X]
    (i : X → SphereChart.E4) (p : X) : SphereChart.E4 →L[ℝ] SphereChart.E4 :=
  (normalPlane X i p).starProjection

private theorem ambientDifferential_injective
    (X : Type u) [TopologicalSpace X] [ChartedSpace Plane X]
    (i : X → SphereChart.E4) (p : X)
    (hiImm : Injective (mfderiv (𝓡 2) 𝓘(ℝ,SphereChart.E4) i p)) :
    Injective (ambientDifferential X i p) :=
  (NormedSpace.fromTangentSpace (𝕜 := ℝ) (i p)).injective.comp hiImm

/-- Rank is computed from the actual injective differential of this chosen structure. -/
theorem tangentPlane_finrank :
    ∀ (X : Type u) [TopologicalSpace X] [ChartedSpace Plane X]
      (i : X → SphereChart.E4) (p : X)
      (hiImm : Injective (mfderiv (𝓡 2) 𝓘(ℝ,SphereChart.E4) i p)),
      Module.finrank ℝ (tangentPlane X i p) = 2 := by
  intro X _ _ i p hiImm
  calc
    Module.finrank ℝ (tangentPlane X i p) =
        Module.finrank ℝ (TangentSpace (𝓡 2) p) :=
      LinearMap.finrank_range_of_inj
        (f := (ambientDifferential X i p).toLinearMap)
        (ambientDifferential_injective X i p hiImm)
    _ = Module.finrank ℝ Plane :=
      (tangentSpaceCastModel (𝓡 2) p).toLinearEquiv.finrank_eq
    _ = 2 := by simp only [Plane, finrank_euclideanSpace_fin]

/-- Genuine codimension two in ambient E4, with no normal-rank provider. -/
theorem normalPlane_finrank :
    ∀ (X : Type u) [TopologicalSpace X] [ChartedSpace Plane X]
      (i : X → SphereChart.E4) (p : X)
      (hiImm : Injective (mfderiv (𝓡 2) 𝓘(ℝ,SphereChart.E4) i p)),
      Module.finrank ℝ (normalPlane X i p) = 2 := by
  intro X _ _ i p hiImm
  change Module.finrank ℝ (tangentPlane X i p)ᗮ = 2
  apply Submodule.finrank_add_finrank_orthogonal' (K := tangentPlane X i p) (n := 2)
  rw [tangentPlane_finrank X i p hiImm]
  norm_num [SphereChart.E4]

/-- Finite-dimensional Euclidean orthogonal complementation supplies the direct sum. -/
theorem tangent_normal_isCompl :
    ∀ (X : Type u) [TopologicalSpace X] [ChartedSpace Plane X]
      (i : X → SphereChart.E4) (p : X),
      IsCompl (tangentPlane X i p) (normalPlane X i p) := by
  intro X _ _ i p
  exact (tangentPlane X i p).isCompl_orthogonal

/-- Both displayed projectors have their actual designated ranges. -/
theorem projector_ranges :
    ∀ (X : Type u) [TopologicalSpace X] [ChartedSpace Plane X]
      (i : X → SphereChart.E4) (p : X),
      (tangentProjector X i p).range = tangentPlane X i p ∧
        (normalProjector X i p).range = normalPlane X i p := by
  intro X _ _ i p
  exact ⟨Submodule.range_starProjection (tangentPlane X i p),
    Submodule.range_starProjection (normalPlane X i p)⟩

/-- An exact operator formula, not a base-continuity assertion. -/
theorem normalProjector_eq_id_sub :
    ∀ (X : Type u) [TopologicalSpace X] [ChartedSpace Plane X]
      (i : X → SphereChart.E4) (p : X),
      normalProjector X i p = ContinuousLinearMap.id ℝ SphereChart.E4 -
        tangentProjector X i p := by
  intro X _ _ i p
  exact Submodule.starProjection_orthogonal (tangentPlane X i p)

/-- Every actual ambient vector has its canonical tangent-plus-normal decomposition. -/
theorem tangent_normal_decomposition :
    ∀ (X : Type u) [TopologicalSpace X] [ChartedSpace Plane X]
      (i : X → SphereChart.E4) (p : X) (v : SphereChart.E4),
      tangentProjector X i p v + normalProjector X i p v = v := by
  intro X _ _ i p v
  exact Submodule.starProjection_add_starProjection_orthogonal
    (K := tangentPlane X i p) v

/-- Continuity in the VECTOR variable at a fixed fibre, not in the centre p. -/
theorem normalProjector_fixed_fibre_continuous :
    ∀ (X : Type u) [TopologicalSpace X] [ChartedSpace Plane X]
      (i : X → SphereChart.E4) (p : X),
      Continuous (normalProjector X i p) := by
  intro X _ _ i p
  exact (normalProjector X i p).continuous

/-- A fixed maximal chart gives an actual operator-continuous injective derivative
family. Its range is the actual tangent plane, independently of chartAt switches. -/
theorem fixedChart_derivative_family :
    ∀ (X : Type u) [TopologicalSpace X] [ChartedSpace Plane X]
      [IsManifold (𝓡 2) ∞ X]
      (i : X → SphereChart.E4)
      (hiSmooth : ContMDiff (𝓡 2) 𝓘(ℝ,SphereChart.E4) ∞ i)
      (hiImm : ∀ p : X, Injective (mfderiv (𝓡 2) 𝓘(ℝ,SphereChart.E4) i p))
      (d : OpenPartialHomeomorph X Plane)
      (hd : d ∈ IsManifold.maximalAtlas (𝓡 2) ∞ X),
      ContinuousOn (fun y : Plane => fderiv ℝ (fun z : Plane => i (d.symm z)) y)
        d.target ∧
      ∀ y ∈ d.target,
        Injective (fderiv ℝ (fun z : Plane => i (d.symm z)) y) ∧
        (fderiv ℝ (fun z : Plane => i (d.symm z)) y).range =
          tangentPlane X i (d.symm y) := by
  intro X _ _ _ i hiSmooth hiImm d hd
  have he : d.MDifferentiable (𝓡 2) (𝓡 2) := by
    constructor
    · intro x hx
      exact ((contMDiffAt_of_mem_maximalAtlas hd hx).mdifferentiableAt
        (by simp)).mdifferentiableWithinAt
    · intro x hx
      exact ((contMDiffAt_symm_of_mem_maximalAtlas hd hx).mdifferentiableAt
        (by simp)).mdifferentiableWithinAt
  have hSmooth : ∀ y ∈ d.target,
      ContDiffAt ℝ ∞ (fun z : Plane => i (d.symm z)) y := by
    intro y hy
    have hs : ContMDiffAt (𝓡 2) (𝓡 2) ∞ d.symm y :=
      contMDiffAt_symm_of_mem_maximalAtlas hd hy
    exact (hiSmooth.contMDiffAt.comp y hs).contDiffAt
  have hOn : ContDiffOn ℝ ∞ (fun z : Plane => i (d.symm z)) d.target :=
    fun y hy => (hSmooth y hy).contDiffWithinAt
  refine ⟨hOn.continuousOn_fderiv_of_isOpen d.open_target (by simp), ?_⟩
  intro y hy
  have hdi : MDifferentiableAt (𝓡 2) 𝓘(ℝ,SphereChart.E4) i (d.symm y) :=
    hiSmooth.contMDiffAt.mdifferentiableAt (by simp)
  have hdd : MDifferentiableAt (𝓡 2) (𝓡 2) d.symm y :=
    he.mdifferentiableAt_symm hy
  have hMF : Injective
      (mfderiv (𝓡 2) 𝓘(ℝ,SphereChart.E4) (i ∘ d.symm) y) := by
    rw [mfderiv_comp y hdi hdd]
    exact (hiImm (d.symm y)).comp (he.symm.mfderiv_injective hy)
  have hInj : Injective (fderiv ℝ (fun z : Plane => i (d.symm z)) y) := by
    rw [mfderiv_eq_fderiv] at hMF
    intro a b hab
    apply (NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm.injective
    apply hMF
    simpa only [ContinuousLinearMap.comp_apply, Function.comp_def,
      ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply] using
        congrArg (NormedSpace.fromTangentSpace (𝕜 := ℝ) ((i ∘ d.symm) y)).symm hab
  refine ⟨hInj, ?_⟩
  have hchain :
      (fderiv ℝ (fun z : Plane => i (d.symm z)) y).comp
          (NormedSpace.fromTangentSpace (𝕜 := ℝ) y).toContinuousLinearMap =
        (ambientDifferential X i (d.symm y)).comp
          (mfderiv (𝓡 2) (𝓡 2) d.symm y) := by
    have h := mvfderiv_comp y hdi hdd
    rw [mvfderiv_eq_fderiv] at h
    exact h
  change (fderiv ℝ (fun z : Plane => i (d.symm z)) y).range =
    (ambientDifferential X i (d.symm y)).range
  ext z
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨(mfderiv (𝓡 2) (𝓡 2) d.symm y)
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm a), ?_⟩
    have hv := congrArg (fun B => B ((NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm a))
      hchain
    have hh : fderiv ℝ (fun z : Plane => i (d.symm z)) y a =
        ambientDifferential X i (d.symm y)
          ((mfderiv (𝓡 2) (𝓡 2) d.symm y)
            ((NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm a)) := by
      simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
        ContinuousLinearEquiv.apply_symm_apply] using hv
    exact hh.symm.trans ha
  · rintro ⟨t, ht⟩
    obtain ⟨b, hb⟩ := he.symm.mfderiv_surjective hy t
    refine ⟨NormedSpace.fromTangentSpace (𝕜 := ℝ) y b, ?_⟩
    have hv := congrArg (fun B => B b) hchain
    have hh : fderiv ℝ (fun z : Plane => i (d.symm z)) y
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) y b) =
        ambientDifferential X i (d.symm y) t := by
      simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, hb]
        using hv
    exact hh.trans ht

/-- The actual normal projector is identified with the fixed-chart family range.
The following private Gram consumption uses precisely this range equality. -/
theorem fixedChart_normalProjector_eq :
    ∀ (X : Type u) [TopologicalSpace X] [ChartedSpace Plane X]
      [IsManifold (𝓡 2) ∞ X]
      (i : X → SphereChart.E4)
      (hiSmooth : ContMDiff (𝓡 2) 𝓘(ℝ,SphereChart.E4) ∞ i)
      (hiImm : ∀ p : X, Injective (mfderiv (𝓡 2) 𝓘(ℝ,SphereChart.E4) i p))
      (d : OpenPartialHomeomorph X Plane)
      (hd : d ∈ IsManifold.maximalAtlas (𝓡 2) ∞ X)
      (y : Plane) (hy : y ∈ d.target),
      normalProjector X i (d.symm y) =
        ((fderiv ℝ (fun z : Plane => i (d.symm z)) y).range)ᗮ.starProjection := by
  intro X _ _ _ i hiSmooth hiImm d hd y hy
  have hRange := ((fixedChart_derivative_family X i hiSmooth hiImm d hd).2 y hy).2
  change (tangentPlane X i (d.symm y))ᗮ.starProjection = _
  rw [← hRange]

/-- Actual operator-norm continuity in one fixed maximal chart. The operator
family is supplied by fixedChart_derivative_family, not by an assumed projector. -/
theorem fixedChart_normalProjector_continuousOn :
    ∀ (X : Type u) [TopologicalSpace X] [ChartedSpace Plane X]
      [IsManifold (𝓡 2) ∞ X]
      (i : X → SphereChart.E4)
      (hiSmooth : ContMDiff (𝓡 2) 𝓘(ℝ,SphereChart.E4) ∞ i)
      (hiImm : ∀ p : X, Injective (mfderiv (𝓡 2) 𝓘(ℝ,SphereChart.E4) i p))
      (d : OpenPartialHomeomorph X Plane)
      (hd : d ∈ IsManifold.maximalAtlas (𝓡 2) ∞ X),
      ContinuousOn (fun y : Plane => normalProjector X i (d.symm y)) d.target := by
  intro X _ _ _ i hiSmooth hiImm d hd
  have hData := fixedChart_derivative_family X i hiSmooth hiImm d hd
  let L : ↥d.target → Plane →L[ℝ] SphereChart.E4 :=
    fun y => fderiv ℝ (fun z : Plane => i (d.symm z)) y.val
  have hL : Continuous L := hData.1.domRestrict
  have hInj : ∀ y : ↥d.target, Injective (L y) :=
    fun y => (hData.2 y.val y.property).1
  have hRaw := fixed_chart_actual_starProjection_continuous L hL hInj
  have hActual : Continuous
      (fun y : ↥d.target => normalProjector X i (d.symm y.val)) := by
    apply hRaw.congr
    intro y
    change ((fderiv ℝ (fun z : Plane => i (d.symm z)) y.val).range)ᗮ.starProjection =
      normalProjector X i (d.symm y.val)
    exact (fixedChart_normalProjector_eq X i hiSmooth hiImm d hd y.val y.property).symm
  exact continuousOn_iff_continuous_domRestrict.mpr hActual

/-- The actual ambient normal-projector field is globally operator-continuous.
This is proved through fixed charts and their local inverses; no global
Plane-valued identification of the varying tangent derivative is a premise. -/
theorem normalProjector_continuous :
    ∀ (X : Type u) [TopologicalSpace X] [ChartedSpace Plane X]
      [IsManifold (𝓡 2) ∞ X]
      (i : X → SphereChart.E4)
      (hiSmooth : ContMDiff (𝓡 2) 𝓘(ℝ,SphereChart.E4) ∞ i)
      (hiImm : ∀ p : X, Injective (mfderiv (𝓡 2) 𝓘(ℝ,SphereChart.E4) i p)),
      Continuous (fun p : X => normalProjector X i p) := by
  intro X _ _ _ i hiSmooth hiImm
  refine continuous_iff_continuousAt.mpr ?_
  intro p
  let d : OpenPartialHomeomorph X Plane := chartAt Plane p
  have hp : p ∈ d.source := mem_chart_source Plane p
  have hd : d ∈ IsManifold.maximalAtlas (𝓡 2) ∞ X :=
    IsManifold.chart_mem_maximalAtlas (I := 𝓡 2) (n := ∞) p
  have hfixedAt :
      ContinuousAt (fun y : Plane => normalProjector X i (d.symm y)) (d p) :=
    (fixedChart_normalProjector_continuousOn X i hiSmooth hiImm d hd).continuousAt
      (d.open_target.mem_nhds (d.map_source hp))
  have hcomp :
      ContinuousAt (fun q : X => normalProjector X i (d.symm (d q))) p :=
    hfixedAt.comp' (d.continuousAt hp)
  apply hcomp.congr
  filter_upwards [d.open_source.mem_nhds hp] with q hq
  exact congrArg (normalProjector X i) (d.left_inv hq)

/-- ONE M309 invocation supplies the SAME cSigma/hM/mu/F and actual normal facts.
The retained period statement refers to that very F; no desired F is an input. -/
theorem ball_safe_packet_actual_same_circle_normal_planes :
    ∀ (e : (Plane × Plane) ≃L[ℝ] SphereChart.E4)
      (c : Plane ≃L[ℝ] ℂ)
      (m : ℕ) (hm : 0 < m) (h2 : 2 ≤ m)
      (w : ClassicalSliceWitness.{u} (targetKnot m))
      (P : BallSafeChosenPacket m hm h2 w),
      ∃ cSigma : ChartedSpace Plane P.Sigma,
        letI : ChartedSpace Plane P.Sigma := cSigma
        ∃ hM : IsManifold (𝓡 2) ∞ P.Sigma,
          letI : IsManifold (𝓡 2) ∞ P.Sigma := hM
          ContMDiff (𝓡 2) 𝓘(ℝ,SphereChart.E4) ∞ P.iSigma ∧
          (∀ p : P.Sigma, Injective
            (mfderiv (𝓡 2) 𝓘(ℝ,SphereChart.E4) P.iSigma p)) ∧
          (∀ p : P.Sigma,
            Module.finrank ℝ (tangentPlane P.Sigma P.iSigma p) = 2 ∧
            Module.finrank ℝ (normalPlane P.Sigma P.iSigma p) = 2 ∧
            IsCompl (tangentPlane P.Sigma P.iSigma p) (normalPlane P.Sigma P.iSigma p) ∧
            (normalProjector P.Sigma P.iSigma p).range = normalPlane P.Sigma P.iSigma p ∧
            ∀ v : SphereChart.E4,
              tangentProjector P.Sigma P.iSigma p v + normalProjector P.Sigma P.iSigma p v = v) ∧
          Continuous (fun p : P.Sigma => normalProjector P.Sigma P.iSigma p) ∧
          ∃ mu : H1Z (ULift.{u} {x : SphereChart.E4 // x ∉ P.K}) →ₗ[ℤ] ℤ,
            ∃ F : C(ULift.{u} {x : SphereChart.E4 // x ∉ P.K}, AddCircle (1 : ℝ)),
              ∀ (x : ULift.{u} {x : SphereChart.E4 // x ∉ P.K})
                (gamma : Path x x) (Gamma : C(unitInterval, ℝ)),
                (∀ s, (Gamma s : AddCircle (1 : ℝ)) = F (gamma s)) →
                Gamma 1 - Gamma 0 = (mu (loopClassZ gamma) : ℝ) := by
  intro e c m hm h2 w P
  obtain ⟨cSigma,hM,hiSmooth,hiImm,C,hCover,hMax,hPositive,A,hZero,hAgree,
    mu,F,hPeriods,hLogs⟩ :=
    ball_safe_packet_actual_same_circle_local_phase_logs e c m hm h2 w P
  letI : ChartedSpace Plane P.Sigma := cSigma
  letI : IsManifold (𝓡 2) ∞ P.Sigma := hM
  refine ⟨cSigma,hM,hiSmooth,hiImm,?_,
    normalProjector_continuous P.Sigma P.iSigma hiSmooth hiImm,mu,F,hPeriods.1⟩
  intro p
  exact ⟨tangentPlane_finrank P.Sigma P.iSigma p (hiImm p),
    normalPlane_finrank P.Sigma P.iSigma p (hiImm p),
    tangent_normal_isCompl P.Sigma P.iSigma p,
    (projector_ranges P.Sigma P.iSigma p).2,
    tangent_normal_decomposition P.Sigma P.iSigma p⟩

-- Bare-type guards retain every type, topology, chosen charted structure and actual map.
theorem ambientDifferential_full_data_guard : ((@ambientDifferential.{u} :
    ∀ (X : Type u) [TopologicalSpace X] [ChartedSpace Plane X]
      (i : X → SphereChart.E4) (p : X),
      TangentSpace (𝓡 2) p →L[ℝ] SphereChart.E4) = @ambientDifferential.{u}) := rfl

theorem tangentPlane_full_data_guard : ((@tangentPlane.{u} :
    ∀ (X : Type u) [TopologicalSpace X] [ChartedSpace Plane X]
      (i : X → SphereChart.E4) (p : X), Submodule ℝ SphereChart.E4) = @tangentPlane.{u}) := rfl

theorem normalPlane_full_data_guard : ((@normalPlane.{u} :
    ∀ (X : Type u) [TopologicalSpace X] [ChartedSpace Plane X]
      (i : X → SphereChart.E4) (p : X), Submodule ℝ SphereChart.E4) = @normalPlane.{u}) := rfl

theorem tangentProjector_full_data_guard : ((@tangentProjector.{u} :
    ∀ (X : Type u) [TopologicalSpace X] [ChartedSpace Plane X]
      (i : X → SphereChart.E4) (p : X), SphereChart.E4 →L[ℝ] SphereChart.E4) = @tangentProjector.{u}) := rfl

theorem normalProjector_full_data_guard : ((@normalProjector.{u} :
    ∀ (X : Type u) [TopologicalSpace X] [ChartedSpace Plane X]
      (i : X → SphereChart.E4) (p : X), SphereChart.E4 →L[ℝ] SphereChart.E4) = @normalProjector.{u}) := rfl

end KnotHolonomy.ProofExecution20261021.Task0304ActualPacketNormalPlanes
