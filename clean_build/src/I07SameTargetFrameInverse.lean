import I07I06FibreMaps
import I06956CanonicalFrameReadback
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

/-!
Local inversion for the very same target frame supplied to accepted I06.
This module never replaces that frame.  Its finite readout-column hypotheses
are explicitly retained until the original frame producer supplies them.
-/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option linter.unusedSectionVars false
open scoped ContDiff Topology

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.I07SameTargetFrameInverse
open I07I06FibreMaps NativeChartLocalization

section FiniteColumns
universe u v
variable {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {F : Type v} [NormedAddCommGroup F] [NormedSpace ℝ F]

def coordinateVector (n : ℕ) (j : Fin n) : EuclideanSpace ℝ (Fin n) :=
  (EuclideanSpace.equiv (Fin n) ℝ).symm (Pi.single j 1)

def columnEquiv (n : ℕ) :
    (EuclideanSpace ℝ (Fin n) →L[ℝ] F) ≃L[ℝ] (Fin n → F) :=
  ((EuclideanSpace.equiv (Fin n) ℝ).arrowCongr (1 : F ≃L[ℝ] F)).trans
    (ContinuousLinearEquiv.piRing (Fin n))

theorem columnEquiv_apply (n : ℕ) (f : EuclideanSpace ℝ (Fin n) →L[ℝ] F)
    (j : Fin n) : columnEquiv n f j = f (coordinateVector n j) := rfl

theorem differentiableAt_of_columns {n : ℕ}
    (f : X → EuclideanSpace ℝ (Fin n) →L[ℝ] F) (x : X)
    (h : ∀ j, DifferentiableAt ℝ (fun y => f y (coordinateVector n j)) x) :
    DifferentiableAt ℝ f x := by
  apply (columnEquiv n).comp_differentiableAt_iff.mp
  exact differentiableAt_pi.mpr h

end FiniteColumns

universe u v
variable {M : Type u} [TopologicalSpace M] [T2Space M]
  {A : NativeAtlasData M} {V : A.Chart → Type v}
  [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace ℝ (V i)]
  {B : NativeAdjointData A V} {H : NativeHodgeTwoData A V} {g : NativeMetricData A}
  (D : I06Data A V B H g)

/-- The supplied frame's inverse, without the density scalar. -/
def frameInverseAt (i : A.Chart) (x : A.domain i) :
    TargetCoordinates D i →L[ℝ] RawTarget (V := V) i :=
  LinearMap.toContinuousLinearMap
    ((forgetTarget (H := H) (g := g) (B := B) i x).comp
      (D.targetFrame i x).symm.toLinearMap)

theorem frameInverseAt_apply (i : A.Chart) (x : A.domain i)
    (v : TargetCoordinates D i) :
    frameInverseAt D i x v =
      forgetTarget (H := H) (g := g) (B := B) i x ((D.targetFrame i x).symm v) := rfl

theorem frameInverseAt_selfDual (i : A.Chart) (x : A.domain i)
    (v : TargetCoordinates D i) :
    H.star i x (frameInverseAt D i x v).2 = (frameInverseAt D i x v).2 :=
  ((D.targetFrame i x).symm v).2.property

theorem targetInverseAt_eq_density_smul (i : A.Chart) (x : A.domain i) :
    targetInverseAt D i x =
      (Real.sqrt (I06.density D i x))⁻¹ • frameInverseAt D i x := by
  apply ContinuousLinearMap.ext
  intro v
  rw [targetInverseAt_apply]
  simp only [unlocalizeFibre, map_smul, smul_apply,
    frameInverseAt_apply]

/-- Freeze the original inverse at the base point, then project its tensor part
using the original smooth Hodge projector at the variable point. -/
def projectedFrozen (i : A.Chart) (x₀ : A.domain i) (y : A.Model) :
    TargetCoordinates D i →L[ℝ] RawTarget (V := V) i :=
  ((ContinuousLinearMap.fst ℝ (V i) (NativeAlternating A.dimension 2 (V i))).comp
      (frameInverseAt D i x₀)).prod
    ((I06956.positiveProjection H i y).comp
      ((ContinuousLinearMap.snd ℝ (V i) (NativeAlternating A.dimension 2 (V i))).comp
        (frameInverseAt D i x₀)))

theorem projectedFrozen_apply (i : A.Chart) (x₀ : A.domain i) (y : A.Model)
    (v : TargetCoordinates D i) :
    projectedFrozen D i x₀ y v =
      ((frameInverseAt D i x₀ v).1,
       I06956.positiveProjection H i y (frameInverseAt D i x₀ v).2) := rfl

theorem projectedFrozen_base (i : A.Chart) (x₀ : A.domain i) :
    projectedFrozen D i x₀ x₀ = frameInverseAt D i x₀ := by
  apply ContinuousLinearMap.ext
  intro v
  apply Prod.ext
  · rfl
  · exact I06956.positiveProjection_readback H i x₀
      (frameInverseAt D i x₀ v).2 (frameInverseAt_selfDual D i x₀ v)

theorem projectedFrozen_differentiableAt (i : A.Chart) (x₀ : A.domain i) :
    DifferentiableAt ℝ (projectedFrozen D i x₀) x₀ := by
  apply differentiableAt_of_columns
  intro j
  have hp : DifferentiableAt ℝ (I06956.positiveProjection H i) x₀ :=
    ((I06956.positiveProjection_smooth H i).contDiffAt
      ((A.domain_open i).mem_nhds x₀.property)).differentiableAt (by simp)
  exact (differentiableAt_const _).prodMk (hp.clm_apply (differentiableAt_const _))

/-- The same projected vectors in the genuine target fibre at the variable point. -/
def projectedTarget (i : A.Chart) (x₀ y : A.domain i) :
    TargetCoordinates D i →ₗ[ℝ] genuineTargetFibre H g B i y where
  toFun v := ((frameInverseAt D i x₀ v).1,
    ⟨I06956.positiveProjection H i y (frameInverseAt D i x₀ v).2,
      I06956.positiveProjection_fixed H i y y.property _⟩)
  map_add' v w := by
    apply Prod.ext
    · change (frameInverseAt D i x₀ (v+w)).1 =
        (frameInverseAt D i x₀ v).1 + (frameInverseAt D i x₀ w).1
      simp
    · apply Subtype.ext
      change I06956.positiveProjection H i y (frameInverseAt D i x₀ (v+w)).2 =
        I06956.positiveProjection H i y (frameInverseAt D i x₀ v).2 +
          I06956.positiveProjection H i y (frameInverseAt D i x₀ w).2
      simp
  map_smul' r v := by
    apply Prod.ext
    · change (frameInverseAt D i x₀ (r • v)).1 = r • (frameInverseAt D i x₀ v).1
      simp
    · apply Subtype.ext
      change I06956.positiveProjection H i y (frameInverseAt D i x₀ (r • v)).2 =
        r • I06956.positiveProjection H i y (frameInverseAt D i x₀ v).2
      simp

theorem forget_projectedTarget (i : A.Chart) (x₀ y : A.domain i)
    (v : TargetCoordinates D i) :
    forgetTarget (H := H) (g := g) (B := B) i y (projectedTarget D i x₀ y v) =
      projectedFrozen D i x₀ y v := rfl

/-- Finite square transition matrix of the original readout on frozen original
inverse vectors. Its columns involve the original frame only. -/
def readoutAt (i : A.Chart) (x₀ y : A.domain i) :
    TargetCoordinates D i →L[ℝ] TargetCoordinates D i :=
  (D.targetFrame i y).toContinuousLinearMap.comp
    (LinearMap.toContinuousLinearMap (projectedTarget D i x₀ y))

theorem readoutAt_apply (i : A.Chart) (x₀ y : A.domain i)
    (v : TargetCoordinates D i) :
    readoutAt D i x₀ y v =
      I06956.canonicalTargetReadout B H g i (D.targetFrame i) y
        (frameInverseAt D i x₀ v) := rfl

theorem projectedTarget_base (i : A.Chart) (x₀ : A.domain i)
    (v : TargetCoordinates D i) :
    projectedTarget D i x₀ x₀ v = (D.targetFrame i x₀).symm v := by
  apply Prod.ext
  · rfl
  · apply Subtype.ext
    exact I06956.positiveProjection_readback H i x₀
      (frameInverseAt D i x₀ v).2 (frameInverseAt_selfDual D i x₀ v)

theorem readoutAt_base (i : A.Chart) (x₀ : A.domain i) :
    readoutAt D i x₀ x₀ = 1 := by
  apply ContinuousLinearMap.ext
  intro v
  change (D.targetFrame i x₀) (projectedTarget D i x₀ x₀ v) = v
  rw [projectedTarget_base, ContinuousLinearEquiv.apply_symm_apply]

def readout (i : A.Chart) (x₀ : A.domain i) (y : A.Model) :
    TargetCoordinates D i →L[ℝ] TargetCoordinates D i := by
  classical
  exact if hy : y ∈ A.domain i then readoutAt D i x₀ ⟨y,hy⟩ else 0

theorem readout_on_chart (i : A.Chart) (x₀ y : A.domain i) :
    readout D i x₀ y = readoutAt D i x₀ y := by
  simp [readout, y.property]

theorem readout_base (i : A.Chart) (x₀ : A.domain i) :
    readout D i x₀ x₀ = 1 := by
  rw [readout_on_chart, readoutAt_base]

/-- Whenever the finite transition matrix is invertible, the reconstructed map
is exactly the inverse of the original supplied frame. -/
theorem frameInverseAt_reconstruct (i : A.Chart) (x₀ y : A.domain i)
    (hunit : IsUnit (readoutAt D i x₀ y)) :
    frameInverseAt D i y =
      (projectedFrozen D i x₀ y).comp (Ring.inverse (readoutAt D i x₀ y)) := by
  apply ContinuousLinearMap.ext
  intro v
  have hm : readoutAt D i x₀ y (Ring.inverse (readoutAt D i x₀ y) v) = v := by
    exact congrArg (fun f : TargetCoordinates D i →L[ℝ] TargetCoordinates D i => f v)
      (Ring.mul_inverse_cancel (readoutAt D i x₀ y) hunit)
  have ht : projectedTarget D i x₀ y (Ring.inverse (readoutAt D i x₀ y) v) =
      (D.targetFrame i y).symm v := by
    apply (D.targetFrame i y).injective
    rw [ContinuousLinearEquiv.apply_symm_apply]
    exact hm
  rw [frameInverseAt_apply, ContinuousLinearMap.comp_apply, ← ht]
  rfl

/-- An ambient reconstruction of the same inverse target localization, including
the original density factor. This formula is used only near the base point. -/
def reconstructedInverse (i : A.Chart) (x₀ : A.domain i) (y : A.Model) :
    TargetCoordinates D i →L[ℝ] RawTarget (V := V) i :=
  (Real.sqrt (I06.density D i y))⁻¹ •
    (projectedFrozen D i x₀ y).comp (Ring.inverse (readout D i x₀ y))

theorem targetInverse_reconstruct_on_chart (i : A.Chart) (x₀ y : A.domain i)
    (hunit : IsUnit (readout D i x₀ y)) :
    targetInverse D i y = reconstructedInverse D i x₀ y := by
  rw [readout_on_chart] at hunit
  rw [targetInverse_on_chart, targetInverseAt_eq_density_smul,
    frameInverseAt_reconstruct D i x₀ y hunit]
  unfold reconstructedInverse
  rw [readout_on_chart]

/-- Exactly finitely many original canonical readout columns are enough.
No regularity of an arbitrary pointwise frame is inferred or assumed silently. -/
theorem targetInverse_differentiableAt_of_readout_columns
    (i : A.Chart) (x₀ : A.domain i)
    (hcolumns : ∀ j : Fin (D.targetDimension i), DifferentiableAt ℝ
      (fun y => readout D i x₀ y (coordinateVector (D.targetDimension i) j)) x₀) :
    DifferentiableAt ℝ (targetInverse D i) x₀ := by
  have hm := differentiableAt_of_columns (readout D i x₀) (x₀ : A.Model) hcolumns
  have hu₀ : IsUnit (readout D i x₀ x₀) := by
    rw [readout_base]
    exact isUnit_one
  have hnear : ∀ᶠ y in 𝓝 (x₀ : A.Model), IsUnit (readout D i x₀ y) :=
    hm.continuousAt.eventually (Units.isOpen.mem_nhds hu₀)
  have hρ : DifferentiableAt ℝ (I06.density D i) x₀ :=
    ((I06956.metricDensity_smooth g i).contDiffAt
      ((A.domain_open i).mem_nhds x₀.property)).differentiableAt (by simp)
  have hρpos : 0 < I06.density D i x₀ :=
    I06956.metricDensity_positive g i x₀ x₀.property
  have hρinv : DifferentiableAt ℝ
      (fun y => (Real.sqrt (I06.density D i y))⁻¹) x₀ :=
    (hρ.sqrt (ne_of_gt hρpos)).inv (ne_of_gt (Real.sqrt_pos.mpr hρpos))
  have hr : DifferentiableAt ℝ (reconstructedInverse D i x₀) x₀ :=
    hρinv.smul ((projectedFrozen_differentiableAt D i x₀).clm_comp (hm.inverse hu₀))
  apply hr.congr_of_eventuallyEq
  filter_upwards [(A.domain_open i).mem_nhds x₀.property, hnear] with y hy hu
  exact targetInverse_reconstruct_on_chart D i x₀ ⟨y,hy⟩ hu

end KnotHolonomy.ContractRevision20261117.SourceForward0306.I07SameTargetFrameInverse
