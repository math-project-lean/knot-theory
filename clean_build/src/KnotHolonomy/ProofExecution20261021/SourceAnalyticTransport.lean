import KnotHolonomy.ProofExecution20261021.SourceExistingContractCorrections
import KnotHolonomy.Dots.Development.SingularAnalysis.FixedConeHilbert
import KnotHolonomy.Dots.Development.SphereIntegration.PatchedConeMetric
import KnotHolonomy.Dots.Development.SphereIntegration.PatchedConeVolumeCoordinates
import Mathlib.Analysis.Complex.Basic
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Measure.Map
import Mathlib.Tactic

/-!
New mutable SOURCE analytic primitives. No registered/native result yet.
The fixed actual spatial F is supplied by Root's marked-model module; all generic
constructions below act on genuine complement diffeomorphisms. No source Hessian
is defined by an abstract operator conjugation. Actual metric-volume readback,
physical d/star/core transport and full analytic application remain distinct.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option debug.skipKernelTC false
open Set Function Filter Manifold MeasureTheory Bundle
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise InnerProductSpace

run_cmd Lean.logInfo "SOURCE_ANALYTIC_BOUNDARY_START_PRIMITIVES_NOT_A_PASS"

namespace KnotHolonomy.ProofExecution20261021.SourceAnalyticTransport

open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Dots.Development
open SphereIntegration SingularAnalysis SingularAnalysis.FixedCone
open SU2HilbertTrace SU2OneForm
open SourceExistingFamilyTransport

/-- Literal Ad_W on the ORIGINAL normalized-trace Hilbert color coordinates.
The coordinates (r,z) mean [[i*r,z],[-conj(z),-i*r]]. -/
def weylColor : HilbertSU2 ≃ₗᵢ[ℝ] HilbertSU2 :=
  LinearIsometryEquiv.withLpProdCongr 2 (LinearIsometryEquiv.neg ℝ)
    (Complex.conjLIE.trans (LinearIsometryEquiv.neg ℝ))

@[simp] theorem weylColor_apply (v : HilbertSU2) :
    weylColor v = WithLp.toLp 2 (-v.fst, -star v.snd) := rfl

/-- This is actual SU2 matrix conjugation, not a free orthogonal color map. -/
theorem weylColor_toMatrix (v : HilbertSU2) :
    toMatrix (weylColor v) = sourceWeylMatrix * toMatrix v *
      !![0, -Complex.I; -Complex.I, 0] := by
  rw [weylColor_apply]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [toMatrix_apply, coordinateMatrix, sourceWeylMatrix, Matrix.mul_apply,
      Fin.sum_univ_two]
  all_goals ring_nf
  all_goals simp

/-- Color-only U in the negative pulled-back orthonormal coframe. -/
def coefficientU : RealForm ≃ₗᵢ[ℝ] RealForm :=
  LinearIsometryEquiv.piLpCongrRight 2 (fun _ : Fin 4 => weylColor)

/-- V differs from U by minus in the zero-form slot only. -/
def coefficientV : RealForm ≃ₗᵢ[ℝ] RealForm :=
  LinearIsometryEquiv.piLpCongrRight 2 (fun i : Fin 4 =>
    if i = 0 then weylColor.trans (LinearIsometryEquiv.neg ℝ) else weylColor)

@[simp] theorem coefficientU_apply (v : RealForm) (i : Fin 4) :
    coefficientU v i = weylColor (v i) := rfl

@[simp] theorem coefficientV_zero (v : RealForm) :
    coefficientV v 0 = -weylColor (v 0) := rfl

@[simp] theorem coefficientV_succ (v : RealForm) (i : Fin 3) :
    coefficientV v i.succ = weylColor (v i.succ) := by
  simp [coefficientV]

run_cmd Lean.logInfo "SOURCE_ANALYTIC_BOUNDARY_ACTUAL_WEYL_COLOR_DECLARED"


section FiberLp
variable {X : Type*} [MeasurableSpace X] (mu : Measure X)

/-- The actual pointwise coefficient isometry on real L2 classes. -/
def fiberLpEquiv (e : RealForm ≃ₗᵢ[ℝ] RealForm) :
    Lp RealForm 2 mu ≃ₗᵢ[ℝ] Lp RealForm 2 mu where
  toLinearEquiv := {
    toFun := e.toContinuousLinearEquiv.toContinuousLinearMap.compLpL 2 mu
    invFun := e.symm.toContinuousLinearEquiv.toContinuousLinearMap.compLpL 2 mu
    left_inv := by
      intro u
      apply Lp.ext
      filter_upwards [e.symm.toContinuousLinearEquiv.toContinuousLinearMap.coeFn_compLpL
        (e.toContinuousLinearEquiv.toContinuousLinearMap.compLpL 2 mu u),
        e.toContinuousLinearEquiv.toContinuousLinearMap.coeFn_compLpL u] with x hx hy
      rw [hx, hy]
      exact e.symm_apply_apply (u x)
    right_inv := by
      intro u
      apply Lp.ext
      filter_upwards [e.toContinuousLinearEquiv.toContinuousLinearMap.coeFn_compLpL
        (e.symm.toContinuousLinearEquiv.toContinuousLinearMap.compLpL 2 mu u),
        e.symm.toContinuousLinearEquiv.toContinuousLinearMap.coeFn_compLpL u] with x hx hy
      rw [hx, hy]
      exact e.apply_symm_apply (u x)
    map_add' := map_add _
    map_smul' := map_smul _ }
  norm_map' := by
    intro u
    change ‖e.toContinuousLinearEquiv.toContinuousLinearMap.compLpL 2 mu u‖ = ‖u‖
    have hi :
        inner ℝ (e.toContinuousLinearEquiv.toContinuousLinearMap.compLpL 2 mu u)
          (e.toContinuousLinearEquiv.toContinuousLinearMap.compLpL 2 mu u) = inner ℝ u u := by
      rw [L2.inner_def, L2.inner_def]
      apply integral_congr_ae
      filter_upwards [e.toContinuousLinearEquiv.toContinuousLinearMap.coeFn_compLpL u] with x hx
      rw [hx]
      exact e.inner_map_map (u x) (u x)
    simp only [real_inner_self_eq_norm_sq] at hi
    nlinarith [norm_nonneg u,
      norm_nonneg (e.toContinuousLinearEquiv.toContinuousLinearMap.compLpL 2 mu u)]

theorem fiberLpEquiv_ae (e : RealForm ≃ₗᵢ[ℝ] RealForm) (u : Lp RealForm 2 mu) :
    (fiberLpEquiv mu e u : X → RealForm) =ᵐ[mu] (fun x => e (u x)) :=
  e.toContinuousLinearEquiv.toContinuousLinearMap.coeFn_compLpL u

end FiberLp
section PullbackGeometry
variable {K L : Representative}
variable (F : Complement K ≃ₘ⟮𝓡 3, 𝓡 3⟯ Complement L)

/-- The actual pulled-back spatial pairing on native SOURCE tangent vectors.
This is a new explicit metric, never identified with patchedConeInner K. -/
def pulledConeInner (nu : ℝ) (p : Complement K)
    (u v : TangentSpace (𝓡 3) p) : ℝ :=
  patchedConeInner L nu (F p)
    (mfderiv (𝓡 3) (𝓡 3) F p u) (mfderiv (𝓡 3) (𝓡 3) F p v)

theorem pulledConeInner_symmetric (nu : ℝ) (p : Complement K)
    (u v : TangentSpace (𝓡 3) p) :
    pulledConeInner F nu p u v = pulledConeInner F nu p v u :=
  patchedConeInner_symmetric L nu (F p) _ _

theorem pulledConeInner_add_left (nu : ℝ) (p : Complement K)
    (u v w : TangentSpace (𝓡 3) p) :
    pulledConeInner F nu p (u + v) w =
      pulledConeInner F nu p u w + pulledConeInner F nu p v w := by
  simp only [pulledConeInner, map_add, patchedConeInner_add_left]

theorem pulledConeInner_smul_left (nu c : ℝ) (p : Complement K)
    (u v : TangentSpace (𝓡 3) p) :
    pulledConeInner F nu p (c • u) v = c * pulledConeInner F nu p u v := by
  simp only [pulledConeInner, map_smul, patchedConeInner_smul_left]

/-- Actual smoothness follows by the tangent map of THIS diffeomorphism. -/
theorem pulledConeInner_quadratic_contMDiff (nu : ℝ) :
    ContMDiff (𝓡 3).tangent 𝓘(ℝ, ℝ) ∞
      (fun u : TangentBundle (𝓡 3) (Complement K) =>
        pulledConeInner F nu u.proj u.2 u.2) :=
  (patchedConeInner_quadratic_contMDiff L nu).comp
    (F.contMDiff.contMDiff_tangentMap (by simp))

/-- Actual pulled covectors, expressed on the original native source tangents.
The pulled frame has negative orientation for Root's reflection F; the Hilbert
coordinates may use it, but the physical Hodge star must retain source orientation. -/
def pulledConeCoframe (nu : ℝ) (z₀ : Circle) (p : Complement K) (i : Fin 3) :
    TangentSpace (𝓡 3) p →L[ℝ] ℝ :=
  (patchedConeCoframe L nu z₀ (F p) i).comp (mfderiv (𝓡 3) (𝓡 3) F p)


/-- The actual native derivatives of F and F^-1 are inverse; no isometry
or Hessian relation is assumed to prove this primitive. -/
theorem inverseDerivative_left (p : Complement K) (u : TangentSpace (𝓡 3) p) :
    mfderiv (𝓡 3) (𝓡 3) F.symm (F p) (mfderiv (𝓡 3) (𝓡 3) F p u) = u := by
  have hc := mfderiv_comp p (F.symm.mdifferentiable (by simp) (F p))
    (F.mdifferentiable (by simp) p)
  have he : (F.symm : Complement L → Complement K) ∘ F = id := funext F.symm_apply_apply
  rw [he, mfderiv_id] at hc
  have hv := congrArg (fun T => T u) hc
  exact hv.symm

theorem inverseDerivative_right (p : Complement K)
    (v : TangentSpace (𝓡 3) (F p)) :
    mfderiv (𝓡 3) (𝓡 3) F p (mfderiv (𝓡 3) (𝓡 3) F.symm (F p) v) = v := by
  have hinj : Function.Injective (mfderiv (𝓡 3) (𝓡 3) F.symm (F p)) :=
    Function.LeftInverse.injective (fun z => inverseDerivative_left F.symm (F p) z)
  apply hinj
  exact inverseDerivative_left F p (mfderiv (𝓡 3) (𝓡 3) F.symm (F p) v)

theorem pulledConeInner_self_pos {nu : ℝ} (hnu : nu ≠ 0) (p : Complement K)
    (u : TangentSpace (𝓡 3) p) (hu : u ≠ 0) :
    0 < pulledConeInner F nu p u u := by
  apply patchedConeInner_self_pos L hnu (F p) _
  intro hz
  have hv := inverseDerivative_left F p u
  rw [hz, map_zero] at hv
  exact hu hv.symm

/-- The actual inverse-image tangent orthonormal frame. -/
def pulledConeFrame (nu : ℝ) (z₀ : Circle) (p : Complement K) (i : Fin 3) :
    TangentSpace (𝓡 3) p :=
  mfderiv (𝓡 3) (𝓡 3) F.symm (F p) (patchedConeFrame L nu z₀ (F p) i)

theorem pulledConeCoframe_frame {nu : ℝ} (hnu : nu ≠ 0) (z₀ : Circle)
    (p : Complement K) (i j : Fin 3) :
    pulledConeCoframe F nu z₀ p i (pulledConeFrame F nu z₀ p j) =
      if i = j then 1 else 0 := by
  simp only [pulledConeCoframe, pulledConeFrame, ContinuousLinearMap.comp_apply,
    inverseDerivative_right F p]
  exact patchedConeCoframe_frame L hnu z₀ (F p) i j

/-- Actual source tensor coefficients in the inverse-image metric frame. -/
def pulledFiberCoordinates (nu : ℝ) (z₀ : Circle) (p : Complement K)
    (u : ExtendedFiber K p) : RealForm :=
  WithLp.toLp 2 ![u.1, u.2 (pulledConeFrame F nu z₀ p 0),
    u.2 (pulledConeFrame F nu z₀ p 1), u.2 (pulledConeFrame F nu z₀ p 2)]
/-- Actual pulled metric measure as a positive Borel measure on SOURCE points.
Its identification with the volume of pulledConeInner is a separate readback
proof; defining this pushforward is not that theorem. -/
def pulledConeMeasure (nu : ℝ) : Measure (Complement K) :=
  (patchedConeMeasure L nu).map F.symm

/-- The SAME actual spatial F preserves these positive measures. -/
theorem measurePreserving_pulledCone (nu : ℝ) :
    MeasurePreserving F (pulledConeMeasure F nu) (patchedConeMeasure L nu) := by
  refine ⟨F.continuous.measurable, ?_⟩
  exact MeasurableEquiv.map_map_symm F.toHomeomorph.toMeasurableEquiv

/-- Actual SOURCE L2 over source points and the displayed positive measure.
No equality with the frozen native source H K nu is asserted. -/
abbrev PulledH (nu : ℝ) := Lp RealForm 2 (pulledConeMeasure F nu)

/-- Genuine spatial composition isometry on the actual L2 classes.
W and the slot sign are additional fiber isometries coefficientU/coefficientV. -/
def spatialComposition (nu : ℝ) : H L nu →ₗᵢ[ℝ] PulledH F nu :=
  Lp.compMeasurePreservingₗᵢ ℝ F (measurePreserving_pulledCone F nu)

theorem spatialComposition_ae (nu : ℝ) (u : H L nu) :
    (spatialComposition F nu u : Complement K → RealForm) =ᵐ[pulledConeMeasure F nu]
      (fun p => u (F p)) :=
  Lp.coeFn_compMeasurePreserving u (measurePreserving_pulledCone F nu)



/-- A genuine global source complement chart, with its inherited native atlas. -/
def pulledCoordinateDiffeomorph (z₀ : Circle) :
    Complement K ≃ₘ⟮𝓡 3, 𝓘(ℝ, R3)⟯ complementCoordinateOpen L z₀ :=
  F.trans (complementCoordinateDiffeomorph L z₀)

def pulledCoordinates (z₀ : Circle) (p : Complement K) : R3 :=
  complementCoordinates L z₀ (F p)

theorem pulledCoordinates_contMDiff (z₀ : Circle) :
    ContMDiff (𝓡 3) 𝓘(ℝ, R3) ∞ (pulledCoordinates F z₀) :=
  (complementCoordinates_contMDiff L z₀).comp F.contMDiff

/-- Actual inverse coordinate tangents, not unrelated chosen frame vectors. -/
def pulledCoordinateFrame (z₀ : Circle) (p : Complement K) :
    R3 →L[ℝ] TangentSpace (𝓡 3) p :=
  (mfderiv (𝓡 3) (𝓡 3) F.symm (F p)).comp (complementCoordinateFrame L z₀ (F p))

theorem pulledCoordinates_frame_velocity (z₀ : Circle) (p : Complement K) (v : R3) :
    mvfderiv (𝓡 3) (pulledCoordinates F z₀) p (pulledCoordinateFrame F z₀ p v) = v := by
  have hc := mvfderiv_comp p
    ((complementCoordinates_contMDiff L z₀).mdifferentiable (by simp) (F p))
    (F.mdifferentiable (by simp) p)
  change mvfderiv (𝓡 3) (pulledCoordinates F z₀) p = _ at hc
  rw [hc]
  change mvfderiv (𝓡 3) (complementCoordinates L z₀) (F p)
    (mfderiv (𝓡 3) (𝓡 3) F p
      (mfderiv (𝓡 3) (𝓡 3) F.symm (F p) (complementCoordinateFrame L z₀ (F p) v))) = v
  exact (congrArg (mvfderiv (𝓡 3) (complementCoordinates L z₀) (F p))
    (inverseDerivative_right F p (complementCoordinateFrame L z₀ (F p) v))).trans
      (complementCoordinateFrame_velocity L z₀ (F p) v)

/-- The actual pulled metric Gram matrix in THIS source coordinate chart. -/
def pulledCoordinateGram (nu : ℝ) (z₀ : Circle) (p : Complement K) :
    Matrix (Fin 3) (Fin 3) ℝ := fun i j =>
  pulledConeInner F nu p (pulledCoordinateFrame F z₀ p (Pi.single i 1))
    (pulledCoordinateFrame F z₀ p (Pi.single j 1))

theorem pulledCoordinateGram_eq (nu : ℝ) (z₀ : Circle) (p : Complement K) :
    pulledCoordinateGram F nu z₀ p = patchedConeCoordinateGram L nu z₀ (F p) := by
  ext i j
  change patchedConeInner L nu (F p)
    (mfderiv (𝓡 3) (𝓡 3) F p (mfderiv (𝓡 3) (𝓡 3) F.symm (F p)
      (complementCoordinateFrame L z₀ (F p) (Pi.single i 1))))
    (mfderiv (𝓡 3) (𝓡 3) F p (mfderiv (𝓡 3) (𝓡 3) F.symm (F p)
      (complementCoordinateFrame L z₀ (F p) (Pi.single j 1)))) =
    patchedConeInner L nu (F p) (complementCoordinateFrame L z₀ (F p) (Pi.single i 1))
      (complementCoordinateFrame L z₀ (F p) (Pi.single j 1))
  exact congrArg₂ (patchedConeInner L nu (F p))
    (inverseDerivative_right F p (complementCoordinateFrame L z₀ (F p) (Pi.single i 1)))
    (inverseDerivative_right F p (complementCoordinateFrame L z₀ (F p) (Pi.single j 1)))

/-- Source volume density computed from the actual g_s Gram determinant,
including exactly the original open chart domain. -/
def pulledCoordinateVolumeDensity (nu : ℝ) (z₀ : Circle) (x : R3) : ENNReal := by
  classical
  exact if hx : x ∈ complementCoordinateOpen L z₀ then ENNReal.ofReal
    (Real.sqrt (pulledCoordinateGram F nu z₀
      (F.symm ((complementCoordinateDiffeomorph L z₀).symm ⟨x, hx⟩))).det) else 0

theorem pulledCoordinateVolumeDensity_eq (nu : ℝ) (z₀ : Circle) (x : R3) :
    pulledCoordinateVolumeDensity F nu z₀ x = patchedConeCoordinateVolumeDensity L nu z₀ x := by
  classical
  by_cases hx : x ∈ complementCoordinateOpen L z₀
  · simp only [pulledCoordinateVolumeDensity, patchedConeCoordinateVolumeDensity,
      dif_pos hx, pulledCoordinateGram_eq, F.apply_symm_apply]
  · simp only [pulledCoordinateVolumeDensity, patchedConeCoordinateVolumeDensity, dif_neg hx]

/-- PHYSICAL VOLUME READBACK: the pulled positive measure has the actual
sqrt(det g_s) coordinate density in the genuine pulled source chart.
This is the same concrete metric-volume specification as the original target. -/
theorem pulledConeMeasure_map_coordinates (nu : ℝ) (z₀ : Circle) :
    Measure.map (pulledCoordinates F z₀) (pulledConeMeasure F nu) =
      (volume : Measure R3).withDensity (pulledCoordinateVolumeDensity F nu z₀) := by
  have hc : (pulledCoordinates F z₀) ∘ F.symm = complementCoordinates L z₀ := by
    funext x
    simp only [Function.comp_apply, pulledCoordinates, F.apply_symm_apply]
  rw [pulledConeMeasure, Measure.map_map
    (pulledCoordinates_contMDiff F z₀).continuous.measurable F.symm.continuous.measurable,
    hc, patchedConeMeasure_map_coordinates]
  congr 1
  funext x
  exact (pulledCoordinateVolumeDensity_eq F nu z₀ x).symm

run_cmd Lean.logInfo "SOURCE_ANALYTIC_BOUNDARY_ACTUAL_SQRT_DET_VOLUME_READBACK_DECLARED"
/-- F^-1 preserves the SAME two measures, with no source measure replaced. -/
theorem measurePreserving_pulledCone_inverse (nu : ℝ) :
    MeasurePreserving F.symm (patchedConeMeasure L nu) (pulledConeMeasure F nu) :=
  ⟨F.symm.continuous.measurable, rfl⟩

/-- The spatial composition map is onto the actual SOURCE L2. -/
theorem spatialComposition_surjective (nu : ℝ) : Function.Surjective (spatialComposition F nu) := by
  intro u
  let v : H L nu := Lp.compMeasurePreserving F.symm
    (measurePreserving_pulledCone_inverse F nu) u
  refine ⟨v, ?_⟩
  have h := Lp.compMeasurePreserving_comp_apply u
    (measurePreserving_pulledCone_inverse F nu) (measurePreserving_pulledCone F nu)
  have hcomp : (F.symm : Complement L → Complement K) ∘ F = id :=
    funext F.symm_apply_apply
  change Lp.compMeasurePreserving F (measurePreserving_pulledCone F nu)
    (Lp.compMeasurePreserving F.symm (measurePreserving_pulledCone_inverse F nu) u) = u
  simpa only [hcomp, Lp.compMeasurePreserving_id_apply] using h.symm

/-- Spatial change of variable as a genuine onto real L2 isometry. -/
def spatialCompositionEquiv (nu : ℝ) : H L nu ≃ₗᵢ[ℝ] PulledH F nu :=
  LinearIsometryEquiv.ofSurjective (spatialComposition F nu) (spatialComposition_surjective F nu)

/-- Actual pointwise Ad_W pullback on SOURCE L2; no Hessian premise appears. -/
def sourceU (nu : ℝ) : H L nu ≃ₗᵢ[ℝ] PulledH F nu :=
  (spatialCompositionEquiv F nu).trans (fiberLpEquiv (pulledConeMeasure F nu) coefficientU)

/-- Actual V with the additional minus zero-form slot, on the same L2 model. -/
def sourceV (nu : ℝ) : H L nu ≃ₗᵢ[ℝ] PulledH F nu :=
  (spatialCompositionEquiv F nu).trans (fiberLpEquiv (pulledConeMeasure F nu) coefficientV)

/-- Actual extended native field underlying U; it uses genuine tangent pullback. -/
def pullExtendedField (u : NativeField L) : NativeField K := fun p =>
  (weylColor ((u (F p)).1),
    weylColor.toContinuousLinearEquiv.toContinuousLinearMap.comp
      (((u (F p)).2).comp (mfderiv (𝓡 3) (𝓡 3) F p)))

/-- Actual extended native field underlying V, before smooth/core admission. -/
def signedPullExtendedField (u : NativeField L) : NativeField K := fun p =>
  (-weylColor ((u (F p)).1),
    weylColor.toContinuousLinearEquiv.toContinuousLinearMap.comp
      (((u (F p)).2).comp (mfderiv (𝓡 3) (𝓡 3) F p)))

/-- The actual native U field has exactly the coefficient U used in source L2. -/
theorem pullExtendedField_coordinates (nu : ℝ) (z₀ : Circle)
    (u : NativeField L) (p : Complement K) :
    pulledFiberCoordinates F nu z₀ p (pullExtendedField F u p) =
      coefficientU (fiberCoordinates L nu z₀ (F p) (u (F p))) := by
  apply PiLp.ext
  intro i
  fin_cases i <;>
    simp [pulledFiberCoordinates, pullExtendedField, pulledConeFrame,
      coefficientU_apply, fiberCoordinates, inverseDerivative_right]

/-- The actual native V field has the zero-slot minus and identical one-form pullback. -/
theorem signedPullExtendedField_coordinates (nu : ℝ) (z₀ : Circle)
    (u : NativeField L) (p : Complement K) :
    pulledFiberCoordinates F nu z₀ p (signedPullExtendedField F u p) =
      coefficientV (fiberCoordinates L nu z₀ (F p) (u (F p))) := by
  apply PiLp.ext
  intro i
  fin_cases i <;>
    simp [pulledFiberCoordinates, signedPullExtendedField, pulledConeFrame,
      coefficientV, fiberCoordinates, inverseDerivative_right]
end PullbackGeometry

run_cmd Lean.logInfo "SOURCE_ANALYTIC_BOUNDARY_PULLED_METRIC_MEASURE_DECLARED_NOT_PHYSICAL_READBACK"
run_cmd Lean.logInfo "SOURCE_ANALYTIC_EOF_DRAFT_NOT_A_PASS"

end KnotHolonomy.ProofExecution20261021.SourceAnalyticTransport



