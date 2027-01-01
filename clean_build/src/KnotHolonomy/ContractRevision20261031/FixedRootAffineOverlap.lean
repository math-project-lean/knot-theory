import KnotHolonomy.ContractRevision20261031.FixedContinuousBoxDerivative
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
The local affine overlap calculation for three real channels. The function
`rootPhaseRotate delta` fixes the diagonal channel and rotates the two root
channels by angle 2*delta. Thus its parameter is the ORIGINAL scalar gauge
phase, not the ordinary planar angle.

Only a connected open overlap, equality of the existing phase gradients,
continuous representatives of the same AE coefficients, and the already
constructed potential derivatives are used. This is not a global holonomy
or cocycle construction. SOURCE_ONLY until native and axiom validation.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
open Set Function Filter MeasureTheory
open scoped Topology ContDiff BigOperators

namespace KnotHolonomy.ContractRevision20261031.FixedRootAffineOverlap
open FixedContinuousBoxPotential FixedContinuousBoxDerivative

abbrev Coordinates := EuclideanSpace ℝ (Fin 3)

/-- Scalar phase parameter: the actual planar angle is `2*delta`. -/
def rootPhaseRotate (delta : ℝ) (v : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![v 0, Real.cos (2*delta)*v 1-Real.sin (2*delta)*v 2,
    Real.sin (2*delta)*v 1+Real.cos (2*delta)*v 2]

theorem rootPhaseRotate_add (a b : ℝ) (v : Fin 3 → ℝ) :
    rootPhaseRotate (a+b) v = rootPhaseRotate a (rootPhaseRotate b v) := by
  funext c
  fin_cases c <;>
    simp [rootPhaseRotate,mul_add,Real.cos_add,Real.sin_add] <;> ring

theorem rootPhaseRotate_continuousOn
    (U : Set Coordinates) (delta : ℝ) (f : Fin 3 → Coordinates → ℝ)
    (hf : ∀ c, ContinuousOn (f c) U) (c : Fin 3) :
    ContinuousOn (fun x => rootPhaseRotate delta (fun d => f d x) c) U := by
  fin_cases c
  · exact hf 0
  · exact (continuousOn_const.mul (hf 1)).sub (continuousOn_const.mul (hf 2))
  · exact (continuousOn_const.mul (hf 1)).add (continuousOn_const.mul (hf 2))

/-- Exactly the covector used by `ActualBoundaryLocalPotential`. -/
def modelCoordinateCovector (a : Fin 3 → Coordinates → ℝ) (x : Coordinates) :
    Coordinates →L[ℝ] ℝ :=
  (coordinateCovector (fun i y => a i ((EuclideanSpace.equiv (Fin 3) ℝ).symm y))
    ((EuclideanSpace.equiv (Fin 3) ℝ) x)).comp
      (EuclideanSpace.equiv (Fin 3) ℝ).toContinuousLinearMap

theorem rootPhaseRotate_modelCoordinateCovector
    (delta : ℝ) (b : Fin 3 → Fin 3 → Coordinates → ℝ)
    (x : Coordinates) (c : Fin 3) :
    modelCoordinateCovector (fun i y => rootPhaseRotate delta (fun d => b d i y) c) x =
      ![modelCoordinateCovector (b 0) x,
        Real.cos (2*delta) • modelCoordinateCovector (b 1) x -
          Real.sin (2*delta) • modelCoordinateCovector (b 2) x,
        Real.sin (2*delta) • modelCoordinateCovector (b 1) x +
          Real.cos (2*delta) • modelCoordinateCovector (b 2) x] c := by
  fin_cases c
  · rfl
  · ext v
    simp [modelCoordinateCovector,coordinateCovector,rootPhaseRotate,Fin.sum_univ_three] <;> ring
  · ext v
    simp [modelCoordinateCovector,coordinateCovector,rootPhaseRotate,Fin.sum_univ_three] <;> ring

/-- A ball and its phase difference are chosen using only the two phases,
before any unknown one-form or potential representative is chosen. -/
theorem exists_sameGradientPhaseBall
    (U V : Set Coordinates) (hU : IsOpen U) (hV : IsOpen V)
    (psiP psiQ : Coordinates → ℝ)
    (hP : DifferentiableOn ℝ psiP U) (hQ : DifferentiableOn ℝ psiQ V)
    (hgrad : ∀ z ∈ U ∩ V, fderiv ℝ psiP z = fderiv ℝ psiQ z)
    (x : Coordinates) (hx : x ∈ U ∩ V) :
    ∃ r : ℝ, 0 < r ∧ Metric.ball x r ⊆ U ∩ V ∧
      ∀ z ∈ Metric.ball x r, psiP z-psiQ z = psiP x-psiQ x := by
  obtain ⟨r,hr,hsub⟩ := Metric.isOpen_iff.mp (hU.inter hV) x hx
  have hdp : DifferentiableOn ℝ psiP (Metric.ball x r) :=
    hP.mono (hsub.trans inter_subset_left)
  have hdq : DifferentiableOn ℝ psiQ (Metric.ball x r) :=
    hQ.mono (hsub.trans inter_subset_right)
  have hz : (Metric.ball x r).EqOn (fderiv ℝ (fun z => psiP z-psiQ z)) 0 := by
    intro z hz
    change fderiv ℝ (fun z => psiP z-psiQ z) z = 0
    rw [fderiv_fun_sub (hdp.differentiableAt (Metric.isOpen_ball.mem_nhds hz))
      (hdq.differentiableAt (Metric.isOpen_ball.mem_nhds hz)),hgrad z (hsub hz),sub_self]
  refine ⟨r,hr,hsub,?_⟩
  intro z hz'
  exact Metric.isOpen_ball.is_const_of_fderiv_eq_zero
    (convex_ball x r).isPreconnected (hdp.sub hdq) hz hz' (Metric.mem_ball_self hr)

/-- The only pointwise coefficient equality is obtained AFTER choosing
continuous representatives of the same original AE field. -/
theorem rootPhaseReadout_eqOn_of_ae
    (U : Set Coordinates) (hU : IsOpen U) (delta : ℝ)
    (aP aQ bP bQ : Fin 3 → Fin 3 → Coordinates → ℝ)
    (hP : ∀ c i, aP c i =ᵐ[volume.restrict U] bP c i)
    (hQ : ∀ c i, aQ c i =ᵐ[volume.restrict U] bQ c i)
    (hcP : ∀ c i, ContinuousOn (bP c i) U)
    (hcQ : ∀ c i, ContinuousOn (bQ c i) U)
    (hraw : ∀ c i x, x ∈ U →
      aP c i x = rootPhaseRotate delta (fun d => aQ d i x) c) :
    ∀ c i x, x ∈ U →
      bP c i x = rootPhaseRotate delta (fun d => bQ d i x) c := by
  intro c i
  have hq : ∀ᵐ x ∂volume.restrict U, ∀ d : Fin 3, aQ d i x = bQ d i x :=
    eventually_all.mpr (fun d => hQ d i)
  have he : bP c i =ᵐ[volume.restrict U]
      (fun x => rootPhaseRotate delta (fun d => bQ d i x) c) := by
    filter_upwards [hP c i,hq,ae_restrict_mem hU.measurableSet] with x hp hqx hx
    rw [← hp,hraw c i x hx]
    exact congrArg (fun v : Fin 3 → ℝ => rootPhaseRotate delta v c) (funext hqx)
  exact Measure.eqOn_open_of_ae_eq he hU (hcP c i)
    (rootPhaseRotate_continuousOn U delta (fun d => bQ d i) (fun d => hcQ d i) c)

/-- Equality of the actual derivatives gives an affine transition on this
one connected overlap. The original coefficients need only be C0. -/
theorem rootPhasePotential_affineOn
    (U : Set Coordinates) (hU : IsOpen U) (hconn : IsPreconnected U)
    (delta : ℝ) (bP bQ : Fin 3 → Fin 3 → Coordinates → ℝ)
    (FP FQ : Fin 3 → Coordinates → ℝ)
    (hP : ∀ c x, x ∈ U → HasFDerivAt (FP c) (modelCoordinateCovector (bP c) x) x)
    (hQ : ∀ c x, x ∈ U → HasFDerivAt (FQ c) (modelCoordinateCovector (bQ c) x) x)
    (hrel : ∀ c i x, x ∈ U →
      bP c i x = rootPhaseRotate delta (fun d => bQ d i x) c)
    (x0 : Coordinates) (hx0 : x0 ∈ U) :
    ∀ c x, x ∈ U →
      FP c x-rootPhaseRotate delta (fun d => FQ d x) c =
        FP c x0-rootPhaseRotate delta (fun d => FQ d x0) c := by
  have hrot (c : Fin 3) (x : Coordinates) (hx : x ∈ U) :
      HasFDerivAt (fun y => rootPhaseRotate delta (fun d => FQ d y) c)
        (modelCoordinateCovector (fun i y => rootPhaseRotate delta (fun d => bQ d i y) c) x) x := by
    rw [rootPhaseRotate_modelCoordinateCovector]
    fin_cases c
    · exact hQ 0 x hx
    · exact ((hQ 1 x hx).const_mul (Real.cos (2*delta))).sub
        ((hQ 2 x hx).const_mul (Real.sin (2*delta)))
    · exact ((hQ 1 x hx).const_mul (Real.sin (2*delta))).add
        ((hQ 2 x hx).const_mul (Real.cos (2*delta)))
  have hd (c : Fin 3) (x : Coordinates) (hx : x ∈ U) :
      modelCoordinateCovector (bP c) x =
        modelCoordinateCovector (fun i y => rootPhaseRotate delta (fun d => bQ d i y) c) x := by
    ext v
    simp only [modelCoordinateCovector,coordinateCovector,ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,
      ContinuousLinearEquiv.symm_apply_apply]
    apply Finset.sum_congr rfl
    intro i hi
    rw [hrel c i x hx]
  have hz (c : Fin 3) (x : Coordinates) (hx : x ∈ U) :
      HasFDerivAt (fun y => FP c y-rootPhaseRotate delta (fun d => FQ d y) c)
        (0 : Coordinates →L[ℝ] ℝ) x := by
    have h := (hP c x hx).sub (hrot c x hx)
    rw [hd c x hx,sub_self] at h
    exact h
  intro c x hx
  exact hU.is_const_of_fderiv_eq_zero hconn
    (fun y hy => (hz c y hy).differentiableAt.differentiableWithinAt)
    (fun y hy => (hz c y hy).fderiv) hx hx0

#print axioms rootPhaseRotate_add
#print axioms rootPhaseRotate_continuousOn
#print axioms rootPhaseRotate_modelCoordinateCovector
#print axioms exists_sameGradientPhaseBall
#print axioms rootPhaseReadout_eqOn_of_ae
#print axioms rootPhasePotential_affineOn
end KnotHolonomy.ContractRevision20261031.FixedRootAffineOverlap
end
