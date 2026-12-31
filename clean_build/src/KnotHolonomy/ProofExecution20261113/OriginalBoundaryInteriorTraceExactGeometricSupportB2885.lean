import KnotHolonomy.ProofExecution20261113.OriginalBoundaryHolonomyToriHaveTheirActualConeSheetTranspose
import Mathlib.MeasureTheory.Integral.Prod
import KnotHolonomy.ProofExecution20261113.OriginalSU2WeakGaugeRowsHaveTheirActualMatrixAlgebra
import KnotHolonomy.ProofExecution20261113.OriginalBoundarySignedAtomsAndFinitePerturbationsAreBanachSmooth
import KnotHolonomy.ProofExecution20261113.OriginalBoundaryHolonomyFiniteGradientHasItsActualCompactSupport
import KnotHolonomy.ProofExecution20261113.OriginalBoundaryHolonomyToriHaveTheirActualSmoothPeriodIntegral
import KnotHolonomy.Dots.Development.HolonomyPerturbation.CurveGauge
import KnotHolonomy.Dots.Development.SphereIntegration.PatchedConeCoframeRegularity
import KnotHolonomy.Dots.Development.SphereIntegration.PatchedConeOrthonormalFrame
import KnotHolonomy.FullContracts20261013.CobordismPerturbationData
import KnotHolonomy.ProofExecution20261113.OriginalBoundaryIntrinsicGeneratorHasItsActualJointCoefficientPaths
import KnotHolonomy.Dots.Development.HolonomyPerturbation.GlobalTransport
import KnotHolonomy.Dots.Development.FlatCorrespondence.MatrixODEInvariants
import Mathlib.Geometry.Manifold.PartitionOfUnity
import KnotHolonomy.Dots.Development.HolonomyPerturbation.SmoothVariation
import KnotHolonomy.ProofExecution20261113.OriginalBoundarySignedHolonomyAtomHasItsActualBanachDerivative
import KnotHolonomy.Dots.Development.FlatCorrespondence.MatrixPathIntegral

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
open Set Filter Function MeasureTheory Matrix
open scoped Topology Manifold ContDiff Matrix Matrix.Norms.Elementwise BigOperators
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.FullContracts20261013.FloerPerturbations
open KnotHolonomy.ProofExecution20261113.OriginalSU2WeakGaugeRowsHaveTheirActualMatrixAlgebra
open KnotHolonomy.Dots.Development.BoundaryTransport
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
attribute [local instance] LieRing.ofAssociativeRing

namespace KnotHolonomy.ProofExecution20261113.OriginalBoundaryInteriorSignedTraceAtomHasItsActualSmoothPhysicalGradient

/-- Native class observable: half of the real trace, not the full trace.
This normalization cancels the half in the prescribed trace pairing exactly. -/
def actualHalfRealTrace : Matrix2 →L[ℝ] ℝ :=
  (1 / 2 : ℝ) • Complex.reCLM.comp
    ((Matrix.traceLinearMap (Fin 2) ℂ ℂ).restrictScalars ℝ).toContinuousLinearMap

@[simp] theorem actualHalfRealTrace_apply (M : Matrix2) :
    actualHalfRealTrace M = (1/2 : ℝ) * (Matrix.trace M).re := rfl

/-- The original arity-one smooth conjugation-invariant class. -/
def actualNativeHalfTraceClass : IntrinsicClassFunction 1 where
  scalar := fun U => actualHalfRealTrace (U 0 : Matrix2)
  smooth := by
    intro n p hp
    exact actualHalfRealTrace.contDiff.comp ((contDiff_apply ℝ Matrix2 (0 : Fin 1)).comp hp)
  invariant := by
    intro g U
    change actualHalfRealTrace ((g : Matrix2) * (U 0 : Matrix2) * ((g⁻¹ : SU2) : Matrix2)) =
      actualHalfRealTrace (U 0 : Matrix2)
    have hg : ((g⁻¹ : SU2) : Matrix2) * (g : Matrix2) = 1 := by
      change ((g⁻¹ * g : SU2) : Matrix2) = ((1 : SU2) : Matrix2)
      rw [inv_mul_cancel]
    rw [actualHalfRealTrace_apply, actualHalfRealTrace_apply,
      Matrix.trace_mul_comm ((g : Matrix2) * (U 0 : Matrix2)) ((g⁻¹ : SU2) : Matrix2),
      ← mul_assoc, hg, one_mul]

/-- This is the very original intrinsic generator with its supplied signed,
normalized disk form. The support property is not baked into a surrogate value. -/
def actualNativeInteriorTraceAtom {K : Representative} (q : IntrinsicTori K 1)
    (ρ : IntrinsicDiskForm) : IntrinsicGenerator K where
  arity := 1
  arity_pos := by decide
  tori := q
  class_function := actualNativeHalfTraceClass
  disk_density := ρ

theorem actualNativeInteriorTraceAtom_reads_original_class {K : Representative}
    (q : IntrinsicTori K 1) (ρ : IntrinsicDiskForm)
    (U : Fin 1 → SU2) :
    (actualNativeInteriorTraceAtom q ρ).class_function.scalar U =
      (1/2 : ℝ) * (Matrix.trace ((U 0 : SU2) : Matrix2)).re :=
  actualHalfRealTrace_apply _

/-- Exact coherent original skew-trace projection as a real operator. -/
theorem actualNativeSkewTraceRealOperator :
    ∃ P : Matrix2 →L[ℝ] Matrix2, (∀ M, P M = skewTracePart M) ∧
      ∀ M, star (P M) = -(P M) ∧ Matrix.trace (P M) = 0 := by
  obtain ⟨read, project, _, hproj, _, hRange⟩ :=
    the_actual_adjoint_matrix_read_has_its_skew_trace_projection
  refine ⟨read.comp project, hproj, ?_⟩
  intro M
  have hx : (read (project M)) ∈ Set.range read := ⟨project M, rfl⟩
  rw [hRange] at hx
  exact hx

private theorem actualTraceStarLeft_on_skew (M X : Matrix2)
    (hX : star X = -X) :
    (Matrix.trace (star M * X)).re = - (Matrix.trace (M * X)).re := by
  have hs : Matrix.trace (star (M * X)) = star (Matrix.trace (M * X)) :=
    Matrix.trace_conjTranspose (M * X)
  have hr : (Matrix.trace (star (M * X))).re = (Matrix.trace (M * X)).re := by
    rw [hs]
    exact Complex.conj_re _
  rw [star_mul, hX, neg_mul, Matrix.trace_neg, Complex.neg_re] at hr
  rw [Matrix.trace_mul_comm (star M) X, ← hr, neg_neg]

/-- A skew trace-free original tangent sees precisely the physical adjoint
part of a matrix. No tracelessness of the holonomy itself is assumed. -/
theorem actualNativeSkewTraceProjection_preserves_original_pairing
    (M X : Matrix2) (hX : star X = -X) (htr : Matrix.trace X = 0) :
    -(1 / 2 : ℝ) * (Matrix.trace (skewTracePart M * X)).re =
      -(1 / 2 : ℝ) * (Matrix.trace (M * X)).re := by
  have hSkew : (Matrix.trace (skewPart M * X)).re = (Matrix.trace (M * X)).re := by
    rw [skewPart, Matrix.smul_mul, Matrix.sub_mul, Matrix.trace_smul, Matrix.trace_sub]
    change ((1/2 : ℂ) * (Matrix.trace (M * X) - Matrix.trace (star M * X))).re = _
    rw [Complex.mul_re, Complex.sub_re, actualTraceStarLeft_on_skew M X hX]
    norm_num <;> ring
  rw [skewTracePart, Matrix.sub_mul, Matrix.smul_mul, one_mul, Matrix.trace_sub,
    Matrix.trace_smul, htr, smul_zero, sub_zero, hSkew]

example : ∀ (K : Representative) (q : IntrinsicTori K 1)
    (ρ : IntrinsicDiskForm) (U : Fin 1 → SU2),
    (actualNativeInteriorTraceAtom q ρ).class_function.scalar U =
      (1/2 : ℝ) * (Matrix.trace ((U 0 : SU2) : Matrix2)).re :=
  fun _ => actualNativeInteriorTraceAtom_reads_original_class

example : ∃ P : Matrix2 →L[ℝ] Matrix2, (∀ M, P M = skewTracePart M) ∧
      ∀ M, star (P M) = -(P M) ∧ Matrix.trace (P M) = 0 :=
  actualNativeSkewTraceRealOperator

example : ∀ (M X : Matrix2), star X = -X → Matrix.trace X = 0 →
    -(1 / 2 : ℝ) * (Matrix.trace (skewTracePart M * X)).re =
      -(1 / 2 : ℝ) * (Matrix.trace (M * X)).re :=
  actualNativeSkewTraceProjection_preserves_original_pairing

#print axioms actualNativeInteriorTraceAtom_reads_original_class
#print axioms actualNativeSkewTraceRealOperator
#print axioms actualNativeSkewTraceProjection_preserves_original_pairing

end KnotHolonomy.ProofExecution20261113.OriginalBoundaryInteriorSignedTraceAtomHasItsActualSmoothPhysicalGradient


noncomputable section
set_option autoImplicit false
open KnotHolonomy.Family.KnotComplement (Complement)
open KnotHolonomy.Dots.Development.HolonomyPerturbation
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Dots.Development.GaugeGeometry
open private slice_tangent from
  KnotHolonomy.ProofExecution20261113.OriginalBoundaryIntrinsicGeneratorHasItsActualJointCoefficientPaths

namespace KnotHolonomy.ProofExecution20261113.OriginalBoundaryInteriorSignedTraceAtomHasItsActualSmoothPhysicalGradient

local notation "D3" => ℝ × ℂ
local notation "J3" => 𝓘(ℝ, D3)

/-- The actual coefficient of the supplied original spatial tangent matrix
form on its immersed solid torus. Outside the closed disk no smoothness is
asserted or used. -/
def actualInteriorCurveCoefficient {K : Representative} (q : IntrinsicTori K 1)
    (A : SmoothConnection K) (x : D3) : Matrix2 :=
  A.val (q.curve 0 x.2 x.1) (realCurveTangent (𝓡 3) (q.curve 0 x.2) x.1)

theorem actualPhysicalJointCoefficient_contDiffOn {K : Representative}
    (q : IntrinsicTori K 1) (A : SmoothConnection K) :
    ContDiffOn ℝ ∞ (actualInteriorCurveCoefficient q A)
      ((Set.univ : Set ℝ) ×ˢ Metric.ball (0 : ℂ) 1) := by
  let X := (Set.univ : Set ℝ) ×ˢ Metric.ball (0 : ℂ) 1
  have hOpen : IsOpen X := isOpen_univ.prod Metric.isOpen_ball
  have hDisk (x : D3) (hx : x ∈ X) : ‖x.2‖ ≤ 1 := by
    have h : x.2 ∈ Metric.ball (0 : ℂ) 1 := hx.2
    exact (by simpa only [Metric.mem_ball, dist_zero_right] using h : ‖x.2‖ < 1).le
  have hQ (x : D3) (hx : x ∈ X) :
      ContMDiffAt J3 (𝓡 3) ∞ (q.q 0) x :=
    q.smooth_at 0 x.1 x.2 (hDisk x hx)
  have hQOn : ContMDiffOn J3 (𝓡 3) ∞ (q.q 0) X :=
    fun x hx => (hQ x hx).contMDiffWithinAt
  let lift (x : D3) : TangentBundle J3 D3 :=
    ⟨x, (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm (1, 0)⟩
  have hLift : ContMDiff J3 (ModelWithCorners.tangent J3) ∞ lift :=
    contMDiff_vectorSpace_iff_contDiff.mpr contDiff_const
  have hWithin : ContMDiffOn J3 (𝓡 3).tangent ∞
      (tangentMapWithin J3 (𝓡 3) (q.q 0) X ∘ lift) X := by
    exact (hQOn.contMDiffOn_tangentMapWithin (by simp) hOpen.uniqueMDiffOn).comp
      hLift.contMDiffOn (fun _ hx => hx)
  have hT : ContMDiffOn J3 (𝓡 3).tangent ∞
      (tangentMap J3 (𝓡 3) (q.q 0) ∘ lift) X := by
    apply hWithin.congr
    intro x hx
    exact (tangentMapWithin_eq_tangentMap (p := lift x) (hOpen.uniqueMDiffOn x hx)
      ((hQ x hx).mdifferentiableAt (by simp))).symm
  have hEval := A.2.2.comp_contMDiffOn hT
  apply contMDiffOn_iff_contDiffOn.mp
  refine hEval.congr ?_
  intro x hx
  change A.val (q.curve 0 x.2 x.1) (realCurveTangent (𝓡 3) (q.curve 0 x.2) x.1) =
    A.val (q.q 0 x)
      (mfderiv J3 (𝓡 3) (q.q 0) x ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm (1,0)))
  exact congrArg (A.val (q.q 0 x))
    (slice_tangent q 0 x.1 ⟨x.2,hDisk x hx⟩)

private theorem shift_native_curve_tangent {K : Representative}
    (γ : ℝ → Complement K) (hγ : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ γ) (r t : ℝ) :
    realCurveTangent (𝓡 3) (fun u => γ (r+u)) t =
      realCurveTangent (𝓡 3) γ (r+t) := by
  let f : ℝ → ℝ := fun u => r+u
  have hf : HasFDerivAt f (ContinuousLinearMap.id ℝ ℝ) t :=
    (hasFDerivAt_id t).const_add r
  change mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (γ ∘ f) t
    ((NormedSpace.fromTangentSpace (𝕜 := ℝ) t).symm 1) = _
  rw [mfderiv_comp t (hγ.mdifferentiableAt (by simp)) hf.hasMFDerivAt.mdifferentiableAt,
    hf.hasMFDerivAt.mfderiv]
  rfl

theorem actualOriginalCoefficient_is_periodic {K : Representative}
    (q : IntrinsicTori K 1) (A : SmoothConnection K)
    (z : ℂ) (hz : ‖z‖ ≤ 1) :
    Function.Periodic (fun t : ℝ => actualInteriorCurveCoefficient q A (t,z)) 1 := by
  intro t
  let γ := q.curve 0 z
  let γ₁ : ℝ → Complement K := fun u => γ (1+u)
  have hb : γ₁ = γ := by
    funext u
    change q.q 0 (1+u,z) = q.q 0 (u,z)
    rw [add_comm]
    exact q.periodic 0 u z hz
  have h := congrArg (A.val (γ (1+t))) (shift_native_curve_tangent γ (q.curve_smooth 0 z hz) 1 t)
  change A.val (γ₁ t) (realCurveTangent (𝓡 3) γ₁ t) =
    A.val (γ (1+t)) (realCurveTangent (𝓡 3) γ (1+t)) at h
  rw [hb] at h
  exact (congrArg (fun r : ℝ => actualInteriorCurveCoefficient q A (r,z)) (add_comm t 1)).trans h.symm

example : ∀ (K : Representative) (q : IntrinsicTori K 1) (A : SmoothConnection K),
    ContDiffOn ℝ ∞ (actualInteriorCurveCoefficient q A)
      ((Set.univ : Set ℝ) ×ˢ Metric.ball (0 : ℂ) 1) :=
  fun _ => actualPhysicalJointCoefficient_contDiffOn

example : ∀ (K : Representative) (q : IntrinsicTori K 1) (A : SmoothConnection K)
    (z : ℂ), ‖z‖ ≤ 1 →
    Function.Periodic (fun t : ℝ => actualInteriorCurveCoefficient q A (t,z)) 1 :=
  fun _ => actualOriginalCoefficient_is_periodic

#print axioms actualPhysicalJointCoefficient_contDiffOn
#print axioms actualOriginalCoefficient_is_periodic

end KnotHolonomy.ProofExecution20261113.OriginalBoundaryInteriorSignedTraceAtomHasItsActualSmoothPhysicalGradient

noncomputable section
open Set Function Filter
open scoped Matrix Matrix.Norms.Elementwise unitInterval
open KnotHolonomy.Dots.Development.HolonomyPerturbation
open KnotHolonomy.Dots.Development.FlatCorrespondence
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.BoundaryTransport

namespace KnotHolonomy.ProofExecution20261113.OriginalBoundaryInteriorSignedTraceAtomHasItsActualSmoothPhysicalGradient

/-- The coefficient of the same running holonomy launched at time r; a
positive time orientation is kept. The interval is exactly the original unit I. -/
def actualShiftedNativeMatrixPath (B : ℝ → Matrix2) (hB : Continuous B) (r : ℝ) :
    MatrixTimePath :=
  ⟨fun t => B (r+(t : ℝ)), hB.comp (continuous_const.add continuous_subtype_val)⟩

theorem actualShiftedNativeMatrixPath_mem (B : ℝ → Matrix2) (hB : Continuous B)
    (hSu : ∀ t, B t ∈ su2) (r : ℝ) :
    ∀ t, actualShiftedNativeMatrixPath B hB r t ∈ su2 := fun t => hSu _

def actualRebasedMatrixHolonomy (B : ℝ → Matrix2) (hB : Continuous B)
    (hSu : ∀ t, B t ∈ su2) (r : ℝ) : Matrix2 :=
  (nonflatMatrixHolonomy (actualShiftedNativeMatrixPath B hB r)
    (actualShiftedNativeMatrixPath_mem B hB hSu r) : Matrix2)

private theorem actualNativeMatrixHolonomy_congr (B C : MatrixTimePath)
    (hB : ∀ t, B t ∈ su2) (hC : ∀ t, C t ∈ su2) (h : B = C) :
    (nonflatMatrixHolonomy B hB : Matrix2) = (nonflatMatrixHolonomy C hC : Matrix2) := by
  subst C
  rfl

theorem actualRebasedMatrixHolonomy_periodic (B : ℝ → Matrix2) (hB : Continuous B)
    (hSu : ∀ t, B t ∈ su2) (hper : Function.Periodic B 1) :
    Function.Periodic (actualRebasedMatrixHolonomy B hB hSu) 1 := by
  intro t
  have hEq : actualShiftedNativeMatrixPath B hB (t+1) =
      actualShiftedNativeMatrixPath B hB t := by
    apply ContinuousMap.ext
    intro a
    change B ((t+1)+(a : ℝ)) = B (t+(a : ℝ))
    rw [show (t+1)+(a : ℝ) = (t+(a : ℝ))+1 by ring]
    exact hper _
  unfold actualRebasedMatrixHolonomy
  exact actualNativeMatrixHolonomy_congr _ _
    (actualShiftedNativeMatrixPath_mem B hB hSu (t+1))
    (actualShiftedNativeMatrixPath_mem B hB hSu t) hEq

/-- Stock negative chronological ODE used on the true doubled interval by
linear time scaling. It is not set to a surrogate outside the unit interval. -/
private def actualDoubleNativeMatrixPath (B : ℝ → Matrix2) (hB : Continuous B) :
    MatrixTimePath :=
  ⟨fun t => (2 : ℝ) • B (2 * (t : ℝ)), by
    have h : Continuous (fun t : I => B ((2 : ℝ) * (t : ℝ))) :=
      hB.comp (continuous_const.mul continuous_subtype_val)
    exact h.const_smul (2 : ℝ)⟩

private theorem actualDoubleNativeMatrixPath_mem (B : ℝ → Matrix2) (hB : Continuous B)
    (hSu : ∀ t, B t ∈ su2) :
    ∀ t, actualDoubleNativeMatrixPath B hB t ∈ su2 := by
  intro t
  change (2 : ℝ) • B (2 * (t : ℝ)) ∈ su2
  exact su2.smul_mem (2 : ℝ) (hSu _)

private def actualDoubleChronologicalTransport (B : ℝ → Matrix2) (hB : Continuous B)
    (hSu : ∀ t, B t ∈ su2) (r : ℝ) : Matrix2 :=
  nonflatMatrixTransport (actualDoubleNativeMatrixPath B hB)
    (actualDoubleNativeMatrixPath_mem B hB hSu) (r/2)

private theorem actualDoubleChronologicalTransport_init (B : ℝ → Matrix2)
    (hB : Continuous B) (hSu : ∀ t, B t ∈ su2) :
    actualDoubleChronologicalTransport B hB hSu 0 = 1 := by
  simp [actualDoubleChronologicalTransport]

private theorem actualDoubleChronologicalTransport_deriv (B : ℝ → Matrix2)
    (hB : Continuous B) (hSu : ∀ t, B t ∈ su2) {r : ℝ}
    (hr : r ∈ Icc (0:ℝ) 2) :
    HasDerivWithinAt (actualDoubleChronologicalTransport B hB hSu)
      (-(B r * actualDoubleChronologicalTransport B hB hSu r))
      (Icc (0:ℝ) 2) r := by
  let b := actualDoubleNativeMatrixPath B hB
  let hb := actualDoubleNativeMatrixPath_mem B hB hSu
  have hmaps : MapsTo (fun t : ℝ => t/2) (Icc (0:ℝ) 2) (Icc (0:ℝ) 1) := by
    intro t ht
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hOuter := nonflatMatrixTransport_hasDerivWithinAt b hb (hmaps hr)
  have hInner : HasDerivWithinAt (fun t : ℝ => t/2) (1/2 : ℝ) (Icc (0:ℝ) 2) r :=
    ((hasDerivAt_id r).div_const 2).hasDerivWithinAt
  have h := hOuter.scomp r hInner hmaps
  let τ : I := ⟨r/2,hmaps hr⟩
  have he : matrixTimeExtend b (r/2) = (2 : ℝ) • B (2*(r/2)) :=
    matrixTimeExtend_coe b τ
  change HasDerivWithinAt (actualDoubleChronologicalTransport B hB hSu)
    ((1/2 : ℝ) • (-(matrixTimeExtend b (r/2) *
       actualDoubleChronologicalTransport B hB hSu r))) (Icc (0:ℝ) 2) r at h
  rw [he] at h
  have htime : (2 : ℝ)*(r/2) = r := by ring
  have hscalar : (1/2 : ℝ) * 2 = 1 := by norm_num
  rw [htime, Matrix.smul_mul, ← smul_neg, smul_smul,hscalar,one_smul] at h
  exact h

private theorem actualDoubleChronologicalTransport_unitary (B : ℝ → Matrix2)
    (hB : Continuous B) (hSu : ∀ t, B t ∈ su2) {r : ℝ}
    (hr : r ∈ Icc (0:ℝ) 2) : actualDoubleChronologicalTransport B hB hSu r ∈ SU2 :=
  nonflatMatrixTransport_mem_SU2 (actualDoubleNativeMatrixPath B hB)
    (actualDoubleNativeMatrixPath_mem B hB hSu)
    ⟨by linarith [hr.1], by linarith [hr.2]⟩

private theorem actualNativeShiftedTransport_reads_double {B : ℝ → Matrix2} (hB : Continuous B)
    (hSu : ∀ t, B t ∈ su2) {r : ℝ} (hr : r ∈ Icc (0:ℝ) 1)
    {τ : ℝ} (hτ : τ ∈ Icc (0:ℝ) 1) :
    nonflatMatrixTransport (actualShiftedNativeMatrixPath B hB r)
      (actualShiftedNativeMatrixPath_mem B hB hSu r) τ =
      actualDoubleChronologicalTransport B hB hSu (r+τ) *
        (actualDoubleChronologicalTransport B hB hSu r)ᴴ := by
  let U := actualDoubleChronologicalTransport B hB hSu
  let T : ℝ → Matrix2 := fun s => U (r+s) * (U r)ᴴ
  have hr2 : r ∈ Icc (0:ℝ) 2 := ⟨hr.1, by linarith [hr.2]⟩
  have hMap : MapsTo (fun s : ℝ => r+s) (Icc (0:ℝ) 1) (Icc (0:ℝ) 2) := by
    intro s hs
    exact ⟨by linarith [hr.1,hs.1], by linarith [hr.2,hs.2]⟩
  have hUU : U r * (U r)ᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp
    ((Matrix.mem_specialUnitaryGroup_iff.mp (actualDoubleChronologicalTransport_unitary B hB hSu hr2)).1)
  have h0 : T 0 = 1 := by simpa only [T,add_zero] using hUU
  have hDiff (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) :
      HasDerivWithinAt T
        (-(matrixTimeExtend (actualShiftedNativeMatrixPath B hB r) s * T s))
        (Icc (0:ℝ) 1) s := by
    have hU := actualDoubleChronologicalTransport_deriv B hB hSu (hMap hs)
    have hShift : HasDerivWithinAt (fun x : ℝ => r+x) (1 : ℝ) (Icc (0:ℝ) 1) s :=
      ((hasDerivAt_id s).const_add r).hasDerivWithinAt
    have hV : HasDerivWithinAt (fun t : ℝ => U (r+t)) (-(B (r+s) * U (r+s))) (Icc (0:ℝ) 1) s := by
      simpa only [one_smul,Function.comp_def] using hU.scomp s hShift hMap
    have hR : HasDerivWithinAt (fun _ : ℝ => (U r)ᴴ) 0 (Icc (0:ℝ) 1) s :=
      (hasDerivAt_const s ((U r)ᴴ)).hasDerivWithinAt
    have h := matrix_hasDerivWithinAt_mul hV hR
    let t₀ : I := ⟨s,hs⟩
    have he : matrixTimeExtend (actualShiftedNativeMatrixPath B hB r) s = B (r+s) :=
      matrixTimeExtend_coe (actualShiftedNativeMatrixPath B hB r) t₀
    rw [he]
    simpa only [T, mul_zero,add_zero,neg_mul,mul_assoc] using h
  exact (nonflatMatrixTransport_unique (actualShiftedNativeMatrixPath B hB r)
    (actualShiftedNativeMatrixPath_mem B hB hSu r) T h0 hDiff hτ).symm

/-- Actual shifted ODE endpoint agrees with the chronological insertion
conjugation on the whole original closed time interval, including both ends. -/
theorem actualOriginalRebasedMatrixHolonomy_is_its_chronological_insertion
    (B : ℝ → Matrix2) (hB : Continuous B) (hSu : ∀ t, B t ∈ su2)
    (hper : Function.Periodic B 1) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) :
    let U := nonflatMatrixTransport (actualShiftedNativeMatrixPath B hB 0)
      (actualShiftedNativeMatrixPath_mem B hB hSu 0)
    actualRebasedMatrixHolonomy B hB hSu s = U s * U 1 * (U s)ᴴ := by
  let U := actualDoubleChronologicalTransport B hB hSu
  have h0 := actualDoubleChronologicalTransport_init B hB hSu
  have hZ (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      nonflatMatrixTransport (actualShiftedNativeMatrixPath B hB 0)
        (actualShiftedNativeMatrixPath_mem B hB hSu 0) t = U t := by
    simpa only [U,zero_add,h0,Matrix.conjTranspose_one,mul_one] using
      actualNativeShiftedTransport_reads_double hB hSu (r:=0) (by norm_num) ht
  have hSame : actualShiftedNativeMatrixPath B hB 1 = actualShiftedNativeMatrixPath B hB 0 := by
    apply ContinuousMap.ext
    intro t
    change B (1+(t:ℝ)) = B (0+(t:ℝ))
    rw [zero_add,add_comm]
    exact hper _
  let P := {p : MatrixTimePath // ∀ t, p t ∈ su2}
  have hSame' : (⟨actualShiftedNativeMatrixPath B hB 1, actualShiftedNativeMatrixPath_mem B hB hSu 1⟩ : P) =
          (⟨actualShiftedNativeMatrixPath B hB 0, actualShiftedNativeMatrixPath_mem B hB hSu 0⟩ : P) :=
    Subtype.ext hSame
  have hTime := congrArg (fun p : P => nonflatMatrixTransport p.val p.property s) hSame'
  have hR : U (1+s) * (U 1)ᴴ = U s :=
    (actualNativeShiftedTransport_reads_double hB hSu (r:=1) (by norm_num) hs).symm.trans
      (hTime.trans (hZ s hs))
  have hOneUnit : (U 1)ᴴ * U 1 = 1 := Matrix.mem_unitaryGroup_iff'.mp
    ((Matrix.mem_specialUnitaryGroup_iff.mp (actualDoubleChronologicalTransport_unitary B hB hSu (r:=1) (by norm_num))).1)
  have hRe : U (s+1) = U s * U 1 := by
    rw [add_comm s (1:ℝ),← hR, mul_assoc,hOneUnit,mul_one]
  change nonflatMatrixTransport (actualShiftedNativeMatrixPath B hB s)
    (actualShiftedNativeMatrixPath_mem B hB hSu s) 1 = _ * _ * _
  rw [actualNativeShiftedTransport_reads_double hB hSu hs (by norm_num)]
  let V := nonflatMatrixTransport (actualShiftedNativeMatrixPath B hB 0)
    (actualShiftedNativeMatrixPath_mem B hB hSu 0)
  change U (s+1) * (U s)ᴴ = V s * V 1 * (V s)ᴴ
  have hVs : V s = U s := hZ s hs
  have hV1 : V 1 = U 1 := hZ 1 (by norm_num)
  rw [hRe,hVs,hV1]

example : ∀ (B : ℝ → Matrix2) (hB : Continuous B) (hSu : ∀ t, B t ∈ su2),
    Function.Periodic B 1 → Function.Periodic (actualRebasedMatrixHolonomy B hB hSu) 1 :=
  actualRebasedMatrixHolonomy_periodic

example : ∀ (B : ℝ → Matrix2) (hB : Continuous B) (hSu : ∀ t, B t ∈ su2),
    Function.Periodic B 1 → ∀ s ∈ Set.Icc (0:ℝ) 1,
    let U := nonflatMatrixTransport (actualShiftedNativeMatrixPath B hB 0)
      (actualShiftedNativeMatrixPath_mem B hB hSu 0)
    actualRebasedMatrixHolonomy B hB hSu s = U s * U 1 * (U s)ᴴ :=
  fun B hB hSu hper _ hs =>
    actualOriginalRebasedMatrixHolonomy_is_its_chronological_insertion B hB hSu hper hs

#print axioms actualRebasedMatrixHolonomy_periodic
#print axioms actualOriginalRebasedMatrixHolonomy_is_its_chronological_insertion

end KnotHolonomy.ProofExecution20261113.OriginalBoundaryInteriorSignedTraceAtomHasItsActualSmoothPhysicalGradient

noncomputable section
open Set Filter Function
open scoped Topology Manifold ContDiff unitInterval
open KnotHolonomy.Dots.Development.HolonomyPerturbation
open KnotHolonomy.ProofExecution20261113.OriginalBoundarySignedAtomsAndFinitePerturbationsAreBanachSmooth
open KnotHolonomy.Family.KnotComplement (Complement)

namespace KnotHolonomy.ProofExecution20261113.OriginalBoundaryInteriorSignedTraceAtomHasItsActualSmoothPhysicalGradient

local notation "D3" => ℝ × ℂ
local notation "J3" => 𝓘(ℝ,D3)

/-- A genuine affine map into the compact interval sup-norm carrier. -/
private def actualCurryConstInterval : D3 →L[ℝ] C(I,D3) :=
  LinearMap.toContinuousLinearMap
    { toFun := ContinuousMap.const I
      map_add' := fun _ _ => by ext t <;> rfl
      map_smul' := fun _ _ => by ext t <;> rfl }

private def actualCurryIntervalCoordinates (x : D3) : C(I,D3) :=
  actualCurryConstInterval x + ⟨fun t => ((t:ℝ),0), continuous_subtype_val.prodMk continuous_const⟩

private theorem actualCurryIntervalCoordinates_apply (x : D3) (t : I) :
    actualCurryIntervalCoordinates x t = (x.1+(t:ℝ),x.2) := by
  change (x.1 + (t:ℝ),x.2 + 0) = (x.1 + (t:ℝ),x.2)
  rw [add_zero]

private theorem actualCurryIntervalCoordinates_contDiff :
    ContDiff ℝ ∞ actualCurryIntervalCoordinates :=
  actualCurryConstInterval.contDiff.add contDiff_const

/-- Local sup-norm currying on the true open disk. A cutoff in the
transverse variable alone leaves the full translated time interval unchanged. -/
private theorem actualNativeShiftedIntervalCurrying
    (F : D3 → Matrix2) (hF : ContDiffOn ℝ ∞ F (Set.univ ×ˢ Metric.ball (0:ℂ) 1))
    (hSu : ∀ x, F x ∈ su2) (x : D3) (hx : ‖x.2‖ < 1) :
    ∃ v : D3 → MatrixTimePath, ContDiff ℝ ∞ v ∧
      (∀ y t, v y t ∈ su2) ∧
      ∀ᶠ y in 𝓝 x, ∀ t : I, v y t = F (y.1+(t:ℝ),y.2) := by
  let D : Set ℂ := Metric.ball (0:ℂ) 1
  have hD : IsOpen D := Metric.isOpen_ball
  let L : Set ℂ := Metric.closedBall 0 ((‖x.2‖+1)/2)
  have hLD : L ⊆ D := by
    intro z hz
    have hle : ‖z‖ ≤ (‖x.2‖+1)/2 := by
      simpa only [L,Metric.mem_closedBall,dist_zero_right] using hz
    exact Metric.mem_ball.mpr (by rw [dist_zero_right]; linarith)
  have hD' : ({x.2} : Set ℂ) ⊆ interior L := by
    rw [singleton_subset_iff]
    apply (interior_maximal (Metric.ball_subset_closedBall :
      Metric.ball (0:ℂ) ((‖x.2‖+1)/2) ⊆ L) Metric.isOpen_ball)
    exact Metric.mem_ball.mpr (by rw [dist_zero_right]; linarith)
  obtain ⟨χ,hχ1,hχ0,_⟩ :=
    exists_contMDiffMap_one_nhds_of_subset_interior 𝓘(ℝ,ℂ) (n:=(⊤ : ENat))
      (isClosed_singleton : IsClosed ({x.2} : Set ℂ)) hD'
  let G : D3 → Matrix2 := fun y => χ y.2 • F y
  have hχ : ContDiff ℝ ∞ (fun z => χ z) := contMDiff_iff_contDiff.mp χ.contMDiff
  have hχloc : ∀ᶠ z in 𝓝 x.2, χ z = 1 := by simpa only [nhdsSet_singleton] using hχ1
  have hsOpen : IsOpen (Set.univ ×ˢ D : Set D3) := isOpen_univ.prod hD
  have hG : ContDiff ℝ ∞ G := by
    rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hy : y.2 ∈ D
    · exact (hχ.comp contDiff_snd).contDiffAt.smul
        ((hF y ⟨mem_univ _,hy⟩).contDiffAt (hsOpen.mem_nhds ⟨mem_univ _,hy⟩))
    · have hyD : y.2 ∈ Lᶜ := fun h => hy (hLD h)
      have h0 : G =ᶠ[𝓝 y] (fun _ : D3 => (0:Matrix2)) := by
        have hc : (fun t : D3 => t.2) ⁻¹' Lᶜ ∈ 𝓝 y :=
          continuous_snd.continuousAt.preimage_mem_nhds
            ((Metric.isClosed_closedBall : IsClosed L).isOpen_compl.mem_nhds hyD)
        filter_upwards [hc] with z hz
        simp [G,hχ0 z.2 hz]
      exact (contDiffAt_const : ContDiffAt ℝ ∞ (fun _ : D3 => (0:Matrix2)) y).congr_of_eventuallyEq h0
  let v : D3 → MatrixTimePath := compactPostcomposeMap (T:=I) G hG.continuous ∘ actualCurryIntervalCoordinates
  letI : ProperSpace D3 := FiniteDimensional.proper ℝ D3
  have hv : ContDiff ℝ ∞ v :=
    (the_actual_compact_field_postcomposition_is_banach_smooth (T:=I) G hG).1.comp
      actualCurryIntervalCoordinates_contDiff
  refine ⟨v,hv,?_,?_⟩
  · intro y t
    exact su2.smul_mem _ (hSu _)
  · have hsnd : ContinuousAt (fun y : D3 => y.2) x := continuous_snd.continuousAt
    have hc : ∀ᶠ y : D3 in 𝓝 x, χ y.2 = 1 := hsnd hχloc
    filter_upwards [hc] with y hy t
    change G (actualCurryIntervalCoordinates y t) = _
    simp only [G,actualCurryIntervalCoordinates_apply,hy,one_smul]

end KnotHolonomy.ProofExecution20261113.OriginalBoundaryInteriorSignedTraceAtomHasItsActualSmoothPhysicalGradient

noncomputable section
open Set Filter Function
open scoped Topology Manifold ContDiff unitInterval
open KnotHolonomy.Dots.Development.HolonomyPerturbation
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Family
open KnotHolonomy.Family.KnotComplement (Complement)

namespace KnotHolonomy.ProofExecution20261113.OriginalBoundaryInteriorSignedTraceAtomHasItsActualSmoothPhysicalGradient

local notation "D3" => ℝ × ℂ

private theorem actualInteriorSliceCoefficient_continuous {K : Representative}
    (q : IntrinsicTori K 1) (A : SmoothConnection K) (z : ℂ) (hz : ‖z‖ ≤ 1) :
    Continuous (fun t : ℝ => actualInteriorCurveCoefficient q A (t,z)) := by
  let γ := q.curve 0 z
  have hγ : ContMDiff 𝓘(ℝ,ℝ) (𝓡 3) ∞ γ := q.curve_smooth 0 z hz
  let v : ℝ → TangentBundle 𝓘(ℝ,ℝ) ℝ :=
    fun t => ⟨t,(NormedSpace.fromTangentSpace (𝕜:=ℝ) t).symm 1⟩
  have hv : ContMDiff 𝓘(ℝ,ℝ) (ModelWithCorners.tangent 𝓘(ℝ,ℝ)) ∞ v :=
    contMDiff_vectorSpace_iff_contDiff.mpr contDiff_const
  exact (A.2.2.comp ((hγ.contMDiff_tangentMap (by simp)).comp hv)).continuous

def actualOriginalInteriorRebasedHolonomy {K : Representative} (q : IntrinsicTori K 1)
    (A : SmoothConnection K) (x : D3) : Matrix2 :=
  if h : ‖x.2‖ ≤ 1 then
    actualRebasedMatrixHolonomy (fun t => actualInteriorCurveCoefficient q A (t,x.2))
      (actualInteriorSliceCoefficient_continuous q A x.2 h) (fun t => A.2.1 _ _) x.1
  else 0

theorem actualOriginalInteriorRebasedHolonomy_reads_actual_curve {K : Representative}
    (q : IntrinsicTori K 1) (A : SmoothConnection K) (x : D3) (hx : ‖x.2‖ ≤ 1) :
    let γ := fun r : ℝ => q.curve 0 x.2 (x.1+r)
    let hγ := (q.curve_smooth 0 x.2 hx).comp
      ((contDiff_const.add contDiff_id).contMDiff : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) ∞ (fun r : ℝ => x.1+r))
    actualOriginalInteriorRebasedHolonomy q A x =
      (curveHolonomy (𝓡 3) A.val A.2.1 A.2.2 γ hγ : Matrix2) := by
  dsimp only
  rw [actualOriginalInteriorRebasedHolonomy,dite_eq_left hx]
  unfold actualRebasedMatrixHolonomy curveHolonomy
  let γ := q.curve 0 x.2
  have hΓ : ContMDiff 𝓘(ℝ,ℝ) (𝓡 3) ∞ γ := q.curve_smooth 0 x.2 hx
  let hShift := hΓ.comp
    ((contDiff_const.add contDiff_id).contMDiff : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) ∞ (fun r : ℝ => x.1+r))
  let C := curveCoefficientPath (𝓡 3) A.val A.2.2 (fun r : ℝ => γ (x.1+r)) hShift
  let B := actualShiftedNativeMatrixPath (fun t => actualInteriorCurveCoefficient q A (t,x.2))
    (actualInteriorSliceCoefficient_continuous q A x.2 hx) x.1
  have he : B = C := by
    apply ContinuousMap.ext
    intro r
    change
      A.val (γ (x.1+(r:ℝ))) (realCurveTangent (𝓡 3) γ (x.1+(r:ℝ))) =
        A.val (γ (x.1+(r:ℝ)))
          (realCurveTangent (𝓡 3) (fun s => γ (x.1+s)) (r:ℝ))
    exact (congrArg (A.val (γ (x.1+(r:ℝ)))) (shift_native_curve_tangent γ hΓ x.1 r)).symm
  exact actualNativeMatrixHolonomy_congr B C (fun t => A.2.1 _ _) (fun t => A.2.1 _ _) he

theorem actualOriginalInteriorRebasedHolonomy_contDiffOn {K : Representative}
    (q : IntrinsicTori K 1) (A : SmoothConnection K) :
    ContDiffOn ℝ ∞ (actualOriginalInteriorRebasedHolonomy q A)
      (Set.univ ×ˢ Metric.ball (0:ℂ) 1) := by
  intro x hx
  have hx' : ‖x.2‖ < 1 := by simpa only [Metric.mem_ball,dist_zero_right] using hx.2
  obtain ⟨v,hv,hsu,he⟩ := actualNativeShiftedIntervalCurrying
    (actualInteriorCurveCoefficient q A) (actualPhysicalJointCoefficient_contDiffOn q A)
    (fun x => A.2.1 _ _) x hx'
  have hLocal := nonflatMatrixHolonomy_contDiffAt v hsu (x:=x) hv.contDiffAt
  apply (hLocal.congr_of_eventuallyEq ?_).contDiffWithinAt
  have hd : ∀ᶠ y : D3 in 𝓝 x, ‖y.2‖ < 1 :=
    (isOpen_lt (continuous_norm.comp continuous_snd) continuous_const).mem_nhds hx'
  filter_upwards [he,hd] with y hy hy'
  rw [actualOriginalInteriorRebasedHolonomy,dite_eq_left hy'.le]
  unfold actualRebasedMatrixHolonomy
  let B := actualShiftedNativeMatrixPath (fun t => actualInteriorCurveCoefficient q A (t,y.2))
    (actualInteriorSliceCoefficient_continuous q A y.2 hy'.le) y.1
  have hEq : B = v y := ContinuousMap.ext fun t => (hy t).symm
  exact actualNativeMatrixHolonomy_congr B (v y) (fun t => A.2.1 _ _) (hsu y) hEq

theorem actualOriginalInteriorRebasedHolonomy_periodic_on_closed_disk {K : Representative}
    (q : IntrinsicTori K 1) (A : SmoothConnection K) (z : ℂ) (hz : ‖z‖ ≤ 1) :
    Function.Periodic (fun t => actualOriginalInteriorRebasedHolonomy q A (t,z)) 1 := by
  intro t
  simp only [actualOriginalInteriorRebasedHolonomy,dif_pos hz]
  exact actualRebasedMatrixHolonomy_periodic
    (fun t => actualInteriorCurveCoefficient q A (t,z))
    (actualInteriorSliceCoefficient_continuous q A z hz) (fun t => A.2.1 _ _)
    (actualOriginalCoefficient_is_periodic q A z hz) t

example : ∀ (K : Representative) (q : IntrinsicTori K 1) (A : SmoothConnection K)
    (x : ℝ × ℂ) (hx : ‖x.2‖ ≤ 1),
    let γ := fun r : ℝ => q.curve 0 x.2 (x.1+r)
    let hγ := (q.curve_smooth 0 x.2 hx).comp
      ((contDiff_const.add contDiff_id).contMDiff : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) ∞ (fun r : ℝ => x.1+r))
    actualOriginalInteriorRebasedHolonomy q A x =
      (curveHolonomy (𝓡 3) A.val A.2.1 A.2.2 γ hγ : Matrix2) :=
  fun _ => actualOriginalInteriorRebasedHolonomy_reads_actual_curve

example : ∀ (K : Representative) (q : IntrinsicTori K 1) (A : SmoothConnection K),
    ContDiffOn ℝ ∞ (actualOriginalInteriorRebasedHolonomy q A)
      (Set.univ ×ˢ Metric.ball (0:ℂ) 1) :=
  fun _ => actualOriginalInteriorRebasedHolonomy_contDiffOn

example : ∀ (K : Representative) (q : IntrinsicTori K 1) (A : SmoothConnection K)
    (z : ℂ), ‖z‖ ≤ 1 → Function.Periodic (fun t => actualOriginalInteriorRebasedHolonomy q A (t,z)) 1 :=
  fun _ => actualOriginalInteriorRebasedHolonomy_periodic_on_closed_disk

#print axioms actualOriginalInteriorRebasedHolonomy_reads_actual_curve
#print axioms actualOriginalInteriorRebasedHolonomy_contDiffOn
#print axioms actualOriginalInteriorRebasedHolonomy_periodic_on_closed_disk

end KnotHolonomy.ProofExecution20261113.OriginalBoundaryInteriorSignedTraceAtomHasItsActualSmoothPhysicalGradient

noncomputable section
open Set Filter MeasureTheory
open scoped Topology Manifold ContDiff Matrix Matrix.Norms.Elementwise unitInterval
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.BoundaryTransport
open KnotHolonomy.Dots.Development.FlatCorrespondence
open KnotHolonomy.Dots.Development.HolonomyPerturbation
open KnotHolonomy.FullContracts20261013.FloerPerturbations
open KnotHolonomy.ProofExecution20261113.OriginalSignedNativeTransportDuhamel
open KnotHolonomy.ProofExecution20261113.OriginalBoundarySignedHolonomyAtomHasItsActualBanachDerivative
open KnotHolonomy.ProofExecution20261113.OriginalBoundaryIntrinsicGeneratorHasItsActualJointCoefficientPaths
open private actualDiskZeroTrace actualSignedDisk_integrated_uniform_remainder
  actualIntegratedSignedDerivative_apply from
  KnotHolonomy.ProofExecution20261113.OriginalBoundarySignedHolonomyAtomHasItsActualBanachDerivative

namespace KnotHolonomy.ProofExecution20261113.OriginalBoundaryInteriorSignedTraceAtomHasItsActualSmoothPhysicalGradient

/-- Actual closed-disk B2851 scalar line variation, specialized to the
new original arity-one half-trace atom. The signed real density is not
replaced by a nonnegative test. -/
private def actualHalfTraceAtomPath {K : Representative} (q : IntrinsicTori K 1)
    (A : SmoothConnection K) (z : ClosedAtomDisk) : MatrixTimePath :=
  curveCoefficientPath (𝓡 3) A.val A.2.2 (q.curve 0 z.val)
    (q.curve_smooth 0 z.val z.property)

private theorem actualHalfTraceAtomPath_su2 {K : Representative} (q : IntrinsicTori K 1)
    (A : SmoothConnection K) (z : ClosedAtomDisk) :
    ∀ t, actualHalfTraceAtomPath q A z t ∈ su2 :=
  fun t => A.2.1 _ _

private theorem actualHalfTraceAtomPath_add_line {K : Representative} (q : IntrinsicTori K 1)
    (A B : SmoothConnection K) (z : ClosedAtomDisk) (s : ℝ) :
    actualHalfTraceAtomPath q (affineLine A B s) z =
      actualHalfTraceAtomPath q A z + s • actualHalfTraceAtomPath q B z := by
  have h := curveCoefficientPath_affine (𝓡 3) A.val (fun _ : Fin 1 => B.val)
    A.2.2 (fun _ : Fin 1 => B.2.2) (q.curve 0 z.val) (q.curve_smooth 0 z.val z.property)
    (fun _ : Fin 1 => s)
  simpa only [actualHalfTraceAtomPath,affineLine,affineConnection,finitePathCombinationCLM_apply,Fin.sum_univ_one] using h

/-- One matrix Duhamel insertion paired with the literal half-real trace. -/
def actualHalfTraceDuhamelRow {K : Representative} (q : IntrinsicTori K 1)
    (A B : SmoothConnection K) (z : ClosedAtomDisk) : ℝ :=
  actualHalfRealTrace (actualSignedEndpointDuhamel (actualHalfTraceAtomPath q A z)
    (actualHalfTraceAtomPath_su2 q A z) (actualHalfTraceAtomPath q B z))

private theorem actualHalfTraceAtomPath_continuous {K : Representative}
    (q : IntrinsicTori K 1) (ρ : IntrinsicDiskForm) (A : SmoothConnection K) :
    Continuous (actualHalfTraceAtomPath q A) :=
  (the_same_original_boundary_intrinsic_generator_has_its_actual_joint_coefficient_paths
    K (actualNativeInteriorTraceAtom q ρ)).1 A
      (show Fin (actualNativeInteriorTraceAtom q ρ).arity from (0 : Fin 1))

private theorem actualHalfTraceDuhamelRow_continuous {K : Representative}
    (q : IntrinsicTori K 1) (ρ : IntrinsicDiskForm) (A B : SmoothConnection K) :
    Continuous (actualHalfTraceDuhamelRow q A B) :=
  actualHalfRealTrace.continuous.comp
    (actualSignedEndpointDuhamel_continuous_after_test
      (actualHalfTraceAtomPath q A) (actualHalfTraceAtomPath q B)
      (actualHalfTraceAtomPath_su2 q A) (actualHalfTraceAtomPath_continuous q ρ A)
      (actualHalfTraceAtomPath_continuous q ρ B))

private theorem actualHalfTraceQuadraticBound {K : Representative}
    (q : IntrinsicTori K 1) (ρ : IntrinsicDiskForm) (A B : SmoothConnection K) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ s : ℝ, ∀ z : ClosedAtomDisk,
      ‖actualHalfRealTrace
          (nonflatMatrixHolonomy (actualHalfTraceAtomPath q (affineLine A B s) z)
            (actualHalfTraceAtomPath_su2 q (affineLine A B s) z) : Matrix2) -
          actualHalfRealTrace
          (nonflatMatrixHolonomy (actualHalfTraceAtomPath q A z)
            (actualHalfTraceAtomPath_su2 q A z) : Matrix2) -
          s * actualHalfTraceDuhamelRow q A B z‖ ≤ M * ‖s‖^2 := by
  have hDisk : IsCompact {z : ℂ | ‖z‖ ≤ 1} := by
    simpa only [Metric.closedBall,dist_zero_right] using isCompact_closedBall (0:ℂ) 1
  letI : CompactSpace ClosedAtomDisk := isCompact_iff_compactSpace.mp hDisk
  have hCompact : IsCompact (Set.range (fun z => ‖actualHalfTraceAtomPath q B z‖)) :=
    isCompact_range (actualHalfTraceAtomPath_continuous q ρ B).norm
  obtain ⟨m,hm⟩ := hCompact.bddAbove
  let m0 := max m 0
  have hm0 : 0 ≤ m0 := le_max_right _ _
  have hM (z : ClosedAtomDisk) : ‖actualHalfTraceAtomPath q B z‖ ≤ m0 :=
    (hm ⟨z,rfl⟩).trans (le_max_left _ _)
  refine ⟨‖actualHalfRealTrace‖*(64*m0^2), by positivity, ?_⟩
  intro s z
  let T := actualHalfTraceAtomPath q A z
  let D := actualHalfTraceAtomPath q B z
  have hSu := actualHalfTraceAtomPath_su2 q A z
  have hSD : ∀ t, (T+s•D) t ∈ su2 := fun t =>
    (actualHalfTraceAtomPath_add_line q A B z s) ▸ actualHalfTraceAtomPath_su2 q (affineLine A B s) z t
  let hR := the_actual_native_unitary_endpoint_has_its_signed_quadratic_duhamel_remainder
    T (s•D) hSu hSD
  have hi : ‖s • D‖ ≤ ‖s‖ * m0 := by
    rw [norm_smul]; exact mul_le_mul_of_nonneg_left (hM z) (norm_nonneg _)
  -- Apply the half-trace operator norm to the same genuine Duhamel residual,
  -- and convert the affine path by actualHalfTraceAtomPath_add_line.
  have hout := actualHalfRealTrace.le_opNorm
    (((nonflatMatrixHolonomy (T+s•D) hSD : SU2) : Matrix2) -
       ((nonflatMatrixHolonomy T hSu : SU2) : Matrix2) -
       actualSignedEndpointDuhamel T hSu (s•D))
  have h64 := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) hi 2) (by norm_num : (0:ℝ) ≤ 64)
  have hbound := hout.trans (mul_le_mul_of_nonneg_left (hR.trans h64) (norm_nonneg _))
  have hRead := actualNativeMatrixHolonomy_congr (actualHalfTraceAtomPath q (affineLine A B s) z)
    (T+s•D) (actualHalfTraceAtomPath_su2 q (affineLine A B s) z) hSD
    (actualHalfTraceAtomPath_add_line q A B z s)
  rw [hRead]
  unfold actualHalfTraceDuhamelRow
  simpa only [map_sub,map_smul,smul_eq_mul,mul_pow,mul_assoc,mul_left_comm,mul_comm,T,D] using hbound

/-- The same original signed disk integral, with the literal scalar derivative
supplied *by* the uniform B2851 remainder on the actual disk of paths. -/
theorem actualOriginalInteriorTrace_hasDerivAt_duhamel
    {K : Representative} (q : IntrinsicTori K 1) (ρ : IntrinsicDiskForm)
    (A B : SmoothConnection K) :
    HasDerivAt (fun s : ℝ => intrinsicValue (actualNativeInteriorTraceAtom q ρ) (affineLine A B s))
      (∫ z : ℂ, actualSignedDiskRow (fun z : ClosedAtomDisk => ρ.density z.val)
        (actualHalfTraceDuhamelRow q A B) z) 0 := by
  let δ : ClosedAtomDisk → ℝ := fun z => ρ.density z.val
  have hδ : Continuous δ := continuous_iff_continuousAt.mpr (fun z =>
    (ρ.smooth_at z.val z.property).continuousAt.comp continuous_subtype_val.continuousAt)
  let atom := actualNativeInteriorTraceAtom q ρ
  let d := actualHalfTraceDuhamelRow q A B
  let E (s : ℝ) (z : ClosedAtomDisk) :=
    actualHalfRealTrace ((nonflatMatrixHolonomy (actualHalfTraceAtomPath q (affineLine A B s) z)
      (actualHalfTraceAtomPath_su2 q (affineLine A B s) z) : SU2) : Matrix2)
  let E₀ (z : ClosedAtomDisk) :=
    actualHalfRealTrace ((nonflatMatrixHolonomy (actualHalfTraceAtomPath q A z)
      (actualHalfTraceAtomPath_su2 q A z) : SU2) : Matrix2)
  have hE (s : ℝ) : Continuous (E s) :=
    actualHalfRealTrace.continuous.comp ((continuous_eval_const (1:I)).comp
      (actualCompactTransport_continuous_of_coefficients
        (actualHalfTraceAtomPath q (affineLine A B s))
        (actualHalfTraceAtomPath_su2 q (affineLine A B s))
        (actualHalfTraceAtomPath_continuous q ρ (affineLine A B s))))
  have hE₀ : Continuous E₀ :=
    actualHalfRealTrace.continuous.comp ((continuous_eval_const (1:I)).comp
      (actualCompactTransport_continuous_of_coefficients
        (actualHalfTraceAtomPath q A) (actualHalfTraceAtomPath_su2 q A)
        (actualHalfTraceAtomPath_continuous q ρ A)))
  have hEz : E 0 = E₀ := by
    funext z
    unfold E E₀
    have hp : actualHalfTraceAtomPath q (affineLine A B 0) z = actualHalfTraceAtomPath q A z := by
      rw [actualHalfTraceAtomPath_add_line]
      have hz : (0:ℝ) • actualHalfTraceAtomPath q B z = (0:MatrixTimePath) :=
        zero_smul ℝ (actualHalfTraceAtomPath q B z)
      rw [hz,add_zero]
    exact congrArg actualHalfRealTrace
      (actualNativeMatrixHolonomy_congr _ _ _ _ hp)
  have hd : Continuous d := actualHalfTraceDuhamelRow_continuous q ρ A B
  let f (s : ℝ) := intrinsicValue atom (affineLine A B s)
  have hF (s : ℝ) : f s = ∫ z : ℂ, actualSignedDiskRow δ (E s) z := by
    unfold f intrinsicValue
    apply integral_congr_ae
    apply Filter.Eventually.of_forall
    intro z
    by_cases hz : ‖z‖ ≤ 1
    · simp only [atom,intrinsicIntegrand,dif_pos hz,actualSignedDiskRow,actualDiskZeroTrace]
      rfl
    · simp only [atom,intrinsicIntegrand,dif_neg hz,actualSignedDiskRow,actualDiskZeroTrace]
  obtain ⟨M,hM,hR⟩ := actualHalfTraceQuadraticBound q ρ A B
  have hDisk : IsCompact {z : ℂ | ‖z‖ ≤ 1} := by
    simpa only [Metric.closedBall,dist_zero_right] using isCompact_closedBall (0:ℂ) 1
  letI : CompactSpace ClosedAtomDisk := isCompact_iff_compactSpace.mp hDisk
  obtain ⟨C,hC⟩ := (isCompact_range hd.abs).bddAbove
  let C₀ := max C 0
  have hC₀ : 0 ≤ C₀ := le_max_right _ _
  have hdBd (z : ClosedAtomDisk) : |d z| ≤ C₀ :=
    (hC ⟨z,rfl⟩).trans (le_max_left _ _)
  let D (z : ClosedAtomDisk) : ℝ →L[ℝ] ℝ := (ContinuousLinearMap.id ℝ ℝ).smulRight (d z)
  have hDv (v : ℝ) (z : ClosedAtomDisk) : D z v = v * d z := rfl
  have hTrace (v : ℝ) : Continuous (fun z => D z v) := by
    simp only [hDv]
    exact continuous_const.mul hd
  have hBound (v : ℝ) (z : ClosedAtomDisk) : |D z v| ≤ C₀*‖v‖ := by
    rw [hDv,abs_mul,Real.norm_eq_abs,mul_comm |v| _]
    exact mul_le_mul_of_nonneg_right (hdBd z) (abs_nonneg _)
  have hErr (v : ℝ) (z : ClosedAtomDisk) :
      |E ((0:ℝ)+v) z-E 0 z-D z v| ≤ M*‖v‖^2 := by
    rw [zero_add,hEz,hDv,← Real.norm_eq_abs]
    exact hR v z
  have hDiff :=
    (actualSignedDisk_integrated_uniform_remainder δ hδ E hE 0 D hTrace C₀ M hC₀ hM hBound hErr).1
  have hRead :=
    actualIntegratedSignedDerivative_apply δ hδ D hTrace C₀ hC₀ hBound (1:ℝ)
  have hOne (z : ClosedAtomDisk) : D z (1:ℝ) = d z := by rw [hDv,one_mul]
  change HasDerivAt f (∫ z : ℂ, actualSignedDiskRow δ d z) 0
  rw [show f = (fun s => ∫ z : ℂ, actualSignedDiskRow δ (E s) z) from funext hF]
  simpa only [hRead,hOne] using hDiff.hasDerivAt

/-- The minus sign is from the actual negative Duhamel ODE. Cyclicity
moves the final transport factor *through the trace*, not through the
matrix product. This leaves the original smooth rebased matrix field. -/
theorem actualHalfTraceDuhamel_reads_periodic_native_insertion
    (B D : ℝ → Matrix2) (hB : Continuous B) (hD : Continuous D)
    (hSU : ∀ t, B t ∈ su2) (hper : Function.Periodic B 1) :
    let b := actualShiftedNativeMatrixPath B hB 0
    let d := actualShiftedNativeMatrixPath D hD 0
    let hb := actualShiftedNativeMatrixPath_mem B hB hSU 0
    actualHalfRealTrace (actualSignedEndpointDuhamel b hb d) =
      ∫ t in Icc (0:ℝ) 1, -actualHalfRealTrace (actualRebasedMatrixHolonomy B hB hSU t * D t) := by
  dsimp only
  let b := actualShiftedNativeMatrixPath B hB 0
  let d := actualShiftedNativeMatrixPath D hD 0
  let hb := actualShiftedNativeMatrixPath_mem B hB hSU 0
  let U := nonflatMatrixTransport b hb
  let X := actualOrderedInsertion (actualCompactTransportAdjoint b hb) (actualCompactTransport b hb) d
  let G := matrixTimeExtend X
  let C := Icc (0:ℝ) 1
  let L : Matrix2 →L[ℝ] ℝ := -(actualHalfRealTrace.comp (matrixLeftMultiplication (U 1)))
  have hInt : IntegrableOn G C := G.continuous.continuousOn.integrableOn_compact isCompact_Icc
  have hDuh : actualSignedEndpointDuhamel b hb d = - (U 1 * (∫ t in C, G t)) := by
    rw [actualSignedEndpointDuhamel_apply,matrixTimePrimitive_apply]
    change - (U 1 * (∫ t in (0:ℝ)..1, G t)) = _
    rw [intervalIntegral.integral_of_le zero_le_one,← integral_Icc_eq_integral_Ioc]
  rw [hDuh,map_neg]
  change L (∫ t in C, G t) = _
  rw [← L.integral_comp_comm hInt]
  apply setIntegral_congr_fun measurableSet_Icc
  intro t ht
  let τ : I := ⟨t,ht⟩
  have hh : G t = (U t)ᴴ * D t * U t := by
    change matrixTimeExtend X (τ:ℝ) = _
    rw [matrixTimeExtend_coe,actualOrderedInsertion_apply]
    change (U t)ᴴ * D (0+t) * U t = _
    rw [zero_add]
  have hh' := actualOriginalRebasedMatrixHolonomy_is_its_chronological_insertion B hB hSU hper ht
  change actualRebasedMatrixHolonomy B hB hSU t = U t * U 1 * (U t)ᴴ at hh'
  change -actualHalfRealTrace (U 1 * G t) =
    -actualHalfRealTrace (actualRebasedMatrixHolonomy B hB hSU t * D t)
  rw [hh,hh']
  congr 1
  change (1/2 : ℝ) * (Matrix.trace (U 1 * ((U t)ᴴ * D t * U t))).re =
    (1/2 : ℝ) * (Matrix.trace ((U t * U 1 * (U t)ᴴ) * D t)).re
  congr 2
  calc
    Matrix.trace (U 1 * ((U t)ᴴ * D t * U t)) =
      Matrix.trace (((U 1 * (U t)ᴴ) * D t) * U t) := by simp only [mul_assoc]
    _ = Matrix.trace (U t * ((U 1 * (U t)ᴴ) * D t)) := Matrix.trace_mul_comm _ _
    _ = Matrix.trace ((U t * U 1 * (U t)ᴴ) * D t) := by simp only [mul_assoc]

example : ∀ (B D : ℝ → Matrix2) (hB : Continuous B) (hD : Continuous D)
    (hSU : ∀ t, B t ∈ su2), Function.Periodic B 1 →
    let b := actualShiftedNativeMatrixPath B hB 0
    let d := actualShiftedNativeMatrixPath D hD 0
    let hb := actualShiftedNativeMatrixPath_mem B hB hSU 0
    actualHalfRealTrace (actualSignedEndpointDuhamel b hb d) =
      ∫ t in Icc (0:ℝ) 1, -actualHalfRealTrace (actualRebasedMatrixHolonomy B hB hSU t * D t) :=
  actualHalfTraceDuhamel_reads_periodic_native_insertion

example : ∀ (K : Representative) (q : IntrinsicTori K 1) (ρ : IntrinsicDiskForm) (A B : SmoothConnection K),
    HasDerivAt (fun s : ℝ => intrinsicValue (actualNativeInteriorTraceAtom q ρ) (affineLine A B s))
      (∫ z : ℂ, actualSignedDiskRow (fun z : ClosedAtomDisk => ρ.density z.val)
        (actualHalfTraceDuhamelRow q A B) z) 0 :=
  fun _ => actualOriginalInteriorTrace_hasDerivAt_duhamel

#print axioms actualHalfTraceDuhamel_reads_periodic_native_insertion
#print axioms actualOriginalInteriorTrace_hasDerivAt_duhamel

end KnotHolonomy.ProofExecution20261113.OriginalBoundaryInteriorSignedTraceAtomHasItsActualSmoothPhysicalGradient

noncomputable section
set_option autoImplicit false
open KnotHolonomy.Family.KnotComplement (Complement)
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Dots.Development.HolonomyPerturbation
open KnotHolonomy.Dots.Development.FlatCorrespondence
open KnotHolonomy.FullContracts20261013.CobordismPerturbations
open scoped ContDiff Manifold BigOperators

namespace KnotHolonomy.ProofExecution20261113.OriginalBoundaryInteriorSignedTraceAtomHasItsActualSmoothPhysicalGradient

/-- Three actual physical frame coordinates, in one fixed real normed
matrix fiber. The patched cone coframe, not a Euclidean coordinate frame,
is used to carry these rows back to a native one-form. -/
abbrev ActualPhysicalMatrixRows := Fin 3 → Matrix2

def actualFramePackedPhysicalOneForm {K : Representative} (ν : ℕ)
    (hν : (ν : ℝ) ≠ 0) (Y : Complement K → ActualPhysicalMatrixRows)
    (hY : ContMDiff (𝓡 3) 𝓘(ℝ,ActualPhysicalMatrixRows) ∞ Y)
    (hSu : ∀ p i, Y p i ∈ su2) : SmoothConnection K := by
  let F (p : Complement K) : TangentSpace (𝓡 3) p →L[ℝ] Matrix2 :=
    ∑ i : Fin 3, (patchedConeCoframe K (ν : ℝ) 1 p i).smulRight (Y p i)
  refine ⟨F, ?_, ?_⟩
  · intro p v
    change (∑ i : Fin 3, (patchedConeCoframe K (ν : ℝ) 1 p i).smulRight (Y p i)) v ∈ su2
    simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.smulRight_apply]
    exact su2.sum_mem (fun i _ => su2.smul_mem _ (hSu p i))
  · change ContMDiff (𝓡 3).tangent 𝓘(ℝ,Matrix2) ∞
        (fun z : TangentBundle (𝓡 3) (Complement K) =>
          (∑ i : Fin 3, (patchedConeCoframe K (ν : ℝ) 1 z.proj i).smulRight (Y z.proj i)) z.2)
    simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.smulRight_apply]
    apply contMDiff_finsetSum
    intro i _
    exact (patchedConeCoframe_contMDiff K hν 1 i).smul
      (((contDiff_apply ℝ Matrix2 i).contMDiff.comp hY).comp (Bundle.contMDiff_proj _))

theorem actualFramePackedPhysicalOneForm_apply {K : Representative} (ν : ℕ)
    (hν : (ν : ℝ) ≠ 0) (Y : Complement K → ActualPhysicalMatrixRows)
    (hY : ContMDiff (𝓡 3) 𝓘(ℝ,ActualPhysicalMatrixRows) ∞ Y)
    (hSu : ∀ p i, Y p i ∈ su2) (p : Complement K) (v : TangentSpace (𝓡 3) p) :
    (actualFramePackedPhysicalOneForm ν hν Y hY hSu).val p v =
      ∑ i : Fin 3, patchedConeCoframe K (ν : ℝ) 1 p i v • Y p i := by
  change (∑ i : Fin 3, (patchedConeCoframe K (ν:ℝ) 1 p i).smulRight (Y p i)) v = _
  simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.smulRight_apply]

theorem actualFramePackedPhysicalOneForm_reads_exact_rows {K : Representative} (ν : ℕ)
    (hν : (ν : ℝ) ≠ 0) (Y : Complement K → ActualPhysicalMatrixRows)
    (hY : ContMDiff (𝓡 3) 𝓘(ℝ,ActualPhysicalMatrixRows) ∞ Y)
    (hSu : ∀ p i, Y p i ∈ su2) (p : Complement K) (j : Fin 3) :
    (actualFramePackedPhysicalOneForm ν hν Y hY hSu).val p
      (patchedConeFrame K (ν : ℝ) 1 p j) = Y p j := by
  rw [actualFramePackedPhysicalOneForm_apply]
  simp only [patchedConeCoframe_frame K hν]
  classical
  rw [Finset.sum_eq_single j]
  · rw [if_pos rfl,one_smul]
  · intro i _ h
    rw [if_neg h,zero_smul]
  · simp

theorem actualPairedFramePack_is_original_spatial_trace {K : Representative}
    (ν : ℕ) (hν : (ν : ℝ) ≠ 0) (B : SmoothConnection K)
    (p : Complement K) (u : TangentSpace (𝓡 3) p) (M : Matrix2) :
    - ∑ i : Fin 3, actualHalfRealTrace
      ((patchedConeCoframe K (ν : ℝ) 1 p i u • M) *
        B.val p (patchedConeFrame K (ν : ℝ) 1 p i)) =
      - actualHalfRealTrace (M * B.val p u) := by
  have hB : (∑ i : Fin 3, patchedConeCoframe K (ν : ℝ) 1 p i u •
      B.val p (patchedConeFrame K (ν : ℝ) 1 p i)) = B.val p u := by
    calc
      _ = B.val p (∑ i : Fin 3, patchedConeCoframe K (ν : ℝ) 1 p i u •
        patchedConeFrame K (ν : ℝ) 1 p i) := by rw [map_sum]; simp only [map_smul]
      _ = _ := congrArg (B.val p) (patchedConeFrame_expansion K hν 1 p u)
  rw [← hB, Finset.mul_sum, map_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.smul_mul, Matrix.mul_smul]

/-- The continuously varying original physical trace functional on the fixed
three-row normed fiber. Cyclicity allows the already verified *left*
multiplication CLM to represent the right factor. -/
private def actualPhysicalRowTest {K : Representative} (ν : ℕ)
    (B : SmoothConnection K) (p : Complement K) : ActualPhysicalMatrixRows →L[ℝ] ℝ :=
  -∑ i : Fin 3, actualHalfRealTrace.comp
    ((matrixLeftMultiplication (B.val p (patchedConeFrame K (ν : ℝ) 1 p i))).comp
       (ContinuousLinearMap.proj i))

private theorem actualPhysicalRowTest_continuous {K : Representative} (ν : ℕ)
    (hν : (ν : ℝ) ≠ 0) (B : SmoothConnection K) :
    Continuous (actualPhysicalRowTest ν B) := by
  unfold actualPhysicalRowTest
  apply Continuous.neg
  apply continuous_finsetSum
  intro i _
  have hB : Continuous (fun p : Complement K => B.val p (patchedConeFrame K (ν : ℝ) 1 p i)) :=
    (B.2.2.comp (patchedConeFrame_contMDiff K hν 1 i)).continuous
  let l₁ : (Matrix2 →L[ℝ] Matrix2) →L[ℝ] (ActualPhysicalMatrixRows →L[ℝ] Matrix2) :=
    (ContinuousLinearMap.compL ℝ ActualPhysicalMatrixRows Matrix2 Matrix2).flip
      (ContinuousLinearMap.proj i)
  let l₂ : (ActualPhysicalMatrixRows →L[ℝ] Matrix2) →L[ℝ] (ActualPhysicalMatrixRows →L[ℝ] ℝ) :=
    ContinuousLinearMap.compL ℝ ActualPhysicalMatrixRows Matrix2 ℝ actualHalfRealTrace
  exact l₂.continuous.comp (l₁.continuous.comp (matrixLeftMultiplication.continuous.comp hB))

private theorem actualPhysicalRowTest_apply {K : Representative} (ν : ℕ)
    (B : SmoothConnection K) (p : Complement K) (Y : ActualPhysicalMatrixRows) :
    actualPhysicalRowTest ν B p Y =
      -∑ i : Fin 3, actualHalfRealTrace (Y i * B.val p (patchedConeFrame K (ν : ℝ) 1 p i)) := by
  simp only [actualPhysicalRowTest,ContinuousLinearMap.neg_apply,ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.comp_apply,ContinuousLinearMap.proj_apply,matrixLeftMultiplication_apply]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  change (1/2 : ℝ) * (Matrix.trace (B.val p (patchedConeFrame K (ν : ℝ) 1 p i) * Y i)).re =
    (1/2 : ℝ) * (Matrix.trace (Y i * B.val p (patchedConeFrame K (ν : ℝ) 1 p i))).re
  rw [Matrix.trace_mul_comm]

private theorem actualPhysicalRowTest_is_tracePairingDensity {K : Representative} (ν : ℕ)
    (hν : (ν : ℝ) ≠ 0) (B : SmoothConnection K) (p : Complement K)
    (Y : Complement K → ActualPhysicalMatrixRows)
    (hY : ContMDiff (𝓡 3) 𝓘(ℝ,ActualPhysicalMatrixRows) ∞ Y)
    (hLie : ∀ p i, Y p i ∈ su2) :
    actualPhysicalRowTest ν B p (Y p) =
      tracePairingDensity ν (actualFramePackedPhysicalOneForm ν hν Y hY hLie) B p := by
  rw [actualPhysicalRowTest_apply,tracePairingDensity]
  simp only [actualFramePackedPhysicalOneForm_reads_exact_rows ν hν]
  change -(∑ i : Fin 3, (1/2 : ℝ) *
      (Matrix.trace (Y p i * B.val p (patchedConeFrame K (ν : ℝ) 1 p i))).re) = _
  rw [← Finset.mul_sum,neg_mul]

end KnotHolonomy.ProofExecution20261113.OriginalBoundaryInteriorSignedTraceAtomHasItsActualSmoothPhysicalGradient

noncomputable section
open Set MeasureTheory Filter
open scoped Topology Manifold ContDiff
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Dots.Development.HolonomyPerturbation
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Family.KnotComplement (Complement)
open KnotHolonomy.ProofExecution20261113.OriginalSU2WeakGaugeRowsHaveTheirActualMatrixAlgebra
open private slice_tangent from
  KnotHolonomy.ProofExecution20261113.OriginalBoundaryIntrinsicGeneratorHasItsActualJointCoefficientPaths

namespace KnotHolonomy.ProofExecution20261113.OriginalBoundaryInteriorSignedTraceAtomHasItsActualSmoothPhysicalGradient

local notation "D3" => ℝ × ℂ
local notation "J3" => 𝓘(ℝ,D3)

def actualNativeInteriorTangentBank {K : Representative} (q : IntrinsicTori K 1) (x : D3) :
    TangentBundle (𝓡 3) (Complement K) :=
  ⟨q.curve 0 x.2 x.1,realCurveTangent (𝓡 3) (q.curve 0 x.2) x.1⟩

private theorem actualNativeInteriorTangentBank_contMDiffOn {K : Representative}
    (q : IntrinsicTori K 1) :
    ContMDiffOn J3 (𝓡 3).tangent ∞ (actualNativeInteriorTangentBank q)
      ((Set.univ : Set ℝ) ×ˢ Metric.ball (0:ℂ) 1) := by
  let X := (Set.univ : Set ℝ) ×ˢ Metric.ball (0:ℂ) 1
  have hOpen : IsOpen X := isOpen_univ.prod Metric.isOpen_ball
  have hDisk (x : D3) (hx : x ∈ X) : ‖x.2‖ ≤ 1 := by
    have h : x.2 ∈ Metric.ball (0:ℂ) 1 := hx.2
    exact (by simpa only [Metric.mem_ball,dist_zero_right] using h : ‖x.2‖ < 1).le
  have hQ (x : D3) (hx : x ∈ X) : ContMDiffAt J3 (𝓡 3) ∞ (q.q 0) x :=
    q.smooth_at 0 x.1 x.2 (hDisk x hx)
  have hQOn : ContMDiffOn J3 (𝓡 3) ∞ (q.q 0) X :=
    fun x hx => (hQ x hx).contMDiffWithinAt
  let lift (x : D3) : TangentBundle J3 D3 :=
    ⟨x,(NormedSpace.fromTangentSpace (𝕜:=ℝ) x).symm (1,0)⟩
  have hLift : ContMDiff J3 (ModelWithCorners.tangent J3) ∞ lift :=
    contMDiff_vectorSpace_iff_contDiff.mpr contDiff_const
  have hWithin : ContMDiffOn J3 (𝓡 3).tangent ∞
      (tangentMapWithin J3 (𝓡 3) (q.q 0) X ∘ lift) X :=
    (hQOn.contMDiffOn_tangentMapWithin (by simp) hOpen.uniqueMDiffOn).comp
      hLift.contMDiffOn (fun _ hx => hx)
  have hT : ContMDiffOn J3 (𝓡 3).tangent ∞
      (tangentMap J3 (𝓡 3) (q.q 0) ∘ lift) X := by
    apply hWithin.congr
    intro x hx
    exact (tangentMapWithin_eq_tangentMap (p := lift x) (hOpen.uniqueMDiffOn x hx)
      ((hQ x hx).mdifferentiableAt (by simp))).symm
  refine hT.congr ?_
  intro x hx
  change (⟨q.q 0 x,realCurveTangent (𝓡 3) (q.curve 0 x.2) x.1⟩ :
      TangentBundle (𝓡 3) (Complement K)) = ⟨q.q 0 x,
        mfderiv J3 (𝓡 3) (q.q 0) x ((NormedSpace.fromTangentSpace (𝕜:=ℝ) x).symm (1,0))⟩
  exact congrArg (fun v : TangentSpace (𝓡 3) (q.q 0 x) =>
    (⟨q.q 0 x,v⟩ : TangentBundle (𝓡 3) (Complement K)))
      (slice_tangent q 0 x.1 ⟨x.2,hDisk x hx⟩)

def actualInteriorDuhamelPackedBank {K : Representative} (ν : ℕ)
    (q : IntrinsicTori K 1) (A : SmoothConnection K) (x : D3) : ActualPhysicalMatrixRows :=
  fun i => patchedConeCoframe K (ν:ℝ) 1 (actualNativeInteriorTangentBank q x).proj i
      (actualNativeInteriorTangentBank q x).2 •
    skewTracePart (actualOriginalInteriorRebasedHolonomy q A x)

private theorem actualInteriorDuhamelPackedBank_mem_su2 {K : Representative} (ν : ℕ)
    (q : IntrinsicTori K 1) (A : SmoothConnection K) (x : D3) (i : Fin 3) :
    actualInteriorDuhamelPackedBank ν q A x i ∈ su2 := by
  obtain ⟨L,hL,hSkew⟩ := actualNativeSkewTraceRealOperator
  unfold actualInteriorDuhamelPackedBank
  rw [← hL]
  exact su2.smul_mem _ (hSkew _)

theorem actualInteriorDuhamelPackedBank_contDiffOn {K : Representative} (ν : ℕ)
    (hν : (ν:ℝ) ≠ 0) (q : IntrinsicTori K 1) (A : SmoothConnection K) :
    ContDiffOn ℝ ∞ (actualInteriorDuhamelPackedBank ν q A)
      ((Set.univ : Set ℝ) ×ˢ Metric.ball (0:ℂ) 1) := by
  apply contDiffOn_pi.2
  intro i
  have hc := (contMDiffOn_iff_contDiffOn.mp
    ((patchedConeCoframe_contMDiff K hν 1 i).comp_contMDiffOn
      (actualNativeInteriorTangentBank_contMDiffOn q)))
  obtain ⟨L,hL,_⟩ := actualNativeSkewTraceRealOperator
  have hM := L.contDiff.comp_contDiffOn (actualOriginalInteriorRebasedHolonomy_contDiffOn q A)
  have heq (x : D3) : L (actualOriginalInteriorRebasedHolonomy q A x) =
      skewTracePart (actualOriginalInteriorRebasedHolonomy q A x) := hL _
  have hfun : (fun x : D3 => actualInteriorDuhamelPackedBank ν q A x i) =
      ((fun x : D3 => patchedConeCoframe K (ν:ℝ) 1 (actualNativeInteriorTangentBank q x).proj i
          (actualNativeInteriorTangentBank q x).2) •
        (L ∘ actualOriginalInteriorRebasedHolonomy q A)) := by
    funext x
    change (patchedConeCoframe K (ν:ℝ) 1 (actualNativeInteriorTangentBank q x).proj i
        (actualNativeInteriorTangentBank q x).2 : ℝ) • skewTracePart (actualOriginalInteriorRebasedHolonomy q A x) =
      (patchedConeCoframe K (ν:ℝ) 1 (actualNativeInteriorTangentBank q x).proj i
        (actualNativeInteriorTangentBank q x).2 : ℝ) • L (actualOriginalInteriorRebasedHolonomy q A x)
    rw [heq]
  rw [hfun]
  exact hc.smul hM

end KnotHolonomy.ProofExecution20261113.OriginalBoundaryInteriorSignedTraceAtomHasItsActualSmoothPhysicalGradient

noncomputable section
open Set
open scoped Matrix Matrix.Norms.Elementwise
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.FlatCorrespondence
open KnotHolonomy.ProofExecution20261113.OriginalSU2WeakGaugeRowsHaveTheirActualMatrixAlgebra

namespace KnotHolonomy.ProofExecution20261113.OriginalBoundaryInteriorSignedTraceAtomHasItsActualSmoothPhysicalGradient

/-- The pointwise actual adjoint action used by native transported rows. -/
def actualMatrixAdjointBy (g : SU2) (X : Matrix2) : Matrix2 :=
  (g : Matrix2) * X * star (g : Matrix2)

private theorem actualMatrixAdjointBy_complex_smul (g : SU2) (a : ℂ) (X : Matrix2) :
    actualMatrixAdjointBy g (a • X) = a • actualMatrixAdjointBy g X := by
  simp only [actualMatrixAdjointBy,Matrix.mul_smul,Matrix.smul_mul]

private theorem actualMatrixAdjointBy_real_smul (g : SU2) (a : ℝ) (X : Matrix2) :
    actualMatrixAdjointBy g (a • X) = a • actualMatrixAdjointBy g X := by
  simp only [actualMatrixAdjointBy,Matrix.mul_smul,Matrix.smul_mul]

private theorem actualMatrixAdjointBy_sub (g : SU2) (X Y : Matrix2) :
    actualMatrixAdjointBy g (X-Y) = actualMatrixAdjointBy g X - actualMatrixAdjointBy g Y := by
  simp only [actualMatrixAdjointBy,mul_sub,sub_mul]

private theorem actualMatrixAdjointBy_star (g : SU2) (X : Matrix2) :
    actualMatrixAdjointBy g (star X) = star (actualMatrixAdjointBy g X) := by
  simp only [actualMatrixAdjointBy,star_mul,star_star,mul_assoc]

private theorem actualMatrixAdjointBy_one (g : SU2) : actualMatrixAdjointBy g 1 = 1 := by
  have hu : (g : Matrix2) * star (g : Matrix2) = 1 :=
    Matrix.mem_unitaryGroup_iff.mp (Matrix.mem_specialUnitaryGroup_iff.mp g.property).1
  simpa only [actualMatrixAdjointBy,mul_one] using hu

private theorem actualMatrixAdjointBy_trace (g : SU2) (X : Matrix2) :
    Matrix.trace (actualMatrixAdjointBy g X) = Matrix.trace X := by
  have hu : star (g : Matrix2) * (g : Matrix2) = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp (Matrix.mem_specialUnitaryGroup_iff.mp g.property).1
  rw [actualMatrixAdjointBy,Matrix.trace_mul_comm,← mul_assoc,hu,one_mul]

theorem actualSkewTraceProjection_commutes_native_adjoint (g : SU2) (X : Matrix2) :
    skewTracePart (actualMatrixAdjointBy g X) = actualMatrixAdjointBy g (skewTracePart X) := by
  have hS : skewPart (actualMatrixAdjointBy g X) = actualMatrixAdjointBy g (skewPart X) := by
    simp only [skewPart,actualMatrixAdjointBy_complex_smul,actualMatrixAdjointBy_sub,actualMatrixAdjointBy_star]
  simp only [skewTracePart,hS,actualMatrixAdjointBy_trace,actualMatrixAdjointBy_sub,
    actualMatrixAdjointBy_complex_smul,actualMatrixAdjointBy_one]

end KnotHolonomy.ProofExecution20261113.OriginalBoundaryInteriorSignedTraceAtomHasItsActualSmoothPhysicalGradient

noncomputable section
open Set MeasureTheory
open scoped Topology Manifold ContDiff Matrix Matrix.Norms.Elementwise
open KnotHolonomy.Dots.Development.HolonomyPerturbation
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.FullContracts20261013.FloerPerturbations
open KnotHolonomy.Family.KnotComplement (Complement)
open KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement (act)

namespace KnotHolonomy.ProofExecution20261113.OriginalBoundaryInteriorSignedTraceAtomHasItsActualSmoothPhysicalGradient

local notation "D3" => ℝ × ℂ
local notation "Rows" => ActualPhysicalMatrixRows

private theorem actualNativeSU2_inverse_is_star (g : SU2) :
    ((g⁻¹ : SU2) : Matrix2) = star (g : Matrix2) := by
  have h₁ : (g : Matrix2) * star (g : Matrix2) = 1 :=
    Matrix.mem_unitaryGroup_iff.mp (Matrix.mem_specialUnitaryGroup_iff.mp g.property).1
  have h₂ : ((g⁻¹ : SU2) : Matrix2) * (g : Matrix2) = 1 := by
    change ((g⁻¹ * g : SU2) : Matrix2) = ((1 : SU2) : Matrix2)
    rw [inv_mul_cancel]
  calc
    _ = ((g⁻¹ : SU2) : Matrix2) * 1 := (mul_one _).symm
    _ = ((g⁻¹ : SU2) : Matrix2) * ((g : Matrix2) * star (g : Matrix2)) := by rw [h₁]
    _ = _ := by rw [← mul_assoc,h₂,one_mul]

theorem actualOriginalRebasedHolonomy_common_native_gauge {K : Representative}
    (q : IntrinsicTori K 1) (A : SmoothConnection K) (g : SmoothGauge K) (x : D3) :
    actualOriginalInteriorRebasedHolonomy q (act g A) x =
      actualMatrixAdjointBy (g.val (q.q 0 x)) (actualOriginalInteriorRebasedHolonomy q A x) := by
  by_cases hx : ‖x.2‖ ≤ 1
  · let γ := fun r : ℝ => q.curve 0 x.2 (x.1+r)
    let hγ := (q.curve_smooth 0 x.2 hx).comp
      ((contDiff_const.add contDiff_id).contMDiff : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) ∞ (fun r : ℝ => x.1+r))
    have hBase : actualOriginalInteriorRebasedHolonomy q A x =
        (curveHolonomy (𝓡 3) A.val A.2.1 A.2.2 γ hγ : Matrix2) :=
      actualOriginalInteriorRebasedHolonomy_reads_actual_curve q A x hx
    have hGauge : actualOriginalInteriorRebasedHolonomy q (act g A) x =
        (curveHolonomy (𝓡 3) (act g A).val (act g A).2.1 (act g A).2.2 γ hγ : Matrix2) :=
      actualOriginalInteriorRebasedHolonomy_reads_actual_curve q (act g A) x hx
    have h0 : γ 0 = q.q 0 x := by
      change q.q 0 (x.1+0,x.2) = _
      rw [add_zero]
    have h1 : γ 1 = q.q 0 x := q.periodic 0 x.1 x.2 hx
    rw [hBase,hGauge]
    have h := curveHolonomy_manifoldGauge (𝓡 3) A.val A.2.1 A.2.2 g.val g.property γ hγ
    have hM := congrArg (fun S : SU2 => (S : Matrix2)) h
    rw [h0,h1] at hM
    change (curveHolonomy (𝓡 3) (act g A).val (act g A).2.1 (act g A).2.2 γ hγ : Matrix2) =
      (g.val (q.q 0 x) : Matrix2) * (curveHolonomy (𝓡 3) A.val A.2.1 A.2.2 γ hγ : Matrix2) *
      (((g.val (q.q 0 x))⁻¹ : SU2) : Matrix2) at hM
    simpa only [actualMatrixAdjointBy, ← actualNativeSU2_inverse_is_star] using hM
  · simp only [actualOriginalInteriorRebasedHolonomy,dif_neg hx,actualMatrixAdjointBy,mul_zero,zero_mul]

private def actualMatrixAdjointCLM (g : SU2) : Matrix2 →L[ℝ] Matrix2 :=
  (show Matrix2 →ₗ[ℝ] Matrix2 from
    { toFun := actualMatrixAdjointBy g
      map_add' := fun X Y => by simp only [actualMatrixAdjointBy,mul_add,add_mul]
      map_smul' := fun c X => actualMatrixAdjointBy_real_smul g c X }).toContinuousLinearMap

private def actualMatrixAdjointRows (g : SU2) : Rows →L[ℝ] Rows :=
  (show Rows →ₗ[ℝ] Rows from
    { toFun := fun X i => actualMatrixAdjointCLM g (X i)
      map_add' := fun X Y => by
        funext i
        exact map_add (actualMatrixAdjointCLM g) (X i) (Y i)
      map_smul' := fun c X => by
        funext i
        exact map_smul (actualMatrixAdjointCLM g) c (X i) }).toContinuousLinearMap

private theorem actualInteriorDuhamelPackedBank_covariant {K : Representative}
    (ν : ℕ) (q : IntrinsicTori K 1) (A : SmoothConnection K) (g : SmoothGauge K) (x : D3) :
    actualInteriorDuhamelPackedBank ν q (act g A) x =
      actualMatrixAdjointRows (g.val (q.q 0 x)) (actualInteriorDuhamelPackedBank ν q A x) := by
  funext i
  change _ = actualMatrixAdjointBy (g.val (q.q 0 x)) (actualInteriorDuhamelPackedBank ν q A x i)
  simp only [actualInteriorDuhamelPackedBank,
    actualOriginalRebasedHolonomy_common_native_gauge,actualSkewTraceProjection_commutes_native_adjoint,
    actualMatrixAdjointBy_real_smul]

example : ∀ (K : Representative) (ν : ℕ) (hν : (ν : ℝ) ≠ 0) (Y : Complement K → ActualPhysicalMatrixRows)
    (hY : ContMDiff (𝓡 3) 𝓘(ℝ,ActualPhysicalMatrixRows) ∞ Y)
    (hSu : ∀ p i, Y p i ∈ su2) (p : Complement K) (j : Fin 3),
    (actualFramePackedPhysicalOneForm ν hν Y hY hSu).val p
      (patchedConeFrame K (ν : ℝ) 1 p j) = Y p j :=
  fun _ => actualFramePackedPhysicalOneForm_reads_exact_rows

example : ∀ (K : Representative) (ν : ℕ) (hν : (ν : ℝ) ≠ 0) (B : SmoothConnection K)
    (p : Complement K) (u : TangentSpace (𝓡 3) p) (M : Matrix2),
    - ∑ i : Fin 3, actualHalfRealTrace
      ((patchedConeCoframe K (ν : ℝ) 1 p i u • M) *
        B.val p (patchedConeFrame K (ν : ℝ) 1 p i)) =
      - actualHalfRealTrace (M * B.val p u) :=
  fun _ => actualPairedFramePack_is_original_spatial_trace

example : ∀ (K : Representative) (ν : ℕ) (hν : (ν:ℝ) ≠ 0)
    (q : IntrinsicTori K 1) (A : SmoothConnection K),
    ContDiffOn ℝ ∞ (actualInteriorDuhamelPackedBank ν q A)
      ((Set.univ : Set ℝ) ×ˢ Metric.ball (0:ℂ) 1) :=
  fun _ => actualInteriorDuhamelPackedBank_contDiffOn

example : ∀ (K : Representative) (q : IntrinsicTori K 1) (A : SmoothConnection K)
    (g : SmoothGauge K) (x : ℝ × ℂ),
    actualOriginalInteriorRebasedHolonomy q (act g A) x =
      actualMatrixAdjointBy (g.val (q.q 0 x)) (actualOriginalInteriorRebasedHolonomy q A x) :=
  fun _ => actualOriginalRebasedHolonomy_common_native_gauge

#print axioms actualFramePackedPhysicalOneForm_reads_exact_rows
#print axioms actualPairedFramePack_is_original_spatial_trace
#print axioms actualInteriorDuhamelPackedBank_contDiffOn
#print axioms actualOriginalRebasedHolonomy_common_native_gauge
#print axioms actualInteriorDuhamelPackedBank_covariant

end KnotHolonomy.ProofExecution20261113.OriginalBoundaryInteriorSignedTraceAtomHasItsActualSmoothPhysicalGradient

noncomputable section
open Set MeasureTheory Filter
open scoped Topology Manifold ContDiff
open KnotHolonomy.Family
open KnotHolonomy.Family.KnotComplement (Complement)
open KnotHolonomy.Dots.Development.HolonomyPerturbation
open KnotHolonomy.Dots.Development.SphereIntegration

namespace KnotHolonomy.ProofExecution20261113.OriginalBoundaryInteriorSignedTraceAtomHasItsActualSmoothPhysicalGradient

local notation "D3" => ℝ × ℂ
local notation "Rows" => Fin 3 → Matrix2

/-- Smooth extension by zero forced by the actual compact interior support
of the scalar factor; no regularity is imposed outside the open disk. -/
private theorem actualSupportedBank_contDiff
    {X V : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : X → ℝ) (hf : ContDiff ℝ ∞ f) (F : X → V)
    {U : Set X} (hU : IsOpen U) (hSupp : tsupport f ⊆ U)
    (hF : ContDiffOn ℝ ∞ F U) :
    ContDiff ℝ ∞ (fun x => f x • F x) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ U
  · have hEq : (fun y => f y • F y) = f • F := by funext y; rfl
    rw [hEq]
    exact hf.contDiffAt.smul ((hF x hx).contDiffAt (hU.mem_nhds hx))
  · have hc : x ∈ (tsupport f)ᶜ := fun hy => hx (hSupp hy)
    have hEq : (fun y => f y • F y) =ᶠ[𝓝 x] fun _ => (0:V) := by
      filter_upwards [(isClosed_tsupport f).isOpen_compl.mem_nhds hc] with y hy
      exact (congrArg (fun a : ℝ => a • F y) (image_eq_zero_of_notMem_tsupport hy)).trans (zero_smul ℝ _)
    exact (contDiffAt_const : ContDiffAt ℝ ∞ (fun _ : X => (0:V)) x).congr_of_eventuallyEq hEq

private theorem actualSupportedBank_tsupport
    {X V : Type*} [TopologicalSpace X] [AddCommGroup V] [Module ℝ V]
    (f : X → ℝ) (F : X → V) :
    tsupport (fun x => f x • F x) ⊆ tsupport f := by
  apply closure_minimal _ (isClosed_tsupport f)
  intro x hx
  apply subset_tsupport f
  intro hz
  exact hx (by simp only [hz,zero_smul])

private theorem actualCutoffProduct_tsupport
    (ζ : ℝ → ℝ) (δ : ℂ → ℝ) :
    tsupport (fun x : D3 => ζ x.1 * δ x.2) ⊆ tsupport ζ ×ˢ tsupport δ := by
  apply closure_minimal _ ((isClosed_tsupport ζ).prod (isClosed_tsupport δ))
  intro x hx
  refine ⟨subset_tsupport ζ ?_,subset_tsupport δ ?_⟩
  · exact fun hz => hx (by change ζ x.1 * δ x.2 = 0; rw [hz,zero_mul])
  · exact fun hd => hx (by change ζ x.1 * δ x.2 = 0; rw [hd,mul_zero])

/-- Zero-extended actual sheet support cannot pick up points outside the
physical image of the compact supported source, regardless of overlaps. -/
private theorem actualSingleSheet_support_inside_image
    {K : Representative} {q : D3 → Complement K}
    (H : OpenPartialHomeomorph D3 (Complement K)) (hH : Set.EqOn H q H.source)
    (jac : Complement K → ℝ) (F : D3 → Rows)
    (hSource : tsupport F ⊆ H.source)
    {C : Set (Complement K)} (hC : IsClosed C)
    (hImage : q '' tsupport F ⊆ C) :
    tsupport (fun p => @ite Rows (p ∈ H.target) (Classical.propDecidable _) (jac p • F (H.symm p)) 0) ⊆ C := by
  classical
  apply closure_minimal _ hC
  intro p hp
  by_cases h : p ∈ H.target
  · have hn : F (H.symm p) ≠ 0 := by
      intro hf
      exact hp (by simp only [if_pos h,hf,smul_zero])
    have hS : H.symm p ∈ tsupport F := subset_tsupport F hn
    have hpEq : q (H.symm p) = p :=
      (hH (hSource hS)).symm.trans (H.right_inv h)
    exact hImage ⟨H.symm p,hS,hpEq⟩
  · exact False.elim (hp (if_neg h))

end KnotHolonomy.ProofExecution20261113.OriginalBoundaryInteriorSignedTraceAtomHasItsActualSmoothPhysicalGradient

noncomputable section
open Set MeasureTheory
open scoped Topology Manifold ContDiff
open KnotHolonomy.FullContracts20261013.FloerPerturbations

namespace KnotHolonomy.ProofExecution20261113.OriginalBoundaryInteriorSignedTraceAtomHasItsActualSmoothPhysicalGradient

private theorem actualNativeSignedDiskSupport_shrinks (ρ : IntrinsicDiskForm)
    (hρ : tsupport ρ.density ⊆ Metric.ball (0:ℂ) 1) :
    ∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧ tsupport ρ.density ⊆ Metric.closedBall (0:ℂ) r := by
  have hC : IsCompact (tsupport ρ.density) :=
    (isCompact_closedBall (0:ℂ) 1).of_isClosed_subset (isClosed_tsupport ρ.density)
      (hρ.trans Metric.ball_subset_closedBall)
  by_cases hN : (tsupport ρ.density).Nonempty
  · obtain ⟨z,hz,hmax⟩ := hC.exists_isMaxOn hN continuous_norm.continuousOn
    have hlt : ‖z‖ < 1 := by simpa only [Metric.mem_ball,dist_zero_right] using hρ hz
    refine ⟨‖z‖,norm_nonneg _,hlt,?_⟩
    intro w hw
    exact Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact hmax hw)
  · exact ⟨0,le_refl _,zero_lt_one,fun z hz => (hN ⟨z,hz⟩).elim⟩

private theorem actualNativeInteriorSignedDiskDensity_contDiff (ρ : IntrinsicDiskForm)
    (hρ : tsupport ρ.density ⊆ Metric.ball (0:ℂ) 1) :
    ContDiff ℝ ∞ ρ.density := by
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz : z ∈ tsupport ρ.density
  · exact ρ.smooth_at z ((by simpa only [Metric.mem_ball,dist_zero_right] using hρ hz :
      ‖z‖ < 1).le)
  · have h0 : ρ.density =ᶠ[𝓝 z] fun _ => (0:ℝ) := by
      filter_upwards [(isClosed_tsupport ρ.density).isOpen_compl.mem_nhds hz] with x hx
      exact image_eq_zero_of_notMem_tsupport hx
    exact (contDiffAt_const : ContDiffAt ℝ ∞ (fun _ : ℂ => (0:ℝ)) z).congr_of_eventuallyEq h0

end KnotHolonomy.ProofExecution20261113.OriginalBoundaryInteriorSignedTraceAtomHasItsActualSmoothPhysicalGradient

noncomputable section
open Set MeasureTheory Filter
open scoped Topology Manifold ContDiff
open KnotHolonomy.ProofExecution20261113.OriginalBoundaryHolonomyToriHaveTheirActualSmoothPeriodIntegral

namespace KnotHolonomy.ProofExecution20261113.OriginalBoundaryInteriorSignedTraceAtomHasItsActualSmoothPhysicalGradient

private abbrev actualPeriodWeight (t : ℝ) : ℝ :=
  Real.smoothTransition (t+1) - Real.smoothTransition t

/-- Fubini for the signed cutoff on the true product volume. A spatial
point outside the actual signed density support needs no period or
regularity assumption. In the native call product integrability is
proved by smoothness and compact support of the actual packed row. -/
private theorem actualSignedPhysicalPeriodFubini
    (δ : ℂ → ℝ) (f : ℝ × ℂ → ℝ)
    (hI : Integrable (fun x : ℝ × ℂ => (actualPeriodWeight x.1 * δ x.2) * f x)
      ((volume : Measure ℝ).prod (volume : Measure ℂ)))
    (hf : ∀ z, δ z ≠ 0 →
      Function.Periodic (fun t => f (t,z)) 1 ∧
      IntegrableOn (fun t => f (t,z)) (Set.Icc (-1:ℝ) 1)) :
    (∫ x : ℝ × ℂ, (actualPeriodWeight x.1 * δ x.2) * f x
      ∂((volume : Measure ℝ).prod (volume : Measure ℂ))) =
      ∫ z : ℂ, δ z * (∫ t in Set.Icc (0:ℝ) 1, f (t,z)) := by
  rw [MeasureTheory.integral_prod_symm _ hI]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro z
  change (∫ t : ℝ, (actualPeriodWeight t * δ z) * f (t,z)) =
    δ z * (∫ t in Set.Icc (0:ℝ) 1, f (t,z))
  by_cases hz : δ z = 0
  · simp only [hz,mul_zero,zero_mul,integral_zero]
  · have h := the_same_original_boundary_holonomy_tori_have_their_actual_smooth_period_integral
    dsimp only at h
    have hCut := (h.2.2.2.2.2.1 ℝ (fun t => f (t,z)) (hf z hz).1 (hf z hz).2).2
    have hEx : (fun t => (actualPeriodWeight t * δ z) * f (t,z)) =
        fun t => δ z * (actualPeriodWeight t • f (t,z)) := by
      funext t
      simp only [smul_eq_mul]
      ring
    rw [hEx,integral_const_mul,hCut]

end KnotHolonomy.ProofExecution20261113.OriginalBoundaryInteriorSignedTraceAtomHasItsActualSmoothPhysicalGradient

noncomputable section
open Set MeasureTheory
open scoped Topology Manifold ContDiff
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.FullContracts20261013.FloerPerturbations
open KnotHolonomy.FullContracts20261013.CobordismPerturbations
open KnotHolonomy.ProofExecution20261113.OriginalBoundaryHolonomyToriHaveTheirActualConeSheetTranspose

namespace KnotHolonomy.ProofExecution20261113.OriginalBoundaryInteriorSignedTraceAtomHasItsActualSmoothPhysicalGradient

local notation "D3" => ℝ × ℂ
local notation "Rows" => ActualPhysicalMatrixRows

/-- The old geometrically fixed sheet/Jacobian bank applied to smooth
compactly supported rows. All weights and inverses are chosen from the
actual torus, before the row or the physical test is given. -/
private theorem actualConeSheetPhysicalRowPush {K : Representative}
    (q : IntrinsicTori K 1) (ρ : IntrinsicDiskForm) (ν : ℕ) (hν : (ν:ℝ) ≠ 0)
    (R : ℝ) (hR : 0 ≤ R) (hR1 : R < 1) :
    let C := Icc (-1:ℝ) 1 ×ˢ Metric.closedBall (0:ℂ) R
    let a := q.q 0
    let μ := patchedConeMeasure K (ν:ℝ)
    ∃ push : (D3 → Rows) → (Complement K → Rows),
      (∀ (L : Complement K → Rows →L[ℝ] Rows) (F : D3 → Rows) (p : Complement K),
        push (fun x => L (a x) (F x)) p = L p (push F p)) ∧
      ∀ (F : D3 → Rows), ContDiff ℝ ∞ F → tsupport F ⊆ C →
      ContMDiff (𝓡 3) 𝓘(ℝ,Rows) ∞ (push F) ∧
      tsupport (push F) ⊆ a '' C ∧
      ((∀ x i, F x i ∈ su2) → (∀ p i, push F p i ∈ su2) ∧
      ∀ B : SmoothConnection K,
        Integrable (fun x => actualPhysicalRowTest ν B (a x) (F x)) volume ∧
        Integrable (fun p => actualPhysicalRowTest ν B p (push F p)) μ ∧
        (∫ x, actualPhysicalRowTest ν B (a x) (F x)) =
          ∫ p, actualPhysicalRowTest ν B p (push F p) ∂μ) := by
  classical
  dsimp only
  let C := Icc (-1:ℝ) 1 ×ˢ Metric.closedBall (0:ℂ) R
  let a := q.q 0
  let μ := patchedConeMeasure K (ν:ℝ)
  let P := actualNativeInteriorTraceAtom q ρ
  have hν' : 0 < (ν:ℝ) := lt_of_le_of_ne (Nat.cast_nonneg _) hν.symm
  obtain ⟨L,n,H,w,_,hComp,hPartition,hParts⟩ :=
    the_same_original_boundary_holonomy_tori_have_their_actual_cone_sheet_transpose K P R (ν:ℝ) hR hR1 hν' 1 ⟨0,P.arity_pos⟩
  let e := complementCoordinates K (1:Circle)
  let E := complementCoordinateDiffeomorph K (1:Circle)
  let inv (j : Fin n) (y : R3) := if h : y ∈ complementCoordinateOpen K 1 then
    L ((H j).symm (E.symm ⟨y,h⟩)) else 0
  let jac (j : Fin n) (p : Complement K) :=
    |LinearMap.det (fderiv ℝ (inv j) (e p)).toLinearMap| / nativeConeCoordinateDensity K (ν:ℝ) 1 p
  let localF (F : D3 → Rows) (j : Fin n) (x : D3) := w j x • F x
  let output (F : D3 → Rows) (j : Fin n) (p : Complement K) :=
    if p ∈ (H j).target then jac j p • localF F j ((H j).symm p) else 0
  let push (F : D3 → Rows) (p : Complement K) := ∑ j : Fin n, output F j p
  refine ⟨push,?_,?_⟩
  · intro M F p
    change (∑ j : Fin n, output (fun x => M (a x) (F x)) j p) =
      M p (∑ j : Fin n, output F j p)
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro j _
    by_cases ht : p ∈ (H j).target
    · have hs := (H j).map_target ht
      have heq : a ((H j).symm p) = p := ((hParts j).1 hs).symm.trans ((H j).right_inv ht)
      simp only [output,if_pos ht,localF,heq,map_smul]
    · simp only [output,if_neg ht,map_zero]
  intro F hF hSC
  have hC : IsClosed (a '' C) := hComp.isClosed
  have hOut (j : Fin n) :
      ContMDiff (𝓡 3) 𝓘(ℝ,Rows) ∞ (output F j) ∧
      tsupport (output F j) ⊆ a '' C ∧
      ∀ B : SmoothConnection K,
        Integrable (fun x => actualPhysicalRowTest ν B (a x) (localF F j x)) volume ∧
        Integrable (fun p => actualPhysicalRowTest ν B p (output F j p)) μ ∧
        (∫ x, actualPhysicalRowTest ν B (a x) (localF F j x)) =
          ∫ p, actualPhysicalRowTest ν B p (output F j p) ∂μ := by
    rcases hParts j with ⟨hEq,hw,hwC,hwS,_,_,_,hT⟩
    have hSupport : tsupport (localF F j) ⊆ tsupport (w j) := actualSupportedBank_tsupport _ _
    have hSupportF : tsupport (localF F j) ⊆ tsupport F := by
      apply closure_minimal _ (isClosed_tsupport F)
      intro x hx
      apply subset_tsupport F
      intro h
      exact hx (by simp only [localF,h,smul_zero])
    have hwF : ContDiff ℝ ∞ (localF F j) := by
      have he : localF F j = w j • F := by funext x; rfl
      rw [he]
      exact hw.smul hF
    obtain ⟨hM,_,_,hMain⟩ := hT Rows ℝ (localF F j) hwF
      (hwC.of_isClosed_subset (isClosed_tsupport (localF F j)) hSupport) (hSupport.trans hwS)
    exact ⟨hM,actualSingleSheet_support_inside_image (H j) hEq (jac j) (localF F j)
      (hSupport.trans hwS) hC (image_mono (hSupportF.trans hSC)),
      fun B => hMain (actualPhysicalRowTest ν B) (actualPhysicalRowTest_continuous ν hν B)⟩
  refine ⟨?_,?_,?_⟩
  · change ContMDiff (𝓡 3) 𝓘(ℝ,Rows) ∞ (fun p => ∑ j : Fin n, output F j p)
    apply contMDiff_finsetSum
    intro j _
    exact (hOut j).1
  · apply closure_minimal _ hC
    intro p hp
    by_contra hpc
    apply hp
    change (∑ j : Fin n, output F j p) = 0
    apply Finset.sum_eq_zero
    intro j _
    exact image_eq_zero_of_notMem_tsupport (fun hj => hpc ((hOut j).2.1 hj))
  · intro hSu
    refine ⟨?_,?_⟩
    · intro p i
      change (∑ j : Fin n, output F j p) i ∈ su2
      rw [Finset.sum_apply]
      apply su2.sum_mem
      intro j _
      by_cases h : p ∈ (H j).target
      · change (if p ∈ (H j).target then jac j p • localF F j ((H j).symm p) else 0) i ∈ su2
        rw [if_pos h]
        exact su2.smul_mem _ (su2.smul_mem _ (hSu _ _))
      · have h0 : output F j p = 0 := if_neg h
        rw [h0]
        exact su2.zero_mem
    · intro B
      have hEqF : (fun x => ∑ j : Fin n, localF F j x) = F := by
        funext x
        by_cases hx : x ∈ C
        · change (∑ j : Fin n, w j x • F x) = F x
          rw [← Finset.sum_smul,hPartition x hx,one_smul]
        · have h0 : F x = 0 := image_eq_zero_of_notMem_tsupport (fun hy => hx (hSC hy))
          simp only [localF,h0,smul_zero,Finset.sum_const_zero]
      let P₁ (j : Fin n) (x : D3) := actualPhysicalRowTest ν B (a x) (localF F j x)
      let P₂ (j : Fin n) (p : Complement K) := actualPhysicalRowTest ν B p (output F j p)
      have h₁ (j : Fin n) : Integrable (P₁ j) volume := ((hOut j).2.2 B).1
      have h₂ (j : Fin n) : Integrable (P₂ j) μ := ((hOut j).2.2 B).2.1
      have hR₁ : (fun x => actualPhysicalRowTest ν B (a x) (F x)) =
          fun x => ∑ j : Fin n, P₁ j x := by
        funext x
        change _ = ∑ j : Fin n, actualPhysicalRowTest ν B (a x) (localF F j x)
        rw [← map_sum,congrFun hEqF x]
      have hR₂ : (fun p => actualPhysicalRowTest ν B p (push F p)) =
          fun p => ∑ j : Fin n, P₂ j p := by
        funext p
        exact map_sum (actualPhysicalRowTest ν B p) (fun j => output F j p) Finset.univ
      rw [hR₁,hR₂]
      refine ⟨integrable_finsetSum _ (fun j _ => h₁ j),integrable_finsetSum _ (fun j _ => h₂ j),?_⟩
      rw [integral_finsetSum _ (fun j _ => h₁ j),integral_finsetSum _ (fun j _ => h₂ j)]
      exact Finset.sum_congr rfl (fun j _ => ((hOut j).2.2 B).2.2)

end KnotHolonomy.ProofExecution20261113.OriginalBoundaryInteriorSignedTraceAtomHasItsActualSmoothPhysicalGradient

noncomputable section
open Set MeasureTheory Filter
open scoped Topology Manifold ContDiff
open KnotHolonomy.Family.KnotComplement (Complement)
open KnotHolonomy.FullContracts20261013.FloerPerturbations
open KnotHolonomy.FullContracts20261013.CobordismPerturbations
open KnotHolonomy.Dots.Development.HolonomyPerturbation
open KnotHolonomy.Dots.Development.SphereIntegration

namespace KnotHolonomy.ProofExecution20261113.OriginalBoundaryInteriorSignedTraceAtomHasItsActualSmoothPhysicalGradient

example : ∀ (ρ : IntrinsicDiskForm), tsupport ρ.density ⊆ Metric.ball (0:ℂ) 1 →
    ∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧ tsupport ρ.density ⊆ Metric.closedBall (0:ℂ) r := @actualNativeSignedDiskSupport_shrinks
#print axioms actualNativeSignedDiskSupport_shrinks

example : ∀ (δ : ℂ → ℝ) (f : ℝ × ℂ → ℝ),
    Integrable (fun x : ℝ × ℂ => ((Real.smoothTransition (x.1+1) - Real.smoothTransition x.1) * δ x.2) * f x)
      ((volume : Measure ℝ).prod (volume : Measure ℂ)) →
    (∀ z, δ z ≠ 0 →
      Function.Periodic (fun t => f (t,z)) 1 ∧
      IntegrableOn (fun t => f (t,z)) (Set.Icc (-1:ℝ) 1)) →
    (∫ x : ℝ × ℂ, ((Real.smoothTransition (x.1+1) - Real.smoothTransition x.1) * δ x.2) * f x
      ∂((volume : Measure ℝ).prod (volume : Measure ℂ))) =
      ∫ z : ℂ, δ z * (∫ t in Set.Icc (0:ℝ) 1, f (t,z)) := @actualSignedPhysicalPeriodFubini
#print axioms actualSignedPhysicalPeriodFubini

example : ∀ (K : Representative) (q : IntrinsicTori K 1) (ρ : IntrinsicDiskForm) (ν : ℕ) (hν : (ν:ℝ) ≠ 0)
    (R : ℝ), 0 ≤ R → R < 1 →
    let C := Icc (-1:ℝ) 1 ×ˢ Metric.closedBall (0:ℂ) R
    let a := q.q 0
    let μ := patchedConeMeasure K (ν:ℝ)
    ∃ push : ((ℝ × ℂ) → ActualPhysicalMatrixRows) → (Complement K → ActualPhysicalMatrixRows),
      (∀ (L : Complement K → ActualPhysicalMatrixRows →L[ℝ] ActualPhysicalMatrixRows)
          (F : (ℝ × ℂ) → ActualPhysicalMatrixRows) (p : Complement K),
        push (fun x => L (a x) (F x)) p = L p (push F p)) ∧
      ∀ (F : (ℝ × ℂ) → ActualPhysicalMatrixRows), ContDiff ℝ ∞ F → tsupport F ⊆ C →
      ContMDiff (𝓡 3) 𝓘(ℝ,ActualPhysicalMatrixRows) ∞ (push F) ∧
      tsupport (push F) ⊆ a '' C ∧
      ((∀ x i, F x i ∈ su2) → (∀ p i, push F p i ∈ su2) ∧
      ∀ B : SmoothConnection K,
        Integrable (fun x => actualPhysicalRowTest ν B (a x) (F x)) volume ∧
        Integrable (fun p => actualPhysicalRowTest ν B p (push F p)) μ ∧
        (∫ x, actualPhysicalRowTest ν B (a x) (F x)) =
          ∫ p, actualPhysicalRowTest ν B p (push F p) ∂μ) := @actualConeSheetPhysicalRowPush
#print axioms actualConeSheetPhysicalRowPush

end KnotHolonomy.ProofExecution20261113.OriginalBoundaryInteriorSignedTraceAtomHasItsActualSmoothPhysicalGradient
