import KnotHolonomy.ContractRevision20261025.NativePositiveNormalTransition
import KnotHolonomy.Dots.Development.ReferenceConnection.LogarithmicExactness
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import KnotHolonomy.ContractRevision20261027.NativeActualBoundaryFrameBundle

/-!
Exact actual B-dependent atlas prerequisite owner. Every embedded mathematical
body, original declaration guard, option, sign, norm, metric, determinant,
radius and quantifier is byte-identical to its individually SOURCE-passed file.
Existing qualified owners remain external. This owner has not yet been executed
as a whole; individual SOURCE passes do not provide a new strict qualification.
The full atlas/model union still has72 further declarations and the full atlas,
joint Raw, weighted transport and original nine obligations remain separate.
No native resource ceiling or gate is altered by this assembly.
-/


section ActualAtlasExactBody01

/-!
Literal normal-coordinate lift ingredients. A positive orthogonal normal
transition is converted to its actual first-column circle coefficient. The
root is an explicit rotated-log formula with any prescribed root at the
reference point. Its smoothness is proved in the base coefficient, so no
angular cut is removed from the normal fiber, including the axis.
-/

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open Set Function Filter Topology
open scoped ContDiff InnerProductSpace
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.Dots.Development.ReferenceConnection
open NormalCone CompatibleCover
open KnotHolonomy.FullContracts20261013.ASDNormalConventions
open KnotHolonomy.ContractRevision20261025.NativePositiveNormalTransition


namespace KnotHolonomy.ContractRevision20261026.NativeActualNormalTransitionLift

local notation "e" => EuclideanSpace.basisFun (Fin 2) ℝ

/-- A total Circle-valued expression, agreeing with the first column wherever
the actual normal transition is positive orthogonal. -/
def actualPositiveNormalCircle (g : Model 2 →L[ℝ] Model 2) : Circle :=
  normalPhase (g (e 0))

theorem actualPositiveNormalCircle_column_norm (g : Model 2 →L[ℝ] Model 2)
    (hg : PositiveOrthogonal g) : ‖g (e 0)‖ = 1 := by
  rw [positive_norm g hg]
  simp

theorem actualPositiveNormalCircle_coe (g : Model 2 →L[ℝ] Model 2)
    (hg : PositiveOrthogonal g) :
    (actualPositiveNormalCircle g : ℂ) = normalComplexCLM (g (e 0)) := by
  have hn := actualPositiveNormalCircle_column_norm g hg
  have hne : g (e 0) ≠ 0 := by
    intro h
    rw [h, norm_zero] at hn
    norm_num at hn
  rw [actualPositiveNormalCircle, normalPhase_coe hne, radialUnit, hn]
  simp

/-- Complex multiplication is deduced from the already verified original
positive-column algebra; no new complex-linearity assumption is introduced. -/
theorem actualPositiveNormalComplex (g : Model 2 →L[ℝ] Model 2)
    (hg : PositiveOrthogonal g) (v : Model 2) :
    normalComplexCLM (g v) = normalComplexCLM (g (e 0)) * normalComplexCLM v := by
  obtain ⟨h0, h1⟩ := positive_columns g hg
  rw [normalComplexCLM_coordinates (g v), normalComplexCLM_coordinates (g (e 0)),
    normalComplexCLM_coordinates v, linear_apply_zero g v, linear_apply_one g v, h0, h1]
  push_cast
  apply Complex.ext <;> simp <;> ring

theorem actualPositiveNormalCircle_rotation (g : Model 2 →L[ℝ] Model 2)
    (hg : PositiveOrthogonal g) (v : Model 2) :
    g v = normalRotation (actualPositiveNormalCircle g) v := by
  apply normalComplexCLM_injective
  rw [normalRotation_complex, actualPositiveNormalCircle_coe g hg]
  exact actualPositiveNormalComplex g hg v

/-- Smoothness of the existing full normal phase on its actual punctured domain. -/
theorem actualNormalPhase_coe_contDiffAt (z : Model 2) (hz : z ≠ 0) :
    ContDiffAt ℝ ∞ (fun w : Model 2 => (normalPhase w : ℂ)) z := by
  apply (normalComplexCLM.contDiff.contDiffAt.comp z
    (radialUnit_contDiffAt hz)).congr_of_eventuallyEq
  filter_upwards [(isOpen_ne_fun continuous_id continuous_const).mem_nhds hz] with w hw
  exact normalPhase_coe hw

theorem actualPositiveNormalCircle_contDiffAt {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] (g : V → Model 2 →L[ℝ] Model 2) (x : V)
    (hg : ContDiffAt ℝ ∞ g x) (hpos : PositiveOrthogonal (g x)) :
    ContDiffAt ℝ ∞ (fun y => (actualPositiveNormalCircle (g y) : ℂ)) x := by
  have hne : g x (e 0) ≠ 0 := by
    intro h
    have hn := actualPositiveNormalCircle_column_norm (g x) hpos
    rw [h, norm_zero] at hn
    norm_num at hn
  have hg0 : ContDiffAt ℝ ∞ (fun y => g y (e 0)) x :=
    hg.clm_apply (contDiffAt_const (c := e 0))
  have h := (actualNormalPhase_coe_contDiffAt (g x (e 0)) hne).comp x hg0
  simpa only [actualPositiveNormalCircle, Function.comp_def] using! h

theorem actualNormalRotation_coefficient (c : Circle) (v : Model 2) :
    normalRotation c v =
      Complex.orthonormalBasisOneI.repr ((c : ℂ) * normalComplexCLM v) := by
  apply normalComplexCLM_injective
  rw [normalRotation_complex]
  exact (Complex.orthonormalBasisOneI.repr.symm_apply_apply _).symm

/-- Smooth rotations through a variable actual coefficient, also at the zero
normal vector. This is the axis regularity used by the local lift. -/
theorem actualNormalRotation_contDiffAt {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] (c : V → Circle) (v : V → Model 2) (x : V)
    (hc : ContDiffAt ℝ ∞ (fun y => (c y : ℂ)) x)
    (hv : ContDiffAt ℝ ∞ v x) :
    ContDiffAt ℝ ∞ (fun y => normalRotation (c y) (v y)) x := by
  have h := (Complex.orthonormalBasisOneI.repr.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.contDiffAt).comp
    x (hc.mul (normalComplexCLM.contDiff.contDiffAt.comp x hv))
  simpa only [actualNormalRotation_coefficient, Function.comp_def] using! h

/-- The branch cut is rotated away from the reference coefficient c0. The
entire normal fiber is acted on by the resulting scalar rotation. -/
def actualCircleRootAround (nu : ℕ) (c0 d0 c : Circle) : Circle :=
  d0 * Circle.exp ((Complex.log (((c0⁻¹ * c : Circle) : ℂ))).im / (nu : ℝ))

theorem actualCircleRootAround_center (nu : ℕ) (c0 d0 : Circle) :
    actualCircleRootAround nu c0 d0 c0 = d0 := by
  simp [actualCircleRootAround]

theorem actualCircleRootAround_pow (nu : ℕ) (hnu : 0 < nu)
    (c0 d0 c : Circle) (hd0 : d0 ^ nu = c0) :
    actualCircleRootAround nu c0 d0 c ^ nu = c := by
  have hn : (nu : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hnu)
  rw [actualCircleRootAround, mul_pow, hd0, ← Circle.exp_natCast_mul]
  rw [mul_div_cancel₀ _ hn, Complex.log_im, Circle.exp_arg]
  exact mul_inv_cancel_left c0 c

/-- Smooth base variation on the actual rotated slit-plane neighborhood.
The normal vector is not an argument to the logarithm. -/
theorem actualCircleRootAround_contDiffAt_of_slit {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] (nu : ℕ) (c0 d0 : Circle) (f : V → Circle) (x : V)
    (hf : ContDiffAt ℝ ∞ (fun y => (f y : ℂ)) x)
    (hs : ((c0⁻¹ : Circle) : ℂ) * (f x : ℂ) ∈ Complex.slitPlane) :
    ContDiffAt ℝ ∞ (fun y => (actualCircleRootAround nu c0 d0 (f y) : ℂ)) x := by
  have hs' : (c0 : ℂ)⁻¹ * (f x : ℂ) ∈ Complex.slitPlane := by
    simpa only [Circle.coe_inv] using hs
  have hrot := rotatedArgument_contDiffAt (c0 : ℂ) (f x : ℂ) hs'
  have harg := hrot.comp x hf
  have ha := harg.div_const (nu : ℝ)
  have hb := Complex.ofRealCLM.contDiff.contDiffAt.comp x ha
  simpa only [actualCircleRootAround, Circle.coe_mul, Circle.coe_inv, Circle.coe_exp,
    Function.comp_def, rotatedArgument, Complex.ofRealCLM_apply] using!
    ((contDiffAt_const (c := (d0 : ℂ))).mul
      ((hb.mul (contDiffAt_const (c := Complex.I))).cexp))

/-- The chosen center automatically lies away from the rotated branch cut. -/
theorem actualCircleRootAround_contDiffAt {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] (nu : ℕ) (c0 d0 : Circle) (f : V → Circle) (x : V)
    (hf : ContDiffAt ℝ ∞ (fun y => (f y : ℂ)) x) (hx : f x = c0) :
    ContDiffAt ℝ ∞ (fun y => (actualCircleRootAround nu c0 d0 (f y) : ℂ)) x := by
  apply actualCircleRootAround_contDiffAt_of_slit nu c0 d0 f x hf
  rw [hx, ← Circle.coe_mul, inv_mul_cancel, Circle.coe_one]
  exact Complex.one_mem_slitPlane

/-- A concrete initial root, used only to choose a local branch. -/
def actualCircleRoot (nu : ℕ) (c : Circle) : Circle :=
  Circle.exp (Complex.arg (c : ℂ) / (nu : ℝ))

theorem actualCircleRoot_pow (nu : ℕ) (hnu : 0 < nu) (c : Circle) :
    actualCircleRoot nu c ^ nu = c := by
  have hn : (nu : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hnu)
  rw [actualCircleRoot, ← Circle.exp_natCast_mul, mul_div_cancel₀ _ hn, Circle.exp_arg]

/-- Every pair over the same rotated normal point determines a prescribed
root taking z to w. Axis points are included; the original cover preserves
radius and no new radial model is introduced. -/
theorem actualNormalLift_prescribed_root (nu : ℕ) (hnu : 0 < nu)
    (c : Circle) (z w : Model 2)
    (hw : coverMap nu w = normalRotation c (coverMap nu z)) :
    ∃ d : Circle, d ^ nu = c ∧ normalRotation d z = w := by
  have hn : ‖w‖ = ‖z‖ := by
    simpa only [coverMap_norm, normalRotation_norm] using congrArg norm hw
  by_cases hz : z = 0
  · have hw0 : w = 0 := norm_eq_zero.mp (by simpa [hz] using hn)
    refine ⟨actualCircleRoot nu c, actualCircleRoot_pow nu hnu c, ?_⟩
    simp [hz, hw0]
  · have hwne : w ≠ 0 := by
      intro h
      exact (norm_ne_zero_iff.mpr hz) (by simpa [h] using hn.symm)
    have hp : normalPhase w ^ nu = c * normalPhase z ^ nu := by
      simpa only [normalPhase_cover nu hwne,
        normalPhase_rotation c (coverMap_ne_zero nu hz), normalPhase_cover nu hz]
        using congrArg normalPhase hw
    refine ⟨normalPhase w / normalPhase z, ?_, normalRotation_phase_quotient hz hwne hn⟩
    rw [div_pow, hp, mul_div_cancel_right]

/-- The lifted coordinate has exactly the original radius-preserving cover
and the actual normal rotation beneath it. -/
theorem actualNormalLift_cover (nu : ℕ) (hnu : 0 < nu)
    (c0 d0 c : Circle) (hd0 : d0 ^ nu = c0) (z : Model 2) :
    coverMap nu (normalRotation (actualCircleRootAround nu c0 d0 c) z) =
      normalRotation c (coverMap nu z) := by
  rw [coverMap_rotation, actualCircleRootAround_pow nu hnu c0 d0 c hd0]

end KnotHolonomy.ContractRevision20261026.NativeActualNormalTransitionLift
end
end ActualAtlasExactBody01

section ActualAtlasExactBody02

/-!
Actual full overlap geometry for the same B-dependent charts. The literal
normal-coordinate transition is fiber-linear on the whole true overlap,
including the axis. This is inherited from the already constructed normal
bundle charts through their actual source/target restrictions. No extension
of a punctured phase quotient is postulated.
-/

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open Set Function Filter Topology Bundle Manifold
open scoped Topology ContDiff Manifold Bundle InnerProductSpace
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 Completion ASDGeometry ASDNormalConventions ASDSectors
open KnotHolonomy.ContractRevision20261025
open NativeActualNormalQuotientBundle NativeActualNormalBundleCore NativeNormalCurvatureTensor
open NativeActualSurfaceOrientationCoefficient
open KnotHolonomy.ContractRevision20261026
open NativeActualBoundaryNormalCharts NativeActualFinalConeMetricData
open NativeActualPreferredBaseRestrictedNormalCharts NativeActualPreferredConeOverlap
open NativeActualRelativeGaugedNormalCharts NativeActualRelativeEndFlatConnection
open NativeActualRelativeGaugedNormalFrame NativeActualRelativeGaugedNormalTransition
open NativeActualNormalTransitionLift
open KnotHolonomy.Dots.Development.ReferenceConnection
open KnotHolonomy.Dots.Development.SingularAnalysis.CompatibleCover


namespace KnotHolonomy.ContractRevision20261026.NativeActualBoundaryTransitionGeometry

universe u
variable {K : Representative} {d : ImmersedDisk K}
variable (G : Geometry d) (E : FramedSU2Bundle.{u} d G)
variable (nu ell : ℕ) (B : ASDReference.BoundaryConnections (K := K))
variable (hB : ASDReference.BoundaryNormalForm nu ell B)

theorem actualBoundaryChart_source_subset_gauged (s : Surface d) :
    (actualBoundaryNormalChart G E nu ell B hB s).chart.source ⊆
      (actualRelativeGaugedNormalChart G s).chart.source := by
  intro z hz
  have hf := ((actualBoundaryNormalChart_source G E nu ell B hB s z).mp hz).1
  have hp := ((actualFinalNormalChart_source G s z).mp hf).1
  exact ((actualPreferredRestrictedNormalChart_source G s z).mp hp).1

theorem actualBoundaryChart_target_subset_gauged (s : Surface d) :
    (actualBoundaryNormalChart G E nu ell B hB s).chart.target ⊆
      (actualRelativeGaugedNormalChart G s).chart.target := by
  intro x hx
  exact actualPreferredRestrictedNormalChart_target_subset G s
    (actualFinalNormalChart_target_subset_preferred G s
      (((actualBoundaryNormalChart_target G E nu ell B hB s x).mp hx).1))

theorem actualBoundaryChart_apply_gauged (s : Surface d) (z : Model 4) :
    (actualBoundaryNormalChart G E nu ell B hB s).chart z =
      (actualRelativeGaugedNormalChart G s).chart z :=
  (actualBoundaryNormalChart_apply G E nu ell B hB s z).trans
    ((actualFinalNormalChart_apply G s z).trans
      (actualPreferredRestrictedNormalChart_apply G s z))

theorem actualBoundaryChart_symm_apply_gauged (s : Surface d) (x : Ambient d) :
    (actualBoundaryNormalChart G E nu ell B hB s).chart.symm x =
      (actualRelativeGaugedNormalChart G s).chart.symm x :=
  (actualBoundaryNormalChart_symm_apply G E nu ell B hB s x).trans
    ((actualFinalNormalChart_symm_apply G s x).trans
      (actualPreferredRestrictedNormalChart_symm_apply G s x))

theorem actualBoundaryNormalTransition_gauged (s t : Surface d) :
    normalTransition G (actualBoundaryNormalChart G E nu ell B hB s)
        (actualBoundaryNormalChart G E nu ell B hB t) =
      normalTransition G (actualRelativeGaugedNormalChart G s)
        (actualRelativeGaugedNormalChart G t) := by
  have hmap :
      (fun z : Model 4 => (actualBoundaryNormalChart G E nu ell B hB t).chart.symm
        ((actualBoundaryNormalChart G E nu ell B hB s).chart z)) =
      (fun z : Model 4 => (actualRelativeGaugedNormalChart G t).chart.symm
        ((actualRelativeGaugedNormalChart G s).chart z)) := by
    funext z
    rw [actualBoundaryChart_apply_gauged, actualBoundaryChart_symm_apply_gauged]
  funext x
  unfold normalTransition
  rw [hmap]

theorem actualBoundaryBaseTransition_gauged (s t : Surface d) :
    baseTransition G (actualBoundaryNormalChart G E nu ell B hB s)
        (actualBoundaryNormalChart G E nu ell B hB t) =
      baseTransition G (actualRelativeGaugedNormalChart G s)
        (actualRelativeGaugedNormalChart G t) := by
  funext x
  unfold baseTransition
  rw [actualBoundaryChart_apply_gauged, actualBoundaryChart_symm_apply_gauged]

/-- Equality of the full actual chart transition, not only its axis derivative. -/
theorem actualBoundaryTransition_components (s t : Surface d) (z : Model 4)
    (hz : z ∈ (actualBoundaryNormalChart G E nu ell B hB s).chart.source)
    (hzt : (actualBoundaryNormalChart G E nu ell B hB s).chart z ∈
      (actualBoundaryNormalChart G E nu ell B hB t).chart.target) :
    let F := fun y : Model 4 => (actualBoundaryNormalChart G E nu ell B hB t).chart.symm
      ((actualBoundaryNormalChart G E nu ell B hB s).chart y)
    baseCoordinates (F z) = baseTransition G (actualBoundaryNormalChart G E nu ell B hB s)
        (actualBoundaryNormalChart G E nu ell B hB t) (baseCoordinates z) ∧
      normalProjection (F z) = normalTransition G (actualBoundaryNormalChart G E nu ell B hB s)
        (actualBoundaryNormalChart G E nu ell B hB t) (baseCoordinates z) (normalProjection z) := by
  have hgt := actualBoundaryChart_target_subset_gauged G E nu ell B hB t hzt
  rw [actualBoundaryChart_apply_gauged] at hgt
  simp only [actualBoundaryChart_apply_gauged, actualBoundaryChart_symm_apply_gauged,
    actualBoundaryBaseTransition_gauged, actualBoundaryNormalTransition_gauged]
  exact actualGaugedTransition_components G s t z
    (actualBoundaryChart_source_subset_gauged G E nu ell B hB s hz) hgt

/-- The identities hold throughout a genuine open overlap neighborhood. -/
theorem actualBoundaryTransition_germs (s t : Surface d) (z : Model 4)
    (hz : z ∈ (actualBoundaryNormalChart G E nu ell B hB s).chart.source)
    (hzt : (actualBoundaryNormalChart G E nu ell B hB s).chart z ∈
      (actualBoundaryNormalChart G E nu ell B hB t).chart.target) :
    let F := fun y : Model 4 => (actualBoundaryNormalChart G E nu ell B hB t).chart.symm
      ((actualBoundaryNormalChart G E nu ell B hB s).chart y)
    let b := baseTransition G (actualBoundaryNormalChart G E nu ell B hB s)
      (actualBoundaryNormalChart G E nu ell B hB t)
    let g := normalTransition G (actualBoundaryNormalChart G E nu ell B hB s)
      (actualBoundaryNormalChart G E nu ell B hB t)
    ((fun y => baseCoordinates (F y)) =ᶠ[𝓝 z] (fun y => b (baseCoordinates y))) ∧
      ((fun y => normalProjection (F y)) =ᶠ[𝓝 z]
        (fun y => g (baseCoordinates y) (normalProjection y))) := by
  have hgt := actualBoundaryChart_target_subset_gauged G E nu ell B hB t hzt
  rw [actualBoundaryChart_apply_gauged] at hgt
  simp only [actualBoundaryChart_apply_gauged, actualBoundaryChart_symm_apply_gauged,
    actualBoundaryBaseTransition_gauged, actualBoundaryNormalTransition_gauged]
  exact actualGaugedTransition_germs G s t z
    (actualBoundaryChart_source_subset_gauged G E nu ell B hB s hz) hgt

/-- Positivity at the base of every actual overlap point is obtained from
its parent normal-bundle axis point. No axis-saturation assumption is added
to the B-dependent restricted source. -/
theorem actualBoundaryNormalTransition_positive (s t : Surface d) (z : Model 4)
    (hz : z ∈ (actualBoundaryNormalChart G E nu ell B hB s).chart.source)
    (hzt : (actualBoundaryNormalChart G E nu ell B hB s).chart z ∈
      (actualBoundaryNormalChart G E nu ell B hB t).chart.target) :
    PositiveOrthogonal (normalTransition G (actualBoundaryNormalChart G E nu ell B hB s)
      (actualBoundaryNormalChart G E nu ell B hB t) (baseCoordinates z)) := by
  have hgt := actualBoundaryChart_target_subset_gauged G E nu ell B hB t hzt
  rw [actualBoundaryChart_apply_gauged] at hgt
  have haxis := actualGaugedOverlap_axis G s t z
    (actualBoundaryChart_source_subset_gauged G E nu ell B hB s hz) hgt
  rw [actualBoundaryNormalTransition_gauged]
  exact (actualRelativeEndCorrectedConnection_transition G s t (baseCoordinates z)
    haxis.1 haxis.2).1

/-- Actual base smoothness at the base of every full overlap point, including
points whose B-restricted source did not retain its parent axis point. -/
theorem actualBoundaryBaseTransition_contDiffAt (s t : Surface d) (z : Model 4)
    (hz : z ∈ (actualBoundaryNormalChart G E nu ell B hB s).chart.source)
    (hzt : (actualBoundaryNormalChart G E nu ell B hB s).chart z ∈
      (actualBoundaryNormalChart G E nu ell B hB t).chart.target) :
    ContDiffAt ℝ ∞ (baseTransition G (actualBoundaryNormalChart G E nu ell B hB s)
      (actualBoundaryNormalChart G E nu ell B hB t)) (baseCoordinates z) := by
  have hgt := actualBoundaryChart_target_subset_gauged G E nu ell B hB t hzt
  rw [actualBoundaryChart_apply_gauged] at hgt
  have haxis := actualGaugedOverlap_axis G s t z
    (actualBoundaryChart_source_subset_gauged G E nu ell B hB s hz) hgt
  rw [actualBoundaryBaseTransition_gauged]
  exact baseTransition_smoothAt G (actualRelativeGaugedNormalChart G s)
    (actualRelativeGaugedNormalChart G t) (baseCoordinates z) haxis.1 haxis.2

theorem actualBoundaryNormalTransition_contDiffAt (s t : Surface d) (z : Model 4)
    (hz : z ∈ (actualBoundaryNormalChart G E nu ell B hB s).chart.source)
    (hzt : (actualBoundaryNormalChart G E nu ell B hB s).chart z ∈
      (actualBoundaryNormalChart G E nu ell B hB t).chart.target) :
    ContDiffAt ℝ ∞ (normalTransition G (actualBoundaryNormalChart G E nu ell B hB s)
      (actualBoundaryNormalChart G E nu ell B hB t)) (baseCoordinates z) := by
  have hgt := actualBoundaryChart_target_subset_gauged G E nu ell B hB t hzt
  rw [actualBoundaryChart_apply_gauged] at hgt
  have haxis := actualGaugedOverlap_axis G s t z
    (actualBoundaryChart_source_subset_gauged G E nu ell B hB s hz) hgt
  rw [actualBoundaryNormalTransition_gauged]
  exact normalTransition_smoothAt G (actualRelativeGaugedNormalChart G s)
    (actualRelativeGaugedNormalChart G t) (baseCoordinates z) haxis.1 haxis.2

/-- The circle coefficient is extracted from the actual original transition. -/
def actualBoundaryNormalCircle (s t : Surface d) (x : Model 2) : Circle :=
  actualPositiveNormalCircle (normalTransition G
    (actualBoundaryNormalChart G E nu ell B hB s)
    (actualBoundaryNormalChart G E nu ell B hB t) x)

theorem actualBoundaryNormalCircle_rotation (s t : Surface d) (z : Model 4)
    (hz : z ∈ (actualBoundaryNormalChart G E nu ell B hB s).chart.source)
    (hzt : (actualBoundaryNormalChart G E nu ell B hB s).chart z ∈
      (actualBoundaryNormalChart G E nu ell B hB t).chart.target) (v : Model 2) :
    normalTransition G (actualBoundaryNormalChart G E nu ell B hB s)
        (actualBoundaryNormalChart G E nu ell B hB t) (baseCoordinates z) v =
      normalRotation (actualBoundaryNormalCircle G E nu ell B hB s t (baseCoordinates z)) v :=
  actualPositiveNormalCircle_rotation _
    (actualBoundaryNormalTransition_positive G E nu ell B hB s t z hz hzt) v

theorem actualBoundaryNormalCircle_contDiffAt (s t : Surface d) (z : Model 4)
    (hz : z ∈ (actualBoundaryNormalChart G E nu ell B hB s).chart.source)
    (hzt : (actualBoundaryNormalChart G E nu ell B hB s).chart z ∈
      (actualBoundaryNormalChart G E nu ell B hB t).chart.target) :
    ContDiffAt ℝ ∞ (fun x => (actualBoundaryNormalCircle G E nu ell B hB s t x : ℂ))
      (baseCoordinates z) :=
  actualPositiveNormalCircle_contDiffAt _ _
    (actualBoundaryNormalTransition_contDiffAt G E nu ell B hB s t z hz hzt)
    (actualBoundaryNormalTransition_positive G E nu ell B hB s t z hz hzt)

/-- The fixed original surface chart with its actual open source and target. -/
def actualSurfaceOpenChart (s : Surface d) :
    OpenPartialHomeomorph (Surface d) (Model 2) := by
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  exact {
    toPartialEquiv := fixedSurfaceChart G s
    open_source := isOpen_extChartAt_source (I := 𝓡 2) s
    open_target := isOpen_extChartAt_target (I := 𝓡 2) s
    continuousOn_toFun := by
      change ContinuousOn (extChartAt (𝓡 2) s) (extChartAt (𝓡 2) s).source
      rw [extChartAt_source]
      exact (contMDiffOn_extChartAt (I := 𝓡 2) (n := ∞) (x := s)).continuousOn
    continuousOn_invFun :=
      (contMDiffOn_extChartAt_symm (I := 𝓡 2) (n := ∞) s).continuousOn
  }

/-- Genuine base-coordinate partial homeomorphism of the same surface charts. -/
def actualSurfaceBaseChange (s t : Surface d) :
    OpenPartialHomeomorph (Model 2) (Model 2) :=
  (actualSurfaceOpenChart G s).symm.trans (actualSurfaceOpenChart G t)

theorem actualSurfaceBaseChange_contDiffAt (s t : Surface d) (x : Model 2)
    (hx : x ∈ (actualSurfaceBaseChange G s t).source) :
    ContDiffAt ℝ ∞ (actualSurfaceBaseChange G s t) x := by
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  change x ∈ (fixedSurfaceChart G s).target ∧
    (fixedSurfaceChart G s).symm x ∈ (fixedSurfaceChart G t).source at hx
  have hs := fixedSurfaceInverse_smoothAt G s x hx.1
  have ht : ContMDiffAt (𝓡 2) 𝓘(ℝ, Model 2) ∞ (fixedSurfaceChart G t)
      ((fixedSurfaceChart G s).symm x) := by
    apply contMDiffAt_extChartAt' (I := 𝓡 2)
    simpa only [fixedSurfaceChart, extChartAt_source] using hx.2
  change ContDiffAt ℝ ∞
    (fun y => fixedSurfaceChart G t ((fixedSurfaceChart G s).symm y)) x
  exact contMDiffAt_iff_contDiffAt.mp (ht.comp x hs)

theorem actualSurfaceBaseChange_symm_contDiffAt (s t : Surface d) (x : Model 2)
    (hx : x ∈ (actualSurfaceBaseChange G s t).target) :
    ContDiffAt ℝ ∞ (actualSurfaceBaseChange G s t).symm x :=
  actualSurfaceBaseChange_contDiffAt G t s x hx

/-- Every full actual B-chart overlap supplies the domain of this genuine
base homeomorphism through its parent normal-bundle axis point. -/
theorem actualSurfaceBaseChange_source_of_overlap (s t : Surface d) (z : Model 4)
    (hz : z ∈ (actualBoundaryNormalChart G E nu ell B hB s).chart.source)
    (hzt : (actualBoundaryNormalChart G E nu ell B hB s).chart z ∈
      (actualBoundaryNormalChart G E nu ell B hB t).chart.target) :
    baseCoordinates z ∈ (actualSurfaceBaseChange G s t).source := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := actualNormalTotalTopology G
  letI := actualNormalFiberBundle G
  letI := actualNormalVectorBundle G
  letI := actualNormalContMDiffVectorBundle G
  have hgt := actualBoundaryChart_target_subset_gauged G E nu ell B hB t hzt
  rw [actualBoundaryChart_apply_gauged] at hgt
  have haxis := actualGaugedOverlap_axis G s t z
    (actualBoundaryChart_source_subset_gauged G E nu ell B hB s hz) hgt
  have hb := (actualRelativeGaugedChart_axis_source_iff_preferredDomain G s
    (baseCoordinates z)).mp haxis.1
  have ht : surfaceMap d ((fixedSurfaceChart G s).symm (baseCoordinates z)) ∈
      (actualRelativeGaugedNormalChart G t).chart.target := by
    have hh := haxis.2
    rwa [actualRelativeGaugedChart_axis_point G s (baseCoordinates z) hb] at hh
  exact ⟨hb.1, ((actualRelativeGaugedChart_surface_target_iff G t _).mp ht).2⟩

theorem actualSurfaceBaseChange_eq_boundary (s t : Surface d) (z : Model 4)
    (hz : z ∈ (actualBoundaryNormalChart G E nu ell B hB s).chart.source)
    (hzt : (actualBoundaryNormalChart G E nu ell B hB s).chart z ∈
      (actualBoundaryNormalChart G E nu ell B hB t).chart.target) :
    actualSurfaceBaseChange G s t (baseCoordinates z) =
      baseTransition G (actualBoundaryNormalChart G E nu ell B hB s)
        (actualBoundaryNormalChart G E nu ell B hB t) (baseCoordinates z) := by
  have hgt := actualBoundaryChart_target_subset_gauged G E nu ell B hB t hzt
  rw [actualBoundaryChart_apply_gauged] at hgt
  have haxis := actualGaugedOverlap_axis G s t z
    (actualBoundaryChart_source_subset_gauged G E nu ell B hB s hz) hgt
  rw [actualBoundaryBaseTransition_gauged]
  exact (actualRelativeGaugedChart_baseTransition_preferred G s t (baseCoordinates z)
    haxis.1 haxis.2).symm

end KnotHolonomy.ContractRevision20261026.NativeActualBoundaryTransitionGeometry
end
end ActualAtlasExactBody02

section ActualAtlasExactBody03

/-!
A concrete smooth lift function for every actual pair of B-chart points over
the same ambient point, including the axis. Its base coefficient, prescribed
root, cover agreement and center value are derived from that same actual
normal-bundle overlap. Packaging the local homeomorphism and physical adjoint
transition is a subsequent step; this file makes no full-atlas claim.
-/

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open Set Function Filter Topology Bundle Manifold
open scoped Topology ContDiff Manifold Bundle InnerProductSpace
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.Dots.Development.ReferenceConnection
open NormalCone CompatibleCover
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 Completion ASDGeometry ASDNormalConventions ASDSectors
open KnotHolonomy.ContractRevision20261025.NativeNormalCurvatureTensor
open KnotHolonomy.ContractRevision20261026
open NativeActualBoundaryNormalCharts NativeActualBoundaryTransitionGeometry
open NativeActualNormalTransitionLift NativeActualRelativeAdaptedNormalCharts
open NativeActualPreferredBaseRestrictedNormalCharts NativeActualPreferredConeOverlap


namespace KnotHolonomy.ContractRevision20261026.NativeActualBoundaryLiftCoordinates

/-- The unchanged ordered base and normal coordinates. -/
def actualNormalJoin (x v : Model 2) : Model 4 :=
  originalFourCoordinateSplit.symm (x, v)

theorem actualNormalJoin_base (x v : Model 2) :
    baseCoordinates (actualNormalJoin x v) = x := by
  rw [actualBaseCoordinates_eq_originalSplit, actualNormalJoin,
    originalFourCoordinateSplit.apply_symm_apply]

theorem actualNormalJoin_normal (x v : Model 2) :
    normalProjection (actualNormalJoin x v) = v := by
  rw [actualNormalProjection_eq_originalSplit, actualNormalJoin,
    originalFourCoordinateSplit.apply_symm_apply]

theorem actualNormalCoordinates_ext {z w : Model 4}
    (hb : baseCoordinates z = baseCoordinates w)
    (hn : normalProjection z = normalProjection w) : z = w := by
  apply originalFourCoordinateSplit.injective
  apply Prod.ext
  · simpa only [actualBaseCoordinates_eq_originalSplit] using hb
  · simpa only [actualNormalProjection_eq_originalSplit] using hn

theorem actualUniformizingCoordinates_base (nu : ℕ) (z : Model 4) :
    baseCoordinates (normalUniformizingCoordinates nu z) = baseCoordinates z := by
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [baseCoordinates, normalUniformizingCoordinates, normalInclusion,
    tangentialProjection, innerSL_apply_apply, EuclideanSpace.inner_single_left,
    EuclideanSpace.basisFun_apply]

theorem actualUniformizingCoordinates_normal (nu : ℕ) (z : Model 4) :
    normalProjection (normalUniformizingCoordinates nu z) = coverMap nu (normalProjection z) := by
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [normalProjection, normalUniformizingCoordinates, normalInclusion,
    tangentialProjection, innerSL_apply_apply, EuclideanSpace.inner_single_left,
    EuclideanSpace.basisFun_apply]

universe u
variable {K : Representative} {d : ImmersedDisk K}
variable (G : Geometry d) (E : FramedSU2Bundle.{u} d G)
variable (nu ell : ℕ) (B : ASDReference.BoundaryConnections (K := K))
variable (hB : ASDReference.BoundaryNormalForm nu ell B)

/-- The exact cover relation on normal fibers is derived from the full
original chart overlap and its actual positive circle coefficient. -/
theorem actualBoundaryUniformizingOverlap_components (s t : Surface d) (z w : Model 4)
    (hz : z ∈ uniformizingSource G nu (actualBoundaryNormalChart G E nu ell B hB s))
    (hw : w ∈ uniformizingSource G nu (actualBoundaryNormalChart G E nu ell B hB t))
    (he : uniformizingMap G nu (actualBoundaryNormalChart G E nu ell B hB s) z =
      uniformizingMap G nu (actualBoundaryNormalChart G E nu ell B hB t) w) :
    baseCoordinates w = baseTransition G (actualBoundaryNormalChart G E nu ell B hB s)
        (actualBoundaryNormalChart G E nu ell B hB t) (baseCoordinates z) ∧
      coverMap nu (normalProjection w) =
        normalRotation (actualBoundaryNormalCircle G E nu ell B hB s t (baseCoordinates z))
          (coverMap nu (normalProjection z)) := by
  let Cs := (actualBoundaryNormalChart G E nu ell B hB s).chart
  let Ct := (actualBoundaryNormalChart G E nu ell B hB t).chart
  have hzt : Cs (normalUniformizingCoordinates nu z) ∈ Ct.target := by
    change Cs (normalUniformizingCoordinates nu z) = Ct (normalUniformizingCoordinates nu w) at he
    rw [he]
    exact Ct.map_source hw
  have hcoord : Ct.symm (Cs (normalUniformizingCoordinates nu z)) =
      normalUniformizingCoordinates nu w := by
    change Cs (normalUniformizingCoordinates nu z) = Ct (normalUniformizingCoordinates nu w) at he
    rw [he, Ct.left_inv hw]
  have h := actualBoundaryTransition_components G E nu ell B hB s t
    (normalUniformizingCoordinates nu z) hz hzt
  dsimp only at h
  change baseCoordinates (Ct.symm (Cs (normalUniformizingCoordinates nu z))) = _ ∧
    normalProjection (Ct.symm (Cs (normalUniformizingCoordinates nu z))) = _ at h
  rw [hcoord, actualUniformizingCoordinates_base, actualUniformizingCoordinates_normal,
    actualUniformizingCoordinates_base, actualUniformizingCoordinates_normal] at h
  refine ⟨h.1, h.2.trans ?_⟩
  have hc := actualBoundaryNormalCircle_rotation G E nu ell B hB s t
    (normalUniformizingCoordinates nu z) hz hzt (coverMap nu (normalProjection z))
  simpa only [actualUniformizingCoordinates_base] using hc

section Pair

variable (hnu : 0 < nu) (s t : Surface d) (z w : Model 4)
variable (hz : z ∈ uniformizingSource G nu (actualBoundaryNormalChart G E nu ell B hB s))
variable (hw : w ∈ uniformizingSource G nu (actualBoundaryNormalChart G E nu ell B hB t))
variable (he : uniformizingMap G nu (actualBoundaryNormalChart G E nu ell B hB s) z =
  uniformizingMap G nu (actualBoundaryNormalChart G E nu ell B hB t) w)

/-- A prescribed root supplied by this actual pair, including normal zero. -/
def actualBoundaryLiftInitialRoot : Circle :=
  Classical.choose (actualNormalLift_prescribed_root nu hnu
    (actualBoundaryNormalCircle G E nu ell B hB s t (baseCoordinates z))
    (normalProjection z) (normalProjection w)
    (actualBoundaryUniformizingOverlap_components G E nu ell B hB s t z w hz hw he).2)

theorem actualBoundaryLiftInitialRoot_spec :
    actualBoundaryLiftInitialRoot G E nu ell B hB hnu s t z w hz hw he ^ nu =
        actualBoundaryNormalCircle G E nu ell B hB s t (baseCoordinates z) ∧
      normalRotation (actualBoundaryLiftInitialRoot G E nu ell B hB hnu s t z w hz hw he)
        (normalProjection z) = normalProjection w :=
  Classical.choose_spec (actualNormalLift_prescribed_root nu hnu
    (actualBoundaryNormalCircle G E nu ell B hB s t (baseCoordinates z))
    (normalProjection z) (normalProjection w)
    (actualBoundaryUniformizingOverlap_components G E nu ell B hB s t z w hz hw he).2)

def actualBoundaryLiftRoot (x : Model 2) : Circle :=
  actualCircleRootAround nu
    (actualBoundaryNormalCircle G E nu ell B hB s t (baseCoordinates z))
    (actualBoundaryLiftInitialRoot G E nu ell B hB hnu s t z w hz hw he)
    (actualBoundaryNormalCircle G E nu ell B hB s t x)

theorem actualBoundaryLiftRoot_center :
    actualBoundaryLiftRoot G E nu ell B hB hnu s t z w hz hw he (baseCoordinates z) =
      actualBoundaryLiftInitialRoot G E nu ell B hB hnu s t z w hz hw he :=
  actualCircleRootAround_center _ _ _

theorem actualBoundaryLiftRoot_pow (x : Model 2) :
    actualBoundaryLiftRoot G E nu ell B hB hnu s t z w hz hw he x ^ nu =
      actualBoundaryNormalCircle G E nu ell B hB s t x :=
  actualCircleRootAround_pow nu hnu _ _ _
    (actualBoundaryLiftInitialRoot_spec G E nu ell B hB hnu s t z w hz hw he).1

theorem actualBoundaryLiftRoot_contDiffAt :
    ContDiffAt ℝ ∞ (fun x =>
      (actualBoundaryLiftRoot G E nu ell B hB hnu s t z w hz hw he x : ℂ))
      (baseCoordinates z) := by
  apply actualCircleRootAround_contDiffAt nu _ _ _ (baseCoordinates z) _ rfl
  have hzt : (actualBoundaryNormalChart G E nu ell B hB s).chart
      (normalUniformizingCoordinates nu z) ∈
        (actualBoundaryNormalChart G E nu ell B hB t).chart.target := by
    change uniformizingMap G nu (actualBoundaryNormalChart G E nu ell B hB s) z ∈ _
    rw [he]
    exact (actualBoundaryNormalChart G E nu ell B hB t).chart.map_source hw
  simpa only [actualUniformizingCoordinates_base] using
    actualBoundaryNormalCircle_contDiffAt G E nu ell B hB s t
      (normalUniformizingCoordinates nu z) hz hzt

/-- Actual local lifted coordinate formula. Its logarithm depends only on
base coordinates; the normal vector is acted on by a linear isometry. -/
def actualBoundaryLiftCoordinates (y : Model 4) : Model 4 :=
  actualNormalJoin
    (baseTransition G (actualBoundaryNormalChart G E nu ell B hB s)
      (actualBoundaryNormalChart G E nu ell B hB t) (baseCoordinates y))
    (normalRotation
      (actualBoundaryLiftRoot G E nu ell B hB hnu s t z w hz hw he (baseCoordinates y))
      (normalProjection y))

theorem actualBoundaryLiftCoordinates_center :
    actualBoundaryLiftCoordinates G E nu ell B hB hnu s t z w hz hw he z = w := by
  apply actualNormalCoordinates_ext
  · rw [actualBoundaryLiftCoordinates, actualNormalJoin_base]
    exact (actualBoundaryUniformizingOverlap_components G E nu ell B hB s t z w hz hw he).1.symm
  · rw [actualBoundaryLiftCoordinates, actualNormalJoin_normal,
      actualBoundaryLiftRoot_center]
    exact (actualBoundaryLiftInitialRoot_spec G E nu ell B hB hnu s t z w hz hw he).2

theorem actualBoundaryLiftCoordinates_contDiffAt :
    ContDiffAt ℝ ∞
      (actualBoundaryLiftCoordinates G E nu ell B hB hnu s t z w hz hw he) z := by
  have hzt : (actualBoundaryNormalChart G E nu ell B hB s).chart
      (normalUniformizingCoordinates nu z) ∈
        (actualBoundaryNormalChart G E nu ell B hB t).chart.target := by
    change uniformizingMap G nu (actualBoundaryNormalChart G E nu ell B hB s) z ∈ _
    rw [he]
    exact (actualBoundaryNormalChart G E nu ell B hB t).chart.map_source hw
  have hb : ContDiffAt ℝ ∞
      (baseTransition G (actualBoundaryNormalChart G E nu ell B hB s)
        (actualBoundaryNormalChart G E nu ell B hB t)) (baseCoordinates z) := by
    simpa only [actualUniformizingCoordinates_base] using
      actualBoundaryBaseTransition_contDiffAt G E nu ell B hB s t
        (normalUniformizingCoordinates nu z) hz hzt
  have hp : ContDiffAt ℝ ∞ baseCoordinates z := by
    have hsplit : ContDiffAt ℝ ∞ (fun y : Model 4 => (originalFourCoordinateSplit y).1) z :=
      originalFourCoordinateSplit.contDiff.contDiffAt.fst
    have hfun : baseCoordinates = (fun y : Model 4 => (originalFourCoordinateSplit y).1) := by
      funext y
      exact actualBaseCoordinates_eq_originalSplit y
    rw [hfun]
    exact hsplit
  have hc := (actualBoundaryLiftRoot_contDiffAt G E nu ell B hB hnu s t z w hz hw he).comp z hp
  have hr := actualNormalRotation_contDiffAt
    (fun y => actualBoundaryLiftRoot G E nu ell B hB hnu s t z w hz hw he (baseCoordinates y))
    normalProjection z hc normalProjection.contDiff.contDiffAt
  exact originalFourCoordinateSplit.symm.contDiff.contDiffAt.comp z ((hb.comp z hp).prodMk hr)

/-- Exact agreement beneath the original radius-preserving cover at every
true B-chart overlap point in the local formula's domain. -/
theorem actualBoundaryLiftCoordinates_cover (y : Model 4)
    (hy : y ∈ uniformizingSource G nu (actualBoundaryNormalChart G E nu ell B hB s))
    (hyt : uniformizingMap G nu (actualBoundaryNormalChart G E nu ell B hB s) y ∈
      (actualBoundaryNormalChart G E nu ell B hB t).chart.target) :
    uniformizingMap G nu (actualBoundaryNormalChart G E nu ell B hB t)
        (actualBoundaryLiftCoordinates G E nu ell B hB hnu s t z w hz hw he y) =
      uniformizingMap G nu (actualBoundaryNormalChart G E nu ell B hB s) y := by
  let Cs := (actualBoundaryNormalChart G E nu ell B hB s).chart
  let Ct := (actualBoundaryNormalChart G E nu ell B hB t).chart
  let F := actualBoundaryLiftCoordinates G E nu ell B hB hnu s t z w hz hw he
  have ht := actualBoundaryTransition_components G E nu ell B hB s t
    (normalUniformizingCoordinates nu y) hy hyt
  dsimp only at ht
  have hcoord : normalUniformizingCoordinates nu (F y) =
      Ct.symm (Cs (normalUniformizingCoordinates nu y)) := by
    apply actualNormalCoordinates_ext
    · rw [actualUniformizingCoordinates_base]
      change baseCoordinates (actualNormalJoin _ _) = _
      rw [actualNormalJoin_base]
      simpa only [actualUniformizingCoordinates_base] using ht.1.symm
    · rw [actualUniformizingCoordinates_normal]
      change coverMap nu (normalProjection (actualNormalJoin _ _)) = _
      rw [actualNormalJoin_normal, coverMap_rotation, actualBoundaryLiftRoot_pow]
      have hg := actualBoundaryNormalCircle_rotation G E nu ell B hB s t
        (normalUniformizingCoordinates nu y) hy hyt (coverMap nu (normalProjection y))
      rw [actualUniformizingCoordinates_base] at hg
      rw [← hg]
      simpa only [actualUniformizingCoordinates_base, actualUniformizingCoordinates_normal] using ht.2.symm
  change Ct (normalUniformizingCoordinates nu (F y)) = Cs (normalUniformizingCoordinates nu y)
  rw [hcoord]
  have hyt' : Cs (normalUniformizingCoordinates nu y) ∈ Ct.target := hyt
  exact Ct.right_inv hyt'

end Pair
end KnotHolonomy.ContractRevision20261026.NativeActualBoundaryLiftCoordinates
end
end ActualAtlasExactBody03

section ActualAtlasExactBody04

/-!
The actual open base domain of the rotated-log lift, and a genuine smooth
partial homeomorphism rotating every normal fiber over that domain. The base
domain is constructed from the original gauged chart overlap and the actual
normal transition coefficient. It includes the given overlap point, including
an axis point. No regularity or axis-extension assumption is added.

This is an unexecuted continuation candidate, not a full OrbifoldAtlas.
-/

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open Set Function Filter Topology Bundle Manifold
open scoped Topology ContDiff Manifold Bundle InnerProductSpace
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SingularAnalysis
open NormalCone CompatibleCover
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 Completion ASDGeometry ASDNormalConventions ASDSectors
open KnotHolonomy.ContractRevision20261025.NativeNormalCurvatureTensor
open KnotHolonomy.ContractRevision20261026
open NativeActualBoundaryNormalCharts NativeActualBoundaryTransitionGeometry
open NativeActualBoundaryLiftCoordinates NativeActualNormalTransitionLift
open NativeActualRelativeGaugedNormalCharts NativeActualRelativeEndFlatConnection
open NativeActualPreferredConeOverlap


namespace KnotHolonomy.ContractRevision20261026.NativeActualBoundaryLiftDomain

universe u
variable {K : Representative} {d : ImmersedDisk K}

/-- The actual original axis overlap, before the B-neighborhood restriction. -/
def actualGaugedAxisOverlap (G : Geometry d) (s t : Surface d) : Set (Model 2) :=
  {x | axisCoordinates x ∈ (actualRelativeGaugedNormalChart G s).chart.source ∧
    (actualRelativeGaugedNormalChart G s).chart (axisCoordinates x) ∈
      (actualRelativeGaugedNormalChart G t).chart.target}

theorem actualGaugedAxisOverlap_isOpen (G : Geometry d) (s t : Surface d) :
    IsOpen (actualGaugedAxisOverlap G s t) := by
  change IsOpen (axisInclusion ⁻¹'
    ((actualRelativeGaugedNormalChart G s).chart.source ∩
      (actualRelativeGaugedNormalChart G s).chart ⁻¹'
        (actualRelativeGaugedNormalChart G t).chart.target))
  exact ((actualRelativeGaugedNormalChart G s).chart.isOpen_inter_preimage
    (actualRelativeGaugedNormalChart G t).chart.open_target).preimage axisInclusion.continuous

variable (G : Geometry d) (E : FramedSU2Bundle.{u} d G)
variable (nu ell : ℕ) (B : ASDReference.BoundaryConnections (K := K))
variable (hB : ASDReference.BoundaryNormalForm nu ell B)

/-- The B-chart coefficient is the same actual original coefficient on this
constructed axis overlap; its smoothness and positivity are already supplied. -/
theorem actualBoundaryNormalCircle_contDiffAt_gaugedAxis (s t : Surface d)
    (x : Model 2) (hx : x ∈ actualGaugedAxisOverlap G s t) :
    ContDiffAt ℝ ∞ (fun y => (actualBoundaryNormalCircle G E nu ell B hB s t y : ℂ)) x := by
  unfold actualBoundaryNormalCircle
  apply actualPositiveNormalCircle_contDiffAt
  · rw [actualBoundaryNormalTransition_gauged]
    exact normalTransition_smoothAt G (actualRelativeGaugedNormalChart G s)
      (actualRelativeGaugedNormalChart G t) x hx.1 hx.2
  · rw [actualBoundaryNormalTransition_gauged]
    exact (actualRelativeEndCorrectedConnection_transition G s t x hx.1 hx.2).1

section Pair

variable (hnu : 0 < nu) (s t : Surface d) (z w : Model 4)
variable (hz : z ∈ uniformizingSource G nu (actualBoundaryNormalChart G E nu ell B hB s))
variable (hw : w ∈ uniformizingSource G nu (actualBoundaryNormalChart G E nu ell B hB t))
variable (he : uniformizingMap G nu (actualBoundaryNormalChart G E nu ell B hB s) z =
  uniformizingMap G nu (actualBoundaryNormalChart G E nu ell B hB t) w)

/-- The slit is imposed on the actual BASE coefficient, not on a normal ray. -/
def actualBoundaryLiftBaseDomain : Set (Model 2) :=
  actualGaugedAxisOverlap G s t ∩
    (fun x =>
      (((actualBoundaryNormalCircle G E nu ell B hB s t (baseCoordinates z))⁻¹ : Circle) : ℂ) *
        (actualBoundaryNormalCircle G E nu ell B hB s t x : ℂ)) ⁻¹' Complex.slitPlane

theorem actualBoundaryLiftBaseDomain_isOpen :
    IsOpen (actualBoundaryLiftBaseDomain G E nu ell B hB s t z) := by
  have hc : ContinuousOn (fun x =>
      (((actualBoundaryNormalCircle G E nu ell B hB s t (baseCoordinates z))⁻¹ : Circle) : ℂ) *
        (actualBoundaryNormalCircle G E nu ell B hB s t x : ℂ))
      (actualGaugedAxisOverlap G s t) := by
    intro x hx
    exact (contDiffAt_const.mul
      (actualBoundaryNormalCircle_contDiffAt_gaugedAxis G E nu ell B hB s t x hx)).continuousAt.continuousWithinAt
  simpa only [actualBoundaryLiftBaseDomain] using
    hc.isOpen_inter_preimage (actualGaugedAxisOverlap_isOpen G s t) Complex.isOpen_slitPlane

include hz hw he in
theorem actualBoundaryLiftBaseDomain_center :
    baseCoordinates z ∈ actualBoundaryLiftBaseDomain G E nu ell B hB s t z := by
  have hzt : (actualBoundaryNormalChart G E nu ell B hB s).chart
      (normalUniformizingCoordinates nu z) ∈
        (actualBoundaryNormalChart G E nu ell B hB t).chart.target := by
    change uniformizingMap G nu (actualBoundaryNormalChart G E nu ell B hB s) z ∈ _
    rw [he]
    exact (actualBoundaryNormalChart G E nu ell B hB t).chart.map_source hw
  have hgt := actualBoundaryChart_target_subset_gauged G E nu ell B hB t hzt
  rw [actualBoundaryChart_apply_gauged] at hgt
  have haxis := actualGaugedOverlap_axis G s t (normalUniformizingCoordinates nu z)
    (actualBoundaryChart_source_subset_gauged G E nu ell B hB s hz) hgt
  refine ⟨?_, ?_⟩
  · change axisCoordinates (baseCoordinates z) ∈
        (actualRelativeGaugedNormalChart G s).chart.source ∧
      (actualRelativeGaugedNormalChart G s).chart (axisCoordinates (baseCoordinates z)) ∈
        (actualRelativeGaugedNormalChart G t).chart.target
    simpa only [actualUniformizingCoordinates_base] using haxis
  · change (((actualBoundaryNormalCircle G E nu ell B hB s t (baseCoordinates z))⁻¹ : Circle) : ℂ) *
        (actualBoundaryNormalCircle G E nu ell B hB s t (baseCoordinates z) : ℂ) ∈
      Complex.slitPlane
    rw [← Circle.coe_mul, inv_mul_cancel, Circle.coe_one]
    exact Complex.one_mem_slitPlane

/-- The explicit prescribed root is smooth at EVERY point of its actual open
base domain. The root is not assumed to have a smooth extension. -/
theorem actualBoundaryLiftRoot_contDiffAt_on_domain (x : Model 2)
    (hx : x ∈ actualBoundaryLiftBaseDomain G E nu ell B hB s t z) :
    ContDiffAt ℝ ∞ (fun y =>
      (actualBoundaryLiftRoot G E nu ell B hB hnu s t z w hz hw he y : ℂ)) x := by
  apply actualCircleRootAround_contDiffAt_of_slit
  · exact actualBoundaryNormalCircle_contDiffAt_gaugedAxis G E nu ell B hB s t x hx.1
  · have hmem := hx.2
    change (((actualBoundaryNormalCircle G E nu ell B hB s t (baseCoordinates z))⁻¹ : Circle) : ℂ) *
      (actualBoundaryNormalCircle G E nu ell B hB s t x : ℂ) ∈ Complex.slitPlane at hmem
    simpa only [Circle.coe_mul] using hmem

theorem actualBoundaryLiftRoot_inv_contDiffAt_on_domain (x : Model 2)
    (hx : x ∈ actualBoundaryLiftBaseDomain G E nu ell B hB s t z) :
    ContDiffAt ℝ ∞ (fun y =>
      (((actualBoundaryLiftRoot G E nu ell B hB hnu s t z w hz hw he y)⁻¹ : Circle) : ℂ)) x := by
  simpa only [Circle.coe_inv] using!
    (actualBoundaryLiftRoot_contDiffAt_on_domain G E nu ell B hB hnu s t z w hz hw he x hx).inv
      (Circle.coe_ne_zero _)

/-- A genuine partial homeomorphism over the whole normal plane. Its inverse
uses the inverse of the SAME actual prescribed root at the same base point. -/
def actualBoundaryRootRotation :
    OpenPartialHomeomorph (Model 2 × Model 2) (Model 2 × Model 2) where
  toFun p := (p.1, normalRotation
    (actualBoundaryLiftRoot G E nu ell B hB hnu s t z w hz hw he p.1) p.2)
  invFun p := (p.1, normalRotation
    (actualBoundaryLiftRoot G E nu ell B hB hnu s t z w hz hw he p.1)⁻¹ p.2)
  source := Prod.fst ⁻¹' actualBoundaryLiftBaseDomain G E nu ell B hB s t z
  target := Prod.fst ⁻¹' actualBoundaryLiftBaseDomain G E nu ell B hB s t z
  map_source' _ hp := hp
  map_target' _ hp := hp
  left_inv' := by
    intro p _
    apply Prod.ext
    · rfl
    · rw [← normalRotation_mul, inv_mul_cancel, normalRotation_one]
  right_inv' := by
    intro p _
    apply Prod.ext
    · rfl
    · rw [← normalRotation_mul, mul_inv_cancel, normalRotation_one]
  open_source := (actualBoundaryLiftBaseDomain_isOpen G E nu ell B hB s t z).preimage continuous_fst
  open_target := (actualBoundaryLiftBaseDomain_isOpen G E nu ell B hB s t z).preimage continuous_fst
  continuousOn_toFun := by
    intro p hp
    have hc := (actualBoundaryLiftRoot_contDiffAt_on_domain G E nu ell B hB hnu
      s t z w hz hw he p.1 hp).comp p contDiffAt_fst
    exact (contDiffAt_fst.prodMk (actualNormalRotation_contDiffAt _ Prod.snd p hc
      contDiffAt_snd)).continuousAt.continuousWithinAt
  continuousOn_invFun := by
    intro p hp
    have hc := (actualBoundaryLiftRoot_inv_contDiffAt_on_domain G E nu ell B hB hnu
      s t z w hz hw he p.1 hp).comp p contDiffAt_fst
    exact (contDiffAt_fst.prodMk (actualNormalRotation_contDiffAt _ Prod.snd p hc
      contDiffAt_snd)).continuousAt.continuousWithinAt

theorem actualBoundaryRootRotation_apply (p : Model 2 × Model 2) :
    actualBoundaryRootRotation G E nu ell B hB hnu s t z w hz hw he p =
      (p.1, normalRotation
        (actualBoundaryLiftRoot G E nu ell B hB hnu s t z w hz hw he p.1) p.2) := rfl

theorem actualBoundaryRootRotation_symm_apply (p : Model 2 × Model 2) :
    (actualBoundaryRootRotation G E nu ell B hB hnu s t z w hz hw he).symm p =
      (p.1, normalRotation
        (actualBoundaryLiftRoot G E nu ell B hB hnu s t z w hz hw he p.1)⁻¹ p.2) := rfl

theorem actualBoundaryRootRotation_smooth :
    ContDiffOn ℝ ∞ (actualBoundaryRootRotation G E nu ell B hB hnu s t z w hz hw he)
      (actualBoundaryRootRotation G E nu ell B hB hnu s t z w hz hw he).source := by
  intro p hp
  have hc := (actualBoundaryLiftRoot_contDiffAt_on_domain G E nu ell B hB hnu
    s t z w hz hw he p.1 hp).comp p contDiffAt_fst
  exact (contDiffAt_fst.prodMk (actualNormalRotation_contDiffAt _ Prod.snd p hc
    contDiffAt_snd)).contDiffWithinAt

theorem actualBoundaryRootRotation_smooth_inverse :
    ContDiffOn ℝ ∞ (actualBoundaryRootRotation G E nu ell B hB hnu s t z w hz hw he).symm
      (actualBoundaryRootRotation G E nu ell B hB hnu s t z w hz hw he).target := by
  intro p hp
  have hc := (actualBoundaryLiftRoot_inv_contDiffAt_on_domain G E nu ell B hB hnu
    s t z w hz hw he p.1 hp).comp p contDiffAt_fst
  exact (contDiffAt_fst.prodMk (actualNormalRotation_contDiffAt _ Prod.snd p hc
    contDiffAt_snd)).contDiffWithinAt

end Pair
end KnotHolonomy.ContractRevision20261026.NativeActualBoundaryLiftDomain
end
end ActualAtlasExactBody04

section ActualAtlasExactBody05

/-!
Actual smooth local coordinate changes for every pair of B-dependent
uniformizing-chart points above the same ambient point, including the axis.
The root rotation, the genuine original surface chart change, and the unchanged
ordered coordinate split are composed as actual partial homeomorphisms.
The final open restriction retains the prescribed pair and maps between the
original full uniformizing sources. No original radius or cover is changed.

The physical adjoint linear transition is the next unfinished field; this
unexecuted source does not assert a full OrbifoldTransition or OrbifoldAtlas.
-/

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open Set Function Filter Topology Bundle Manifold
open scoped Topology ContDiff Manifold Bundle InnerProductSpace
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SingularAnalysis
open NormalCone CompatibleCover
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 Completion ASDGeometry ASDNormalConventions ASDSectors
open KnotHolonomy.ContractRevision20261025.NativeNormalCurvatureTensor
open KnotHolonomy.ContractRevision20261026
open NativeActualBoundaryNormalCharts NativeActualBoundaryTransitionGeometry
open NativeActualBoundaryLiftCoordinates NativeActualBoundaryLiftDomain
open NativeActualNormalTransitionLift NativeActualRelativeAdaptedNormalCharts
open NativeActualPreferredBaseRestrictedNormalCharts


namespace KnotHolonomy.ContractRevision20261026.NativeActualBoundaryLiftHomeomorphism

universe u
variable {K : Representative} {d : ImmersedDisk K}
variable (G : Geometry d) (E : FramedSU2Bundle.{u} d G)
variable (nu ell : ℕ) (B : ASDReference.BoundaryConnections (K := K))
variable (hB : ASDReference.BoundaryNormalForm nu ell B)

/-- The whole actual physical overlap beneath the original cover. -/
def actualBoundaryUniformizingOverlap (s t : Surface d) : Set (Model 4) :=
  normalUniformizingCoordinates nu ⁻¹'
    ((actualBoundaryNormalChart G E nu ell B hB s).chart.source ∩
      (actualBoundaryNormalChart G E nu ell B hB s).chart ⁻¹'
        (actualBoundaryNormalChart G E nu ell B hB t).chart.target)

theorem actualBoundaryUniformizingOverlap_isOpen (s t : Surface d) :
    IsOpen (actualBoundaryUniformizingOverlap G E nu ell B hB s t) :=
  ((actualBoundaryNormalChart G E nu ell B hB s).chart.isOpen_inter_preimage
    (actualBoundaryNormalChart G E nu ell B hB t).chart.open_target).preimage
      (normalUniformizingCoordinates_continuous nu)

section Pair

variable (hnu : 0 < nu) (s t : Surface d) (z w : Model 4)
variable (hz : z ∈ uniformizingSource G nu (actualBoundaryNormalChart G E nu ell B hB s))
variable (hw : w ∈ uniformizingSource G nu (actualBoundaryNormalChart G E nu ell B hB t))
variable (he : uniformizingMap G nu (actualBoundaryNormalChart G E nu ell B hB s) z =
  uniformizingMap G nu (actualBoundaryNormalChart G E nu ell B hB t) w)

/-- Compose the actual root rotation and actual original surface change,
conjugated by the fixed original ordered base/normal coordinate split. -/
def actualBoundaryLiftHomeomorphism : OpenPartialHomeomorph (Model 4) (Model 4) :=
  OpenPartialHomeomorph.transHomeomorph
    (originalFourCoordinateSplit.toHomeomorph.transOpenPartialHomeomorph
      ((actualBoundaryRootRotation G E nu ell B hB hnu s t z w hz hw he).trans
        ((actualSurfaceBaseChange G s t).prod (OpenPartialHomeomorph.refl (Model 2)))))
    originalFourCoordinateSplit.symm.toHomeomorph

theorem actualBoundaryLiftHomeomorphism_apply (y : Model 4) :
    actualBoundaryLiftHomeomorphism G E nu ell B hB hnu s t z w hz hw he y =
      actualNormalJoin (actualSurfaceBaseChange G s t (baseCoordinates y))
        (normalRotation
          (actualBoundaryLiftRoot G E nu ell B hB hnu s t z w hz hw he (baseCoordinates y))
          (normalProjection y)) := by
  change originalFourCoordinateSplit.symm
      (actualSurfaceBaseChange G s t (originalFourCoordinateSplit y).1,
        normalRotation
          (actualBoundaryLiftRoot G E nu ell B hB hnu s t z w hz hw he
            (originalFourCoordinateSplit y).1) (originalFourCoordinateSplit y).2) = _
  rw [actualNormalJoin, actualBaseCoordinates_eq_originalSplit,
    KnotHolonomy.ContractRevision20261025.NativeActualNormalQuotientCoordinates.normalProjection_eq_coordinateSplit_snd,
    ← NativeActualRelativeAdaptedNormalFrame.originalFourCoordinateSplit_eq_orderedSplit]

theorem actualBoundaryLiftHomeomorphism_symm_apply (y : Model 4) :
    (actualBoundaryLiftHomeomorphism G E nu ell B hB hnu s t z w hz hw he).symm y =
      actualNormalJoin ((actualSurfaceBaseChange G s t).symm (baseCoordinates y))
        (normalRotation
          (actualBoundaryLiftRoot G E nu ell B hB hnu s t z w hz hw he
            ((actualSurfaceBaseChange G s t).symm (baseCoordinates y)))⁻¹
          (normalProjection y)) := by
  change originalFourCoordinateSplit.symm
      ((actualSurfaceBaseChange G s t).symm (originalFourCoordinateSplit y).1,
        normalRotation
          (actualBoundaryLiftRoot G E nu ell B hB hnu s t z w hz hw he
            ((actualSurfaceBaseChange G s t).symm (originalFourCoordinateSplit y).1))⁻¹
          (originalFourCoordinateSplit y).2) = _
  rw [actualNormalJoin, actualBaseCoordinates_eq_originalSplit,
    KnotHolonomy.ContractRevision20261025.NativeActualNormalQuotientCoordinates.normalProjection_eq_coordinateSplit_snd,
    ← NativeActualRelativeAdaptedNormalFrame.originalFourCoordinateSplit_eq_orderedSplit]

theorem actualBoundaryLiftHomeomorphism_source (y : Model 4) :
    y ∈ (actualBoundaryLiftHomeomorphism G E nu ell B hB hnu s t z w hz hw he).source ↔
      baseCoordinates y ∈ actualBoundaryLiftBaseDomain G E nu ell B hB s t z ∧
      baseCoordinates y ∈ (actualSurfaceBaseChange G s t).source := by
  change ((originalFourCoordinateSplit y).1 ∈
      actualBoundaryLiftBaseDomain G E nu ell B hB s t z ∧
      (originalFourCoordinateSplit y).1 ∈ (actualSurfaceBaseChange G s t).source ∧ True) ↔ _
  rw [actualBaseCoordinates_eq_originalSplit]
  simp only [and_true]

theorem actualBoundaryLiftHomeomorphism_target (y : Model 4) :
    y ∈ (actualBoundaryLiftHomeomorphism G E nu ell B hB hnu s t z w hz hw he).target ↔
      baseCoordinates y ∈ (actualSurfaceBaseChange G s t).target ∧
      (actualSurfaceBaseChange G s t).symm (baseCoordinates y) ∈
        actualBoundaryLiftBaseDomain G E nu ell B hB s t z := by
  change (((originalFourCoordinateSplit y).1 ∈ (actualSurfaceBaseChange G s t).target ∧ True) ∧
      (actualSurfaceBaseChange G s t).symm (originalFourCoordinateSplit y).1 ∈
        actualBoundaryLiftBaseDomain G E nu ell B hB s t z) ↔ _
  rw [actualBaseCoordinates_eq_originalSplit]
  simp only [and_true]

theorem actualBoundaryLiftHomeomorphism_smooth :
    ContDiffOn ℝ ∞ (actualBoundaryLiftHomeomorphism G E nu ell B hB hnu s t z w hz hw he)
      (actualBoundaryLiftHomeomorphism G E nu ell B hB hnu s t z w hz hw he).source := by
  intro y hy
  have h := (actualBoundaryLiftHomeomorphism_source G E nu ell B hB hnu s t z w hz hw he y).mp hy
  have hp : ContDiffAt ℝ ∞ baseCoordinates y := by
    have hsplit : ContDiffAt ℝ ∞ (fun q : Model 4 => (originalFourCoordinateSplit q).1) y :=
      originalFourCoordinateSplit.contDiff.contDiffAt.fst
    have hfun : baseCoordinates = (fun q : Model 4 => (originalFourCoordinateSplit q).1) := by
      funext q
      exact actualBaseCoordinates_eq_originalSplit q
    rw [hfun]
    exact hsplit
  have hb := (actualSurfaceBaseChange_contDiffAt G s t (baseCoordinates y) h.2).comp y hp
  have hc := (actualBoundaryLiftRoot_contDiffAt_on_domain G E nu ell B hB hnu
    s t z w hz hw he (baseCoordinates y) h.1).comp y hp
  have hr := actualNormalRotation_contDiffAt _ normalProjection y hc
    normalProjection.contDiff.contDiffAt
  have hf := originalFourCoordinateSplit.symm.contDiff.contDiffAt.comp y (hb.prodMk hr)
  apply (hf.congr_of_eventuallyEq ?_).contDiffWithinAt
  filter_upwards [] with q
  exact actualBoundaryLiftHomeomorphism_apply G E nu ell B hB hnu s t z w hz hw he q

theorem actualBoundaryLiftHomeomorphism_smooth_inverse :
    ContDiffOn ℝ ∞ (actualBoundaryLiftHomeomorphism G E nu ell B hB hnu s t z w hz hw he).symm
      (actualBoundaryLiftHomeomorphism G E nu ell B hB hnu s t z w hz hw he).target := by
  intro y hy
  have h := (actualBoundaryLiftHomeomorphism_target G E nu ell B hB hnu s t z w hz hw he y).mp hy
  have hp : ContDiffAt ℝ ∞ baseCoordinates y := by
    have hsplit : ContDiffAt ℝ ∞ (fun q : Model 4 => (originalFourCoordinateSplit q).1) y :=
      originalFourCoordinateSplit.contDiff.contDiffAt.fst
    have hfun : baseCoordinates = (fun q : Model 4 => (originalFourCoordinateSplit q).1) := by
      funext q
      exact actualBaseCoordinates_eq_originalSplit q
    rw [hfun]
    exact hsplit
  have hb := (actualSurfaceBaseChange_symm_contDiffAt G s t (baseCoordinates y) h.1).comp y hp
  have hc := (actualBoundaryLiftRoot_inv_contDiffAt_on_domain G E nu ell B hB hnu
    s t z w hz hw he ((actualSurfaceBaseChange G s t).symm (baseCoordinates y)) h.2).comp y hb
  have hr := actualNormalRotation_contDiffAt _ normalProjection y hc
    normalProjection.contDiff.contDiffAt
  have hf := originalFourCoordinateSplit.symm.contDiff.contDiffAt.comp y (hb.prodMk hr)
  apply (hf.congr_of_eventuallyEq ?_).contDiffWithinAt
  filter_upwards [] with q
  exact actualBoundaryLiftHomeomorphism_symm_apply G E nu ell B hB hnu s t z w hz hw he q

/-- On the true original overlap this partial homeomorphism is exactly the
already constructed lift formula using the original normal/base transition. -/
theorem actualBoundaryLiftHomeomorphism_eq_coordinates (y : Model 4)
    (hy : y ∈ actualBoundaryUniformizingOverlap G E nu ell B hB s t) :
    actualBoundaryLiftHomeomorphism G E nu ell B hB hnu s t z w hz hw he y =
      actualBoundaryLiftCoordinates G E nu ell B hB hnu s t z w hz hw he y := by
  have hb := actualSurfaceBaseChange_eq_boundary G E nu ell B hB s t
    (normalUniformizingCoordinates nu y) hy.1 hy.2
  rw [actualUniformizingCoordinates_base] at hb
  rw [actualBoundaryLiftHomeomorphism_apply, actualBoundaryLiftCoordinates, hb]

theorem actualBoundaryLiftHomeomorphism_center :
    z ∈ (actualBoundaryLiftHomeomorphism G E nu ell B hB hnu s t z w hz hw he).source ∧
      actualBoundaryLiftHomeomorphism G E nu ell B hB hnu s t z w hz hw he z = w := by
  have hzt : (actualBoundaryNormalChart G E nu ell B hB s).chart
      (normalUniformizingCoordinates nu z) ∈
        (actualBoundaryNormalChart G E nu ell B hB t).chart.target := by
    change uniformizingMap G nu (actualBoundaryNormalChart G E nu ell B hB s) z ∈ _
    rw [he]
    exact (actualBoundaryNormalChart G E nu ell B hB t).chart.map_source hw
  constructor
  · apply (actualBoundaryLiftHomeomorphism_source G E nu ell B hB hnu s t z w hz hw he z).mpr
    refine ⟨actualBoundaryLiftBaseDomain_center G E nu ell B hB s t z w hz hw he, ?_⟩
    simpa only [actualUniformizingCoordinates_base] using
      actualSurfaceBaseChange_source_of_overlap G E nu ell B hB s t
        (normalUniformizingCoordinates nu z) hz hzt
  · rw [actualBoundaryLiftHomeomorphism_eq_coordinates G E nu ell B hB hnu
      s t z w hz hw he z ⟨hz, hzt⟩]
    exact actualBoundaryLiftCoordinates_center G E nu ell B hB hnu s t z w hz hw he

/-- Restrict only the local change, retaining its given pair and both original
uniformizing sources. The individual charts and their radii stay unchanged. -/
def actualBoundaryLiftOverlapDomain : Set (Model 4) :=
  actualBoundaryUniformizingOverlap G E nu ell B hB s t ∩
    ((actualBoundaryLiftHomeomorphism G E nu ell B hB hnu s t z w hz hw he).source ∩
      (actualBoundaryLiftHomeomorphism G E nu ell B hB hnu s t z w hz hw he) ⁻¹'
        uniformizingSource G nu (actualBoundaryNormalChart G E nu ell B hB t))

theorem actualBoundaryLiftOverlapDomain_isOpen :
    IsOpen (actualBoundaryLiftOverlapDomain G E nu ell B hB hnu s t z w hz hw he) :=
  (actualBoundaryUniformizingOverlap_isOpen G E nu ell B hB s t).inter
    ((actualBoundaryLiftHomeomorphism G E nu ell B hB hnu s t z w hz hw he).isOpen_inter_preimage
      (actualBoundaryNormalChart_uniformizingSource_isOpen G E nu ell B hB t))

def actualBoundaryLiftChange : OpenPartialHomeomorph (Model 4) (Model 4) :=
  (actualBoundaryLiftHomeomorphism G E nu ell B hB hnu s t z w hz hw he).restrOpen
    (actualBoundaryLiftOverlapDomain G E nu ell B hB hnu s t z w hz hw he)
    (actualBoundaryLiftOverlapDomain_isOpen G E nu ell B hB hnu s t z w hz hw he)

theorem actualBoundaryLiftChange_center :
    z ∈ (actualBoundaryLiftChange G E nu ell B hB hnu s t z w hz hw he).source ∧
      actualBoundaryLiftChange G E nu ell B hB hnu s t z w hz hw he z = w := by
  have h := actualBoundaryLiftHomeomorphism_center G E nu ell B hB hnu s t z w hz hw he
  have hzt : (actualBoundaryNormalChart G E nu ell B hB s).chart
      (normalUniformizingCoordinates nu z) ∈
        (actualBoundaryNormalChart G E nu ell B hB t).chart.target := by
    change uniformizingMap G nu (actualBoundaryNormalChart G E nu ell B hB s) z ∈ _
    rw [he]
    exact (actualBoundaryNormalChart G E nu ell B hB t).chart.map_source hw
  refine ⟨⟨h.1, ⟨hz, hzt⟩, h.1, ?_⟩, h.2⟩
  change actualBoundaryLiftHomeomorphism G E nu ell B hB hnu s t z w hz hw he z ∈
    uniformizingSource G nu (actualBoundaryNormalChart G E nu ell B hB t)
  rw [h.2]
  exact hw

theorem actualBoundaryLiftChange_source_subset :
    (actualBoundaryLiftChange G E nu ell B hB hnu s t z w hz hw he).source ⊆
      uniformizingSource G nu (actualBoundaryNormalChart G E nu ell B hB s) := by
  intro y hy
  exact hy.2.1.1

theorem actualBoundaryLiftChange_target_subset :
    (actualBoundaryLiftChange G E nu ell B hB hnu s t z w hz hw he).target ⊆
      uniformizingSource G nu (actualBoundaryNormalChart G E nu ell B hB t) := by
  intro y hy
  let F := actualBoundaryLiftChange G E nu ell B hB hnu s t z w hz hw he
  have hs := F.map_target hy
  have ht := hs.2.2.2
  change F (F.symm y) ∈ uniformizingSource G nu
    (actualBoundaryNormalChart G E nu ell B hB t) at ht
  rwa [F.right_inv hy] at ht

theorem actualBoundaryLiftChange_smooth :
    ContDiffOn ℝ ∞ (actualBoundaryLiftChange G E nu ell B hB hnu s t z w hz hw he)
      (actualBoundaryLiftChange G E nu ell B hB hnu s t z w hz hw he).source :=
  (actualBoundaryLiftHomeomorphism_smooth G E nu ell B hB hnu s t z w hz hw he).mono
    inter_subset_left

theorem actualBoundaryLiftChange_smooth_inverse :
    ContDiffOn ℝ ∞ (actualBoundaryLiftChange G E nu ell B hB hnu s t z w hz hw he).symm
      (actualBoundaryLiftChange G E nu ell B hB hnu s t z w hz hw he).target :=
  (actualBoundaryLiftHomeomorphism_smooth_inverse G E nu ell B hB hnu s t z w hz hw he).mono
    inter_subset_left

/-- Exact equality beneath the original radius-preserving cover, on the full
source of the actual local change, including its axis points. -/
theorem actualBoundaryLiftChange_base_agreement (y : Model 4)
    (hy : y ∈ (actualBoundaryLiftChange G E nu ell B hB hnu s t z w hz hw he).source) :
    uniformizingMap G nu (actualBoundaryNormalChart G E nu ell B hB t)
        (actualBoundaryLiftChange G E nu ell B hB hnu s t z w hz hw he y) =
      uniformizingMap G nu (actualBoundaryNormalChart G E nu ell B hB s) y := by
  change uniformizingMap G nu (actualBoundaryNormalChart G E nu ell B hB t)
      (actualBoundaryLiftHomeomorphism G E nu ell B hB hnu s t z w hz hw he y) = _
  rw [actualBoundaryLiftHomeomorphism_eq_coordinates G E nu ell B hB hnu
    s t z w hz hw he y hy.2.1]
  exact actualBoundaryLiftCoordinates_cover G E nu ell B hB hnu s t z w hz hw he
    y hy.2.1.1 hy.2.1.2

end Pair
end KnotHolonomy.ContractRevision20261026.NativeActualBoundaryLiftHomeomorphism
end
end ActualAtlasExactBody05

