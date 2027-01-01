import DR01NativeWithinCoordinates
import DR01NativeIntegralOperator
import DR01ProductChartDerivative
import DR01TangentialIntegral
import DR01LocalCoefficientHomotopy

/-!
# The actual SC01 integral in the original charts

The homotopy is only assumed smooth on the genuine closed time cylinder.
The within pullback is read in the original product charts.  Integrability
of the native time component is then proved from that coordinate smoothness,
and the actual negative Bochner integral is shown to be SC01.NativeSmooth.
-/

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false

open Set Function Manifold MeasureTheory ContinuousAlternatingMap
open scoped Manifold Topology ContDiff

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DR01

open SC01 NativeWithin

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  (I : ModelWithCorners ℝ E H)

attribute [local instance] tangentNorm tangentNormedSpace fibreFormNorm
  fibreFormRealSpace fibreFormComplexSpace fibreFormComplete

def cylinderCoefficient (P : ℝ × M → M) (k : ℕ)
    (a : PointForms (M := M) I k) (p : M) :
    ℝ × E → (ℝ × E) [⋀^Fin k]→L[ℝ] ℂ :=
  nativeCoordinate (𝓘(ℝ, ℝ).prod I) k
    (rawPullbackWithin I (𝓘(ℝ, ℝ).prod I)
      (Icc (0 : ℝ) 1 ×ˢ (univ : Set M)) P k a) (0, p)

theorem coordinateDomain_timeCylinder (p : M) :
    coordinateDomain (𝓘(ℝ, ℝ).prod I)
      (Icc (0 : ℝ) 1 ×ˢ (univ : Set M)) (0, p) =
      Icc (0 : ℝ) 1 ×ˢ (extChartAt I p).target := by
  unfold coordinateDomain
  rw [extChartAt_prod, extChartAt_model_space_eq_id]
  ext q
  simp [and_comm]

variable [IsManifold I ∞ M]

/-- Product-chart contraction agrees with the native spatial coordinate of
the actual time component; the time direction stays in the first slot. -/
theorem nativeTimeIntegrand_coordinate (P : ℝ × M → M) (k : ℕ)
    (a : PointForms (M := M) I (k + 1)) (p : M) (t : ℝ) {z : E}
    (hz : z ∈ (extChartAt I p).target) :
    nativeCoordinate I k (fun y => nativeTimeIntegrand I P k a y t) p z =
      timeComponent k (cylinderCoefficient I P (k + 1) a p (t, z)) := by
  have hpoint : (extChartAt (𝓘(ℝ, ℝ).prod I) (0, p)).symm (t, z) =
      (t, (extChartAt I p).symm z) := by
    rw [extChartAt_prod, extChartAt_model_space_eq_id]
    rfl
  ext v
  unfold cylinderCoefficient nativeCoordinate rawPullbackWithin nativeTimeIntegrand
  dsimp only
  simp only [timeComponent_apply, compContinuousLinearMap_apply]
  rw [hpoint, productChart_inverse_derivative I 0 p t hz]
  apply congrArg (a (P (t, (extChartAt I p).symm z)))
  funext i
  refine Fin.cases ?_ (fun _ => ?_) i
  · change (mfderivWithin (𝓘(ℝ, ℝ).prod I) I P
        (Icc (0 : ℝ) 1 ×ˢ (univ : Set M)) (t, (extChartAt I p).symm z)) (1, 0) =
      (mfderivWithin (𝓘(ℝ, ℝ).prod I) I P
        (Icc (0 : ℝ) 1 ×ˢ (univ : Set M)) (t, (extChartAt I p).symm z))
        (1, (mfderivWithin 𝓘(ℝ, E) I (extChartAt I p).symm (range I) z) 0)
    rw [_root_.map_zero]
    rfl
  · rfl

variable [FiniteDimensional ℝ E] {P : ℝ × M → M}
  (hP : ContMDiffOn (𝓘(ℝ, ℝ).prod I) I ∞ P (Icc (0 : ℝ) 1 ×ˢ (univ : Set M)))

include hP in
theorem cylinderCoefficient_smooth (k : ℕ) (a : NativeSmooth (M := M) I k) (p : M) :
    ContDiffOn ℝ ∞ (cylinderCoefficient I P k a.val p)
      (Icc (0 : ℝ) 1 ×ˢ (extChartAt I p).target) := by
  have hh := nativePullbackWithin_coordinate_smooth I (𝓘(ℝ, ℝ).prod I) hP (0, p)
    (timeCylinder_uniqueMDiffOn I) k a
  rw [coordinateDomain_timeCylinder I p] at hh
  exact hh

include hP in
theorem cylinderCoefficient_d (k : ℕ) (a : NativeSmooth (M := M) I k) (p : M)
    {q : ℝ × E} (hq : q ∈ Icc (0 : ℝ) 1 ×ˢ (extChartAt I p).target) :
    extDerivWithin (cylinderCoefficient I P k a.val p)
      (Icc (0 : ℝ) 1 ×ˢ (extChartAt I p).target) q =
      cylinderCoefficient I P (k + 1) (nativeRawD I k a.val) p q := by
  have hq' : q ∈ coordinateDomain (𝓘(ℝ, ℝ).prod I)
      (Icc (0 : ℝ) 1 ×ˢ (univ : Set M)) (0, p) := by
    rwa [coordinateDomain_timeCylinder I p]
  have hd := nativePullbackWithin_coordinate_D I (𝓘(ℝ, ℝ).prod I) hP (0, p)
    (timeCylinder_uniqueMDiffOn I) timeCylinder_subset_closure_interior k a hq'
  rw [coordinateDomain_timeCylinder I p] at hd
  exact hd

include hP in
theorem nativeTimeIntegrand_continuousOn (k : ℕ) (a : NativeSmooth (M := M) I (k + 1))
    (p : M) : ContinuousOn (nativeTimeIntegrand I P k a.val p) (Icc (0 : ℝ) 1) := by
  let z := (extChartAt I p) p
  have hz : z ∈ (extChartAt I p).target := (extChartAt I p).map_source (mem_extChartAt_source p)
  have hc : ContinuousOn (fun t => timeComponent k (cylinderCoefficient I P (k + 1) a.val p (t, z)))
      (Icc (0 : ℝ) 1) :=
    ((timeComponentCLM (E := E) (F := ℂ) k).continuous.comp_continuousOn
      (cylinderCoefficient_smooth I hP (k + 1) a p).continuousOn).comp
        (continuous_id.prodMk continuous_const).continuousOn (fun _ ht => ⟨ht, hz⟩)
  apply hc.congr
  intro t _
  have he := nativeTimeIntegrand_coordinate I P k a.val p t hz
  rw [nativeCoordinate_at_center I k (fun y => nativeTimeIntegrand I P k a.val y t) p] at he
  exact he

include hP in
theorem nativeTimeIntegrand_intervalIntegrable (k : ℕ)
    (a : NativeSmooth (M := M) I (k + 1)) (p : M) :
    IntervalIntegrable (nativeTimeIntegrand I P k a.val p) volume 0 1 :=
  (nativeTimeIntegrand_continuousOn I hP k a p).intervalIntegrable_of_Icc (by norm_num)

include hP in
theorem nativeIntegralK_coordinate (k : ℕ) (a : NativeSmooth (M := M) I (k + 1))
    (p : M) {z : E} (hz : z ∈ (extChartAt I p).target) :
    nativeCoordinate I k (nativeIntegralK I P k a.val) p z =
      -∫ t in (0 : ℝ)..1, timeComponent k (cylinderCoefficient I P (k + 1) a.val p (t, z)) := by
  let y := (extChartAt I p).symm z
  let B := mfderivWithin 𝓘(ℝ, E) I (extChartAt I p).symm (range I) z
  have hi := nativeTimeIntegrand_intervalIntegrable I hP k a y
  change (compContinuousLinearMapCLM B)
      (-∫ t in (0 : ℝ)..1, nativeTimeIntegrand I P k a.val y t) = _
  rw [map_neg, ← (compContinuousLinearMapCLM B).intervalIntegral_comp_comm hi]
  congr 1
  apply intervalIntegral.integral_congr
  intro t _
  exact nativeTimeIntegrand_coordinate I P k a.val p t hz

include hP in
/-- The genuine integral operator preserves SC01's original smooth-form
submodule.  Integrability and differentiating the integral were proved above.
-/
theorem nativeIntegralK_smooth (k : ℕ) (a : NativeSmooth (M := M) I (k + 1)) :
    nativeIntegralK I P k a.val ∈ NativeSmooth (M := M) I k := by
  intro p
  let beta : E → ℝ → E [⋀^Fin k]→L[ℝ] ℂ :=
    fun z t => timeComponent k (cylinderCoefficient I P (k + 1) a.val p (t, z))
  have hb : ContDiffOn ℝ ∞ (Function.uncurry beta)
      ((extChartAt I p).target ×ˢ Icc (0 : ℝ) 1) := by
    exact (timeComponentCLM (E := E) (F := ℂ) k).contDiff.comp_contDiffOn
      ((cylinderCoefficient_smooth I hP (k + 1) a p).comp
        (contDiffOn_snd.prodMk contDiffOn_fst) (fun _ hp => ⟨hp.2, hp.1⟩))
  have ht : (extChartAt I p).target = range I ∩ I.symm ⁻¹' (chartAt H p).target := by
    rw [extChartAt, OpenPartialHomeomorph.extend_target, inter_comm]
  have hu : IsOpen (I.symm ⁻¹' (chartAt H p).target) :=
    (chartAt H p).open_target.preimage I.continuous_symm
  have hi : ContDiffOn ℝ ∞ (fun z => -Analytic.timeIntegral beta z) (extChartAt I p).target := by
    rw [ht] at hb ⊢
    exact (Local.contDiffOn_timeIntegral_inter_open I.convex_range I.uniqueDiffOn hu beta hb).neg
  exact hi.congr (fun z hz => nativeIntegralK_coordinate I hP k a p hz)

#print axioms cylinderCoefficient_smooth
#print axioms cylinderCoefficient_d
#print axioms nativeTimeIntegrand_intervalIntegrable
#print axioms nativeIntegralK_coordinate
#print axioms nativeIntegralK_smooth

end KnotHolonomy.ContractRevision20261117.SourceForward0306.DR01
