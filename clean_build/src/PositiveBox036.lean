import K036IncomingMassChart
import CylinderTargetInverse
import RightBackEnergy
import RetainedClosedOutside
import CapClosedSquare
import TangentEvaluation036
import PureTerms036
import NativeCube036
import OpenComparison036

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 3500000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology CategoryTheory CategoryTheory.Limits MeasureTheory
open scoped Topology Simplicial ContDiff
namespace Knot036.Box
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open SC20Actual AD01Reentry1013 AD01Reentry1014 AD02Reentry1015 AD03Reentry1023 P009Relative
open Knot036.Chains OX07 SC24 SC22R1 SC25
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ContractRevision20261110.SourceOriginalRationalAWCap001
open DifferentialGeometry.Topology
open scoped Manifold

variable {M : Type} [TopologicalSpace M] {N : NativeAtlasData M} {n : ℕ}

variable (N : NativeAtlasData M) (i : N.Chart) (b : N.Model)
    (L : IF01.Coordinates 4 →L[ℝ] N.Model)
    (hm : MapsTo (fun y => b + L y) (Icc 0 1) (N.domain i))

private theorem box_form_re_scale (E : E4 ≃L[ℝ] N.Model) (r : ℝ)
    (hL : L = E.toContinuousLinearMap.comp ((2 * r) • SC25.coordinatesToE4))
    (a : InvariantForm N 4) (y : IF01.Coordinates 4) :
    (formOnBox N i b L a y (Pi.basisFun ℝ (Fin 4))).re =
      (2 * r) ^ 4 *
        (a.coefficient i (b + L y)
          (fun j => E (SC25.coordinatesToE4 ((Pi.basisFun ℝ (Fin 4)) j)))).re := by
  let v : Fin 4 → N.Model := fun j => E (SC25.coordinatesToE4 ((Pi.basisFun ℝ (Fin 4)) j))
  let A := a.coefficient i (b + L y)
  have hVec : (fun j => L ((Pi.basisFun ℝ (Fin 4)) j)) = fun j => (2 * r) • v j := by
    funext j
    rw [hL, ContinuousLinearMap.comp_apply, ContinuousLinearMap.smul_apply, map_smul] <;> rfl
  have hScale : formOnBox N i b L a y (Pi.basisFun ℝ (Fin 4)) = (2 * r) ^ 4 • A v := calc
    _ = A (fun j => (2 * r) • v j) := congrArg (fun w : Fin 4 → N.Model => A w) hVec
    _ = _ := by
      have hs := A.toAlternatingMap.map_smul_univ (fun _ : Fin 4 => 2 * r) v
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hs
      exact hs
  rw [hScale]
  change Complex.reCLM ((2 * r) ^ 4 • A v) = (2 * r) ^ 4 * (A v).re
  simp only [map_smul, Complex.reCLM_apply, smul_eq_mul]

include hm in
private theorem box_form_continuous (a : InvariantForm N 4) :
    ContinuousOn (fun y => formOnBox N i b L a y (Pi.basisFun ℝ (Fin 4)))
      (Icc (0 : IF01.Coordinates 4) 1) := by
  change ContinuousOn
    (fun y => a.coefficient i (b + L y) (fun j => L ((Pi.basisFun ℝ (Fin 4)) j))) (Icc 0 1)
  exact (((a.smooth i).continuousOn).comp
    (continuous_const.add L.continuous).continuousOn hm).eval_const _

include hm in
private theorem box_integral_re (a : InvariantForm N 4) :
    (∫ y in Icc (0 : IF01.Coordinates 4) 1,
        formOnBox N i b L a y (Pi.basisFun ℝ (Fin 4))).re =
      ∫ y in Icc (0 : IF01.Coordinates 4) 1,
        (formOnBox N i b L a y (Pi.basisFun ℝ (Fin 4))).re :=
  (Complex.reCLM.integral_comp_comm
    ((box_form_continuous N i b L hm a).integrableOn_compact isCompact_Icc)).symm

include hm in
theorem box_integral_re_nonneg (E : E4 ≃L[ℝ] N.Model) (r : ℝ) (hr : 0 < r)
    (hL : L = E.toContinuousLinearMap.comp ((2 * r) • SC25.coordinatesToE4))
    (a : InvariantForm N 4) (ha : ∀ z ∈ N.domain i,
      0 ≤ (a.coefficient i z
        (fun j => E (SC25.coordinatesToE4 ((Pi.basisFun ℝ (Fin 4)) j)))).re) :
    0 ≤ (∫ y in Icc (0 : IF01.Coordinates 4) 1,
      formOnBox N i b L a y (Pi.basisFun ℝ (Fin 4))).re := by
  rw [box_integral_re N i b L hm a]
  apply setIntegral_nonneg measurableSet_Icc
  intro y hy
  rw [box_form_re_scale N i b L E r hL a y]
  exact mul_nonneg (pow_nonneg (mul_nonneg (by norm_num) hr.le) 4) (ha _ (hm hy))

include hm in
theorem box_integral_re_pos (E : E4 ≃L[ℝ] N.Model) (r : ℝ) (hr : 0 < r)
    (hL : L = E.toContinuousLinearMap.comp ((2 * r) • SC25.coordinatesToE4))
    (a : InvariantForm N 4) (ha : ∀ z ∈ N.domain i,
      0 ≤ (a.coefficient i z
        (fun j => E (SC25.coordinatesToE4 ((Pi.basisFun ℝ (Fin 4)) j)))).re)
    (hpos : ∃ y ∈ interior (Icc (0 : IF01.Coordinates 4) 1),
      0 < (a.coefficient i (b + L y)
        (fun j => E (SC25.coordinatesToE4 ((Pi.basisFun ℝ (Fin 4)) j)))).re) :
    0 < (∫ y in Icc (0 : IF01.Coordinates 4) 1,
      formOnBox N i b L a y (Pi.basisFun ℝ (Fin 4))).re := by
  rw [box_integral_re N i b L hm a]
  let K : Set (IF01.Coordinates 4) := Icc 0 1
  let f (y : IF01.Coordinates 4) : ℝ :=
    (formOnBox N i b L a y (Pi.basisFun ℝ (Fin 4))).re
  let g : IF01.Coordinates 4 → ℝ := K.indicator f
  have hK : MeasurableSet K := measurableSet_Icc
  have hf : ContinuousOn f K :=
    Complex.reCLM.continuous.comp_continuousOn (box_form_continuous N i b L hm a)
  have hIntegrable : Integrable g volume :=
    (integrable_indicator_iff hK).mpr (hf.integrableOn_compact isCompact_Icc)
  have hScale : 0 < (2 * r) ^ 4 := pow_pos (mul_pos (by norm_num) hr) 4
  have hNonneg : 0 ≤ g := by
    intro y
    by_cases hy : y ∈ K
    · change 0 ≤ K.indicator f y
      rw [indicator_of_mem hy]
      change 0 ≤ (formOnBox N i b L a y (Pi.basisFun ℝ (Fin 4))).re
      rw [box_form_re_scale N i b L E r hL a y]
      exact mul_nonneg hScale.le (ha _ (hm hy))
    · change 0 ≤ g y
      simp [g, hy]
  obtain ⟨y, hy, hPositive⟩ := hpos
  have hfy : 0 < f y := by
    change 0 < (formOnBox N i b L a y (Pi.basisFun ℝ (Fin 4))).re
    rw [box_form_re_scale N i b L E r hL a y]
    exact mul_pos hScale hPositive
  have hNearK : K ∈ 𝓝 y :=
    mem_of_superset (isOpen_interior.mem_nhds hy) interior_subset
  have hNear : {z | z ∈ K ∧ 0 < f z} ∈ 𝓝 y := by
    have hNearPos : ∀ᶠ z in 𝓝 y, f z ∈ Ioi (0 : ℝ) :=
      (hf.continuousAt hNearK).tendsto.eventually
        (isOpen_Ioi.eventually_mem (show f y ∈ Ioi (0 : ℝ) from hfy))
    filter_upwards [hNearK, hNearPos] with z hz hp
    exact ⟨hz, hp⟩
  obtain ⟨ε, hε, hBall⟩ := Metric.mem_nhds_iff.mp hNear
  have hSupport : Metric.ball y ε ⊆ Function.support g := by
    intro z hz
    have h := hBall hz
    change g z ≠ 0
    unfold g
    rw [indicator_of_mem h.1]
    exact h.2.ne'
  have hMass : 0 < (volume : Measure (IF01.Coordinates 4)) (Function.support g) :=
    (Metric.isOpen_ball.measure_pos volume ⟨y,Metric.mem_ball_self hε⟩).trans_le (measure_mono hSupport)
  have hIntegral := (integral_pos_iff_support_of_nonneg hNonneg hIntegrable).mpr hMass
  change 0 < ∫ y in K, f y
  simpa only [g, integral_indicator hK] using hIntegral

#print axioms box_integral_re_nonneg
#print axioms box_integral_re_pos

end Knot036.Box
end
