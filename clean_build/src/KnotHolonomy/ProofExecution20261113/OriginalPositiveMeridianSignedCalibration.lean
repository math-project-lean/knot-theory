import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.LinearAlgebra.Determinant
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.InnerProductSpace.PiL2
import KnotHolonomy.Family.DoubleTwistComplementCover
import KnotHolonomy.Dots.SharedGeometry
import KnotHolonomy.ProofExecution20261113.OriginalDiskDegreeReadsItsActualTorusBoundary
import KnotHolonomy.ProofExecution20261113.OriginalGaussTargetBoundaryUsesItsFixedOutwardCoordinates
import KnotHolonomy.ProofExecution20261113.OriginalPositiveMeridianCalibratesItsOrderedRim
import KnotHolonomy.ProofExecution20261113.OriginalDiskNorthGaussReadsItsActualMeridianCharacter
import KnotHolonomy.ProofExecution20261113.OriginalPhysicalGaussMapHasItsExactIntegerDegree
import KnotHolonomy.ProofExecution20261113.OriginalOrderedRimHasItsActualSuspensionBoundary
import KnotHolonomy.ProofExecution20261113.OriginalGaussFillingHasItsActualGlobalIntersectionDegree

noncomputable section
open Set Function Topology ContinuousMap DifferentialGeometry.Topology
open KnotHolonomy.Family KnotHolonomy.Unknotting KnotHolonomy.Geometry
open KnotHolonomy.Handoff20261011.CanonicalCollarMeridian
open KnotHolonomy.Family.DoubleTwistPresentationComparison
open KnotHolonomy.ProofExecution20261021
open KnotHolonomy.Handoff20261011.ActualTargetBirthInputs
open DoubleTwistCanonicalPeripheral DoubleTwistCutMeridians KnotFramingCorrection
open KnotHolonomy.ProofExecution20261113.OriginalPoleGaussIntegralReadsActualPhase
open KnotHolonomy.ProofExecution20261113.OriginalPoleGaussIntegralReadsPeripheralClass
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Unknotting.KnotType (Representative S3)
open KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Family.KnotExteriorPeripheralLoops
open KnotHolonomy.Family.DoubleTwistLayout (period)
open KnotHolonomy.Family.DoubleTwistComplementCover (cutClock)
open KnotHolonomy.Family.DoubleTwistCutMeridians (positiveRepresentative)
open KnotHolonomy.Topology.CircleFundamentalGroup (positiveClass)
open KnotHolonomy.Handoff20261011
open TargetLinkingGaussMap IntegralTorusGaussCycle
open IntegralHurewiczSphereEquator
open KnotHolonomy.ProofExecution20261113.OriginalReferenceRealPreferredLongitudePeriod
open KnotHolonomy.ProofExecution20261113.OriginalOutgoingGaussCoordinateDescendsToItsActualBasedGroup
open KnotHolonomy.ProofExecution20261113.OriginalDiskNorthGaussReadsItsActualMeridianCharacter
open KnotHolonomy.ProofExecution20261113.OriginalPositiveMeridianCalibratesItsOrderedRim
open KnotHolonomy.ProofExecution20261113.OriginalPhysicalGaussMapHasItsExactIntegerDegree
open KnotHolonomy.ProofExecution20261113.OriginalOrderedRimHasItsActualSuspensionBoundary
open KnotHolonomy.ProofExecution20261113.OriginalGaussFillingHasItsActualGlobalIntersectionDegree (targetGenerator)
open KnotHolonomy.ProofExecution20261113.OriginalGaussTargetBoundaryUsesItsFixedOutwardCoordinates
open scoped Topology unitInterval
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 16000000

open KnotHolonomy.Dots.Interface (ParameterInterval spectralParameters)
open KnotHolonomy.ProofExecution20261021.SourceOriginalCollarGaugeNormalization (r0)
open KnotHolonomy.Family.KnotTubeMap (tubeMap)
open KnotHolonomy.Dots.Development.SphereIntegration (rotatedChartInverse)
open KnotHolonomy.ProofExecution20261113.OriginalGaussFillingHasItsActualGlobalIntersectionDegree (ProductDiskSpace ProductDiskRim orderedProductRimClass)

namespace KnotHolonomy.ProofExecution20261113.OriginalPositiveMeridianSignedCalibration
private abbrev StockExpectedE3 := SphereChart.E3
private abbrev StockExpectedE4 := SphereChart.E4
private abbrev StockExpectedSphere2 := Metric.sphere (0 : StockExpectedE3) 1
end KnotHolonomy.ProofExecution20261113.OriginalPositiveMeridianSignedCalibration

namespace KnotHolonomy.ProofExecution20261113.OriginalPositiveMeridianSignedCalibration

end KnotHolonomy.ProofExecution20261113.OriginalPositiveMeridianSignedCalibration

noncomputable section
open Filter Function
open scoped Topology
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.OriginalPositiveMeridianExactGerm

/-- Transport the exact local germ, not a postulated singular-homology sign.
The physical Cartesian map agrees locally with its proved polar expression,
and the source change uses the actual ordered positive Cartesian chart. -/
private theorem local_exact_positive_polar_germ_has_positive_cartesian_derivative
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [Module.Finite ℝ E]
    {f X Y : E → E} {z : E} {A B : E ≃L[ℝ] E}
    (hX : HasStrictFDerivAt X (A : E →L[ℝ] E) z)
    (hY : HasFDerivAt Y (B : E →L[ℝ] E) z)
    (hG : f ∘ X =ᶠ[𝓝 z] Y)
    (hA : 0 < LinearMap.det A.toLinearMap)
    (hB : 0 < LinearMap.det B.toLinearMap) :
    HasFDerivAt f ((A.symm.trans B) : E →L[ℝ] E) (X z) ∧
      0 < LinearMap.det (A.symm.trans B).toLinearMap := by
  let invX := hX.localInverse X A z
  have hI : invX (X z) = z := hX.localInverse_apply_image
  have hD : HasFDerivAt (Y ∘ invX) (B.toContinuousLinearMap.comp A.symm.toContinuousLinearMap) (X z) := by
    rw [← hI] at hY
    exact hY.comp (X z) hX.to_localInverse.hasFDerivAt
  have hEq : Y ∘ invX =ᶠ[𝓝 (X z)] f := by
    have h₁ := hG.comp_tendsto hX.localInverse_tendsto
    filter_upwards [h₁,hX.eventually_right_inverse] with w hw hw₂
    change f (X (invX w)) = Y (invX w) at hw
    rw [show X (invX w) = w from hw₂] at hw
    exact hw.symm
  refine ⟨hD.congr_of_eventuallyEq hEq.symm,?_⟩
  have hid : A.toLinearMap.comp A.symm.toLinearMap = LinearMap.id := by
    ext x
    exact A.apply_symm_apply x
  have hprod : LinearMap.det A.toLinearMap * LinearMap.det A.symm.toLinearMap = 1 := by
    rw [← LinearMap.det_comp, hid, LinearMap.det_id]
  have hAi : 0 < LinearMap.det A.symm.toLinearMap := by
    have hp : 0 < LinearMap.det A.toLinearMap * LinearMap.det A.symm.toLinearMap := by
      rw [hprod]
      norm_num
    exact pos_of_mul_pos_right hp hA.le
  change 0 < LinearMap.det (B.toLinearMap.comp A.symm.toLinearMap)
  rw [LinearMap.det_comp]
  exact mul_pos hB hAi

end KnotHolonomy.ProofExecution20261113.OriginalPositiveMeridianExactGerm


noncomputable section
open ContinuousLinearMap
open scoped Matrix
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.OriginalPositiveMeridianExactGerm

private abbrev V := Fin 4 → ℝ
private def root : V := ![1/2,0,1/4,0]
private abbrev e (i : Fin 4) : V →L[ℝ] ℝ := ContinuousLinearMap.proj i
private abbrev g (k : ℝ) (x : V) := k * x 1
private abbrev phase (x : V) := (8 * Real.pi) * x 3
private def radialDenom (k : ℝ) (x : V) := Real.sqrt ((g k x)^2 + (1/4 : ℝ)^2)

-- After shifting the same positive clocks by cutClock/period and 11/16,
-- the actual K−P horizontal vector is
-- (k*s, −sin(8πt)/4, cos(8πt)/4), before its final signed E4 inclusion.
private def capGerm (k : ℝ) (x : V) : V :=
  ![4 * (x 2 - x 0),
    4 * x 2 * (g k x / radialDenom k x),
    -(4 * x 2 * ((1/4) * Real.sin (phase x) / radialDenom k x)),
    -(4 * x 2 * ((1/4) * Real.cos (phase x) / radialDenom k x))]

private theorem radialDenom_at_root (k : ℝ) : radialDenom k root = 1/4 := by
  have h : (g k root)^2 + (1/4 : ℝ)^2 = (1/4 : ℝ)^2 := by simp [g,root]
  rw [radialDenom,h,Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1/4)]

private theorem radialDenom_derivative (k : ℝ) :
    HasFDerivAt (radialDenom k) (0 : V →L[ℝ] ℝ) root := by
  have hg := (hasFDerivAt_apply (𝕜 := ℝ) 1 root).const_mul k
  have hg₂ := (hg.pow 2).add_const ((1/4 : ℝ)^2)
  have hv : g k root = 0 := by simp [g,root]
  have hn : (g k root)^2 + (1/4 : ℝ)^2 ≠ 0 := by rw [hv]; norm_num
  have ht := hg₂.sqrt hn
  change HasFDerivAt (fun y : V => √((k * y 1)^2 + (1/4 : ℝ)^2)) (0 : V →L[ℝ] ℝ) root
  convert ht using 1
  apply ContinuousLinearMap.ext
  intro x
  simp [root]

private def rows (k : ℝ) (i : Fin 4) : V →L[ℝ] ℝ :=
  ![(4 : ℝ) • (e 2 - e 0),(4*k) • e 1, -(8*Real.pi) • e 3, -(4 : ℝ) • e 2] i

private theorem capGerm_has_derivative (k : ℝ) :
    HasFDerivAt (capGerm k) (ContinuousLinearMap.pi (rows k)) root := by
  have hd := radialDenom_derivative k
  have hn : radialDenom k root ≠ 0 := by rw [radialDenom_at_root]; norm_num
  have hinv : HasFDerivAt (Inv.inv ∘ radialDenom k) (0 : V →L[ℝ] ℝ) root := by
    have hh := (hasFDerivAt_inv' (𝕜 := ℝ) hn).comp root hd
    rwa [ContinuousLinearMap.comp_zero] at hh
  have hr := (hasFDerivAt_apply (𝕜 := ℝ) 2 root).const_mul (4 : ℝ)
  have hg := (hasFDerivAt_apply (𝕜 := ℝ) 1 root).const_mul k
  have ht := (hasFDerivAt_apply (𝕜 := ℝ) 3 root).const_mul (8 * Real.pi)
  have hs := ((Real.hasDerivAt_sin (phase root)).comp_hasFDerivAt root ht).const_mul (1/4 : ℝ)
  have hc := ((Real.hasDerivAt_cos (phase root)).comp_hasFDerivAt root ht).const_mul (1/4 : ℝ)
  apply hasFDerivAt_pi''
  intro i
  fin_cases i
  · simpa [capGerm,rows] using ((hasFDerivAt_apply (𝕜 := ℝ) 2 root).sub (hasFDerivAt_apply (𝕜 := ℝ) 0 root)).const_mul (4 : ℝ)
  · have hh := hr.mul (hg.mul hinv)
    convert hh using 1
    · funext v
      change 4 * v 2 * (g k v / radialDenom k v) = _
      rw [div_eq_mul_inv]
      rfl
    apply ContinuousLinearMap.ext
    intro x
    simp only [Function.comp_apply,Pi.mul_apply,radialDenom_at_root]
    simp [rows,root]
    ring
  · have hh := (hr.mul (hs.mul hinv)).neg
    convert hh using 1
    · funext v
      change -(4 * v 2 * ((1/4) * Real.sin (phase v) / radialDenom k v)) = _
      rw [div_eq_mul_inv]
      rfl
    apply ContinuousLinearMap.ext
    intro x
    simp only [Function.comp_apply,Pi.mul_apply,radialDenom_at_root]
    simp [rows,phase,root]
  · have hh := (hr.mul (hc.mul hinv)).neg
    convert hh using 1
    · funext v
      change -(4 * v 2 * ((1/4) * Real.cos (phase v) / radialDenom k v)) = _
      rw [div_eq_mul_inv]
      rfl
    apply ContinuousLinearMap.ext
    intro x
    simp only [Function.comp_apply,Pi.mul_apply,radialDenom_at_root]
    simp [rows,phase,root]

private theorem cap_matrix_det (a b : ℝ) :
    Matrix.det (!![-4,0,4,0; 0,a,0,0; 0,0,0,-b; 0,0,-4,0] : Matrix (Fin 4) (Fin 4) ℝ) =
      16 * a * b := by
  rw [Matrix.det_succ_row_zero,Fin.sum_univ_four]
  simp [Matrix.det_fin_three,Fin.succAbove]
  ring

private theorem cap_germ_of_original_shifted_positive_clock_is_positive (k : ℝ) (hk : 0 < k) :
    HasFDerivAt (capGerm k) (ContinuousLinearMap.pi (rows k)) root ∧
    0 < Matrix.det (fun i j : Fin 4 => rows k i (Pi.single j 1)) := by
  refine ⟨capGerm_has_derivative k,?_⟩
  have he : (fun i j : Fin 4 => rows k i (Pi.single j 1)) =
      (!![-4,0,4,0; 0,4*k,0,0; 0,0,0,-(8*Real.pi); 0,0,-4,0] : Matrix (Fin 4) (Fin 4) ℝ) := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [rows,Pi.single_apply]
  rw [he,cap_matrix_det]
  positivity

end KnotHolonomy.ProofExecution20261113.OriginalPositiveMeridianExactGerm


noncomputable section
open ContinuousLinearMap
open scoped Matrix
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.OriginalPositiveMeridianSourcePolarChart

private abbrev V := Fin 4 → ℝ
private def root : V := ![1/2,0,1/4,0]
private abbrev e (i : Fin 4) : V →L[ℝ] ℝ := ContinuousLinearMap.proj i
private abbrev α (s : ℝ) (x : V) := (2 * Real.pi) * (s + x 1)
private abbrev β (t : ℝ) (x : V) := (2 * Real.pi) * (t + x 3)

-- These are precisely the two circle phases on the individual positive disks.
-- The source order here is radius one, phase one, radius two, phase two.
private def X (s t : ℝ) (x : V) : V :=
  ![x 0 * Real.cos (α s x),x 0 * Real.sin (α s x),
    x 2 * Real.cos (β t x),x 2 * Real.sin (β t x)]

private def rows (s t : ℝ) (i : Fin 4) : V →L[ℝ] ℝ :=
  ![Real.cos (2*Real.pi*s) • e 0 - (Real.pi * Real.sin (2*Real.pi*s)) • e 1,
    Real.sin (2*Real.pi*s) • e 0 + (Real.pi * Real.cos (2*Real.pi*s)) • e 1,
    Real.cos (2*Real.pi*t) • e 2 - ((Real.pi/2) * Real.sin (2*Real.pi*t)) • e 3,
    Real.sin (2*Real.pi*t) • e 2 + ((Real.pi/2) * Real.cos (2*Real.pi*t)) • e 3] i

private theorem polar_strict_derivative (s t : ℝ) :
    HasStrictFDerivAt (X s t) (ContinuousLinearMap.pi (rows s t)) root := by
  have H (i : Fin 4) : HasStrictFDerivAt (fun x : V => x i) (e i) root :=
    (e i).hasStrictFDerivAt
  have ha := ((H 1).const_add s).const_mul (2 * Real.pi)
  have hb := ((H 3).const_add t).const_mul (2 * Real.pi)
  change HasStrictFDerivAt (fun x i => X s t x i) (ContinuousLinearMap.pi (rows s t)) root
  apply hasStrictFDerivAt_pi.mpr
  intro i
  fin_cases i
  · have hh := (H 0).mul ((Real.hasStrictDerivAt_cos (α s root)).comp_hasStrictFDerivAt root ha)
    convert hh using 1
    · rfl
    apply ContinuousLinearMap.ext
    intro x
    simp [rows,root,α,Function.comp_apply]
    ring
  · have hh := (H 0).mul ((Real.hasStrictDerivAt_sin (α s root)).comp_hasStrictFDerivAt root ha)
    convert hh using 1
    · rfl
    apply ContinuousLinearMap.ext
    intro x
    simp [rows,root,α,Function.comp_apply]
    ring
  · have hh := (H 2).mul ((Real.hasStrictDerivAt_cos (β t root)).comp_hasStrictFDerivAt root hb)
    convert hh using 1
    · rfl
    apply ContinuousLinearMap.ext
    intro x
    simp [rows,root,β,Function.comp_apply]
    ring
  · have hh := (H 2).mul ((Real.hasStrictDerivAt_sin (β t root)).comp_hasStrictFDerivAt root hb)
    convert hh using 1
    · rfl
    apply ContinuousLinearMap.ext
    intro x
    simp [rows,root,β,Function.comp_apply]
    ring

private theorem polar_det_positive (s t : ℝ) :
    0 < Matrix.det (fun i j : Fin 4 => rows s t i (Pi.single j 1)) := by
  let a := 2*Real.pi*s
  let b := 2*Real.pi*t
  have he : (fun i j : Fin 4 => rows s t i (Pi.single j 1)) =
      (!![Real.cos a,-Real.pi * Real.sin a,0,0; Real.sin a,Real.pi * Real.cos a,0,0;
        0,0,Real.cos b,-(Real.pi/2) * Real.sin b; 0,0,Real.sin b,(Real.pi/2)*Real.cos b] :
        Matrix (Fin 4) (Fin 4) ℝ) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [rows,a,b,neg_mul]
  rw [he,Matrix.det_succ_row_zero,Fin.sum_univ_four]
  simp [Matrix.det_fin_three,Fin.succAbove]
  have ht (z : ℝ) : Real.cos z ^ 2 + Real.sin z ^ 2 = 1 := by
    linarith [Real.sin_sq_add_cos_sq z]
  have hd : 0 < Real.pi * (Real.cos a ^ 2 + Real.sin a ^ 2) *
      ((Real.pi/2) * (Real.cos b ^ 2 + Real.sin b ^ 2)) := by
    rw [ht,ht]
    positivity
  convert hd using 1
  ring

private theorem both_ordered_positive_disk_radial_phase_charts_are_positive (s t : ℝ) :
    HasStrictFDerivAt (X s t) (ContinuousLinearMap.pi (rows s t)) root ∧
    0 < Matrix.det (fun i j : Fin 4 => rows s t i (Pi.single j 1)) :=
  ⟨polar_strict_derivative s t,polar_det_positive s t⟩

end KnotHolonomy.ProofExecution20261113.OriginalPositiveMeridianSourcePolarChart


noncomputable section
open ContinuousLinearMap
open scoped Topology Matrix
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.OriginalPositiveMeridianCartesianGerm

private abbrev V := Fin 4 → ℝ
private abbrev U := EuclideanSpace ℝ (Fin 4)
private abbrev E3 := EuclideanSpace ℝ (Fin 3)
private abbrev E2 := EuclideanSpace ℝ (Fin 2)
private abbrev L : U ≃L[ℝ] V := PiLp.continuousLinearEquiv 2 ℝ _
private abbrev b₂ := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
private abbrev b₄ := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis

private def order : U ≃L[ℝ] (E2 × E2) :=
  ((b₄.equiv (b₂.prod b₂) (finSumFinEquiv (m := 2) (n := 2)).symm)).toContinuousLinearEquiv

private def splitR : V →ₗ[ℝ] (E2 × E2) where
  toFun x := (WithLp.toLp 2 ![x 0,x 1],WithLp.toLp 2 ![x 2,x 3])
  map_add' x y := by
    apply Prod.ext <;> apply PiLp.ext <;> intro i <;> fin_cases i <;> rfl
  map_smul' a x := by
    apply Prod.ext <;> apply PiLp.ext <;> intro i <;> fin_cases i <;> rfl

private theorem exact_ordered_chart_reads_two_cartesian_pairs (x : V) :
    order (L.symm x) = (WithLp.toLp 2 ![x 0,x 1],WithLp.toLp 2 ![x 2,x 3]) := by
  have h : order.toLinearMap = splitR.comp L.toLinearMap := by
    apply b₄.ext
    intro j
    change b₄.equiv (b₂.prod b₂) (finSumFinEquiv (m := 2) (n := 2)).symm (b₄ j) =
      splitR (L (b₄ j))
    rw [Module.Basis.equiv_apply,Module.Basis.prod_apply]
    have hfin (k : Fin 4) : (finSumFinEquiv (m := 2) (n := 2)).symm k =
        (![Sum.inl (0 : Fin 2),Sum.inl 1,Sum.inr 0,Sum.inr 1] : Fin 4 → Fin 2 ⊕ Fin 2) k := by
      fin_cases k <;> rfl
    rw [hfin]
    rw [show b₄ j = EuclideanSpace.single j 1 from EuclideanSpace.basisFun_apply _ _ _]
    fin_cases j <;> apply Prod.ext <;> apply PiLp.ext <;> intro i <;> fin_cases i <;>
      simp [splitR,b₂,EuclideanSpace.basisFun_apply]
  have hh := LinearMap.congr_fun h (L.symm x)
  change order (L.symm x) = splitR (L (L.symm x)) at hh
  rwa [L.apply_symm_apply] at hh

private theorem shifted_clock_raw_vector_is_actual_cap_vector (k c s t : ℝ) (hk : k ≠ 0) :
    -(![c - k * (c/k+s),
        (1/4) * Real.cos (2 * Real.pi * (4 * ((11/16 : ℝ)+t) - 2)),
        (1/4) * Real.sin (2 * Real.pi * (4 * ((11/16 : ℝ)+t) - 2))] : Fin 3 → ℝ) =
      ![k*s,-(1/4)*Real.sin ((8*Real.pi)*t),(1/4)*Real.cos ((8*Real.pi)*t)] := by
  have hclock : 2 * Real.pi * (4 * ((11/16 : ℝ)+t) - 2) =
      ((8*Real.pi)*t - Real.pi / 2) + 2*Real.pi := by ring
  have h : k * (c/k) = c := by field_simp
  funext i
  fin_cases i
  · change -(c-k*(c/k+s)) = k*s
    rw [mul_add,h]
    ring
  · change -((1/4) * Real.cos _) = -(1/4) * Real.sin ((8*Real.pi)*t)
    rw [hclock,Real.cos_add_two_pi,Real.cos_sub_pi_div_two]
    ring
  · change -((1/4) * Real.sin _) = (1/4) * Real.cos ((8*Real.pi)*t)
    rw [hclock,Real.sin_add_two_pi,Real.sin_sub_pi_div_two]
    ring

private theorem actual_cap_norm_is_the_polar_denominator (k s t : ℝ) :
    ‖(WithLp.toLp 2 ![k*s,-(1/4)*Real.sin ((8*Real.pi)*t),
      (1/4)*Real.cos ((8*Real.pi)*t)] : E3)‖ =
      Real.sqrt ((k*s)^2+(1/4:ℝ)^2) := by
  rw [EuclideanSpace.norm_eq,Fin.sum_univ_three]
  simp only [Real.norm_eq_abs,sq_abs]
  congr 1
  change (k*s)^2 + (-(1/4)*Real.sin ((8*Real.pi)*t))^2 + ((1/4)*Real.cos ((8*Real.pi)*t))^2 = (k*s)^2+(1/4:ℝ)^2
  have h := Real.sin_sq_add_cos_sq ((8*Real.pi)*t)
  nlinarith [h]

private theorem rows_positive_reads_determinant (r : Fin 4 → V →L[ℝ] ℝ)
    (h : 0 < Matrix.det (fun i j : Fin 4 => r i (Pi.single j 1))) :
    0 < LinearMap.det (ContinuousLinearMap.pi r).toLinearMap := by
  rw [← LinearMap.det_toMatrix (Pi.basisFun ℝ (Fin 4))]
  convert h using 1
  congr 1

private theorem polar_matrix_supplies_continuous_linear_equivalence (r : Fin 4 → V →L[ℝ] ℝ)
    (h : 0 < Matrix.det (fun i j : Fin 4 => r i (Pi.single j 1))) :
    ∃ A : V ≃L[ℝ] V, (A : V →L[ℝ] V) = ContinuousLinearMap.pi r ∧
      0 < LinearMap.det A.toLinearMap := by
  let D := ContinuousLinearMap.pi r
  have hd : 0 < LinearMap.det D.toLinearMap := rows_positive_reads_determinant r h
  have hi : Function.Injective D := by
    change Function.Injective D.toLinearMap
    rw [← LinearMap.ker_eq_bot]
    by_contra hn
    exact hd.ne' (LinearMap.det_eq_zero_iff_ker_ne_bot.mpr hn)
  have hj : Function.Bijective D.toLinearMap :=
    ⟨hi,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hi⟩
  let A := (LinearEquiv.ofBijective D.toLinearMap hj).toContinuousLinearEquiv
  exact ⟨A,rfl,hd⟩

end KnotHolonomy.ProofExecution20261113.OriginalPositiveMeridianCartesianGerm

noncomputable section
open Filter Set Function Topology ContinuousMap
open KnotHolonomy.Unknotting KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Family.DoubleTwistLayout (period period_pos width_ge_two)
open KnotHolonomy.Family.DoubleTwistComplementCover (cutClock cutClock_mem_Ico)
open KnotHolonomy.Family.KnotBoundaryTorus (circleCoordinates_eq_re_im)
open scoped Topology unitInterval
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.ProofExecution20261113.OriginalPositiveMeridianCartesianGerm

private abbrev Ec := SphereChart.E3
private abbrev root := (![1/2,0,1/4,0] : V)
private abbrev hC : (AddCircle (1 : ℝ)) ≃ₜ Circle :=
  AddCircle.homeomorphCircle (T := 1) one_ne_zero
private def phaseCircle (s : ℝ) : Circle := hC (s : (AddCircle (1 : ℝ)))
private abbrev aClock (m : ℕ) (x : V) := cutClock m 0 / period m + x 1
private abbrev bClock (x : V) := (11/16 : ℝ) + x 3

private theorem normal_phase_is_cartesian (s : ℝ) :
    circlePoint (phaseCircle s) =
      WithLp.toLp 2 ![Real.cos ((2*Real.pi)*s),Real.sin ((2*Real.pi)*s)] := by
  change KnotHolonomy.Family.KnotBoundaryTorus.circleCoordinates (phaseCircle s) = _
  rw [circleCoordinates_eq_re_im,phaseCircle,AddCircle.homeomorphCircle_apply,
    AddCircle.toCircle_apply_mk,div_one,Circle.coe_exp,Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im]

private theorem all_actual_meridian_clocks_are_in_the_same_germ (m : ℕ) :
    ∀ᶠ x in 𝓝 root,
      0 < x 0 ∧ 0 < x 2 ∧ x 2 < x 0 ∧
      0 < aClock m x ∧ aClock m x < 1 ∧
      (1/2 : ℝ) < bClock x ∧ bClock x < 3/4 ∧
      |period m * aClock m x - cutClock m 0| < 1/2 := by
  have hk := period_pos m
  have hp : 0 < cutClock m 0 := by
    unfold cutClock
    simp
    linarith [width_ge_two m]
  have hin := (cutClock_mem_Ico m 0).2
  have a0 : 0 < aClock m root := by
    simpa [aClock,root] using div_pos hp hk
  have a1 : aClock m root < 1 := by
    simpa [aClock,root] using (div_lt_one hk).2 hin
  have hClose : |period m * aClock m root - cutClock m 0| < 1/2 := by
    have hh : period m * aClock m root - cutClock m 0 = 0 := by
      change period m * (cutClock m 0 / period m + 0) - cutClock m 0 = 0
      rw [add_zero]
      field_simp
      ring
    rw [hh,abs_zero]
    norm_num
  have c (i : Fin 4) : Continuous (fun x : V => x i) := continuous_apply i
  have sa : Continuous (aClock m) := continuous_const.add (c 1)
  have sb : Continuous bClock := continuous_const.add (c 3)
  have sh : Continuous (fun x : V => |period m * aClock m x - cutClock m 0|) :=
    ((continuous_const.mul sa).sub continuous_const).abs
  have h0 := (isOpen_lt continuous_const (c 0)).mem_nhds (by norm_num [root] : 0 < root 0)
  have h2 := (isOpen_lt continuous_const (c 2)).mem_nhds (by norm_num [root] : 0 < root 2)
  have h20 := (isOpen_lt (c 2) (c 0)).mem_nhds (by norm_num [root] : root 2 < root 0)
  have ha0 := (isOpen_lt continuous_const sa).mem_nhds a0
  have ha1 := (isOpen_lt sa continuous_const).mem_nhds a1
  have hb0 := (isOpen_lt continuous_const sb).mem_nhds (by norm_num [bClock,root] : (1/2 : ℝ) < bClock root)
  have hb1 := (isOpen_lt sb continuous_const).mem_nhds (by norm_num [bClock,root] : bClock root < 3/4)
  have hc := (isOpen_lt sh continuous_const).mem_nhds hClose
  filter_upwards [h0,h2,h20,ha0,ha1,hb0,hb1,hc] with x h0x h2x h20x ha0x ha1x hb0x hb1x hcx
  exact ⟨h0x,h2x,h20x,ha0x,ha1x,hb0x,hb1x,hcx⟩

private def polarPoint (m : ℕ) (x : V) : E2 × E2 :=
  (x 0 • circlePoint (phaseCircle (aClock m x)), x 2 • circlePoint (phaseCircle (bClock x)))

private def ambient (v : ℝ × Ec) : E4 :=
  WithLp.toLp 2 ![v.1,v.2 0,v.2 1,-v.2 2]

private abbrev rawShift (k : ℝ) (x : V) : Fin 3 → ℝ :=
  ![k*x 1,-(1/4)*Real.sin ((8*Real.pi)*x 3),(1/4)*Real.cos ((8*Real.pi)*x 3)]

private def actualPolarGerm (k : ℝ) (x : V) : E4 :=
  let W : Ec := WithLp.toLp 2 (rawShift k x)
  ambient (4 * (x 2-x 0), (4*x 2) • (‖W‖⁻¹ • W))

/-- The actual continuous cone and the explicit cap model are the very same
function on the open neighborhood of the original physical ray. -/
private theorem exact_actual_meridian_cone_agrees_with_shifted_polar_germ
    (m : ℕ) (Γ : C(Circle × Circle, Metric.sphere (0 : Ec) 1))
    (F : C(E2 × E2,E4))
    (hF : ∀ (a b : ℝ), 0 ≤ a → 0 ≤ b → ∀ z v : Circle,
      F (a • circlePoint z,b • circlePoint v) =
        ambient (4 * (b-a),(4 * min a b) • (Γ (z,v) : Ec)))
    (hΓ : ∀ s t : unitInterval, |period m * (s : ℝ) - cutClock m 0| < 1/2 →
      (1/2 : ℝ) < (t : ℝ) → (t : ℝ) ≤ 3/4 →
      let w : Fin 3 → ℝ := ![cutClock m 0 - period m * (s : ℝ),
        (1/4) * Real.cos (2 * Real.pi * (4 * (t : ℝ) - 2)),
        (1/4) * Real.sin (2 * Real.pi * (4 * (t : ℝ) - 2))]
      let W := SphereChart.euclideanCoordinates (-w)
      (Γ (phaseCircle s,phaseCircle t) : Ec) = ‖W‖⁻¹ • W) :
    (fun x => F (polarPoint m x)) =ᶠ[𝓝 root] actualPolarGerm (period m) := by
  filter_upwards [all_actual_meridian_clocks_are_in_the_same_germ m] with x hx
  obtain ⟨h0,h2,h20,ha0,ha1,hb0,hb1,hsmall⟩ := hx
  let a : unitInterval := ⟨aClock m x,ha0.le,ha1.le⟩
  let b : unitInterval := ⟨bClock x,by linarith,by linarith⟩
  have ht := hΓ a b hsmall hb0 hb1.le
  have hw : -(![cutClock m 0 - period m * (a : ℝ),
      (1/4) * Real.cos (2 * Real.pi * (4 * (b : ℝ) - 2)),
      (1/4) * Real.sin (2 * Real.pi * (4 * (b : ℝ) - 2))] : Fin 3 → ℝ) = rawShift (period m) x :=
    shifted_clock_raw_vector_is_actual_cap_vector (period m) (cutClock m 0) (x 1) (x 3) (period_pos m).ne'
  change (Γ (phaseCircle a,phaseCircle b) : Ec) =
    ‖SphereChart.euclideanCoordinates (-(![cutClock m 0 - period m * (a : ℝ),
      (1/4) * Real.cos (2 * Real.pi * (4 * (b : ℝ) - 2)),
      (1/4) * Real.sin (2 * Real.pi * (4 * (b : ℝ) - 2))] : Fin 3 → ℝ))‖⁻¹ • _ at ht
  rw [hw] at ht
  change F (x 0 • circlePoint (phaseCircle a),x 2 • circlePoint (phaseCircle b)) =
    actualPolarGerm (period m) x
  rw [hF (x 0) (x 2) h0.le h2.le,min_eq_right h20.le,ht]
  rfl

end KnotHolonomy.ProofExecution20261113.OriginalPositiveMeridianCartesianGerm

namespace KnotHolonomy.ProofExecution20261113.OriginalPositiveMeridianCartesianGerm

open ContinuousLinearMap Filter Set Function Topology ContinuousMap
open KnotHolonomy.Unknotting
open KnotHolonomy.Family.DoubleTwistLayout (period period_pos)
open KnotHolonomy.Family.DoubleTwistComplementCover (cutClock)
open scoped Topology unitInterval
local notation "Polar" => OriginalPositiveMeridianSourcePolarChart.X
local notation "PosRows" => OriginalPositiveMeridianSourcePolarChart.rows
local notation "CapGerm" => OriginalPositiveMeridianExactGerm.capGerm
local notation "CapRows" => OriginalPositiveMeridianExactGerm.rows

private theorem polarPoint_is_exact_product_chart (m : ℕ) (x : V) :
    polarPoint m x = order (L.symm (Polar (cutClock m 0 / period m) (11/16) x)) := by
  rw [exact_ordered_chart_reads_two_cartesian_pairs]
  unfold polarPoint
  rw [normal_phase_is_cartesian,normal_phase_is_cartesian]
  apply Prod.ext <;> apply PiLp.ext <;> intro i <;> fin_cases i <;> rfl

private theorem actual_polar_expression_is_calculus_germ (k : ℝ) (x : V) :
    L (actualPolarGerm k x) = CapGerm k x := by
  have h := actual_cap_norm_is_the_polar_denominator k (x 1) (x 3)
  change ‖(WithLp.toLp 2 (rawShift k x) : Ec)‖ =
    OriginalPositiveMeridianExactGerm.radialDenom k x at h
  ext i
  fin_cases i
  · rfl
  · change 4 * x 2 * ((‖(WithLp.toLp 2 (rawShift k x) : Ec)‖)⁻¹ * (k*x 1)) =
      4 * x 2 * ((k*x 1) / OriginalPositiveMeridianExactGerm.radialDenom k x)
    rw [h,div_eq_mul_inv]
    ring
  · change 4 * x 2 * ((‖(WithLp.toLp 2 (rawShift k x) : Ec)‖)⁻¹ *
      (-(1/4)*Real.sin ((8*Real.pi)*x 3))) =
      -(4*x 2*((1/4)*Real.sin ((8*Real.pi)*x 3) / OriginalPositiveMeridianExactGerm.radialDenom k x))
    rw [h,div_eq_mul_inv]
    ring
  · change -(4 * x 2 * ((‖(WithLp.toLp 2 (rawShift k x) : Ec)‖)⁻¹ *
      ((1/4)*Real.cos ((8*Real.pi)*x 3)))) =
      -(4*x 2*((1/4)*Real.cos ((8*Real.pi)*x 3) / OriginalPositiveMeridianExactGerm.radialDenom k x))
    rw [h,div_eq_mul_inv]
    ring

/-- Transfer the exact original positive meridian germ to the actual ordered
ambient E4 chart. No frame orientation sign needs to be assigned by a
convention: both determinant signs arise from the proved derivatives. -/
private theorem the_same_actual_physical_meridian_cone_has_positive_cartesian_germ
    (m : ℕ) (Γ : C(Circle × Circle,Metric.sphere (0 : Ec) 1))
    (F : C(E2 × E2,E4)) (w : E4)
    (hF : ∀ (a b : ℝ), 0 ≤ a → 0 ≤ b → ∀ z v : Circle,
      F (a • circlePoint z,b • circlePoint v) =
        ambient (4 * (b-a),(4 * min a b) • (Γ (z,v) : Ec)))
    (hΓ : ∀ s t : unitInterval, |period m * (s : ℝ) - cutClock m 0| < 1/2 →
      (1/2 : ℝ) < (t : ℝ) → (t : ℝ) ≤ 3/4 →
      let v : Fin 3 → ℝ := ![cutClock m 0 - period m * (s : ℝ),
        (1/4) * Real.cos (2 * Real.pi * (4 * (t : ℝ) - 2)),
        (1/4) * Real.sin (2 * Real.pi * (4 * (t : ℝ) - 2))]
      let W := SphereChart.euclideanCoordinates (-v)
      (Γ (phaseCircle s,phaseCircle t) : Ec) = ‖W‖⁻¹ • W) :
    let p := polarPoint m root
    ∃ A : E4 ≃L[ℝ] E4,
      HasFDerivAt (fun x : E4 => F (p + order x) - w) (A : E4 →L[ℝ] E4) 0 ∧
      0 < LinearMap.det A.toLinearMap := by
  intro p
  let X := Polar (cutClock m 0 / period m) (11/16)
  let G : V → V := fun y => L (F (order (L.symm y)))
  have hEq : G ∘ X =ᶠ[𝓝 root] CapGerm (period m) := by
    filter_upwards [exact_actual_meridian_cone_agrees_with_shifted_polar_germ m Γ F hF hΓ] with x hx
    change L (F (order (L.symm (X x)))) = _
    rw [← polarPoint_is_exact_product_chart, hx]
    exact actual_polar_expression_is_calculus_germ (period m) x
  obtain ⟨hX,hXd⟩ := OriginalPositiveMeridianSourcePolarChart.both_ordered_positive_disk_radial_phase_charts_are_positive
    (cutClock m 0 / period m) (11/16)
  obtain ⟨hY,hYd⟩ := OriginalPositiveMeridianExactGerm.cap_germ_of_original_shifted_positive_clock_is_positive
    (period m) (period_pos m)
  obtain ⟨A,hA,hAd⟩ := polar_matrix_supplies_continuous_linear_equivalence (PosRows (cutClock m 0 / period m) (11/16)) hXd
  obtain ⟨B,hB,hBd⟩ := polar_matrix_supplies_continuous_linear_equivalence (CapRows (period m)) hYd
  have hX' : HasStrictFDerivAt X (A : V →L[ℝ] V) root := hA.symm ▸ hX
  have hY' : HasFDerivAt (CapGerm (period m)) (B : V →L[ℝ] V) root := hB.symm ▸ hY
  obtain ⟨hr,hdet⟩ :=
    OriginalPositiveMeridianExactGerm.local_exact_positive_polar_germ_has_positive_cartesian_derivative hX' hY' hEq hAd hBd
  let D := A.symm.trans B
  let E := (L.trans D).trans L.symm
  have ht : HasFDerivAt (fun u : E4 => X root + L u) (L : E4 →L[ℝ] V) 0 :=
    (L : E4 →L[ℝ] V).hasFDerivAt.const_add _
  have hs : HasFDerivAt G (D : V →L[ℝ] V) (X root + L (0 : E4)) := by
    simpa only [map_zero,add_zero] using hr
  have hG := hs.comp 0 ht
  have hE : HasFDerivAt (fun u : E4 => L.symm (G (X root + L u)) - w) (E : E4 →L[ℝ] E4) 0 := by
    exact (((L.symm : V →L[ℝ] E4).hasFDerivAt).comp 0 hG).sub_const w
  have heq (u : E4) : L.symm (G (X root + L u)) = F (p + order u) := by
    change L.symm (L (F (order (L.symm (X root + L u))))) = _
    rw [L.symm_apply_apply,map_add,L.symm_apply_apply,map_add]
    rw [← polarPoint_is_exact_product_chart]
  refine ⟨E, hE.congr_of_eventuallyEq ?_, ?_⟩
  · filter_upwards with u
    rw [heq]
  · change 0 < LinearMap.det ((L.symm.toLinearMap.comp D.toLinearMap).comp L.toLinearMap)
    have htransport := LinearMap.det_conj D.toLinearMap L.symm.toLinearEquiv
    exact htransport.symm ▸ hdet

end KnotHolonomy.ProofExecution20261113.OriginalPositiveMeridianCartesianGerm

namespace KnotHolonomy.ProofExecution20261113.OriginalPositiveMeridianSignedCalibration

noncomputable section
open Set Function Topology ContinuousMap
open KnotHolonomy.Unknotting
open KnotHolonomy.Dots.Development.SphereIntegration hiding E4
open DifferentialGeometry.Topology
open KnotHolonomy.ProofExecution20261113.OriginalGaussFillingHasItsActualGlobalIntersectionDegree
open KnotHolonomy.ProofExecution20261113.OriginalOrderedRimHasItsActualSuspensionBoundary
open KnotHolonomy.ProofExecution20261113.OriginalDiskDegreeReadsItsActualTorusBoundary
open KnotHolonomy.ProofExecution20261113.OriginalGaussTargetBoundaryUsesItsFixedOutwardCoordinates
open KnotHolonomy.Handoff20261011.IntegralHurewiczSphereEquator
open scoped Topology unitInterval
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 6000000


open Lean in
local macro "TargetParent(" n:ident ")" : term =>
  pure <| mkIdent <| (((Name.mkSimple "_private").append
    `KnotHolonomy.ProofExecution20261113.OriginalDiskDegreeReadsItsActualTorusBoundary).num 0).append
    ((`KnotHolonomy.ProofExecution20261113.OriginalDiskDegreeReadsItsActualTorusBoundary).append n.getId)
open Lean in
local macro "SourceParent(" n:ident ")" : term =>
  pure <| mkIdent <| (((Name.mkSimple "_private").append
    `KnotHolonomy.ProofExecution20261113.OriginalOrderedRimHasItsActualSuspensionBoundary).num 0).append
    ((`KnotHolonomy.ProofExecution20261113.OriginalOrderedRimHasItsActualSuspensionBoundary).append n.getId)

private abbrev E3 := SphereChart.E3
private abbrev E4 := SphereChart.E4
private abbrev N := SphereChart.northPole
private abbrev Sphere2 := Metric.sphere (0 : E3) 1
private abbrev R3 := OrientedSphereChart.R3
private abbrev W (u : unitInterval) :=
  (4 * min 1 (2 * (1 - (u : ℝ))) * min 1 (2 * (u : ℝ)) : ℝ)

private theorem w_pos {u : unitInterval} (h₀ : 0 < (u : ℝ)) (h₁ : (u : ℝ) < 1) :
    0 < W u :=
  mul_pos (mul_pos (by norm_num) (lt_min (by norm_num) (by linarith)))
    (lt_min (by norm_num) (by linarith))

private abbrev SuspensionRead (Γ : C(ExactTorus,Sphere2)) (S : C(ActualSusp,puncturedE4)) :=
  ∀ q : JoinClock, (S (suspend q) : E4) = TargetParent(joinAxis)
    (4 * (2 * (q.1 : ℝ) - 1), W q.1 • (SphereChart.euclideanCoordinates.symm (Γ q.2 : E3)))

private theorem cap_read (Γ : C(ExactTorus,Sphere2)) (S : C(ActualSusp,puncturedE4))
    (hS : SuspensionRead Γ S) (q : JoinClock) :
    (((TargetParent(unrotate) N).comp S) (suspend q)).val =
      (4 * (2 * (q.1 : ℝ) - 1), W q.1 • (SphereChart.euclideanCoordinates.symm (Γ q.2 : E3))) := by
  change TargetParent(splitAxis) ((poleRotation N).symm (S (suspend q) : E4)) = _
  have hRot : poleRotation N = LinearIsometryEquiv.refl ℝ E4 := by
    change poleRotation SphereChart.northPole = _
    unfold poleRotation
    rw [ite_eq_left rfl]
  rw [hRot,hS q]
  exact TargetParent(splitAxis_joinAxis) _

private theorem normal_nonzero (Γ : C(ExactTorus,Sphere2)) (q : JoinClock)
    (h₀ : 0 < (q.1 : ℝ)) (h₁ : (q.1 : ℝ) < 1) :
    W q.1 • SphereChart.euclideanCoordinates.symm (Γ q.2 : E3) ≠ 0 := by
  have hn : (Γ q.2 : E3) ≠ 0 := by
    have h := mem_sphere_zero_iff_norm.mp (Γ q.2).property
    intro hz
    rw [hz,norm_zero] at h
    exact zero_ne_one h
  exact smul_ne_zero (w_pos h₀ h₁).ne' fun he =>
    hn (SphereChart.euclideanCoordinates.symm.injective (he.trans SphereChart.euclideanCoordinates.symm.map_zero.symm))

private theorem caps_are_original (Γ : C(ExactTorus,Sphere2)) (S : C(ActualSusp,puncturedE4))
    (hS : SuspensionRead Γ S) :
    MapsTo ((TargetParent(unrotate) N).comp S) low (TargetParent(cap) (-1)) ∧
    MapsTo ((TargetParent(unrotate) N).comp S) high (TargetParent(cap) 1) := by
  constructor
  · intro x hx
    obtain ⟨q,rfl⟩ := suspension_cover_coordinates.1 x
    change (q.1 : ℝ) < 1 at hx
    change TargetParent(capRegion) (-1) ((((TargetParent(unrotate) N).comp S) (suspend q)).val)
    rw [cap_read Γ S hS q]
    rcases eq_or_lt_of_le q.1.property.1 with h | h
    · exact Or.inl (by dsimp; rw [← h]; norm_num)
    · exact Or.inr (normal_nonzero Γ q h hx)
  · intro x hx
    obtain ⟨q,rfl⟩ := suspension_cover_coordinates.1 x
    change 0 < (q.1 : ℝ) at hx
    change TargetParent(capRegion) 1 ((((TargetParent(unrotate) N).comp S) (suspend q)).val)
    rw [cap_read Γ S hS q]
    rcases eq_or_lt_of_le q.1.property.2 with h | h
    · exact Or.inl (by dsimp; rw [h]; norm_num)
    · exact Or.inr (normal_nonzero Γ q hx h)

private theorem cap_equator_is_same_Γ (Γ : C(ExactTorus,Sphere2)) (S : C(ActualSusp,puncturedE4))
    (hS : SuspensionRead Γ S) :
    TargetParent(physicalGauss) N S (caps_are_original Γ S hS).1 (caps_are_original Γ S hS).2 = Γ := by
  apply ContinuousMap.ext
  intro z
  apply Subtype.ext
  let q : JoinClock := (halfTime,z)
  have hq : (exactEquator z).val.val = suspend q :=
    Subtype.ext (suspension_cover_coordinates.2 z)
  let T := (intersectionMap (TargetParent(cap) (-1)) (TargetParent(cap) 1)
    ((TargetParent(unrotate) N).comp S) (caps_are_original Γ S hS).1 (caps_are_original Γ S hS).2)
  have hhor : (TargetParent(horizontal) (T (exactEquator z)) : R3) =
      (4 : ℝ) • SphereChart.euclideanCoordinates.symm (Γ z : E3) := by
    change ((((TargetParent(unrotate) N).comp S) ((exactEquator z).val.val)).val).2 = _
    rw [hq,cap_read Γ S hS q]
    change W halfTime • SphereChart.euclideanCoordinates.symm (Γ z : E3) = _
    have hW : W halfTime = (4 : ℝ) := by
      change (4 * min 1 (2 * (1 - (1/2 : ℝ))) * min 1 (2 * (1/2 : ℝ))) = 4
      norm_num
    rw [hW]
  change (TargetParent(normHorizontal) (TargetParent(horizontal) (T (exactEquator z))) : E3) = _
  have hCoord : SphereChart.euclideanCoordinates
      (SphereChart.euclideanCoordinates.symm (Γ z : E3)) = (Γ z : E3) :=
    SphereChart.euclideanCoordinates.apply_symm_apply _
  rw [TargetParent(normHorizontal_value),hhor,map_smul,hCoord,norm_smul,
    mem_sphere_zero_iff_norm.mp (Γ z).property,Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 4),mul_one,
    smul_smul,inv_mul_cancel₀ (by norm_num : (4 : ℝ) ≠ 0),one_smul]

/-- Natural transfer of the *same* cap class in the original ordered cover.
The integer conclusion is obtained from the actual recursive target class;
it is not inferred from either map's primitivity. -/
private theorem exact_positive_suspension_degree_calibrates_the_ordered_torus
    (Γ : C(ExactTorus,Sphere2)) (S : C(ActualSusp,puncturedE4))
    (pin : C(ProductDiskRim,ActualSusp)) (hS : SuspensionRead Γ S)
    (hF : integralSingularHomologyMap 3 (S.comp pin) orderedProductRimClass =
      integralRelativeConnecting 3 puncturedE4 targetGenerator) :
    sphere2EquatorCoordinatesZ (integralSingularHomologyMap 2 Γ
        (lowerFirstTorusBoundary (integralSingularHomologyMap 3 pin orderedProductRimClass))) =
      fixedOutwardTargetCoordinates targetGenerator := by
  let τ := lowerFirstTorusBoundary (integralSingularHomologyMap 3 pin orderedProductRimClass)
  let : ContractibleSpace (TargetParent(cap) (-1)) := TargetParent(cap_contractible) (-1) (by norm_num)
  let : ContractibleSpace (TargetParent(cap) 1) := TargetParent(cap_contractible) 1 (by norm_num)
  have hT := SourceParent(lowerFirstBoundary_reads_actual_factored_class)
    (TargetParent(cap) (-1)) (TargetParent(cap) 1)
    (TargetParent(cap_open) (-1)) (TargetParent(cap_open) 1) TargetParent(cap_cover)
    pin ((TargetParent(unrotate) N).comp S) (caps_are_original Γ S hS).1
      (caps_are_original Γ S hS).2 orderedProductRimClass
  have hT' : TargetParent(capBoundary)
      (integralSingularHomologyMap 3 ((TargetParent(unrotate) N).comp (S.comp pin)) orderedProductRimClass) =
      integralSingularHomologyMap 2
        ((intersectionMap (TargetParent(cap) (-1)) (TargetParent(cap) 1)
          ((TargetParent(unrotate) N).comp S) (caps_are_original Γ S hS).1
            (caps_are_original Γ S hS).2).comp exactEquator) τ := hT
  rw [integralSingularHomologyMap_comp, LinearMap.comp_apply,hF] at hT'
  let eqMap := ((intersectionMap (TargetParent(cap) (-1)) (TargetParent(cap) 1)
    ((TargetParent(unrotate) N).comp S) (caps_are_original Γ S hS).1
      (caps_are_original Γ S hS).2).comp exactEquator)
  let proj := TargetParent(normHorizontal).comp TargetParent(horizontal)
  have hg : signedGaussBoundary N (integralRelativeConnecting 3 puncturedE4 targetGenerator) =
      integralSingularHomologyMap 2
        (TargetParent(physicalGauss) N S (caps_are_original Γ S hS).1
          (caps_are_original Γ S hS).2) τ := by
    calc
      _ = integralSingularHomologyMap 2 proj (TargetParent(capBoundary)
          (integralSingularHomologyMap 3 (TargetParent(unrotate) N)
            (integralRelativeConnecting 3 puncturedE4 targetGenerator))) := rfl
      _ = integralSingularHomologyMap 2 proj (integralSingularHomologyMap 2 eqMap τ) :=
        congrArg (integralSingularHomologyMap 2 proj) hT'
      _ = _ := (LinearMap.congr_fun (integralSingularHomologyMap_comp 2 eqMap proj) τ).symm
  rw [cap_equator_is_same_Γ Γ S hS] at hg
  have hTarget := (signed_actual_target_boundary_has_fixed_outward_coordinates N targetGenerator).1
  rw [← hg,hTarget,map_zsmul,sphere2EquatorCoordinatesZ_generator,Int.zsmul_eq_mul,mul_one]



open KnotHolonomy.Dots.SharedGeometry (circlePoint)
open KnotHolonomy.Family.KnotBoundaryTorus (circleCoordinates_injective)

private theorem exact_suspension_read_descends_through_original_pin
    (Γ : C(ExactTorus,Sphere2)) (J : C(JoinClock,ProductDiskRim))
    (pin : C(ProductDiskRim,ActualSusp)) (hJ : IsQuotientMap J) (hPin : IsQuotientMap pin)
    (hClock : ∀ q, pin (J q) = suspend q) (R : C(ProductDiskRim,puncturedE4))
    (hR : ∀ q : JoinClock, (R (J q) : E4) = TargetParent(joinAxis)
      (4 * (2 * (q.1 : ℝ) - 1), W q.1 • SphereChart.euclideanCoordinates.symm (Γ q.2 : E3))) :
    ∃ S : C(ActualSusp,puncturedE4), S.comp pin = R ∧ SuspensionRead Γ S := by
  classical
  have hsame (q r : JoinClock) (he : suspend q = suspend r) : R (J q) = R (J r) := by
    have hu : q.1 = r.1 := congrArg (fun x : ActualSusp => x.val.1) he
    have hcopy (hu0 : 0 < (q.1 : ℝ)) (hu1 : (q.1 : ℝ) < 1) : q.2 = r.2 := by
      have hc1 := congrArg (fun x : ActualSusp => x.val.2.1) he
      have hc2 := congrArg (fun x : ActualSusp => x.val.2.2) he
      change pinch q.1 • circlePoint q.2.1 = pinch r.1 • circlePoint r.2.1 at hc1
      change pinch q.1 • circlePoint q.2.2 = pinch r.1 • circlePoint r.2.2 at hc2
      rw [← hu] at hc1 hc2
      have hp : pinch q.1 ≠ 0 := (mul_pos hu0 (sub_pos.mpr hu1)).ne'
      exact Prod.ext (circleCoordinates_injective (smul_right_injective _ hp hc1))
        (circleCoordinates_injective (smul_right_injective _ hp hc2))
    apply Subtype.ext
    rw [hR,hR,← hu]
    rcases eq_or_lt_of_le q.1.property.1 with h0 | h0
    · have hw : W q.1 = 0 := by unfold W; rw [← h0]; norm_num
      rw [hw,zero_smul,zero_smul]
    · rcases eq_or_lt_of_le q.1.property.2 with h1 | h1
      · have hw : W q.1 = 0 := by unfold W; rw [h1]; norm_num
        rw [hw,zero_smul,zero_smul]
      · rw [hcopy h0 h1]
  have hFiber (x y : ProductDiskRim) (hxy : pin x = pin y) : R x = R y := by
    obtain ⟨q,rfl⟩ := hJ.surjective x
    obtain ⟨r,rfl⟩ := hJ.surjective y
    rw [hClock,hClock] at hxy
    exact hsame q r hxy
  let lift : ActualSusp → puncturedE4 := fun z => R (Classical.choose (hPin.surjective z))
  have hl (x : ProductDiskRim) : lift (pin x) = R x :=
    hFiber _ _ (Classical.choose_spec (hPin.surjective (pin x)))
  have hCont : Continuous lift := by
    apply hPin.continuous_iff.mpr
    convert R.continuous using 1
    funext q
    exact hl q
  let S : C(ActualSusp,puncturedE4) := ⟨lift,hCont⟩
  have hS : S.comp pin = R := ContinuousMap.ext hl
  refine ⟨S,hS,?_⟩
  intro q
  rw [← hClock]
  exact (congrArg Subtype.val (hl (J q))).trans (hR q)


open KnotHolonomy.ProofExecution20261113.OriginalPositiveMeridianCalibratesItsOrderedRim

open DifferentialGeometry.Topology
open KnotHolonomy.ProofExecution20261113.OriginalGaussFillingHasItsActualGlobalIntersectionDegree
open scoped Topology unitInterval
open Set Function Filter Topology ContinuousMap

private def actualClamp : C(ProductDiskSpace,ProductDiskSpace) :=
  ⟨fun x => (max 1 ‖x‖)⁻¹ • x, ((continuous_const.max continuous_norm).inv₀
    (fun _ => ne_of_gt (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) (le_max_left _ _)))).smul continuous_id⟩

private theorem actualClamp_inside (x : ProductDiskSpace) (hx : ‖x‖ ≤ 1) :
    actualClamp x = x := by
  change (max 1 ‖x‖)⁻¹ • x = x
  rw [max_eq_left hx,inv_one,one_smul]

private theorem actualClamp_outside (x : ProductDiskSpace) (hx : 1 ≤ ‖x‖) :
    ‖actualClamp x‖ = 1 := by
  change ‖(max 1 ‖x‖)⁻¹ • x‖ = _
  rw [max_eq_right hx,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
    inv_mul_cancel₀ (lt_of_lt_of_le zero_lt_one hx).ne']

private theorem away_from_rim_at_distinguished_value
    (F : C(ProductDiskSpace,E4)) (w : E4) (p : ProductDiskSpace)
    (hp : ‖p‖ < 1) (hF : ∀ x, F x = w ↔ x = p) :
    ∀ x, (F.comp actualClamp) x = w ↔ x = p := by
  intro x
  constructor
  · intro h
    have h' := (hF (actualClamp x)).mp h
    by_cases hx : ‖x‖ ≤ 1
    · simpa only [actualClamp_inside x hx] using h'
    · have hv := actualClamp_outside x (le_of_not_ge hx)
      rw [h'] at hv
      exact False.elim (hp.ne hv)
  · intro hxp
    subst x
    exact (hF _).mpr (actualClamp_inside p hp.le)

/-- Restrict the same calibrated positive-germ cone to the physical product
boundary. The clamp is exactly the B4406 exterior-to-rim clamp and is the
identity near the interior preimage. The result uses the original
orderedProductRimClass, not a basis chosen after taking the boundary. -/
private theorem actual_positive_germ_yields_original_rim_class
    (F : C(ProductDiskSpace,E4)) (w : E4) (p : ProductDiskSpace)
    (hp : ‖p‖ < 1) (hF : ∀ x, F x = w ↔ x = p)
    (hAvo : ∀ (u : unitInterval) (x : ProductDiskRim), F x ≠ (u : ℝ) • w)
    (A : E4 ≃L[ℝ] E4)
    (hA : HasFDerivAt (fun x : E4 => F (p + OriginalPositiveMeridianCartesianGerm.order x) - w) (A : E4 →L[ℝ] E4) 0)
    (hdet : 0 < LinearMap.det A.toLinearMap) :
    ∃ R : C(ProductDiskRim,puncturedE4),
      (∀ x : ProductDiskRim, (R x : E4) = F x) ∧
      integralSingularHomologyMap 3 R orderedProductRimClass =
        integralRelativeConnecting 3 puncturedE4 targetGenerator := by
  let G := F.comp actualClamp
  have hz (x : ProductDiskRim) : F x ≠ 0 := by
    simpa using hAvo 0 x
  let R : C(ProductDiskRim,puncturedE4) := ⟨fun x => ⟨F x,hz x⟩,
    (F.continuous.comp continuous_subtype_val).subtype_mk hz⟩
  have hf (x : ProductDiskExterior) :
      (R (outerRim x) : E4) = G x := rfl
  have hAvoid (u : unitInterval) (x : ProductDiskExterior) : G x ≠ (u : ℝ) • w := by
    rw [← hf]
    exact hAvo u (outerRim x)
  have hMaps : MapsTo G ProductDiskExterior puncturedE4 := by
    intro x hx
    simpa using hAvoid 0 ⟨x,hx⟩
  have hIn : p ∈ Metric.closedBall (0 : ProductDiskSpace) 1 :=
    Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact hp.le)
  have he : (fun x : E4 => G (p + OriginalPositiveMeridianCartesianGerm.order x) - w) =ᶠ[𝓝 0]
      (fun x : E4 => F (p + OriginalPositiveMeridianCartesianGerm.order x) - w) := by
    have hc : Continuous (fun x : E4 => ‖p + OriginalPositiveMeridianCartesianGerm.order x‖) :=
      (continuous_const.add OriginalPositiveMeridianCartesianGerm.order.continuous).norm
    have hb : {x : E4 | ‖p + OriginalPositiveMeridianCartesianGerm.order x‖ < 1} ∈ 𝓝 0 :=
      (isOpen_lt hc continuous_const).mem_nhds (by simpa using hp)
    filter_upwards [hb] with x hx
    change F (actualClamp (p + OriginalPositiveMeridianCartesianGerm.order x)) - w = F (p + OriginalPositiveMeridianCartesianGerm.order x) - w
    rw [actualClamp_inside _ hx.le]
  have hDeg : integralRelativeHomologyMap 4 G hMaps orderedProductClass = targetGenerator :=
    original_positive_meridian_calibrates_its_exact_ordered_product_rim.1 G w p hIn
      (away_from_rim_at_distinguished_value F w p hp hF) hAvoid A
      (hA.congr_of_eventuallyEq he) hdet hMaps
  have hrim : R.comp outerRim = singularPairRestriction G hMaps := by
    apply ContinuousMap.ext
    intro x
    exact Subtype.ext (hf x)
  refine ⟨R,fun _ => rfl,?_⟩
  unfold orderedProductRimClass
  rw [← LinearMap.comp_apply,← integralSingularHomologyMap_comp,hrim]
  calc
    _ = integralRelativeConnecting 3 puncturedE4
        (integralRelativeHomologyMap 4 G hMaps orderedProductClass) :=
      LinearMap.congr_fun (integralRelativeConnecting_natural 3 G hMaps) _
    _ = _ := by rw [hDeg]



open Set Function Topology ContinuousMap DifferentialGeometry.Topology
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting KnotHolonomy.Geometry
open KnotHolonomy.Family.KnotExteriorPeripheralLoops (complementMeridian)
open KnotHolonomy.Family.DoubleTwistCutMeridians (positiveRepresentative)
open KnotHolonomy.Family.DoubleTwistLayout (period)
open KnotHolonomy.Family.DoubleTwistComplementCover (cutClock)
open KnotHolonomy.Handoff20261011.TargetLinkingGaussMap
open KnotHolonomy.Handoff20261011.IntegralTorusGaussCycle
open KnotHolonomy.Handoff20261011.IntegralHurewiczSphereEquator
open KnotHolonomy.ProofExecution20261113.OriginalOutgoingGaussCoordinateDescendsToItsActualBasedGroup
open KnotHolonomy.ProofExecution20261113.OriginalGaussFillingHasItsActualGlobalIntersectionDegree
open scoped Topology unitInterval
set_option maxHeartbeats 16000000

private abbrev Ec := SphereChart.E3
private abbrev sig : ℤ := SignType.sign (LinearMap.det
  OrientedSphereChart.euclideanCoordinateCorrection.toContinuousLinearEquiv.toLinearMap)
private def literalAxis (q : ℝ × Ec) : E4 :=
  WithLp.toLp 2 ![q.1,q.2 0,q.2 1,-q.2 2]

private theorem literalAxis_eq_actual_joinAxis (a : ℝ) (x : E3) :
    literalAxis (a,x) =
      TargetParent(joinAxis) (a,SphereChart.euclideanCoordinates.symm x) := by
  apply TargetParent(splitAxis_injective)
  rw [TargetParent(splitAxis_joinAxis)]
  change (a, ![x 0,x 1,-(-x 2)]) = (a,SphereChart.euclideanCoordinates.symm x)
  apply Prod.ext
  · rfl
  · funext i
    fin_cases i
    · rfl
    · rfl
    · exact neg_neg _

private theorem actual_meridian_has_exact_positive_product_rim_degree (m : ℕ) :
    let H := AddCircle.homeomorphCircle (T := 1) one_ne_zero
    let C := H.prodCongr H
    let c : C(Torus,ExactTorus) := ⟨C,C.continuous⟩
    ∃ (Γ : C(ExactTorus,Sphere2)) (R : C(ProductDiskRim,puncturedE4)),
      ((actualComplementGaussCharacter m) (complementMeridian (positiveRepresentative m))).toAdd =
        -sig * sphere2EquatorCoordinatesZ (integralSingularHomologyMap 2 Γ
          (integralSingularHomologyMap 2 c torus2ClassZ)) ∧
      (∀ (J : C(unitInterval × ExactTorus,ProductDiskRim)),
        (∀ q, (J q : ProductDiskSpace) =
          ((min 1 (2 * (1 - (q.1 : ℝ)))) • circlePoint q.2.1,
            (min 1 (2 * (q.1 : ℝ))) • circlePoint q.2.2)) →
        ∀ q, (R (J q) : E4) =
          literalAxis (4 * (2 * (q.1 : ℝ) - 1),
            (4 * min 1 (2 * (1 - (q.1 : ℝ))) * min 1 (2 * (q.1 : ℝ))) • (Γ q.2 : Ec))) ∧
      integralSingularHomologyMap 3 R orderedProductRimClass =
        integralRelativeConnecting 3 puncturedE4 targetGenerator := by
  intro H C c₀
  let r : Torus := ((((cutClock m 0 / period m : ℝ)) : LoopCircle),
    (((11/16 : ℝ)) : LoopCircle))
  let q₀ := C r
  obtain ⟨Γ,F,hTrig,hCharacter,hPolar,hJRead,hFib,_hExterior⟩ :=
    original_positive_meridian_calibrates_its_exact_ordered_product_rim.2 m
  let w := literalAxis (-1,(Γ q₀ : Ec))
  let p₀ : ProductDiskSpace := ((1/2 : ℝ) • circlePoint q₀.1,(1/4 : ℝ) • circlePoint q₀.2)
  have hzero (z : ProductDiskSpace) : F z = w ↔ z = p₀ := by
    simpa only [one_smul,w,p₀,q₀,r,C,H,literalAxis] using hFib 1 zero_le_one z
  have hnp₀ : ‖p₀‖ < 1 := by
    rw [show ‖p₀‖ = (1/2 : ℝ) by norm_num [p₀,Prod.norm_def,norm_smul,Real.norm_eq_abs]]
    norm_num
  have hRimAvoid (u : unitInterval) (z : ProductDiskRim) : F z ≠ (u : ℝ) • w := by
    intro he
    have hz := (hFib (u : ℝ) u.property.1 z.val).mp he
    have hn : ‖z.val‖ ≤ (1/2 : ℝ) := by
      rw [hz,Prod.norm_def,norm_smul,norm_smul,circlePoint_norm,circlePoint_norm,
        Real.norm_of_nonneg (by linarith [u.property.1] : 0 ≤ (u : ℝ)/2),
        Real.norm_of_nonneg (by linarith [u.property.1] : 0 ≤ (u : ℝ)/4),mul_one,mul_one]
      exact max_le (by linarith [u.property.2]) (by linarith [u.property.2])
    rw [show ‖z.val‖ = 1 from z.property] at hn
    norm_num at hn
  obtain ⟨A,hA,hApos⟩ :=
    OriginalPositiveMeridianCartesianGerm.the_same_actual_physical_meridian_cone_has_positive_cartesian_germ
      m Γ F w hPolar hTrig
  have hpp : OriginalPositiveMeridianCartesianGerm.polarPoint m
      OriginalPositiveMeridianCartesianGerm.root = p₀ := by
    simp [OriginalPositiveMeridianCartesianGerm.polarPoint, OriginalPositiveMeridianCartesianGerm.root,
      OriginalPositiveMeridianCartesianGerm.phaseCircle, OriginalPositiveMeridianCartesianGerm.aClock,
      OriginalPositiveMeridianCartesianGerm.bClock, p₀,q₀,r,C,H]
  rw [hpp] at hA
  obtain ⟨R,hR,hRClass⟩ := actual_positive_germ_yields_original_rim_class
    F w p₀ hnp₀ hzero hRimAvoid A hA hApos
  exact ⟨Γ,R,hCharacter,fun J hJ q => (hR (J q)).trans (hJRead J hJ q),hRClass⟩



noncomputable section
open Set Function Topology ContinuousMap DifferentialGeometry.Topology
open KnotHolonomy.Family KnotHolonomy.Unknotting KnotHolonomy.Geometry
open KnotHolonomy.Handoff20261011.CanonicalCollarMeridian
open KnotHolonomy.Family.DoubleTwistPresentationComparison
open KnotHolonomy.ProofExecution20261021
open KnotHolonomy.Handoff20261011.ActualTargetBirthInputs
open DoubleTwistCanonicalPeripheral DoubleTwistCutMeridians KnotFramingCorrection
open KnotHolonomy.ProofExecution20261113.OriginalPoleGaussIntegralReadsActualPhase
open KnotHolonomy.ProofExecution20261113.OriginalPoleGaussIntegralReadsPeripheralClass
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Unknotting.KnotType (Representative S3)
open KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Family.KnotExteriorPeripheralLoops
open KnotHolonomy.Family.DoubleTwistLayout (period)
open KnotHolonomy.Family.DoubleTwistComplementCover (cutClock)
open KnotHolonomy.Family.DoubleTwistCutMeridians (positiveRepresentative)
open KnotHolonomy.Topology.CircleFundamentalGroup (positiveClass)
open KnotHolonomy.Handoff20261011
open TargetLinkingGaussMap IntegralTorusGaussCycle
open IntegralHurewiczSphereEquator
open KnotHolonomy.ProofExecution20261113.OriginalReferenceRealPreferredLongitudePeriod
open KnotHolonomy.ProofExecution20261113.OriginalOutgoingGaussCoordinateDescendsToItsActualBasedGroup
open KnotHolonomy.ProofExecution20261113.OriginalDiskNorthGaussReadsItsActualMeridianCharacter
open KnotHolonomy.ProofExecution20261113.OriginalPositiveMeridianCalibratesItsOrderedRim
open KnotHolonomy.ProofExecution20261113.OriginalPhysicalGaussMapHasItsExactIntegerDegree
open KnotHolonomy.ProofExecution20261113.OriginalOrderedRimHasItsActualSuspensionBoundary
open KnotHolonomy.ProofExecution20261113.OriginalGaussFillingHasItsActualGlobalIntersectionDegree (targetGenerator)
open KnotHolonomy.ProofExecution20261113.OriginalGaussTargetBoundaryUsesItsFixedOutwardCoordinates
open scoped Topology unitInterval
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 16000000


private theorem same_J_pin_inherits_original_quotient
    (J J₀ : C(JoinClock,ProductDiskRim)) (pin pin₀ : C(ProductDiskRim,ActualSusp))
    (hJ₀ : IsQuotientMap J₀) (hp₀ : IsQuotientMap pin₀)
    (hJ : ∀ q, (J q : ProductDiskSpace) = (J₀ q : ProductDiskSpace))
    (hP : ∀ q, pin (J q) = suspend q)
    (hP₀ : ∀ q, pin₀ (J₀ q) = suspend q) :
    IsQuotientMap J ∧ IsQuotientMap pin := by
  have eJ : J = J₀ := ContinuousMap.ext (fun q => Subtype.ext (hJ q))
  subst J
  have eP : pin = pin₀ := by
    apply ContinuousMap.ext
    intro z
    obtain ⟨q,rfl⟩ := hJ₀.surjective z
    exact (hP q).trans (hP₀ q).symm
  subst pin
  exact ⟨hJ₀,hp₀⟩

private theorem exact_ratio_fixes_actual_signed_slope (mu sig a n omega j : ℤ)
    (hu : mu.natAbs = 1) (hmu : mu = -sig * (a*omega))
    (he : mu*j = -sig * (a*(n*omega))) :
    j = n := by
  have hn : mu ≠ 0 := by
    intro h
    rw [h] at hu
    exact Nat.zero_ne_one hu
  apply mul_left_cancel₀ hn
  rw [he,hmu]
  ring

/-- The unmodified physical disk push-off and original signed double-count,
with the original K-first positive meridian used to remove the unit ambiguity.
No assertion about strong limits, κ₀, or the separate analytic S class. -/
theorem the_same_oriented_disk_reads_the_signed_slope_on_its_actual_push_off :
  ∀ (m : ℕ) (hm : 2 ≤ m) (x : ParameterInterval m) (_hx : x ∈ spectralParameters m)
    (ν ell : ℕ) (_hν : 0 < (ν : ℝ)) (_hνx : (ν : ℝ) * x.val = (ell : ℝ)),
    let K := OrientedDoubleTwistEmbedding.actualRepresentative m
    ∀ d : ImmersedDisk K,
      let b : Complement K := KnotExterior.exteriorInclusion K (KnotExterior.boundaryPoint K)
      let n : ℤ := 2 * ((positiveDoublePointCount d : ℤ) - (negativeDoublePointCount d : ℤ))
      ∃ (p : C(Circle,Circle)) (j : ℤ) (η g : ℝ) (G : ℝ → E2 → E4),
        0 < η ∧ η ≤ r0 m hm ∧ g ≠ 0 ∧ G 0 = d.map ∧
        correctionInteger m + j = n ∧
        ∀ t : ℝ, 0 < t → t < η →
          ∃ (P : C(Circle,Complement K)) (wP : Path b (P 1))
            (J : C(JoinClock,ProductDiskRim)) (pin : C(ProductDiskRim,ActualSusp))
            (Γnorth : C(ExactTorus,Sphere2)),
            (∀ z, (P z : S3) = tubeMap K (z,t • circlePoint (p z))) ∧
            (∀ z, G t (circlePoint z) = ((P z : S3) : E4)) ∧
            (∀ z, (P z : S3) ≠ SphereChart.northPole) ∧
            (FundamentalGroup.fundamentalGroupMulEquivOfPath wP).symm (FundamentalGroup.map P 1 positiveClass) = correctedComplementLongitude K (-j) ∧
            orderedPoleGaussIntegral K (b : S3) (fun z => (P z : S3)) = g * (n : ℝ) ∧
            IsQuotientMap J ∧ IsQuotientMap pin ∧
            (∀ q : JoinClock, (J q : ProductDiskSpace) =
              ((min 1 (2 * (1 - (q.1 : ℝ)))) • circlePoint q.2.1,
                (min 1 (2 * (q.1 : ℝ))) • circlePoint q.2.2)) ∧
            (∀ q : JoinClock, pin (J q) = suspend q) ∧
            (∀ q : ExactTorus, (Γnorth q : E3) =
              ‖SphereChart.euclideanCoordinates
                (rotatedChartInverse SphereChart.northPole (K q.1) -
                  rotatedChartInverse SphereChart.northPole (P q.2 : S3))‖⁻¹ •
              SphereChart.euclideanCoordinates
                (rotatedChartInverse SphereChart.northPole (K q.1) -
                  rotatedChartInverse SphereChart.northPole (P q.2 : S3))) ∧
            sphere2EquatorCoordinatesZ (integralSingularHomologyMap 2 Γnorth
              (lowerFirstTorusBoundary (integralSingularHomologyMap 3 pin orderedProductRimClass))) =
                n * fixedOutwardTargetCoordinates targetGenerator := by
  intro m hm x hx ν ell hν hνx K d b n
  obtain ⟨p,j,η,g,G,hη,hηR,hg,hG0,_hsig,hmu,hEvery⟩ :=
    the_same_disk_north_degree_reads_its_original_peripheral_character m hm x hx ν ell hν hνx d
  obtain ⟨ε,_p₀,hε,_hεR,hOther⟩ :=
    the_same_physical_gauss_map_multiplies_on_the_primitive_torus_basis m hm x hx ν ell hν hνx d
  let H := AddCircle.homeomorphCircle (T := 1) one_ne_zero
  let C := H.prodCongr H
  let c : C(Torus,ExactTorus) := ⟨C,C.continuous⟩
  let mu := ((actualComplementGaussCharacter m) (complementMeridian K)).toAdd
  obtain ⟨Γ,R,hCharacter,hRRead,hRClass⟩ := actual_meridian_has_exact_positive_product_rim_degree m
  have htAll :
      ∀ t : ℝ, 0 < t → t < min η ε →
        ∃ (P : C(Circle,Complement K)) (wP : Path b (P 1))
          (J : C(JoinClock,ProductDiskRim)) (pin : C(ProductDiskRim,ActualSusp))
          (Γnorth : C(ExactTorus,Sphere2)),
          (∀ z, (P z : S3) = tubeMap K (z,t • circlePoint (p z))) ∧
          (∀ z, G t (circlePoint z) = ((P z : S3) : E4)) ∧
          (∀ z, (P z : S3) ≠ SphereChart.northPole) ∧
          (FundamentalGroup.fundamentalGroupMulEquivOfPath wP).symm (FundamentalGroup.map P 1 positiveClass) = correctedComplementLongitude K (-j) ∧
          orderedPoleGaussIntegral K (b : S3) (fun z => (P z : S3)) = g * ((correctionInteger m + j : ℤ) : ℝ) ∧
          IsQuotientMap J ∧ IsQuotientMap pin ∧
          (∀ q : JoinClock, (J q : ProductDiskSpace) =
            ((min 1 (2 * (1 - (q.1 : ℝ)))) • circlePoint q.2.1,
              (min 1 (2 * (q.1 : ℝ))) • circlePoint q.2.2)) ∧
          (∀ q : JoinClock, pin (J q) = suspend q) ∧
          (∀ q : ExactTorus, (Γnorth q : E3) =
            ‖SphereChart.euclideanCoordinates
              (rotatedChartInverse SphereChart.northPole (K q.1) -
                rotatedChartInverse SphereChart.northPole (P q.2 : S3))‖⁻¹ •
            SphereChart.euclideanCoordinates
              (rotatedChartInverse SphereChart.northPole (K q.1) -
                rotatedChartInverse SphereChart.northPole (P q.2 : S3))) ∧
          sphere2EquatorCoordinatesZ (integralSingularHomologyMap 2 Γnorth
            (lowerFirstTorusBoundary (integralSingularHomologyMap 3 pin orderedProductRimClass))) =
              n * fixedOutwardTargetCoordinates targetGenerator ∧ correctionInteger m + j = n := by
    intro t ht htt
    obtain ⟨P,wP,J,pin,Γnorth,hP,hG,hNorth,hLong,hGauss,hJ,hPin,hΓ,e,_he,_ha,_hω,hBasis,hDisk,_hRead,hSigned,_⟩ :=
      hEvery t ht (lt_of_lt_of_le htt (min_le_left _ _))
    obtain ⟨_P₀,J₀,pin₀,_Γ₀,_hP₀,hJ₀,hPin₀,hJRead₀,hClock₀,_hGauss₀,_⟩ :=
      hOther t ht (lt_of_lt_of_le htt (min_le_right _ _))
    obtain ⟨hJQ,hPinQ⟩ := same_J_pin_inherits_original_quotient J J₀ pin pin₀ hJ₀ hPin₀
      (fun q => (hJ q).trans (hJRead₀ q).symm) hPin hClock₀
    have hrForm (q : JoinClock) : (R (J q) : E4) = TargetParent(joinAxis)
        (4 * (2 * (q.1 : ℝ) - 1), W q.1 • SphereChart.euclideanCoordinates.symm (Γ q.2 : E3)) := by
      rw [hRRead J hJ q]
      change literalAxis (4 * (2 * (q.1 : ℝ) - 1), W q.1 • (Γ q.2 : E3)) = _
      rw [literalAxis_eq_actual_joinAxis,map_smul]
    obtain ⟨S,hS,Rread⟩ := exact_suspension_read_descends_through_original_pin Γ J pin hJQ hPinQ hPin R hrForm
    have homega := exact_positive_suspension_degree_calibrates_the_ordered_torus Γ S pin Rread
      (by rw [hS]; exact hRClass)
    let a := e.symm (integralSingularHomologyMap 2 c torus2ClassZ)
    let ω := fixedOutwardTargetCoordinates targetGenerator
    have hCal : mu = -sig * (a*ω) := by
      change ((actualComplementGaussCharacter m) (complementMeridian (positiveRepresentative m))).toAdd = _
      rw [hCharacter,hBasis,map_zsmul,map_zsmul,Int.zsmul_eq_mul,homega]
    have hh := exact_ratio_fixes_actual_signed_slope mu sig a n ω (correctionInteger m + j) hmu hCal hSigned
    exact ⟨P,wP,J,pin,Γnorth,hP,hG,hNorth,hLong,hGauss,hJQ,hPinQ,hJ,hPin,hΓ,hDisk,hh⟩
  have hmin := lt_min hη hε
  let t₀ := min η ε / 2
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hSlope⟩ :=
    htAll t₀ (by dsimp [t₀]; linarith) (by dsimp [t₀]; linarith)
  refine ⟨p,j,min η ε,g,G,hmin,(min_le_left _ _).trans hηR,hg,hG0,hSlope,?_⟩
  intro t ht htt
  obtain ⟨P,wP,J,pin,Γnorth,hP,hG,hNorth,hLong,hGauss,hJQ,hPinQ,hJ,hPin,hΓ,hDisk,hSlope'⟩ :=
    htAll t ht htt
  rw [hSlope'] at hGauss
  exact ⟨P,wP,J,pin,Γnorth,hP,hG,hNorth,hLong,hGauss,hJQ,hPinQ,hJ,hPin,hΓ,hDisk⟩


end
end

end KnotHolonomy.ProofExecution20261113.OriginalPositiveMeridianSignedCalibration
