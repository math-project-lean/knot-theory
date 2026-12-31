import KnotHolonomy.ProofExecution20261021.Task0304NativeSeamPhysicalPlaneChart
import KnotHolonomy.ProofExecution20261021.Task0304NativeCircleChartClockFactor
import KnotHolonomy.Geometry.SurfaceLocalGeometry
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Congr
import Mathlib.LinearAlgebra.Determinant
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

noncomputable section
open Set Filter Function
open scoped Manifold ContDiff Topology
open KnotHolonomy.Geometry.SurfaceLocalGeometry
set_option autoImplicit false
universe u

namespace KnotHolonomy.ProofExecution20261021.Task0304CircleFamilyCoherence

open Task0304NativeSeamPlaneDifferential
open Task0304NativeCircleChartClockFactor

/-- The actual angle reflection used by the controlled charts; time is unchanged. -/
def familyReflection (a : ℝ) (x : Plane) : Plane :=
  (a * x 0) • normalVector + x 1 • tangentVector

/-- The actual native product inverse, with the original circle and open time subtype. -/
def familyNativeParameter (T : TopologicalSpace.Opens ℝ)
    (p : Circle × ↥T) (x : Plane) : Circle × ↥T :=
  (extChartAt ((𝓡 1).prod (𝓘(ℝ))) p).symm (seam_plane_to_native_model x)

private theorem reflection_zero (a : ℝ) (x : Plane) : familyReflection a x 0 = a * x 0 := by
  simp [familyReflection]

private theorem reflection_one (a : ℝ) (x : Plane) : familyReflection a x 1 = x 1 := by
  simp [familyReflection]

private theorem native_coordinates (T : TopologicalSpace.Opens ℝ)
    (p : Circle × ↥T) (x : Plane)
    (hx : seam_plane_to_native_model x ∈ (extChartAt ((𝓡 1).prod (𝓘(ℝ))) p).target) :
    ((extChartAt (𝓡 1) p.1) (familyNativeParameter T p x).1,
      (familyNativeParameter T p x).2.val) = seam_plane_to_native_model x := by
  have hh := (extChartAt ((𝓡 1).prod (𝓘(ℝ))) p).right_inv hx
  rw [extChartAt_prod] at hh
  exact hh

private theorem forward_clock_differential
    (g : ℝ → ℝ) (theta a r : ℝ) (hg : deriv g theta ≠ 0) :
    let D : Plane → Plane := fun x =>
      (a * g (theta + x 0)) • normalVector + (r + x 1) • tangentVector
    let L : Plane →L[ℝ] Plane :=
      ((a • (deriv g theta • PiLp.proj 2 (fun _ : Fin 2 => ℝ) 0)).smulRight normalVector) +
        (PiLp.proj 2 (fun _ : Fin 2 => ℝ) 1).smulRight tangentVector
    HasFDerivAt D L 0 ∧ LinearMap.det L.toLinearMap = a * deriv g theta := by
  dsimp only
  let P0 : Plane →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 => ℝ) 0
  let P1 : Plane →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 => ℝ) 1
  have haff : HasFDerivAt (fun x : Plane => theta + x 0) P0 0 := by
    exact P0.hasFDerivAt.const_add theta
  have hg' : HasDerivAt g (deriv g theta) ((fun x : Plane => theta + x 0) 0) := by
    simpa using (differentiableAt_of_deriv_ne_zero hg).hasDerivAt
  have hf := (hg'.comp_hasFDerivAt (0 : Plane) haff).const_smul a
  have ht : HasFDerivAt (fun x : Plane => r + x 1) P1 0 := by
    exact P1.hasFDerivAt.const_add r
  refine ⟨?_, ?_⟩
  · exact ((hf.smul_const normalVector).add (ht.smul_const tangentVector)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ => rfl)
  · rw [det_eq_coordinate_formula]
    simp

/-- Two actual controlled charts of ONE injective circle-times-time family are
positively compatible.  Common c is retained; phases and arc sizes may differ.
The proof compares forward clocks and never solves for an angular inverse. -/
theorem actual_same_circle_family_ordered_transition_positive
    (T : TopologicalSpace.Opens ℝ) (K : Set (EuclideanSpace ℝ (Fin 4)))
    [ChartedSpace Plane (ULift.{u} ↥K)]
    [IsManifold (𝓡 2) ∞ (ULift.{u} ↥K)]
    (J : Circle × ↥T → EuclideanSpace ℝ (Fin 4)) (hJ : Injective J)
    (hmem : ∀ p : Circle × ↥T, J p ∈ K)
    (base : Fin 2 → Circle × ↥T) (delta phase : Fin 2 → ℝ)
    (hdelta : ∀ i, 0 < delta i) (hphase : ∀ i, phase i = 1 ∨ phase i = -1)
    (c : ℝ) (hc : c = 1 ∨ c = -1)
    (hclock : ∀ i theta, |theta| < delta i →
      (base i).1 * Circle.exp theta ∈ (extChartAt (𝓡 1) (base i).1).source ∧
        0 < phase i * deriv (nativeCircleChartClock (base i).1) theta)
    (raw chi : Fin 2 → OpenPartialHomeomorph (ULift.{u} ↥K) Plane)
    (hrawtarget : ∀ i, (raw i).target = seam_plane_to_native_model ⁻¹'
      (extChartAt ((𝓡 1).prod (𝓘(ℝ))) (base i)).target)
    (hrawinv : ∀ i x, x ∈ (raw i).target →
      ((raw i).symm x).down.val = J (familyNativeParameter T (base i) x))
    (hsource : ∀ i, (chi i).source = (raw i).source ∩
      (fun p : Circle × ↥T => (ULift.up (⟨J p, hmem p⟩ : ↥K) : ULift.{u} ↥K)) ''
        (((fun theta : ℝ => (base i).1 * Circle.exp theta) '' Ioo (-delta i) (delta i)) ×ˢ univ))
    (htarget : ∀ i x, x ∈ (chi i).target → familyReflection (c * phase i) x ∈ (raw i).target)
    (hinverse : ∀ i x, x ∈ (chi i).target →
      (chi i).symm x = (raw i).symm (familyReflection (c * phase i) x))
    (hmaximal : ∀ i, chi i ∈ IsManifold.maximalAtlas (𝓡 2) ∞ (ULift.{u} ↥K)) :
    ∀ q : ULift.{u} ↥K, q ∈ (chi 0).source → q ∈ (chi 1).source →
      0 < LinearMap.det
        (fderiv ℝ (fun x : Plane => chi 1 ((chi 0).symm x)) (chi 0 q)).toLinearMap := by
  intro q hq0 hq1
  have hq : ∀ i : Fin 2, q ∈ (chi i).source := by
    intro i
    fin_cases i <;> assumption
  let liftJ : Circle × ↥T → ULift.{u} ↥K := fun p => ULift.up ⟨J p, hmem p⟩
  have hrepresent : ∀ i : Fin 2, ∃ theta : ℝ, |theta| < delta i ∧
      ∃ s : ↥T, liftJ ((base i).1 * Circle.exp theta, s) = q := by
    intro i
    have hqi := hq i
    rw [hsource i] at hqi
    rcases hqi.2 with ⟨p, hp, heq⟩
    rcases hp.1 with ⟨theta, htheta, hz⟩
    refine ⟨theta, abs_lt.mpr htheta, p.2, ?_⟩
    simpa only [hz] using heq
  choose theta htheta s hphysical using hrepresent
  let p : Circle × ↥T := ((base 0).1 * Circle.exp (theta 0), s 0)
  have hphysicalp : liftJ p = q := hphysical 0
  have hsame : ∀ i, ((base i).1 * Circle.exp (theta i), s i) = p := by
    intro i
    apply hJ
    exact congrArg (fun z : ULift.{u} ↥K => z.down.val)
      ((hphysical i).trans hphysicalp.symm)
  have hcircle : ∀ i, (base i).1 * Circle.exp (theta i) = p.1 :=
    fun i => congrArg Prod.fst (hsame i)
  have hc2 : c * c = 1 := by rcases hc with rfl | rfl <;> norm_num
  have ha2 : ∀ i, (c * phase i) * (c * phase i) = 1 := by
    intro i
    have hp2 : phase i * phase i = 1 := by rcases hphase i with h | h <;> rw [h] <;> norm_num
    calc
      (c * phase i) * (c * phase i) = (c * c) * (phase i * phase i) := by ring
      _ = 1 := by rw [hc2, hp2]; norm_num
  let D : Fin 2 → Plane → Plane := fun i x =>
    ((c * phase i) * nativeCircleChartClock (base i).1 (theta i + x 0)) • normalVector +
      (p.2.val + x 1) • tangentVector
  let L : Fin 2 → Plane →L[ℝ] Plane := fun i =>
    (((c * phase i) •
      (deriv (nativeCircleChartClock (base i).1) (theta i) •
        PiLp.proj 2 (fun _ : Fin 2 => ℝ) 0)).smulRight normalVector) +
      (PiLp.proj 2 (fun _ : Fin 2 => ℝ) 1).smulRight tangentVector
  have hD : ∀ i, HasFDerivAt (D i) (L i) 0 ∧
      LinearMap.det (L i).toLinearMap =
        (c * phase i) * deriv (nativeCircleChartClock (base i).1) (theta i) := by
    intro i
    have hn : deriv (nativeCircleChartClock (base i).1) (theta i) ≠ 0 := by
      intro hh
      have hh' := (hclock i (theta i) (htheta i)).2
      simp only [hh, mul_zero, lt_self_iff_false] at hh'
    exact forward_clock_differential _ _ _ _ hn
  have hDzero : ∀ i, D i 0 = chi i q := by
    intro i
    let x := chi i q
    have hx : x ∈ (chi i).target := (chi i).map_source (hq i)
    have hrx : familyReflection (c * phase i) x ∈ (raw i).target := htarget i x hx
    have hnative : familyNativeParameter T (base i) (familyReflection (c * phase i) x) = p := by
      apply hJ
      calc
        J (familyNativeParameter T (base i) (familyReflection (c * phase i) x)) =
            ((raw i).symm (familyReflection (c * phase i) x)).down.val := (hrawinv i _ hrx).symm
        _ = q.down.val := congrArg (fun z : ULift.{u} ↥K => z.down.val)
          ((hinverse i x hx).symm.trans ((chi i).left_inv (hq i)))
        _ = J p := (congrArg (fun z : ULift.{u} ↥K => z.down.val) hphysicalp).symm
    have hcoord := native_coordinates T (base i) (familyReflection (c * phase i) x)
      (by simpa only [hrawtarget, mem_preimage] using hrx)
    rw [hnative] at hcoord
    have h0 : nativeCircleChartClock (base i).1 (theta i) = (c * phase i) * x 0 := by
      have hh := congrArg (fun v : EuclideanSpace ℝ (Fin 1) × ℝ => v.1 0) hcoord
      change ((extChartAt (𝓡 1) (base i).1) p.1) 0 =
        familyReflection (c * phase i) x 0 at hh
      rw [reflection_zero] at hh
      simpa only [nativeCircleChartClock, hcircle i] using hh
    have h1 : p.2.val = x 1 := by
      have hh := congrArg Prod.snd hcoord
      change p.2.val = familyReflection (c * phase i) x 1 at hh
      simpa only [reflection_one] using hh
    ext k
    fin_cases k
    · change D i (0 : Plane) 0 = x 0
      simp only [D, PiLp.zero_apply, add_zero, PiLp.add_apply, PiLp.smul_apply,
        normalVector_apply_zero, tangentVector_apply_zero, smul_eq_mul, mul_one, mul_zero]
      rw [h0]
      rw [← mul_assoc, ha2 i, one_mul]
    · change D i (0 : Plane) 1 = x 1
      simp [D, h1]
  have htargets : ∀ i, ∀ᶠ x in 𝓝 (0 : Plane), D i x ∈ (chi i).target := by
    intro i
    exact (hD i).1.continuousAt.eventually ((chi i).open_target.mem_nhds
      (by rw [hDzero i]; exact (chi i).map_source (hq i)))
  have harcs : ∀ i, ∀ᶠ x in 𝓝 (0 : Plane), |theta i + x 0| < delta i := by
    intro i
    have hf : ContinuousAt (fun x : Plane => theta i + x 0) 0 :=
      continuous_const.continuousAt.add
        ((PiLp.proj 2 (fun _ : Fin 2 => ℝ) 0 : Plane →L[ℝ] ℝ).continuous.continuousAt)
    have hi : theta i ∈ Ioo (-delta i) (delta i) := abs_lt.mp (htheta i)
    have hi' : (fun x : Plane => theta i + x 0) (0 : Plane) ∈
        Ioo (-delta i) (delta i) := by simpa using hi
    exact (hf.eventually (isOpen_Ioo.mem_nhds hi')).mono (fun _ hx => abs_lt.mpr hx)
  have hinvD : ∀ i x, D i x ∈ (chi i).target → |theta i + x 0| < delta i →
      D 0 x ∈ (chi 0).target → |theta 0 + x 0| < delta 0 →
      ((chi i).symm (D i x)).down.val =
        J (familyNativeParameter T (base 0) (familyReflection (c * phase 0) (D 0 x))) := by
    intro i x htx harc htx0 harc0
    let N : Fin 2 → Circle × ↥T := fun j =>
      familyNativeParameter T (base j) (familyReflection (c * phase j) (D j x))
    have hNcircle : ∀ j, |theta j + x 0| < delta j → (N j).1 = p.1 * Circle.exp (x 0) := by
      intro j hj
      change ((extChartAt ((𝓡 1).prod (𝓘(ℝ))) (base j)).symm
        (seam_plane_to_native_model (familyReflection (c * phase j) (D j x)))).1 = _
      rw [extChartAt_prod]
      change (extChartAt (𝓡 1) (base j).1).symm
        (seam_plane_to_native_model (familyReflection (c * phase j) (D j x))).1 = _
      have hcirc : (seam_plane_to_native_model
          (familyReflection (c * phase j) (D j x))).1 =
          (extChartAt (𝓡 1) (base j).1) ((base j).1 * Circle.exp (theta j + x 0)) := by
        ext k
        have hk : k = 0 := Subsingleton.elim k 0
        subst k
        change familyReflection (c * phase j) (D j x) 0 = _
        rw [reflection_zero]
        simp only [D, PiLp.add_apply, PiLp.smul_apply, normalVector_apply_zero,
          tangentVector_apply_zero, smul_eq_mul, mul_one, mul_zero, add_zero]
        change (c * phase j) * ((c * phase j) *
          nativeCircleChartClock (base j).1 (theta j + x 0)) = _
        rw [← mul_assoc, ha2 j, one_mul]
        rfl
      rw [hcirc, (extChartAt (𝓡 1) (base j).1).left_inv (hclock j _ hj).1]
      rw [Circle.exp_add, ← mul_assoc, hcircle j]
    have hNtime : ∀ j, D j x ∈ (chi j).target → (N j).2.val = p.2.val + x 1 := by
      intro j hj
      have hh := native_coordinates T (base j)
        (familyReflection (c * phase j) (D j x))
        (by simpa only [hrawtarget, mem_preimage] using htarget j _ hj)
      have hs := congrArg Prod.snd hh
      change (N j).2.val = familyReflection (c * phase j) (D j x) 1 at hs
      simpa [reflection_one, D] using hs
    have hcommon : N i = N 0 := by
      apply Prod.ext
      · exact (hNcircle i harc).trans (hNcircle 0 harc0).symm
      · apply Subtype.ext
        exact (hNtime i htx).trans (hNtime 0 htx0).symm
    rw [hinverse i (D i x) htx, hrawinv i _ (htarget i (D i x) htx)]
    exact congrArg J hcommon
  let Tr : Plane → Plane := fun x => chi 1 ((chi 0).symm x)
  have hevent : ∀ᶠ x in 𝓝 (0 : Plane),
      Tr (D 0 x) = D 1 x := by
    filter_upwards [htargets 0, htargets 1, harcs 0, harcs 1] with x ht0 ht1 ha0 ha1
    have hphys : ((chi 0).symm (D 0 x)).down.val = ((chi 1).symm (D 1 x)).down.val :=
      (hinvD 0 x ht0 ha0 ht0 ha0).trans (hinvD 1 x ht1 ha1 ht0 ha0).symm
    have hs : (chi 0).symm (D 0 x) = (chi 1).symm (D 1 x) := by
      apply ULift.ext
      exact Subtype.ext hphys
    dsimp only [Tr]
    rw [hs, (chi 1).right_inv ht1]
  have hT : DifferentiableAt ℝ Tr (D 0 0) := by
    have h1 := contMDiffAt_of_mem_maximalAtlas (hmaximal 1) (hq 1)
    have h0 := contMDiffAt_symm_of_mem_maximalAtlas (hmaximal 0)
      ((chi 0).map_source (hq 0))
    have h1' : ContMDiffAt (𝓡 2) (𝓡 2) ∞ (chi 1) ((chi 0).symm (chi 0 q)) := by
      simpa only [(chi 0).left_inv (hq 0)] using h1
    have hh : ContMDiffAt (𝓡 2) (𝓡 2) ∞ Tr (chi 0 q) := by
      exact h1'.comp (chi 0 q) h0
    rw [hDzero 0]
    exact hh.contDiffAt.differentiableAt (by simp)
  have hchain := hT.hasFDerivAt.comp (0 : Plane) (hD 0).1
  have hevent' : (Tr ∘ D 0) =ᶠ[𝓝 (0 : Plane)] D 1 := hevent
  have heq := hevent'.fderiv_eq (𝕜 := ℝ)
  rw [hchain.fderiv, (hD 1).1.fderiv] at heq
  have hdet : LinearMap.det (fderiv ℝ Tr (D 0 0)).toLinearMap *
      LinearMap.det (L 0).toLinearMap = LinearMap.det (L 1).toLinearMap := by
    simpa only [ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp] using
      congrArg (fun A : Plane →L[ℝ] Plane => LinearMap.det A.toLinearMap) heq
  have hsign : ∀ i, 0 < c * LinearMap.det (L i).toLinearMap := by
    intro i
    rw [(hD i).2]
    have hh := (hclock i (theta i) (htheta i)).2
    have he : c * ((c * phase i) * deriv (nativeCircleChartClock (base i).1) (theta i)) =
        phase i * deriv (nativeCircleChartClock (base i).1) (theta i) := by
      calc
        _ = (c * c) * (phase i * deriv (nativeCircleChartClock (base i).1) (theta i)) := by ring
        _ = _ := by rw [hc2, one_mul]
    simpa only [he] using hh
  have hprod : 0 < LinearMap.det (fderiv ℝ Tr (D 0 0)).toLinearMap *
      (c * LinearMap.det (L 0).toLinearMap) := by
    have he : LinearMap.det (fderiv ℝ Tr (D 0 0)).toLinearMap *
        (c * LinearMap.det (L 0).toLinearMap) = c * LinearMap.det (L 1).toLinearMap := by
      calc
        _ = c * (LinearMap.det (fderiv ℝ Tr (D 0 0)).toLinearMap *
          LinearMap.det (L 0).toLinearMap) := by ring
        _ = _ := by rw [hdet]
    rw [he]
    exact hsign 1
  have htpos := (mul_pos_iff_of_pos_right (hsign 0)).mp hprod
  simpa only [Tr, hDzero 0] using htpos

end KnotHolonomy.ProofExecution20261021.Task0304CircleFamilyCoherence
