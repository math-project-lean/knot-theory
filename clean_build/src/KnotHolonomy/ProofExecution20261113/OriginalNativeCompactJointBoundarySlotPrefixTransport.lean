import KnotHolonomy.ProofExecution20261113.OriginalBoundaryJointClassHasItsActualSummedCommonArcSeam
import KnotHolonomy.ProofExecution20261113.OriginalSmoothMatrixTransportHasItsActualParametricTimePath

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

open Set Filter Function Matrix MeasureTheory
open scoped Topology Manifold ContDiff Matrix Matrix.Norms.Elementwise unitInterval BigOperators
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.BoundaryTransport KnotHolonomy.Dots.Development.FlatCorrespondence
open KnotHolonomy.Dots.Development.HolonomyPerturbation
open KnotHolonomy.FullContracts20261013.FloerPerturbations
open KnotHolonomy.ProofExecution20261113.OriginalBoundaryInteriorSignedTraceAtomHasItsActualSmoothPhysicalGradient
open KnotHolonomy.ProofExecution20261113.OriginalSmoothMatrixTransportHasItsActualParametricTimePath

attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
attribute [local instance] LieRing.ofAssociativeRing

open private actualInteriorSliceCoefficient_continuous
  from KnotHolonomy.ProofExecution20261113.OriginalBoundaryInteriorTraceExactGeometricSupportB2885

namespace KnotHolonomy.ProofExecution20261113.OriginalNativeCompactJointBoundarySlotPrefixTransport

local notation "D3" => ℝ × ℂ

/-- Restriction of the actual initial-value problem, with the differential of the
time change included in the coefficient. -/
def nativeInitialSegmentCoefficient (B : MatrixTimePath) (t : ℝ) : MatrixTimePath :=
  ⟨fun s => t • matrixTimeExtend B (t * (s : ℝ)),
    by
      let u : I → ℝ := fun s => t * (s : ℝ)
      have hu : Continuous u :=
        (continuous_const : Continuous (fun _ : I => t)).mul continuous_subtype_val
      have hv : Continuous (fun s : I => matrixTimeExtend B (u s)) :=
        (matrixTimeExtend B).continuous.comp hu
      exact (continuous_const : Continuous (fun _ : I => t)).smul hv⟩

theorem nativeInitialSegmentCoefficient_mem (B : MatrixTimePath)
    (hB : ∀ s, B s ∈ su2) (t : ℝ) : ∀ s, nativeInitialSegmentCoefficient B t s ∈ su2 := by
  intro s
  change (t • matrixTimeExtend B (t * (s : ℝ))) ∈ su2
  exact su2.smul_mem t (hB (projIcc 0 1 zero_le_one (t * (s : ℝ))))

/-- The rescaled endpoint is the same unshifted original transport, not the
endpoint of an independently conjugated full-period loop. -/
theorem actual_unitary_transport_reads_its_true_initial_segment_endpoint :
  ∀ (B : MatrixTimePath) (hB : ∀ s, B s ∈ su2) (t : ℝ), t ∈ Icc (0 : ℝ) 1 →
    (nonflatMatrixHolonomy (nativeInitialSegmentCoefficient B t)
      (nativeInitialSegmentCoefficient_mem B hB t) : Matrix2) =
      nonflatMatrixTransport B hB t := by
  intro B hB t ht
  let C := nativeInitialSegmentCoefficient B t
  let hC := nativeInitialSegmentCoefficient_mem B hB t
  let U := nonflatMatrixTransport B hB
  let V : ℝ → Matrix2 := fun s => U (t * s)
  have hMaps : MapsTo (fun s : ℝ => t * s) (Icc (0 : ℝ) 1) (Icc (0 : ℝ) 1) := by
    intro s hs
    exact ⟨mul_nonneg ht.1 hs.1,
      (mul_le_mul_of_nonneg_left hs.2 ht.1).trans (by simpa only [mul_one] using ht.2)⟩
  have hInit : V 0 = 1 := by
    simpa only [V,U,mul_zero] using nonflatMatrixTransport_initial B hB
  have hEq (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      HasDerivWithinAt V (-(matrixTimeExtend C s * V s)) (Icc (0 : ℝ) 1) s := by
    have hLin : HasDerivWithinAt (fun u : ℝ => t * u) t (Icc (0 : ℝ) 1) s := by
      simpa only [mul_one,id_eq] using ((hasDerivAt_id s).const_mul t).hasDerivWithinAt
    have hV : HasDerivWithinAt V (t • -(matrixTimeExtend B (t*s) * U (t*s)))
        (Icc (0 : ℝ) 1) s :=
      (nonflatMatrixTransport_hasDerivWithinAt B hB (hMaps hs)).scomp s hLin hMaps
    have hVal : matrixTimeExtend C s = t • matrixTimeExtend B (t*s) := by
      let sI : I := ⟨s,hs⟩
      change matrixTimeExtend C (sI : ℝ) = _
      rw [matrixTimeExtend_coe] <;> rfl
    change HasDerivWithinAt V (-(matrixTimeExtend C s * U (t*s))) (Icc (0 : ℝ) 1) s
    rw [hVal, smul_mul_assoc]
    simpa only [smul_neg] using hV
  have hRead : V 1 = nonflatMatrixTransport C hC 1 :=
    nonflatMatrixTransport_unique C hC V hInit hEq (by norm_num)
  change nonflatMatrixTransport C hC 1 = U t
  simpa only [V,mul_one] using hRead.symm

/-- Parameter coefficient with no clamping on the ambient smooth extension.
The closed unit time interval enters only in its continuous-map carrier. -/
def nativePhysicalSlotPrefixPath {K : Representative} (q : IntrinsicTori K 1)
    (A : SmoothConnection K) (x : D3) : MatrixTimePath :=
  if hz : ‖x.2‖ ≤ 1 then
    ⟨fun s => x.1 • actualInteriorCurveCoefficient q A (x.1 * (s : ℝ), x.2),
      by
        let u : I → ℝ := fun s => x.1 * (s : ℝ)
        have hu : Continuous u :=
          (continuous_const : Continuous (fun _ : I => x.1)).mul continuous_subtype_val
        have hv : Continuous (fun s : I => actualInteriorCurveCoefficient q A (u s, x.2)) :=
          (actualInteriorSliceCoefficient_continuous q A x.2 hz).comp hu
        exact (continuous_const : Continuous (fun _ : I => x.1)).smul hv⟩
  else 0

theorem nativePhysicalSlotPrefixPath_mem {K : Representative} (q : IntrinsicTori K 1)
    (A : SmoothConnection K) (x : D3) (s : I) : nativePhysicalSlotPrefixPath q A x s ∈ su2 := by
  by_cases hz : ‖x.2‖ ≤ 1
  · rw [nativePhysicalSlotPrefixPath, dif_pos hz]
    change (x.1 • actualInteriorCurveCoefficient q A (x.1 * (s : ℝ),x.2)) ∈ su2
    exact su2.smul_mem _ (A.2.1 _ _)
  · rw [nativePhysicalSlotPrefixPath, dif_neg hz, ContinuousMap.zero_apply]
    exact su2.zero_mem

def nativePhysicalSlotPrefixEndpoint {K : Representative} (q : IntrinsicTori K 1)
    (A : SmoothConnection K) (x : D3) : Matrix2 :=
  (nonflatMatrixHolonomy (nativePhysicalSlotPrefixPath q A x)
    (nativePhysicalSlotPrefixPath_mem q A x) : Matrix2)

def nativePhysicalSlotInitialPath {K : Representative} (q : IntrinsicTori K 1)
    (A : SmoothConnection K) (z : ℂ) (hz : ‖z‖ ≤ 1) : MatrixTimePath :=
  actualShiftedNativeMatrixPath (fun t => actualInteriorCurveCoefficient q A (t,z))
    (actualInteriorSliceCoefficient_continuous q A z hz) 0

theorem nativePhysicalSlotInitialPath_mem {K : Representative} (q : IntrinsicTori K 1)
    (A : SmoothConnection K) (z : ℂ) (hz : ‖z‖ ≤ 1) (s : I) :
    nativePhysicalSlotInitialPath q A z hz s ∈ su2 :=
  actualShiftedNativeMatrixPath_mem _ _ (fun _ => A.2.1 _ _) 0 s

/-- Spatial variation of each anchored initial segment of the original torus
slot, and its exact identification with the unshifted chronological path. -/
theorem the_original_single_slot_has_its_actual_spatial_prefix_endpoint :
  ∀ {K : Representative} (q : IntrinsicTori K 1) (A : SmoothConnection K),
    ContDiffOn ℝ ∞ (nativePhysicalSlotPrefixEndpoint q A)
      ((Set.univ : Set ℝ) ×ˢ Metric.ball (0 : ℂ) 1) ∧
    ∀ (z : ℂ) (hz : ‖z‖ ≤ 1) (t : ℝ), t ∈ Icc (0 : ℝ) 1 →
      nativePhysicalSlotPrefixEndpoint q A (t,z) =
        nonflatMatrixTransport (nativePhysicalSlotInitialPath q A z hz)
          (nativePhysicalSlotInitialPath_mem q A z hz) t := by
  intro K q A
  let S : Set D3 := (Set.univ : Set ℝ) ×ˢ Metric.ball (0 : ℂ) 1
  let W : Set (D3 × ℝ) := {y | y.1.2 ∈ Metric.ball (0 : ℂ) 1}
  let X : D3 × ℝ → D3 := fun y => (y.1.1 * y.2,y.1.2)
  let f : D3 × ℝ → Matrix2 := fun y => y.1.1 • actualInteriorCurveCoefficient q A (X y)
  have hs : IsOpen S := isOpen_univ.prod Metric.isOpen_ball
  have hw : IsOpen W := Metric.isOpen_ball.preimage (continuous_snd.comp continuous_fst)
  have hX : ContDiff ℝ ∞ X :=
    ((contDiff_fst.comp contDiff_fst).mul contDiff_snd).prodMk (contDiff_snd.comp contDiff_fst)
  have hf : ContDiffOn ℝ ∞ f W :=
    (contDiff_fst.comp contDiff_fst).contDiffOn.smul
      ((actualPhysicalJointCoefficient_contDiffOn q A).comp hX.contDiffOn
        (fun y hy => ⟨mem_univ _,hy⟩))
  have hp : ContDiffOn ℝ ∞ (nativePhysicalSlotPrefixPath q A) S := by
    apply the_actual_compact_time_family_has_its_same_smooth_parameter D3 Matrix2 S W f
      (nativePhysicalSlotPrefixPath q A) hs hw (fun _ h => h.1.2) hf
    intro x hx s
    have hz : ‖x.2‖ ≤ 1 :=
      (by simpa only [Metric.mem_ball,dist_zero_right] using hx.2 : ‖x.2‖ < 1).le
    rw [nativePhysicalSlotPrefixPath, dif_pos hz]
    rfl
  constructor
  · intro x hx
    exact (nonflatMatrixHolonomy_contDiffAt (nativePhysicalSlotPrefixPath q A)
      (nativePhysicalSlotPrefixPath_mem q A) (hp.contDiffAt (hs.mem_nhds hx))).contDiffWithinAt
  · intro z hz t ht
    let B := nativePhysicalSlotInitialPath q A z hz
    let hB := nativePhysicalSlotInitialPath_mem q A z hz
    have hEq : nativePhysicalSlotPrefixPath q A (t,z) = nativeInitialSegmentCoefficient B t := by
      apply ContinuousMap.ext
      intro s
      have hs : t * (s : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨mul_nonneg ht.1 s.property.1,
        (mul_le_mul_of_nonneg_left s.property.2 ht.1).trans (by simpa only [mul_one] using ht.2)⟩
      let sI : I := ⟨t * (s : ℝ),hs⟩
      rw [nativePhysicalSlotPrefixPath, dif_pos hz]
      change t • actualInteriorCurveCoefficient q A (t*(s:ℝ),z) =
        t • matrixTimeExtend B (sI : ℝ)
      rw [matrixTimeExtend_coe]
      change t • actualInteriorCurveCoefficient q A (t*(s:ℝ),z) =
        t • actualInteriorCurveCoefficient q A (0 + (t*(s:ℝ)),z)
      rw [zero_add]
    let S0 := {C : MatrixTimePath // ∀ s, C s ∈ su2}
    have hE : (⟨nativePhysicalSlotPrefixPath q A (t,z),nativePhysicalSlotPrefixPath_mem q A (t,z)⟩ : S0) =
        ⟨nativeInitialSegmentCoefficient B t,nativeInitialSegmentCoefficient_mem B hB t⟩ :=
      Subtype.ext hEq
    have hA := congrArg (fun C : S0 => (nonflatMatrixHolonomy C.val C.property : Matrix2)) hE
    exact hA.trans (actual_unitary_transport_reads_its_true_initial_segment_endpoint B hB t ht)

theorem b2908ExactOriginalUnitaryPrefix :
  ∀ (B : MatrixTimePath) (hB : ∀ s, B s ∈ su2) (t : ℝ), t ∈ Icc (0 : ℝ) 1 →
    (nonflatMatrixHolonomy (nativeInitialSegmentCoefficient B t)
      (nativeInitialSegmentCoefficient_mem B hB t) : Matrix2) =
      nonflatMatrixTransport B hB t :=
  actual_unitary_transport_reads_its_true_initial_segment_endpoint

theorem b2908ExactOriginalPhysicalSlot :
  ∀ {K : Representative} (q : IntrinsicTori K 1) (A : SmoothConnection K),
    ContDiffOn ℝ ∞ (nativePhysicalSlotPrefixEndpoint q A)
      ((Set.univ : Set ℝ) ×ˢ Metric.ball (0 : ℂ) 1) ∧
    ∀ (z : ℂ) (hz : ‖z‖ ≤ 1) (t : ℝ), t ∈ Icc (0 : ℝ) 1 →
      nativePhysicalSlotPrefixEndpoint q A (t,z) =
        nonflatMatrixTransport (nativePhysicalSlotInitialPath q A z hz)
          (nativePhysicalSlotInitialPath_mem q A z hz) t :=
  the_original_single_slot_has_its_actual_spatial_prefix_endpoint

#print axioms actual_unitary_transport_reads_its_true_initial_segment_endpoint
#print axioms the_original_single_slot_has_its_actual_spatial_prefix_endpoint
#print axioms b2908ExactOriginalUnitaryPrefix
#print axioms b2908ExactOriginalPhysicalSlot

end KnotHolonomy.ProofExecution20261113.OriginalNativeCompactJointBoundarySlotPrefixTransport

namespace KnotHolonomy.ProofExecution20261113.OriginalNativeCompactJointBoundaryClock

/-- The support of the genuine seam lies strictly in its common native arc.
The remaining one weight is smooth on the real line and strictly inside the
old parameter interval, so individual slot pushes never cross the seam. -/
theorem original_unit_time_has_an_actual_smooth_sum_and_interior_partition :
  ∀ (δ : ℝ), 0 < δ → δ ≤ 1 / 4 →
    ∃ (seam interior : ℝ → ℝ),
      ContDiff ℝ ∞ seam ∧ ContDiff ℝ ∞ interior ∧
      tsupport seam ⊆ Ioo (-δ) δ ∧
      tsupport interior ⊆ Icc (δ / 4) (1 - δ / 4) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, interior t + seam t + seam (t - 1) = 1) := by
  intro δ hδ hSmall
  let step : ℝ → ℝ := fun t => Real.smoothTransition ((t - δ / 4) / (δ / 4))
  let ζ : ℝ → ℝ := fun t => (1 - step t) * (1 - step (-t))
  let χ : ℝ → ℝ := fun t => step t * step (1-t)
  have hD : 0 < δ / 4 := by positivity
  have h0 (t : ℝ) (ht : t ≤ δ / 4) : step t = 0 := by
    exact Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) hD.le)
  have h1 (t : ℝ) (ht : δ / 2 ≤ t) : step t = 1 := by
    apply Real.smoothTransition.one_of_one_le
    apply (le_div_iff₀ hD).mpr
    linarith
  have hStep : ContDiff ℝ ∞ step :=
    Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)
  have hZ : ContDiff ℝ ∞ ζ :=
    (contDiff_const.sub hStep).mul (contDiff_const.sub (hStep.comp contDiff_id.neg))
  have hC : ContDiff ℝ ∞ χ :=
    hStep.mul (hStep.comp (contDiff_const.sub contDiff_id))
  have hzL (t : ℝ) (ht : t ≤ -(δ / 2)) : ζ t = 0 := by
    simp only [ζ,h1 (-t) (by linarith),sub_self,mul_zero]
  have hzR (t : ℝ) (ht : δ / 2 ≤ t) : ζ t = 0 := by
    simp only [ζ,h1 t ht,sub_self,zero_mul]
  have hcL (t : ℝ) (ht : t ≤ δ / 4) : χ t = 0 := by
    simp only [χ,h0 t ht,zero_mul]
  have hcR (t : ℝ) (ht : 1 - δ / 4 ≤ t) : χ t = 0 := by
    simp only [χ,h0 (1-t) (by linarith),mul_zero]
  have hsz : tsupport ζ ⊆ Icc (-(δ / 2)) (δ / 2) := by
    apply closure_minimal _ isClosed_Icc
    intro t ht
    have hh : ζ t ≠ 0 := ht
    exact ⟨le_of_not_gt (fun h => hh (hzL t h.le)),le_of_not_gt (fun h => hh (hzR t h.le))⟩
  have hsc : tsupport χ ⊆ Icc (δ / 4) (1 - δ / 4) := by
    apply closure_minimal _ isClosed_Icc
    intro t ht
    have hh : χ t ≠ 0 := ht
    exact ⟨le_of_not_gt (fun h => hh (hcL t h.le)),le_of_not_gt (fun h => hh (hcR t h.le))⟩
  refine ⟨ζ,χ,hZ,hC,hsz.trans ?_,hsc,?_⟩
  · intro t ht
    exact ⟨by linarith [ht.1],by linarith [ht.2]⟩
  · intro t ht
    have hs0 : step (-t) = 0 := h0 _ (by linarith [ht.1])
    have hs1 : step (t-1) = 0 := h0 _ (by linarith [ht.2])
    have ht' : -(t-1) = 1-t := by ring
    change step t * step (1-t) + (1-step t) * (1-step (-t)) +
      (1-step (t-1)) * (1-step (-(t-1))) = 1
    rw [hs0,hs1,ht']
    by_cases h : δ / 2 ≤ t
    · rw [h1 t h]
      ring
    · rw [h1 (1-t) (by linarith [lt_of_not_ge h])]
      ring

/-- Join only the signed summed row across the original common arc.
The translated time integral carries no additional time or density factor. -/
theorem the_actual_summed_seam_and_interior_integrals_recover_the_original_clock :
  ∀ (δ : ℝ), 0 < δ → δ ≤ 1 / 4 →
    ∀ (ζ χ f : ℝ → ℝ), ContDiff ℝ ∞ ζ → ContDiff ℝ ∞ χ →
      tsupport ζ ⊆ Ioo (-δ) δ → tsupport χ ⊆ Icc (δ / 4) (1 - δ / 4) →
      (∀ t ∈ Icc (0 : ℝ) 1, χ t + ζ t + ζ (t - 1) = 1) →
      (∀ t ∈ Ioo (-δ) δ, f t = f (t + 1)) →
      IntervalIntegrable f volume 0 1 → Integrable (fun t => f t * ζ t) volume →
      (∫ t in (0 : ℝ)..1, f t) = (∫ t, f t * χ t) + ∫ t, f t * ζ t := by
  intro δ hδ hSmall ζ χ f hζ hχ hζSupp hχSupp hPart hSeam hf hzInt
  have hXInt : IntervalIntegrable (fun t => f t * χ t) volume 0 1 :=
    hf.mul_continuousOn hχ.continuous.continuousOn
  have hZEarly : IntervalIntegrable (fun t => f t * ζ t) volume 0 1 :=
    hzInt.intervalIntegrable
  have hZLate : IntervalIntegrable (fun t => f t * ζ (t-1)) volume 0 1 :=
    hf.mul_continuousOn (hζ.continuous.comp (continuous_id.sub continuous_const)).continuousOn
  have hPartI : (∫ t in (0:ℝ)..1, f t) =
       ∫ t in (0:ℝ)..1, (f t * χ t + f t * ζ t) + f t * ζ (t-1) := by
    apply intervalIntegral.integral_congr
    intro t ht
    have h : t ∈ Icc (0:ℝ) 1 := by
      simpa only [uIcc_of_le zero_le_one] using ht
    calc
      f t = f t * (χ t + ζ t + ζ (t-1)) := by rw [hPart t h,mul_one]
      _ = _ := by ring
  have hLate : (∫ t in (-1:ℝ)..0, f t * ζ t) =
       ∫ t in (0:ℝ)..1, f t * ζ (t-1) := by
    calc
      (∫ t in (-1:ℝ)..0, f t * ζ t) = ∫ t in (-1:ℝ)..0, f (t+1) * ζ t := by
        apply intervalIntegral.integral_congr
        intro t _
        by_cases h : t ∈ Ioo (-δ) δ
        · exact congrArg (fun u : ℝ => u * ζ t) (hSeam t h)
        · have hz : ζ t = 0 := image_eq_zero_of_notMem_tsupport (fun ht => h (hζSupp ht))
          simp only [hz,mul_zero]
      _ = ∫ t in (-1:ℝ)..0, (fun w => f w * ζ (w-1)) (t+1) := by
        apply intervalIntegral.integral_congr
        intro t _
        have e : (t+1)-1=t := by ring
        change f (t+1) * ζ t = f (t+1) * ζ ((t+1)-1)
        rw [e]
      _ = ∫ t in (0:ℝ)..1, f t * ζ (t-1) := by
        simpa using (intervalIntegral.integral_comp_add_right (fun w => f w * ζ (w-1))
          (a := (-1:ℝ)) (b := 0) 1)
  have hWholeZ : (∫ t in (-1:ℝ)..1, f t * ζ t) = ∫ t, f t * ζ t := by
    rw [intervalIntegral.integral_of_le (show (-1:ℝ) ≤ 1 by norm_num),←integral_Icc_eq_integral_Ioc]
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro t ht
    have hz : ζ t = 0 := image_eq_zero_of_notMem_tsupport (fun h => by
      have h' := hζSupp h
      exact ht ⟨by linarith [h'.1],by linarith [h'.2]⟩)
    rw [hz,mul_zero]
  have hWholeX : (∫ t in (0:ℝ)..1, f t * χ t) = ∫ t, f t * χ t := by
    rw [intervalIntegral.integral_of_le zero_le_one,←integral_Icc_eq_integral_Ioc]
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro t ht
    have hx : χ t = 0 := image_eq_zero_of_notMem_tsupport (fun h => by
      have h' := hχSupp h
      exact ht ⟨by linarith [h'.1],by linarith [h'.2]⟩)
    rw [hx,mul_zero]
  rw [hPartI,intervalIntegral.integral_add (hXInt.add hZEarly) hZLate,
    intervalIntegral.integral_add hXInt hZEarly,hWholeX,←hLate]
  calc
    _ = (∫ t, f t * χ t) +
        ((∫ t in (-1:ℝ)..0, f t * ζ t) + ∫ t in (0:ℝ)..1, f t * ζ t) := by ring
    _ = _ := by
      rw [intervalIntegral.integral_add_adjacent_intervals hzInt.intervalIntegrable hZEarly,hWholeZ]

theorem b2908ExactOriginalTimeClock :
  ∀ (δ : ℝ), 0 < δ → δ ≤ 1 / 4 →
    ∃ (seam interior : ℝ → ℝ),
      ContDiff ℝ ∞ seam ∧ ContDiff ℝ ∞ interior ∧
      tsupport seam ⊆ Ioo (-δ) δ ∧
      tsupport interior ⊆ Icc (δ / 4) (1 - δ / 4) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, interior t + seam t + seam (t - 1) = 1) :=
  original_unit_time_has_an_actual_smooth_sum_and_interior_partition

theorem b2908ExactOriginalTimeClockOriginalIntegral :
  ∀ (δ : ℝ), 0 < δ → δ ≤ 1 / 4 →
    ∀ (ζ χ f : ℝ → ℝ), ContDiff ℝ ∞ ζ → ContDiff ℝ ∞ χ →
      tsupport ζ ⊆ Ioo (-δ) δ → tsupport χ ⊆ Icc (δ / 4) (1 - δ / 4) →
      (∀ t ∈ Icc (0 : ℝ) 1, χ t + ζ t + ζ (t - 1) = 1) →
      (∀ t ∈ Ioo (-δ) δ, f t = f (t + 1)) →
      IntervalIntegrable f volume 0 1 → Integrable (fun t => f t * ζ t) volume →
      (∫ t in (0 : ℝ)..1, f t) = (∫ t, f t * χ t) + ∫ t, f t * ζ t :=
  the_actual_summed_seam_and_interior_integrals_recover_the_original_clock

#print axioms original_unit_time_has_an_actual_smooth_sum_and_interior_partition
#print axioms the_actual_summed_seam_and_interior_integrals_recover_the_original_clock
#print axioms b2908ExactOriginalTimeClock
#print axioms b2908ExactOriginalTimeClockOriginalIntegral

end KnotHolonomy.ProofExecution20261113.OriginalNativeCompactJointBoundaryClock
open KnotHolonomy.ProofExecution20261113.B2900ActualCommonArcPhysicalGeometry
open KnotHolonomy.ProofExecution20261113.B2900ActualCommonArcTransport
open KnotHolonomy.ProofExecution20261113.B2900ActualCommonArcDoubledMatrixSupport
open KnotHolonomy.ProofExecution20261113.OriginalBoundaryJointClassHasItsActualSummedCommonArcSeam

namespace KnotHolonomy.ProofExecution20261113.OriginalNativeCompactJointBoundarySlotPrefixTransport

local notation "D3" => ℝ × ℂ

def nativeActualOriginalUnshiftedTuple {K : Representative} (G : IntrinsicGenerator K)
    (A : SmoothConnection K) (z : ℂ) : Fin G.arity → Matrix2 :=
  fun i => nativePhysicalSlotPrefixEndpoint (nativeSlot G.tori i) A (1,z)

theorem the_actual_joint_prefix_tuple_at_one_is_its_original_unshifted_tuple :
  ∀ {K : Representative} (G : IntrinsicGenerator K) (A : SmoothConnection K)
    (z : ℂ) (hz : ‖z‖ ≤ 1),
    nativeActualOriginalUnshiftedTuple G A z =
      (fun i => (intrinsicHolonomyTuple G A z hz i : Matrix2)) := by
  intro K G A z hz
  funext i
  have hRead := (the_original_single_slot_has_its_actual_spatial_prefix_endpoint
    (nativeSlot G.tori i) A).2 z hz 1 (by norm_num)
  exact hRead.trans (actual_unshifted_endpoint_is_the_original_intrinsic_tuple G A z hz i)

theorem the_actual_prefix_inside_the_unit_time_is_its_native_signed_slot_transport :
  ∀ {K : Representative} (G : IntrinsicGenerator K) (A : SmoothConnection K)
    (i : Fin G.arity) (z : ℂ) (hz : ‖z‖ ≤ 1)
    (δ t : ℝ), δ ∈ Icc (0 : ℝ) 1 → t ∈ Icc (0 : ℝ) 1 →
    nativePhysicalSlotPrefixEndpoint (nativeSlot G.tori i) A (t,z) =
      nativeSlotSeamTransport G A z hz δ i t := by
  intro K G A i z hz δ t hδ ht
  have hRead := (the_original_single_slot_has_its_actual_spatial_prefix_endpoint
    (nativeSlot G.tori i) A).2 z hz t ht
  exact hRead.trans (actual_shift_back_path (physicalCoefficient G.tori A i z)
    (physicalCoefficient_continuous G.tori A i z hz)
    (physicalCoefficient_mem_su2 G.tori A i z) δ hδ ht).symm

theorem the_actual_joint_unshifted_tuple_is_smooth_in_the_original_interior_disk :
  ∀ {K : Representative} (G : IntrinsicGenerator K) (A : SmoothConnection K),
    ContDiffOn ℝ ∞ (nativeActualOriginalUnshiftedTuple G A) (Metric.ball (0 : ℂ) 1) := by
  intro K G A
  apply contDiffOn_pi.mpr
  intro i
  have hp := (the_original_single_slot_has_its_actual_spatial_prefix_endpoint
    (nativeSlot G.tori i) A).1
  let e : ℂ → D3 := fun z => (1,z)
  have he : ContDiff ℝ ∞ e := contDiff_const.prodMk contDiff_id
  exact hp.comp he.contDiffOn (fun _ h => ⟨mem_univ _,h⟩)

theorem b2908ExactH3ActualAnchoredRead0 :
  ∀ {K : Representative} (G : IntrinsicGenerator K) (A : SmoothConnection K)
    (z : ℂ) (hz : ‖z‖ ≤ 1),
    nativeActualOriginalUnshiftedTuple G A z =
      (fun i => (intrinsicHolonomyTuple G A z hz i : Matrix2)) :=
  the_actual_joint_prefix_tuple_at_one_is_its_original_unshifted_tuple
#print axioms the_actual_joint_prefix_tuple_at_one_is_its_original_unshifted_tuple
#print axioms b2908ExactH3ActualAnchoredRead0

theorem b2908ExactH3ActualAnchoredRead1 :
  ∀ {K : Representative} (G : IntrinsicGenerator K) (A : SmoothConnection K)
    (i : Fin G.arity) (z : ℂ) (hz : ‖z‖ ≤ 1)
    (δ t : ℝ), δ ∈ Icc (0 : ℝ) 1 → t ∈ Icc (0 : ℝ) 1 →
    nativePhysicalSlotPrefixEndpoint (nativeSlot G.tori i) A (t,z) =
      nativeSlotSeamTransport G A z hz δ i t :=
  the_actual_prefix_inside_the_unit_time_is_its_native_signed_slot_transport
#print axioms the_actual_prefix_inside_the_unit_time_is_its_native_signed_slot_transport
#print axioms b2908ExactH3ActualAnchoredRead1

theorem b2908ExactH3ActualAnchoredRead2 :
  ∀ {K : Representative} (G : IntrinsicGenerator K) (A : SmoothConnection K),
    ContDiffOn ℝ ∞ (nativeActualOriginalUnshiftedTuple G A) (Metric.ball (0 : ℂ) 1) :=
  the_actual_joint_unshifted_tuple_is_smooth_in_the_original_interior_disk
#print axioms the_actual_joint_unshifted_tuple_is_smooth_in_the_original_interior_disk
#print axioms b2908ExactH3ActualAnchoredRead2

end KnotHolonomy.ProofExecution20261113.OriginalNativeCompactJointBoundarySlotPrefixTransport


open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Dots.Development.SphereIntegration

namespace KnotHolonomy.ProofExecution20261113.OriginalNativeCompactJointBoundarySlotPrefixTransport

local notation "D3" => ℝ × ℂ
private abbrev nativeJointOriginalSlotInterior : Set D3 :=
  (Set.univ : Set ℝ) ×ˢ Metric.ball (0 : ℂ) 1
local notation "SlotInterior" => nativeJointOriginalSlotInterior

private def nativeJointSingleColumn {r : ℕ} (i : Fin r) :
    Matrix2 →L[ℝ] (Fin r → Matrix2) :=
  ContinuousLinearMap.pi (fun j => if j = i then ContinuousLinearMap.id ℝ Matrix2 else 0)

private theorem nativeJointSingleColumn_apply {r : ℕ} (i : Fin r) (X : Matrix2) :
    nativeJointSingleColumn i X = Pi.single i X := by
  funext j
  by_cases h : j = i
  · subst j
    simp [nativeJointSingleColumn]
  · simp [nativeJointSingleColumn, Pi.single_apply, h, Ne.symm h]

private def nativeJointMatrixRightMul (Y : Matrix2) : Matrix2 →L[ℝ] Matrix2 :=
  ({ toFun := fun X => X * Y
     map_add' := fun X U => add_mul X U Y
     map_smul' := fun a X => smul_mul_assoc a X Y } : Matrix2 →ₗ[ℝ] Matrix2).toContinuousLinearMap

private def nativeJointMatrixConj : Matrix2 →L[ℝ] Matrix2 :=
  ({ toFun := Matrix.conjTranspose
     map_add' := Matrix.conjTranspose_add
     map_smul' := by
       intro a X
       simp only [RingHom.id_apply, Matrix.conjTranspose_smul, star_trivial] } :
       Matrix2 →ₗ[ℝ] Matrix2).toContinuousLinearMap

/-- Differentiate at the actual unshifted whole tuple, and insert the respective
column after the true anchored transport in the original slot. -/
def nativeActualJointSlotScalarDifferential {K : Representative} (G : IntrinsicGenerator K)
    (A : SmoothConnection K) (i : Fin G.arity) (x : D3) : Matrix2 →L[ℝ] ℝ :=
  let H := nativeActualOriginalUnshiftedTuple G A x.2
  let U := nativePhysicalSlotPrefixEndpoint (nativeSlot G.tori i) A x
  ((fderiv ℝ (nativeJointProfile G).scalar H).comp (nativeJointSingleColumn i)).comp
    ((-(matrixLeftMultiplication (H i))).comp
      ((nativeJointMatrixRightMul U).comp (matrixLeftMultiplication Uᴴ)))

theorem nativeActualJointSlotScalarDifferential_apply :
  ∀ {K : Representative} (G : IntrinsicGenerator K)
    (A : SmoothConnection K) (i : Fin G.arity) (x : ℝ × ℂ) (X : Matrix2),
    let H := nativeActualOriginalUnshiftedTuple G A x.2
    let U := nativePhysicalSlotPrefixEndpoint (nativeSlot G.tori i) A x
    nativeActualJointSlotScalarDifferential G A i x X =
      fderiv ℝ (nativeJointProfile G).scalar H (Pi.single i (-(H i * ((Uᴴ * X) * U)))) := by
  intro K G A i x X
  dsimp only
  unfold nativeActualJointSlotScalarDifferential
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
  congr 1
  exact nativeJointSingleColumn_apply i _

theorem nativeActualJointSlotScalarDifferential_contDiffOn_test :
  ∀ {K : Representative} (G : IntrinsicGenerator K) (A : SmoothConnection K)
    (i : Fin G.arity) (X : Matrix2),
    ContDiffOn ℝ ∞ (fun x : ℝ × ℂ => nativeActualJointSlotScalarDifferential G A i x X)
      ((Set.univ : Set ℝ) ×ˢ Metric.ball (0 : ℂ) 1) := by
  intro K G A i X
  let H : D3 → (Fin G.arity → Matrix2) := fun x => nativeActualOriginalUnshiftedTuple G A x.2
  let U : D3 → Matrix2 := nativePhysicalSlotPrefixEndpoint (nativeSlot G.tori i) A
  have hH : ContDiffOn ℝ ∞ H SlotInterior :=
    (the_actual_joint_unshifted_tuple_is_smooth_in_the_original_interior_disk G A).comp
      contDiff_snd.contDiffOn (fun _ h => h.2)
  have hHi : ContDiffOn ℝ ∞ (fun x => H x i) SlotInterior := contDiffOn_pi.mp hH i
  have hU : ContDiffOn ℝ ∞ U SlotInterior :=
    (the_original_single_slot_has_its_actual_spatial_prefix_endpoint (nativeSlot G.tori i) A).1
  have hUc : ContDiffOn ℝ ∞ (fun x => (U x)ᴴ) SlotInterior :=
    nativeJointMatrixConj.contDiff.comp_contDiffOn hU
  have h1 : ContDiffOn ℝ ∞ (fun x => (U x)ᴴ * X) SlotInterior :=
    (matrixLeftMultiplication.contDiff.comp_contDiffOn hUc).clm_apply contDiffOn_const
  have h2 : ContDiffOn ℝ ∞ (fun x => ((U x)ᴴ * X) * U x) SlotInterior :=
    (matrixLeftMultiplication.contDiff.comp_contDiffOn h1).clm_apply hU
  have h3 : ContDiffOn ℝ ∞ (fun x => H x i * (((U x)ᴴ * X) * U x)) SlotInterior :=
    (matrixLeftMultiplication.contDiff.comp_contDiffOn hHi).clm_apply h2
  have h4 := (nativeJointSingleColumn i).contDiff.comp_contDiffOn h3.neg
  have hD := ((nativeJointProfile G).smooth.fderiv_right (m := ∞) (by simp)).comp_contDiffOn hH
  refine (hD.clm_apply h4).congr ?_
  intro x _
  simp only [Function.comp_apply, nativeActualJointSlotScalarDifferential_apply,
    nativeJointSingleColumn_apply, H, U]

theorem b2908ExactActualJointSlotDifferentialEval :
  ∀ {K : Representative} (G : IntrinsicGenerator K)
    (A : SmoothConnection K) (i : Fin G.arity) (x : ℝ × ℂ) (X : Matrix2),
    let H := nativeActualOriginalUnshiftedTuple G A x.2
    let U := nativePhysicalSlotPrefixEndpoint (nativeSlot G.tori i) A x
    nativeActualJointSlotScalarDifferential G A i x X =
      fderiv ℝ (nativeJointProfile G).scalar H (Pi.single i (-(H i * ((Uᴴ * X) * U)))) :=
  nativeActualJointSlotScalarDifferential_apply

theorem b2908ExactActualJointSlotDifferentialSmooth :
  ∀ {K : Representative} (G : IntrinsicGenerator K) (A : SmoothConnection K)
    (i : Fin G.arity) (X : Matrix2),
    ContDiffOn ℝ ∞ (fun x : ℝ × ℂ => nativeActualJointSlotScalarDifferential G A i x X)
      ((Set.univ : Set ℝ) ×ˢ Metric.ball (0 : ℂ) 1) :=
  nativeActualJointSlotScalarDifferential_contDiffOn_test

#print axioms nativeActualJointSlotScalarDifferential_apply
#print axioms nativeActualJointSlotScalarDifferential_contDiffOn_test
#print axioms b2908ExactActualJointSlotDifferentialEval
#print axioms b2908ExactActualJointSlotDifferentialSmooth

end KnotHolonomy.ProofExecution20261113.OriginalNativeCompactJointBoundarySlotPrefixTransport

open private actualNativeInteriorTangentBank_contMDiffOn actualPhysicalRowTest
  actualPhysicalRowTest_apply
  from KnotHolonomy.ProofExecution20261113.OriginalBoundaryInteriorTraceExactGeometricSupportB2885
open private traceDualOfActualLieRead actual_canonical_trace_dual_smooth traceDualOfActualLieRead_reads_exactly
  from KnotHolonomy.ProofExecution20261113.OriginalBoundaryJointClassHasItsActualSummedCommonArcSeam

namespace KnotHolonomy.ProofExecution20261113.OriginalNativeCompactJointBoundarySlotPrefixTransport


local notation "D3" => ℝ × ℂ
local notation "Rows" => ActualPhysicalMatrixRows
local notation "SlotInterior" => nativeJointOriginalSlotInterior

def nativeOriginalJointSlotPhysicalTraceBank {K : Representative}
    (ν : ℕ) (G : IntrinsicGenerator K) (A : SmoothConnection K)
    (i : Fin G.arity) (x : D3) : Rows :=
  let q := nativeSlot G.tori i
  let u := actualNativeInteriorTangentBank q x
  fun j => patchedConeCoframe K (ν : ℝ) 1 u.proj j u.2 •
    traceDualOfActualLieRead (nativeActualJointSlotScalarDifferential G A i x)

theorem nativeOriginalJointSlotPhysicalTraceBank_mem_su2 {K : Representative}
    (ν : ℕ) (G : IntrinsicGenerator K) (A : SmoothConnection K)
    (i : Fin G.arity) (x : D3) (j : Fin 3) :
    nativeOriginalJointSlotPhysicalTraceBank ν G A i x j ∈ su2 := by
  unfold nativeOriginalJointSlotPhysicalTraceBank traceDualOfActualLieRead
  exact su2.smul_mem _ (coordinateMatrix_mem_su2 _)

theorem nativeOriginalJointSlotPhysicalTraceBank_contDiffOn :
  ∀ {K : Representative} (ν : ℕ), (ν : ℝ) ≠ 0 → ∀ (G : IntrinsicGenerator K)
    (A : SmoothConnection K) (i : Fin G.arity),
    ContDiffOn ℝ ∞ (nativeOriginalJointSlotPhysicalTraceBank ν G A i)
      ((Set.univ : Set ℝ) ×ˢ Metric.ball (0 : ℂ) 1) := by
  intro K ν hν G A i
  apply contDiffOn_pi.mpr
  intro j
  have hc := contMDiffOn_iff_contDiffOn.mp
    ((patchedConeCoframe_contMDiff K hν 1 j).comp_contMDiffOn
      (actualNativeInteriorTangentBank_contMDiffOn (nativeSlot G.tori i)))
  have hd := nativeActualJointSlotScalarDifferential_contDiffOn_test G A i
  have hy := actual_canonical_trace_dual_smooth (hd H) (hd (X 1)) (hd (X Complex.I))
  exact hc.smul hy


/-- The unshifted scalar at precisely one original tangent and its original
time read. These abbreviations keep the two dependent geometries separated. -/
def nativeOriginalJointPhysicalCoefficientRead {K : Representative} (G : IntrinsicGenerator K)
    (A B : SmoothConnection K) (i : Fin G.arity) (x : D3) : ℝ :=
  nativeActualJointSlotScalarDifferential G A i x (physicalCoefficient G.tori B i x.2 x.1)

def nativeOriginalJointSlotFrameRead {K : Representative} (ν : ℕ) (G : IntrinsicGenerator K)
    (A B : SmoothConnection K) (i : Fin G.arity) (x : D3) : ℝ :=
  actualPhysicalRowTest ν B ((nativeSlot G.tori i).q 0 x)
    (nativeOriginalJointSlotPhysicalTraceBank ν G A i x)

private def fendAtJointProfile {K : Representative} (G : IntrinsicGenerator K)
    (H : Fin G.arity → Matrix2) (i : Fin G.arity) (row : Matrix2) : ℝ :=
  fderiv ℝ (nativeJointProfile G).scalar H (Pi.single i row)

def nativeOriginalJointOrderedSlotRead {K : Representative} (G : IntrinsicGenerator K)
    (A B : SmoothConnection K) (i : Fin G.arity)
    (z : ℂ) (hz : ‖z‖ ≤ 1) (δ t : ℝ) : ℝ :=
  let H : Fin G.arity → Matrix2 := fun j => (intrinsicHolonomyTuple G A z hz j : Matrix2)
  let row : Matrix2 := originalEndpointDuhamelRow G A B z hz δ t i
  fendAtJointProfile G H i row

theorem nativeOriginalJointSlotFrameRead_eq_coefficient :
  ∀ {K : Representative} (ν : ℕ), (ν : ℝ) ≠ 0 → ∀ (G : IntrinsicGenerator K)
    (A B : SmoothConnection K) (i : Fin G.arity) (x : ℝ × ℂ),
    nativeOriginalJointSlotFrameRead ν G A B i x = nativeOriginalJointPhysicalCoefficientRead G A B i x := by
  intro K ν hν G A B i x
  let q := nativeSlot G.tori i
  let p := q.curve 0 x.2 x.1
  let u : TangentSpace (𝓡 3) p :=
    KnotHolonomy.Dots.Development.GaugeGeometry.realCurveTangent (𝓡 3) (q.curve 0 x.2) x.1
  let L := nativeActualJointSlotScalarDifferential G A i x
  let Y := traceDualOfActualLieRead L
  let X0 := physicalCoefficient G.tori B i x.2 x.1
  have hCoeff : B.val p u = X0 := rfl
  have hSu : X0 ∈ su2 := physicalCoefficient_mem_su2 G.tori B i x.2 x.1
  have hPack := actualPairedFramePack_is_original_spatial_trace ν hν B p u Y
  rw [hCoeff] at hPack
  have hTest : nativeOriginalJointSlotFrameRead ν G A B i x =
      -∑ j : Fin 3, actualHalfRealTrace
        ((patchedConeCoframe K (ν : ℝ) 1 p j u • Y) *
          B.val p (patchedConeFrame K (ν : ℝ) 1 p j)) := by
    unfold nativeOriginalJointSlotFrameRead nativeOriginalJointSlotPhysicalTraceBank
    rw [actualPhysicalRowTest_apply] <;> rfl
  change nativeOriginalJointSlotFrameRead ν G A B i x = L X0
  exact hTest.trans (hPack.trans (traceDualOfActualLieRead_reads_exactly L X0 hSu))


theorem nativeOriginalJointPhysicalCoefficientRead_eq_ordered :
  ∀ {K : Representative} (G : IntrinsicGenerator K)
    (A B : SmoothConnection K) (i : Fin G.arity)
    (z : ℂ) (hz : ‖z‖ ≤ 1) (δ t : ℝ),
    δ ∈ Icc (0 : ℝ) 1 → t ∈ Icc (0 : ℝ) 1 →
    nativeOriginalJointPhysicalCoefficientRead G A B i (t,z) =
      nativeOriginalJointOrderedSlotRead G A B i z hz δ t := by
  intro K G A B i z hz δ t hδ ht
  have hH := the_actual_joint_prefix_tuple_at_one_is_its_original_unshifted_tuple G A z hz
  have hU := the_actual_prefix_inside_the_unit_time_is_its_native_signed_slot_transport
    G A i z hz δ t hδ ht
  unfold nativeOriginalJointPhysicalCoefficientRead nativeOriginalJointOrderedSlotRead fendAtJointProfile
  rw [nativeActualJointSlotScalarDifferential_apply]
  dsimp only
  rw [hH,hU] <;> rfl

theorem nativeOriginalJointSlotPhysicalTraceBank_reads_its_original_ordered_row
    {K : Representative} (ν : ℕ) (hν : (ν : ℝ) ≠ 0) (G : IntrinsicGenerator K)
    (A B : SmoothConnection K) (i : Fin G.arity)
    (z : ℂ) (hz : ‖z‖ ≤ 1) (δ t : ℝ) (hδ : δ ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    nativeOriginalJointSlotFrameRead ν G A B i (t,z) =
      nativeOriginalJointOrderedSlotRead G A B i z hz δ t :=
  (nativeOriginalJointSlotFrameRead_eq_coefficient ν hν G A B i (t,z)).trans
    (nativeOriginalJointPhysicalCoefficientRead_eq_ordered G A B i z hz δ t hδ ht)

theorem b2908ExactOriginalJointSlotFrameRead :
  ∀ {K : Representative} (ν : ℕ), (ν : ℝ) ≠ 0 → ∀ (G : IntrinsicGenerator K)
    (A B : SmoothConnection K) (i : Fin G.arity) (x : ℝ × ℂ),
    nativeOriginalJointSlotFrameRead ν G A B i x = nativeOriginalJointPhysicalCoefficientRead G A B i x := nativeOriginalJointSlotFrameRead_eq_coefficient

theorem b2908ExactOriginalJointOrderedCoefficientRead :
  ∀ {K : Representative} (G : IntrinsicGenerator K)
    (A B : SmoothConnection K) (i : Fin G.arity)
    (z : ℂ) (hz : ‖z‖ ≤ 1) (δ t : ℝ),
    δ ∈ Icc (0 : ℝ) 1 → t ∈ Icc (0 : ℝ) 1 →
    nativeOriginalJointPhysicalCoefficientRead G A B i (t,z) =
      nativeOriginalJointOrderedSlotRead G A B i z hz δ t := nativeOriginalJointPhysicalCoefficientRead_eq_ordered

#print axioms nativeOriginalJointSlotPhysicalTraceBank_contDiffOn
#print axioms b2908ExactOriginalJointSlotFrameRead
#print axioms b2908ExactOriginalJointOrderedCoefficientRead
#print axioms nativeOriginalJointSlotPhysicalTraceBank_reads_its_original_ordered_row

end KnotHolonomy.ProofExecution20261113.OriginalNativeCompactJointBoundarySlotPrefixTransport

open KnotHolonomy.FullContracts20261013.CobordismPerturbations
open KnotHolonomy.Family.KnotComplement (Complement)

namespace KnotHolonomy.ProofExecution20261113.OriginalNativeCompactJointBoundarySlotPrefixTransport

private def originalCompactPhysicalDiskDensity (ρ : IntrinsicDiskForm) (z : ℂ) : ℝ :=
  if ‖z‖ ≤ 1 then ρ.density z else 0

private theorem originalCompactPhysicalDiskDensity_zero (ρ : IntrinsicDiskForm) (R : ℝ)
    (h : ∀ z : ℂ, ‖z‖ ≤ 1 → R ≤ ‖z‖ → ρ.density z = 0)
    (z : ℂ) (hz : R ≤ ‖z‖) : originalCompactPhysicalDiskDensity ρ z = 0 := by
  unfold originalCompactPhysicalDiskDensity
  split
  · exact h z ‹‖z‖ ≤ 1› hz
  · rfl

private theorem originalCompactPhysicalDiskDensity_contDiff (ρ : IntrinsicDiskForm)
    (R : ℝ) (hR : R < 1) (h : ∀ z : ℂ, ‖z‖ ≤ 1 → R ≤ ‖z‖ → ρ.density z = 0) :
    ContDiff ℝ ∞ (originalCompactPhysicalDiskDensity ρ) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz : ‖z‖ ≤ R
  · have hz1 := hz.trans_lt hR
    have hEq : originalCompactPhysicalDiskDensity ρ =ᶠ[𝓝 z] ρ.density := by
      filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hz1] with w hw
      exact if_pos hw.le
    exact (ρ.smooth_at z hz1.le).congr_of_eventuallyEq hEq
  · have hEq : originalCompactPhysicalDiskDensity ρ =ᶠ[𝓝 z] (fun _ => (0 : ℝ)) := by
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds (lt_of_not_ge hz)] with w hw
      exact originalCompactPhysicalDiskDensity_zero ρ R h w hw.le
    exact (contDiffAt_const : ContDiffAt ℝ ∞ (fun _ : ℂ => (0 : ℝ)) z).congr_of_eventuallyEq hEq

private def originalCompactPhysicalDiskForm (ρ : IntrinsicDiskForm)
    (R : ℝ) (hR : R < 1) (h : ∀ z : ℂ, ‖z‖ ≤ 1 → R ≤ ‖z‖ → ρ.density z = 0) :
    IntrinsicDiskForm := by
  refine ⟨originalCompactPhysicalDiskDensity ρ,
    fun z _ => (originalCompactPhysicalDiskDensity_contDiff ρ R hR h).contDiffAt,?_⟩
  refine (setIntegral_congr_fun Metric.isClosed_closedBall.measurableSet ?_).trans ρ.normalized
  intro z hz
  exact if_pos (by simpa only [Metric.mem_closedBall,dist_zero_right] using hz)

theorem originalCompactPhysicalDiskForm_keeps_same_actual_value {K : Representative}
    (G : IntrinsicGenerator K) (R : ℝ) (hR : R < 1)
    (h : ∀ z : ℂ, ‖z‖ ≤ 1 → R ≤ ‖z‖ → G.disk_density.density z = 0)
    (A : SmoothConnection K) :
    intrinsicValue {G with disk_density := originalCompactPhysicalDiskForm G.disk_density R hR h} A =
      intrinsicValue G A := by
  unfold intrinsicValue
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro z
  by_cases hz : ‖z‖ ≤ 1
  · simp only [intrinsicIntegrand,dite_eq_left hz, originalCompactPhysicalDiskForm,
      originalCompactPhysicalDiskDensity,if_pos hz] <;> rfl
  · simp only [intrinsicIntegrand,dite_eq_right hz]

end KnotHolonomy.ProofExecution20261113.OriginalNativeCompactJointBoundarySlotPrefixTransport

namespace KnotHolonomy.ProofExecution20261113.OriginalNativeCompactJointBoundarySlotPrefixTransport

theorem b2908ExactOriginalDiskCollarSmooth : ∀ (ρ : IntrinsicDiskForm) (R : ℝ), R < 1 →
  (∀ z : ℂ, ‖z‖ ≤ 1 → R ≤ ‖z‖ → ρ.density z = 0) →
  ContDiff ℝ ∞ (originalCompactPhysicalDiskDensity ρ) := originalCompactPhysicalDiskDensity_contDiff

theorem b2908ExactOriginalDiskCollarKeepsValue : ∀ {K : Representative} (G : IntrinsicGenerator K) (R : ℝ) (hR : R < 1)
    (h : ∀ z : ℂ, ‖z‖ ≤ 1 → R ≤ ‖z‖ → G.disk_density.density z = 0)
    (A : SmoothConnection K),
    intrinsicValue {G with disk_density := originalCompactPhysicalDiskForm G.disk_density R hR h} A =
      intrinsicValue G A := originalCompactPhysicalDiskForm_keeps_same_actual_value

#print axioms b2908ExactOriginalDiskCollarSmooth
#print axioms b2908ExactOriginalDiskCollarKeepsValue

end KnotHolonomy.ProofExecution20261113.OriginalNativeCompactJointBoundarySlotPrefixTransport


open private actualCutoffProduct_tsupport actualSupportedBank_contDiff actualSupportedBank_tsupport
  actualConeSheetPhysicalRowPush actualPhysicalRowTest_is_tracePairingDensity
  from KnotHolonomy.ProofExecution20261113.OriginalBoundaryInteriorTraceExactGeometricSupportB2885

namespace KnotHolonomy.ProofExecution20261113.OriginalNativeCompactJointBoundarySlotPrefixTransport

local notation "D3" => ℝ × ℂ
local notation "Rows" => ActualPhysicalMatrixRows
local notation "SlotInterior" => nativeJointOriginalSlotInterior

def actualInteriorClockOriginalOrderedSlotRow {K : Representative} (G : IntrinsicGenerator K)
    (A B : SmoothConnection K) (i : Fin G.arity) (δ : ℝ) (χ : ℝ → ℝ) (x : D3) : ℝ :=
  if hz : ‖x.2‖ ≤ 1 then
    if x.1 ∈ Icc (0 : ℝ) 1 then χ x.1 * G.disk_density.density x.2 *
      nativeOriginalJointOrderedSlotRead G A B i x.2 hz δ x.1
    else 0
  else 0

/-- The actual time-interior contribution is descended using the original
finite physical sheets of its own slot. This never glues separate slot
covectors across the common seam. -/
theorem the_original_interior_clock_slot_has_its_actual_physical_integral :
  ∀ {K : Representative} (ν : ℕ) (hν : (ν : ℝ) ≠ 0)
    (G : IntrinsicGenerator K) (A : SmoothConnection K) (i : Fin G.arity)
    (R δ : ℝ) (hR : 0 ≤ R) (hR1 : R < 1) (hδ : δ ∈ Icc (0 : ℝ) 1)
    (χ : ℝ → ℝ) (hχ : ContDiff ℝ ∞ χ) (hχSupp : tsupport χ ⊆ Icc (0 : ℝ) 1)
    (hρ : ContDiff ℝ ∞ G.disk_density.density)
    (hρSupp : tsupport G.disk_density.density ⊆ Metric.closedBall (0 : ℂ) R),
    let C := G.tori.q i '' (Icc (-1 : ℝ) 1 ×ˢ Metric.closedBall (0 : ℂ) R)
    ∃ F : SmoothConnection K,
      (∀ p ∉ C, ∀ u : TangentSpace (𝓡 3) p, F.val p u = 0) ∧
      ∀ B : SmoothConnection K,
        Integrable (actualInteriorClockOriginalOrderedSlotRow G A B i δ χ) volume ∧
        Integrable (tracePairingDensity ν F B) (patchedConeMeasure K (ν : ℝ)) ∧
        (∫ x : ℝ × ℂ, actualInteriorClockOriginalOrderedSlotRow G A B i δ χ x) =
          ∫ p, tracePairingDensity ν F B p ∂patchedConeMeasure K (ν : ℝ) := by
  intro K ν hν G A i R δ hR hR1 hδ χ hχ hχSupp hρ hρSupp
  let q := nativeSlot G.tori i
  let C := Icc (-1:ℝ) 1 ×ˢ Metric.closedBall (0:ℂ) R
  let c : D3 → ℝ := fun x => χ x.1 * G.disk_density.density x.2
  let F0 : D3 → Rows := fun x => c x • nativeOriginalJointSlotPhysicalTraceBank ν G A i x
  have hc : ContDiff ℝ ∞ c := (hχ.comp contDiff_fst).mul (hρ.comp contDiff_snd)
  have hs := actualCutoffProduct_tsupport χ G.disk_density.density
  have hC : tsupport c ⊆ C := by
    intro x hx
    have ht := hχSupp (hs hx).1
    exact ⟨⟨by linarith [ht.1],ht.2⟩,hρSupp (hs hx).2⟩
  have hS : tsupport c ⊆ SlotInterior := by
    intro x hx
    refine ⟨mem_univ _,?_⟩
    have h := (hC hx).2
    rw [Metric.mem_closedBall,dist_zero_right] at h
    rw [Metric.mem_ball,dist_zero_right]
    exact h.trans_lt hR1
  have hF0 : ContDiff ℝ ∞ F0 :=
    actualSupportedBank_contDiff c hc _ (isOpen_univ.prod Metric.isOpen_ball) hS
      (nativeOriginalJointSlotPhysicalTraceBank_contDiffOn ν hν G A i)
  have hF0C : tsupport F0 ⊆ C :=
    (actualSupportedBank_tsupport c (nativeOriginalJointSlotPhysicalTraceBank ν G A i)).trans hC
  have hF0Su (x : D3) (j : Fin 3) : F0 x j ∈ su2 :=
    su2.smul_mem _ (nativeOriginalJointSlotPhysicalTraceBank_mem_su2 ν G A i x j)
  obtain ⟨push,_,hpush⟩ := actualConeSheetPhysicalRowPush q G.disk_density ν hν R hR hR1
  let W : Complement K → Rows := push F0
  obtain ⟨hW,hWS,hPair⟩ := hpush F0 hF0 hF0C
  obtain ⟨hWSu,hTests⟩ := hPair hF0Su
  let F := actualFramePackedPhysicalOneForm ν hν W hW hWSu
  refine ⟨F,?_,?_⟩
  · intro p hp u
    have hw0 : W p = 0 := image_eq_zero_of_notMem_tsupport (fun h => hp (hWS h))
    rw [actualFramePackedPhysicalOneForm_apply ν hν W hW hWSu p u,hw0]
    simp
  · intro B
    have hSource : (fun x => actualPhysicalRowTest ν B (q.q 0 x) (F0 x)) =
        actualInteriorClockOriginalOrderedSlotRow G A B i δ χ := by
      funext x
      change actualPhysicalRowTest ν B (q.q 0 x)
        (c x • nativeOriginalJointSlotPhysicalTraceBank ν G A i x) = _
      rw [map_smul,smul_eq_mul]
      unfold actualInteriorClockOriginalOrderedSlotRow
      by_cases hz : ‖x.2‖ ≤ 1
      · rw [dite_eq_left hz]
        by_cases ht : x.1 ∈ Icc (0 : ℝ) 1
        · rw [if_pos ht]
          exact congrArg (fun d : ℝ => c x * d)
            (nativeOriginalJointSlotPhysicalTraceBank_reads_its_original_ordered_row ν hν G A B i x.2 hz δ x.1 hδ ht)
        · rw [if_neg ht]
          have hc0 : χ x.1 = 0 := image_eq_zero_of_notMem_tsupport (fun h => ht (hχSupp h))
          simp only [c,hc0,zero_mul]
      · rw [dite_eq_right hz]
        have hρ0 : G.disk_density.density x.2 = 0 := image_eq_zero_of_notMem_tsupport (fun h => by
          have h0 := hρSupp h
          rw [Metric.mem_closedBall,dist_zero_right] at h0
          exact hz (h0.trans hR1.le))
        simp only [c,hρ0,mul_zero,zero_mul]
    have hTarget : (fun p => actualPhysicalRowTest ν B p (W p)) = tracePairingDensity ν F B :=
      funext fun p => actualPhysicalRowTest_is_tracePairingDensity ν hν B p W hW hWSu
    have h := hTests B
    change Integrable (fun x => actualPhysicalRowTest ν B (q.q 0 x) (F0 x)) volume ∧
      Integrable (fun p => actualPhysicalRowTest ν B p (W p)) (patchedConeMeasure K (ν : ℝ)) ∧
      _ at h
    rw [hSource,hTarget] at h
    exact h

theorem b2908ExactOriginalNativeInteriorClockConeSheets : ∀ {K : Representative} (ν : ℕ) (hν : (ν : ℝ) ≠ 0)
    (G : IntrinsicGenerator K) (A : SmoothConnection K) (i : Fin G.arity)
    (R δ : ℝ) (hR : 0 ≤ R) (hR1 : R < 1) (hδ : δ ∈ Icc (0 : ℝ) 1)
    (χ : ℝ → ℝ) (hχ : ContDiff ℝ ∞ χ) (hχSupp : tsupport χ ⊆ Icc (0 : ℝ) 1)
    (hρ : ContDiff ℝ ∞ G.disk_density.density)
    (hρSupp : tsupport G.disk_density.density ⊆ Metric.closedBall (0 : ℂ) R),
    let C := G.tori.q i '' (Icc (-1 : ℝ) 1 ×ˢ Metric.closedBall (0 : ℂ) R)
    ∃ F : SmoothConnection K,
      (∀ p ∉ C, ∀ u : TangentSpace (𝓡 3) p, F.val p u = 0) ∧
      ∀ B : SmoothConnection K,
        Integrable (actualInteriorClockOriginalOrderedSlotRow G A B i δ χ) volume ∧
        Integrable (tracePairingDensity ν F B) (patchedConeMeasure K (ν : ℝ)) ∧
        (∫ x : ℝ × ℂ, actualInteriorClockOriginalOrderedSlotRow G A B i δ χ x) =
          ∫ p, tracePairingDensity ν F B p ∂patchedConeMeasure K (ν : ℝ) := the_original_interior_clock_slot_has_its_actual_physical_integral

#print axioms the_original_interior_clock_slot_has_its_actual_physical_integral
#print axioms b2908ExactOriginalNativeInteriorClockConeSheets

end KnotHolonomy.ProofExecution20261113.OriginalNativeCompactJointBoundarySlotPrefixTransport

open private actualQuadraticError_gives_fderiv
  from KnotHolonomy.ProofExecution20261113.OriginalBoundarySignedHolonomyAtomHasItsActualBanachDerivative
open private actualNativeMatrixHolonomy_congr
  from KnotHolonomy.ProofExecution20261113.OriginalBoundaryInteriorTraceExactGeometricSupportB2885
open KnotHolonomy.ProofExecution20261113.OriginalSignedNativeTransportDuhamel

namespace KnotHolonomy.ProofExecution20261113.OriginalNativeCompactJointBoundarySlotPrefixTransport

private theorem nativeAffinePath_lie (B D : MatrixTimePath)
    (hB : ∀ u, B u ∈ su2) (hD : ∀ u, D u ∈ su2) (s : ℝ) :
    ∀ u, (B+s • D) u ∈ su2 := by
  intro u
  change B u + s • D u ∈ su2
  exact su2.add_mem (hB u) (su2.smul_mem s (hD u))

theorem actual_native_affine_endpoint_has_its_original_signed_duhamel_variation
    (B D : MatrixTimePath) (hB : ∀ u, B u ∈ su2) (hD : ∀ u, D u ∈ su2) :
    HasDerivAt
      (fun s : ℝ => (nonflatMatrixHolonomy (B+s • D) (nativeAffinePath_lie B D hB hD s) : Matrix2))
      (actualSignedEndpointDuhamel B hB D) 0 := by
  let f : ℝ → Matrix2 := fun s => (nonflatMatrixHolonomy (B+s • D) (nativeAffinePath_lie B D hB hD s) : Matrix2)
  let L : ℝ →L[ℝ] Matrix2 := (ContinuousLinearMap.id ℝ ℝ).smulRight (actualSignedEndpointDuhamel B hB D)
  have hF0 : f 0 = (nonflatMatrixHolonomy B hB : Matrix2) :=
    actualNativeMatrixHolonomy_congr _ _ _ _ (by simp only [zero_smul,add_zero])
  have hF : HasFDerivAt f L 0 := by
    apply actualQuadraticError_gives_fderiv f 0 L (64 * ‖D‖^2) (by positivity)
    intro s
    have h := the_actual_native_unitary_endpoint_has_its_signed_quadratic_duhamel_remainder
      B (s • D) hB (nativeAffinePath_lie B D hB hD s)
    have hL : L s = actualSignedEndpointDuhamel B hB (s • D) :=
      (map_smul (actualSignedEndpointDuhamel B hB) s D).symm
    rw [zero_add,hF0,hL]
    refine h.trans_eq ?_
    rw [norm_smul]
    ring
  change HasDerivAt f (actualSignedEndpointDuhamel B hB D) 0
  have h1 : L 1 = actualSignedEndpointDuhamel B hB D := by
    change (1 : ℝ) • actualSignedEndpointDuhamel B hB D = _
    rw [one_smul]
  exact h1 ▸ hF.hasDerivAt

end KnotHolonomy.ProofExecution20261113.OriginalNativeCompactJointBoundarySlotPrefixTransport

namespace KnotHolonomy.ProofExecution20261113.OriginalNativeCompactJointBoundarySlotPrefixTransport

private theorem native_affine_line_actual_value {K : Representative} (A B : SmoothConnection K)
    (s : ℝ) (p : Complement K) (u : TangentSpace (𝓡 3) p) :
    (affineLine A B s).val p u = A.val p u + s • B.val p u := by
  change affineTangentForm (𝓡 3) A.val (fun _ : Fin 1 => B.val) (fun _ => s) p u = _
  rw [affineTangentForm_apply, Fin.sum_univ_one]

private theorem native_affine_line_at_zero {K : Representative} (A B : SmoothConnection K) :
    affineLine A B 0 = A := by
  apply Subtype.ext
  funext p
  apply ContinuousLinearMap.ext
  intro u
  rw [native_affine_line_actual_value,zero_smul,add_zero]

private def originalActualUnitSlotPath {K : Representative} (G : IntrinsicGenerator K)
    (A : SmoothConnection K) (i : Fin G.arity) (z : ℂ) (hz : ‖z‖ ≤ 1) : MatrixTimePath :=
  actualShiftedNativeMatrixPath (physicalCoefficient G.tori A i z)
    (physicalCoefficient_continuous G.tori A i z hz) 0

private theorem originalActualUnitSlotPath_lie {K : Representative} (G : IntrinsicGenerator K)
    (A : SmoothConnection K) (i : Fin G.arity) (z : ℂ) (hz : ‖z‖ ≤ 1) (u : I) :
    originalActualUnitSlotPath G A i z hz u ∈ su2 :=
  actualShiftedNativeMatrixPath_mem (physicalCoefficient G.tori A i z)
    (physicalCoefficient_continuous G.tori A i z hz) (physicalCoefficient_mem_su2 G.tori A i z) 0 u

private theorem the_actual_original_unit_slot_coefficient_of_affine_line
    {K : Representative} (G : IntrinsicGenerator K) (A B : SmoothConnection K)
    (i : Fin G.arity) (z : ℂ) (hz : ‖z‖ ≤ 1) (s : ℝ) :
    originalActualUnitSlotPath G (affineLine A B s) i z hz =
      originalActualUnitSlotPath G A i z hz + s • originalActualUnitSlotPath G B i z hz := by
  apply ContinuousMap.ext
  intro u
  change physicalCoefficient G.tori (affineLine A B s) i z (0+(u : ℝ)) =
    physicalCoefficient G.tori A i z (0+(u : ℝ)) +
      s • physicalCoefficient G.tori B i z (0+(u : ℝ))
  unfold physicalCoefficient
  apply native_affine_line_actual_value

theorem original_native_joint_slot_has_actual_path_direction_derivative
    {K : Representative} (G : IntrinsicGenerator K) (A B : SmoothConnection K)
    (i : Fin G.arity) (z : ℂ) (hz : ‖z‖ ≤ 1) :
    HasDerivAt (fun s : ℝ => (intrinsicHolonomyTuple G (affineLine A B s) z hz i : Matrix2))
      (actualSignedEndpointDuhamel (originalActualUnitSlotPath G A i z hz)
        (originalActualUnitSlotPath_lie G A i z hz) (originalActualUnitSlotPath G B i z hz)) 0 := by
  let a := originalActualUnitSlotPath G A i z hz
  let b := originalActualUnitSlotPath G B i z hz
  let ha := originalActualUnitSlotPath_lie G A i z hz
  let hb := originalActualUnitSlotPath_lie G B i z hz
  have h := actual_native_affine_endpoint_has_its_original_signed_duhamel_variation a b ha hb
  have hs : (fun s : ℝ => (intrinsicHolonomyTuple G (affineLine A B s) z hz i : Matrix2)) =
      fun s : ℝ => (nonflatMatrixHolonomy (a+s • b) (nativeAffinePath_lie a b ha hb s) : Matrix2) := by
    funext s
    have he := actual_unshifted_endpoint_is_the_original_intrinsic_tuple G (affineLine A B s) z hz i
    have hC := the_actual_original_unit_slot_coefficient_of_affine_line G A B i z hz s
    exact he.symm.trans
      (actualNativeMatrixHolonomy_congr _ _ (originalActualUnitSlotPath_lie G (affineLine A B s) i z hz)
        (nativeAffinePath_lie a b ha hb s) hC)
  rw [hs]
  exact h

end KnotHolonomy.ProofExecution20261113.OriginalNativeCompactJointBoundarySlotPrefixTransport

namespace KnotHolonomy.ProofExecution20261113.OriginalNativeCompactJointBoundarySlotPrefixTransport

theorem b2908ExactOriginalNativeAffineLoopDirection : ∀ {K : Representative} (G : IntrinsicGenerator K) (A B : SmoothConnection K)
    (i : Fin G.arity) (z : ℂ) (hz : ‖z‖ ≤ 1),
    HasDerivAt (fun s : ℝ => (intrinsicHolonomyTuple G (affineLine A B s) z hz i : Matrix2))
      (actualSignedEndpointDuhamel (originalActualUnitSlotPath G A i z hz)
        (originalActualUnitSlotPath_lie G A i z hz) (originalActualUnitSlotPath G B i z hz)) 0
  := original_native_joint_slot_has_actual_path_direction_derivative

#print axioms actual_native_affine_endpoint_has_its_original_signed_duhamel_variation
#print axioms original_native_joint_slot_has_actual_path_direction_derivative
#print axioms b2908ExactOriginalNativeAffineLoopDirection

end KnotHolonomy.ProofExecution20261113.OriginalNativeCompactJointBoundarySlotPrefixTransport

open KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone
open KnotHolonomy.Dots.Development.SingularAnalysis.SU2HilbertTrace
open private traceSquare traceSquare_eq_sq frameEnergy frameEnergy_continuous
  from KnotHolonomy.ProofExecution20261113.OriginalBoundaryHolonomyFiniteGradientHasItsActualCompactSupport

namespace KnotHolonomy.ProofExecution20261113.OriginalNativeCompactJointBoundarySlotPrefixTransport

/-- The native adjoint Hilbert squares in the actual physical cone frame.
This is not the elementwise matrix norm in testNormSquare. -/
def originalJointNativeAdjointFrameEnergy {K : Representative}
    (ν : ℕ) (F : SmoothConnection K) (p : Complement K) : ℝ :=
  ∑ j : Fin 3, ‖toActual.symm
    ⟨F.val p (patchedConeFrame K (ν : ℝ) 1 p j), F.2.1 p _⟩‖ ^ 2

theorem originalJointNativeAdjointFrameEnergy_eq_self_pairing {K : Representative}
    (ν : ℕ) (F : SmoothConnection K) (p : Complement K) :
    tracePairingDensity ν F F p = originalJointNativeAdjointFrameEnergy ν F p := by
  unfold tracePairingDensity originalJointNativeAdjointFrameEnergy
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  exact traceSquare_eq_sq (F.2.1 p _)

private theorem originalJointNativeAdjointFrameEnergy_continuous {K : Representative}
    (ν : ℕ) (hν : (ν : ℝ) ≠ 0) (F : SmoothConnection K) :
    Continuous (originalJointNativeAdjointFrameEnergy ν F) := by
  have h : frameEnergy ν F = originalJointNativeAdjointFrameEnergy ν F := by
    funext p
    unfold frameEnergy originalJointNativeAdjointFrameEnergy
    exact Finset.sum_congr rfl (fun j _ => traceSquare_eq_sq (F.2.1 p _))
  rw [← h]
  exact frameEnergy_continuous hν F

theorem actualOriginalCompactPhysicalGradient_has_finite_adjoint_energy :
  ∀ {K : Representative} (ν : ℕ), (ν : ℝ) ≠ 0 → ∀ (F : SmoothConnection K) (C : Set (Complement K)),
    IsCompact C → (∀ p ∉ C, ∀ u : TangentSpace (𝓡 3) p, F.val p u = 0) →
    HasCompactSupport (originalJointNativeAdjointFrameEnergy ν F) ∧
    Integrable (originalJointNativeAdjointFrameEnergy ν F) (patchedConeMeasure K (ν : ℝ)) ∧
    (∀ p, 0 ≤ originalJointNativeAdjointFrameEnergy ν F p) ∧
    (∀ p, tracePairingDensity ν F F p = originalJointNativeAdjointFrameEnergy ν F p) := by
  intro K ν hν F C hC hF
  let _ : IsFiniteMeasure (patchedConeMeasure K (ν : ℝ)) :=
    patchedConeMeasure_isFinite K (lt_of_le_of_ne (Nat.cast_nonneg ν) hν.symm)
  have hCompact : HasCompactSupport (originalJointNativeAdjointFrameEnergy ν F) := by
    apply hC.of_isClosed_subset (isClosed_tsupport _)
    apply closure_minimal _ hC.isClosed
    intro p hNZ
    by_contra hp
    apply hNZ
    rw [← originalJointNativeAdjointFrameEnergy_eq_self_pairing ν F p]
    simp only [tracePairingDensity,hF p hp,mul_zero,Matrix.trace_zero,Complex.zero_re,
      Finset.sum_const_zero]
  refine ⟨hCompact, (originalJointNativeAdjointFrameEnergy_continuous ν hν F).integrable_of_hasCompactSupport hCompact,
    fun p => Finset.sum_nonneg fun j _ => sq_nonneg _, ?_⟩
  exact originalJointNativeAdjointFrameEnergy_eq_self_pairing ν F

theorem b2908ExactActualNativeAdjointGradientEnergy :
  ∀ {K : Representative} (ν : ℕ), (ν : ℝ) ≠ 0 → ∀ (F : SmoothConnection K) (C : Set (Complement K)),
    IsCompact C → (∀ p ∉ C, ∀ u : TangentSpace (𝓡 3) p, F.val p u = 0) →
    HasCompactSupport (originalJointNativeAdjointFrameEnergy ν F) ∧
    Integrable (originalJointNativeAdjointFrameEnergy ν F) (patchedConeMeasure K (ν : ℝ)) ∧
    (∀ p, 0 ≤ originalJointNativeAdjointFrameEnergy ν F p) ∧
    (∀ p, tracePairingDensity ν F F p = originalJointNativeAdjointFrameEnergy ν F p) := actualOriginalCompactPhysicalGradient_has_finite_adjoint_energy

#print axioms originalJointNativeAdjointFrameEnergy_eq_self_pairing
#print axioms actualOriginalCompactPhysicalGradient_has_finite_adjoint_energy
#print axioms b2908ExactActualNativeAdjointGradientEnergy

end KnotHolonomy.ProofExecution20261113.OriginalNativeCompactJointBoundarySlotPrefixTransport

namespace KnotHolonomy.ProofExecution20261113.OriginalNativeCompactJointBoundarySlotPrefixTransport

private def actualOriginalDiskDuhamelInsertions {K : Representative} (G : IntrinsicGenerator K)
    (A B : SmoothConnection K) (z : ℂ) (hz : ‖z‖ ≤ 1) : Fin G.arity → Matrix2 :=
  fun i => actualSignedEndpointDuhamel (originalActualUnitSlotPath G A i z hz)
    (originalActualUnitSlotPath_lie G A i z hz) (originalActualUnitSlotPath G B i z hz)

private theorem the_original_joint_disk_direction_is_its_actual_ordered_insertions
    {K : Representative} (G : IntrinsicGenerator K) (A B : SmoothConnection K)
    (z : ℂ) (hz : ‖z‖ ≤ 1) :
    HasDerivAt (fun s : ℝ => fun i => (intrinsicHolonomyTuple G (affineLine A B s) z hz i : Matrix2))
      (actualOriginalDiskDuhamelInsertions G A B z hz) 0 := by
  apply hasDerivAt_pi.mpr
  intro i
  exact original_native_joint_slot_has_actual_path_direction_derivative G A B i z hz

theorem original_native_joint_endpoint_integral_is_its_actual_ordered_scalar_read
    {K : Representative} (G : IntrinsicGenerator K) (A B : SmoothConnection K)
    (z : ℂ) (hz : ‖z‖ ≤ 1) (δ : ℝ) (hδ : δ ∈ Icc (0 : ℝ) 1)
    (hCont : ContinuousOn (originalEndpointDuhamelRow G A B z hz δ) (Icc (0:ℝ) 1)) :
    fderiv ℝ (nativeJointProfile G).scalar (fun i => (intrinsicHolonomyTuple G A z hz i : Matrix2))
        (actualOriginalDiskDuhamelInsertions G A B z hz) =
      ∫ t in Icc (0:ℝ) 1, nativeJointScalarRead G A B z hz δ t := by
  let H : Fin G.arity → Matrix2 := fun i => (intrinsicHolonomyTuple G A z hz i : Matrix2)
  let d : (Fin G.arity → Matrix2) →L[ℝ] ℝ := fderiv ℝ (nativeJointProfile G).scalar H
  let v : ℝ → Fin G.arity → Matrix2 := originalEndpointDuhamelRow G A B z hz δ
  have hVi : IntegrableOn v (Icc (0:ℝ) 1) :=
    hCont.integrableOn_compact isCompact_Icc
  have hE : (∫ t in Icc (0:ℝ) 1, v t) = actualOriginalDiskDuhamelInsertions G A B z hz := by
    funext i
    have hProj := (ContinuousLinearMap.proj (R := ℝ) i :
      (Fin G.arity → Matrix2) →L[ℝ] Matrix2).integral_comp_comm hVi
    change (∫ t in Icc (0:ℝ) 1, v t i) = (∫ t in Icc (0:ℝ) 1, v t) i at hProj
    exact hProj.symm.trans
      (actual_slot_row_integrates_to_the_original_signed_endpoint_Duhamel G A B z hz δ hδ i).symm
  change d (actualOriginalDiskDuhamelInsertions G A B z hz) = ∫ t in Icc (0:ℝ) 1, d (v t)
  calc
    _ = d (∫ t in Icc (0:ℝ) 1, v t) :=
      congrArg (fun w => d w) hE.symm
    _ = _ := (d.integral_comp_comm hVi).symm

end KnotHolonomy.ProofExecution20261113.OriginalNativeCompactJointBoundarySlotPrefixTransport

open KnotHolonomy.ProofExecution20261113.OriginalBoundaryIntrinsicGeneratorHasItsActualIntegratedFirstVariation
open KnotHolonomy.ProofExecution20261113.OriginalNativeCompactJointBoundaryClock

namespace KnotHolonomy.ProofExecution20261113.OriginalNativeCompactJointBoundarySlotPrefixTransport

private theorem original_native_joint_row_on_unit_is_continuous_interior_disk
    {K : Representative} (G : IntrinsicGenerator K) (A B : SmoothConnection K)
    (z : ℂ) (hzlt : ‖z‖ < 1) (δ : ℝ) (hδ : δ ∈ Icc (0 : ℝ) 1) :
    ContinuousOn (originalEndpointDuhamelRow G A B z hzlt.le δ) (Icc (0:ℝ) 1) := by
  apply continuousOn_pi.mpr
  intro i
  let H : Matrix2 := intrinsicHolonomyTuple G A z hzlt.le i
  let U : ℝ → Matrix2 := fun t => nativePhysicalSlotPrefixEndpoint (nativeSlot G.tori i) A (t,z)
  let X : ℝ → Matrix2 := physicalCoefficient G.tori B i z
  have hU : Continuous U := continuousOn_univ.mp
    ((the_original_single_slot_has_its_actual_spatial_prefix_endpoint (nativeSlot G.tori i) A).1.continuousOn.comp
      (continuous_id.prodMk continuous_const).continuousOn
      (fun t _ => ⟨mem_univ _,by simpa only [Metric.mem_ball,dist_zero_right] using hzlt⟩))
  have hX : Continuous X := physicalCoefficient_continuous G.tori B i z hzlt.le
  have hConj := nativeJointMatrixConj.continuous.comp hU
  have h1 : Continuous (fun t => (U t)ᴴ * X t) :=
    (matrixLeftMultiplication.continuous.comp hConj).clm_apply hX
  have h2 : Continuous (fun t => ((U t)ᴴ * X t) * U t) :=
    (matrixLeftMultiplication.continuous.comp h1).clm_apply hU
  have h3 : Continuous (fun t => -(H * ((U t)ᴴ * X t * U t))) :=
    (((matrixLeftMultiplication H).continuous.comp h2)).neg
  apply h3.continuousOn.congr
  intro t ht
  unfold originalEndpointDuhamelRow
  have hp : nativeSlotSeamTransport G A z hzlt.le δ i t = U t :=
    (the_actual_prefix_inside_the_unit_time_is_its_native_signed_slot_transport
      G A i z hzlt.le δ t hδ ht).symm
  exact congrArg (fun W : Matrix2 => -(H * (Wᴴ * X t * W))) hp

private theorem original_native_disk_integrand_has_actual_ordered_direction
    {K : Representative} (G : IntrinsicGenerator K) (A B : SmoothConnection K)
    (z : ℂ) (hzlt : ‖z‖ < 1) (δ : ℝ) (hδ : 0 < δ) (hη : δ < G.tori.eta)
    (hSmall : δ ≤ 1 / 4) :
    HasDerivAt (fun s : ℝ => intrinsicIntegrand G (affineLine A B s) z)
      (G.disk_density.density z * (∫ t in (0:ℝ)..1, nativeJointScalarRead G A B z hzlt.le δ t)) 0 := by
  let V : ℝ → Fin G.arity → SU2 := fun s => intrinsicHolonomyTuple G (affineLine A B s) z hzlt.le
  let M : ℝ → Fin G.arity → Matrix2 := fun s j => (V s j : Matrix2)
  let φ := nativeJointProfile G
  let D := actualOriginalDiskDuhamelInsertions G A B z hzlt.le
  have hM : HasDerivAt M D 0 :=
    the_original_joint_disk_direction_is_its_actual_ordered_insertions G A B z hzlt.le
  have hStart : M 0 = fun j => (intrinsicHolonomyTuple G A z hzlt.le j : Matrix2) := by
    change (fun j => (intrinsicHolonomyTuple G (affineLine A B 0) z hzlt.le j : Matrix2)) = _
    rw [native_affine_line_at_zero]
  have hφ : HasFDerivAt φ.scalar (fderiv ℝ φ.scalar (M 0)) (M 0) :=
    ((φ.smooth.contDiffAt.differentiableAt (by simp))).hasFDerivAt
  have hVal := (hφ.comp_hasDerivAt (0 : ℝ) hM).const_mul (G.disk_density.density z)
  have hPath : (fun s : ℝ => G.disk_density.density z * φ.scalar (M s)) =
      fun s : ℝ => intrinsicIntegrand G (affineLine A B s) z := by
    funext s
    rw [intrinsicIntegrand,dite_eq_left hzlt.le]
    have h0 : |(0 : ℝ)| < δ := by simpa only [abs_zero] using hδ
    exact congrArg (fun r : ℝ => G.disk_density.density z * r)
      (the_original_joint_class_has_its_actual_summed_signed_overlap
        G (affineLine A B s) B z hzlt.le δ hδ hη hSmall 0 h0).2.1
  have hδUnit : δ ∈ Icc (0 : ℝ) 1 := ⟨hδ.le,by linarith⟩
  have hInt := original_native_joint_endpoint_integral_is_its_actual_ordered_scalar_read
    G A B z hzlt.le δ hδUnit (original_native_joint_row_on_unit_is_continuous_interior_disk G A B z hzlt δ hδUnit)
  rw [intervalIntegral.integral_of_le zero_le_one,← integral_Icc_eq_integral_Ioc]
  change HasDerivAt (fun s : ℝ => intrinsicIntegrand G (affineLine A B s) z)
    (G.disk_density.density z * (∫ t in Icc (0 : ℝ) 1, nativeJointScalarRead G A B z hzlt.le δ t)) 0
  rw [← hInt,← hStart,← hPath]
  exact hVal

end KnotHolonomy.ProofExecution20261113.OriginalNativeCompactJointBoundarySlotPrefixTransport

namespace KnotHolonomy.ProofExecution20261113.OriginalNativeCompactJointBoundarySlotPrefixTransport

theorem b2908ExactOriginalNativeJointDiskPointDirection : ∀ {K : Representative} (G : IntrinsicGenerator K) (A B : SmoothConnection K)
    (z : ℂ) (hzlt : ‖z‖ < 1) (δ : ℝ) (hδ : 0 < δ) (hη : δ < G.tori.eta)
    (hSmall : δ ≤ 1 / 4),
    HasDerivAt (fun s : ℝ => intrinsicIntegrand G (affineLine A B s) z)
      (G.disk_density.density z * (∫ t in (0:ℝ)..1, nativeJointScalarRead G A B z hzlt.le δ t)) 0 := original_native_disk_integrand_has_actual_ordered_direction

#print axioms the_original_joint_disk_direction_is_its_actual_ordered_insertions
#print axioms original_native_joint_endpoint_integral_is_its_actual_ordered_scalar_read
#print axioms original_native_joint_row_on_unit_is_continuous_interior_disk
#print axioms original_native_disk_integrand_has_actual_ordered_direction
#print axioms b2908ExactOriginalNativeJointDiskPointDirection

end KnotHolonomy.ProofExecution20261113.OriginalNativeCompactJointBoundarySlotPrefixTransport

namespace KnotHolonomy.ProofExecution20261113.OriginalNativeCompactJointBoundaryClock

/-- Fubini for the one interior bank and the one *summed* signed seam bank.
The density is left signed, and the affine time translation changes neither
the Lebesgue measure nor the compact physical sheet coefficient. -/
theorem actual_signed_clock_product_integral_recovers_disk_weight
    (ρ : ℂ → ℝ) (f : ℝ × ℂ → ℝ) (δ : ℝ) (hδ : 0 < δ) (hSmall : δ ≤ 1 / 4)
    (ζ χ : ℝ → ℝ) (hζ : ContDiff ℝ ∞ ζ) (hχ : ContDiff ℝ ∞ χ)
    (hζSupp : tsupport ζ ⊆ Ioo (-δ) δ)
    (hχSupp : tsupport χ ⊆ Icc (δ / 4) (1 - δ / 4))
    (hPart : ∀ t ∈ Icc (0 : ℝ) 1, χ t + ζ t + ζ (t - 1) = 1)
    (hTime : ∀ z, ρ z ≠ 0 → IntervalIntegrable (fun t => f (t,z)) volume 0 1)
    (hSeam : ∀ z, ρ z ≠ 0 → ∀ t ∈ Ioo (-δ) δ, f (t,z) = f (t+1,z))
    (hIntχ : Integrable (fun x : ℝ × ℂ => (ρ x.2 * f x) * χ x.1)
      ((volume : Measure ℝ).prod (volume : Measure ℂ)))
    (hIntζ : Integrable (fun x : ℝ × ℂ => (ρ x.2 * f x) * ζ x.1)
      ((volume : Measure ℝ).prod (volume : Measure ℂ))) :
    (∫ x : ℝ × ℂ, (ρ x.2 * f x) * χ x.1 + (ρ x.2 * f x) * ζ x.1
      ∂((volume : Measure ℝ).prod (volume : Measure ℂ))) =
      ∫ z : ℂ, ρ z * (∫ t in (0:ℝ)..1, f (t,z)) := by
  have hProd := MeasureTheory.integral_prod_symm _ (hIntχ.add hIntζ)
  change (∫ x : ℝ × ℂ, (ρ x.2 * f x) * χ x.1 + (ρ x.2 * f x) * ζ x.1
      ∂((volume : Measure ℝ).prod (volume : Measure ℂ))) =
    ∫ z : ℂ, ∫ t : ℝ, (ρ z * f (t,z)) * χ t + (ρ z * f (t,z)) * ζ t at hProd
  rw [hProd]
  apply integral_congr_ae
  filter_upwards [hIntχ.prod_left_ae,hIntζ.prod_left_ae] with z hzχ hzζ
  change (∫ t : ℝ, (ρ z * f (t,z)) * χ t + (ρ z * f (t,z)) * ζ t) = _
  by_cases hz : ρ z = 0
  · simp only [hz,zero_mul,add_zero,integral_zero]
  · have hAdd := integral_add hzχ hzζ
    change (∫ t : ℝ, (ρ z * f (t,z)) * χ t + (ρ z * f (t,z)) * ζ t) =
      (∫ t : ℝ, (ρ z * f (t,z)) * χ t) + (∫ t : ℝ, (ρ z * f (t,z)) * ζ t) at hAdd
    rw [hAdd]
    have ht : IntervalIntegrable (fun t => ρ z * f (t,z)) volume 0 1 :=
      (hTime z hz).const_mul _
    have he : ∀ t ∈ Ioo (-δ) δ, ρ z * f (t,z) = ρ z * f (t+1,z) :=
      fun t ht => congrArg (fun u : ℝ => ρ z * u) (hSeam z hz t ht)
    have hs := the_actual_summed_seam_and_interior_integrals_recover_the_original_clock
      δ hδ hSmall ζ χ (fun t => ρ z * f (t,z)) hζ hχ hζSupp hχSupp hPart he ht hzζ
    rw [intervalIntegral.integral_const_mul] at hs
    exact hs.symm

end KnotHolonomy.ProofExecution20261113.OriginalNativeCompactJointBoundaryClock

namespace KnotHolonomy.ProofExecution20261113.OriginalNativeCompactJointBoundaryClock

theorem b2908ExactActualSignedClockFubini : ∀ (ρ : ℂ → ℝ) (f : ℝ × ℂ → ℝ) (δ : ℝ) (hδ : 0 < δ) (hSmall : δ ≤ 1 / 4)
    (ζ χ : ℝ → ℝ) (hζ : ContDiff ℝ ∞ ζ) (hχ : ContDiff ℝ ∞ χ)
    (hζSupp : tsupport ζ ⊆ Ioo (-δ) δ)
    (hχSupp : tsupport χ ⊆ Icc (δ / 4) (1 - δ / 4))
    (hPart : ∀ t ∈ Icc (0 : ℝ) 1, χ t + ζ t + ζ (t - 1) = 1)
    (hTime : ∀ z, ρ z ≠ 0 → IntervalIntegrable (fun t => f (t,z)) volume 0 1)
    (hSeam : ∀ z, ρ z ≠ 0 → ∀ t ∈ Ioo (-δ) δ, f (t,z) = f (t+1,z))
    (hIntχ : Integrable (fun x : ℝ × ℂ => (ρ x.2 * f x) * χ x.1)
      ((volume : Measure ℝ).prod (volume : Measure ℂ)))
    (hIntζ : Integrable (fun x : ℝ × ℂ => (ρ x.2 * f x) * ζ x.1)
      ((volume : Measure ℝ).prod (volume : Measure ℂ))),
    (∫ x : ℝ × ℂ, (ρ x.2 * f x) * χ x.1 + (ρ x.2 * f x) * ζ x.1
      ∂((volume : Measure ℝ).prod (volume : Measure ℂ))) =
      ∫ z : ℂ, ρ z * (∫ t in (0:ℝ)..1, f (t,z)) := actual_signed_clock_product_integral_recovers_disk_weight

#print axioms actual_signed_clock_product_integral_recovers_disk_weight
#print axioms b2908ExactActualSignedClockFubini

end KnotHolonomy.ProofExecution20261113.OriginalNativeCompactJointBoundaryClock

namespace KnotHolonomy.ProofExecution20261113.OriginalNativeCompactJointBoundarySlotPrefixTransport

private theorem actualOriginalPairedTrace_affineCollection {K : Representative} (ν : ℕ)
    (F B : SmoothConnection K) {r : ℕ} (Q : Fin r → SmoothConnection K) (p : Complement K) :
    tracePairingDensity ν (affineConnection F Q (fun _ => 1)) B p =
      tracePairingDensity ν F B p + ∑ j : Fin r, tracePairingDensity ν (Q j) B p := by
  have hEval (v : TangentSpace (𝓡 3) p) :
      (affineConnection F Q (fun _ => 1)).val p v = F.val p v + ∑ j : Fin r, (Q j).val p v := by
    change affineTangentForm (𝓡 3) F.val (fun j => (Q j).val) (fun _ => 1) p v = _
    simp only [affineTangentForm_apply,one_smul]
  let row (V : SmoothConnection K) : ActualPhysicalMatrixRows :=
    fun i => V.val p (patchedConeFrame K (ν : ℝ) 1 p i)
  have hv (V : SmoothConnection K) :
      actualPhysicalRowTest ν B p (row V) = tracePairingDensity ν V B p := by
    rw [actualPhysicalRowTest_apply,tracePairingDensity]
    simp only [row,actualHalfRealTrace_apply,← Finset.mul_sum,neg_mul]
  have ht : row (affineConnection F Q (fun _ => 1)) = row F + ∑ j : Fin r, row (Q j) := by
    funext i
    simp only [row,Pi.add_apply,Finset.sum_apply,hEval]
  calc
    _ = actualPhysicalRowTest ν B p (row F + ∑ j : Fin r, row (Q j)) :=
      (hv (affineConnection F Q (fun _ => 1))).symm.trans
        (congrArg (fun y : ActualPhysicalMatrixRows => actualPhysicalRowTest ν B p y) ht)
    _ = _ := by rw [map_add,map_sum,hv]; simp only [hv]

private theorem actualOriginalJointTori_image_compact {K : Representative}
    (G : IntrinsicGenerator K) (i : Fin G.arity) (R : ℝ) (hR : R < 1) :
    IsCompact (G.tori.q i '' (Icc (-1 : ℝ) 1 ×ˢ Metric.closedBall (0 : ℂ) R)) := by
  apply (isCompact_Icc.prod (isCompact_closedBall (0 : ℂ) R)).image_of_continuousOn
  intro x hx
  have hz : ‖x.2‖ ≤ 1 := ((show ‖x.2‖ ≤ R from by
    simpa only [Metric.mem_closedBall,dist_zero_right] using hx.2).trans hR.le)
  exact (G.tori.smooth_at i x.1 x.2 hz).continuousAt.continuousWithinAt

end KnotHolonomy.ProofExecution20261113.OriginalNativeCompactJointBoundarySlotPrefixTransport

namespace KnotHolonomy.ProofExecution20261113.OriginalNativeCompactJointBoundarySlotPrefixTransport

theorem b2908ExactNativeLinearPairedTraceOfFiniteForm : ∀ {K : Representative} (ν : ℕ)
    (F B : SmoothConnection K) {r : ℕ} (Q : Fin r → SmoothConnection K) (p : Complement K),
    tracePairingDensity ν (affineConnection F Q (fun _ => 1)) B p =
      tracePairingDensity ν F B p + ∑ j : Fin r, tracePairingDensity ν (Q j) B p := actualOriginalPairedTrace_affineCollection

#print axioms actualOriginalPairedTrace_affineCollection
#print axioms actualOriginalJointTori_image_compact
#print axioms b2908ExactNativeLinearPairedTraceOfFiniteForm

end KnotHolonomy.ProofExecution20261113.OriginalNativeCompactJointBoundarySlotPrefixTransport

namespace KnotHolonomy.ProofExecution20261113.OriginalNativeCompactJointBoundarySlotPrefixTransport

private def actualFullNativeJointSignedRow {K : Representative} (G : IntrinsicGenerator K)
    (A B : SmoothConnection K) (δ : ℝ) (x : ℝ × ℂ) : ℝ :=
  if hz : ‖x.2‖ ≤ 1 then nativeJointScalarRead G A B x.2 hz δ x.1 else 0

private theorem actual_integrated_disk_derivative_is_its_full_original_clock
    {K : Representative} (G : IntrinsicGenerator K) (A B : SmoothConnection K)
    (R : ℝ) (hR : R < 1) (hρ : ∀ z, R ≤ ‖z‖ → G.disk_density.density z = 0)
    (δ : ℝ) (hδ : 0 < δ) (hη : δ < G.tori.eta) (hSmall : δ ≤ 1/4) :
    HasDerivAt (fun s : ℝ => intrinsicValue G (affineLine A B s))
      (∫ z : ℂ, G.disk_density.density z * (∫ t in (0:ℝ)..1,
        actualFullNativeJointSignedRow G A B δ (t,z))) 0 := by
  let V : Fin 1 → SmoothConnection K := fun _ => B
  let f (c : Fin 1 → ℝ) := intrinsicValue G (affineConnection A V c)
  let rows (z : ℂ) (c : Fin 1 → ℝ) := intrinsicIntegrand G (affineConnection A V c) z
  let drow (c : Fin 1 → ℝ) (z : ℂ) :=
    if ‖z‖ ≤ 1 then fderiv ℝ (rows z) c else 0
  let J : ℝ →L[ℝ] (Fin 1 → ℝ) :=
    ContinuousLinearMap.pi (fun _ : Fin 1 => ContinuousLinearMap.id ℝ ℝ)
  have hJ0 : J 0 = 0 := map_zero _
  have hJ : HasDerivAt J (J 1) (0 : ℝ) := J.hasFDerivAt.hasDerivAt
  obtain ⟨hRows,hI,hWhole,hRead,hSmooth⟩ :=
    the_same_original_boundary_intrinsic_generator_has_its_actual_integrated_first_variation K G 1 A V
  have hWhole0 : HasFDerivAt f (∫ z : ℂ,drow 0 z) 0 := hWhole 0
  have heOuter : (∫ z : ℂ, drow 0 z) (J 1) = ∫ z : ℂ, drow 0 z (J 1) :=
    (congrArg (fun L : (Fin 1 → ℝ) →L[ℝ] ℝ => L (J 1)) hWhole0.fderiv).symm.trans
      (hRead 0 (J 1))
  have hOuter : HasDerivAt (fun s : ℝ => intrinsicValue G (affineLine A B s))
      ((∫ z : ℂ, drow 0 z) (J 1)) 0 := by
    have hWholeJ : HasFDerivAt f (∫ z : ℂ,drow 0 z) (J 0) := hJ0.symm ▸ hWhole0
    exact hWholeJ.comp_hasDerivAt (0 : ℝ) hJ
  have hPoint : ∀ z : ℂ, drow 0 z (J 1) = G.disk_density.density z *
      (∫ t in (0:ℝ)..1, actualFullNativeJointSignedRow G A B δ (t,z)) := by
    intro z
    have hrow : HasFDerivAt (rows z) (drow 0 z) 0 := hRows 0 z
    have hrowJ : HasFDerivAt (rows z) (drow 0 z) (J 0) := hJ0.symm ▸ hrow
    have hOld : HasDerivAt (fun s : ℝ => intrinsicIntegrand G (affineLine A B s) z)
        (drow 0 z (J 1)) 0 := hrowJ.comp_hasDerivAt (0 : ℝ) hJ
    by_cases hz : G.disk_density.density z = 0
    · have hz0 : (fun s : ℝ => intrinsicIntegrand G (affineLine A B s) z) = fun _ => 0 := by
        funext s
        by_cases h : ‖z‖ ≤ 1 <;> simp [intrinsicIntegrand,h,hz]
      rw [hz0] at hOld
      simpa only [hz,zero_mul] using hOld.unique (hasDerivAt_const 0 (0 : ℝ))
    · have hRz : ‖z‖ < R := lt_of_not_ge (fun h => hz (hρ z h))
      have hz' := hRz.trans hR
      have hnew := original_native_disk_integrand_has_actual_ordered_direction
        G A B z hz' δ hδ hη hSmall
      simpa only [actualFullNativeJointSignedRow,dite_eq_left hz'.le] using hOld.unique hnew
  have he : (∫ z : ℂ, drow 0 z (J 1)) = ∫ z : ℂ, G.disk_density.density z *
      (∫ t in (0:ℝ)..1, actualFullNativeJointSignedRow G A B δ (t,z)) :=
    integral_congr_ae (Filter.Eventually.of_forall hPoint)
  exact (heOuter.trans he) ▸ hOuter

end KnotHolonomy.ProofExecution20261113.OriginalNativeCompactJointBoundarySlotPrefixTransport

namespace KnotHolonomy.ProofExecution20261113.OriginalNativeCompactJointBoundarySlotPrefixTransport

theorem b2908ExactIntegratedOriginalDiskDerivative : ∀ {K : Representative} (G : IntrinsicGenerator K) (A B : SmoothConnection K)
    (R : ℝ) (hR : R < 1) (hρ : ∀ z, R ≤ ‖z‖ → G.disk_density.density z = 0)
    (δ : ℝ) (hδ : 0 < δ) (hη : δ < G.tori.eta) (hSmall : δ ≤ 1/4),
    HasDerivAt (fun s : ℝ => intrinsicValue G (affineLine A B s))
      (∫ z : ℂ, G.disk_density.density z * (∫ t in (0:ℝ)..1,
        actualFullNativeJointSignedRow G A B δ (t,z))) 0 := actual_integrated_disk_derivative_is_its_full_original_clock

#print axioms actual_integrated_disk_derivative_is_its_full_original_clock
#print axioms b2908ExactIntegratedOriginalDiskDerivative

end KnotHolonomy.ProofExecution20261113.OriginalNativeCompactJointBoundarySlotPrefixTransport

open KnotHolonomy.FullContracts20261013.CobordismPerturbations
open KnotHolonomy.Family.KnotComplement (Complement)

namespace KnotHolonomy.ProofExecution20261113.OriginalNativeCompactJointBoundarySlotPrefixTransport

private theorem original_compact_joint_interior_scalar_is_the_sum_of_physical_rows
    {K : Representative} (G : IntrinsicGenerator K) (A B : SmoothConnection K)
    (δ : ℝ) (χ : ℝ → ℝ) (hχ : tsupport χ ⊆ Icc (0 : ℝ) 1) :
    (fun x : ℝ × ℂ => (G.disk_density.density x.2 * actualFullNativeJointSignedRow G A B δ x) * χ x.1) =
      fun x => ∑ i : Fin G.arity, actualInteriorClockOriginalOrderedSlotRow G A B i δ χ x := by
  funext x
  by_cases hz : ‖x.2‖ ≤ 1
  · unfold actualFullNativeJointSignedRow
    rw [dite_eq_left hz]
    by_cases ht : x.1 ∈ Icc (0 : ℝ) 1
    · have hEv (i : Fin G.arity) : actualInteriorClockOriginalOrderedSlotRow G A B i δ χ x =
          (χ x.1 * G.disk_density.density x.2) * nativeOriginalJointOrderedSlotRead G A B i x.2 hz δ x.1 := by
        simp only [actualInteriorClockOriginalOrderedSlotRow,dite_eq_left hz,if_pos ht]
      simp only [hEv,← Finset.mul_sum]
      have hRow :
          nativeJointScalarRead G A B x.2 hz δ x.1 =
            ∑ i : Fin G.arity, nativeOriginalJointOrderedSlotRead G A B i x.2 hz δ x.1 :=
        actual_tuple_derivative_is_the_sum_of_its_single_slot_reads _ _
      rw [hRow]
      ring
    · have h0 : χ x.1 = 0 := image_eq_zero_of_notMem_tsupport (fun h => ht (hχ h))
      simp only [actualInteriorClockOriginalOrderedSlotRow,dite_eq_left hz,if_neg ht,h0,
        Finset.sum_const_zero,mul_zero]
  · simp only [actualFullNativeJointSignedRow,actualInteriorClockOriginalOrderedSlotRow,
      dite_eq_right hz,mul_zero,zero_mul,Finset.sum_const_zero]

private theorem original_compact_joint_one_summed_seam_has_the_same_density
    {K : Representative} (G : IntrinsicGenerator K) (A B : SmoothConnection K)
    (δ : ℝ) (ζ : ℝ → ℝ) :
    (fun x : ℝ × ℂ => (G.disk_density.density x.2 * actualFullNativeJointSignedRow G A B δ x) * ζ x.1) =
      actualLocalizedSignedSeamRow G A B δ ζ false := by
  funext x
  by_cases hz : ‖x.2‖ ≤ 1
  · simp only [actualFullNativeJointSignedRow,actualLocalizedSignedSeamRow,dite_eq_left hz,
      Bool.false_eq_true,if_false]
    ring
  · simp only [actualFullNativeJointSignedRow,actualLocalizedSignedSeamRow,dite_eq_right hz,mul_zero,zero_mul]

def ExpectedActualNativeCompactJointPhysicalGradient : Prop :=
  ∀ {K : Representative} (ν : ℕ), (ν : ℝ) ≠ 0 → ∀ (G : IntrinsicGenerator K)
      (A : SmoothConnection K) (R : ℝ), 0 < R → R < 1 →
      (∀ z : ℂ, ‖z‖ ≤ 1 → R ≤ ‖z‖ → G.disk_density.density z = 0) →
      let C : Set (Complement K) :=
        ⋃ i : Fin G.arity, G.tori.q i '' (Icc (-1 : ℝ) 1 ×ˢ Metric.closedBall (0 : ℂ) R)
      IsCompact C ∧ ∃ F : SmoothConnection K,
        (∀ p ∉ C, ∀ u : TangentSpace (𝓡 3) p, F.val p u = 0) ∧
        HasCompactSupport (originalJointNativeAdjointFrameEnergy ν F) ∧
        Integrable (originalJointNativeAdjointFrameEnergy ν F) (patchedConeMeasure K (ν : ℝ)) ∧
        (∀ p, 0 ≤ originalJointNativeAdjointFrameEnergy ν F p) ∧
        (∀ p, tracePairingDensity ν F F p = originalJointNativeAdjointFrameEnergy ν F p) ∧
        ∀ B : SmoothConnection K,
          Integrable (tracePairingDensity ν F B) (patchedConeMeasure K (ν : ℝ)) ∧
          HasDerivAt (fun s : ℝ => intrinsicValue G (affineLine A B s))
            (∫ p, tracePairingDensity ν F B p ∂patchedConeMeasure K (ν : ℝ)) 0

/-- Actual joint smooth holonomy gradient, summed seam once plus all true
interior slots. Only the positively collared closed-disk density is used. -/
theorem the_original_compact_joint_atom_has_its_actual_smooth_physical_gradient :
    ExpectedActualNativeCompactJointPhysicalGradient := by
  classical
  intro K ν hν G A R hR hR1 hρ C
  let Q : IntrinsicGenerator K :=
    {G with disk_density := originalCompactPhysicalDiskForm G.disk_density R hR1 hρ}
  have hρGlobal (z : ℂ) (hz : R ≤ ‖z‖) : Q.disk_density.density z = 0 :=
    originalCompactPhysicalDiskDensity_zero G.disk_density R hρ z hz
  have hρSmooth : ContDiff ℝ ∞ Q.disk_density.density :=
    originalCompactPhysicalDiskDensity_contDiff G.disk_density R hR1 hρ
  have hρSupp : tsupport Q.disk_density.density ⊆ Metric.closedBall (0 : ℂ) R := by
    apply closure_minimal _ Metric.isClosed_closedBall
    intro z h
    rw [Metric.mem_closedBall,dist_zero_right]
    exact le_of_lt (lt_of_not_ge (fun hh => h (hρGlobal z hh)))
  let δ : ℝ := min (Q.tori.eta/2) (1/8)
  have hδ : 0 < δ := lt_min (by linarith [Q.tori.eta_pos]) (by norm_num)
  have hη : δ < Q.tori.eta :=
    (min_le_left _ _).trans_lt (by linarith [Q.tori.eta_pos])
  have hSmall : δ ≤ 1/4 := (min_le_right _ _).trans (by norm_num)
  have hδUnit : δ ∈ Icc (0:ℝ) 1 := ⟨hδ.le,by linarith⟩
  obtain ⟨ζ,χ,hζ,hχ,hζSupp,hχSupp,hClock⟩ :=
    original_unit_time_has_an_actual_smooth_sum_and_interior_partition δ hδ hSmall
  have hχUnit : tsupport χ ⊆ Icc (0:ℝ) 1 := fun t ht => by
    have hh := hχSupp ht
    exact ⟨by linarith [hh.1],by linarith [hh.2]⟩
  obtain ⟨Fs,hFs,hPairS⟩ := the_native_joint_common_seam_has_its_actual_local_physical_push
    Q A ν hν R hR hR1 hρSmooth hρGlobal δ hδ hη hSmall ζ hζ hζSupp
  choose Fi hFi hPairI using fun i : Fin Q.arity =>
    the_original_interior_clock_slot_has_its_actual_physical_integral ν hν Q A i R δ hR.le hR1
      hδUnit χ hχ hχUnit hρSmooth hρSupp
  let F : SmoothConnection K := affineConnection Fs Fi (fun _ => 1)
  let j : Fin Q.arity := ⟨0,Q.arity_pos⟩
  have hCompact : IsCompact C := by
    apply isCompact_iUnion
    exact fun i => actualOriginalJointTori_image_compact G i R hR1
  have hOff : ∀ p ∉ C, ∀ u : TangentSpace (𝓡 3) p, F.val p u = 0 := by
    intro p hp u
    have h0 : Fs.val p u = 0 := hFs p (fun h => hp (Set.mem_iUnion.mpr ⟨j,h⟩)) u
    have hi (i : Fin Q.arity) : (Fi i).val p u = 0 :=
      hFi i p (fun h => hp (Set.mem_iUnion.mpr ⟨i,h⟩)) u
    change affineTangentForm (𝓡 3) Fs.val (fun i => (Fi i).val) (fun _ => 1) p u = _
    simp only [affineTangentForm_apply,one_smul,h0,hi,Finset.sum_const_zero,add_zero]
  obtain ⟨hESupport,hEnergy,hPositive,hNorm⟩ :=
    actualOriginalCompactPhysicalGradient_has_finite_adjoint_energy ν hν F C hCompact hOff
  refine ⟨hCompact,F,hOff,hESupport,hEnergy,hPositive,hNorm,?_⟩
  intro B
  let fχ : (ℝ × ℂ) → ℝ := fun x => ∑ i : Fin Q.arity, actualInteriorClockOriginalOrderedSlotRow Q A B i δ χ x
  let fζ := actualLocalizedSignedSeamRow Q A B δ ζ false
  let μ := patchedConeMeasure K (ν : ℝ)
  let pχ : (Complement K) → ℝ := fun p => ∑ i : Fin Q.arity, tracePairingDensity ν (Fi i) B p
  let pζ := tracePairingDensity ν Fs B
  have hfχ : Integrable fχ volume := integrable_finsetSum _ (fun i _ => (hPairI i B).1)
  have hfζ : Integrable fζ volume := (hPairS B).2.1
  have hpχ : Integrable pχ μ := integrable_finsetSum _ (fun i _ => (hPairI i B).2.1)
  have hpζ : Integrable pζ μ := (hPairS B).2.2.1
  have hfEqχ := original_compact_joint_interior_scalar_is_the_sum_of_physical_rows Q A B δ χ hχUnit
  have hfEqζ := original_compact_joint_one_summed_seam_has_the_same_density Q A B δ ζ
  have hPf : tracePairingDensity ν F B = fun p => pχ p + pζ p :=
    funext fun p => (actualOriginalPairedTrace_affineCollection ν Fs B Fi p).trans (add_comm _ _)
  have hInt : Integrable (tracePairingDensity ν F B) μ := hPf.symm ▸ hpχ.add hpζ
  have hχTransfer : (∫ x, fχ x) = ∫ p, pχ p ∂μ := by
    dsimp only [fχ,pχ]
    rw [integral_finsetSum _ (fun i _ => (hPairI i B).1),
      integral_finsetSum _ (fun i _ => (hPairI i B).2.1)]
    exact Finset.sum_congr rfl (fun i _ => (hPairI i B).2.2)
  have hζTransfer : (∫ x, fζ x) = ∫ p, pζ p ∂μ := (hPairS B).2.2.2
  have hTransfer : (∫ x, fχ x + fζ x) = ∫ p, tracePairingDensity ν F B p ∂μ := by
    rw [integral_add hfχ hfζ, hχTransfer,hζTransfer,hPf, integral_add hpχ hpζ]

  have hTime (z : ℂ) (hz : Q.disk_density.density z ≠ 0) :
      IntervalIntegrable (fun t => actualFullNativeJointSignedRow Q A B δ (t,z)) volume 0 1 := by
    have hzlt : ‖z‖ < 1 := (lt_of_not_ge (fun hh => hz (hρGlobal z hh))).trans hR1
    have hCont := original_native_joint_row_on_unit_is_continuous_interior_disk Q A B z hzlt δ hδUnit
    let H : Fin Q.arity → Matrix2 := fun i => (intrinsicHolonomyTuple Q A z hzlt.le i : Matrix2)
    let d := fderiv ℝ (nativeJointProfile Q).scalar H
    have hc : ContinuousOn (fun t => actualFullNativeJointSignedRow Q A B δ (t,z)) (Icc (0:ℝ) 1) := by
      refine (d.continuous.comp_continuousOn hCont).congr ?_
      intro t _
      simp only [actualFullNativeJointSignedRow,dite_eq_left hzlt.le]
      rfl
    exact hc.intervalIntegrable_of_Icc zero_le_one
  have hSeam (z : ℂ) (hz : Q.disk_density.density z ≠ 0) (t : ℝ) (ht : t ∈ Ioo (-δ) δ) :
      actualFullNativeJointSignedRow Q A B δ (t,z) =
        actualFullNativeJointSignedRow Q A B δ (t+1,z) := by
    have hz' : ‖z‖ ≤ 1 := (lt_of_not_ge (fun hh => hz (hρGlobal z hh))).le.trans hR1.le
    simpa only [actualFullNativeJointSignedRow,dite_eq_left hz'] using
      (the_original_joint_class_has_its_actual_summed_signed_overlap
        Q A B z hz' δ hδ hη hSmall t (abs_lt.mpr ht)).2.2.2.1
  have hFub := actual_signed_clock_product_integral_recovers_disk_weight
    Q.disk_density.density (actualFullNativeJointSignedRow Q A B δ) δ hδ hSmall ζ χ hζ hχ
    hζSupp hχSupp hClock hTime hSeam (hfEqχ.symm ▸ hfχ) (hfEqζ.symm ▸ hfζ)
  have hFubTransfer : (∫ x : ℝ × ℂ, fχ x + fζ x) =
      ∫ z : ℂ, Q.disk_density.density z * (∫ t in (0:ℝ)..1,
        actualFullNativeJointSignedRow Q A B δ (t,z)) := by
    calc
      _ = ∫ x : ℝ × ℂ, (Q.disk_density.density x.2 * actualFullNativeJointSignedRow Q A B δ x) * χ x.1 +
          (Q.disk_density.density x.2 * actualFullNativeJointSignedRow Q A B δ x) * ζ x.1 :=
        integral_congr_ae (Filter.Eventually.of_forall fun x =>
          congrArg₂ (· + ·) (congrFun hfEqχ x).symm (congrFun hfEqζ x).symm)
      _ = _ := hFub
  have hRate := actual_integrated_disk_derivative_is_its_full_original_clock
    Q A B R hR1 hρGlobal δ hδ hη hSmall
  have hNativeValue : (fun s : ℝ => intrinsicValue Q (affineLine A B s)) =
      fun s : ℝ => intrinsicValue G (affineLine A B s) :=
    funext fun s => originalCompactPhysicalDiskForm_keeps_same_actual_value
      G R hR1 hρ (affineLine A B s)
  have hRateG : HasDerivAt (fun s : ℝ => intrinsicValue G (affineLine A B s))
      (∫ z : ℂ, Q.disk_density.density z * (∫ t in (0:ℝ)..1,
        actualFullNativeJointSignedRow Q A B δ (t,z))) 0 := hNativeValue ▸ hRate
  have hSameCoefficient :
      (∫ z : ℂ, Q.disk_density.density z * (∫ t in (0:ℝ)..1,
        actualFullNativeJointSignedRow Q A B δ (t,z))) =
        ∫ p, tracePairingDensity ν F B p ∂μ :=
    hFubTransfer.symm.trans hTransfer
  exact ⟨hInt,hSameCoefficient ▸ hRateG⟩

#print axioms the_original_compact_joint_atom_has_its_actual_smooth_physical_gradient

end KnotHolonomy.ProofExecution20261113.OriginalNativeCompactJointBoundarySlotPrefixTransport

namespace KnotHolonomy.ProofExecution20261113.OriginalNativeCompactJointBoundarySlotPrefixTransport

theorem b2908ExactOriginalCompactNativePhysicalGradient :
  ∀ {K : Representative} (ν : ℕ), (ν : ℝ) ≠ 0 → ∀ (G : IntrinsicGenerator K)
      (A : SmoothConnection K) (R : ℝ), 0 < R → R < 1 →
      (∀ z : ℂ, ‖z‖ ≤ 1 → R ≤ ‖z‖ → G.disk_density.density z = 0) →
      let C : Set (Complement K) :=
        ⋃ i : Fin G.arity, G.tori.q i '' (Icc (-1 : ℝ) 1 ×ˢ Metric.closedBall (0 : ℂ) R)
      IsCompact C ∧ ∃ F : SmoothConnection K,
        (∀ p ∉ C, ∀ u : TangentSpace (𝓡 3) p, F.val p u = 0) ∧
        HasCompactSupport (originalJointNativeAdjointFrameEnergy ν F) ∧
        Integrable (originalJointNativeAdjointFrameEnergy ν F) (patchedConeMeasure K (ν : ℝ)) ∧
        (∀ p, 0 ≤ originalJointNativeAdjointFrameEnergy ν F p) ∧
        (∀ p, tracePairingDensity ν F F p = originalJointNativeAdjointFrameEnergy ν F p) ∧
        ∀ B : SmoothConnection K,
          Integrable (tracePairingDensity ν F B) (patchedConeMeasure K (ν : ℝ)) ∧
          HasDerivAt (fun s : ℝ => intrinsicValue G (affineLine A B s))
            (∫ p, tracePairingDensity ν F B p ∂patchedConeMeasure K (ν : ℝ)) 0
  := the_original_compact_joint_atom_has_its_actual_smooth_physical_gradient

#print axioms b2908ExactOriginalCompactNativePhysicalGradient

end KnotHolonomy.ProofExecution20261113.OriginalNativeCompactJointBoundarySlotPrefixTransport
