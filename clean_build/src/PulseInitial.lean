import ChartPulse

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2300000
set_option maxRecDepth 10500

open Set Filter Topology MeasureTheory
open scoped BigOperators ContDiff RealInnerProductSpace

namespace Knot036.Chart

open Knot036.Gaussian

private theorem frame_integral (T : Frame4) (y : Plane) (f : Plane → ℝ) :
    (∫ z, f z) = |LinearMap.det T.toLinearEquiv.toLinearMap| * ∫ x, f (y + T x) := by
  let φ : Plane → Plane := fun x => y + T x
  have hφ : ∀ x ∈ (univ : Set Plane),
      HasFDerivWithinAt φ T.toContinuousLinearMap univ x := by
    intro x _
    exact (T.toContinuousLinearMap.hasFDerivAt.const_add y).hasFDerivWithinAt
  have hInj : InjOn φ univ := by
    intro x _ z _ hEq
    exact T.injective (add_left_cancel hEq)
  have hImage : φ '' univ = (univ : Set Plane) := by
    apply Subset.antisymm (subset_univ _)
    intro z _
    refine ⟨T.symm (z - y), mem_univ _, ?_⟩
    change y + T (T.symm (z - y)) = z
    rw [T.apply_symm_apply]
    abel
  have hJac := integral_image_eq_integral_abs_det_fderiv_smul (volume : Measure Plane)
    MeasurableSet.univ hφ hInj f
  simp only [hImage, setIntegral_univ, smul_eq_mul, integral_const_mul, φ] at hJac
  exact hJac

private theorem sqrt_right : Tendsto Real.sqrt (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
  apply tendsto_nhdsWithin_iff.mpr
  have h : ContinuousAt Real.sqrt (0 : ℝ) := Real.continuous_sqrt.continuousAt
  refine ⟨?_, ?_⟩
  · simpa only [Real.sqrt_zero] using (h.continuousWithinAt (s := Ioi 0)).tendsto
  · filter_upwards [show ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t from self_mem_nhdsWithin] with t ht
    exact Real.sqrt_pos.2 ht


theorem pulse_initial (U : Set Plane) (hu : IsOpen U) (R : Plane → Frame4) (b η : Plane → ℝ)
    (p : Plane → WavePoly) (k : Fin 12) (y : Plane) (hy : b y ≠ 0 → y ∈ U)
    (hη : Continuous η) (h0 : η 0 = 1) (hc : HasCompactSupport η)
    (hs : b y ≠ 0 → ∀ x ∈ tsupport η, y + R y x ∈ U)
    (hp : p y 0 = Knot036.Gaussian.initial (unitMass k))
    (r : Plane → Fibre) (hr : ContDiffOn ℝ ∞ r U) :
    Tendsto (fun t => ∫ z in U, inner ℝ (r z) (pulse R b η p t y z))
      (𝓝[>] (0 : ℝ)) (𝓝 (b y * r y k)) := by
  classical
  by_cases hb : b y = 0
  · have hZero : (fun t => ∫ z in U, inner ℝ (r z) (pulse R b η p t y z)) =
        (fun _ => (0 : ℝ)) := by
      funext t
      rw [pulse_centre_zero R b η p t y hb]
      simp only [Pi.zero_apply, inner_zero_right, integral_zero]
    rw [hZero, hb, zero_mul]
    exact tendsto_const_nhds
  let e : Rect ≃ᵐ Plane := MeasurableEquiv.toLp 2 _
  have he : MeasurePreserving e := PiLp.volume_preserving_toLp (Fin 4)
  have heContinuous : Continuous (fun x : Rect => e x) := by
    change Continuous (WithLp.toLp 2 : Rect → Plane)
    fun_prop
  let φ : Plane → Plane := fun x => y + R y x
  have hφ : Continuous φ := continuous_const.add (R y).continuous
  let f (i : Fin 12) (x : Plane) : ℝ := η x * r (φ x) i
  have hf (i : Fin 12) : Continuous (f i) := by
    apply continuous_iff_continuousAt.mpr
    intro x
    by_cases hx : x ∈ tsupport η
    · have hR := hr.continuousOn.continuousAt (hu.mem_nhds (hs hb x hx))
      have hCoord : Continuous (fun a : Fibre => a i) := by fun_prop
      have hRφ : ContinuousAt (fun z => r (φ z)) x := hR.tendsto.comp (hφ.continuousAt (x:=x)).tendsto
      have hC := hCoord.continuousAt.tendsto.comp hRφ.tendsto
      exact hη.continuousAt.mul hC
    · apply (continuousAt_const (y := (0 : ℝ))).congr_of_eventuallyEq
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx] with z hz
      simp only [f, show η z = 0 from hz, zero_mul]
  have hB (i : Fin 12) : ∃ C : ℝ, ∀ x : Plane, |f i x| ≤ C := by
    obtain ⟨C, hC⟩ := hc.exists_bound_of_continuousOn (hf i).continuousOn
    refine ⟨max C 0, fun x => ?_⟩
    by_cases hx : x ∈ tsupport η
    · rw [← Real.norm_eq_abs]
      exact (hC x hx).trans (le_max_left _ _)
    · have hZ : η x = 0 := image_eq_zero_of_notMem_tsupport hx
      simp only [f, hZ, zero_mul, abs_zero, le_max_right]
  choose C hC using hB
  let q (i : Fin 12) (x : Rect) := f i (e x)
  have hq (i : Fin 12) : Continuous (q i) := (hf i).comp heContinuous
  have hDet : |LinearMap.det (R y).toLinearEquiv.toLinearMap| ≠ 0 :=
    abs_ne_zero.mpr ((R y).toLinearEquiv.isUnit_det'.ne_zero)
  have hChange (t : ℝ) (ht : 0 < t) :
      (∫ z in U, inner ℝ (r z) (pulse R b η p t y z)) =
        b y * (∑ i : Fin 12, ∫ x : Rect,
            bundle 5 (fun m => p y m i) (Real.sqrt t) x * q i x) := by
    let g (z : Plane) := inner ℝ (r z) (pulse R b η p t y z)
    let w (x : Plane) := inner ℝ (r (φ x)) (η x • wave (p y) t x)
    have hU : (∫ z in U, g z) = ∫ z, g z := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro z hz
      let x := (R y).symm (z - y)
      have hShift : φ x = z := by
        change y + R y ((R y).symm (z - y)) = z
        rw [(R y).apply_symm_apply]
        abel
      have hx : x ∉ tsupport η := fun h => hz (hShift ▸ hs hb x h)
      have hZ : η x = 0 := image_eq_zero_of_notMem_tsupport hx
      change inner ℝ (r z) (pulse R b η p t y z) = 0
      rw [pulse_at R b η p t ht]
      change inner ℝ (r z) ((b y * volumeFactor (R y)) • (η x • wave (p y) t x)) = 0
      rw [hZ, zero_smul, smul_zero, inner_zero_right]
    have hA : (fun x => g (φ x)) = fun x => (b y * volumeFactor (R y)) * w x := by
      funext x
      dsimp only [g, φ, w]
      rw [pulse_shift R b η p t ht, real_inner_smul_right]
    have hVolume : (∫ z, g z) = b y * ∫ x, w x := by
      rw [frame_integral (R y) y g, hA, integral_const_mul, volumeFactor]
      field_simp [hDet] <;> ring
    have hPoint (x : Rect) : w (e x) =
        ∑ i : Fin 12, bundle 5 (fun m => p y m i) (Real.sqrt t) x * q i x := by
      dsimp only [w]
      rw [real_inner_smul_right, PiLp.inner_apply, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [Real.inner_apply, wave_at]
      change η (e x) * (r (φ (e x)) i * bundle 5 (fun m => p y m i) (Real.sqrt t) x) =
        bundle 5 (fun m => p y m i) (Real.sqrt t) x * (η (e x) * r (φ (e x)) i)
      ring
    calc
      (∫ z in U, g z) = ∫ z, g z := hU
      _ = b y * ∫ x, w x := hVolume
      _ = b y * ∫ x : Rect, w (e x) :=
        congrArg (fun a : ℝ => b y * a) (he.integral_comp e.measurableEmbedding w).symm
      _ = b y * ∫ x : Rect, ∑ i : Fin 12, bundle 5 (fun m => p y m i) (Real.sqrt t) x * q i x :=
        congrArg (fun a : ℝ => b y * a) (integral_congr_ae (ae_of_all _ hPoint))
      _ = _ := congrArg (fun a : ℝ => b y * a) (integral_finsetSum Finset.univ (fun i _ =>
        integrable_bundle_mul 5 (fun m => p y m i) _ (Real.sqrt_pos.2 ht) (q i) (C i)
          (hq i).aestronglyMeasurable (fun x => hC i (e x))))

  let L (i : Fin 12) := (4 * Real.pi) ^ 2 * unitMass k i * q i 0
  have hTerm (i : Fin 12) : Tendsto
      (fun t => ∫ x : Rect, bundle 5 (fun m => p y m i) (Real.sqrt t) x * q i x)
      (𝓝[>] (0 : ℝ)) (𝓝 (L i)) := by
    have hInit : p y 0 i = MvPolynomial.C (unitMass k i) := congrFun hp i
    have hP := tendsto_bundle_mul 5 (fun m => p y m i) (unitMass k i) hInit (q i) (C i)
      (hq i).aestronglyMeasurable (fun x => hC i (e x)) (hq i).continuousAt
    exact hP.comp sqrt_right
  have hSum : ∑ i, L i = r y k := by
    rw [Finset.sum_eq_single k]
    · have hMassNe : ((4 * Real.pi) ^ 2 : ℝ) ≠ 0 := by positivity
      simp only [L, unitMass, ite_true, mul_inv_cancel₀ hMassNe, one_mul]
      change η (e 0) * r (φ (e 0)) k = r y k
      rw [show e 0 = 0 from rfl, h0]
      simp only [φ, map_zero, add_zero, one_mul]
    · intro i _ hi
      simp only [L, unitMass, if_neg hi, mul_zero, zero_mul]
    · intro he'
      exact (he' (Finset.mem_univ k)).elim
  have hT := (tendsto_finsetSum (Finset.univ : Finset (Fin 12)) (fun i _ => hTerm i)).const_mul (b y)
  rw [hSum] at hT
  apply hT.congr'
  filter_upwards [show ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t from self_mem_nhdsWithin] with t ht
  exact (hChange t ht).symm

#print axioms pulse_initial


end Knot036.Chart
end
