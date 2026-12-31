import KnotHolonomy.FullContracts20261013.FloerPerturbations
import KnotHolonomy.Dots.Development.FlatCorrespondence.DiagonalExponentialCalculus
import KnotHolonomy.Family.SU2NormalForm
import KnotHolonomy.Dots.Development.SphereIntegration.ComplementChart
import KnotHolonomy.Dots.Development.ReferenceConnection.Pullback
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option debug.skipKernelTC false
open scoped ContDiff Manifold Matrix Matrix.Norms.Elementwise unitInterval Topology
open Set Function Filter Bundle Manifold MeasureTheory
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.BoundaryTransport
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Dots.Development.HolonomyPerturbation
open KnotHolonomy.Dots.Development.FlatCorrespondence
open KnotHolonomy.Dots.Development.ReferenceConnection
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Family
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013.FloerPerturbations
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
attribute [local instance] LieRing.ofAssociativeRing

namespace KnotHolonomy.ProofExecution20261113.OriginalBoundaryLocalTorusDetectsItsActualSecondVariation

/-- Zero in exactly the ambient smooth connection carrier of the original
density contract, with no weighted or cone-bound assumption. -/
def originalZero (K : Representative) : SmoothConnection K :=
  ⟨fun _ => 0, fun _ _ => by simpa using su2.zero_mem,
    by change ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
          (fun _ : TangentBundle (𝓡 3) (Complement K) => (0 : Matrix2))
       exact contMDiff_const⟩

/-- The real trace of the one actual matrix coordinate, not a local
choice of an axis nor an abstract class function extension axiom. -/
def meridianTraceClass : IntrinsicClassFunction 1 where
  scalar := fun U => (Matrix.trace (U 0 : Matrix2)).re
  smooth := by
    intro n p hp
    have h0 : ContDiff ℝ ∞ (fun x => (p x 0 : Matrix2)) :=
      (contDiff_apply ℝ Matrix2 (0 : Fin 1)).comp hp
    have h1 (i : Fin 2) : ContDiff ℝ ∞ (fun x => (p x 0 : Matrix2) i i) :=
      (contDiff_apply_apply ℝ ℂ i i).comp h0
    have ht : ContDiff ℝ ∞ (fun x => Matrix.trace (p x 0 : Matrix2)) := by
      simpa only [Matrix.trace_fin_two] using (h1 0).add (h1 1)
    exact Complex.reCLM.contDiff.comp ht
  invariant := by
    intro g U
    change ((g * U 0 * g⁻¹ : SU2) : Matrix2).trace.re = (U 0 : Matrix2).trace.re
    have he := KnotHolonomy.Family.SU2NormalForm.trace_conjugate g⁻¹ (U 0)
    exact congrArg Complex.re (by simpa only [inv_inv] using he)

def traceDiskTorus {K : Representative} (T : IntrinsicTori K 1)
    (δ : IntrinsicDiskForm) : IntrinsicGenerator K :=
  ⟨1, by decide, T, meridianTraceClass, δ⟩

/-- Exact negative sign from the original nonflat native ODE. -/
theorem actual_constant_meridian_coefficient_endpoint
    (B : MatrixTimePath) (hB : ∀ t, B t ∈ su2) (s : ℝ)
    (he : ∀ t, B t = s • H) :
    (nonflatMatrixHolonomy B hB : Matrix2) =
      (SU2Characters.meridian (-s) : Matrix2) := by
  let U : ℝ → Matrix2 := fun t => (SU2Characters.meridian (-s * t) : Matrix2)
  have h0 : U 0 = 1 := by
    simp [U, meridian_zero]
  have h1 (t : ℝ) (_ : t ∈ Icc (0 : ℝ) 1) :
      HasDerivWithinAt U (-(matrixTimeExtend B t * U t)) (Icc (0 : ℝ) 1) t := by
    have hh : HasDerivAt (fun x : ℝ => -s * x) (-s) t := by
      simpa using (hasDerivAt_id t).const_mul (-s)
    have hc := (meridianMatrix_hasDerivAt (-s * t)).scomp t hh
    have hBt : matrixTimeExtend B t = s • H := he _
    have hs : (-(matrixTimeExtend B t * U t)) = (-s) • (H * U t) := by
      rw [hBt, Matrix.smul_mul, neg_smul]
    rw [hs]
    exact hc.hasDerivWithinAt
  have h := nonflatMatrixTransport_unique B hB U h0 h1 (t := 1) (by norm_num)
  change nonflatMatrixTransport B hB 1 = _
  rw [← h]
  simp [U]

private theorem originalZero_affineLine_value {K : Representative}
    (V : SmoothConnection K) (a : ℝ) (p : Complement K) (u : TangentSpace (𝓡 3) p) :
    (affineLine (originalZero K) V a).val p u = a • V.val p u := by
  change affineTangentForm (𝓡 3) (originalZero K).val
    (fun _ : Fin 1 => V.val) (fun _ => a) p u = _
  rw [affineTangentForm_apply]
  simp [originalZero, Fin.sum_univ_one]

theorem actual_arity_one_meridian_line_is_the_normalized_native_trace
    {K : Representative} (T : IntrinsicTori K 1) (δ : IntrinsicDiskForm)
    (V : SmoothConnection K)
    (hV : ∀ (z : ℂ) (_ : ‖z‖ ≤ 1) (t : ℝ),
      V.val (T.curve 0 z t) (realCurveTangent (𝓡 3) (T.curve 0 z) t) = H) :
    (∀ (a : ℝ) (z : ℂ) (hz : ‖z‖ ≤ 1) (i : Fin (traceDiskTorus T δ).arity),
      (intrinsicHolonomyTuple (traceDiskTorus T δ)
        (affineLine (originalZero K) V a) z hz i : Matrix2) =
        (SU2Characters.meridian (-a) : Matrix2)) ∧
    (∀ a : ℝ, intrinsicValue (traceDiskTorus T δ) (affineLine (originalZero K) V a) =
      2 * Real.cos a) ∧
    HasDerivAt
      (deriv (fun a : ℝ => intrinsicValue (traceDiskTorus T δ) (affineLine (originalZero K) V a)))
      (-2) 0 := by
  let G := traceDiskTorus T δ
  let A := fun a => affineLine (originalZero K) V a
  let i₀ : Fin G.arity := ⟨0, by change 0 < 1; decide⟩
  have hh (a : ℝ) (z : ℂ) (hz : ‖z‖ ≤ 1) (i : Fin G.arity) :
      (intrinsicHolonomyTuple G (A a) z hz i : Matrix2) =
        (SU2Characters.meridian (-a) : Matrix2) := by
    have hi : i = i₀ := by
      apply Fin.ext
      change i.val = 0
      have hlt : i.val < 1 := i.isLt
      omega
    rw [hi]
    unfold intrinsicHolonomyTuple curveHolonomy
    apply actual_constant_meridian_coefficient_endpoint
    intro t
    rw [curveCoefficientPath_apply, originalZero_affineLine_value]
    exact congrArg (fun M : Matrix2 => a • M) (hV z hz t)
  have hval (a : ℝ) : intrinsicValue G (A a) = 2 * Real.cos a := by
    have hs : intrinsicIntegrand G (A a) =
        (Metric.closedBall (0 : ℂ) 1).indicator (fun z => δ.density z * (2 * Real.cos a)) := by
      funext z
      by_cases hz : ‖z‖ ≤ 1
      · have hz' : z ∈ Metric.closedBall (0 : ℂ) 1 := by
          simpa only [Metric.mem_closedBall, dist_zero_right] using hz
        rw [intrinsicIntegrand, dif_pos hz, Set.indicator_of_mem hz']
        change δ.density z * (Matrix.trace (intrinsicHolonomyTuple G (A a) z hz i₀ : Matrix2)).re = _
        rw [hh a z hz i₀, SU2Characters.meridian_coe]
        have htrace : (SU2Characters.meridianMatrix (-a)).trace.re = 2 * Real.cos a := by
          simpa only [Complex.ofReal_re, Real.cos_neg] using
            congrArg Complex.re (SU2Characters.meridianMatrix_trace (-a))
        rw [htrace]
      · have hz' : z ∉ Metric.closedBall (0 : ℂ) 1 := by
          simpa only [Metric.mem_closedBall, dist_zero_right] using hz
        simp only [intrinsicIntegrand, dif_neg hz, Set.indicator_of_notMem hz']
    rw [intrinsicValue, hs, integral_indicator Metric.isClosed_closedBall.measurableSet,
      integral_mul_const, δ.normalized, one_mul]
  refine ⟨hh, hval, ?_⟩
  have hv : (fun a : ℝ => intrinsicValue G (A a)) = (fun a => 2 * Real.cos a) := funext hval
  change HasDerivAt (deriv (fun a : ℝ => intrinsicValue G (A a))) (-2) 0
  rw [hv]
  have hd : deriv (fun a : ℝ => 2 * Real.cos a) = (fun a => (-2) * Real.sin a) := by
    funext a
    have he : HasDerivAt (fun x : ℝ => 2 * Real.cos x) ((-2) * Real.sin a) a := by
      convert (Real.hasDerivAt_cos a).const_mul (2 : ℝ) using 1 <;> ring
    exact he.deriv
  rw [hd]
  simpa using (Real.hasDerivAt_sin 0).const_mul (-2 : ℝ)


example : ∀ (B : MatrixTimePath) (hB : ∀ t, B t ∈ su2) (s : ℝ),
    (∀ t, B t = s • H) →
    (nonflatMatrixHolonomy B hB : Matrix2) =
      (SU2Characters.meridian (-s) : Matrix2) := actual_constant_meridian_coefficient_endpoint

example : ∀ {K : Representative} (T : IntrinsicTori K 1) (δ : IntrinsicDiskForm)
    (V : SmoothConnection K),
    (∀ (z : ℂ) (_ : ‖z‖ ≤ 1) (t : ℝ),
      V.val (T.curve 0 z t) (realCurveTangent (𝓡 3) (T.curve 0 z) t) = H) →
    (∀ (a : ℝ) (z : ℂ) (hz : ‖z‖ ≤ 1) (i : Fin (traceDiskTorus T δ).arity),
      (intrinsicHolonomyTuple (traceDiskTorus T δ)
        (affineLine (originalZero K) V a) z hz i : Matrix2) =
        (SU2Characters.meridian (-a) : Matrix2)) ∧
    (∀ a : ℝ, intrinsicValue (traceDiskTorus T δ) (affineLine (originalZero K) V a) =
      2 * Real.cos a) ∧
    HasDerivAt
      (deriv (fun a : ℝ => intrinsicValue (traceDiskTorus T δ) (affineLine (originalZero K) V a)))
      (-2) 0 := @actual_arity_one_meridian_line_is_the_normalized_native_trace

#print axioms actual_constant_meridian_coefficient_endpoint
#print axioms actual_arity_one_meridian_line_is_the_normalized_native_trace

end KnotHolonomy.ProofExecution20261113.OriginalBoundaryLocalTorusDetectsItsActualSecondVariation


namespace KnotHolonomy.ProofExecution20261113.OriginalBoundaryLocalTorusDetectsItsActualSecondVariation

/-- Explicit unit-thickness arity-one open torus in the original coordinate
model. The source still uses the genuine (real, complex)-valued parameters. -/
private def radialRead : (ℝ × ℂ) →L[ℝ] ℝ :=
  Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)

private def verticalRead : (ℝ × ℂ) →L[ℝ] ℝ :=
  Complex.imCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)

private def phaseRead : (ℝ × ℂ) →L[ℝ] ℝ :=
  (2 * Real.pi) • ContinuousLinearMap.fst ℝ ℝ ℂ

private def meridianRadius (v : ℝ × ℂ) : ℝ := 2 + radialRead v

def trueEuclideanTorus (v : ℝ × ℂ) : R3 :=
  ![meridianRadius v * Real.cos (phaseRead v),
    meridianRadius v * Real.sin (phaseRead v), verticalRead v]

private theorem meridianRadius_pos (t : ℝ) (z : ℂ) (hz : ‖z‖ ≤ 1) :
    0 < meridianRadius (t,z) := by
  have h : |z.re| ≤ 1 := (Complex.abs_re_le_norm z).trans hz
  change 0 < 2 + z.re
  have hz' := (abs_le.mp h).1
  linarith

private theorem torusRadiusBounds (t : ℝ) (z : ℂ) (hz : ‖z‖ ≤ 1) :
    1 ≤ meridianRadius (t,z) ∧ meridianRadius (t,z) ≤ 3 := by
  have h : |z.re| ≤ 1 := (Complex.abs_re_le_norm z).trans hz
  change 1 ≤ 2 + z.re ∧ 2 + z.re ≤ 3
  exact ⟨by linarith [(abs_le.mp h).1], by linarith [(abs_le.mp h).2]⟩

theorem true_euclidean_torus_has_full_smooth_periodic_native_radius :
    ContDiff ℝ ∞ trueEuclideanTorus ∧
    (∀ t : ℝ, ∀ z : ℂ, trueEuclideanTorus (t+1,z) = trueEuclideanTorus (t,z)) ∧
    ∀ (t : ℝ) (z : ℂ), ‖z‖ ≤ 1 → ‖trueEuclideanTorus (t,z)‖ ≤ 3 := by
  have hr : ContDiff ℝ ∞ meridianRadius := contDiff_const.add radialRead.contDiff
  refine ⟨?_,?_,?_⟩
  · apply contDiff_pi.mpr
    intro i
    fin_cases i
    · exact hr.mul phaseRead.contDiff.cos
    · exact hr.mul phaseRead.contDiff.sin
    · exact verticalRead.contDiff
  · intro t z
    have he : phaseRead (t+1,z) = phaseRead (t,z) + 2 * Real.pi := by
      change (2 * Real.pi) * (t + 1) = (2 * Real.pi) * t + 2 * Real.pi
      ring
    have hm : meridianRadius (t+1,z) = meridianRadius (t,z) := rfl
    have hv : verticalRead (t+1,z) = verticalRead (t,z) := rfl
    rw [trueEuclideanTorus, trueEuclideanTorus, he, hm, hv,
      Real.cos_add_two_pi, Real.sin_add_two_pi]
  · intro t z hz
    have h1 := torusRadiusBounds t z hz
    have hr' : |meridianRadius (t,z)| ≤ 3 := by
      rw [abs_of_nonneg (by linarith [h1.1])]
      exact h1.2
    apply (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 3)).2
    intro i
    fin_cases i
    · change |meridianRadius (t,z) * Real.cos (phaseRead (t,z))| ≤ 3
      rw [abs_mul]
      calc
        |meridianRadius (t,z)| * |Real.cos (phaseRead (t,z))| ≤ 3 * 1 :=
          mul_le_mul hr' (Real.abs_cos_le_one _) (abs_nonneg _) (by norm_num)
        _ = 3 := by ring
    · change |meridianRadius (t,z) * Real.sin (phaseRead (t,z))| ≤ 3
      rw [abs_mul]
      calc
        |meridianRadius (t,z)| * |Real.sin (phaseRead (t,z))| ≤ 3 * 1 :=
          mul_le_mul hr' (Real.abs_sin_le_one _) (abs_nonneg _) (by norm_num)
        _ = 3 := by ring
    · change |z.im| ≤ 3
      exact (Complex.abs_im_le_norm z).trans (hz.trans (by norm_num))

private def torusLinearization (p : ℝ × ℂ) : (ℝ × ℂ) →L[ℝ] R3 :=
  ContinuousLinearMap.pi
    ![Real.cos (phaseRead p) • radialRead -
        (meridianRadius p * Real.sin (phaseRead p)) • phaseRead,
      Real.sin (phaseRead p) • radialRead +
        (meridianRadius p * Real.cos (phaseRead p)) • phaseRead,
      verticalRead]

theorem true_euclidean_torus_has_actual_three_column_derivative (p : ℝ × ℂ) :
    HasFDerivAt trueEuclideanTorus (torusLinearization p) p := by
  have hr : HasFDerivAt meridianRadius radialRead p := radialRead.hasFDerivAt.const_add 2
  have hc := phaseRead.hasFDerivAt (x := p)
  apply hasFDerivAt_pi.2
  intro i
  fin_cases i
  · have h := hr.mul hc.cos
    convert h using 1 <;>
      first | rfl | (apply ContinuousLinearMap.ext; intro d; simp [torusLinearization]; ring)
  · have h := hr.mul hc.sin
    convert h using 1 <;>
      first | rfl | (apply ContinuousLinearMap.ext; intro d; simp [torusLinearization]; ring)
  · exact verticalRead.hasFDerivAt

theorem true_euclidean_torus_has_actual_injective_derivative
    (t : ℝ) (z : ℂ) (hz : ‖z‖ ≤ 1) :
    Function.Injective (fderiv ℝ trueEuclideanTorus (t,z)) := by
  let p := (t,z)
  rw [(true_euclidean_torus_has_actual_three_column_derivative p).fderiv]
  intro u w hu
  let d : ℝ × ℂ := u - w
  have hn : torusLinearization p d = 0 := by
    change torusLinearization p (u - w) = 0
    rw [map_sub, hu, sub_self]
  let c := Real.cos (phaseRead p)
  let s := Real.sin (phaseRead p)
  let r := meridianRadius p
  have h0 : c * radialRead d - (r * s) * phaseRead d = 0 := by
    have he := congrFun hn 0
    simpa [torusLinearization, c, r, s] using he
  have h1 : s * radialRead d + (r * c) * phaseRead d = 0 := by
    have he := congrFun hn 1
    simpa [torusLinearization, c, r, s] using he
  have h2 : verticalRead d = 0 := by
    have he := congrFun hn 2
    simpa [torusLinearization] using he
  have hcs : c^2 + s^2 = 1 := Real.cos_sq_add_sin_sq _
  have hrad : radialRead d = 0 := by
    calc
      radialRead d = (c^2+s^2) * radialRead d := by rw [hcs, one_mul]
      _ = c * (c * radialRead d - (r * s) * phaseRead d) +
          s * (s * radialRead d + (r * c) * phaseRead d) := by ring
      _ = 0 := by rw [h0,h1,mul_zero,mul_zero,add_zero]
  have hph : r * phaseRead d = 0 := by
    calc
      r * phaseRead d = (c^2+s^2) * (r * phaseRead d) := by rw [hcs,one_mul]
      _ = c * (s * radialRead d + (r * c) * phaseRead d) -
          s * (c * radialRead d - (r * s) * phaseRead d) := by ring
      _ = 0 := by rw [h0,h1,mul_zero,mul_zero,sub_zero]
  have hr : r ≠ 0 := (meridianRadius_pos t z hz).ne'
  have hph' : phaseRead d = 0 := (mul_eq_zero.mp hph).resolve_left hr
  have ht : d.1 = 0 := by
    change (2 * Real.pi) * d.1 = 0 at hph'
    exact (mul_eq_zero.mp hph').resolve_left (by positivity)
  have hz0 : d.2 = 0 := by
    apply Complex.ext
    · exact hrad
    · exact h2
  exact sub_eq_zero.mp (Prod.ext ht hz0 : d = 0)


example : ContDiff ℝ ∞ trueEuclideanTorus ∧
    (∀ t : ℝ, ∀ z : ℂ, trueEuclideanTorus (t+1,z) = trueEuclideanTorus (t,z)) ∧
    ∀ (t : ℝ) (z : ℂ), ‖z‖ ≤ 1 → ‖trueEuclideanTorus (t,z)‖ ≤ 3 := true_euclidean_torus_has_full_smooth_periodic_native_radius

example : ∀ (t : ℝ) (z : ℂ), ‖z‖ ≤ 1 →
    Function.Injective (fderiv ℝ trueEuclideanTorus (t,z)) := true_euclidean_torus_has_actual_injective_derivative

#print axioms true_euclidean_torus_has_full_smooth_periodic_native_radius
#print axioms true_euclidean_torus_has_actual_three_column_derivative
#print axioms true_euclidean_torus_has_actual_injective_derivative

end KnotHolonomy.ProofExecution20261113.OriginalBoundaryLocalTorusDetectsItsActualSecondVariation


namespace KnotHolonomy.ProofExecution20261113.OriginalBoundaryLocalTorusDetectsItsActualSecondVariation

/-- Genuine compact image avoidance in the original global complement
coordinates, not an arbitrary small-chart assumption. -/
theorem actual_open_complement_coordinates_have_a_closed_ball_off_any_compact
    (K : Representative) (z₀ : Circle) (C : Set (Complement K)) (hC : IsCompact C) :
    ∃ (x : R3) (r : ℝ), 0 < r ∧
      Metric.closedBall x r ⊆ (complementCoordinateOpen K z₀ : Set R3) \
        (complementCoordinates K z₀ '' C) := by
  let O : Set R3 := complementCoordinateOpen K z₀
  let D := complementCoordinates K z₀ '' C
  have hD : IsCompact D := complementCoordinates_image_compact K z₀ hC
  have hO : IsOpen O := (complementCoordinateOpen K z₀).isOpen
  have hDo : D ⊆ O := by
    rintro x ⟨q,_,rfl⟩
    exact complementCoordinates_mem K z₀ q
  have hne : O.Nonempty := by
    obtain ⟨p⟩ := complement_nonempty K
    exact ⟨complementCoordinates K z₀ p, complementCoordinates_mem K z₀ p⟩
  have hxx : (O \ D).Nonempty := by
    by_contra h
    have hoD : O ⊆ D := by
      intro x hx
      by_contra h'
      exact h ⟨x,hx,h'⟩
    have he : O = D := Subset.antisymm hoD hDo
    have hc : IsCompact O := he.symm ▸ hD
    rcases isClopen_iff.mp ⟨hc.isClosed,hO⟩ with h0 | h1
    · exact hne.ne_empty h0
    · exact hc.ne_univ h1
  obtain ⟨x,hx⟩ := hxx
  have hOD : IsOpen (O \ D) := by
    change IsOpen (O ∩ Dᶜ)
    exact hO.inter hD.isClosed.isOpen_compl
  obtain ⟨r,hr,hsub⟩ := Metric.isOpen_iff.mp hOD x hx
  refine ⟨x,r/2,by positivity,?_⟩
  exact (Metric.closedBall_subset_ball (by linarith)).trans hsub

def placedTorus (x : R3) (ε : ℝ) (p : ℝ × ℂ) : R3 :=
  x + ε • trueEuclideanTorus p

private theorem placedTorus_contDiff (x : R3) (ε : ℝ) :
    ContDiff ℝ ∞ (placedTorus x ε) := by
  unfold placedTorus
  apply contDiff_const.add
  exact ContDiff.const_smul ε true_euclidean_torus_has_full_smooth_periodic_native_radius.1

theorem placed_torus_is_in_actual_closed_coordinate_ball (x : R3) {ε : ℝ} (hε : 0 < ε)
    (t : ℝ) (z : ℂ) (hz : ‖z‖ ≤ 1) :
    placedTorus x ε (t,z) ∈ Metric.closedBall x (3*ε) := by
  rw [Metric.mem_closedBall, dist_eq_norm]
  have h := true_euclidean_torus_has_full_smooth_periodic_native_radius.2.2 t z hz
  have e : x + ε • trueEuclideanTorus (t,z) - x = ε • trueEuclideanTorus (t,z) := by abel
  rw [placedTorus, e, norm_smul, Real.norm_eq_abs, abs_of_pos hε]
  calc
    ε * ‖trueEuclideanTorus (t,z)‖ ≤ ε * 3 := mul_le_mul_of_nonneg_left h hε.le
    _ = 3 * ε := mul_comm _ _

private theorem placedTorus_has_derivative (x : R3) (ε : ℝ) (p : ℝ × ℂ) :
    HasFDerivAt (placedTorus x ε) (ε • torusLinearization p) p :=
  ((true_euclidean_torus_has_actual_three_column_derivative p).const_smul ε).const_add x

private theorem placedTorus_fderiv_injective (x : R3) {ε : ℝ} (hε : 0 < ε)
    (t : ℝ) (z : ℂ) (hz : ‖z‖ ≤ 1) :
    Function.Injective (fderiv ℝ (placedTorus x ε) (t,z)) := by
  have hi := true_euclidean_torus_has_actual_injective_derivative t z hz
  rw [(true_euclidean_torus_has_actual_three_column_derivative (t,z)).fderiv] at hi
  rw [(placedTorus_has_derivative x ε (t,z)).fderiv]
  intro u v huv
  apply hi
  have h0 := congrArg (fun w : R3 => ε⁻¹ • w) huv
  simpa only [ContinuousLinearMap.smul_apply,smul_smul,inv_mul_cancel₀ hε.ne',one_smul] using h0

section OriginalLifting
variable (K : Representative) (z₀ : Circle) (x : R3) (ε : ℝ)
local notation "O" => complementCoordinateOpen K z₀
local notation "γ" => placedTorus x ε

private def placedTorusToOpen (p : ℝ × ℂ) : O := by
  classical
  exact if hp : γ p ∈ O then ⟨γ p,hp⟩ else
    complementCoordinateDiffeomorph K z₀ (chosenPoint K)

def originalLocalTorusMap (p : ℝ × ℂ) : Complement K :=
  (complementCoordinateDiffeomorph K z₀).symm (placedTorusToOpen K z₀ x ε p)

private theorem placedTorusToOpen_coe (p : ℝ × ℂ) (hp : γ p ∈ O) :
    (placedTorusToOpen K z₀ x ε p : R3) = γ p := by
  simp only [placedTorusToOpen, dif_pos hp]

private theorem original_torus_native_chart_read (p : ℝ × ℂ) (hp : γ p ∈ O) :
    complementCoordinates K z₀ (originalLocalTorusMap K z₀ x ε p) = γ p := by
  let e := complementCoordinateDiffeomorph K z₀
  change (e (e.symm _):R3) = γ p
  rw [e.apply_symm_apply]
  exact placedTorusToOpen_coe K z₀ x ε p hp

private theorem originalLocalTorusMap_contMDiffAt (p : ℝ × ℂ) (hp : γ p ∈ O) :
    ContMDiffAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (originalLocalTorusMap K z₀ x ε) p := by
  have hO : ∀ᶠ a in 𝓝 p, γ a ∈ O :=
    (placedTorus_contDiff x ε).continuous.continuousAt.eventually
      ((complementCoordinateOpen K z₀).isOpen.mem_nhds hp)
  have hEq : Subtype.val ∘ placedTorusToOpen K z₀ x ε =ᶠ[𝓝 p] γ :=
    hO.mono (fun q hq => placedTorusToOpen_coe K z₀ x ε q hq)
  have hA : ContMDiffAt 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, R3) ∞
      (Subtype.val ∘ placedTorusToOpen K z₀ x ε) p :=
    (placedTorus_contDiff x ε).contMDiff.contMDiffAt.congr_of_eventuallyEq hEq
  have hB := (ContMDiffAt.subtypeVal_comp_iff O (placedTorusToOpen K z₀ x ε) p).mp hA
  exact (complementCoordinateDiffeomorph K z₀).symm.contMDiff.contMDiffAt.comp p hB

private theorem original_torus_native_chart_germ (p : ℝ × ℂ) (hp : γ p ∈ O) :
    complementCoordinates K z₀ ∘ originalLocalTorusMap K z₀ x ε =ᶠ[𝓝 p] γ := by
  have hO : ∀ᶠ a in 𝓝 p, γ a ∈ O :=
    (placedTorus_contDiff x ε).continuous.continuousAt.eventually ((complementCoordinateOpen K z₀).isOpen.mem_nhds hp)
  exact hO.mono (fun q hq => original_torus_native_chart_read K z₀ x ε q hq)

theorem original_local_torus_map_has_full_disk_immersion
    (hε : 0 < ε) (hplace : ∀ (t : ℝ) (z : ℂ), ‖z‖ ≤ 1 → γ (t,z) ∈ O)
    (t : ℝ) (z : ℂ) (hz : ‖z‖ ≤ 1) :
    Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (originalLocalTorusMap K z₀ x ε) (t,z)) := by
  let p := (t,z)
  let f := originalLocalTorusMap K z₀ x ε
  let g := complementCoordinates K z₀
  have hO : γ p ∈ O := hplace t z hz
  have hf : ContMDiffAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ f p :=
    originalLocalTorusMap_contMDiffAt K z₀ x ε p hO
  have hg : ContMDiffAt (𝓡 3) 𝓘(ℝ, R3) ∞ g (f p) :=
    (complementCoordinates_contMDiff K z₀).contMDiffAt
  have hEq : g ∘ f =ᶠ[𝓝 p] γ := original_torus_native_chart_germ K z₀ x ε p hO
  have hF : fderiv ℝ (g ∘ f) p = fderiv ℝ γ p := hEq.fderiv_eq
  have hF' : Function.Injective (fderiv ℝ (g ∘ f) p) := by
    rw [hF]
    exact placedTorus_fderiv_injective x hε t z hz
  have hM : Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, R3) (g ∘ f) p) := by
    rw [mfderiv_eq_fderiv]
    exact (NormedSpace.fromTangentSpace (𝕜 := ℝ) ((g ∘ f) p)).symm.injective.comp
      (hF'.comp (NormedSpace.fromTangentSpace (𝕜 := ℝ) p).injective)
  rw [mfderiv_comp p (hg.mdifferentiableAt (by simp)) (hf.mdifferentiableAt (by simp))] at hM
  intro a b h
  apply hM
  exact congrArg (fun w => mfderiv (𝓡 3) 𝓘(ℝ, R3) g (f p) w) h

def actualLocalIntrinsicTori
    (hε : 0 < ε) (hplace : ∀ (t : ℝ) (z : ℂ), ‖z‖ ≤ 1 → γ (t,z) ∈ O) :
    IntrinsicTori K 1 where
  q := fun _ => originalLocalTorusMap K z₀ x ε
  smooth_at := fun _ t z hz => originalLocalTorusMap_contMDiffAt K z₀ x ε (t,z) (hplace t z hz)
  periodic := by
    intro i t z hz
    have hG : γ (t+1,z) = γ (t,z) := by
      unfold placedTorus
      rw [true_euclidean_torus_has_full_smooth_periodic_native_radius.2.1 t z]
    unfold originalLocalTorusMap
    congr 1
    apply Subtype.ext
    rw [placedTorusToOpen_coe K z₀ x ε (t+1,z) (hplace (t+1) z hz),
      placedTorusToOpen_coe K z₀ x ε (t,z) (hplace t z hz), hG]
  immersion := fun _ t z hz => original_local_torus_map_has_full_disk_immersion K z₀ x ε hε hplace t z hz
  eta := 1
  eta_pos := one_pos
  common_base_arc := fun _ _ _ _ _ _ => rfl

end OriginalLifting


theorem the_original_local_chart_has_its_actual_intrinsic_arity_one_torus : ∀ (K : Representative) (z₀ : Circle) (x : R3) (ε : ℝ), 0 < ε →
    (∀ (t : ℝ) (z : ℂ), ‖z‖ ≤ 1 →
      placedTorus x ε (t,z) ∈ complementCoordinateOpen K z₀) →
    ∃ T : IntrinsicTori K 1,
      ∀ (i : Fin 1) (t : ℝ) (z : ℂ), T.q i (t,z) = originalLocalTorusMap K z₀ x ε (t,z) := by
  intro K z₀ x ε hε hplace
  exact ⟨actualLocalIntrinsicTori K z₀ x ε hε hplace, fun _ _ _ => rfl⟩

example : ∀ (K : Representative) (z₀ : Circle) (C : Set (Complement K)), IsCompact C →
    ∃ (x : R3) (r : ℝ), 0 < r ∧
      Metric.closedBall x r ⊆ (complementCoordinateOpen K z₀ : Set R3) \
        (complementCoordinates K z₀ '' C) := actual_open_complement_coordinates_have_a_closed_ball_off_any_compact

example : ∀ (K : Representative) (z₀ : Circle) (x : R3) (ε : ℝ), 0 < ε →
    (∀ (t : ℝ) (z : ℂ), ‖z‖ ≤ 1 →
      placedTorus x ε (t,z) ∈ complementCoordinateOpen K z₀) →
    ∀ (t : ℝ) (z : ℂ), ‖z‖ ≤ 1 →
      Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3)
        (originalLocalTorusMap K z₀ x ε) (t,z)) :=
  fun K z₀ x ε => @original_local_torus_map_has_full_disk_immersion K z₀ x ε

example : ∀ (K : Representative) (z₀ : Circle) (x : R3) (ε : ℝ), 0 < ε →
    (∀ (t : ℝ) (z : ℂ), ‖z‖ ≤ 1 →
      placedTorus x ε (t,z) ∈ complementCoordinateOpen K z₀) →
    ∃ T : IntrinsicTori K 1,
      ∀ (i : Fin 1) (t : ℝ) (z : ℂ), T.q i (t,z) = originalLocalTorusMap K z₀ x ε (t,z) := the_original_local_chart_has_its_actual_intrinsic_arity_one_torus

#print axioms actual_open_complement_coordinates_have_a_closed_ball_off_any_compact
#print axioms original_local_torus_map_has_full_disk_immersion
#print axioms the_original_local_chart_has_its_actual_intrinsic_arity_one_torus

end KnotHolonomy.ProofExecution20261113.OriginalBoundaryLocalTorusDetectsItsActualSecondVariation


namespace KnotHolonomy.ProofExecution20261113.OriginalBoundaryLocalTorusDetectsItsActualSecondVariation

def axisRadiusSq (x y : R3) : ℝ := (y 0 - x 0)^2 + (y 1 - x 1)^2

theorem placed_torus_actual_axis_radius_sq (x : R3) (ε : ℝ) (p : ℝ × ℂ) :
    axisRadiusSq x (placedTorus x ε p) = ε^2 * (meridianRadius p)^2 := by
  have hc : (Real.cos (phaseRead p))^2 + (Real.sin (phaseRead p))^2 = 1 :=
    Real.cos_sq_add_sin_sq _
  calc
    axisRadiusSq x (placedTorus x ε p) =
        (ε^2 * (meridianRadius p)^2) *
          ((Real.cos (phaseRead p))^2 + (Real.sin (phaseRead p))^2) := by
      change
        (x 0 + ε * (meridianRadius p * Real.cos (phaseRead p)) - x 0)^2 +
          (x 1 + ε * (meridianRadius p * Real.sin (phaseRead p)) - x 1)^2 = _
      ring
    _ = _ := by rw [hc,mul_one]

private def angularReadCLM (x y : R3) : R3 →L[ℝ] ℝ :=
  (y 0-x 0) • (ContinuousLinearMap.proj 1) -
    (y 1-x 1) • (ContinuousLinearMap.proj 0)

/-- Smooth compact Euclidean meridian form pulled back to the actual
complement below. There is no singularity at the auxiliary axis because
the closure of the cutoff's support is disjoint from it. -/
def weightedAngularTangentForm (x : R3) (χ : R3 → ℝ) :
    TangentMatrixForm 𝓘(ℝ,R3) (M := R3) := fun y =>
  (((χ y) / ((2 * Real.pi) * axisRadiusSq x y)) • angularReadCLM x y).smulRight H

@[simp] theorem weightedAngularTangentForm_apply (x : R3) (χ : R3 → ℝ)
    (y : R3) (w : TangentSpace 𝓘(ℝ,R3) y) :
    weightedAngularTangentForm x χ y w =
      (((χ y) / ((2 * Real.pi) * axisRadiusSq x y)) *
        ((y 0-x 0) * w 1 - (y 1-x 1) * w 0)) • H := by
  let v : R3 := w
  let d : ℝ := χ y / ((2 * Real.pi) * axisRadiusSq x y)
  let L₀ : R3 →L[ℝ] ℝ := ContinuousLinearMap.proj (0 : Fin 3)
  let L₁ : R3 →L[ℝ] ℝ := ContinuousLinearMap.proj (1 : Fin 3)
  have heval : (d • ((y 0-x 0) • L₁ - (y 1-x 1) • L₀)) v =
      d • ((y 0-x 0) • v 1 - (y 1-x 1) • v 0) := rfl
  change ((d • ((y 0-x 0) • L₁ - (y 1-x 1) • L₀)) v) • H =
    (d * ((y 0-x 0) * v 1 - (y 1-x 1) * v 0)) • H
  rw [heval] <;> simp only [smul_eq_mul]

theorem weighted_angular_form_is_actually_smooth_off_its_cutoff_axis
    (x : R3) (χ : R3 → ℝ) (hc : ContDiff ℝ ∞ χ)
    (hAway : tsupport χ ⊆ {y : R3 | 0 < axisRadiusSq x y}) :
    ContMDiff (𝓘(ℝ,R3)).tangent 𝓘(ℝ,Matrix2) ∞
      (fun w : TangentBundle 𝓘(ℝ,R3) R3 => weightedAngularTangentForm x χ w.proj w.2) := by
  let f : R3 × R3 → Matrix2 := fun w =>
    (((χ w.1) / ((2 * Real.pi) * axisRadiusSq x w.1)) *
      ((w.1 0-x 0) * w.2 1 - (w.1 1-x 1) * w.2 0)) • H
  have hfd : ContDiff ℝ ∞ f := by
    apply contDiff_iff_contDiffAt.mpr
    intro p
    by_cases hp : p.1 ∈ tsupport χ
    · have hpos := hAway hp
      have h0 : ContDiff ℝ ∞ (fun w : R3 × R3 => w.1 0-x 0) :=
        ((contDiff_apply ℝ ℝ (0 : Fin 3)).comp contDiff_fst).sub contDiff_const
      have h1 : ContDiff ℝ ∞ (fun w : R3 × R3 => w.1 1-x 1) :=
        ((contDiff_apply ℝ ℝ (1 : Fin 3)).comp contDiff_fst).sub contDiff_const
      have hrad : ContDiff ℝ ∞ (fun w : R3 × R3 => (2 * Real.pi) * axisRadiusSq x w.1) :=
        contDiff_const.mul ((h0.pow 2).add (h1.pow 2))
      have hrat := (hc.comp contDiff_fst).contDiffAt.div hrad.contDiffAt
        (mul_ne_zero (by positivity) (ne_of_gt hpos))
      have hlin : ContDiff ℝ ∞ (fun w : R3 × R3 =>
          (w.1 0-x 0) * w.2 1 - (w.1 1-x 1) * w.2 0) :=
        (h0.mul ((contDiff_apply ℝ ℝ (1 : Fin 3)).comp contDiff_snd)).sub
          (h1.mul ((contDiff_apply ℝ ℝ (0 : Fin 3)).comp contDiff_snd))
      exact (hrat.mul hlin.contDiffAt).smul_const H
    · have he : ∀ᶠ w in 𝓝 p, w.1 ∉ tsupport χ :=
        (show Tendsto (fun w : R3 × R3 => w.1) (𝓝 p) (𝓝 p.1) from
          continuous_fst.continuousAt).eventually
          ((show IsClosed (tsupport χ) from isClosed_closure).isOpen_compl.mem_nhds hp)
      apply (contDiffAt_const (c := (0 : Matrix2))).congr_of_eventuallyEq
      filter_upwards [he] with w hw
      have hz : χ w.1 = 0 := by
        by_contra hn
        exact hw (subset_closure (show w.1 ∈ Function.support χ from hn))
      simp [f,hz]
  have hProj : ContMDiff (𝓘(ℝ,R3)).tangent 𝓘(ℝ,R3) ∞
      (fun w : TangentBundle 𝓘(ℝ,R3) R3 => w.proj) :=
    Bundle.contMDiff_proj (TangentSpace 𝓘(ℝ,R3))
  have hVert : ContMDiff (𝓘(ℝ,R3)).tangent 𝓘(ℝ,R3) ∞
      (fun w : TangentBundle 𝓘(ℝ,R3) R3 => (w.2 : R3)) :=
    contMDiff_snd_tangentBundle_modelSpace R3 𝓘(ℝ,R3)
  have hRead : ContMDiff (𝓘(ℝ,R3)).tangent 𝓘(ℝ,R3 × R3) ∞
      (fun w : TangentBundle 𝓘(ℝ,R3) R3 => (w.proj,(w.2 : R3))) :=
    hProj.prodMk_space hVert
  simpa only [Function.comp_def, weightedAngularTangentForm_apply, f] using hfd.contMDiff.comp hRead

private theorem radiusSq_continuous (x : R3) : Continuous (axisRadiusSq x) :=
  (((continuous_apply 0).sub continuous_const).pow 2).add
    (((continuous_apply 1).sub continuous_const).pow 2)

theorem one_native_compact_cutoff_covers_the_whole_placed_closed_disk
    (x : R3) {ε : ℝ} (hε : 0 < ε) :
    ∃ χ : R3 → ℝ, ContDiff ℝ ∞ χ ∧
      tsupport χ ⊆ Metric.closedBall x (4*ε) ∩ {y : R3 | 0 < axisRadiusSq x y} ∧
      ∀ (t : ℝ) (z : ℂ), ‖z‖ ≤ 1 → χ (placedTorus x ε (t,z)) = 1 := by
  let L : Set R3 :=
    Metric.closedBall x (3*ε) ∩ {y : R3 | ε^2 ≤ axisRadiusSq x y}
  let U : Set R3 :=
    Metric.ball x (4*ε) ∩ {y : R3 | 0 < axisRadiusSq x y}
  have hL : IsCompact L := (isCompact_closedBall x (3*ε)).inter_right
    (isClosed_le continuous_const (radiusSq_continuous x))
  have hU : IsOpen U := Metric.isOpen_ball.inter (isOpen_lt continuous_const (radiusSq_continuous x))
  have hLU : L ⊆ U := by
    intro y hy
    exact ⟨Metric.closedBall_subset_ball (by linarith) hy.1,
      (by positivity : 0 < ε^2).trans_le hy.2⟩
  obtain ⟨F,hF,hLF,hFU⟩ := exists_compact_between hL hU hLU
  obtain ⟨χ,h1,h0,_⟩ := exists_contMDiffMap_one_nhds_of_subset_interior
    𝓘(ℝ,R3) hL.isClosed hLF (n := (⊤ : ℕ∞))
  have hfs : support (χ : R3 → ℝ) ⊆ F := by
    intro y hy
    by_contra hn
    exact hy (h0 y hn)
  have hts : tsupport (χ : R3 → ℝ) ⊆ U := (closure_minimal hfs hF.isClosed).trans hFU
  refine ⟨χ,χ.contMDiff.contDiff,fun y hy => ⟨Metric.ball_subset_closedBall (hts hy).1,(hts hy).2⟩,?_⟩
  intro t z hz
  let p := (t,z)
  have hx : placedTorus x ε p ∈ L := by
    refine ⟨placed_torus_is_in_actual_closed_coordinate_ball x hε t z hz,?_⟩
    change ε^2 ≤ axisRadiusSq x (placedTorus x ε p)
    rw [placed_torus_actual_axis_radius_sq]
    have hR := (torusRadiusBounds t z hz).1
    have hh : 0 ≤ (meridianRadius p - 1) * (meridianRadius p + 1) :=
      mul_nonneg (sub_nonneg.mpr hR) (by linarith)
    have hh' : 0 ≤ (meridianRadius p)^2 - 1 := by nlinarith only [hh]
    nlinarith only [mul_nonneg (sq_nonneg ε) hh']
  exact (h1.filter_mono (nhds_le_nhdsSet hx)).self_of_nhds

example : ∀ (x : R3) (ε : ℝ) (p : ℝ × ℂ),
    axisRadiusSq x (placedTorus x ε p) = ε^2 * (meridianRadius p)^2 := placed_torus_actual_axis_radius_sq
#print axioms placed_torus_actual_axis_radius_sq

example : ∀ (x : R3) (χ : R3 → ℝ), ContDiff ℝ ∞ χ →
    tsupport χ ⊆ {y : R3 | 0 < axisRadiusSq x y} →
    ContMDiff (𝓘(ℝ,R3)).tangent 𝓘(ℝ,Matrix2) ∞
      (fun w : TangentBundle 𝓘(ℝ,R3) R3 => weightedAngularTangentForm x χ w.proj w.2) := weighted_angular_form_is_actually_smooth_off_its_cutoff_axis
#print axioms weighted_angular_form_is_actually_smooth_off_its_cutoff_axis

example : ∀ (x : R3) {ε : ℝ}, 0 < ε →
    ∃ χ : R3 → ℝ, ContDiff ℝ ∞ χ ∧
      tsupport χ ⊆ Metric.closedBall x (4*ε) ∩ {y : R3 | 0 < axisRadiusSq x y} ∧
      ∀ (t : ℝ) (z : ℂ), ‖z‖ ≤ 1 → χ (placedTorus x ε (t,z)) = 1 := one_native_compact_cutoff_covers_the_whole_placed_closed_disk
#print axioms one_native_compact_cutoff_covers_the_whole_placed_closed_disk

end KnotHolonomy.ProofExecution20261113.OriginalBoundaryLocalTorusDetectsItsActualSecondVariation


namespace KnotHolonomy.ProofExecution20261113.OriginalBoundaryLocalTorusDetectsItsActualSecondVariation

private theorem placed_torus_ray_derivative (x : R3) (ε : ℝ) (t : ℝ) (z : ℂ) :
    HasDerivAt (fun s : ℝ => placedTorus x ε (s,z))
      ((ε • torusLinearization (t,z)) (1,0)) t := by
  have h : HasDerivAt (fun s : ℝ => (s,z)) ((1 : ℝ),(0 : ℂ)) t := by
    simpa using (hasDerivAt_id t).prodMk (hasDerivAt_const t z)
  have h' : HasFDerivAt (fun s : ℝ => (s,z))
      ((ContinuousLinearMap.id ℝ ℝ).smulRight ((1 : ℝ),(0 : ℂ))) t := h.hasFDerivAt
  have hf := (placedTorus_has_derivative x ε (t,z)).comp t h'
  simpa only [Function.comp_def, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, one_smul] using hf.hasDerivAt

theorem weighted_angular_form_reads_one_true_meridian_turn
    (x : R3) {ε : ℝ} (hε : 0 < ε) (χ : R3 → ℝ)
    (t : ℝ) (z : ℂ) (hz : ‖z‖ ≤ 1)
    (h1 : χ (placedTorus x ε (t,z)) = 1) :
    weightedAngularTangentForm x χ (placedTorus x ε (t,z))
      (deriv (fun s : ℝ => placedTorus x ε (s,z)) t) = H := by
  let p := (t,z)
  let R := meridianRadius p
  let c := Real.cos (phaseRead p)
  let s := Real.sin (phaseRead p)
  let w := (ε • torusLinearization p) (1,0)
  let y := placedTorus x ε p
  have hd : deriv (fun a : ℝ => placedTorus x ε (a,z)) t = w :=
    (placed_torus_ray_derivative x ε t z).deriv
  have hq0 : y 0 - x 0 = ε * (R*c) := by
    change x 0 + ε * (R*c) - x 0 = ε * (R*c)
    ring
  have hq1 : y 1 - x 1 = ε * (R*s) := by
    change x 1 + ε * (R*s) - x 1 = ε * (R*s)
    ring
  have hw0 : w 0 = ε * (-(R*s) * (2*Real.pi)) := by
    simp [w,torusLinearization,radialRead,phaseRead,R,s,c]
  have hw1 : w 1 = ε * ((R*c) * (2*Real.pi)) := by
    simp [w,torusLinearization,radialRead,phaseRead,R,s,c]
  have hcs : c^2+s^2=1 := Real.cos_sq_add_sin_sq _
  have hR : 0 < R := meridianRadius_pos t z hz
  have hnum : (y 0-x 0) * w 1 - (y 1-x 1) * w 0 =
      (2 * Real.pi) * axisRadiusSq x y := by
    rw [hq0,hq1,hw0,hw1]
    change _ = (2 * Real.pi) * axisRadiusSq x (placedTorus x ε p)
    rw [placed_torus_actual_axis_radius_sq]
    change _ = (2 * Real.pi) * (ε^2 * R^2)
    calc
      _ = ((2 * Real.pi) * (ε^2 * R^2)) * (c^2+s^2) := by ring
      _ = _ := by rw [hcs,mul_one]
  have hD : (2*Real.pi) * axisRadiusSq x y ≠ 0 := by
    change (2*Real.pi) * axisRadiusSq x (placedTorus x ε p) ≠ 0
    rw [placed_torus_actual_axis_radius_sq]
    change (2*Real.pi) * (ε^2 * R^2) ≠ 0
    positivity
  rw [hd,weightedAngularTangentForm_apply]
  change (χ y / ((2 * Real.pi) * axisRadiusSq x y) *
      ((y 0-x 0)*w 1 - (y 1-x 1)*w 0)) • H = H
  have hχy : χ y = 1 := h1
  rw [hχy,hnum, div_mul_cancel₀ 1 hD,one_smul]

def compactAngularOnComplement
    (K : Representative) (z₀ : Circle) (x : R3)
    (χ : R3 → ℝ) (hχ : ContDiff ℝ ∞ χ)
    (hAway : tsupport χ ⊆ {y : R3 | 0 < axisRadiusSq x y}) : SmoothConnection K := by
  let B := weightedAngularTangentForm x χ
  let f := complementCoordinates K z₀
  refine ⟨manifoldPullback (𝓡 3) 𝓘(ℝ,R3) B f, ?_, ?_⟩
  · intro p w
    refine manifoldPullback_mem_su2 (𝓡 3) 𝓘(ℝ,R3) B f p w ?_
    intro u
    change weightedAngularTangentForm x χ (f p) u ∈ su2
    rw [weightedAngularTangentForm_apply]
    exact su2.smul_mem _ H_mem_su2
  · have hB := weighted_angular_form_is_actually_smooth_off_its_cutoff_axis x χ hχ hAway
    have hBOn : ContMDiffOn (𝓘(ℝ,R3)).tangent 𝓘(ℝ,Matrix2) ∞
        (fun u : TangentBundle 𝓘(ℝ,R3) R3 => B u.proj u.2)
        {u | u.proj ∈ (Set.univ : Set R3)} := hB.contMDiffOn
    have h := manifoldPullback_contMDiffOn (𝓡 3) 𝓘(ℝ,R3) B f (s := Set.univ) (t := Set.univ)
      isOpen_univ (complementCoordinates_contMDiff K z₀).contMDiffOn
      (fun _ _ => Set.mem_univ _) hBOn
    simpa only [Set.mem_univ,Set.setOf_true,contMDiffOn_univ] using h

theorem original_local_torus_native_coeff_is_the_same_meridian
    (K : Representative) (z₀ : Circle) (x : R3)
    {ε : ℝ} (hε : 0 < ε)
    (hplace : ∀ (t : ℝ) (z : ℂ), ‖z‖ ≤ 1 →
      placedTorus x ε (t,z) ∈ complementCoordinateOpen K z₀)
    (χ : R3 → ℝ) (hχ : ContDiff ℝ ∞ χ)
    (hAway : tsupport χ ⊆ {y : R3 | 0 < axisRadiusSq x y})
    (hOne : ∀ (t : ℝ) (z : ℂ), ‖z‖ ≤ 1 → χ (placedTorus x ε (t,z)) = 1)
    (z : ℂ) (hz : ‖z‖ ≤ 1) (t : ℝ) :
    let T := actualLocalIntrinsicTori K z₀ x ε hε hplace
    let C := T.curve 0 z
    (compactAngularOnComplement K z₀ x χ hχ hAway).val (C t)
      (realCurveTangent (𝓡 3) C t) = H := by
  let T := actualLocalIntrinsicTori K z₀ x ε hε hplace
  let C := T.curve 0 z
  let f := complementCoordinates K z₀
  let g := fun s : ℝ => placedTorus x ε (s,z)
  have hGerm : (f ∘ C) =ᶠ[𝓝 t] g := by
    have hPair : Tendsto (fun s : ℝ => (s,z)) (𝓝 t) (𝓝 (t,z)) :=
      (continuous_id.prodMk continuous_const).continuousAt
    exact (original_torus_native_chart_germ K z₀ x ε (t,z) (hplace t z hz)).comp_tendsto hPair
  have hG : f (C t) = g t := hGerm.eq_of_nhds
  have hFCont : MDifferentiableAt (𝓡 3) 𝓘(ℝ,R3) f (C t) :=
    (complementCoordinates_contMDiff K z₀).contMDiffAt.mdifferentiableAt (by simp)
  have hCCont : MDifferentiableAt 𝓘(ℝ,ℝ) (𝓡 3) C t :=
    (T.curve_smooth 0 z hz).contMDiffAt.mdifferentiableAt (by simp)
  change weightedAngularTangentForm x χ (f (C t))
      (mfderiv (𝓡 3) 𝓘(ℝ,R3) f (C t)
        (realCurveTangent (𝓡 3) C t)) = H
  have hv := congrArg
    (fun D : TangentSpace 𝓘(ℝ,ℝ) t →L[ℝ] TangentSpace 𝓘(ℝ,R3) (f (C t)) =>
      D ((NormedSpace.fromTangentSpace (𝕜 := ℝ) t).symm 1))
    (mfderiv_comp t hFCont hCCont)
  change mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,R3) (f ∘ C) t
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) t).symm 1) =
    mfderiv (𝓡 3) 𝓘(ℝ,R3) f (C t) (realCurveTangent (𝓡 3) C t) at hv
  rw [← hv, mfderiv_eq_fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.apply_symm_apply]
  rw [hGerm.fderiv_eq, fderiv_apply_one_eq_deriv]
  -- The model-space tangent conversion preserves the actual R3 vector.
  change weightedAngularTangentForm x χ (f (C t)) (deriv g t) = H
  rw [hG]
  exact weighted_angular_form_reads_one_true_meridian_turn x hε χ t z hz (hOne t z hz)

theorem the_original_open_complement_has_an_escaping_torus_with_native_nonzero_second_variation :
    ∀ (K : Representative) (C : Set (Complement K)), IsCompact C →
    ∀ δ : IntrinsicDiskForm,
    ∃ (G : IntrinsicGenerator K) (V : SmoothConnection K) (S : Set (Complement K)),
      G.arity = 1 ∧ G.disk_density = δ ∧
      IsCompact S ∧ Disjoint S C ∧
      (∀ i t z, ‖z‖ ≤ 1 → G.tori.q i (t,z) ∈ S) ∧
      (∀ p ∉ S, ∀ u, V.val p u = 0) ∧
      (∀ (a : ℝ) (z : ℂ) (hz : ‖z‖ ≤ 1) (i : Fin G.arity),
        (intrinsicHolonomyTuple G (affineLine (originalZero K) V a) z hz i : Matrix2) =
          (SU2Characters.meridian (-a) : Matrix2)) ∧
      (∀ a : ℝ, intrinsicValue G (affineLine (originalZero K) V a) = 2 * Real.cos a) ∧
      HasDerivAt (deriv (fun a : ℝ => intrinsicValue G (affineLine (originalZero K) V a))) (-2) 0 := by
  classical
  intro K C hC δ
  let z₀ : Circle := 1
  obtain ⟨x,r,hr,hOutside⟩ :=
    actual_open_complement_coordinates_have_a_closed_ball_off_any_compact K z₀ C hC
  let ε := r/8
  have hε : 0 < ε := by dsimp [ε]; positivity
  let W := Metric.closedBall x (4*ε)
  have hWR : W ⊆ Metric.closedBall x r := Metric.closedBall_subset_closedBall (by dsimp [ε];linarith)
  have hWO : W ⊆ (complementCoordinateOpen K z₀ : Set R3) :=
    fun y hy => (hOutside (hWR hy)).1
  have hWC : ∀ y ∈ W, y ∉ complementCoordinates K z₀ '' C :=
    fun y hy => (hOutside (hWR hy)).2
  have hW : IsCompact W := isCompact_closedBall _ _
  have hT (t : ℝ) (z : ℂ) (hz : ‖z‖ ≤ 1) : placedTorus x ε (t,z) ∈ W :=
    Metric.closedBall_subset_closedBall (by linarith [hε.le])
      (placed_torus_is_in_actual_closed_coordinate_ball x hε t z hz)
  have hplace (t : ℝ) (z : ℂ) (hz : ‖z‖ ≤ 1) :
      placedTorus x ε (t,z) ∈ complementCoordinateOpen K z₀ :=
    hWO (hT t z hz)
  obtain ⟨χ,hχ,hSupport,hOne⟩ :=
    one_native_compact_cutoff_covers_the_whole_placed_closed_disk x hε
  have hAway : tsupport χ ⊆ {y : R3 | 0 < axisRadiusSq x y} :=
    fun y hy => (hSupport hy).2
  let T := actualLocalIntrinsicTori K z₀ x ε hε hplace
  let G := traceDiskTorus T δ
  let V := compactAngularOnComplement K z₀ x χ hχ hAway
  let e := complementCoordinateDiffeomorph K z₀
  let liftW := fun y : W => (⟨y.val,hWO y.property⟩ : complementCoordinateOpen K z₀)
  let S : Set (Complement K) := Set.range (e.symm ∘ liftW)
  letI : CompactSpace W := isCompact_iff_compactSpace.mp hW
  have hLiftW : Continuous liftW :=
    continuous_subtype_val.subtype_mk (fun y : W => hWO y.property)
  have hSc : IsCompact S := isCompact_range (e.symm.continuous.comp hLiftW)
  have hS (p : Complement K) : p ∈ S ↔ complementCoordinates K z₀ p ∈ W := by
    constructor
    · rintro ⟨y,rfl⟩
      change complementCoordinates K z₀ (e.symm (liftW y)) ∈ W
      rw [← complementCoordinateDiffeomorph_apply, e.apply_symm_apply]
      exact y.property
    · intro hp
      refine ⟨⟨complementCoordinates K z₀ p,hp⟩, ?_⟩
      exact e.symm_apply_apply p
  have hSC : Disjoint S C := by
    apply Set.disjoint_left.mpr
    intro p hp hcp
    exact hWC (complementCoordinates K z₀ p) ((hS p).mp hp) ⟨p,hcp,rfl⟩
  have hTmem (i : Fin G.arity) (t : ℝ) (z : ℂ) (hz : ‖z‖ ≤ 1) :
      G.tori.q i (t,z) ∈ S := by
    apply (hS _).mpr
    change complementCoordinates K z₀ (originalLocalTorusMap K z₀ x ε (t,z)) ∈ W
    rw [original_torus_native_chart_read K z₀ x ε (t,z) (hplace t z hz)]
    exact hT t z hz
  have hVzero (p : Complement K) (hp : p ∉ S) (u : TangentSpace (𝓡 3) p) :
      V.val p u = 0 := by
    have hn : complementCoordinates K z₀ p ∉ tsupport χ := by
      intro hq
      exact hp ((hS p).mpr (hSupport hq).1)
    have hv : χ (complementCoordinates K z₀ p) = 0 := by
      by_contra hc
      exact hn (subset_closure (show complementCoordinates K z₀ p ∈ Function.support χ from hc))
    change manifoldPullback (𝓡 3) 𝓘(ℝ,R3)
      (weightedAngularTangentForm x χ) (complementCoordinates K z₀) p u = 0
    simp [manifoldPullback_apply,weightedAngularTangentForm_apply,hv]
  have hV (z : ℂ) (hz : ‖z‖ ≤ 1) (t : ℝ) :
      V.val (T.curve 0 z t) (realCurveTangent (𝓡 3) (T.curve 0 z) t) = H :=
    original_local_torus_native_coeff_is_the_same_meridian K z₀ x hε hplace χ hχ hAway hOne z hz t
  obtain ⟨hHol,hf,hSecond⟩ :=
    actual_arity_one_meridian_line_is_the_normalized_native_trace T δ V hV
  exact ⟨G,V,S,rfl,rfl,hSc,hSC,hTmem,hVzero,hHol,hf,hSecond⟩

example : ∀ (K : Representative) (C : Set (Complement K)), IsCompact C →
    ∀ δ : IntrinsicDiskForm,
    ∃ (G : IntrinsicGenerator K) (V : SmoothConnection K) (S : Set (Complement K)),
      G.arity = 1 ∧ G.disk_density = δ ∧
      IsCompact S ∧ Disjoint S C ∧
      (∀ i t z, ‖z‖ ≤ 1 → G.tori.q i (t,z) ∈ S) ∧
      (∀ p ∉ S, ∀ u, V.val p u = 0) ∧
      (∀ (a : ℝ) (z : ℂ) (hz : ‖z‖ ≤ 1) (i : Fin G.arity),
        (intrinsicHolonomyTuple G (affineLine (originalZero K) V a) z hz i : Matrix2) =
          (SU2Characters.meridian (-a) : Matrix2)) ∧
      (∀ a : ℝ, intrinsicValue G (affineLine (originalZero K) V a) = 2 * Real.cos a) ∧
      HasDerivAt (deriv (fun a : ℝ => intrinsicValue G (affineLine (originalZero K) V a))) (-2) 0 :=
  the_original_open_complement_has_an_escaping_torus_with_native_nonzero_second_variation

#print axioms the_original_open_complement_has_an_escaping_torus_with_native_nonzero_second_variation

example : ∀ (x : R3) {ε : ℝ}, 0 < ε → ∀ (χ : R3 → ℝ)
      (t : ℝ) (z : ℂ), ‖z‖ ≤ 1 → χ (placedTorus x ε (t,z)) = 1 →
    weightedAngularTangentForm x χ (placedTorus x ε (t,z))
      (deriv (fun s : ℝ => placedTorus x ε (s,z)) t) = H := weighted_angular_form_reads_one_true_meridian_turn
#print axioms weighted_angular_form_reads_one_true_meridian_turn

example : ∀ (K : Representative) (z₀ : Circle) (x : R3) {ε : ℝ} (hε : 0 < ε)
    (hplace : ∀ (t : ℝ) (z : ℂ), ‖z‖ ≤ 1 →
      placedTorus x ε (t,z) ∈ complementCoordinateOpen K z₀)
    (χ : R3 → ℝ) (hχ : ContDiff ℝ ∞ χ)
    (hAway : tsupport χ ⊆ {y : R3 | 0 < axisRadiusSq x y})
    (hOne : ∀ (t : ℝ) (z : ℂ), ‖z‖ ≤ 1 → χ (placedTorus x ε (t,z)) = 1)
    (z : ℂ), ‖z‖ ≤ 1 → ∀ (t : ℝ),
    let T := actualLocalIntrinsicTori K z₀ x ε hε hplace
    let C := T.curve 0 z
    (compactAngularOnComplement K z₀ x χ hχ hAway).val (C t)
      (realCurveTangent (𝓡 3) C t) = H := original_local_torus_native_coeff_is_the_same_meridian
#print axioms original_local_torus_native_coeff_is_the_same_meridian

end KnotHolonomy.ProofExecution20261113.OriginalBoundaryLocalTorusDetectsItsActualSecondVariation
