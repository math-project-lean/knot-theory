import KnotHolonomy.ProofExecution20261113.OriginalSelectedAnnularSpheresHaveTheirActualSmallDegreeError
import KnotHolonomy.ProofExecution20261113.OriginalNativeWeakSphereGaugeCubicReadsItsActualIntegralDegree
import KnotHolonomy.ProofExecution20261113.OriginalNativeSphereRealizesItsActualGaugeCSBoundaryDifference

noncomputable section
open Set Filter Function MeasureTheory Matrix Metric Manifold
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.SphereIntegration (E4 sphereSurfaceMeasure)
open KnotHolonomy.ProofExecution20261113
open OriginalSameSmoothNativeSphereCarriesItsActualDegreePeriod
open OriginalSelectedAnnularSpheresHaveTheirActualSmallDegreeError
open OriginalNativeGaugeCubicHasItsActualNegativeIntegralDegree
open OriginalNativeRoundSphereOneFormHasItsActualBochnerIdentity (the_same_native_X_is_its_actual_positive_frame)
open OriginalGoodNativeSpheresSupplyTheirActualThreeDimensionalCurvature (frame3 frame4)
open OriginalNativeSphereRealizesItsActualGaugeCSBoundaryDifference
open scoped ContDiff Manifold ENNReal NNReal BigOperators Matrix.Norms.Elementwise _root_.Topology
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

namespace KnotHolonomy.ProofExecution20261113.B2812ActualWeakMixedSphereAlgebra
abbrev Mat := Matrix (Fin 2) (Fin 2) ℂ
local notation "nativeX" => _root_.KnotHolonomy.ProofExecution20261113.OriginalNativeRoundSphereOneFormHasItsActualBochnerIdentity.X
local notation "μ" => (sphereSurfaceMeasure : Measure S3)

open private scaledFrameVec connEval derivativeEval beforeSkew derivativeEval_swap derivativeEval_sub from
  KnotHolonomy.ProofExecution20261113.OriginalSameSmoothNativeSphereCarriesItsActualDegreePeriod
open private smooth_read diff_here from
  KnotHolonomy.ProofExecution20261113.OriginalNativeGaugeCubicHasItsActualNegativeIntegralDegree
open private native_basis_reconstruct from
  KnotHolonomy.ProofExecution20261113.OriginalNativeWeakSphereGaugeCubicReadsItsActualIntegralDegree

def nativeAmbientCurvature (A : Fin 4 → E4 → Mat) (i j : Fin 4) (x : E4) : Mat :=
  ambientConnExterior A i j x + A i x * A j x - A j x * A i x

/-- The true curvature of A read on the two radius-scaled physical tangent vectors. -/
def nativeTangentCurvature (c : E4) (r : ℝ) (A : Fin 4 → E4 → Mat)
    (i j : Fin 3) (p : S3) : Mat :=
  let x := atPhysical c r (p : E4)
  ∑ a : Fin 4, ∑ b : Fin 4, ((r • nativeX i p) a * (r • nativeX j p) b) •
    nativeAmbientCurvature A a b x

/-- The actual first-order weak gauge transform on the same three tangent rows. -/
def weakMixedTangentConnection (c : E4) (r : ℝ) (A : Fin 4 → E4 → Mat)
    (g : E4 → Mat) (D : Fin 3 → S3 → E4) (i : Fin 3) (p : S3) : Mat :=
  let G := g (atPhysical c r (p : E4))
  G * sameSmoothTangentConnectionRows originalPositiveFrame c r A i p * G.conjTranspose -
    encodeQ (D i p) * G.conjTranspose

def weakMixedTangentCurvature (c : E4) (r : ℝ) (A : Fin 4 → E4 → Mat)
    (g : E4 → Mat) (i j : Fin 3) (p : S3) : Mat :=
  let G := g (atPhysical c r (p : E4))
  G * nativeTangentCurvature c r A i j p * G.conjTranspose

def mixedCube (a b c : Mat) : Mat :=
  a*b*c + b*c*a + c*a*b - a*c*b - c*b*a - b*a*c

/-- The signed physical CS read, on tangent rows already scaled by the radius.
The reduction from dP to curvature changes 2/3 into -1/3. -/
def weakMixedCSDensity (P : Fin 3 → S3 → Mat) (F : Fin 3 → Fin 3 → S3 → Mat)
    (p : S3) : ℝ :=
  (Matrix.trace (P 0 p * F 1 2 p + P 1 p * F 2 0 p + P 2 p * F 0 1 p -
    (1/3 : ℂ) • mixedCube (P 0 p) (P 1 p) (P 2 p))).re / (8 * Real.pi ^ 2)

theorem native_scaled_frame_is_the_same_positive_X
    (r : ℝ) (p : S3) (i : Fin 3) :
    scaledFrameVec originalPositiveFrame r p i = fun a => (r • nativeX i p) a := by
  funext a
  rw [the_same_native_X_is_its_actual_positive_frame] <;> rfl

private theorem connEval_conj
    (u : Fin 4 → ℝ) (A : Fin 4 → Mat) (g h : Mat) :
    connEval (fun i => g * A i * h) u = g * connEval A u * h := by
  simp only [connEval,Finset.mul_sum,Finset.sum_mul,mul_smul_comm,smul_mul_assoc]

private theorem connEval_sub_right
    (u : Fin 4 → ℝ) (A B : Fin 4 → Mat) :
    connEval (fun i => A i - B i) u = connEval A u - connEval B u := by
  simp only [connEval,smul_sub,Finset.sum_sub_distrib]

private theorem connEval_mul_right
    (u : Fin 4 → ℝ) (A : Fin 4 → Mat) (h : Mat) :
    connEval (fun i => A i * h) u = connEval A u * h := by
  simp only [connEval,Finset.sum_mul,smul_mul_assoc]

private theorem derivativeEval_conj
    (u v : Fin 4 → ℝ) (F : Fin 4 → Fin 4 → Mat) (g h : Mat) :
    derivativeEval (fun a b => g * F a b * h) u v = g * derivativeEval F u v * h := by
  simp only [derivativeEval,Finset.mul_sum,Finset.sum_mul,mul_smul_comm,smul_mul_assoc]

private theorem derivativeEval_add
    (F G : Fin 4 → Fin 4 → Mat) (u v : Fin 4 → ℝ) :
    derivativeEval (fun a b => F a b + G a b) u v =
      derivativeEval F u v + derivativeEval G u v := by
  simp only [derivativeEval,smul_add,Finset.sum_add_distrib]

private theorem derivativeEval_prod
    (u v : Fin 4 → ℝ) (A : Fin 4 → Mat) :
    derivativeEval (fun a b => A a * A b) u v = connEval A u * connEval A v := by
  simp only [derivativeEval,connEval,Finset.sum_mul,Finset.mul_sum,smul_mul_assoc,mul_smul_comm,
    Finset.smul_sum,smul_smul]
  rw [Finset.sum_comm (f := fun i j : Fin 4 => (u i * v j) • (A i * A j))]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by rw [mul_comm (u i) (v j)]

private theorem coord_basis_reconstruct (v : E4) :
    (∑ i : Fin 4, v i • basis4 i) = v := by
  exact native_basis_reconstruct v

private theorem connEval_fderiv (G : E4 → Mat) (x v : E4) :
    connEval (fun i => fderiv ℝ G x (basis4 i)) (fun i => v i) = fderiv ℝ G x v := by
  have h := congrArg (fderiv ℝ G x) (coord_basis_reconstruct v)
  simpa only [connEval,map_smul,map_sum] using h

theorem native_smooth_gauge_direction_reads_its_exact_encoded_tangent_derivative
    (c : E4) (r : ℝ) (O : Set E4) (g : E4 → Mat)
    (hO : IsOpen O) (hg : ContDiffOn ℝ ∞ g O)
    (hSU : ∀ x ∈ O, g x ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ)
    (p : S3) (hp : atPhysical c r (p : E4) ∈ O) (v : E4) :
    fderiv ℝ g (atPhysical c r (p : E4)) (r • v) =
      encodeQ (fderiv ℝ (gaugeRead c r g) (p : E4) v) := by
  let t := atPhysical c r
  let q := (p : E4)
  have ht : HasFDerivAt t (r • ContinuousLinearMap.id ℝ E4) q :=
    ((hasFDerivAt_id q).const_smul r).const_add c
  have hd := (diff_here hO hg hp).hasFDerivAt.comp q ht
  have hRead := (diff_here hO (smooth_read hg) hp).comp q ht.differentiableAt
  have hRead' : DifferentiableAt ℝ (gaugeRead c r g) q := hRead
  have hQ := OriginalSU2MaurerCartanCubicInPositiveQuaternionCoordinates.the_original_SU2_maurer_cartan_cubic_is_negative_twelve_times_positive_volume
  have hEnc : ContDiff ℝ ∞ (encodeQ : E4 → Mat) := hQ.2.2.2.1
  have hEncD (x y : E4) : fderiv ℝ encodeQ x y = encodeQ y := hQ.2.2.2.2.1 x y
  have hdRead := (hEnc.differentiable (by simp) (gaugeRead c r g q)).hasFDerivAt.comp q hRead'.hasFDerivAt
  have hEq : (g ∘ t) =ᶠ[𝓝 q] (encodeQ ∘ gaugeRead c r g) := by
    filter_upwards [ht.continuousAt.preimage_mem_nhds (hO.mem_nhds hp)] with x hx
    exact (hQ.2.2.1 _ (hSU (t x) hx)).2.symm
  have hfd := congrArg (fun L : E4 →L[ℝ] Mat => L v) hEq.fderiv_eq
  have hd' : fderiv ℝ (g ∘ t) q =
      (fderiv ℝ g (atPhysical c r (p : E4))).comp (r • ContinuousLinearMap.id ℝ E4) := hd.fderiv
  have hdR' : fderiv ℝ (encodeQ ∘ gaugeRead c r g) q =
      (fderiv ℝ encodeQ (gaugeRead c r g q)).comp (fderiv ℝ (gaugeRead c r g) q) := hdRead.fderiv
  have hV := (congrArg (fun L : E4 →L[ℝ] Mat => L v) hd').symm.trans
    (hfd.trans (congrArg (fun L : E4 →L[ℝ] Mat => L v) hdR'))
  change fderiv ℝ g (atPhysical c r (p : E4)) (r • v) =
    fderiv ℝ encodeQ (gaugeRead c r g q) (fderiv ℝ (gaugeRead c r g) q v) at hV
  exact hV.trans (hEncD _ _)

theorem native_literal_conjTranspose_smooth {O : Set E4} {g : E4 → Mat}
    (hg : ContDiffOn ℝ ∞ g O) : ContDiffOn ℝ ∞ (fun x => (g x).conjTranspose) O := by
  apply contDiffOn_pi.2
  intro i
  apply contDiffOn_pi.2
  intro j
  exact Complex.conjCLE.contDiff.comp_contDiffOn (contDiffOn_pi.1 (contDiffOn_pi.1 hg j) i)

theorem native_literal_both_unitary_inverses {g : Mat}
    (hg : g ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) :
    g * g.conjTranspose = 1 ∧ g.conjTranspose * g = 1 := by
  have hu := (Matrix.mem_specialUnitaryGroup_iff.1 hg).1
  exact ⟨Matrix.mem_unitaryGroup_iff.mp hu, Matrix.mem_unitaryGroup_iff'.mp hu⟩

theorem native_curvature_rows_are_the_same_ambient_tangent_rows
    (c : E4) (r : ℝ) (A : Fin 4 → E4 → Mat) (i j : Fin 3) (p : S3) :
    nativeTangentCurvature c r A i j p =
      sameSmoothTangentDerivativeRows originalPositiveFrame c r A i j p -
        sameSmoothTangentDerivativeRows originalPositiveFrame c r A j i p +
      sameSmoothTangentConnectionRows originalPositiveFrame c r A i p *
        sameSmoothTangentConnectionRows originalPositiveFrame c r A j p -
      sameSmoothTangentConnectionRows originalPositiveFrame c r A j p *
        sameSmoothTangentConnectionRows originalPositiveFrame c r A i p := by
  let x := atPhysical c r (p : E4)
  let u := scaledFrameVec originalPositiveFrame r p i
  let v := scaledFrameVec originalPositiveFrame r p j
  change derivativeEval (fun a b => nativeAmbientCurvature A a b x)
    (fun a => (r • nativeX i p) a) (fun a => (r • nativeX j p) a) =
      derivativeEval (beforeSkew A x) u v - derivativeEval (beforeSkew A x) v u +
        connEval (fun a => A a x) u * connEval (fun a => A a x) v -
          connEval (fun a => A a x) v * connEval (fun a => A a x) u
  rw [← native_scaled_frame_is_the_same_positive_X r p i,← native_scaled_frame_is_the_same_positive_X r p j]
  simp only [nativeAmbientCurvature,derivativeEval_add,derivativeEval_sub]
  rw [derivativeEval_prod, ← derivativeEval_swap (fun a b => A a x * A b x), derivativeEval_prod]
  rw [show (fun a b => ambientConnExterior A a b x) =
    fun a b => beforeSkew A x a b - beforeSkew A x b a from rfl]
  rw [derivativeEval_sub,← derivativeEval_swap (beforeSkew A x)]

private theorem same_smooth_transformed_connection_rows
    (c : E4) (r : ℝ) (O : Set E4) (A : Fin 4 → E4 → Mat) (g : E4 → Mat)
    (hO : IsOpen O) (hg : ContDiffOn ℝ ∞ g O)
    (hSU : ∀ x ∈ O, g x ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ)
    (p : S3) (hp : atPhysical c r (p : E4) ∈ O) (i : Fin 3) :
    weakMixedTangentConnection c r A g
      (fun k q => fderiv ℝ (gaugeRead c r g) (q : E4) (nativeX k q)) i p =
      sameSmoothTangentConnectionRows originalPositiveFrame c r
        (gaugeAmbient A g (fun x => (g x).conjTranspose)) i p := by
  let x := atPhysical c r (p : E4)
  let u := scaledFrameVec originalPositiveFrame r p i
  symm
  change connEval (fun j => g x * A j x * (g x).conjTranspose -
      fderiv ℝ g x (basis4 j) * (g x).conjTranspose) u = _
  change _ = g x * connEval (fun j => A j x) u * (g x).conjTranspose -
    encodeQ (fderiv ℝ (gaugeRead c r g) (p : E4) (nativeX i p)) * (g x).conjTranspose
  rw [connEval_sub_right,connEval_conj,connEval_mul_right]
  change g x * connEval (fun j => A j x) u * (g x).conjTranspose -
      connEval (fun j => fderiv ℝ g x (basis4 j)) (scaledFrameVec originalPositiveFrame r p i) *
        (g x).conjTranspose = _
  rw [native_scaled_frame_is_the_same_positive_X,connEval_fderiv,
    native_smooth_gauge_direction_reads_its_exact_encoded_tangent_derivative c r O g hO hg hSU p hp]

private theorem same_smooth_transformed_curvature_rows
    (c : E4) (r : ℝ) (O : Set E4) (A : Fin 4 → E4 → Mat) (g : E4 → Mat)
    (hr : 0 < r) (hO : IsOpen O) (hSphere : ∀ p : S3, atPhysical c r (p : E4) ∈ O)
    (hA : ∀ i, ContDiffOn ℝ ∞ (A i) O) (hg : ContDiffOn ℝ ∞ g O)
    (hSU : ∀ x ∈ O, g x ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ)
    (p : S3) (i j : Fin 3) :
    weakMixedTangentCurvature c r A g i j p =
      nativeTangentCurvature c r (gaugeAmbient A g (fun x => (g x).conjTranspose)) i j p := by
  let h := fun x => (g x).conjTranspose
  let B := gaugeAmbient A g h
  let x := atPhysical c r (p : E4)
  have hCov0 :=
    (the_same_native_sphere_realizes_its_actual_gauge_cs_boundary_difference c r O A g h
      hO hr hSphere hA hg (native_literal_conjTranspose_smooth hg)
      (fun y hy => native_literal_both_unitary_inverses (hSU y hy))).2.2.1
  have hCov (a b : Fin 4) : nativeAmbientCurvature B a b x =
      g x * nativeAmbientCurvature A a b x * h x := hCov0 p a b
  symm
  change derivativeEval (fun a b => nativeAmbientCurvature B a b x)
    (fun a => (r • nativeX i p) a) (fun a => (r • nativeX j p) a) = _
  simp_rw [hCov]
  exact derivativeEval_conj _ _ _ _ _

private theorem cyclic_curvature_terms (a b c e f h : Mat) :
    a * (e + b*c - c*b) + b * (f + c*a - a*c) + c * (h + a*b - b*a) =
       a*e + b*f + c*h + mixedCube a b c := by
  unfold mixedCube
  noncomm_ring

theorem weak_density_on_true_curvature_is_the_original_smooth_density
    (P : Fin 3 → S3 → Mat) (J : Fin 3 → Fin 3 → S3 → Mat) (p : S3) :
    weakMixedCSDensity P (fun i j q => J i j q - J j i q + P i q * P j q - P j q * P i q) p =
      sameSmoothThreeRowCSDensity P J p := by
  unfold weakMixedCSDensity
  rw [cyclic_curvature_terms]
  have hcoef : mixedCube (P 0 p) (P 1 p) (P 2 p) -
      (1/3 : ℂ) • mixedCube (P 0 p) (P 1 p) (P 2 p) =
      (2/3 : ℂ) • mixedCube (P 0 p) (P 1 p) (P 2 p) := by
    calc
      _ = (1 - (1/3 : ℂ)) • mixedCube (P 0 p) (P 1 p) (P 2 p) := by
        rw [sub_smul,one_smul]
      _ = _ := by rw [show 1 - (1/3 : ℂ) = 2/3 by norm_num]
  rw [add_sub_assoc,hcoef] <;> rfl

/-- The genuine smooth approximants' gauged CS density is exactly the native
mixed-curvature/cubic expression with its literal first directional rows. -/
theorem the_actual_smooth_gauge_density_reads_only_its_true_mixed_weak_rows :
    ∀ (c : E4) (r : ℝ) (O : Set E4) (A : Fin 4 → E4 → Mat) (g : E4 → Mat),
    0 < r → IsOpen O → (∀ p : S3, atPhysical c r (p : E4) ∈ O) →
    (∀ i, ContDiffOn ℝ ∞ (A i) O) → ContDiffOn ℝ ∞ g O →
    (∀ x ∈ O, g x ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) →
    ∀ p : S3,
      weakMixedCSDensity (weakMixedTangentConnection c r A g
        (fun i q => fderiv ℝ (gaugeRead c r g) (q : E4) (nativeX i q)))
        (weakMixedTangentCurvature c r A g) p =
      ambientConnNativeDensity c r (gaugeAmbient A g (fun x => (g x).conjTranspose)) p := by
  intro c r O A g hr hO hOn hA hg hSU p
  let B := gaugeAmbient A g (fun x => (g x).conjTranspose)
  let P := sameSmoothTangentConnectionRows originalPositiveFrame c r B
  let J := sameSmoothTangentDerivativeRows originalPositiveFrame c r B
  have hP : weakMixedTangentConnection c r A g
      (fun i q => fderiv ℝ (gaugeRead c r g) (q : E4) (nativeX i q)) = P := by
    funext i q
    exact same_smooth_transformed_connection_rows c r O A g hO hg hSU q (hOn q) i
  have hF : weakMixedTangentCurvature c r A g =
      (fun i j q => J i j q - J j i q + P i q * P j q - P j q * P i q) := by
    funext i j q
    exact (same_smooth_transformed_curvature_rows c r O A g hr hO hOn hA hg hSU q i j).trans
      (native_curvature_rows_are_the_same_ambient_tangent_rows c r B i j q)
  rw [hP,hF,weak_density_on_true_curvature_is_the_original_smooth_density]
  exact the_same_smooth_ambient_connection_has_its_actual_positive_tangent_cs_density
    originalPositiveFrame originalPositiveFrame_spec c r B p

#print axioms the_actual_smooth_gauge_density_reads_only_its_true_mixed_weak_rows
end KnotHolonomy.ProofExecution20261113.B2812ActualWeakMixedSphereAlgebra
