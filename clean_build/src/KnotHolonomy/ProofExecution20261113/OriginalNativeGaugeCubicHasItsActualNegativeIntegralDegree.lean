import KnotHolonomy.ProofExecution20261113.OriginalSU2MaurerCartanCubicInPositiveQuaternionCoordinates
import KnotHolonomy.ProofExecution20261113.OriginalNativeChernIntegralIsItsQuaternionJacobian
import KnotHolonomy.ProofExecution20261113.OriginalQuaternionSphereJacobianGivesItsCanonicalIntegralDegree
import KnotHolonomy.Dots.Development.SphereIntegration.NativeMeasure

noncomputable section
open Set Filter Function MeasureTheory Matrix Manifold CategoryTheory DifferentialGeometry.Topology
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.ProofExecution20261113
open KnotHolonomy.Dots.Development.SphereIntegration (sphereSurfaceMeasure sphereSurfaceMeasure_eq_toSphere)
open scoped ContDiff Matrix.Norms.Elementwise BigOperators InnerProductSpace Manifold ENNReal _root_.Topology
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

namespace KnotHolonomy.ProofExecution20261113.OriginalNativeGaugeCubicHasItsActualNegativeIntegralDegree

abbrev X := S4StereographicMetric.E4
abbrev K := Matrix (Fin 2) (Fin 2) ℂ
abbrev b := S4StereographicMetric.basis
abbrev eq := Metric.sphere (0 : X) 1

def encodeQ (v : X) : K := !![
  (v 0 : ℂ) + (v 1 : ℂ) * Complex.I, (v 2 : ℂ) + (v 3 : ℂ) * Complex.I;
  -(v 2 : ℂ) + (v 3 : ℂ) * Complex.I, (v 0 : ℂ) - (v 1 : ℂ) * Complex.I]

def readQ (g : K) : X := !₂[(g 0 0).re, (g 0 0).im, (g 0 1).re, (g 0 1).im]

def atPhysical (center : X) (r : ℝ) (x : X) : X := center + r • x

def gaugeRead (center : X) (r : ℝ) (g : X → K) (x : X) : X :=
  readQ (g (atPhysical center r x))

def orient (x v w z : X) : ℝ :=
  (Matrix.of (fun i j : Fin 4 => (![x,v,w,z] j) i) : Matrix (Fin 4) (Fin 4) ℝ).det

def rawCube (T : Fin 4 → K) (i j k : Fin 4) : ℂ :=
  Matrix.trace (T i * T j * T k + T j * T k * T i + T k * T i * T j -
    T i * T k * T j - T k * T j * T i - T j * T i * T k)

def theta (g h : X → K) (x : X) (i : Fin 4) : K := h x * fderiv ℝ g x (b i)

def cubic (g h : X → K) (i j k : Fin 4) (x : X) : ℂ :=
  (1 / 3 : ℂ) * rawCube (theta g h x) i j k

def nativeDensity (center : X) (r : ℝ) (g h : X → K) (p : S3) : ℝ :=
  let x := atPhysical center r (p : X)
  let flux := (![cubic g h 1 2 3 x, -cubic g h 0 2 3 x,
    cubic g h 0 1 3 x, -cubic g h 0 1 2 x] : Fin 4 → ℂ)
  r ^ 3 * (∑ i, (p : X) i * (flux i).re) / (8 * Real.pi ^ 2)

def jac (F : X → X) (x : X) : ℝ :=
  Matrix.det (Matrix.of fun (i j : Fin 4) =>
    (fderiv ℝ F x (b j)) i + F x i * x j)

private theorem smooth_read {U : Set X} {G : X → K} (hg : ContDiffOn ℝ ∞ G U) :
    ContDiffOn ℝ ∞ (fun x => readQ (G x)) U := by
  have hEntry (i j : Fin 2) : ContDiffOn ℝ ∞ (fun x => G x i j) U :=
    contDiffOn_pi.mp (contDiffOn_pi.mp hg i) j
  have hRe (i j : Fin 2) := Complex.reCLM.contDiff.comp_contDiffOn (hEntry i j)
  have hIm (i j : Fin 2) := Complex.imCLM.contDiff.comp_contDiffOn (hEntry i j)
  apply (contDiffOn_piLp 2).2
  intro i
  fin_cases i
  · exact hRe 0 0
  · exact hIm 0 0
  · exact hRe 0 1
  · exact hIm 0 1

private theorem diff_here {U : Set X} (hU : IsOpen U) {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {G : X → Y} (hg : ContDiffOn ℝ ∞ G U) {x : X} (hx : x ∈ U) :
    DifferentiableAt ℝ G x :=
  ((hg x hx).contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)

private theorem tangent {U : Set X} (hU : IsOpen U) {F : X → X}
    (hF : ContDiffOn ℝ ∞ F U) (hUnit : ∀ x ∈ U, ‖F x‖ = 1)
    {x : X} (hx : x ∈ U) (v : X) :
    ∑ i : Fin 4, F x i * (fderiv ℝ F x v) i = 0 := by
  have hGerm : (fun z => ‖F z‖ ^ 2) =ᶠ[𝓝 x] (fun _ : X => (1 : ℝ)) := by
    filter_upwards [hU.mem_nhds hx] with z hz
    simp [hUnit z hz]
  have hD := ((hasStrictFDerivAt_norm_sq (F x)).hasFDerivAt.comp x
    (diff_here hU hF hx).hasFDerivAt).fderiv
  change fderiv ℝ (fun z => ‖F z‖ ^ 2) x = _ at hD
  rw [hGerm.fderiv_eq] at hD
  have hZero : fderiv ℝ (fun _ : X => (1 : ℝ)) x = 0 := by simp
  rw [hZero] at hD
  have hApply := congrArg (fun L : X →L[ℝ] ℝ => L v) hD
  have hInner : inner ℝ (F x) (fderiv ℝ F x v) = 0 := by
    simp only [_root_.zero_apply, ContinuousLinearMap.comp_apply, two_smul, _root_.add_apply] at hApply
    change 0 = inner ℝ (F x) (fderiv ℝ F x v) + inner ℝ (F x) (fderiv ℝ F x v) at hApply
    linarith
  simpa only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply, star_trivial, mul_comm]
    using hInner

private theorem cubic_scale (r : ℝ) (T : Fin 4 → K) (i j k : Fin 4) :
    rawCube (fun l => r • T l) i j k = (r ^ 3 : ℝ) • rawCube T i j k := by
  simp only [rawCube, smul_mul_assoc, mul_smul_comm, smul_smul, pow_succ, pow_zero, one_mul,
    mul_assoc]
  rw [← Matrix.trace_smul]
  simp only [smul_add, smul_sub]

open private rank_one_oriented_flux sphere_total from
  KnotHolonomy.ProofExecution20261113.OriginalNativeChernIntegralIsItsQuaternionJacobian

private theorem normalized_density
    (center : X) (r : ℝ) (g h : X → K) (p : S3) (F : X → X)
    (hD : jac F p = (p : X) 0 * orient (F p) (fderiv ℝ F p (b 1)) (fderiv ℝ F p (b 2)) (fderiv ℝ F p (b 3)) -
      (p : X) 1 * orient (F p) (fderiv ℝ F p (b 0)) (fderiv ℝ F p (b 2)) (fderiv ℝ F p (b 3)) +
      (p : X) 2 * orient (F p) (fderiv ℝ F p (b 0)) (fderiv ℝ F p (b 1)) (fderiv ℝ F p (b 3)) -
      (p : X) 3 * orient (F p) (fderiv ℝ F p (b 0)) (fderiv ℝ F p (b 1)) (fderiv ℝ F p (b 2)))
    (hTrace : ∀ i j k : Fin 4,
      (r ^ 3 : ℝ) • rawCube (theta g h (atPhysical center r p)) i j k =
        (-12 : ℂ) * (orient (F p) (fderiv ℝ F p (b i))
          (fderiv ℝ F p (b j)) (fderiv ℝ F p (b k)) : ℂ)) :
    nativeDensity center r g h p = (-1 / (2 * Real.pi ^ 2)) * jac F p := by
  have hC (i j k : Fin 4) :
      r ^ 3 * (cubic g h i j k (atPhysical center r p)).re =
        -4 * orient (F p) (fderiv ℝ F p (b i)) (fderiv ℝ F p (b j)) (fderiv ℝ F p (b k)) := by
    have H := congrArg Complex.re (hTrace i j k)
    have H' : r ^ 3 * (rawCube (theta g h (atPhysical center r p)) i j k).re =
        -12 * orient (F p) (fderiv ℝ F p (b i)) (fderiv ℝ F p (b j)) (fderiv ℝ F p (b k)) := by
      simpa [Complex.real_smul, ← Complex.ofReal_pow, Complex.mul_re] using H
    rw [cubic, show (1 / 3 : ℂ) = ((1 / 3 : ℝ) : ℂ) by push_cast; rfl,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    linarith
  dsimp only [nativeDensity]
  rw [Fin.sum_univ_four]
  let x := atPhysical center r (p : X)
  change r ^ 3 * ((p : X) 0 * (cubic g h 1 2 3 x).re +
        (p : X) 1 * (-cubic g h 0 2 3 x).re +
        (p : X) 2 * (cubic g h 0 1 3 x).re +
        (p : X) 3 * (-cubic g h 0 1 2 x).re) / (8 * Real.pi ^ 2) = _
  simp only [Complex.neg_re]
  have hs : r ^ 3 * ((p : X) 0 * (cubic g h 1 2 3 x).re +
      (p : X) 1 * (-(cubic g h 0 2 3 x).re) +
      (p : X) 2 * (cubic g h 0 1 3 x).re +
      (p : X) 3 * (-(cubic g h 0 1 2 x).re)) = -4 * jac F p := by
    rw [hD]
    dsimp only [x]
    linear_combination (p : X) 0 * hC 1 2 3 - (p : X) 1 * hC 0 2 3 +
      (p : X) 2 * hC 0 1 3 - (p : X) 3 * hC 0 1 2
  rw [hs]
  field_simp [Real.pi_ne_zero]
  ring

def ExpectedWholeB2737 : Prop :=
  ∀ (center : X) (r : ℝ) (O : Set X) (g h : X → K),
    IsOpen O → 0 < r → (∀ p : S3, atPhysical center r p ∈ O) →
    ContDiffOn ℝ ∞ g O →
    (∀ x ∈ O, g x ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ ∧ g x * h x = 1) →
    let F := gaugeRead center r g
    let μ := sphereSurfaceMeasure
    ∃ (f : S3 → S3) (hf : ContMDiff (𝓡 3) (𝓡 3) ∞ f),
      (∀ p : S3, F p = (f p : X)) ∧
      (∀ p : S3, nativeDensity center r g h p = (-1 / (2 * Real.pi ^ 2)) * jac F p) ∧
      Integrable (nativeDensity center r g h) μ ∧
      let H := integralSingularHomology 3 S3
      let fCont : ContinuousMap S3 S3 := ⟨f, hf.continuous⟩
      ∃! k : ℤ,
        integralSingularHomologyMap 3 fCont = k • (LinearMap.id : H →ₗ[ℤ] H) ∧
        (∫ p : S3, nativeDensity center r g h p ∂μ) = -(k : ℝ)

theorem the_same_native_sphere_cubic_reads_the_negative_degree_of_its_actual_gauge :
    ExpectedWholeB2737 := by
  unfold ExpectedWholeB2737
  intro center r O g h hO _hr hPhysical hg hSU F μ
  let P := atPhysical center r
  let U := P ⁻¹' O
  let G := g ∘ P
  let H := h ∘ P
  have hP : ContDiff ℝ ∞ P := by
    change ContDiff ℝ ∞ (fun x : X => center + r • x)
    have hScale : ContDiff ℝ ∞ (fun x : X => r • x) := contDiff_id.const_smul r
    exact contDiff_const.add hScale
  have hU : IsOpen U := hO.preimage hP.continuous
  have hSub : eq ⊆ U := fun x hx => hPhysical (⟨x, hx⟩ : S3)
  have hG : ContDiffOn ℝ ∞ G U := hg.comp hP.contDiffOn (fun _ hx => hx)
  have hF : ContDiffOn ℝ ∞ F U := smooth_read hG
  obtain ⟨_, _, hRead, hQdiff, hQder, hCube⟩ :=
    OriginalSU2MaurerCartanCubicInPositiveQuaternionCoordinates.the_original_SU2_maurer_cartan_cubic_is_negative_twelve_times_positive_volume
  have hQ (x : X) (hx : x ∈ U) : ‖F x‖ = 1 ∧ encodeQ (F x) = G x :=
    hRead (G x) (hSU (P x) hx).1
  have hMap : MapsTo F U eq := fun x hx => mem_sphere_zero_iff_norm.mpr (hQ x hx).1
  have hH (x : X) (hx : x ∈ U) : H x = (encodeQ (F x)).conjTranspose := by
    rw [(hQ x hx).2]
    have hLeft : (G x).conjTranspose * G x = 1 :=
      Matrix.mem_unitaryGroup_iff'.1 (Matrix.mem_specialUnitaryGroup_iff.1 (hSU (P x) hx).1).1
    calc
      H x = (((G x).conjTranspose * G x) * H x) := by rw [hLeft, one_mul]
      _ = (G x).conjTranspose := by rw [mul_assoc]; change _ * (g (P x) * h (P x)) = _; rw [(hSU (P x) hx).2, mul_one]
  have hDensity (p : S3) :
      nativeDensity center r g h p = (-1 / (2 * Real.pi ^ 2)) * jac F p := by
    let x : X := p
    let v : Fin 4 → X := fun j => fderiv ℝ F x (b j)
    have hx : x ∈ U := hSub p.2
    have hQgerm : G =ᶠ[𝓝 x] (encodeQ ∘ F) := by
      filter_upwards [hU.mem_nhds hx] with y hy
      exact (hQ y hy).2.symm
    have hQS : ContDiff ℝ ∞ encodeQ := hQdiff
    have hQD := ((hQS.differentiable (by simp)) (F x)).hasFDerivAt.comp x
      (diff_here hU hF hx).hasFDerivAt
    have hDer (j : Fin 4) : fderiv ℝ G x (b j) = encodeQ (v j) :=
      calc
        _ = fderiv ℝ (encodeQ ∘ F) x (b j) :=
          congrArg (fun L : X →L[ℝ] K => L (b j)) hQgerm.fderiv_eq
        _ = fderiv ℝ encodeQ (F x) (v j) :=
          congrArg (fun L : X →L[ℝ] K => L (b j)) hQD.fderiv
        _ = _ := hQder (F x) (v j)
    have hT (i j k : Fin 4) : rawCube (theta G H x) i j k =
        (-12 : ℂ) * (orient (F x) (v i) (v j) (v k) : ℂ) := by
      simp only [theta, rawCube, hH x hx, hDer]
      exact hCube (F x) (v i) (v j) (v k) (hQ x hx).1
    have hPD : HasFDerivAt P (r • ContinuousLinearMap.id ℝ X) x :=
      ((hasFDerivAt_id x).const_smul r).const_add center
    have hGD := (diff_here hO hg hx).hasFDerivAt.comp x hPD
    have hGDeq : fderiv ℝ G x =
        (fderiv ℝ g (P x)).comp (r • ContinuousLinearMap.id ℝ X) := hGD.fderiv
    have hθ (j : Fin 4) : theta G H x j = r • theta g h (P x) j := by
      unfold theta
      rw [hGDeq]
      change h (P x) * fderiv ℝ g (P x) (r • b j) = _
      rw [map_smul, mul_smul_comm]
    have hScale (i j k : Fin 4) :
        (r ^ 3 : ℝ) • rawCube (theta g h (P x)) i j k =
          (-12 : ℂ) * (orient (F x) (v i) (v j) (v k) : ℂ) := by
      rw [← cubic_scale, ← show theta G H x = fun j => r • theta g h (P x) j from funext hθ]
      exact hT i j k
    have hJ := rank_one_oriented_flux v x (F x) (hQ x hx).1
      (fun j => tangent hU hF (fun y hy => (hQ y hy).1) hx (b j))
    exact normalized_density center r g h p F hJ hScale
  let f : S3 → S3 := fun p => ⟨F p, hMap (hSub p.2)⟩
  have hf : ContMDiff (𝓡 3) (𝓡 3) ∞ f := by
    let _ : Fact (Module.finrank ℝ X = 3 + 1) := ⟨by simp [X, S4StereographicMetric.E4]⟩
    have hAmbient : ContMDiff (𝓡 3) 𝓘(ℝ, X) ∞ (fun p : S3 => F p) := by
      rw [← contMDiffOn_univ]
      exact hF.contMDiffOn.comp contMDiff_coe_sphere.contMDiffOn (fun p _ => hSub p.2)
    exact hAmbient.codRestrict_sphere (fun p => hMap (hSub p.2))
  have hTarget : (Set.univ : Set S3).Nonempty := by
    obtain ⟨x, hx⟩ : eq.Nonempty := NormedSpace.sphere_nonempty.mpr (by norm_num)
    exact ⟨⟨x, hx⟩, Set.mem_univ _⟩
  obtain ⟨y, _, _, _, _, hV, _, _, _, _, _, hDegree, hFormula⟩ :=
    OriginalQuaternionSphereJacobianGivesItsCanonicalIntegralDegree.the_original_quaternion_sphere_jacobian_gives_its_canonical_integral_degree
      U F f Set.univ hU hSub hMap hF hf (fun _ => rfl) isOpen_univ hTarget
  let V := f ⁻¹' ({y} : Set S3)
  let _ : Fintype V := hV.fintype
  let m : ℤ := ∑ x : V, if 0 < jac F (x : S3) then (1 : ℤ) else -1
  have hMass : μ Set.univ = ENNReal.ofReal (2 * Real.pi ^ 2) := by
    change sphereSurfaceMeasure Set.univ = _
    rw [sphereSurfaceMeasure_eq_toSphere]
    exact sphere_total
  have hMassOne : (∫ _ : S3, (1 : ℝ) ∂μ) = 2 * Real.pi ^ 2 := by
    rw [integral_const, smul_eq_mul, mul_one, measureReal_def, hMass]
    exact ENNReal.toReal_ofReal (by positivity)
  have hOne : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (fun _ : S3 => (1 : ℝ)) := contMDiff_const
  have hOneResult := hFormula (fun _ : S3 => (1 : ℝ)) hOne
  have hJacInt : Integrable (fun p : S3 => jac F p) μ := by
    dsimp only [μ]
    rw [sphereSurfaceMeasure_eq_toSphere]
    simpa only [mul_one, jac] using hOneResult.2.1
  have hIntegral : (∫ p : S3, jac F p ∂μ) = (m : ℝ) * (2 * Real.pi ^ 2) := by
    have h := hOneResult.2.2
    change (∫ p : S3, jac F p * (1 : ℝ) ∂(volume : Measure X).toSphere) =
      (m : ℝ) * (∫ _ : S3, (1 : ℝ) ∂(volume : Measure X).toSphere) at h
    rw [← sphereSurfaceMeasure_eq_toSphere] at h
    change _ = (m : ℝ) * (∫ _ : S3, (1 : ℝ) ∂μ) at h
    rw [hMassOne] at h
    simpa only [mul_one] using h
  have hDensityFun : nativeDensity center r g h =
      fun p : S3 => (-1 / (2 * Real.pi ^ 2)) * jac F p := funext hDensity
  have hNativeInt : Integrable (nativeDensity center r g h) μ := by
    rw [hDensityFun]
    exact hJacInt.const_mul _
  have hReadDegree : (∫ p : S3, nativeDensity center r g h p ∂μ) = -(m : ℝ) := by
    rw [hDensityFun, integral_const_mul, hIntegral]
    field_simp [Real.pi_ne_zero]
  exact ⟨f, hf, fun _ => rfl, hDensity, hNativeInt,
    m, ⟨(hDegree m).mpr rfl, hReadDegree⟩, fun n hn => (hDegree n).mp hn.1⟩

end KnotHolonomy.ProofExecution20261113.OriginalNativeGaugeCubicHasItsActualNegativeIntegralDegree