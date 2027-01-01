import KnotHolonomy.ContractRevision20261030.NativeConeCutoffCommutator

/-!
The actual true-speed source gradient of the radial Cesaro cutoff is
controlled by the literal R3 derivative already used in its decaying
codimension-two energy estimate.  The longitude component is exactly
zero; no bound on inverse longitudinal speed is needed for this step.
SOURCE ONLY until a matching kernel-on verification receipt is available.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology Manifold MeasureTheory Bundle
open scoped ContDiff Manifold BigOperators ENNReal NNReal Matrix Matrix.Norms.Elementwise

namespace KnotHolonomy.ContractRevision20261030.NativeTubeCesaroGradient
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotNormalTwoFrame
open KnotHolonomy.Dots.Development
open SphereIntegration SingularAnalysis GaugeGeometry ManifoldConnections ReferenceConnection
open SU2HilbertTrace SU2OneForm FixedCone
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.ContractRevision20261020.NativeFredholm
open KnotHolonomy.ContractRevision20261030.NativeTubeCesaroCutoff
open KnotHolonomy.ContractRevision20261030.NativeConeCesaroCore
open KnotHolonomy.ContractRevision20261030.NativeConeCutoffCommutator

def nativeTubeNormalCesaroCutoff (R : ℝ) (N : ℕ) (w : E2) : ℝ :=
  ((N+1 : ℕ) : ℝ)⁻¹ * ∑ j : Fin (N+1),
    (1-nativeTubeRadialBump ((nativeTubeSeparatedRadius R (N+j.val))⁻¹ • w))

theorem nativeTubeNormalCesaroCutoff_contDiff (R : ℝ) (N : ℕ) :
    ContDiff ℝ ∞ (nativeTubeNormalCesaroCutoff R N) := by
  exact contDiff_const.mul (ContDiff.sum fun j _ =>
    contDiff_const.sub (nativeTubeRadialBump_contDiff.comp
      (contDiff_id.const_smul (nativeTubeSeparatedRadius R (N+j.val))⁻¹)))

theorem nativeTubeNormalCesaroCutoff_source (R : ℝ) (N : ℕ) (x : Source) :
    nativeTubeNormalCesaroCutoff R N x.2 = nativeTubeSourceCesaroCutoff R N x := rfl

theorem nativeTubeNormalCesaroCutoff_cartesian (R : ℝ) (N : ℕ) (x : R3) :
    nativeTubeNormalCesaroCutoff R N (tubeBaseNormalCoordinates x) =
      nativeTubeCesaroCutoff R N x := rfl

theorem nativeTubeCesaroCutoff_fderiv_normal (R : ℝ) (N : ℕ) (x : R3) :
    fderiv ℝ (nativeTubeCesaroCutoff R N) x =
      (fderiv ℝ (nativeTubeNormalCesaroCutoff R N) (tubeBaseNormalCoordinates x)).comp
        tubeBaseNormalCoordinates := by
  change fderiv ℝ ((nativeTubeNormalCesaroCutoff R N) ∘ tubeBaseNormalCoordinates) x = _
  rw [fderiv_comp x
    ((nativeTubeNormalCesaroCutoff_contDiff R N).differentiable (by simp) _)
    tubeBaseNormalCoordinates.differentiableAt,tubeBaseNormalCoordinates.fderiv]

theorem nativeTubeCesaroGradient_component (K : Representative) (R : ℝ) (N : ℕ)
    (x : nativeTubeSourceOpen K) (i : Fin 3) :
    nativeCartesianScalarGradient K (fun y => nativeTubeSourceCesaroCutoff R N y.val) x i =
      fderiv ℝ (nativeTubeNormalCesaroCutoff R N) x.1.2
        (tubeCartesianSourceFrame K x.val i).2 := by
  change mvfderiv sourceModel
      (fun y : nativeTubeSourceOpen K => nativeTubeNormalCesaroCutoff R N y.1.2)
      x (nativeTubeCartesianFrame K x i) = _
  rw [nativeTubeNormalFunction_mvfderiv K _ x
    ((nativeTubeNormalCesaroCutoff_contDiff R N).differentiable (by simp) _),
    nativeTubeCartesianFrame_inclusion]

theorem nativeTubeCesaroGradient_longitude (K : Representative) (R : ℝ) (N : ℕ)
    (x : nativeTubeSourceOpen K) :
    nativeCartesianScalarGradient K (fun y => nativeTubeSourceCesaroCutoff R N y.val) x 0 = 0 := by
  rw [nativeTubeCesaroGradient_component]
  exact map_zero _

theorem nativeTubeCesaroGradient_normal (K : Representative) (R : ℝ) (N : ℕ)
    (x : nativeTubeSourceOpen K) (z : R3) (hz : tubeBaseNormalCoordinates z = x.1.2)
    (i : Fin 2) :
    nativeCartesianScalarGradient K (fun y => nativeTubeSourceCesaroCutoff R N y.val) x i.succ =
      fderiv ℝ (nativeTubeCesaroCutoff R N) z
        (Pi.single i.succ 1) := by
  rw [nativeTubeCesaroGradient_component,nativeTubeCesaroCutoff_fderiv_normal,
    ContinuousLinearMap.comp_apply,hz]
  congr 1
  fin_cases i <;>
    ext j <;> fin_cases j <;>
      simp [tubeCartesianSourceFrame,Pi.single_apply]

/-- A deliberately coarse fixed constant suffices: the two normal
components are each bounded by the SAME actual R3 operator norm. -/
theorem nativeTubeCesaroGradient_norm_le (K : Representative) (R : ℝ) (N : ℕ)
    (x : nativeTubeSourceOpen K) (z : R3) (hz : tubeBaseNormalCoordinates z = x.1.2) :
    ‖nativeCartesianScalarGradient K (fun y => nativeTubeSourceCesaroCutoff R N y.val) x‖ ≤
      2 * ‖fderiv ℝ (nativeTubeCesaroCutoff R N) z‖ := by
  let G := nativeCartesianScalarGradient K (fun y => nativeTubeSourceCesaroCutoff R N y.val) x
  let D := fderiv ℝ (nativeTubeCesaroCutoff R N) z
  have hc (i : Fin 2) : ‖G i.succ‖ ≤ ‖D‖ := by
    rw [show G i.succ = D (Pi.single i.succ 1) from
      nativeTubeCesaroGradient_normal K R N x z hz i]
    simpa only [Pi.norm_single,norm_one,mul_one] using
      D.le_opNorm (Pi.single i.succ 1)
  have h0 : G 0 = 0 := nativeTubeCesaroGradient_longitude K R N x
  apply (sq_le_sq₀ (norm_nonneg G) (by positivity : 0 ≤ 2*‖D‖)).mp
  rw [PiLp.norm_sq_eq_of_L2,Fin.sum_univ_succ,h0,norm_zero,zero_pow (by decide),zero_add]
  have hc0 := (sq_le_sq₀ (norm_nonneg (G (0 : Fin 2).succ)) (norm_nonneg D)).mpr (hc 0)
  have hc1 := (sq_le_sq₀ (norm_nonneg (G (1 : Fin 2).succ)) (norm_nonneg D)).mpr (hc 1)
  simp only [Fin.sum_univ_two]
  nlinarith [sq_nonneg ‖D‖]

theorem nativeConeCesaroHessianError_norm_le (K : Representative) {n : ℕ}
    (hn : n ≠ 0) (z0 : Circle)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ p v, A p v ∈ su2)
    (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ,Matrix2) ∞
      (fun w : TangentBundle (𝓡 3) (Complement K) => A w.proj w.2))
    (u : SmoothExtended K) (N : ℕ) (x : nativeTubeSourceOpen K)
    (hx : ‖x.1.2‖ < innerRadius K) (z : R3) (hz : tubeBaseNormalCoordinates z = x.1.2) :
    ‖fieldCoordinates K (n : ℝ) z0
      (smoothNativeField K (nativeConeCutoffHessianError K (nu := (n : ℝ))
        (by exact_mod_cast hn) z0 A hA hreg
        (nativeConeCesaroCutoff K N) (nativeConeCesaroCutoff_contMDiff K N) u))
      (nativeTubeCoveredParam K n x)‖ ≤
      2 * ‖fderiv ℝ (nativeTubeCesaroCutoff (nativeConeCesaroBaseRadius K) N) z‖ *
        ‖fieldCoordinates K (n : ℝ) z0 (smoothNativeField K u) (nativeTubeCoveredParam K n x)‖ := by
  rw [nativeConeCutoffHessianError_norm K hn z0 A hA hreg _ _ u x hx]
  have he : (fun y : nativeTubeSourceOpen K =>
      nativeConeCesaroCutoff K N (nativeTubeCoveredParam K n y)) =
      (fun y => nativeTubeSourceCesaroCutoff (nativeConeCesaroBaseRadius K) N y.val) :=
    funext (nativeConeCesaroCutoff_cover K n N)
  rw [he]
  exact mul_le_mul_of_nonneg_right
    (nativeTubeCesaroGradient_norm_le K (nativeConeCesaroBaseRadius K) N x z hz) (norm_nonneg _)

#print axioms nativeTubeCesaroGradient_norm_le
#print axioms nativeConeCesaroHessianError_norm_le
end KnotHolonomy.ContractRevision20261030.NativeTubeCesaroGradient
