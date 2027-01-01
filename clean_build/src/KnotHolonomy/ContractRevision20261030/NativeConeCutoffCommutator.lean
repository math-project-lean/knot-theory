import KnotHolonomy.ContractRevision20261030.NativeConeCesaroCore
import KnotHolonomy.Dots.Development.SingularAnalysis.NativeCoveredCartesianRows
import KnotHolonomy.Dots.Development.SphereIntegration.TubeCartesianExtension

/-!
The commutator below belongs to the original native Hessian, in the
original covered Cartesian coefficients.  It is the full positive
divergence/curl block, with its scalar entry retained.  The native
connection cancels by its actual Leibniz law; no model-operator or
maximal-domain assumption is inserted.

SOURCE ONLY until a matching kernel-on verification receipt is available.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology Manifold MeasureTheory Bundle
open scoped ContDiff Manifold BigOperators ENNReal NNReal Matrix Matrix.Norms.Elementwise

namespace KnotHolonomy.ContractRevision20261030.NativeConeCutoffCommutator
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotNormalTwoFrame
open KnotHolonomy.Dots.Development
open SphereIntegration SingularAnalysis GaugeGeometry ManifoldConnections ReferenceConnection
open SU2HilbertTrace SU2OneForm FixedCone
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.ContractRevision20261020.NativeFredholm
open KnotHolonomy.ContractRevision20261030.NativeTubeCesaroCutoff
open KnotHolonomy.ContractRevision20261030.NativeConeCesaroCore

def nativeCartesianScalarGradient (K : Representative)
    (f : nativeTubeSourceOpen K → ℝ) (x : nativeTubeSourceOpen K) : SpatialHessian.Spatial :=
  WithLp.toLp 2 (fun i : Fin 3 => mvfderiv sourceModel f x (nativeTubeCartesianFrame K x i))

/-- Actual covariant Leibniz rule assembled in all four rows. -/
theorem nativeCartesianRows_smul (K : Representative)
    (C : TangentMatrixForm sourceModel (M := nativeTubeSourceOpen K))
    (hC : ∀ p v, C p v ∈ su2)
    (f : nativeTubeSourceOpen K → ℝ) (g : nativeTubeSourceOpen K → RealForm)
    (x : nativeTubeSourceOpen K)
    (hf : MDifferentiableAt sourceModel 𝓘(ℝ,ℝ) f x)
    (hg : ∀ j : Fin 4, MDifferentiableAt sourceModel 𝓘(ℝ,HilbertSU2) (fun y => g y j) x) :
    nativeCartesianRows K C hC (fun y => f y • g y) x =
      f x • nativeCartesianRows K C hC g x +
        SpatialHessian.cliffordVector (nativeCartesianScalarGradient K f x) (g x) := by
  have hd (i : Fin 3) (j : Fin 4) :
      hilbertNativeAdjointConnection sourceModel C hC (fun y => (f y • g y) j) x
          (nativeTubeCartesianFrame K x i) =
        f x • hilbertNativeAdjointConnection sourceModel C hC (fun y => g y j) x
          (nativeTubeCartesianFrame K x i) +
        mvfderiv sourceModel f x (nativeTubeCartesianFrame K x i) • g x j := by
    change hilbertNativeAdjointConnection sourceModel C hC (f • (fun y => g y j)) x _ = _
    simp only [hilbertNativeAdjointConnection_apply,mvfderiv_smul hf (hg j),
      Pi.smul_apply',add_apply,smul_apply,ContinuousLinearMap.smulRight_apply,map_smul,smul_add]
    abel
  unfold nativeCartesianRows
  simp_rw [hd]
  apply PiLp.ext
  intro j
  fin_cases j <;>
    simp [cartesianRowVector,SpatialHessian.cliffordVector,
      nativeCartesianScalarGradient] <;> module

theorem nativeCartesianRows_smul_error_norm (K : Representative)
    (C : TangentMatrixForm sourceModel (M := nativeTubeSourceOpen K))
    (hC : ∀ p v, C p v ∈ su2)
    (f : nativeTubeSourceOpen K → ℝ) (g : nativeTubeSourceOpen K → RealForm)
    (x : nativeTubeSourceOpen K)
    (hf : MDifferentiableAt sourceModel 𝓘(ℝ,ℝ) f x)
    (hg : ∀ j : Fin 4, MDifferentiableAt sourceModel 𝓘(ℝ,HilbertSU2) (fun y => g y j) x) :
    ‖nativeCartesianRows K C hC (fun y => f y • g y) x -
      f x • nativeCartesianRows K C hC g x‖ =
      ‖nativeCartesianScalarGradient K f x‖ * ‖g x‖ := by
  rw [nativeCartesianRows_smul K C hC f g x hf hg,add_sub_cancel_left,
    SpatialHessian.norm_cliffordVector]

theorem coveredExtendedCoefficients_multiply (K : Representative) (n : ℕ)
    (f : Complement K → ℝ) (hf : ContMDiff (𝓡 3) 𝓘(ℝ,ℝ) ∞ f)
    (u : SmoothExtended K) (x : nativeTubeSourceOpen K) :
    coveredExtendedCoefficients K n (smoothNativeField K (nativeConeSmoothMultiply K f hf u)) x =
      f (nativeTubeCoveredParam K n x) • coveredExtendedCoefficients K n (smoothNativeField K u) x := by
  apply PiLp.ext
  intro j
  fin_cases j <;> rfl

/-- The literal original Hessian of the literal scalar-multiplied smooth
field.  Both differentiability inputs are supplied by original smoothness. -/
theorem coveredExtendedCoefficients_hessian_multiply (K : Representative) {n : ℕ}
    (hn : n ≠ 0) (z0 : Circle)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ p v, A p v ∈ su2)
    (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ,Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))
    (f : Complement K → ℝ) (hf : ContMDiff (𝓡 3) 𝓘(ℝ,ℝ) ∞ f)
    (u : SmoothExtended K) (x : nativeTubeSourceOpen K) (hx : ‖x.1.2‖ < innerRadius K) :
    coveredExtendedCoefficients K n
      (smoothNativeField K (nativeConeExtendedHessian K (nu := (n : ℝ))
        (by exact_mod_cast hn) z0 A hA hreg (nativeConeSmoothMultiply K f hf u))) x =
      f (nativeTubeCoveredParam K n x) • coveredExtendedCoefficients K n
        (smoothNativeField K (nativeConeExtendedHessian K (nu := (n : ℝ))
          (by exact_mod_cast hn) z0 A hA hreg u)) x +
      SpatialHessian.cliffordVector
        (nativeCartesianScalarGradient K (fun y => f (nativeTubeCoveredParam K n y)) x)
        (coveredExtendedCoefficients K n (smoothNativeField K u) x) := by
  rw [coveredExtendedCoefficients_hessian K hn z0 A hA hreg _ x hx,
    coveredExtendedCoefficients_hessian K hn z0 A hA hreg u x hx]
  have he : coveredExtendedCoefficients K n
      (smoothNativeField K (nativeConeSmoothMultiply K f hf u)) =
      fun y => f (nativeTubeCoveredParam K n y) •
        coveredExtendedCoefficients K n (smoothNativeField K u) y :=
    funext (coveredExtendedCoefficients_multiply K n f hf u)
  rw [he]
  exact nativeCartesianRows_smul K _ _ _ _ x
    ((hf.comp (nativeTubeCoveredParam_contMDiff K n)).mdifferentiable (by simp) x)
    (fun j => (coveredExtendedCoefficients_component_contMDiff K n u j).mdifferentiable (by simp) x)

/-- The radial cutoff descends through the SAME finite tube cover. -/
theorem nativeConeCesaroCutoff_cover (K : Representative) (n N : ℕ)
    (x : nativeTubeSourceOpen K) :
    nativeConeCesaroCutoff K N (nativeTubeCoveredParam K n x) =
      nativeTubeSourceCesaroCutoff (nativeConeCesaroBaseRadius K) N x.val := by
  have hp : nativeTubeCoveredParam K n x ∈ puncturedTube K :=
    nativeTubeParam_mem_puncturedTube K (nativeTubeSourceCover K n x)
  rw [nativeConeCesaroCutoff,if_pos hp]
  change nativeTubeSourceCesaroCutoff _ _ (tubeInverse K (nativeTubeParam K
    (nativeTubeSourceCover K n x))) = _
  rw [tubeInverse_nativeTubeParam]
  exact nativeTubeSourceCesaroCutoff_cover _ _ n x.val

theorem coveredExtendedCoefficients_sub (K : Representative) (n : ℕ)
    (u v : SmoothExtended K) (x : nativeTubeSourceOpen K) :
    coveredExtendedCoefficients K n (smoothNativeField K (u-v)) x =
      coveredExtendedCoefficients K n (smoothNativeField K u) x -
        coveredExtendedCoefficients K n (smoothNativeField K v) x := by
  apply PiLp.ext
  intro j
  fin_cases j <;> rfl

def nativeConeCutoffHessianError (K : Representative) {nu : ℝ} (hnu : nu ≠ 0)
    (z0 : Circle) (A : TangentMatrixForm (𝓡 3) (M := Complement K))
    (hA : ∀ p v, A p v ∈ su2)
    (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ,Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))
    (f : Complement K → ℝ) (hf : ContMDiff (𝓡 3) 𝓘(ℝ,ℝ) ∞ f)
    (u : SmoothExtended K) : SmoothExtended K :=
  nativeConeExtendedHessian K hnu z0 A hA hreg (nativeConeSmoothMultiply K f hf u) -
    nativeConeSmoothMultiply K f hf (nativeConeExtendedHessian K hnu z0 A hA hreg u)

theorem nativeConeCutoffHessianError_covered (K : Representative) {n : ℕ}
    (hn : n ≠ 0) (z0 : Circle)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ p v, A p v ∈ su2)
    (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ,Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))
    (f : Complement K → ℝ) (hf : ContMDiff (𝓡 3) 𝓘(ℝ,ℝ) ∞ f)
    (u : SmoothExtended K) (x : nativeTubeSourceOpen K) (hx : ‖x.1.2‖ < innerRadius K) :
    coveredExtendedCoefficients K n
      (smoothNativeField K (nativeConeCutoffHessianError K (nu := (n : ℝ))
        (by exact_mod_cast hn) z0 A hA hreg f hf u)) x =
      SpatialHessian.cliffordVector
        (nativeCartesianScalarGradient K (fun y => f (nativeTubeCoveredParam K n y)) x)
        (coveredExtendedCoefficients K n (smoothNativeField K u) x) := by
  rw [nativeConeCutoffHessianError,coveredExtendedCoefficients_sub,
    coveredExtendedCoefficients_hessian_multiply K hn z0 A hA hreg f hf u x hx,
    coveredExtendedCoefficients_multiply,add_sub_cancel_left]

/-- Exact physical error norm.  The original normalized longitude and
full finite-cover coefficient transport have already been proved. -/
theorem nativeConeCutoffHessianError_norm (K : Representative) {n : ℕ}
    (hn : n ≠ 0) (z0 : Circle)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ p v, A p v ∈ su2)
    (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ,Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))
    (f : Complement K → ℝ) (hf : ContMDiff (𝓡 3) 𝓘(ℝ,ℝ) ∞ f)
    (u : SmoothExtended K) (x : nativeTubeSourceOpen K) (hx : ‖x.1.2‖ < innerRadius K) :
    ‖fieldCoordinates K (n : ℝ) z0
      (smoothNativeField K (nativeConeCutoffHessianError K (nu := (n : ℝ))
        (by exact_mod_cast hn) z0 A hA hreg f hf u)) (nativeTubeCoveredParam K n x)‖ =
      ‖nativeCartesianScalarGradient K (fun y => f (nativeTubeCoveredParam K n y)) x‖ *
        ‖fieldCoordinates K (n : ℝ) z0 (smoothNativeField K u) (nativeTubeCoveredParam K n x)‖ := by
  have herr := regularCoverCoefficients_norm K hn 0 z0
    (smoothNativeField K (nativeConeCutoffHessianError K (nu := (n : ℝ))
      (by exact_mod_cast hn) z0 A hA hreg f hf u)) x hx.le
  have hu := regularCoverCoefficients_norm K hn 0 z0 (smoothNativeField K u) x hx.le
  simp only [regularCoverCoefficients,extendedGauge_norm] at herr hu
  rw [← herr,nativeConeCutoffHessianError_covered K hn z0 A hA hreg f hf u x hx,
    SpatialHessian.norm_cliffordVector,hu]

/-- Locality of the original linear Hessian gives exact equality from
equal germs of both actual input fields. -/
theorem nativeConeExtendedHessian_eq_of_eventuallyEq (K : Representative)
    {nu : ℝ} (hnu : nu ≠ 0) (z0 : Circle)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ p v, A p v ∈ su2)
    (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ,Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))
    (u v : SmoothExtended K) {p : Complement K}
    (h0 : (fun q => u.1 q) =ᶠ[𝓝 p] (fun q => v.1 q))
    (h1 : ∀ᶠ q in 𝓝 p, u.2 q = v.2 q) :
    smoothNativeField K (nativeConeExtendedHessian K hnu z0 A hA hreg u) p =
      smoothNativeField K (nativeConeExtendedHessian K hnu z0 A hA hreg v) p := by
  have h := nativeConeExtendedHessian_locality K hnu z0 A hA hreg (u-v)
    (h0.mono fun q hq => by change u.1 q-v.1 q=0; exact sub_eq_zero.mpr hq)
    (h1.mono fun q hq => by change u.2 q-v.2 q=0; exact sub_eq_zero.mpr hq)
  rw [(nativeConeExtendedHessian K hnu z0 A hA hreg).map_sub u v] at h
  exact Prod.ext (sub_eq_zero.mp h.1) (sub_eq_zero.mp h.2)

theorem nativeConeCesaroHessianError_zero_off_inner (K : Representative)
    {nu : ℝ} (hnu : nu ≠ 0) (z0 : Circle)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ p v, A p v ∈ su2)
    (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ,Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))
    (u : SmoothExtended K) (N : ℕ) (p : Complement K)
    (hp : p ∉ complementTubeBall K (innerRadius K)) :
    smoothNativeField K (nativeConeCutoffHessianError K hnu z0 A hA hreg
      (nativeConeCesaroCutoff K N) (nativeConeCesaroCutoff_contMDiff K N) u) p = 0 := by
  have hf := nativeConeCesaroCutoff_eventually_one_off_inner K N p hp
  have he := nativeConeExtendedHessian_eq_of_eventuallyEq K hnu z0 A hA hreg
    (nativeConeSmoothMultiply K (nativeConeCesaroCutoff K N)
      (nativeConeCesaroCutoff_contMDiff K N) u) u
    (hf.mono fun q hq => by change nativeConeCesaroCutoff K N q • u.1 q=u.1 q; rw [hq,one_smul])
    (hf.mono fun q hq => by change nativeConeCesaroCutoff K N q • u.2 q=u.2 q; rw [hq,one_smul])
  have hfp : nativeConeCesaroCutoff K N p = 1 := hf.self_of_nhds
  change smoothNativeField K (nativeConeExtendedHessian K hnu z0 A hA hreg
      (nativeConeSmoothMultiply K (nativeConeCesaroCutoff K N)
        (nativeConeCesaroCutoff_contMDiff K N) u)) p -
    nativeConeCesaroCutoff K N p •
      smoothNativeField K (nativeConeExtendedHessian K hnu z0 A hA hreg u) p = 0
  rw [he,hfp,one_smul,sub_self]

#print axioms nativeCartesianRows_smul
#print axioms coveredExtendedCoefficients_hessian_multiply
#print axioms nativeConeCesaroCutoff_cover
#print axioms nativeConeCutoffHessianError_norm
#print axioms nativeConeCesaroHessianError_zero_off_inner
end KnotHolonomy.ContractRevision20261030.NativeConeCutoffCommutator
