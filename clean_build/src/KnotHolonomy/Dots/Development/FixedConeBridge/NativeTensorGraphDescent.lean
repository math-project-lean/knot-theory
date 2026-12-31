import KnotHolonomy.Dots.Development.FixedConeBridge.NativeL2Descent
import KnotHolonomy.Dots.Development.SingularAnalysis.NativeTensorCompactTest
import KnotHolonomy.Dots.Development.SingularAnalysis.NativeCartesianTestRegularity
import KnotHolonomy.Dots.Development.SingularAnalysis.RegularCoverNativeWeakTest
import KnotHolonomy.Dots.Development.SingularAnalysis.FixedConeCoreLinear
import KnotHolonomy.Dots.Development.SingularAnalysis.FixedConeMinimalHessian

/-!
# Actual native compact-core descent of tensor-equivariant graph sequences

The compact native field is constructed by the supplied tensor descent theorem.
Both its original native value and its original Hessian output equal the same
continuous whole-source descent applied to the literal covered source classes.
The finite-degree pairing and genuine support prove these identifications.
No native target equality or minimal-domain membership is an input.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
open Set Function Filter Topology Manifold MeasureTheory Bundle
open scoped Manifold ContDiff InnerProductSpace Matrix Matrix.Norms.Elementwise

namespace KnotHolonomy.Dots.Development.FixedConeBridge
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Family.KnotTubeMap
open SingularAnalysis SingularAnalysis.FixedCone SU2OneForm
open SphereIntegration ReferenceConnection GaugeGeometry ManifoldConnections
open KnotHolonomy.Analysis.SU2AngularConnection
attribute [local instance] nativeTubeSourceBorel nativeTubeSourceBorelSpace

/-- The actual punctured compact source value, transported across the null axis. -/
def nativeTensorSourceValue (K : Representative) {R : ℝ} (hR : R ≤ innerRadius K)
    (F : nativeTubeSourceOpen K → RealForm)
    (hsm : ContMDiff sourceModel 𝓘(ℝ,RealForm) ∞ F) (hc : HasCompactSupport F) :
    WholeRegularSourceL2 K R :=
  (regularSourceL2Equiv K hR).symm ((regularSourceCompactTest_memLp K hR F hsm hc).toLp F)

/-- The actual original-A covered Cartesian output, in the same whole-source space. -/
def nativeTensorSourceOutput (K : Representative) (n ell : ℕ) {R : ℝ} (hR : R ≤ innerRadius K)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ p v, A p v ∈ su2)
    (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ,Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))
    (F : nativeTubeSourceOpen K → RealForm)
    (hsm : ContMDiff sourceModel 𝓘(ℝ,RealForm) ∞ F) (hc : HasCompactSupport F) :
    WholeRegularSourceL2 K R :=
  (regularSourceL2Equiv K hR).symm
    ((nativeRegularCartesianTest_output_memLp K n ell hR A hA hreg F hsm hc).toLp
      (nativeCartesianRows K (nativeRegularMatrix K n ell A) (nativeRegularMatrix_su2 K n ell A hA) F))

private theorem nativeWholeSourceDescent_of_field_match (K : Representative) {n : ℕ} (hn : n ≠ 0)
    (ell : ℕ) (z₀ : Circle) (b : Complement K) {R : ℝ} (hR : R ≤ innerRadius K)
    (v : NativeField K) (hv : NativeMemL2 K (n : ℝ) z₀ v)
    (hs : tsupport (fieldCoordinates K (n : ℝ) z₀ v) ⊆ complementTubeBall K R)
    (F : nativeTubeSourceOpen K → RealForm) (hF : MemLp F 2 (regularOpenSourceMeasure K R))
    (hmatch : regularCoverCoefficients K n ell v =ᵐ[regularOpenSourceMeasure K R] F) :
    nativeWholeSourceDescent K hn ell z₀ b hR
      ((regularSourceL2Equiv K hR).symm (hF.toLp F)) = toH K (n : ℝ) z₀ v hv := by
  have hT : regularCoverL2Map K hn ell z₀ b hR (toH K (n : ℝ) z₀ v hv) = hF.toLp F := by
    apply Lp.ext
    filter_upwards [regularCoverL2Map_toH_ae K hn ell z₀ b hR v hv,
      hF.coeFn_toLp, hmatch] with x hx hf hm
    rw [hx, hf, hm]
  have hW : wholeRegularCoverL2Map K hn ell z₀ b hR (toH K (n : ℝ) z₀ v hv) =
      (regularSourceL2Equiv K hR).symm (hF.toLp F) := by
    change (regularSourceL2Equiv K hR).symm
      (regularCoverL2Map K hn ell z₀ b hR (toH K (n : ℝ) z₀ v hv)) = _
    exact congrArg (regularSourceL2Equiv K hR).symm hT
  rw [← hW]
  exact nativeWholeSourceDescent_toH_supported K hn ell z₀ b hR v hv hs

/-- Every actual smooth compact tensor-equivariant source test supplies a
genuine original compact-core field; both native graph coordinates equal the
continuous inverse applied to the corresponding literal source classes. -/
theorem exists_native_tensor_core_graph_descent (K : Representative) {n : ℕ} (hn : n ≠ 0)
    (ell : ℕ) (z₀ : Circle) (b : Complement K) {R : ℝ} (hR : R ≤ innerRadius K)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ p v, A p v ∈ su2)
    (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ,Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))
    (F : nativeTubeSourceOpen K → RealForm) (hF : NativeTensorDeckEquivariant K n ell F)
    (hsm : ContMDiff sourceModel 𝓘(ℝ,RealForm) ∞ F) (hc : HasCompactSupport F)
    (hs : tsupport F ⊆ {x : nativeTubeSourceOpen K | ‖x.1.2‖ < R}) :
    ∃ v : compactSmoothCore K (n : ℝ) z₀,
      tsupport (fieldCoordinates K (n : ℝ) z₀ (smoothNativeField K v.val)) ⊆ complementTubeBall K R ∧
      compactCoreToH K z₀ (by exact_mod_cast Nat.pos_of_ne_zero hn) v =
        nativeWholeSourceDescent K hn ell z₀ b hR (nativeTensorSourceValue K hR F hsm hc) ∧
      compactCoreToH K z₀ (by exact_mod_cast Nat.pos_of_ne_zero hn)
        (compactCoreHessian K z₀ (by exact_mod_cast Nat.pos_of_ne_zero hn) A hA hreg v) =
        nativeWholeSourceDescent K hn ell z₀ b hR
          (nativeTensorSourceOutput K n ell hR A hA hreg F hsm hc) := by
  obtain ⟨v,hv,hvs,hmatch⟩ := exists_native_tensor_compact_test K hn ell z₀ hR F hF hsm hc hs
  have hnu : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  let vc : compactSmoothCore K (n : ℝ) z₀ := ⟨v,hv⟩
  have hvF : regularCoverCoefficients K n ell (smoothNativeField K v) =ᵐ[
      regularOpenSourceMeasure K R] F := by
    filter_upwards [regularOpenSourceMeasure_ae_radius K hR] with x hx
    exact hmatch x (hx.le.trans hR)
  have hbF : regularCoverCoefficients K n ell
      (smoothNativeField K (nativeConeExtendedHessian K hnu.ne' z₀ A hA hreg v)) =ᵐ[
      regularOpenSourceMeasure K R]
      nativeCartesianRows K (nativeRegularMatrix K n ell A) (nativeRegularMatrix_su2 K n ell A hA) F := by
    filter_upwards [regularOpenSourceMeasure_ae_radius K hR] with x hx
    rw [regularCoverCoefficients_hessian K hn ell z₀ A hA hreg v x (hx.trans_le hR)]
    apply nativeCartesianRows_congr_germ
    have hopen : IsOpen {y : nativeTubeSourceOpen K | ‖y.1.2‖ < innerRadius K} :=
      isOpen_lt (continuous_snd.comp continuous_subtype_val).norm continuous_const
    filter_upwards [hopen.mem_nhds (hx.trans_le hR)] with y hy
    exact hmatch y hy.le
  refine ⟨vc, hvs, ?_, ?_⟩
  · change toH K (n : ℝ) z₀ (smoothNativeField K v)
      (smoothNativeField_memL2 K hnu z₀ v hv) = _
    symm
    exact nativeWholeSourceDescent_of_field_match K hn ell z₀ b hR
      (smoothNativeField K v) (smoothNativeField_memL2 K hnu z₀ v hv) hvs F
      (regularSourceCompactTest_memLp K hR F hsm hc) hvF
  · change toH K (n : ℝ) z₀
      (smoothNativeField K (nativeConeExtendedHessian K hnu.ne' z₀ A hA hreg v))
      (compactHessian_output_memL2 K hnu z₀ A hA hreg v hv) = _
    symm
    exact nativeWholeSourceDescent_of_field_match K hn ell z₀ b hR
      (smoothNativeField K (nativeConeExtendedHessian K hnu.ne' z₀ A hA hreg v))
      (compactHessian_output_memL2 K hnu z₀ A hA hreg v hv)
      ((nativeConeExtendedHessian_tsupport K hnu.ne' z₀ A hA hreg v).trans hvs)
      (nativeCartesianRows K (nativeRegularMatrix K n ell A) (nativeRegularMatrix_su2 K n ell A hA) F)
      (nativeRegularCartesianTest_output_memLp K n ell hR A hA hreg F hsm hc) hbF

/-- A convergent sequence of the actual source graph classes descends to a
sequence in the unchanged native compact core, with both original coordinates
converging under the same continuous inverse. -/
theorem native_tensor_core_graph_tendsto (K : Representative) {n : ℕ} (hn : n ≠ 0)
    (ell : ℕ) (z₀ : Circle) (b : Complement K) {R : ℝ} (hR : R ≤ innerRadius K)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ p v, A p v ∈ su2)
    (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ,Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))
    (F : ℕ → nativeTubeSourceOpen K → RealForm)
    (hF : ∀ k, NativeTensorDeckEquivariant K n ell (F k))
    (hsm : ∀ k, ContMDiff sourceModel 𝓘(ℝ,RealForm) ∞ (F k))
    (hc : ∀ k, HasCompactSupport (F k))
    (hs : ∀ k, tsupport (F k) ⊆ {x : nativeTubeSourceOpen K | ‖x.1.2‖ < R})
    (U G : WholeRegularSourceL2 K R)
    (hfg : Tendsto (fun k => (nativeTensorSourceValue K hR (F k) (hsm k) (hc k),
      nativeTensorSourceOutput K n ell hR A hA hreg (F k) (hsm k) (hc k))) atTop (𝓝 (U,G))) :
    ∃ v : ℕ → compactSmoothCore K (n : ℝ) z₀,
      (∀ k, tsupport (fieldCoordinates K (n : ℝ) z₀ (smoothNativeField K (v k).val)) ⊆
        complementTubeBall K R) ∧
      Tendsto (fun k =>
        (compactCoreToH K z₀ (by exact_mod_cast Nat.pos_of_ne_zero hn) (v k),
          compactCoreToH K z₀ (by exact_mod_cast Nat.pos_of_ne_zero hn)
            (compactCoreHessian K z₀ (by exact_mod_cast Nat.pos_of_ne_zero hn) A hA hreg (v k))))
        atTop (𝓝 (nativeWholeSourceDescent K hn ell z₀ b hR U,
          nativeWholeSourceDescent K hn ell z₀ b hR G)) := by
  choose v hvs hv0 hv1 using fun k =>
    exists_native_tensor_core_graph_descent K hn ell z₀ b hR A hA hreg
      (F k) (hF k) (hsm k) (hc k) (hs k)
  refine ⟨v, hvs, ?_⟩
  have hh : Continuous (fun p : WholeRegularSourceL2 K R × WholeRegularSourceL2 K R =>
      (nativeWholeSourceDescent K hn ell z₀ b hR p.1,
        nativeWholeSourceDescent K hn ell z₀ b hR p.2)) := by fun_prop
  have h := (hh.tendsto _).comp hfg
  simpa only [comp_def, hv0, hv1] using h

/-- The actual native graph limit belongs to the original minimal Hessian,
derived from the just-constructed compact native graph sequence. -/
theorem native_tensor_graph_limit_mem_minimal (K : Representative) {n : ℕ} (hn : n ≠ 0)
    (ell : ℕ) (z₀ : Circle) (b : Complement K) {R : ℝ} (hR : R ≤ innerRadius K)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ p v, A p v ∈ su2)
    (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ,Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))
    (F : ℕ → nativeTubeSourceOpen K → RealForm)
    (hF : ∀ k, NativeTensorDeckEquivariant K n ell (F k))
    (hsm : ∀ k, ContMDiff sourceModel 𝓘(ℝ,RealForm) ∞ (F k))
    (hc : ∀ k, HasCompactSupport (F k))
    (hs : ∀ k, tsupport (F k) ⊆ {x : nativeTubeSourceOpen K | ‖x.1.2‖ < R})
    (U G : WholeRegularSourceL2 K R)
    (hfg : Tendsto (fun k => (nativeTensorSourceValue K hR (F k) (hsm k) (hc k),
      nativeTensorSourceOutput K n ell hR A hA hreg (F k) (hsm k) (hc k))) atTop (𝓝 (U,G))) :
    (nativeWholeSourceDescent K hn ell z₀ b hR U, nativeWholeSourceDescent K hn ell z₀ b hR G) ∈
      (minimalHessian K (by exact_mod_cast Nat.pos_of_ne_zero hn) z₀ A hA hreg).graph := by
  obtain ⟨v, _, hv⟩ := native_tensor_core_graph_tendsto K hn ell z₀ b hR A hA hreg
    F hF hsm hc hs U G hfg
  rw [minimalHessian_graph_submodule]
  change (nativeWholeSourceDescent K hn ell z₀ b hR U, nativeWholeSourceDescent K hn ell z₀ b hR G) ∈
    closure (Set.range (fun v : compactSmoothCore K (n : ℝ) z₀ =>
      (compactCoreToH K z₀ (by exact_mod_cast Nat.pos_of_ne_zero hn) v,
        compactCoreToH K z₀ (by exact_mod_cast Nat.pos_of_ne_zero hn)
          (compactCoreHessian K z₀ (by exact_mod_cast Nat.pos_of_ne_zero hn) A hA hreg v))))
  apply isClosed_closure.mem_of_tendsto hv
  exact Eventually.of_forall (fun k => subset_closure ⟨v k, rfl⟩)

end KnotHolonomy.Dots.Development.FixedConeBridge
