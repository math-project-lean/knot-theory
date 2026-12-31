import Mathlib.Analysis.InnerProductSpace.LinearMap
import KnotHolonomy.Dots.Development.SphereIntegration.PatchedConeCoframeRegularity
import KnotHolonomy.Dots.Development.SphereIntegration.ConeHessianSupport
import KnotHolonomy.Dots.Development.SphereIntegration.CoordinateFrame
import KnotHolonomy.Dots.Development.SphereIntegration.PatchedConeCoordinateGram
import KnotHolonomy.Dots.Development.SphereIntegration.ConeDivergenceGeometry
import KnotHolonomy.Dots.Development.GaugeGeometry.ManifoldMatrixCalculus
import KnotHolonomy.Dots.Development.GaugeGeometry.NativeConcrete
import KnotHolonomy.Dots.Development.GaugeGeometry.NativeHilbertGauge
import KnotHolonomy.Dots.Development.GaugeGeometry.NativeExterior
import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear
import Mathlib.Geometry.Manifold.VectorBundle.Hom
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.Topology.Order.Compact
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Geometry.Manifold.VectorBundle.Tangent
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import KnotHolonomy.Dots.Development.SphereIntegration.PatchedConeVolumeCoordinates
import Mathlib.Geometry.Manifold.VectorField.LieBracket
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.MeasureTheory.Measure.WithDensity
import KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelCoreWeakTests
import KnotHolonomy.Dots.Development.FlatCorrespondence.ComplementBasedGauge
import KnotHolonomy.Dots.Development.SphereIntegration.ComplementChart
import KnotHolonomy.Geometry.OrientedSphereChart
import KnotHolonomy.Dots.Development.SingularAnalysis.FixedConeFibers
import KnotHolonomy.Dots.Development.GaugeGeometry.NativeSmoothDifferential
import KnotHolonomy.Dots.Development.SphereIntegration.PatchedConeHodgeRegularity
import KnotHolonomy.Dots.Development.SphereIntegration.ConeSmoothDivergence
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.Normed.Operator.LinearIsometry
import Mathlib.Tactic.FunProp
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! Source candidate for the fixed actual native-to-WL1 private contract.
No parser, Lean typecheck, artifact, export, or recursive-axiom qualification has
been performed.  All original successful sources remain immutable. -/
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
set_option maxHeartbeats 2000000

open Set Function Filter Topology Manifold MeasureTheory Bundle
open KnotHolonomy.Geometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.BoundaryTransport
open KnotHolonomy.Dots.Development
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone
open KnotHolonomy.Dots.Development.SingularAnalysis.SU2HilbertTrace
open KnotHolonomy.Dots.Development.FlatCorrespondence
open scoped BigOperators ENNReal NNReal Manifold ContDiff InnerProductSpace Matrix Matrix.Norms.Elementwise

noncomputable section
namespace KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput

abbrev NativeWL1R3 : Type := EuclideanSpace ℝ (Fin 3)

-- BEGIN CP128 DATA WHOLE FUNCTION RFL NativeWL1R3
private theorem native_input_Data_NativeWL1R3_whole_rfl :
    (@KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeWL1R3 :
      Type
    ) =
    (
      EuclideanSpace ℝ (Fin 3)
    ) := rfl
-- END CP128 DATA WHOLE FUNCTION RFL NativeWL1R3
abbrev NativeWL1HSU2 : Type :=
  _root_.KnotHolonomy.Dots.Development.SingularAnalysis.SU2HilbertTrace.HilbertSU2

-- BEGIN CP128 DATA WHOLE FUNCTION RFL NativeWL1HSU2
private theorem native_input_Data_NativeWL1HSU2_whole_rfl :
    (@KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeWL1HSU2 :
      Type
    ) =
    (
      _root_.KnotHolonomy.Dots.Development.SingularAnalysis.SU2HilbertTrace.HilbertSU2
    ) := rfl
-- END CP128 DATA WHOLE FUNCTION RFL NativeWL1HSU2
abbrev NativeChartR3 : Type :=
  _root_.KnotHolonomy.Geometry.OrientedSphereChart.R3

-- BEGIN CP128 DATA WHOLE FUNCTION RFL NativeChartR3
private theorem native_input_Data_NativeChartR3_whole_rfl :
    (@KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeChartR3 :
      Type
    ) =
    (
      _root_.KnotHolonomy.Geometry.OrientedSphereChart.R3
    ) := rfl
-- END CP128 DATA WHOLE FUNCTION RFL NativeChartR3

-- The following private unitary body is copied exactly from the sealed fragment.
private abbrev CP127HSU2 : Type :=
  _root_.KnotHolonomy.Dots.Development.SingularAnalysis.SU2HilbertTrace.HilbertSU2

private abbrev CP127ActualSU2 : Type :=
  _root_.KnotHolonomy.Analysis.SU2AngularConnection.su2

private abbrev CP127Matrix : Type := Matrix (Fin 2) (Fin 2) ℂ

private abbrev cp127ToActual : CP127HSU2 ≃L[ℝ] CP127ActualSU2 :=
  _root_.KnotHolonomy.Dots.Development.SingularAnalysis.SU2HilbertTrace.toActual

private abbrev cp127ToMatrix : CP127HSU2 →L[ℝ] CP127Matrix :=
  _root_.KnotHolonomy.Dots.Development.SingularAnalysis.SU2HilbertTrace.toMatrix

private theorem cp127_genuine_aliases :
    cp127ToActual =
      _root_.KnotHolonomy.Dots.Development.SingularAnalysis.SU2HilbertTrace.toActual ∧
    cp127ToMatrix =
      _root_.KnotHolonomy.Dots.Development.SingularAnalysis.SU2HilbertTrace.toMatrix :=
  ⟨rfl, rfl⟩

/-- Conjugation stays in the actual skew-Hermitian trace-zero matrix subtype. -/
private def cp127ActualConjugate
    (g : CP127Matrix) (hg_left : Matrix.conjTranspose g * g = 1)
    (X : CP127ActualSU2) : CP127ActualSU2 :=
  ⟨g * (X : CP127Matrix) * Matrix.conjTranspose g, by
    have hskew :
        Matrix.conjTranspose (X : CP127Matrix) = -(X : CP127Matrix) :=
      X.property.1
    have htrace : Matrix.trace (X : CP127Matrix) = 0 := X.property.2
    constructor
    · simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        hskew, mul_neg, neg_mul, mul_assoc]
    · rw [Matrix.trace_mul_cycle g (X : CP127Matrix) (Matrix.conjTranspose g),
        hg_left, one_mul]
      exact htrace⟩

/-- Transport uses the genuine continuous linear equivalence, not a norm equality. -/
private def cp127HilbertConjugate
    (g : CP127Matrix) (hg_left : Matrix.conjTranspose g * g = 1)
    (x : CP127HSU2) : CP127HSU2 :=
  cp127ToActual.symm (cp127ActualConjugate g hg_left (cp127ToActual x))

private theorem cp127HilbertConjugate_matrix
    (g : CP127Matrix) (hg_left : Matrix.conjTranspose g * g = 1)
    (x : CP127HSU2) :
    cp127ToMatrix (cp127HilbertConjugate g hg_left x) =
      g * cp127ToMatrix x * Matrix.conjTranspose g := by
  change
    _root_.KnotHolonomy.Dots.Development.SingularAnalysis.SU2HilbertTrace.toMatrix
      (_root_.KnotHolonomy.Dots.Development.SingularAnalysis.SU2HilbertTrace.toActual.symm
        (cp127ActualConjugate g hg_left
          (_root_.KnotHolonomy.Dots.Development.SingularAnalysis.SU2HilbertTrace.toActual x))) = _
  rw [_root_.KnotHolonomy.Dots.Development.SingularAnalysis.SU2HilbertTrace.toMatrix_symm]
  rfl

private theorem cp127ToMatrix_injective : Function.Injective cp127ToMatrix := by
  intro x y h
  apply cp127ToActual.injective
  apply Subtype.ext
  exact h

/-- The inverse is conjugation by the conjugate transpose, with both identities explicit. -/
private def cp127HilbertConjugateEquiv
    (g : CP127Matrix) (hg_left : Matrix.conjTranspose g * g = 1)
    (hg_right : g * Matrix.conjTranspose g = 1) :
    CP127HSU2 ≃ₗ[ℝ] CP127HSU2 where
  toFun := cp127HilbertConjugate g hg_left
  invFun := cp127HilbertConjugate (Matrix.conjTranspose g)
    (by simpa only [Matrix.conjTranspose_conjTranspose] using hg_right)
  left_inv x := by
    apply cp127ToMatrix_injective
    simp only [cp127HilbertConjugate_matrix, Matrix.conjTranspose_conjTranspose]
    calc
      _ = (Matrix.conjTranspose g * g) * cp127ToMatrix x *
          (Matrix.conjTranspose g * g) := by simp only [mul_assoc]
      _ = cp127ToMatrix x := by rw [hg_left]; simp
  right_inv x := by
    apply cp127ToMatrix_injective
    simp only [cp127HilbertConjugate_matrix, Matrix.conjTranspose_conjTranspose]
    calc
      _ = (g * Matrix.conjTranspose g) * cp127ToMatrix x *
          (g * Matrix.conjTranspose g) := by simp only [mul_assoc]
      _ = cp127ToMatrix x := by rw [hg_right]; simp
  map_add' x y := by
    apply cp127ToMatrix_injective
    simp only [cp127HilbertConjugate_matrix, map_add, mul_add, add_mul]
  map_smul' r x := by
    apply cp127ToMatrix_injective
    simp only [cp127HilbertConjugate_matrix, map_smul, mul_smul_comm, smul_mul_assoc]
    rfl

private theorem cp127HilbertConjugateEquiv_matrix
    (g : CP127Matrix) (hg_left : Matrix.conjTranspose g * g = 1)
    (hg_right : g * Matrix.conjTranspose g = 1) (x : CP127HSU2) :
    cp127ToMatrix (cp127HilbertConjugateEquiv g hg_left hg_right x) =
      g * cp127ToMatrix x * Matrix.conjTranspose g :=
  cp127HilbertConjugate_matrix g hg_left x

/-- The original Hilbert inner product is preserved by the exact negative-half-trace formula. -/
private theorem cp127HilbertConjugateEquiv_inner
    (g : CP127Matrix) (hg_left : Matrix.conjTranspose g * g = 1)
    (hg_right : g * Matrix.conjTranspose g = 1) (x y : CP127HSU2) :
    ⟪cp127HilbertConjugateEquiv g hg_left hg_right x,
      cp127HilbertConjugateEquiv g hg_left hg_right y⟫_ℝ = ⟪x, y⟫_ℝ := by
  rw [_root_.KnotHolonomy.Dots.Development.SingularAnalysis.SU2HilbertTrace.inner_eq_neg_half_trace,
    _root_.KnotHolonomy.Dots.Development.SingularAnalysis.SU2HilbertTrace.inner_eq_neg_half_trace,
    cp127HilbertConjugateEquiv_matrix, cp127HilbertConjugateEquiv_matrix]
  have hproduct :
      (g * cp127ToMatrix x * Matrix.conjTranspose g) *
          (g * cp127ToMatrix y * Matrix.conjTranspose g) =
        g * (cp127ToMatrix x * cp127ToMatrix y) * Matrix.conjTranspose g := by
    calc
      _ = g * cp127ToMatrix x * (Matrix.conjTranspose g * g) *
          cp127ToMatrix y * Matrix.conjTranspose g := by simp only [mul_assoc]
      _ = _ := by rw [hg_left]; simp only [mul_one, one_mul, mul_assoc]
  rw [hproduct,
    Matrix.trace_mul_cycle g (cp127ToMatrix x * cp127ToMatrix y)
      (Matrix.conjTranspose g), hg_left, one_mul]

/-- Fixed private contract: no determinant hypothesis and no additional provider. -/
private theorem hilbert_unitary_conjugation_exists :
    ∀ (g : Matrix (Fin 2) (Fin 2) ℂ),
      Matrix.conjTranspose g * g = 1 →
      g * Matrix.conjTranspose g = 1 →
      ∃ U :
        _root_.KnotHolonomy.Dots.Development.SingularAnalysis.SU2HilbertTrace.HilbertSU2 ≃ₗᵢ[ℝ]
          _root_.KnotHolonomy.Dots.Development.SingularAnalysis.SU2HilbertTrace.HilbertSU2,
        ∀ x :
          _root_.KnotHolonomy.Dots.Development.SingularAnalysis.SU2HilbertTrace.HilbertSU2,
          _root_.KnotHolonomy.Dots.Development.SingularAnalysis.SU2HilbertTrace.toMatrix (U x) =
            g *
              _root_.KnotHolonomy.Dots.Development.SingularAnalysis.SU2HilbertTrace.toMatrix x *
              Matrix.conjTranspose g := by
  intro g hg_left hg_right
  let e : CP127HSU2 ≃ₗ[ℝ] CP127HSU2 :=
    cp127HilbertConjugateEquiv g hg_left hg_right
  let U : CP127HSU2 ≃ₗᵢ[ℝ] CP127HSU2 :=
    { toLinearEquiv := e
      norm_map' := by
        intro x
        apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
        have h := cp127HilbertConjugateEquiv_inner g hg_left hg_right x x
        simpa only [real_inner_self_eq_norm_sq] using h }
  exact ⟨U, fun x => cp127HilbertConjugateEquiv_matrix g hg_left hg_right x⟩



-- Actual chart data; no arbitrary chart or metric is introduced.
def kphiNativeActualCE : NativeChartR3 ≃L[ℝ] NativeWL1R3 :=
  _root_.KnotHolonomy.Geometry.OrientedSphereChart.targetCoordinates

-- BEGIN CP128 DATA WHOLE FUNCTION RFL kphiNativeActualCE
private theorem native_input_Data_kphiNativeActualCE_whole_rfl :
    (@KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeActualCE :
      NativeChartR3 ≃L[ℝ] NativeWL1R3
    ) =
    (
      _root_.KnotHolonomy.Geometry.OrientedSphereChart.targetCoordinates
    ) := rfl
-- END CP128 DATA WHOLE FUNCTION RFL kphiNativeActualCE

def kphiNativeChartCenter (K : Representative) (z0 : Circle)
    (p0 : Complement K) : NativeWL1R3 :=
  kphiNativeActualCE (complementCoordinates K z0 p0)

-- BEGIN CP128 DATA WHOLE FUNCTION RFL kphiNativeChartCenter
private theorem native_input_Data_kphiNativeChartCenter_whole_rfl :
    (@KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeChartCenter :
      ∀ (K : Representative) (z0 : Circle)
          (p0 : Complement K),
        NativeWL1R3
    ) =
    (
      fun (K : Representative) (z0 : Circle)
        (p0 : Complement K) =>
        kphiNativeActualCE (complementCoordinates K z0 p0)
    ) := rfl
-- END CP128 DATA WHOLE FUNCTION RFL kphiNativeChartCenter

def kphiNativeCenteredCoordinates (K : Representative) (z0 : Circle)
    (p0 : Complement K) : Complement K → NativeWL1R3 :=
  fun p => kphiNativeActualCE (complementCoordinates K z0 p) -
    kphiNativeChartCenter K z0 p0

-- BEGIN CP128 DATA WHOLE FUNCTION RFL kphiNativeCenteredCoordinates
private theorem native_input_Data_kphiNativeCenteredCoordinates_whole_rfl :
    (@KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCenteredCoordinates :
      ∀ (K : Representative) (z0 : Circle)
          (p0 : Complement K),
        Complement K → NativeWL1R3
    ) =
    (
      fun (K : Representative) (z0 : Circle)
        (p0 : Complement K) =>
        fun p => kphiNativeActualCE (complementCoordinates K z0 p) -
          kphiNativeChartCenter K z0 p0
    ) := rfl
-- END CP128 DATA WHOLE FUNCTION RFL kphiNativeCenteredCoordinates

def kphiNativeCenteredDomain (K : Representative) (z0 : Circle)
    (p0 : Complement K) : TopologicalSpace.Opens NativeWL1R3 := by
  refine ⟨{x | kphiNativeActualCE.symm (x + kphiNativeChartCenter K z0 p0) ∈
    complementCoordinateOpen K z0}, ?_⟩
  exact (complementCoordinateOpen K z0).isOpen.preimage
    (kphiNativeActualCE.symm.continuous.comp (continuous_id.add continuous_const))

-- BEGIN CP128 DATA WHOLE FUNCTION RFL kphiNativeCenteredDomain
private theorem native_input_Data_kphiNativeCenteredDomain_whole_rfl :
    (@KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCenteredDomain :
      ∀ (K : Representative) (z0 : Circle)
          (p0 : Complement K),
        TopologicalSpace.Opens NativeWL1R3
    ) =
    (
      fun (K : Representative) (z0 : Circle)
        (p0 : Complement K) =>
        by
          refine ⟨{x | kphiNativeActualCE.symm (x + kphiNativeChartCenter K z0 p0) ∈
            complementCoordinateOpen K z0}, ?_⟩
          exact (complementCoordinateOpen K z0).isOpen.preimage
            (kphiNativeActualCE.symm.continuous.comp (continuous_id.add continuous_const))
    ) := rfl
-- END CP128 DATA WHOLE FUNCTION RFL kphiNativeCenteredDomain

def kphiNativePsi (K : Representative) (z0 : Circle)
    (p0 : Complement K) : NativeWL1R3 → Complement K := by
  classical
  exact fun x => if hx : x ∈ kphiNativeCenteredDomain K z0 p0 then
    (complementCoordinateDiffeomorph K z0).symm
      ⟨kphiNativeActualCE.symm (x + kphiNativeChartCenter K z0 p0), hx⟩
    else p0

-- BEGIN CP128 DATA WHOLE FUNCTION RFL kphiNativePsi
private theorem native_input_Data_kphiNativePsi_whole_rfl :
    (@KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativePsi :
      ∀ (K : Representative) (z0 : Circle)
          (p0 : Complement K),
        NativeWL1R3 → Complement K
    ) =
    (
      fun (K : Representative) (z0 : Circle)
        (p0 : Complement K) =>
        by
          classical
          exact fun x => if hx : x ∈ kphiNativeCenteredDomain K z0 p0 then
            (complementCoordinateDiffeomorph K z0).symm
              ⟨kphiNativeActualCE.symm (x + kphiNativeChartCenter K z0 p0), hx⟩
            else p0
    ) := rfl
-- END CP128 DATA WHOLE FUNCTION RFL kphiNativePsi

def kphiNativePatchIndex (K : Representative) (p0 : Complement K) :
    Complement K :=
  (complementSimplyConnectedOpenCover K).indexAt p0

-- BEGIN CP128 DATA WHOLE FUNCTION RFL kphiNativePatchIndex
private theorem native_input_Data_kphiNativePatchIndex_whole_rfl :
    (@KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativePatchIndex :
      ∀ (K : Representative) (p0 : Complement K),
        Complement K
    ) =
    (
      fun (K : Representative) (p0 : Complement K) =>
        (complementSimplyConnectedOpenCover K).indexAt p0
    ) := rfl
-- END CP128 DATA WHOLE FUNCTION RFL kphiNativePatchIndex

def kphiNativeCenteredPatch (K : Representative) (z0 : Circle)
    (p0 : Complement K) : Set NativeWL1R3 :=
  kphiNativeCenteredCoordinates K z0 p0 ''
    (complementSimplyConnectedOpenCover K).baseSet (kphiNativePatchIndex K p0)

-- BEGIN CP128 DATA WHOLE FUNCTION RFL kphiNativeCenteredPatch
private theorem native_input_Data_kphiNativeCenteredPatch_whole_rfl :
    (@KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCenteredPatch :
      ∀ (K : Representative) (z0 : Circle)
          (p0 : Complement K),
        Set NativeWL1R3
    ) =
    (
      fun (K : Representative) (z0 : Circle)
        (p0 : Complement K) =>
        kphiNativeCenteredCoordinates K z0 p0 ''
          (complementSimplyConnectedOpenCover K).baseSet (kphiNativePatchIndex K p0)
    ) := rfl
-- END CP128 DATA WHOLE FUNCTION RFL kphiNativeCenteredPatch

def kphiNativeCoordinateVector (K : Representative) (z0 : Circle)
    (p0 : Complement K) (i : Fin 3) (x : NativeWL1R3) :
    TangentSpace (𝓡 3) (kphiNativePsi K z0 p0 x) :=
  mfderiv 𝓘(ℝ, NativeWL1R3) (𝓡 3) (kphiNativePsi K z0 p0) x
    ((EuclideanSpace.basisFun (𝕜 := ℝ) (ι := Fin 3)) i)

-- BEGIN CP128 DATA WHOLE FUNCTION RFL kphiNativeCoordinateVector
private theorem native_input_Data_kphiNativeCoordinateVector_whole_rfl :
    (@KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCoordinateVector :
      ∀ (K : Representative) (z0 : Circle)
          (p0 : Complement K) (i : Fin 3) (x : NativeWL1R3),
        TangentSpace (𝓡 3) (kphiNativePsi K z0 p0 x)
    ) =
    (
      fun (K : Representative) (z0 : Circle)
        (p0 : Complement K) (i : Fin 3) (x : NativeWL1R3) =>
        mfderiv 𝓘(ℝ, NativeWL1R3) (𝓡 3) (kphiNativePsi K z0 p0) x
          ((EuclideanSpace.basisFun (𝕜 := ℝ) (ι := Fin 3)) i)
    ) := rfl
-- END CP128 DATA WHOLE FUNCTION RFL kphiNativeCoordinateVector

private theorem kphiNativeCenteredCoordinates_memDomain
    (K : Representative) (z0 : Circle) (p0 p : Complement K) :
    kphiNativeCenteredCoordinates K z0 p0 p ∈ kphiNativeCenteredDomain K z0 p0 := by
  change kphiNativeActualCE.symm
    ((kphiNativeActualCE (complementCoordinates K z0 p) -
      kphiNativeChartCenter K z0 p0) + kphiNativeChartCenter K z0 p0) ∈
      complementCoordinateOpen K z0
  simpa only [sub_add_cancel, ContinuousLinearEquiv.symm_apply_apply] using
    complementCoordinates_mem K z0 p

private theorem kphiNativeCenteredCoordinates_center
    (K : Representative) (z0 : Circle) (p0 : Complement K) :
    kphiNativeCenteredCoordinates K z0 p0 p0 = 0 := by
  exact sub_self _

private theorem kphiNativePsi_centeredCoordinates
    (K : Representative) (z0 : Circle) (p0 p : Complement K) :
    kphiNativePsi K z0 p0 (kphiNativeCenteredCoordinates K z0 p0 p) = p := by
  classical
  rw [kphiNativePsi, dif_pos (kphiNativeCenteredCoordinates_memDomain K z0 p0 p)]
  simp only [kphiNativeCenteredCoordinates, sub_add_cancel,
    ContinuousLinearEquiv.symm_apply_apply]
  change (complementCoordinateDiffeomorph K z0).symm
    ((complementCoordinateDiffeomorph K z0) p) = p
  exact (complementCoordinateDiffeomorph K z0).symm_apply_apply p

private theorem kphiNativeCenteredCoordinates_psi
    (K : Representative) (z0 : Circle) (p0 : Complement K)
    (x : NativeWL1R3) (hx : x ∈ kphiNativeCenteredDomain K z0 p0) :
    kphiNativeCenteredCoordinates K z0 p0 (kphiNativePsi K z0 p0 x) = x := by
  classical
  rw [kphiNativePsi, dif_pos hx]
  let y : complementCoordinateOpen K z0 :=
    ⟨kphiNativeActualCE.symm (x + kphiNativeChartCenter K z0 p0), hx⟩
  have hy : complementCoordinates K z0
      ((complementCoordinateDiffeomorph K z0).symm y) = y.val := by
    exact congrArg Subtype.val
      ((complementCoordinateDiffeomorph K z0).apply_symm_apply y)
  change kphiNativeActualCE (complementCoordinates K z0
    ((complementCoordinateDiffeomorph K z0).symm y)) -
    kphiNativeChartCenter K z0 p0 = x
  rw [hy]
  simp only [y, ContinuousLinearEquiv.apply_symm_apply, add_sub_cancel_right]

private theorem kphiNativeCenteredPatch_subset_domain
    (K : Representative) (z0 : Circle) (p0 : Complement K) :
    kphiNativeCenteredPatch K z0 p0 ⊆ kphiNativeCenteredDomain K z0 p0 := by
  rintro x ⟨p, hp, rfl⟩
  exact kphiNativeCenteredCoordinates_memDomain K z0 p0 p

private theorem kphiNativeCenteredPatch_center
    (K : Representative) (z0 : Circle) (p0 : Complement K) :
    (0 : NativeWL1R3) ∈ kphiNativeCenteredPatch K z0 p0 := by
  refine ⟨p0, (complementSimplyConnectedOpenCover K).mem_baseSet_at p0, ?_⟩
  exact kphiNativeCenteredCoordinates_center K z0 p0

def kphiNativeCanonicalRegularity
    (K : Representative)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K)) : Prop :=
  letI : AddCommGroup Matrix2 := Matrix.normedAddCommGroup.toAddCommGroup
  letI : Module ℝ Matrix2 := (Matrix.normedSpace (R := ℝ)).toModule
  letI : TopologicalSpace Matrix2 :=
    (Matrix.normedAddCommGroup : NormedAddCommGroup Matrix2).toUniformSpace.toTopologicalSpace
  letI : ChartedSpace Matrix2 Matrix2 := _root_.chartedSpaceSelf Matrix2
  ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
    (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2)

-- BEGIN CP128 DATA WHOLE FUNCTION RFL kphiNativeCanonicalRegularity
private theorem native_input_Data_kphiNativeCanonicalRegularity_whole_rfl :
    (@KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCanonicalRegularity :
      ∀ (K : Representative)
          (A : TangentMatrixForm (𝓡 3) (M := Complement K)),
        Prop
    ) =
    (
      fun (K : Representative)
        (A : TangentMatrixForm (𝓡 3) (M := Complement K)) =>
        letI : AddCommGroup Matrix2 := Matrix.normedAddCommGroup.toAddCommGroup
        letI : Module ℝ Matrix2 := (Matrix.normedSpace (R := ℝ)).toModule
        letI : TopologicalSpace Matrix2 :=
          (Matrix.normedAddCommGroup : NormedAddCommGroup Matrix2).toUniformSpace.toTopologicalSpace
        letI : ChartedSpace Matrix2 Matrix2 := _root_.chartedSpaceSelf Matrix2
        ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
          (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2)
    ) := rfl
-- END CP128 DATA WHOLE FUNCTION RFL kphiNativeCanonicalRegularity

section KPhiNativeBoundaryGaugeDictionary

attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology

/-- The three genuine boundary dictionaries unfold to the original three
canonical dictionaries; the fourth is the same standard self chart. -/
private theorem kphiNativeBoundaryRegularity
    (K : Representative)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K))
    (hreg : kphiNativeCanonicalRegularity K A) :
    ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2) := by
  simpa only [kphiNativeCanonicalRegularity,
    boundaryMatrixAddCommGroup, boundaryMatrixModule, boundaryMatrixTopology] using hreg

def kphiNativeLocalGaugeMatrix
    (K : Representative)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K))
    (hA : ∀ p v, A p v ∈ su2)
    (hreg : kphiNativeCanonicalRegularity K A)
    (hflat : ∀ p, complementCurvature K A p = 0)
    (b p0 p : Complement K) : Matrix2 :=
  (_root_.KnotHolonomy.Dots.Development.FlatCorrespondence.complementTransportedFrame
    K A hA (kphiNativeBoundaryRegularity K A hreg) hflat b
    (kphiNativePatchIndex K p0) p : Matrix2)

-- BEGIN CP128 DATA WHOLE FUNCTION RFL kphiNativeLocalGaugeMatrix
private theorem native_input_Data_kphiNativeLocalGaugeMatrix_whole_rfl :
    (@KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeLocalGaugeMatrix :
      ∀ (K : Representative)
          (A : TangentMatrixForm (𝓡 3) (M := Complement K))
          (hA : ∀ p v, A p v ∈ su2)
          (hreg : kphiNativeCanonicalRegularity K A)
          (hflat : ∀ p, complementCurvature K A p = 0)
          (b p0 p : Complement K),
        Matrix2
    ) =
    (
      fun (K : Representative)
        (A : TangentMatrixForm (𝓡 3) (M := Complement K))
        (hA : ∀ p v, A p v ∈ su2)
        (hreg : kphiNativeCanonicalRegularity K A)
        (hflat : ∀ p, complementCurvature K A p = 0)
        (b p0 p : Complement K) =>
        (_root_.KnotHolonomy.Dots.Development.FlatCorrespondence.complementTransportedFrame
          K A hA (kphiNativeBoundaryRegularity K A hreg) hflat b
          (kphiNativePatchIndex K p0) p : Matrix2)
    ) := rfl
-- END CP128 DATA WHOLE FUNCTION RFL kphiNativeLocalGaugeMatrix

/-- Both identities use the actual special-unitary subgroup value. -/
private theorem kphiNativeSU2_matrix_unitary (g : SU2) :
    Matrix.conjTranspose (g : Matrix2) * (g : Matrix2) = 1 ∧
      (g : Matrix2) * Matrix.conjTranspose (g : Matrix2) = 1 := by
  have hg : (g : Matrix2) ∈ Matrix.unitaryGroup (Fin 2) ℂ :=
    ((Matrix.mem_specialUnitaryGroup_iff
      (n := Fin 2) (α := ℂ) (A := (g : Matrix2))).mp g.property).1
  constructor
  · simpa only [Matrix.star_eq_conjTranspose] using
      ((Matrix.mem_unitaryGroup_iff'
        (n := Fin 2) (α := ℂ) (A := (g : Matrix2))).mp hg)
  · simpa only [Matrix.star_eq_conjTranspose] using
      ((Matrix.mem_unitaryGroup_iff
        (n := Fin 2) (α := ℂ) (A := (g : Matrix2))).mp hg)

private theorem kphiNativeLocalGaugeMatrix_unitary
    (K : Representative)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K))
    (hA : ∀ p v, A p v ∈ su2)
    (hreg : kphiNativeCanonicalRegularity K A)
    (hflat : ∀ p, complementCurvature K A p = 0)
    (b p0 p : Complement K) :
    Matrix.conjTranspose (kphiNativeLocalGaugeMatrix K A hA hreg hflat b p0 p) *
        kphiNativeLocalGaugeMatrix K A hA hreg hflat b p0 p = 1 ∧
      kphiNativeLocalGaugeMatrix K A hA hreg hflat b p0 p *
        Matrix.conjTranspose (kphiNativeLocalGaugeMatrix K A hA hreg hflat b p0 p) = 1 := by
  exact kphiNativeSU2_matrix_unitary
    (_root_.KnotHolonomy.Dots.Development.FlatCorrespondence.complementTransportedFrame
      K A hA (kphiNativeBoundaryRegularity K A hreg) hflat b
      (kphiNativePatchIndex K p0) p)

private theorem kphiNativeLocalGaugeMatrix_contMDiffAt
    (K : Representative)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K))
    (hA : ∀ p v, A p v ∈ su2)
    (hreg : kphiNativeCanonicalRegularity K A)
    (hflat : ∀ p, complementCurvature K A p = 0)
    (b p0 p : Complement K)
    (hp : p ∈ (complementSimplyConnectedOpenCover K).baseSet
      (kphiNativePatchIndex K p0)) :
    ContMDiffAt (𝓡 3) 𝓘(ℝ, Matrix2) ∞
      (kphiNativeLocalGaugeMatrix K A hA hreg hflat b p0) p := by
  dsimp only [kphiNativeLocalGaugeMatrix, Matrix2]
  exact
    (_root_.KnotHolonomy.Dots.Development.FlatCorrespondence.complementTransportedFrame_contMDiffAt
      K A hA (kphiNativeBoundaryRegularity K A hreg) hflat b
      (kphiNativePatchIndex K p0) p hp)

private theorem kphiNativeLocalGaugeMatrix_mvfderiv
    (K : Representative)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K))
    (hA : ∀ p v, A p v ∈ su2)
    (hreg : kphiNativeCanonicalRegularity K A)
    (hflat : ∀ p, complementCurvature K A p = 0)
    (b p0 p : Complement K)
    (hp : p ∈ (complementSimplyConnectedOpenCover K).baseSet
      (kphiNativePatchIndex K p0))
    (v : TangentSpace (𝓡 3) p) :
    mvfderiv (𝓡 3) (kphiNativeLocalGaugeMatrix K A hA hreg hflat b p0) p v =
      -(A p v * kphiNativeLocalGaugeMatrix K A hA hreg hflat b p0 p) := by
  dsimp only [kphiNativeLocalGaugeMatrix, Matrix2]
  exact
    (_root_.KnotHolonomy.Dots.Development.FlatCorrespondence.complementTransportedFrame_mvfderiv
      K A hA (kphiNativeBoundaryRegularity K A hreg) hflat b
      (kphiNativePatchIndex K p0) p hp v)

end KPhiNativeBoundaryGaugeDictionary

def kphiNativeGaugeAction (g : Matrix2) :
    NativeWL1HSU2 ≃ₗᵢ[ℝ] NativeWL1HSU2 := by
  classical
  exact if hg : Matrix.conjTranspose g * g = 1 ∧ g * Matrix.conjTranspose g = 1 then
    Classical.choose (hilbert_unitary_conjugation_exists g hg.1 hg.2)
  else LinearIsometryEquiv.refl ℝ NativeWL1HSU2

-- BEGIN CP128 DATA WHOLE FUNCTION RFL kphiNativeGaugeAction
private theorem native_input_Data_kphiNativeGaugeAction_whole_rfl :
    (@KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeGaugeAction :
      ∀ (g : Matrix2),
        NativeWL1HSU2 ≃ₗᵢ[ℝ] NativeWL1HSU2
    ) =
    (
      fun (g : Matrix2) =>
        by
          classical
          exact if hg : Matrix.conjTranspose g * g = 1 ∧ g * Matrix.conjTranspose g = 1 then
            Classical.choose (hilbert_unitary_conjugation_exists g hg.1 hg.2)
          else LinearIsometryEquiv.refl ℝ NativeWL1HSU2
    ) := rfl
-- END CP128 DATA WHOLE FUNCTION RFL kphiNativeGaugeAction

private theorem kphiNativeGaugeAction_matrix (g : Matrix2)
    (hgL : Matrix.conjTranspose g * g = 1)
    (hgR : g * Matrix.conjTranspose g = 1) (v : NativeWL1HSU2) :
    toMatrix (kphiNativeGaugeAction g v) =
      g * toMatrix v * Matrix.conjTranspose g := by
  classical
  rw [kphiNativeGaugeAction, dif_pos ⟨hgL, hgR⟩]
  exact Classical.choose_spec (hilbert_unitary_conjugation_exists g hgL hgR) v



private theorem kphiNativeGaugeAction_symm_matrix (g : Matrix2)
    (hgL : Matrix.conjTranspose g * g = 1)
    (hgR : g * Matrix.conjTranspose g = 1) (v : NativeWL1HSU2) :
    toMatrix ((kphiNativeGaugeAction g).symm v) =
      Matrix.conjTranspose g * toMatrix v * g := by
  let U := kphiNativeGaugeAction g
  have hz : toMatrix v =
      g * toMatrix (U.symm v) * Matrix.conjTranspose g := by
    simpa only [U, LinearIsometryEquiv.apply_symm_apply] using
      kphiNativeGaugeAction_matrix g hgL hgR (U.symm v)
  calc
    toMatrix (U.symm v) =
        (Matrix.conjTranspose g * g) * toMatrix (U.symm v) *
          (Matrix.conjTranspose g * g) := by rw [hgL]; simp only [one_mul, mul_one]
    _ = Matrix.conjTranspose g *
        (g * toMatrix (U.symm v) * Matrix.conjTranspose g) * g := by
      simp only [mul_assoc]
    _ = Matrix.conjTranspose g * toMatrix v * g := by rw [← hz]


def kphiNativeCoefficients (K : Representative) (z0 : Circle)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K))
    (hA : ∀ p v, A p v ∈ su2)
    (hreg : kphiNativeCanonicalRegularity K A)
    (hflat : ∀ p, complementCurvature K A p = 0)
    (b p0 : Complement K) (Nq : NativeField K) :
    Fin 3 → NativeWL1R3 → NativeWL1HSU2 := by
  classical
  exact fun i x => if hx : x ∈ kphiNativeCenteredPatch K z0 p0 then
    (kphiNativeGaugeAction
      (kphiNativeLocalGaugeMatrix K A hA hreg hflat b p0 (kphiNativePsi K z0 p0 x))).symm
      ((Nq (kphiNativePsi K z0 p0 x)).2 (kphiNativeCoordinateVector K z0 p0 i x))
    else 0

-- BEGIN CP128 DATA WHOLE FUNCTION RFL kphiNativeCoefficients
private theorem native_input_Data_kphiNativeCoefficients_whole_rfl :
    (@KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCoefficients :
      ∀ (K : Representative) (z0 : Circle)
          (A : TangentMatrixForm (𝓡 3) (M := Complement K))
          (hA : ∀ p v, A p v ∈ su2)
          (hreg : kphiNativeCanonicalRegularity K A)
          (hflat : ∀ p, complementCurvature K A p = 0)
          (b p0 : Complement K) (Nq : NativeField K),
        Fin 3 → NativeWL1R3 → NativeWL1HSU2
    ) =
    (
      fun (K : Representative) (z0 : Circle)
        (A : TangentMatrixForm (𝓡 3) (M := Complement K))
        (hA : ∀ p v, A p v ∈ su2)
        (hreg : kphiNativeCanonicalRegularity K A)
        (hflat : ∀ p, complementCurvature K A p = 0)
        (b p0 : Complement K) (Nq : NativeField K) =>
        by
          classical
          exact fun i x => if hx : x ∈ kphiNativeCenteredPatch K z0 p0 then
            (kphiNativeGaugeAction
              (kphiNativeLocalGaugeMatrix K A hA hreg hflat b p0 (kphiNativePsi K z0 p0 x))).symm
              ((Nq (kphiNativePsi K z0 p0 x)).2 (kphiNativeCoordinateVector K z0 p0 i x))
            else 0
    ) := rfl
-- END CP128 DATA WHOLE FUNCTION RFL kphiNativeCoefficients

private theorem kphiNativeCoefficients_onPatch (K : Representative) (z0 : Circle)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K))
    (hA : ∀ p v, A p v ∈ su2)
    (hreg : kphiNativeCanonicalRegularity K A)
    (hflat : ∀ p, complementCurvature K A p = 0)
    (b p0 : Complement K) (Nq : NativeField K) (i : Fin 3) (x : NativeWL1R3)
    (hx : x ∈ kphiNativeCenteredPatch K z0 p0) :
    kphiNativeCoefficients K z0 A hA hreg hflat b p0 Nq i x =
      (kphiNativeGaugeAction
        (kphiNativeLocalGaugeMatrix K A hA hreg hflat b p0 (kphiNativePsi K z0 p0 x))).symm
        ((Nq (kphiNativePsi K z0 p0 x)).2 (kphiNativeCoordinateVector K z0 p0 i x)) := by
  classical
  exact dif_pos hx

private theorem kphiNativeCoefficients_norm_onPatch (K : Representative) (z0 : Circle)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K))
    (hA : ∀ p v, A p v ∈ su2)
    (hreg : kphiNativeCanonicalRegularity K A)
    (hflat : ∀ p, complementCurvature K A p = 0)
    (b p0 : Complement K) (Nq : NativeField K) (i : Fin 3) (x : NativeWL1R3)
    (hx : x ∈ kphiNativeCenteredPatch K z0 p0) :
    ‖kphiNativeCoefficients K z0 A hA hreg hflat b p0 Nq i x‖ =
      ‖(Nq (kphiNativePsi K z0 p0 x)).2 (kphiNativeCoordinateVector K z0 p0 i x)‖ := by
  rw [kphiNativeCoefficients_onPatch K z0 A hA hreg hflat b p0 Nq i x hx]
  exact (kphiNativeGaugeAction
    (kphiNativeLocalGaugeMatrix K A hA hreg hflat b p0 (kphiNativePsi K z0 p0 x))).symm.norm_map _

/-- Internal bundle constructor. Its local hypotheses are proved from the explicit
scalar test and genuine geometric tensor, not exposed in the original contract. -/
private def kphiNativeSmulLocalSection (K : Representative)
    (U : Set (Complement K)) (hU : IsOpen U)
    (φ : Complement K → ℝ) (s : (p : Complement K) → NativeOneForm K p)
    (hφ : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ φ U)
    (hsupp : tsupport φ ⊆ U)
    (hs : ContMDiffOn (𝓡 3)
      ((𝓡 3).prod 𝓘(ℝ, NativeWL1R3 →L[ℝ] NativeWL1HSU2)) ∞
      (fun p => (⟨p, s p⟩ : Bundle.TotalSpace
        (NativeWL1R3 →L[ℝ] NativeWL1HSU2)
        (fun p : Complement K => NativeOneForm K p))) U) :
    ConeSmoothOneForm K NativeWL1HSU2 :=
  ⟨fun p => φ p • s p, hφ.smul_section_of_tsupport hU hsupp hs⟩

private theorem kphiNativeSmulLocalSection_apply (K : Representative)
    (U : Set (Complement K)) (hU : IsOpen U)
    (φ : Complement K → ℝ) (s : (p : Complement K) → NativeOneForm K p)
    (hφ : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ φ U)
    (hsupp : tsupport φ ⊆ U)
    (hs : ContMDiffOn (𝓡 3)
      ((𝓡 3).prod 𝓘(ℝ, NativeWL1R3 →L[ℝ] NativeWL1HSU2)) ∞
      (fun p => (⟨p, s p⟩ : Bundle.TotalSpace
        (NativeWL1R3 →L[ℝ] NativeWL1HSU2)
        (fun p : Complement K => NativeOneForm K p))) U)
    (p : Complement K) :
    kphiNativeSmulLocalSection K U hU φ s hφ hsupp hs p = φ p • s p := rfl

private theorem kphiNativeTest_hasCompactSupport
    (K : Representative) (nu : ℝ) (z0 : Circle)
    (β : ConeSmoothOneForm K NativeWL1HSU2)
    (C : Set (Complement K)) (hC : IsCompact C)
    (hβ : ∀ p, p ∉ C → β p = 0) :
    HasCompactSupport (fieldCoordinates K nu z0 (smoothNativeField K (0, β))) := by
  have hsupport : Function.support
      (fieldCoordinates K nu z0 (smoothNativeField K (0, β))) ⊆ C := by
    intro p hp
    by_contra hpC
    apply hp
    simp [fieldCoordinates, smoothNativeField, fiberCoordinates, hβ p hpC]
  change IsCompact (closure (Function.support
    (fieldCoordinates K nu z0 (smoothNativeField K (0, β)))))
  exact hC.of_isClosed_subset isClosed_closure (closure_minimal hsupport hC.isClosed)

private def kphiNativePackedTest (K : Representative) (nu : ℝ) (z0 : Circle)
    (β : ConeSmoothOneForm K NativeWL1HSU2)
    (C : Set (Complement K)) (hC : IsCompact C)
    (hβ : ∀ p, p ∉ C → β p = 0) : compactSmoothCore K nu z0 :=
  ⟨(0, β), kphiNativeTest_hasCompactSupport K nu z0 β C hC hβ⟩

private theorem kphiNativePackedTest_value (K : Representative) (nu : ℝ) (z0 : Circle)
    (β : ConeSmoothOneForm K NativeWL1HSU2)
    (C : Set (Complement K)) (hC : IsCompact C)
    (hβ : ∀ p, p ∉ C → β p = 0) :
    (kphiNativePackedTest K nu z0 β C hC hβ).val = (0, β) := rfl



private theorem kphiNativeCenteredCoordinates_continuous
    (K : Representative) (z0 : Circle) (p0 : Complement K) :
    Continuous (kphiNativeCenteredCoordinates K z0 p0) := by
  exact (kphiNativeActualCE.continuous.comp
    (complementCoordinates_contMDiff K z0).continuous).sub continuous_const

private theorem kphiNativeCenteredCoordinates_measurable
    (K : Representative) (z0 : Circle) (p0 : Complement K) :
    Measurable (kphiNativeCenteredCoordinates K z0 p0) :=
  (kphiNativeCenteredCoordinates_continuous K z0 p0).measurable

private theorem kphiNativePsi_measurable
    (K : Representative) (z0 : Circle) (p0 : Complement K) :
    Measurable (kphiNativePsi K z0 p0) := by
  classical
  let U := kphiNativeCenteredDomain K z0 p0
  let f : NativeWL1R3 → NativeChartR3 :=
    fun x => kphiNativeActualCE.symm (x + kphiNativeChartCenter K z0 p0)
  let f0 : NativeWL1R3 → NativeChartR3 :=
    fun x => if x ∈ U then f x else complementCoordinates K z0 p0
  have hf : Measurable f :=
    kphiNativeActualCE.symm.continuous.measurable.comp
      (measurable_id.add measurable_const)
  have hf0 : Measurable f0 := by
    exact Measurable.piecewise U.isOpen.measurableSet hf measurable_const
  have hf0mem : ∀ x, f0 x ∈ complementCoordinateOpen K z0 := by
    intro x
    by_cases hx : x ∈ U
    · have hx' : f x ∈ complementCoordinateOpen K z0 := by
        change f x ∈ complementCoordinateOpen K z0 at hx
        exact hx
      simpa only [f0, if_pos hx] using hx'
    · simpa only [f0, if_neg hx] using complementCoordinates_mem K z0 p0
  let Y : NativeWL1R3 → complementCoordinateOpen K z0 :=
    fun x => ⟨f0 x, hf0mem x⟩
  have hY : Measurable Y := hf0.subtype_mk
  have hzero : complementParametrization K z0
      ⟨complementCoordinates K z0 p0, complementCoordinates_mem K z0 p0⟩ = p0 := by
    change (complementCoordinateDiffeomorph K z0).symm
      ((complementCoordinateDiffeomorph K z0) p0) = p0
    exact (complementCoordinateDiffeomorph K z0).symm_apply_apply p0
  have hPsi : kphiNativePsi K z0 p0 = fun x => complementParametrization K z0 (Y x) := by
    funext x
    by_cases hx : x ∈ U
    · have hx' : x ∈ kphiNativeCenteredDomain K z0 p0 := hx
      simp only [kphiNativePsi, dif_pos hx', Y, f0, if_pos hx]
      rfl
    · have hx' : x ∉ kphiNativeCenteredDomain K z0 p0 := hx
      simp only [kphiNativePsi, dif_neg hx', Y, f0, if_neg hx]
      exact hzero.symm
  rw [hPsi]
  exact (complementParametrization_contMDiff K z0).continuous.measurable.comp hY


-- Frozen disjoint private graph/representative fragment.
/-
CP127 SOURCE-ONLY INSERTION FRAGMENT; Native/parser/probe/helper/RID execution = 0.
Insert in namespace:
  KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput
AFTER the fixed fifteen Data declarations, including kphiNativeCanonicalRegularity.
No fixed Data declaration is introduced or modified here.
Only public frozen Core954/Core870 and public scalar/actual-H APIs are consumed.
-/
section
open Set Function Filter Topology Manifold MeasureTheory Bundle
open KnotHolonomy.Geometry
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Dots.Development
open SphereIntegration GaugeGeometry ManifoldConnections SingularAnalysis
open SingularAnalysis.FixedCone SingularAnalysis.SU2HilbertTrace
open scoped Manifold ContDiff InnerProductSpace Matrix Matrix.Norms.Elementwise

private theorem kphi_original_kernel_P0_Q_split
    (K : Representative) {nu : ℝ} (hnu : 0 < nu) (z0 : Circle)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K))
    (hA : ∀ p v, A p v ∈ su2)
    (hreg : kphiNativeCanonicalRegularity K A)
    (hflat : ∀ p, complementCurvature K A p = 0)
    (u : H K nu)
    (hu : (u, 0) ∈ (minimalHessian K hnu z0 A hA hreg).graph) :
    let P0 := _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalScalarProjection.scalarProjectionH K nu
    let q := u - P0 u
    (P0 u, 0) ∈ (minimalHessian K hnu z0 A hA hreg).graph ∧
      (q, 0) ∈ (minimalHessian K hnu z0 A hA hreg).graph ∧
      P0 q = 0 ∧
      (∀ d : compactSmoothCore K nu z0,
        inner ℝ (P0 u)
          (compactCoreToH K z0 hnu (compactCoreHessian K z0 hnu A hA hreg d)) = 0) ∧
      (∀ d : compactSmoothCore K nu z0,
        inner ℝ q
          (compactCoreToH K z0 hnu (compactCoreHessian K z0 hnu A hA hreg d)) = 0) := by
  dsimp only
  let P0 := _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalScalarProjection.scalarProjectionH K nu
  let q := u - P0 u
  have hPmem : (P0 u, 0) ∈ (minimalHessian K hnu z0 A hA hreg).graph :=
    _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelCoreWeakTests.scalar_projection_zero_graph
      K hnu z0 A hA hreg hflat u hu
  have hsub : (u, 0) - (P0 u, 0) ∈ (minimalHessian K hnu z0 A hA hreg).graph :=
    (minimalHessian K hnu z0 A hA hreg).graph.sub_mem hu hPmem
  have hPair : ((u, (0 : H K nu)) - (P0 u, 0)) = (q, 0) := by
    apply Prod.ext
    · rfl
    · exact sub_zero (0 : H K nu)
  have hQmem : (q, 0) ∈ (minimalHessian K hnu z0 A hA hreg).graph :=
    Eq.mp (congrArg (fun w : H K nu × H K nu =>
      w ∈ (minimalHessian K hnu z0 A hA hreg).graph) hPair) hsub
  have hIdem : P0 (P0 u) = P0 u :=
    _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalScalarProjection.scalarProjectionH_idempotent K nu u
  have hPq : P0 q = 0 := by
    calc
      P0 q = P0 u - P0 (P0 u) := P0.map_sub u (P0 u)
      _ = P0 u - P0 u := congrArg (fun v : H K nu => P0 u - v) hIdem
      _ = 0 := sub_self _
  have hPtest (d : compactSmoothCore K nu z0) :
      inner ℝ (P0 u)
        (compactCoreToH K z0 hnu (compactCoreHessian K z0 hnu A hA hreg d)) = 0 :=
    _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelCoreWeakTests.minimal_kernel_compact_test
      K hnu z0 A hA hreg (P0 u) hPmem d
  have hQtest (d : compactSmoothCore K nu z0) :
      inner ℝ q
        (compactCoreToH K z0 hnu (compactCoreHessian K z0 hnu A hA hreg d)) = 0 :=
    _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelCoreWeakTests.minimal_kernel_compact_test
      K hnu z0 A hA hreg q hQmem d
  exact ⟨hPmem, hQmem, hPq, hPtest, hQtest⟩

private theorem kphi_original_kernel_native_q
    (K : Representative) {nu : ℝ} (hnu : 0 < nu) (z0 : Circle)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K))
    (hA : ∀ p v, A p v ∈ su2)
    (hreg : kphiNativeCanonicalRegularity K A)
    (hflat : ∀ p, complementCurvature K A p = 0)
    (u : H K nu)
    (hu : (u, 0) ∈ (minimalHessian K hnu z0 A hA hreg).graph) :
    ∃ Nq : NativeField K, ∃ hNq : NativeMemL2 K nu z0 Nq,
      toH K nu z0 Nq hNq =
        u - _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalScalarProjection.scalarProjectionH K nu u ∧
      (∀ᵐ p ∂patchedConeMeasure K nu, (Nq p).1 = 0) ∧
      (toH K nu z0 Nq hNq, 0) ∈ (minimalHessian K hnu z0 A hA hreg).graph ∧
      (∀ d : compactSmoothCore K nu z0,
        inner ℝ (toH K nu z0 Nq hNq)
          (compactCoreToH K z0 hnu (compactCoreHessian K z0 hnu A hA hreg d)) = 0) := by
  let P0 := _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalScalarProjection.scalarProjectionH K nu
  let q := u - P0 u
  obtain ⟨hPmem, hQmem, hPq, hPtest, hQtest⟩ :=
    kphi_original_kernel_P0_Q_split K hnu z0 A hA hreg hflat u hu
  obtain ⟨Nq, hNq, hRep⟩ := toH_surjective K hnu.ne' z0 q
  let NS : NativeField K :=
    _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalScalarProjection.nativeScalarProjection K Nq
  let hNS : NativeMemL2 K nu z0 NS :=
    _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalScalarProjection.nativeScalarProjection_memL2
      K nu z0 Nq hNq
  let Z : NativeField K :=
    smoothNativeField K (0 : compactSmoothCore K nu z0).val
  let hZ : NativeMemL2 K nu z0 Z :=
    smoothNativeField_memL2 K hnu z0
      (0 : compactSmoothCore K nu z0).val (0 : compactSmoothCore K nu z0).property
  have hZzero : toH K nu z0 Z hZ = (0 : H K nu) := by
    change compactCoreToH K z0 hnu (0 : compactSmoothCore K nu z0) = 0
    exact map_zero (compactCoreToH K z0 hnu)
  have hNSzero : toH K nu z0 NS hNS = (0 : H K nu) := by
    calc
      toH K nu z0 NS hNS = P0 (toH K nu z0 Nq hNq) :=
        (_root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalScalarProjection.scalarProjectionH_toH
          K nu z0 Nq hNq).symm
      _ = P0 q := congrArg (fun v : H K nu => P0 v) hRep
      _ = 0 := hPq
  have hAE : ∀ᵐ p ∂patchedConeMeasure K nu, NS p = Z p :=
    (toH_eq_iff K hnu.ne' z0 NS Z hNS hZ).mp (hNSzero.trans hZzero.symm)
  have hScalar : ∀ᵐ p ∂patchedConeMeasure K nu, (Nq p).1 = 0 := by
    filter_upwards [hAE] with p hp
    have hp1 := congrArg Prod.fst hp
    change (Nq p).1 = 0 at hp1
    exact hp1
  have hRepGraph : (toH K nu z0 Nq hNq, 0) ∈
      (minimalHessian K hnu z0 A hA hreg).graph :=
    Eq.mp (congrArg (fun v : H K nu =>
      (v, 0) ∈ (minimalHessian K hnu z0 A hA hreg).graph) hRep.symm) hQmem
  have hRepTest (d : compactSmoothCore K nu z0) :
      inner ℝ (toH K nu z0 Nq hNq)
        (compactCoreToH K z0 hnu (compactCoreHessian K z0 hnu A hA hreg d)) = 0 :=
    (congrArg (fun v : H K nu => inner ℝ v
      (compactCoreToH K z0 hnu (compactCoreHessian K z0 hnu A hA hreg d))) hRep).trans
      (hQtest d)
  exact ⟨Nq, hNq, hRep, hScalar, hRepGraph, hRepTest⟩

end


-- Frozen disjoint coordinate/Hodge algebra body.
/-- Actual dependent native one-form.  The supplied c_i are the genuine
coordinate tangent values, while the coefficients are evaluated in the distinct
original native coframe.  The wedge is unhalved. -/
private def kphiNativeCoordinateMinorAt
    (K : Representative) (nu : ℝ) (z0 : Circle) (p : Complement K)
    (c : Fin 3 → TangentSpace (𝓡 3) p) (w : ℝ) (s : HilbertSU2)
    (i j : Fin 3) : NativeOneForm K p :=
  ∑ k : Fin 3, (patchedConeCoframe K nu z0 p k).smulRight
    ((w *
      (patchedConeCoframe K nu z0 p (coneHodgeFirst k) (c i) *
         patchedConeCoframe K nu z0 p (coneHodgeSecond k) (c j) -
       patchedConeCoframe K nu z0 p (coneHodgeFirst k) (c j) *
         patchedConeCoframe K nu z0 p (coneHodgeSecond k) (c i))) • s)

private theorem kphiNativeCoordinateMinorAt_apply
    (K : Representative) (nu : ℝ) (z0 : Circle) (p : Complement K)
    (c : Fin 3 → TangentSpace (𝓡 3) p) (w : ℝ) (s : HilbertSU2)
    (i j : Fin 3) (u : TangentSpace (𝓡 3) p) :
    kphiNativeCoordinateMinorAt K nu z0 p c w s i j u =
      ∑ k : Fin 3, patchedConeCoframe K nu z0 p k u •
        ((w *
          (patchedConeCoframe K nu z0 p (coneHodgeFirst k) (c i) *
             patchedConeCoframe K nu z0 p (coneHodgeSecond k) (c j) -
           patchedConeCoframe K nu z0 p (coneHodgeFirst k) (c j) *
             patchedConeCoframe K nu z0 p (coneHodgeSecond k) (c i))) • s) := by
  simp only [kphiNativeCoordinateMinorAt, sum_apply,
    ContinuousLinearMap.smulRight_apply]

private theorem kphiNativeCoordinateMinorAt_nativeFrame
    (K : Representative) {nu : ℝ} (hnu : nu ≠ 0)
    (z0 : Circle) (p : Complement K)
    (c : Fin 3 → TangentSpace (𝓡 3) p) (w : ℝ) (s : HilbertSU2)
    (i j k : Fin 3) :
    kphiNativeCoordinateMinorAt K nu z0 p c w s i j
        (patchedConeFrame K nu z0 p k) =
      (w *
        (patchedConeCoframe K nu z0 p (coneHodgeFirst k) (c i) *
           patchedConeCoframe K nu z0 p (coneHodgeSecond k) (c j) -
         patchedConeCoframe K nu z0 p (coneHodgeFirst k) (c j) *
           patchedConeCoframe K nu z0 p (coneHodgeSecond k) (c i))) • s := by
  simp [kphiNativeCoordinateMinorAt, sum_apply,
    ContinuousLinearMap.smulRight_apply, patchedConeCoframe_frame K hnu]

private theorem kphiNativeCoordinateMinorAt_sameIndex
    (K : Representative) (nu : ℝ) (z0 : Circle) (p : Complement K)
    (c : Fin 3 → TangentSpace (𝓡 3) p) (w : ℝ) (s : HilbertSU2)
    (i : Fin 3) :
    kphiNativeCoordinateMinorAt K nu z0 p c w s i i = 0 := by
  simp [kphiNativeCoordinateMinorAt]

/-- Direct actual D1 rewrite.  In particular the coefficient is one, not 1/2.
The local commuting coordinate-field proof is supplied in this consumer by the
actual centered-chart construction; this lemma does not supply it. -/
private theorem kphiNativeD1_onCommutingFields
    (K : Representative)
    (cov : CovariantDerivative (𝓡 3) HilbertSU2
      (Bundle.Trivial (Complement K) HilbertSU2))
    (β : ConeSmoothOneForm K HilbertSU2)
    {p : Complement K}
    {X Y : (q : Complement K) → TangentSpace (𝓡 3) q}
    (hX : MDifferentiableAt (𝓡 3) (𝓡 3).tangent
      (fun q => (X q : TangentBundle (𝓡 3) (Complement K))) p)
    (hY : MDifferentiableAt (𝓡 3) (𝓡 3).tangent
      (fun q => (Y q : TangentBundle (𝓡 3) (Complement K))) p)
    (hbracket : VectorField.mlieBracket (𝓡 3) X Y p = 0) :
    nativeSmoothD1 cov β p (X p) (Y p) =
      cov (fun q => β q (Y q)) p (X p) -
        cov (fun q => β q (X q)) p (Y p) := by
  change nativeCovariantExteriorDerivative cov β
    ((nativeSmoothOneForm_evaluation_contMDiff β).mdifferentiable (by simp))
      p (X p) (Y p) = _
  rw [nativeCovariantExteriorDerivative_apply cov β _ hX hY, hbracket]
  simp

/-- Direct actual Hodge/cometric rewrite.  The original trace-Hilbert inner
product and native frame remain unchanged; there is no trace factor two. -/
private theorem kphiNativeHodgeD1_pairing_nativeFrame
    (K : Representative) {nu : ℝ} (hnu : nu ≠ 0)
    (z0 : Circle)
    (cov : CovariantDerivative (𝓡 3) HilbertSU2
      (Bundle.Trivial (Complement K) HilbertSU2))
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative cov ∞)
    (p : Complement K) (α : NativeOneForm K p)
    (β : ConeSmoothOneForm K HilbertSU2) :
    coloredCometric K nu z0 p α
        (nativeSmoothHodgeD1 K hnu z0 cov hcov β p) =
      ∑ k : Fin 3, inner ℝ (α (patchedConeFrame K nu z0 p k))
        (nativeSmoothD1 cov β p
          (patchedConeFrame K nu z0 p (coneHodgeFirst k))
          (patchedConeFrame K nu z0 p (coneHodgeSecond k))) := by
  change coloredCometric K nu z0 p α
    (patchedConeHodgeTwo K nu z0 p (nativeSmoothD1 cov β p)) = _
  rw [coloredCometric_frame K hnu]
  apply Finset.sum_congr rfl
  intro k _
  rw [patchedConeHodgeTwo_frame K hnu]

/-- The genuine extended Hessian test (0,beta), before eliminating the scalar
term or changing measure.  It does not assert the coordinate residual identity. -/
private theorem kphiNativeExtendedPairing_zeroBeta
    (K : Representative) {nu : ℝ} (hnu : nu ≠ 0)
    (z0 : Circle)
    (cov : CovariantDerivative (𝓡 3) HilbertSU2
      (Bundle.Trivial (Complement K) HilbertSU2))
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative cov ∞)
    (p : Complement K) (u : ExtendedFiber K p)
    (β : ConeSmoothOneForm K HilbertSU2) :
    extendedInner K nu z0 p u
        ((coneSmoothExtendedHessian K hnu z0 cov hcov (0, β)).1 p,
         (coneSmoothExtendedHessian K hnu z0 cov hcov (0, β)).2 p) =
      inner ℝ u.1 (coneSmoothCoordinateDivergence K hnu z0 cov hcov β p) +
        ∑ k : Fin 3, inner ℝ (u.2 (patchedConeFrame K nu z0 p k))
          (nativeSmoothD1 cov β p
            (patchedConeFrame K nu z0 p (coneHodgeFirst k))
            (patchedConeFrame K nu z0 p (coneHodgeSecond k))) := by
  simp only [coneSmoothExtendedHessian_apply, map_zero, neg_zero, zero_add]
  change inner ℝ u.1 (coneSmoothCoordinateDivergence K hnu z0 cov hcov β p) +
    coloredCometric K nu z0 p u.2
      (nativeSmoothHodgeD1 K hnu z0 cov hcov β p) = _
  rw [kphiNativeHodgeD1_pairing_nativeFrame K hnu]

/- The next three private definitions are finite polynomial notation for the
standard 3x3 alternating contraction.  They introduce no chart, frame, measure,
gauge, or new original model. -/
private def kphiNativeDet3 (T : Fin 3 → Fin 3 → ℝ) : ℝ :=
  T 0 0 * (T 1 1 * T 2 2 - T 1 2 * T 2 1) -
    T 0 1 * (T 1 0 * T 2 2 - T 1 2 * T 2 0) +
    T 0 2 * (T 1 0 * T 2 1 - T 1 1 * T 2 0)

private def kphiNativeAlgebraOne
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (T : Fin 3 → Fin 3 → ℝ) (P : Fin 3 → V) (l : Fin 3) : V :=
  T 0 l • P 0 + T 1 l • P 1 + T 2 l • P 2

private def kphiNativeAlgebraTwo
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (T : Fin 3 → Fin 3 → ℝ) (Q : Fin 3 → V) (m n : Fin 3) : V :=
  (T 1 m * T 2 n - T 2 m * T 1 n) • Q 0 +
    (T 2 m * T 0 n - T 0 m * T 2 n) • Q 1 +
    (T 0 m * T 1 n - T 1 m * T 0 n) • Q 2

/-- Signed determinant covariance of the complete alternating contraction.
This polynomial proof is valid also when det T = 0; invertibility is needed
only when the eventual geometric consumer divides by the signed determinant. -/
private theorem kphiNativeAlternatingContraction_det
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (T : Fin 3 → Fin 3 → ℝ) (P Q : Fin 3 → V) :
    inner ℝ (kphiNativeAlgebraOne T P 0) (kphiNativeAlgebraTwo T Q 1 2) +
      inner ℝ (kphiNativeAlgebraOne T P 1) (kphiNativeAlgebraTwo T Q 2 0) +
      inner ℝ (kphiNativeAlgebraOne T P 2) (kphiNativeAlgebraTwo T Q 0 1) =
      kphiNativeDet3 T *
        (inner ℝ (P 0) (Q 0) + inner ℝ (P 1) (Q 1) +
          inner ℝ (P 2) (Q 2)) := by
  simp [kphiNativeAlgebraOne, kphiNativeAlgebraTwo, kphiNativeDet3,
    inner_add_left, inner_add_right, inner_smul_left, inner_smul_right]
  <;> ring

private def kphiNativeEpsilon3 (i j k : Fin 3) : ℝ :=
  if (i = 0 ∧ j = 1 ∧ k = 2) ∨ (i = 1 ∧ j = 2 ∧ k = 0) ∨
      (i = 2 ∧ j = 0 ∧ k = 1) then 1
  else if (i = 0 ∧ j = 2 ∧ k = 1) ∨ (i = 2 ∧ j = 1 ∧ k = 0) ∨
      (i = 1 ∧ j = 0 ∧ k = 2) then -1 else 0

/-- Exact minus-residual sign for the unhalved coordinate derivative tensor:
the result is b*(A_i D_j phi - A_j D_i phi), including i=j. -/
private theorem kphiNativeCoordinateCurl_sign
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (a : Fin 3 → V) (d : Fin 3 → ℝ) (s : V) (b : ℝ)
    (i j : Fin 3) :
    inner ℝ (a 0)
        ((b * (d 1 * kphiNativeEpsilon3 i j 2 -
          d 2 * kphiNativeEpsilon3 i j 1)) • s) +
      inner ℝ (a 1)
        ((b * (d 2 * kphiNativeEpsilon3 i j 0 -
          d 0 * kphiNativeEpsilon3 i j 2)) • s) +
      inner ℝ (a 2)
        ((b * (d 0 * kphiNativeEpsilon3 i j 1 -
          d 1 * kphiNativeEpsilon3 i j 0)) • s) =
      b * (inner ℝ (a i) s * d j - inner ℝ (a j) s * d i) := by
  fin_cases i <;> fin_cases j <;>
    simp [kphiNativeEpsilon3, inner_smul_right] <;> ring

/-- Scalar cancellation for the ACTUAL signed b=Delta/J convention.
No positivity, orientation choice, or Jacobian-one convention is added. -/
private theorem kphiNativeSignedDensityCancellation
    (J Δ A B : ℝ) (hJ : J ≠ 0) (hΔ : Δ ≠ 0) :
    J * ((Δ / J) * (A - B) / Δ) = -(B - A) := by
  field_simp [hJ, hΔ]
  <;> ring



/-- The exact native compact-test consequence of the original graph kernel.
This lemma still uses the ORIGINAL patched measure.  It does not assert any
coordinate weak-curl identity before the actual chart/test calculation. -/
private theorem kphiNativeKernel_oneForm_test
    (K : Representative) {nu : ℝ} (hnu : 0 < nu) (z0 : Circle)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K))
    (hA : ∀ p v, A p v ∈ su2)
    (hreg : kphiNativeCanonicalRegularity K A)
    (Nq : NativeField K) (hNq : NativeMemL2 K nu z0 Nq)
    (hGraph : (toH K nu z0 Nq hNq, 0) ∈
      (minimalHessian K hnu z0 A hA hreg).graph)
    (hScalar : ∀ᵐ p ∂patchedConeMeasure K nu, (Nq p).1 = 0)
    (β : ConeSmoothOneForm K NativeWL1HSU2)
    (C : Set (Complement K)) (hC : IsCompact C)
    (hβ : ∀ p, p ∉ C → β p = 0) :
    let cov := hilbertNativeAdjointConnection (𝓡 3) A hA
    let f : Complement K → ℝ := fun p =>
      ∑ k : Fin 3, inner ℝ ((Nq p).2 (patchedConeFrame K nu z0 p k))
        (nativeSmoothD1 cov β p
          (patchedConeFrame K nu z0 p (coneHodgeFirst k))
          (patchedConeFrame K nu z0 p (coneHodgeSecond k)))
    Integrable f (patchedConeMeasure K nu) ∧
      (∫ p, f p ∂patchedConeMeasure K nu) = 0 := by
  let cov := hilbertNativeAdjointConnection (𝓡 3) A hA
  let hcov := hilbertNativeAdjointConnection_contMDiff (𝓡 3) A hA hreg
  let d : compactSmoothCore K nu z0 := kphiNativePackedTest K nu z0 β C hC hβ
  let Cd : compactSmoothCore K nu z0 := compactCoreHessian K z0 hnu A hA hreg d
  let outField : NativeField K := smoothNativeField K Cd.val
  let hOut : NativeMemL2 K nu z0 outField :=
    smoothNativeField_memL2 K hnu z0 Cd.val Cd.property
  have htest :=
    _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelCoreWeakTests.minimal_kernel_compact_test
      K hnu z0 A hA hreg (toH K nu z0 Nq hNq) hGraph d
  change inner ℝ (toH K nu z0 Nq hNq) (toH K nu z0 outField hOut) = 0 at htest
  rw [toH_inner K hnu.ne' z0 Nq outField hNq hOut] at htest
  have hAE : (fun p => extendedInner K nu z0 p (Nq p) (outField p))
      =ᵐ[patchedConeMeasure K nu] (fun p =>
        ∑ k : Fin 3, inner ℝ ((Nq p).2 (patchedConeFrame K nu z0 p k))
          (nativeSmoothD1 cov β p
            (patchedConeFrame K nu z0 p (coneHodgeFirst k))
            (patchedConeFrame K nu z0 p (coneHodgeSecond k)))) := by
    filter_upwards [hScalar] with p hp
    change extendedInner K nu z0 p (Nq p)
      ((coneSmoothExtendedHessian K hnu.ne' z0 cov hcov (0, β)).1 p,
       (coneSmoothExtendedHessian K hnu.ne' z0 cov hcov (0, β)).2 p) = _
    rw [kphiNativeExtendedPairing_zeroBeta K hnu.ne' z0 cov hcov p (Nq p) β]
    simp only [hp, inner_zero_left, zero_add]
  have hInt := native_pairing_integrable K hnu.ne' z0 Nq outField hNq hOut
  exact ⟨hInt.congr hAE, (integral_congr_ae hAE).symm.trans htest⟩


-- Actual chart vector fields and their commuting bracket.
private theorem kphiNativeCenteredCoordinates_contMDiff
    (K : Representative) (z0 : Circle) (p0 : Complement K) :
    ContMDiff (𝓡 3) 𝓘(ℝ, NativeWL1R3) ∞
      (kphiNativeCenteredCoordinates K z0 p0) := by
  have hAffine : ContMDiff 𝓘(ℝ, NativeChartR3) 𝓘(ℝ, NativeWL1R3) ∞
      (fun y : NativeChartR3 =>
        kphiNativeActualCE y - kphiNativeChartCenter K z0 p0) :=
    (kphiNativeActualCE.toContinuousLinearMap.contDiff.sub contDiff_const).contMDiff
  exact hAffine.comp (complementCoordinates_contMDiff K z0)

private theorem kphiNativePsi_contMDiffAt
    (K : Representative) (z0 : Circle) (p0 : Complement K)
    (x : NativeWL1R3) (hx : x ∈ kphiNativeCenteredDomain K z0 p0) :
    ContMDiffAt 𝓘(ℝ, NativeWL1R3) (𝓡 3) ∞
      (kphiNativePsi K z0 p0) x := by
  classical
  let f : kphiNativeCenteredDomain K z0 p0 → complementCoordinateOpen K z0 :=
    fun y => ⟨kphiNativeActualCE.symm
      (y.val + kphiNativeChartCenter K z0 p0), y.property⟩
  have hAffine : ContMDiff 𝓘(ℝ, NativeWL1R3) 𝓘(ℝ, NativeChartR3) ∞
      (fun y : NativeWL1R3 =>
        kphiNativeActualCE.symm (y + kphiNativeChartCenter K z0 p0)) :=
    (kphiNativeActualCE.symm.toContinuousLinearMap.contDiff.comp
      (contDiff_id.add contDiff_const)).contMDiff
  have hfval : ContMDiff 𝓘(ℝ, NativeWL1R3) 𝓘(ℝ, NativeChartR3) ∞
      (Subtype.val ∘ f) := by
    exact hAffine.comp contMDiff_subtype_val
  have hf : ContMDiff 𝓘(ℝ, NativeWL1R3) 𝓘(ℝ, NativeChartR3) ∞ f :=
    (ContMDiff.subtypeVal_comp_iff (complementCoordinateOpen K z0) f).mp hfval
  have hfun :
      (fun y : kphiNativeCenteredDomain K z0 p0 => kphiNativePsi K z0 p0 y.val) =
        (complementCoordinateDiffeomorph K z0).symm ∘ f := by
    funext y
    simp only [Function.comp_apply, kphiNativePsi, dif_pos y.property, f]
  have hs : ContMDiff 𝓘(ℝ, NativeWL1R3) (𝓡 3) ∞
      (fun y : kphiNativeCenteredDomain K z0 p0 => kphiNativePsi K z0 p0 y.val) := by
    rw [hfun]
    exact (complementCoordinateDiffeomorph K z0).symm.contMDiff.comp hf
  have hsx : ContMDiffAt 𝓘(ℝ, NativeWL1R3) (𝓡 3) ∞
      (fun y : kphiNativeCenteredDomain K z0 p0 => kphiNativePsi K z0 p0 y.val)
      (⟨x, hx⟩ : kphiNativeCenteredDomain K z0 p0) := hs.contMDiffAt
  exact contMDiffAt_subtype_iff.mp hsx

/-- The two inverse-function identities differentiated in their actual models. -/
private theorem kphiNativeCoordinateDerivative_inverse_pair
    (K : Representative) (z0 : Circle) (p0 p : Complement K) :
    (mfderiv (𝓡 3) 𝓘(ℝ, NativeWL1R3)
      (kphiNativeCenteredCoordinates K z0 p0) p).comp
        (mfderiv 𝓘(ℝ, NativeWL1R3) (𝓡 3) (kphiNativePsi K z0 p0)
          (kphiNativeCenteredCoordinates K z0 p0 p)) =
      ContinuousLinearMap.id ℝ NativeWL1R3 ∧
    (mfderiv 𝓘(ℝ, NativeWL1R3) (𝓡 3) (kphiNativePsi K z0 p0)
      (kphiNativeCenteredCoordinates K z0 p0 p)).comp
        (mfderiv (𝓡 3) 𝓘(ℝ, NativeWL1R3)
          (kphiNativeCenteredCoordinates K z0 p0) p) =
      ContinuousLinearMap.id ℝ (TangentSpace (𝓡 3) p) := by
  have hgeneric (κ : Complement K → NativeWL1R3) (ψ : NativeWL1R3 → Complement K)
      (hκ : MDifferentiable (𝓡 3) 𝓘(ℝ, NativeWL1R3) κ)
      (hψ : MDifferentiableAt 𝓘(ℝ, NativeWL1R3) (𝓡 3) ψ (κ p))
      (hbase : ψ (κ p) = p)
      (hleftEv : ψ ∘ κ =ᶠ[𝓝 p] id)
      (hrightEv : κ ∘ ψ =ᶠ[𝓝 (κ p)] id) :
      (mfderiv (𝓡 3) 𝓘(ℝ, NativeWL1R3) κ p).comp
          (mfderiv 𝓘(ℝ, NativeWL1R3) (𝓡 3) ψ (κ p)) =
        ContinuousLinearMap.id ℝ NativeWL1R3 ∧
      (mfderiv 𝓘(ℝ, NativeWL1R3) (𝓡 3) ψ (κ p)).comp
          (mfderiv (𝓡 3) 𝓘(ℝ, NativeWL1R3) κ p) =
        ContinuousLinearMap.id ℝ (TangentSpace (𝓡 3) p) := by
    let E := TangentSpace (𝓡 3) p
    let Dκ : E →L[ℝ] NativeWL1R3 := mfderiv (𝓡 3) 𝓘(ℝ, NativeWL1R3) κ p
    let Dψ : NativeWL1R3 →L[ℝ] E :=
      mfderiv 𝓘(ℝ, NativeWL1R3) (𝓡 3) ψ (κ p)
    have hleftChain :
        (mfderiv (𝓡 3) (𝓡 3) (ψ ∘ κ) p : E →L[ℝ] E) = Dψ.comp Dκ :=
      mfderiv_comp p hψ (hκ p)
    have hleftCongr :
        (mfderiv (𝓡 3) (𝓡 3) (ψ ∘ κ) p : E →L[ℝ] E) =
        (mfderiv (𝓡 3) (𝓡 3) id p : E →L[ℝ] E) := hleftEv.mfderiv_eq
    have hleft : Dψ.comp Dκ = ContinuousLinearMap.id ℝ E :=
      hleftChain.symm.trans (hleftCongr.trans mfderiv_id)
    have hrightChain :
        (mfderiv 𝓘(ℝ, NativeWL1R3) 𝓘(ℝ, NativeWL1R3) (κ ∘ ψ) (κ p) :
          NativeWL1R3 →L[ℝ] NativeWL1R3) = Dκ.comp Dψ := by
      apply ContinuousLinearMap.ext
      intro v
      exact mfderiv_comp_apply_of_eq (x := κ p) (y := p) (hκ p) hψ hbase v
    have hrightCongr :
        (mfderiv 𝓘(ℝ, NativeWL1R3) 𝓘(ℝ, NativeWL1R3) (κ ∘ ψ) (κ p) :
          NativeWL1R3 →L[ℝ] NativeWL1R3) =
        (mfderiv 𝓘(ℝ, NativeWL1R3) 𝓘(ℝ, NativeWL1R3) id (κ p) :
          NativeWL1R3 →L[ℝ] NativeWL1R3) := hrightEv.mfderiv_eq
    have hright : Dκ.comp Dψ = ContinuousLinearMap.id ℝ NativeWL1R3 :=
      hrightChain.symm.trans (hrightCongr.trans mfderiv_id)
    exact ⟨hright, hleft⟩
  have hκ : MDifferentiable (𝓡 3) 𝓘(ℝ, NativeWL1R3)
      (kphiNativeCenteredCoordinates K z0 p0) :=
    (kphiNativeCenteredCoordinates_contMDiff K z0 p0).mdifferentiable (by simp)
  have hmem : kphiNativeCenteredCoordinates K z0 p0 p ∈
      kphiNativeCenteredDomain K z0 p0 := kphiNativeCenteredCoordinates_memDomain K z0 p0 p
  have hψ : MDifferentiableAt 𝓘(ℝ, NativeWL1R3) (𝓡 3) (kphiNativePsi K z0 p0)
      (kphiNativeCenteredCoordinates K z0 p0 p) :=
    (kphiNativePsi_contMDiffAt K z0 p0 _ hmem).mdifferentiableAt (by simp)
  have hleftEv : (kphiNativePsi K z0 p0) ∘ (kphiNativeCenteredCoordinates K z0 p0)
      =ᶠ[𝓝 p] id :=
    Filter.Eventually.of_forall (fun q => kphiNativePsi_centeredCoordinates K z0 p0 q)
  have hrightEv : (kphiNativeCenteredCoordinates K z0 p0) ∘ (kphiNativePsi K z0 p0)
      =ᶠ[𝓝 (kphiNativeCenteredCoordinates K z0 p0 p)] id := by
    filter_upwards [(kphiNativeCenteredDomain K z0 p0).isOpen.mem_nhds hmem] with y hy
    exact kphiNativeCenteredCoordinates_psi K z0 p0 y hy
  exact hgeneric (kphiNativeCenteredCoordinates K z0 p0) (kphiNativePsi K z0 p0)
    hκ hψ (kphiNativePsi_centeredCoordinates K z0 p0 p) hleftEv hrightEv

private theorem kphiNativeCenteredCoordinates_inverse_mfderiv
    (K : Representative) (z0 : Circle) (p0 p : Complement K) :
    (mfderiv (𝓡 3) 𝓘(ℝ, NativeWL1R3)
      (kphiNativeCenteredCoordinates K z0 p0) p).inverse =
      mfderiv 𝓘(ℝ, NativeWL1R3) (𝓡 3) (kphiNativePsi K z0 p0)
        (kphiNativeCenteredCoordinates K z0 p0 p) := by
  exact ContinuousLinearMap.inverse_eq
    (kphiNativeCoordinateDerivative_inverse_pair K z0 p0 p).1
    (kphiNativeCoordinateDerivative_inverse_pair K z0 p0 p).2

private theorem kphiNativeCenteredCoordinates_isInvertible_mfderiv
    (K : Representative) (z0 : Circle) (p0 p : Complement K) :
    (mfderiv (𝓡 3) 𝓘(ℝ, NativeWL1R3)
      (kphiNativeCenteredCoordinates K z0 p0) p).IsInvertible := by
  exact ContinuousLinearMap.IsInvertible.of_inverse
    (kphiNativeCoordinateDerivative_inverse_pair K z0 p0 p).1
    (kphiNativeCoordinateDerivative_inverse_pair K z0 p0 p).2

private def kphiNativeEuclideanCoordinateField (i : Fin 3)
    (x : NativeWL1R3) : TangentSpace 𝓘(ℝ, NativeWL1R3) x :=
  (EuclideanSpace.basisFun (𝕜 := ℝ) (ι := Fin 3)) i

private def kphiNativeCoordinateField
    (K : Representative) (z0 : Circle) (p0 : Complement K) (i : Fin 3)
    (p : Complement K) : TangentSpace (𝓡 3) p :=
  kphiNativeCoordinateVector K z0 p0 i (kphiNativeCenteredCoordinates K z0 p0 p)

private theorem kphiNativeCoordinateField_apply_psi
    (K : Representative) (z0 : Circle) (p0 : Complement K) (i : Fin 3)
    (x : NativeWL1R3) (hx : x ∈ kphiNativeCenteredDomain K z0 p0) :
    kphiNativeCoordinateField K z0 p0 i (kphiNativePsi K z0 p0 x) =
      kphiNativeCoordinateVector K z0 p0 i x := by
  exact congrArg
    (fun y : NativeWL1R3 =>
      (kphiNativeCoordinateVector K z0 p0 i y :
        TangentSpace (𝓡 3) (kphiNativePsi K z0 p0 x)))
    (kphiNativeCenteredCoordinates_psi K z0 p0 x hx)

private theorem kphiNativeCoordinateField_eq_mpullback
    (K : Representative) (z0 : Circle) (p0 : Complement K) (i : Fin 3) :
    kphiNativeCoordinateField K z0 p0 i =
      VectorField.mpullback (𝓡 3) 𝓘(ℝ, NativeWL1R3)
        (kphiNativeCenteredCoordinates K z0 p0) (kphiNativeEuclideanCoordinateField i) := by
  funext p
  exact (congrArg
    (fun D : NativeWL1R3 →L[ℝ] TangentSpace (𝓡 3) p =>
      D ((EuclideanSpace.basisFun (𝕜 := ℝ) (ι := Fin 3)) i))
    (kphiNativeCenteredCoordinates_inverse_mfderiv K z0 p0 p)).symm

private theorem kphiNativeEuclideanCoordinateField_contMDiff (i : Fin 3) :
    ContMDiff 𝓘(ℝ, NativeWL1R3) (𝓘(ℝ, NativeWL1R3)).tangent ∞
      (fun x : NativeWL1R3 =>
        (⟨x, kphiNativeEuclideanCoordinateField i x⟩ :
          TangentBundle 𝓘(ℝ, NativeWL1R3) NativeWL1R3)) := by
  exact contMDiff_vectorSpace_iff_contDiff.mpr contDiff_const

private theorem kphiNativeCoordinateField_contMDiff
    (K : Representative) (z0 : Circle) (p0 : Complement K) (i : Fin 3) :
    ContMDiff (𝓡 3) (𝓡 3).tangent ∞
      (fun p : Complement K =>
        (⟨p, kphiNativeCoordinateField K z0 p0 i p⟩ :
          TangentBundle (𝓡 3) (Complement K))) := by
  rw [kphiNativeCoordinateField_eq_mpullback]
  exact (kphiNativeEuclideanCoordinateField_contMDiff i).mpullback_vectorField
    (kphiNativeCenteredCoordinates_contMDiff K z0 p0)
    (kphiNativeCenteredCoordinates_isInvertible_mfderiv K z0 p0) (by simp)

private theorem kphiNativeCoordinateField_mdifferentiableAt
    (K : Representative) (z0 : Circle) (p0 : Complement K) (i : Fin 3)
    (p : Complement K) :
    MDifferentiableAt (𝓡 3) (𝓡 3).tangent
      (fun q : Complement K =>
        (⟨q, kphiNativeCoordinateField K z0 p0 i q⟩ :
          TangentBundle (𝓡 3) (Complement K))) p := by
  exact (kphiNativeCoordinateField_contMDiff K z0 p0 i).mdifferentiableAt (by simp)

private theorem kphiNativeEuclideanCoordinateField_mlieBracket
    (i j : Fin 3) :
    VectorField.mlieBracket 𝓘(ℝ, NativeWL1R3)
      (kphiNativeEuclideanCoordinateField i) (kphiNativeEuclideanCoordinateField j) =
      (fun x : NativeWL1R3 => (0 : TangentSpace 𝓘(ℝ, NativeWL1R3) x)) := by
  have hfull :
      VectorField.mlieBracketWithin 𝓘(ℝ, NativeWL1R3)
        (kphiNativeEuclideanCoordinateField i) (kphiNativeEuclideanCoordinateField j)
        Set.univ =
      VectorField.mlieBracket 𝓘(ℝ, NativeWL1R3)
        (kphiNativeEuclideanCoordinateField i) (kphiNativeEuclideanCoordinateField j) := by
    apply VectorField.mlieBracketWithin_univ
  have hflat :
      VectorField.mlieBracketWithin 𝓘(ℝ, NativeWL1R3)
        (kphiNativeEuclideanCoordinateField i) (kphiNativeEuclideanCoordinateField j)
        Set.univ =
      VectorField.lieBracketWithin ℝ
        (fun _ : NativeWL1R3 => (EuclideanSpace.basisFun (𝕜 := ℝ) (ι := Fin 3)) i)
        (fun _ : NativeWL1R3 => (EuclideanSpace.basisFun (𝕜 := ℝ) (ι := Fin 3)) j)
        Set.univ := by
    apply VectorField.mlieBracketWithin_eq_lieBracketWithin
  have hzero :
      VectorField.lieBracketWithin ℝ
        (fun _ : NativeWL1R3 => (EuclideanSpace.basisFun (𝕜 := ℝ) (ι := Fin 3)) i)
        (fun _ : NativeWL1R3 => (EuclideanSpace.basisFun (𝕜 := ℝ) (ι := Fin 3)) j)
        Set.univ = (fun _ : NativeWL1R3 => (0 : NativeWL1R3)) := by
    funext x
    simp only [VectorField.lieBracketWithin, fderivWithin_const_apply,
      zero_apply, sub_self]
  exact hfull.symm.trans (hflat.trans hzero)

/-- These coordinate fields commute on the whole actual chart manifold. -/
private theorem kphiNativeCoordinateField_mlieBracket
    (K : Representative) (z0 : Circle) (p0 : Complement K) (i j : Fin 3)
    (p : Complement K) :
    VectorField.mlieBracket (𝓡 3)
      (kphiNativeCoordinateField K z0 p0 i) (kphiNativeCoordinateField K z0 p0 j) p = 0 := by
  rw [kphiNativeCoordinateField_eq_mpullback K z0 p0 i,
    kphiNativeCoordinateField_eq_mpullback K z0 p0 j]
  have hnat := VectorField.mpullback_mlieBracket
    (I := 𝓡 3) (I' := 𝓘(ℝ, NativeWL1R3))
    (f := kphiNativeCenteredCoordinates K z0 p0)
    (V := kphiNativeEuclideanCoordinateField i)
    (W := kphiNativeEuclideanCoordinateField j) (x₀ := p)
    ((kphiNativeEuclideanCoordinateField_contMDiff i).mdifferentiableAt (by simp))
    ((kphiNativeEuclideanCoordinateField_contMDiff j).mdifferentiableAt (by simp))
    (kphiNativeCenteredCoordinates_contMDiff K z0 p0).contMDiffAt (by simp)
  calc
    VectorField.mlieBracket (𝓡 3)
        (VectorField.mpullback (𝓡 3) 𝓘(ℝ, NativeWL1R3)
          (kphiNativeCenteredCoordinates K z0 p0) (kphiNativeEuclideanCoordinateField i))
        (VectorField.mpullback (𝓡 3) 𝓘(ℝ, NativeWL1R3)
          (kphiNativeCenteredCoordinates K z0 p0) (kphiNativeEuclideanCoordinateField j)) p =
        VectorField.mpullback (𝓡 3) 𝓘(ℝ, NativeWL1R3)
          (kphiNativeCenteredCoordinates K z0 p0)
          (VectorField.mlieBracket 𝓘(ℝ, NativeWL1R3)
            (kphiNativeEuclideanCoordinateField i) (kphiNativeEuclideanCoordinateField j)) p :=
      hnat.symm
    _ = 0 := by
      rw [kphiNativeEuclideanCoordinateField_mlieBracket]
      simp only [VectorField.mpullback_apply, map_zero]

private theorem kphiNativeCoordinateFields_on_ball
    (K : Representative) (z0 : Circle) (p0 : Complement K)
    (R : ℝ)
    (hpatch : Metric.closedBall (0 : NativeWL1R3) R ⊆
      kphiNativeCenteredPatch K z0 p0)
    (i j : Fin 3) (x : NativeWL1R3)
    (hx : x ∈ Metric.ball (0 : NativeWL1R3) R) :
    kphiNativeCoordinateField K z0 p0 i (kphiNativePsi K z0 p0 x) =
      kphiNativeCoordinateVector K z0 p0 i x ∧
    VectorField.mlieBracket (𝓡 3)
      (kphiNativeCoordinateField K z0 p0 i) (kphiNativeCoordinateField K z0 p0 j)
      (kphiNativePsi K z0 p0 x) = 0 := by
  have hxpatch : x ∈ kphiNativeCenteredPatch K z0 p0 :=
    hpatch (Metric.ball_subset_closedBall hx)
  have hxdomain : x ∈ kphiNativeCenteredDomain K z0 p0 := by
    rcases hxpatch with ⟨p, hp, rfl⟩
    exact kphiNativeCenteredCoordinates_memDomain K z0 p0 p
  exact ⟨kphiNativeCoordinateField_apply_psi K z0 p0 i x hxdomain,
    kphiNativeCoordinateField_mlieBracket K z0 p0 i j (kphiNativePsi K z0 p0 x)⟩



private theorem kphiNativeCenteredCoordinates_isOpenMap
    (K : Representative) (z0 : Circle) (p0 : Complement K) :
    IsOpenMap (kphiNativeCenteredCoordinates K z0 p0) := by
  have hRaw : IsOpenMap (complementCoordinates K z0) := by
    change IsOpenMap (fun p : Complement K =>
      ((complementCoordinateDiffeomorph K z0 p : complementCoordinateOpen K z0) : NativeChartR3))
    exact (complementCoordinateOpen K z0).isOpen.isOpenMap_subtype_val.comp
      (complementCoordinateDiffeomorph K z0).toHomeomorph.isOpenMap
  have hAffine : IsOpenMap (fun y : NativeChartR3 =>
      kphiNativeActualCE y - kphiNativeChartCenter K z0 p0) := by
    have h := (Homeomorph.addRight (-kphiNativeChartCenter K z0 p0)).isOpenMap.comp
      kphiNativeActualCE.toHomeomorph.isOpenMap
    change IsOpenMap (fun y : NativeChartR3 =>
      kphiNativeActualCE y + -kphiNativeChartCenter K z0 p0) at h
    simpa only [sub_eq_add_neg] using h
  exact hAffine.comp hRaw

private theorem kphiNativeCenteredPatch_isOpen
    (K : Representative) (z0 : Circle) (p0 : Complement K) :
    IsOpen (kphiNativeCenteredPatch K z0 p0) := by
  exact kphiNativeCenteredCoordinates_isOpenMap K z0 p0 _
    ((complementSimplyConnectedOpenCover K).isOpen_baseSet (kphiNativePatchIndex K p0))

private theorem kphiNativeCenteredPatch_psi
    (K : Representative) (z0 : Circle) (p0 : Complement K)
    (x : NativeWL1R3) (hx : x ∈ kphiNativeCenteredPatch K z0 p0) :
    kphiNativePsi K z0 p0 x ∈
      (complementSimplyConnectedOpenCover K).baseSet (kphiNativePatchIndex K p0) := by
  obtain ⟨p, hp, rfl⟩ := hx
  rw [kphiNativePsi_centeredCoordinates K z0 p0 p]
  exact hp

private theorem kphiNativeCenteredPatch_radius
    (K : Representative) (z0 : Circle) (p0 : Complement K) :
    ∃ R : ℝ, 0 < R ∧ IsCompact (Metric.closedBall (0 : NativeWL1R3) R) ∧
      Metric.closedBall (0 : NativeWL1R3) R ⊆ kphiNativeCenteredPatch K z0 p0 := by
  obtain ⟨ε, hε, hεball⟩ :=
    Metric.isOpen_iff.mp (kphiNativeCenteredPatch_isOpen K z0 p0)
      0 (kphiNativeCenteredPatch_center K z0 p0)
  refine ⟨ε / 2, half_pos hε, isCompact_closedBall _ _, ?_⟩
  intro x hx
  apply hεball
  exact Metric.mem_ball.mpr
    (lt_of_le_of_lt (Metric.mem_closedBall.mp hx) (half_lt_self hε))

private theorem kphiNativeTestScalar_support
    (K : Representative) (z0 : Circle) (p0 : Complement K)
    (R : ℝ)
    (hR : Metric.closedBall (0 : NativeWL1R3) R ⊆ kphiNativeCenteredPatch K z0 p0)
    (φ : NativeWL1R3 → ℝ) (hφc : HasCompactSupport φ)
    (hφsupp : tsupport φ ⊆ Metric.ball (0 : NativeWL1R3) R) :
    ∃ C : Set (Complement K), IsCompact C ∧
      C ⊆ (complementSimplyConnectedOpenCover K).baseSet (kphiNativePatchIndex K p0) ∧
      tsupport (fun p => φ (kphiNativeCenteredCoordinates K z0 p0 p)) ⊆ C := by
  let C : Set (Complement K) := kphiNativePsi K z0 p0 '' tsupport φ
  have hPatch : tsupport φ ⊆ kphiNativeCenteredPatch K z0 p0 :=
    fun x hx => hR (Metric.ball_subset_closedBall (hφsupp hx))
  have hPsi : ContinuousOn (kphiNativePsi K z0 p0) (tsupport φ) := by
    intro x hx
    exact (kphiNativePsi_contMDiffAt K z0 p0 x
      (kphiNativeCenteredPatch_subset_domain K z0 p0 (hPatch hx))).continuousAt.continuousWithinAt
  have hC : IsCompact C := hφc.image_of_continuousOn hPsi
  have hCP : C ⊆ (complementSimplyConnectedOpenCover K).baseSet
      (kphiNativePatchIndex K p0) := by
    rintro p ⟨x, hx, rfl⟩
    exact kphiNativeCenteredPatch_psi K z0 p0 x (hPatch hx)
  have hSupport : Function.support
      (fun p => φ (kphiNativeCenteredCoordinates K z0 p0 p)) ⊆ C := by
    intro p hp
    exact ⟨kphiNativeCenteredCoordinates K z0 p0 p,
      subset_tsupport φ hp, kphiNativePsi_centeredCoordinates K z0 p0 p⟩
  exact ⟨C, hC, hCP, closure_minimal hSupport hC.isClosed⟩

private theorem kphiNativeTestScalar_contMDiff
    (K : Representative) (z0 : Circle) (p0 : Complement K)
    (φ : NativeWL1R3 → ℝ)
    (hφ : ContDiff ℝ (↑(⊤ : ℕ∞) : ℕ∞ω) φ) :
    ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞
      (fun p => φ (kphiNativeCenteredCoordinates K z0 p0 p)) := by
  exact hφ.contMDiff.comp (kphiNativeCenteredCoordinates_contMDiff K z0 p0)


-- Actual positive Haar multiplier and centered original measure.
private def kphiNativeMatrixDecoder : Matrix2 →L[ℝ] NativeWL1HSU2 :=
  (toMatrix.toLinearMap.leftInverse).toContinuousLinearMap

private theorem kphiNativeMatrixDecoder_toMatrix (v : NativeWL1HSU2) :
    kphiNativeMatrixDecoder (toMatrix v) = v := by
  have hinj : LinearMap.ker toMatrix.toLinearMap = ⊥ :=
    LinearMap.ker_eq_bot.mpr cp127ToMatrix_injective
  change toMatrix.toLinearMap.leftInverse (toMatrix v) = v
  exact DFunLike.congr_fun (LinearMap.leftInverse_comp_of_inj hinj) v

private def kphiNativeMatrixMul : Matrix2 →L[ℝ] Matrix2 →L[ℝ] Matrix2 :=
  (LinearMap.mul ℝ Matrix2).toContinuousBilinearMap

private theorem kphiNativeMatrixMul_apply (M N : Matrix2) :
    kphiNativeMatrixMul M N = M * N := rfl

private def kphiNativeMatrixConjTranspose : Matrix2 →L[ℝ] Matrix2 :=
  (show Matrix2 →ₗ[ℝ] Matrix2 from
    (Matrix.conjTransposeLinearEquiv (Fin 2) (Fin 2) ℝ ℂ).toLinearMap).toContinuousLinearMap

private theorem kphiNativeMatrixConjTranspose_apply (M : Matrix2) :
    kphiNativeMatrixConjTranspose M = Matrix.conjTranspose M := rfl

private theorem kphiNativeGaugeAction_eq_decode (g : Matrix2)
    (hgL : Matrix.conjTranspose g * g = 1)
    (hgR : g * Matrix.conjTranspose g = 1) (v : NativeWL1HSU2) :
    kphiNativeGaugeAction g v =
      kphiNativeMatrixDecoder (g * toMatrix v * Matrix.conjTranspose g) := by
  rw [← kphiNativeGaugeAction_matrix g hgL hgR v]
  exact (kphiNativeMatrixDecoder_toMatrix (kphiNativeGaugeAction g v)).symm

private theorem kphiNativeGaugeAction_symm_eq_decode (g : Matrix2)
    (hgL : Matrix.conjTranspose g * g = 1)
    (hgR : g * Matrix.conjTranspose g = 1) (v : NativeWL1HSU2) :
    (kphiNativeGaugeAction g).symm v =
      kphiNativeMatrixDecoder (Matrix.conjTranspose g * toMatrix v * g) := by
  rw [← kphiNativeGaugeAction_symm_matrix g hgL hgR v]
  exact (kphiNativeMatrixDecoder_toMatrix ((kphiNativeGaugeAction g).symm v)).symm

private def kphiNativeDecodedConjugation (z : Matrix2 × NativeWL1HSU2) : NativeWL1HSU2 :=
  kphiNativeMatrixDecoder (z.1 * toMatrix z.2 * Matrix.conjTranspose z.1)

private def kphiNativeDecodedInverseConjugation (z : Matrix2 × NativeWL1HSU2) : NativeWL1HSU2 :=
  kphiNativeMatrixDecoder (Matrix.conjTranspose z.1 * toMatrix z.2 * z.1)

private theorem kphiNativeDecodedConjugation_contMDiff :
    letI : NormedAddCommGroup Matrix2 := Matrix.normedAddCommGroup
    letI : NormedSpace ℝ Matrix2 := Matrix.normedSpace (R := ℝ)
    letI kphiMatrixMixedChart :
        @ChartedSpace Matrix2
          ((Matrix.normedAddCommGroup : NormedAddCommGroup Matrix2).toUniformSpace.toTopologicalSpace)
          Matrix2
          (@instTopologicalSpaceMatrix (Fin 2) (Fin 2) ℂ (inferInstance : TopologicalSpace ℂ)) := by
      have hTopology :
          ((Matrix.normedAddCommGroup : NormedAddCommGroup Matrix2).toUniformSpace.toTopologicalSpace) =
          (@instTopologicalSpaceMatrix (Fin 2) (Fin 2) ℂ (inferInstance : TopologicalSpace ℂ)) := by rfl
      rw [hTopology]
      exact @chartedSpaceSelf Matrix2
        (@instTopologicalSpaceMatrix (Fin 2) (Fin 2) ℂ (inferInstance : TopologicalSpace ℂ))
    letI kphiHilbertMixedChart :
        @ChartedSpace NativeWL1HSU2
          ((WithLp.instProdNormedAddCommGroup (2 : ℝ≥0∞) ℝ ℂ).toUniformSpace.toTopologicalSpace)
          NativeWL1HSU2
          (WithLp.instProdTopologicalSpace (2 : ℝ≥0∞) ℝ ℂ) := by
      have hTopology :
          ((WithLp.instProdNormedAddCommGroup (2 : ℝ≥0∞) ℝ ℂ).toUniformSpace.toTopologicalSpace) =
          (WithLp.instProdTopologicalSpace (2 : ℝ≥0∞) ℝ ℂ) := by rfl
      rw [hTopology]
      exact @chartedSpaceSelf NativeWL1HSU2
        (WithLp.instProdTopologicalSpace (2 : ℝ≥0∞) ℝ ℂ)
    letI kphiProductMixedChart :
        @ChartedSpace (ModelProd Matrix2 NativeWL1HSU2)
          (@instTopologicalSpaceModelProd Matrix2
            ((Matrix.normedAddCommGroup : NormedAddCommGroup Matrix2).toUniformSpace.toTopologicalSpace)
            NativeWL1HSU2
            ((WithLp.instProdNormedAddCommGroup (2 : ℝ≥0∞) ℝ ℂ).toUniformSpace.toTopologicalSpace))
          (Matrix2 × NativeWL1HSU2)
          (@instTopologicalSpaceProd Matrix2 NativeWL1HSU2
            (@instTopologicalSpaceMatrix (Fin 2) (Fin 2) ℂ (inferInstance : TopologicalSpace ℂ))
            (WithLp.instProdTopologicalSpace (2 : ℝ≥0∞) ℝ ℂ)) :=
      @prodChartedSpace Matrix2
        ((Matrix.normedAddCommGroup : NormedAddCommGroup Matrix2).toUniformSpace.toTopologicalSpace)
        Matrix2
        (@instTopologicalSpaceMatrix (Fin 2) (Fin 2) ℂ (inferInstance : TopologicalSpace ℂ))
        kphiMatrixMixedChart
        NativeWL1HSU2
        ((WithLp.instProdNormedAddCommGroup (2 : ℝ≥0∞) ℝ ℂ).toUniformSpace.toTopologicalSpace)
        NativeWL1HSU2
        (WithLp.instProdTopologicalSpace (2 : ℝ≥0∞) ℝ ℂ)
        kphiHilbertMixedChart
    ContMDiff (𝓘(ℝ, Matrix2).prod 𝓘(ℝ, NativeWL1HSU2))
      𝓘(ℝ, NativeWL1HSU2) (↑(⊤ : ℕ∞) : ℕ∞ω) kphiNativeDecodedConjugation := by
  letI : NormedAddCommGroup Matrix2 := Matrix.normedAddCommGroup
  letI : NormedSpace ℝ Matrix2 := Matrix.normedSpace (R := ℝ)
  letI kphiMatrixMixedChart :
      @ChartedSpace Matrix2
        ((Matrix.normedAddCommGroup : NormedAddCommGroup Matrix2).toUniformSpace.toTopologicalSpace)
        Matrix2
        (@instTopologicalSpaceMatrix (Fin 2) (Fin 2) ℂ (inferInstance : TopologicalSpace ℂ)) := by
    have hTopology :
        ((Matrix.normedAddCommGroup : NormedAddCommGroup Matrix2).toUniformSpace.toTopologicalSpace) =
        (@instTopologicalSpaceMatrix (Fin 2) (Fin 2) ℂ (inferInstance : TopologicalSpace ℂ)) := by rfl
    rw [hTopology]
    exact @chartedSpaceSelf Matrix2
      (@instTopologicalSpaceMatrix (Fin 2) (Fin 2) ℂ (inferInstance : TopologicalSpace ℂ))
  letI kphiHilbertMixedChart :
      @ChartedSpace NativeWL1HSU2
        ((WithLp.instProdNormedAddCommGroup (2 : ℝ≥0∞) ℝ ℂ).toUniformSpace.toTopologicalSpace)
        NativeWL1HSU2
        (WithLp.instProdTopologicalSpace (2 : ℝ≥0∞) ℝ ℂ) := by
    have hTopology :
        ((WithLp.instProdNormedAddCommGroup (2 : ℝ≥0∞) ℝ ℂ).toUniformSpace.toTopologicalSpace) =
        (WithLp.instProdTopologicalSpace (2 : ℝ≥0∞) ℝ ℂ) := by rfl
    rw [hTopology]
    exact @chartedSpaceSelf NativeWL1HSU2
      (WithLp.instProdTopologicalSpace (2 : ℝ≥0∞) ℝ ℂ)
  letI kphiProductMixedChart :
      @ChartedSpace (ModelProd Matrix2 NativeWL1HSU2)
        (@instTopologicalSpaceModelProd Matrix2
          ((Matrix.normedAddCommGroup : NormedAddCommGroup Matrix2).toUniformSpace.toTopologicalSpace)
          NativeWL1HSU2
          ((WithLp.instProdNormedAddCommGroup (2 : ℝ≥0∞) ℝ ℂ).toUniformSpace.toTopologicalSpace))
        (Matrix2 × NativeWL1HSU2)
        (@instTopologicalSpaceProd Matrix2 NativeWL1HSU2
          (@instTopologicalSpaceMatrix (Fin 2) (Fin 2) ℂ (inferInstance : TopologicalSpace ℂ))
          (WithLp.instProdTopologicalSpace (2 : ℝ≥0∞) ℝ ℂ)) :=
    @prodChartedSpace Matrix2
      ((Matrix.normedAddCommGroup : NormedAddCommGroup Matrix2).toUniformSpace.toTopologicalSpace)
      Matrix2
      (@instTopologicalSpaceMatrix (Fin 2) (Fin 2) ℂ (inferInstance : TopologicalSpace ℂ))
      kphiMatrixMixedChart
      NativeWL1HSU2
      ((WithLp.instProdNormedAddCommGroup (2 : ℝ≥0∞) ℝ ℂ).toUniformSpace.toTopologicalSpace)
      NativeWL1HSU2
      (WithLp.instProdTopologicalSpace (2 : ℝ≥0∞) ℝ ℂ)
      kphiHilbertMixedChart
  let Pmixed : ((Matrix2 × NativeWL1HSU2) → Matrix2) → Prop := fun f =>
    ContMDiff (𝓘(ℝ, Matrix2).prod 𝓘(ℝ, NativeWL1HSU2)) 𝓘(ℝ, Matrix2) ∞ f
  let Pnorm : ((Matrix2 × NativeWL1HSU2) → Matrix2) → Prop := fun f =>
    letI : TopologicalSpace Matrix2 :=
      (Matrix.normedAddCommGroup : NormedAddCommGroup Matrix2).toUniformSpace.toTopologicalSpace
    letI : TopologicalSpace NativeWL1HSU2 :=
      (WithLp.instProdNormedAddCommGroup (2 : ℝ≥0∞) ℝ ℂ).toUniformSpace.toTopologicalSpace
    letI : TopologicalSpace (Matrix2 × NativeWL1HSU2) :=
      @instTopologicalSpaceProd Matrix2 NativeWL1HSU2
        ((Matrix.normedAddCommGroup : NormedAddCommGroup Matrix2).toUniformSpace.toTopologicalSpace)
        ((WithLp.instProdNormedAddCommGroup (2 : ℝ≥0∞) ℝ ℂ).toUniformSpace.toTopologicalSpace)
    letI : ChartedSpace Matrix2 Matrix2 := @chartedSpaceSelf Matrix2
      ((Matrix.normedAddCommGroup : NormedAddCommGroup Matrix2).toUniformSpace.toTopologicalSpace)
    letI : ChartedSpace NativeWL1HSU2 NativeWL1HSU2 := @chartedSpaceSelf NativeWL1HSU2
      ((WithLp.instProdNormedAddCommGroup (2 : ℝ≥0∞) ℝ ℂ).toUniformSpace.toTopologicalSpace)
    letI : ChartedSpace (ModelProd Matrix2 NativeWL1HSU2) (Matrix2 × NativeWL1HSU2) :=
      prodChartedSpace Matrix2 Matrix2 NativeWL1HSU2 NativeWL1HSU2
    ContMDiff (𝓘(ℝ, Matrix2).prod 𝓘(ℝ, NativeWL1HSU2)) 𝓘(ℝ, Matrix2) ∞ f
  have htransport (f : (Matrix2 × NativeWL1HSU2) → Matrix2) (hf : Pnorm f) :
      Pmixed f :=
    Eq.mp (show Pnorm f = Pmixed f from rfl) hf
  have hleftNorm : Pnorm (fun z : Matrix2 × NativeWL1HSU2 => z.1 * toMatrix z.2) := by
    letI : TopologicalSpace Matrix2 :=
      (Matrix.normedAddCommGroup : NormedAddCommGroup Matrix2).toUniformSpace.toTopologicalSpace
    letI : TopologicalSpace NativeWL1HSU2 :=
      (WithLp.instProdNormedAddCommGroup (2 : ℝ≥0∞) ℝ ℂ).toUniformSpace.toTopologicalSpace
    letI : TopologicalSpace (Matrix2 × NativeWL1HSU2) :=
      @instTopologicalSpaceProd Matrix2 NativeWL1HSU2
        ((Matrix.normedAddCommGroup : NormedAddCommGroup Matrix2).toUniformSpace.toTopologicalSpace)
        ((WithLp.instProdNormedAddCommGroup (2 : ℝ≥0∞) ℝ ℂ).toUniformSpace.toTopologicalSpace)
    letI : ChartedSpace Matrix2 Matrix2 := @chartedSpaceSelf Matrix2
      ((Matrix.normedAddCommGroup : NormedAddCommGroup Matrix2).toUniformSpace.toTopologicalSpace)
    letI : ChartedSpace NativeWL1HSU2 NativeWL1HSU2 := @chartedSpaceSelf NativeWL1HSU2
      ((WithLp.instProdNormedAddCommGroup (2 : ℝ≥0∞) ℝ ℂ).toUniformSpace.toTopologicalSpace)
    letI : ChartedSpace (ModelProd Matrix2 NativeWL1HSU2) (Matrix2 × NativeWL1HSU2) :=
      prodChartedSpace Matrix2 Matrix2 NativeWL1HSU2 NativeWL1HSU2
    change ContMDiff (𝓘(ℝ, Matrix2).prod 𝓘(ℝ, NativeWL1HSU2))
      𝓘(ℝ, Matrix2) ∞ (fun z : Matrix2 × NativeWL1HSU2 => z.1 * toMatrix z.2)
    have hraw :=
      ((kphiNativeMatrixMul.contMDiff (n := (↑(⊤ : ℕ∞) : ℕ∞ω))).comp
        contMDiff_fst).clm_apply (toMatrix.contMDiff.comp contMDiff_snd)
    have hfun :
        (fun z : Matrix2 × NativeWL1HSU2 => kphiNativeMatrixMul z.1 (toMatrix z.2)) =
        (fun z : Matrix2 × NativeWL1HSU2 => z.1 * toMatrix z.2) := by
      funext z
      rfl
    refine Eq.mp ?_ hraw
    rfl
  have hleft : ContMDiff (𝓘(ℝ, Matrix2).prod 𝓘(ℝ, NativeWL1HSU2))
      𝓘(ℝ, Matrix2) ∞ (fun z : Matrix2 × NativeWL1HSU2 => z.1 * toMatrix z.2) :=
    htransport _ hleftNorm
  have hwholeNorm : Pnorm
      (fun z : Matrix2 × NativeWL1HSU2 => z.1 * toMatrix z.2 * Matrix.conjTranspose z.1) := by
    letI : TopologicalSpace Matrix2 :=
      (Matrix.normedAddCommGroup : NormedAddCommGroup Matrix2).toUniformSpace.toTopologicalSpace
    letI : TopologicalSpace NativeWL1HSU2 :=
      (WithLp.instProdNormedAddCommGroup (2 : ℝ≥0∞) ℝ ℂ).toUniformSpace.toTopologicalSpace
    letI : TopologicalSpace (Matrix2 × NativeWL1HSU2) :=
      @instTopologicalSpaceProd Matrix2 NativeWL1HSU2
        ((Matrix.normedAddCommGroup : NormedAddCommGroup Matrix2).toUniformSpace.toTopologicalSpace)
        ((WithLp.instProdNormedAddCommGroup (2 : ℝ≥0∞) ℝ ℂ).toUniformSpace.toTopologicalSpace)
    letI : ChartedSpace Matrix2 Matrix2 := @chartedSpaceSelf Matrix2
      ((Matrix.normedAddCommGroup : NormedAddCommGroup Matrix2).toUniformSpace.toTopologicalSpace)
    letI : ChartedSpace NativeWL1HSU2 NativeWL1HSU2 := @chartedSpaceSelf NativeWL1HSU2
      ((WithLp.instProdNormedAddCommGroup (2 : ℝ≥0∞) ℝ ℂ).toUniformSpace.toTopologicalSpace)
    letI : ChartedSpace (ModelProd Matrix2 NativeWL1HSU2) (Matrix2 × NativeWL1HSU2) :=
      prodChartedSpace Matrix2 Matrix2 NativeWL1HSU2 NativeWL1HSU2
    change ContMDiff (𝓘(ℝ, Matrix2).prod 𝓘(ℝ, NativeWL1HSU2)) 𝓘(ℝ, Matrix2) ∞
      (fun z : Matrix2 × NativeWL1HSU2 => z.1 * toMatrix z.2 * Matrix.conjTranspose z.1)
    have hleftCanonical : ContMDiff (𝓘(ℝ, Matrix2).prod 𝓘(ℝ, NativeWL1HSU2))
        𝓘(ℝ, Matrix2) ∞ (fun z : Matrix2 × NativeWL1HSU2 => z.1 * toMatrix z.2) := hleftNorm
    have hraw :=
      ((kphiNativeMatrixMul.contMDiff (n := (↑(⊤ : ℕ∞) : ℕ∞ω))).comp
        hleftCanonical).clm_apply
          (kphiNativeMatrixConjTranspose.contMDiff.comp contMDiff_fst)
    have hfun :
        (fun z : Matrix2 × NativeWL1HSU2 =>
          kphiNativeMatrixMul (z.1 * toMatrix z.2) (kphiNativeMatrixConjTranspose z.1)) =
        (fun z : Matrix2 × NativeWL1HSU2 =>
          z.1 * toMatrix z.2 * Matrix.conjTranspose z.1) := by
      funext z
      rfl
    refine Eq.mp ?_ hraw
    rfl
  have hwhole : ContMDiff (𝓘(ℝ, Matrix2).prod 𝓘(ℝ, NativeWL1HSU2))
      𝓘(ℝ, Matrix2) ∞
      (fun z : Matrix2 × NativeWL1HSU2 => z.1 * toMatrix z.2 * Matrix.conjTranspose z.1) :=
    htransport _ hwholeNorm
  exact kphiNativeMatrixDecoder.contMDiff.comp hwhole

private theorem kphiNativeDecodedInverseConjugation_contMDiff :
    letI : NormedAddCommGroup Matrix2 := Matrix.normedAddCommGroup
    letI : NormedSpace ℝ Matrix2 := Matrix.normedSpace (R := ℝ)
    letI kphiMatrixMixedChart :
        @ChartedSpace Matrix2
          ((Matrix.normedAddCommGroup : NormedAddCommGroup Matrix2).toUniformSpace.toTopologicalSpace)
          Matrix2
          (@instTopologicalSpaceMatrix (Fin 2) (Fin 2) ℂ (inferInstance : TopologicalSpace ℂ)) := by
      have hTopology :
          ((Matrix.normedAddCommGroup : NormedAddCommGroup Matrix2).toUniformSpace.toTopologicalSpace) =
          (@instTopologicalSpaceMatrix (Fin 2) (Fin 2) ℂ (inferInstance : TopologicalSpace ℂ)) := by rfl
      rw [hTopology]
      exact @chartedSpaceSelf Matrix2
        (@instTopologicalSpaceMatrix (Fin 2) (Fin 2) ℂ (inferInstance : TopologicalSpace ℂ))
    letI kphiHilbertMixedChart :
        @ChartedSpace NativeWL1HSU2
          ((WithLp.instProdNormedAddCommGroup (2 : ℝ≥0∞) ℝ ℂ).toUniformSpace.toTopologicalSpace)
          NativeWL1HSU2
          (WithLp.instProdTopologicalSpace (2 : ℝ≥0∞) ℝ ℂ) := by
      have hTopology :
          ((WithLp.instProdNormedAddCommGroup (2 : ℝ≥0∞) ℝ ℂ).toUniformSpace.toTopologicalSpace) =
          (WithLp.instProdTopologicalSpace (2 : ℝ≥0∞) ℝ ℂ) := by rfl
      rw [hTopology]
      exact @chartedSpaceSelf NativeWL1HSU2
        (WithLp.instProdTopologicalSpace (2 : ℝ≥0∞) ℝ ℂ)
    letI kphiProductMixedChart :
        @ChartedSpace (ModelProd Matrix2 NativeWL1HSU2)
          (@instTopologicalSpaceModelProd Matrix2
            ((Matrix.normedAddCommGroup : NormedAddCommGroup Matrix2).toUniformSpace.toTopologicalSpace)
            NativeWL1HSU2
            ((WithLp.instProdNormedAddCommGroup (2 : ℝ≥0∞) ℝ ℂ).toUniformSpace.toTopologicalSpace))
          (Matrix2 × NativeWL1HSU2)
          (@instTopologicalSpaceProd Matrix2 NativeWL1HSU2
            (@instTopologicalSpaceMatrix (Fin 2) (Fin 2) ℂ (inferInstance : TopologicalSpace ℂ))
            (WithLp.instProdTopologicalSpace (2 : ℝ≥0∞) ℝ ℂ)) :=
      @prodChartedSpace Matrix2
        ((Matrix.normedAddCommGroup : NormedAddCommGroup Matrix2).toUniformSpace.toTopologicalSpace)
        Matrix2
        (@instTopologicalSpaceMatrix (Fin 2) (Fin 2) ℂ (inferInstance : TopologicalSpace ℂ))
        kphiMatrixMixedChart
        NativeWL1HSU2
        ((WithLp.instProdNormedAddCommGroup (2 : ℝ≥0∞) ℝ ℂ).toUniformSpace.toTopologicalSpace)
        NativeWL1HSU2
        (WithLp.instProdTopologicalSpace (2 : ℝ≥0∞) ℝ ℂ)
        kphiHilbertMixedChart
    ContMDiff (𝓘(ℝ, Matrix2).prod 𝓘(ℝ, NativeWL1HSU2))
      𝓘(ℝ, NativeWL1HSU2) (↑(⊤ : ℕ∞) : ℕ∞ω) kphiNativeDecodedInverseConjugation := by
  letI : NormedAddCommGroup Matrix2 := Matrix.normedAddCommGroup
  letI : NormedSpace ℝ Matrix2 := Matrix.normedSpace (R := ℝ)
  letI kphiMatrixMixedChart :
      @ChartedSpace Matrix2
        ((Matrix.normedAddCommGroup : NormedAddCommGroup Matrix2).toUniformSpace.toTopologicalSpace)
        Matrix2
        (@instTopologicalSpaceMatrix (Fin 2) (Fin 2) ℂ (inferInstance : TopologicalSpace ℂ)) := by
    have hTopology :
        ((Matrix.normedAddCommGroup : NormedAddCommGroup Matrix2).toUniformSpace.toTopologicalSpace) =
        (@instTopologicalSpaceMatrix (Fin 2) (Fin 2) ℂ (inferInstance : TopologicalSpace ℂ)) := by rfl
    rw [hTopology]
    exact @chartedSpaceSelf Matrix2
      (@instTopologicalSpaceMatrix (Fin 2) (Fin 2) ℂ (inferInstance : TopologicalSpace ℂ))
  letI kphiHilbertMixedChart :
      @ChartedSpace NativeWL1HSU2
        ((WithLp.instProdNormedAddCommGroup (2 : ℝ≥0∞) ℝ ℂ).toUniformSpace.toTopologicalSpace)
        NativeWL1HSU2
        (WithLp.instProdTopologicalSpace (2 : ℝ≥0∞) ℝ ℂ) := by
    have hTopology :
        ((WithLp.instProdNormedAddCommGroup (2 : ℝ≥0∞) ℝ ℂ).toUniformSpace.toTopologicalSpace) =
        (WithLp.instProdTopologicalSpace (2 : ℝ≥0∞) ℝ ℂ) := by rfl
    rw [hTopology]
    exact @chartedSpaceSelf NativeWL1HSU2
      (WithLp.instProdTopologicalSpace (2 : ℝ≥0∞) ℝ ℂ)
  letI kphiProductMixedChart :
      @ChartedSpace (ModelProd Matrix2 NativeWL1HSU2)
        (@instTopologicalSpaceModelProd Matrix2
          ((Matrix.normedAddCommGroup : NormedAddCommGroup Matrix2).toUniformSpace.toTopologicalSpace)
          NativeWL1HSU2
          ((WithLp.instProdNormedAddCommGroup (2 : ℝ≥0∞) ℝ ℂ).toUniformSpace.toTopologicalSpace))
        (Matrix2 × NativeWL1HSU2)
        (@instTopologicalSpaceProd Matrix2 NativeWL1HSU2
          (@instTopologicalSpaceMatrix (Fin 2) (Fin 2) ℂ (inferInstance : TopologicalSpace ℂ))
          (WithLp.instProdTopologicalSpace (2 : ℝ≥0∞) ℝ ℂ)) :=
    @prodChartedSpace Matrix2
      ((Matrix.normedAddCommGroup : NormedAddCommGroup Matrix2).toUniformSpace.toTopologicalSpace)
      Matrix2
      (@instTopologicalSpaceMatrix (Fin 2) (Fin 2) ℂ (inferInstance : TopologicalSpace ℂ))
      kphiMatrixMixedChart
      NativeWL1HSU2
      ((WithLp.instProdNormedAddCommGroup (2 : ℝ≥0∞) ℝ ℂ).toUniformSpace.toTopologicalSpace)
      NativeWL1HSU2
      (WithLp.instProdTopologicalSpace (2 : ℝ≥0∞) ℝ ℂ)
      kphiHilbertMixedChart
  let Pmixed : ((Matrix2 × NativeWL1HSU2) → Matrix2) → Prop := fun f =>
    ContMDiff (𝓘(ℝ, Matrix2).prod 𝓘(ℝ, NativeWL1HSU2)) 𝓘(ℝ, Matrix2) ∞ f
  let Pnorm : ((Matrix2 × NativeWL1HSU2) → Matrix2) → Prop := fun f =>
    letI : TopologicalSpace Matrix2 :=
      (Matrix.normedAddCommGroup : NormedAddCommGroup Matrix2).toUniformSpace.toTopologicalSpace
    letI : TopologicalSpace NativeWL1HSU2 :=
      (WithLp.instProdNormedAddCommGroup (2 : ℝ≥0∞) ℝ ℂ).toUniformSpace.toTopologicalSpace
    letI : TopologicalSpace (Matrix2 × NativeWL1HSU2) :=
      @instTopologicalSpaceProd Matrix2 NativeWL1HSU2
        ((Matrix.normedAddCommGroup : NormedAddCommGroup Matrix2).toUniformSpace.toTopologicalSpace)
        ((WithLp.instProdNormedAddCommGroup (2 : ℝ≥0∞) ℝ ℂ).toUniformSpace.toTopologicalSpace)
    letI : ChartedSpace Matrix2 Matrix2 := @chartedSpaceSelf Matrix2
      ((Matrix.normedAddCommGroup : NormedAddCommGroup Matrix2).toUniformSpace.toTopologicalSpace)
    letI : ChartedSpace NativeWL1HSU2 NativeWL1HSU2 := @chartedSpaceSelf NativeWL1HSU2
      ((WithLp.instProdNormedAddCommGroup (2 : ℝ≥0∞) ℝ ℂ).toUniformSpace.toTopologicalSpace)
    letI : ChartedSpace (ModelProd Matrix2 NativeWL1HSU2) (Matrix2 × NativeWL1HSU2) :=
      prodChartedSpace Matrix2 Matrix2 NativeWL1HSU2 NativeWL1HSU2
    ContMDiff (𝓘(ℝ, Matrix2).prod 𝓘(ℝ, NativeWL1HSU2)) 𝓘(ℝ, Matrix2) ∞ f
  have htransport (f : (Matrix2 × NativeWL1HSU2) → Matrix2) (hf : Pnorm f) :
      Pmixed f :=
    Eq.mp (show Pnorm f = Pmixed f from rfl) hf
  have hleftNorm : Pnorm
      (fun z : Matrix2 × NativeWL1HSU2 => Matrix.conjTranspose z.1 * toMatrix z.2) := by
    letI : TopologicalSpace Matrix2 :=
      (Matrix.normedAddCommGroup : NormedAddCommGroup Matrix2).toUniformSpace.toTopologicalSpace
    letI : TopologicalSpace NativeWL1HSU2 :=
      (WithLp.instProdNormedAddCommGroup (2 : ℝ≥0∞) ℝ ℂ).toUniformSpace.toTopologicalSpace
    letI : TopologicalSpace (Matrix2 × NativeWL1HSU2) :=
      @instTopologicalSpaceProd Matrix2 NativeWL1HSU2
        ((Matrix.normedAddCommGroup : NormedAddCommGroup Matrix2).toUniformSpace.toTopologicalSpace)
        ((WithLp.instProdNormedAddCommGroup (2 : ℝ≥0∞) ℝ ℂ).toUniformSpace.toTopologicalSpace)
    letI : ChartedSpace Matrix2 Matrix2 := @chartedSpaceSelf Matrix2
      ((Matrix.normedAddCommGroup : NormedAddCommGroup Matrix2).toUniformSpace.toTopologicalSpace)
    letI : ChartedSpace NativeWL1HSU2 NativeWL1HSU2 := @chartedSpaceSelf NativeWL1HSU2
      ((WithLp.instProdNormedAddCommGroup (2 : ℝ≥0∞) ℝ ℂ).toUniformSpace.toTopologicalSpace)
    letI : ChartedSpace (ModelProd Matrix2 NativeWL1HSU2) (Matrix2 × NativeWL1HSU2) :=
      prodChartedSpace Matrix2 Matrix2 NativeWL1HSU2 NativeWL1HSU2
    change ContMDiff (𝓘(ℝ, Matrix2).prod 𝓘(ℝ, NativeWL1HSU2)) 𝓘(ℝ, Matrix2) ∞
      (fun z : Matrix2 × NativeWL1HSU2 => Matrix.conjTranspose z.1 * toMatrix z.2)
    have hraw :=
      ((kphiNativeMatrixMul.contMDiff (n := (↑(⊤ : ℕ∞) : ℕ∞ω))).comp
        (kphiNativeMatrixConjTranspose.contMDiff.comp contMDiff_fst)).clm_apply
          (toMatrix.contMDiff.comp contMDiff_snd)
    have hfun :
        (fun z : Matrix2 × NativeWL1HSU2 =>
          kphiNativeMatrixMul (kphiNativeMatrixConjTranspose z.1) (toMatrix z.2)) =
        (fun z : Matrix2 × NativeWL1HSU2 => Matrix.conjTranspose z.1 * toMatrix z.2) := by
      funext z
      rfl
    refine Eq.mp ?_ hraw
    rfl
  have hleft : ContMDiff (𝓘(ℝ, Matrix2).prod 𝓘(ℝ, NativeWL1HSU2))
      𝓘(ℝ, Matrix2) ∞
      (fun z : Matrix2 × NativeWL1HSU2 => Matrix.conjTranspose z.1 * toMatrix z.2) :=
    htransport _ hleftNorm
  have hwholeNorm : Pnorm
      (fun z : Matrix2 × NativeWL1HSU2 => Matrix.conjTranspose z.1 * toMatrix z.2 * z.1) := by
    letI : TopologicalSpace Matrix2 :=
      (Matrix.normedAddCommGroup : NormedAddCommGroup Matrix2).toUniformSpace.toTopologicalSpace
    letI : TopologicalSpace NativeWL1HSU2 :=
      (WithLp.instProdNormedAddCommGroup (2 : ℝ≥0∞) ℝ ℂ).toUniformSpace.toTopologicalSpace
    letI : TopologicalSpace (Matrix2 × NativeWL1HSU2) :=
      @instTopologicalSpaceProd Matrix2 NativeWL1HSU2
        ((Matrix.normedAddCommGroup : NormedAddCommGroup Matrix2).toUniformSpace.toTopologicalSpace)
        ((WithLp.instProdNormedAddCommGroup (2 : ℝ≥0∞) ℝ ℂ).toUniformSpace.toTopologicalSpace)
    letI : ChartedSpace Matrix2 Matrix2 := @chartedSpaceSelf Matrix2
      ((Matrix.normedAddCommGroup : NormedAddCommGroup Matrix2).toUniformSpace.toTopologicalSpace)
    letI : ChartedSpace NativeWL1HSU2 NativeWL1HSU2 := @chartedSpaceSelf NativeWL1HSU2
      ((WithLp.instProdNormedAddCommGroup (2 : ℝ≥0∞) ℝ ℂ).toUniformSpace.toTopologicalSpace)
    letI : ChartedSpace (ModelProd Matrix2 NativeWL1HSU2) (Matrix2 × NativeWL1HSU2) :=
      prodChartedSpace Matrix2 Matrix2 NativeWL1HSU2 NativeWL1HSU2
    change ContMDiff (𝓘(ℝ, Matrix2).prod 𝓘(ℝ, NativeWL1HSU2)) 𝓘(ℝ, Matrix2) ∞
      (fun z : Matrix2 × NativeWL1HSU2 => Matrix.conjTranspose z.1 * toMatrix z.2 * z.1)
    have hleftCanonical : ContMDiff (𝓘(ℝ, Matrix2).prod 𝓘(ℝ, NativeWL1HSU2))
        𝓘(ℝ, Matrix2) ∞
        (fun z : Matrix2 × NativeWL1HSU2 => Matrix.conjTranspose z.1 * toMatrix z.2) := hleftNorm
    have hraw :=
      ((kphiNativeMatrixMul.contMDiff (n := (↑(⊤ : ℕ∞) : ℕ∞ω))).comp
        hleftCanonical).clm_apply contMDiff_fst
    have hfun :
        (fun z : Matrix2 × NativeWL1HSU2 =>
          kphiNativeMatrixMul (Matrix.conjTranspose z.1 * toMatrix z.2) z.1) =
        (fun z : Matrix2 × NativeWL1HSU2 => Matrix.conjTranspose z.1 * toMatrix z.2 * z.1) := by
      funext z
      rfl
    refine Eq.mp ?_ hraw
    rfl
  have hwhole : ContMDiff (𝓘(ℝ, Matrix2).prod 𝓘(ℝ, NativeWL1HSU2))
      𝓘(ℝ, Matrix2) ∞
      (fun z : Matrix2 × NativeWL1HSU2 => Matrix.conjTranspose z.1 * toMatrix z.2 * z.1) :=
    htransport _ hwholeNorm
  exact kphiNativeMatrixDecoder.contMDiff.comp hwhole

private theorem kphiNativeGaugeAction_local_contMDiffAt
    (K : Representative) (A : TangentMatrixForm (𝓡 3) (M := Complement K))
    (hA : ∀ p w, A p w ∈ su2) (hreg : kphiNativeCanonicalRegularity K A)
    (hflat : ∀ p, complementCurvature K A p = 0) (b p0 p : Complement K)
    (hp : p ∈ (complementSimplyConnectedOpenCover K).baseSet (kphiNativePatchIndex K p0))
    (v : NativeWL1HSU2) :
    ContMDiffAt ((𝓡 3).prod 𝓘(ℝ, NativeWL1HSU2)) 𝓘(ℝ, NativeWL1HSU2)
      (↑(⊤ : ℕ∞) : ℕ∞ω)
      (fun z : Complement K × NativeWL1HSU2 =>
        kphiNativeGaugeAction (kphiNativeLocalGaugeMatrix K A hA hreg hflat b p0 z.1) z.2)
      (p, v) := by
  have hfun :
      (fun z : Complement K × NativeWL1HSU2 =>
        kphiNativeGaugeAction (kphiNativeLocalGaugeMatrix K A hA hreg hflat b p0 z.1) z.2) =
      kphiNativeDecodedConjugation ∘
        (fun z : Complement K × NativeWL1HSU2 =>
          (kphiNativeLocalGaugeMatrix K A hA hreg hflat b p0 z.1, z.2)) := by
    funext z
    exact kphiNativeGaugeAction_eq_decode
      (kphiNativeLocalGaugeMatrix K A hA hreg hflat b p0 z.1)
      (kphiNativeLocalGaugeMatrix_unitary K A hA hreg hflat b p0 z.1).1
      (kphiNativeLocalGaugeMatrix_unitary K A hA hreg hflat b p0 z.1).2 z.2
  rw [hfun]
  letI : NormedAddCommGroup Matrix2 := Matrix.normedAddCommGroup
  letI : NormedSpace ℝ Matrix2 := Matrix.normedSpace (R := ℝ)
  letI kphiMatrixMixedChart :
      @ChartedSpace Matrix2
        ((Matrix.normedAddCommGroup : NormedAddCommGroup Matrix2).toUniformSpace.toTopologicalSpace)
        Matrix2
        (@instTopologicalSpaceMatrix (Fin 2) (Fin 2) ℂ (inferInstance : TopologicalSpace ℂ)) := by
    have hTopology :
        ((Matrix.normedAddCommGroup : NormedAddCommGroup Matrix2).toUniformSpace.toTopologicalSpace) =
        (@instTopologicalSpaceMatrix (Fin 2) (Fin 2) ℂ (inferInstance : TopologicalSpace ℂ)) := by rfl
    rw [hTopology]
    exact @chartedSpaceSelf Matrix2
      (@instTopologicalSpaceMatrix (Fin 2) (Fin 2) ℂ (inferInstance : TopologicalSpace ℂ))
  letI kphiHilbertMixedChart :
      @ChartedSpace NativeWL1HSU2
        ((WithLp.instProdNormedAddCommGroup (2 : ℝ≥0∞) ℝ ℂ).toUniformSpace.toTopologicalSpace)
        NativeWL1HSU2
        (WithLp.instProdTopologicalSpace (2 : ℝ≥0∞) ℝ ℂ) := by
    have hTopology :
        ((WithLp.instProdNormedAddCommGroup (2 : ℝ≥0∞) ℝ ℂ).toUniformSpace.toTopologicalSpace) =
        (WithLp.instProdTopologicalSpace (2 : ℝ≥0∞) ℝ ℂ) := by rfl
    rw [hTopology]
    exact @chartedSpaceSelf NativeWL1HSU2
      (WithLp.instProdTopologicalSpace (2 : ℝ≥0∞) ℝ ℂ)
  letI kphiProductMixedChart :
      @ChartedSpace (ModelProd Matrix2 NativeWL1HSU2)
        (@instTopologicalSpaceModelProd Matrix2
          ((Matrix.normedAddCommGroup : NormedAddCommGroup Matrix2).toUniformSpace.toTopologicalSpace)
          NativeWL1HSU2
          ((WithLp.instProdNormedAddCommGroup (2 : ℝ≥0∞) ℝ ℂ).toUniformSpace.toTopologicalSpace))
        (Matrix2 × NativeWL1HSU2)
        (@instTopologicalSpaceProd Matrix2 NativeWL1HSU2
          (@instTopologicalSpaceMatrix (Fin 2) (Fin 2) ℂ (inferInstance : TopologicalSpace ℂ))
          (WithLp.instProdTopologicalSpace (2 : ℝ≥0∞) ℝ ℂ)) :=
    @prodChartedSpace Matrix2
      ((Matrix.normedAddCommGroup : NormedAddCommGroup Matrix2).toUniformSpace.toTopologicalSpace)
      Matrix2
      (@instTopologicalSpaceMatrix (Fin 2) (Fin 2) ℂ (inferInstance : TopologicalSpace ℂ))
      kphiMatrixMixedChart
      NativeWL1HSU2
      ((WithLp.instProdNormedAddCommGroup (2 : ℝ≥0∞) ℝ ℂ).toUniformSpace.toTopologicalSpace)
      NativeWL1HSU2
      (WithLp.instProdTopologicalSpace (2 : ℝ≥0∞) ℝ ℂ)
      kphiHilbertMixedChart
  exact kphiNativeDecodedConjugation_contMDiff.contMDiffAt.comp_of_eq
    (((kphiNativeLocalGaugeMatrix_contMDiffAt K A hA hreg hflat b p0 p hp).comp_of_eq
      contMDiffAt_fst rfl).prodMk contMDiffAt_snd) rfl

private theorem kphiNativeGaugeAction_symm_local_contMDiffAt
    (K : Representative) (A : TangentMatrixForm (𝓡 3) (M := Complement K))
    (hA : ∀ p w, A p w ∈ su2) (hreg : kphiNativeCanonicalRegularity K A)
    (hflat : ∀ p, complementCurvature K A p = 0) (b p0 p : Complement K)
    (hp : p ∈ (complementSimplyConnectedOpenCover K).baseSet (kphiNativePatchIndex K p0))
    (v : NativeWL1HSU2) :
    ContMDiffAt ((𝓡 3).prod 𝓘(ℝ, NativeWL1HSU2)) 𝓘(ℝ, NativeWL1HSU2)
      (↑(⊤ : ℕ∞) : ℕ∞ω)
      (fun z : Complement K × NativeWL1HSU2 =>
        (kphiNativeGaugeAction (kphiNativeLocalGaugeMatrix K A hA hreg hflat b p0 z.1)).symm z.2)
      (p, v) := by
  have hfun :
      (fun z : Complement K × NativeWL1HSU2 =>
        (kphiNativeGaugeAction (kphiNativeLocalGaugeMatrix K A hA hreg hflat b p0 z.1)).symm z.2) =
      kphiNativeDecodedInverseConjugation ∘
        (fun z : Complement K × NativeWL1HSU2 =>
          (kphiNativeLocalGaugeMatrix K A hA hreg hflat b p0 z.1, z.2)) := by
    funext z
    exact kphiNativeGaugeAction_symm_eq_decode
      (kphiNativeLocalGaugeMatrix K A hA hreg hflat b p0 z.1)
      (kphiNativeLocalGaugeMatrix_unitary K A hA hreg hflat b p0 z.1).1
      (kphiNativeLocalGaugeMatrix_unitary K A hA hreg hflat b p0 z.1).2 z.2
  rw [hfun]
  letI : NormedAddCommGroup Matrix2 := Matrix.normedAddCommGroup
  letI : NormedSpace ℝ Matrix2 := Matrix.normedSpace (R := ℝ)
  letI kphiMatrixMixedChart :
      @ChartedSpace Matrix2
        ((Matrix.normedAddCommGroup : NormedAddCommGroup Matrix2).toUniformSpace.toTopologicalSpace)
        Matrix2
        (@instTopologicalSpaceMatrix (Fin 2) (Fin 2) ℂ (inferInstance : TopologicalSpace ℂ)) := by
    have hTopology :
        ((Matrix.normedAddCommGroup : NormedAddCommGroup Matrix2).toUniformSpace.toTopologicalSpace) =
        (@instTopologicalSpaceMatrix (Fin 2) (Fin 2) ℂ (inferInstance : TopologicalSpace ℂ)) := by rfl
    rw [hTopology]
    exact @chartedSpaceSelf Matrix2
      (@instTopologicalSpaceMatrix (Fin 2) (Fin 2) ℂ (inferInstance : TopologicalSpace ℂ))
  letI kphiHilbertMixedChart :
      @ChartedSpace NativeWL1HSU2
        ((WithLp.instProdNormedAddCommGroup (2 : ℝ≥0∞) ℝ ℂ).toUniformSpace.toTopologicalSpace)
        NativeWL1HSU2
        (WithLp.instProdTopologicalSpace (2 : ℝ≥0∞) ℝ ℂ) := by
    have hTopology :
        ((WithLp.instProdNormedAddCommGroup (2 : ℝ≥0∞) ℝ ℂ).toUniformSpace.toTopologicalSpace) =
        (WithLp.instProdTopologicalSpace (2 : ℝ≥0∞) ℝ ℂ) := by rfl
    rw [hTopology]
    exact @chartedSpaceSelf NativeWL1HSU2
      (WithLp.instProdTopologicalSpace (2 : ℝ≥0∞) ℝ ℂ)
  letI kphiProductMixedChart :
      @ChartedSpace (ModelProd Matrix2 NativeWL1HSU2)
        (@instTopologicalSpaceModelProd Matrix2
          ((Matrix.normedAddCommGroup : NormedAddCommGroup Matrix2).toUniformSpace.toTopologicalSpace)
          NativeWL1HSU2
          ((WithLp.instProdNormedAddCommGroup (2 : ℝ≥0∞) ℝ ℂ).toUniformSpace.toTopologicalSpace))
        (Matrix2 × NativeWL1HSU2)
        (@instTopologicalSpaceProd Matrix2 NativeWL1HSU2
          (@instTopologicalSpaceMatrix (Fin 2) (Fin 2) ℂ (inferInstance : TopologicalSpace ℂ))
          (WithLp.instProdTopologicalSpace (2 : ℝ≥0∞) ℝ ℂ)) :=
    @prodChartedSpace Matrix2
      ((Matrix.normedAddCommGroup : NormedAddCommGroup Matrix2).toUniformSpace.toTopologicalSpace)
      Matrix2
      (@instTopologicalSpaceMatrix (Fin 2) (Fin 2) ℂ (inferInstance : TopologicalSpace ℂ))
      kphiMatrixMixedChart
      NativeWL1HSU2
      ((WithLp.instProdNormedAddCommGroup (2 : ℝ≥0∞) ℝ ℂ).toUniformSpace.toTopologicalSpace)
      NativeWL1HSU2
      (WithLp.instProdTopologicalSpace (2 : ℝ≥0∞) ℝ ℂ)
      kphiHilbertMixedChart
  exact kphiNativeDecodedInverseConjugation_contMDiff.contMDiffAt.comp_of_eq
    (((kphiNativeLocalGaugeMatrix_contMDiffAt K A hA hreg hflat b p0 p hp).comp_of_eq
      contMDiffAt_fst rfl).prodMk contMDiffAt_snd) rfl

private theorem kphiNativeLocalGaugeVector_contMDiffAt
    (K : Representative) (A : TangentMatrixForm (𝓡 3) (M := Complement K))
    (hA : ∀ p w, A p w ∈ su2) (hreg : kphiNativeCanonicalRegularity K A)
    (hflat : ∀ p, complementCurvature K A p = 0) (b p0 p : Complement K)
    (hp : p ∈ (complementSimplyConnectedOpenCover K).baseSet (kphiNativePatchIndex K p0))
    (v : NativeWL1HSU2) :
    ContMDiffAt (𝓡 3) 𝓘(ℝ, NativeWL1HSU2) (↑(⊤ : ℕ∞) : ℕ∞ω)
      (fun q : Complement K =>
        kphiNativeGaugeAction (kphiNativeLocalGaugeMatrix K A hA hreg hflat b p0 q) v) p := by
  letI : NormedAddCommGroup Matrix2 := Matrix.normedAddCommGroup
  letI : NormedSpace ℝ Matrix2 := Matrix.normedSpace (R := ℝ)
  letI kphiMatrixMixedChart :
      @ChartedSpace Matrix2
        ((Matrix.normedAddCommGroup : NormedAddCommGroup Matrix2).toUniformSpace.toTopologicalSpace)
        Matrix2
        (@instTopologicalSpaceMatrix (Fin 2) (Fin 2) ℂ (inferInstance : TopologicalSpace ℂ)) := by
    have hTopology :
        ((Matrix.normedAddCommGroup : NormedAddCommGroup Matrix2).toUniformSpace.toTopologicalSpace) =
        (@instTopologicalSpaceMatrix (Fin 2) (Fin 2) ℂ (inferInstance : TopologicalSpace ℂ)) := by rfl
    rw [hTopology]
    exact @chartedSpaceSelf Matrix2
      (@instTopologicalSpaceMatrix (Fin 2) (Fin 2) ℂ (inferInstance : TopologicalSpace ℂ))
  letI kphiHilbertMixedChart :
      @ChartedSpace NativeWL1HSU2
        ((WithLp.instProdNormedAddCommGroup (2 : ℝ≥0∞) ℝ ℂ).toUniformSpace.toTopologicalSpace)
        NativeWL1HSU2
        (WithLp.instProdTopologicalSpace (2 : ℝ≥0∞) ℝ ℂ) := by
    have hTopology :
        ((WithLp.instProdNormedAddCommGroup (2 : ℝ≥0∞) ℝ ℂ).toUniformSpace.toTopologicalSpace) =
        (WithLp.instProdTopologicalSpace (2 : ℝ≥0∞) ℝ ℂ) := by rfl
    rw [hTopology]
    exact @chartedSpaceSelf NativeWL1HSU2
      (WithLp.instProdTopologicalSpace (2 : ℝ≥0∞) ℝ ℂ)
  letI kphiProductMixedChart :
      @ChartedSpace (ModelProd Matrix2 NativeWL1HSU2)
        (@instTopologicalSpaceModelProd Matrix2
          ((Matrix.normedAddCommGroup : NormedAddCommGroup Matrix2).toUniformSpace.toTopologicalSpace)
          NativeWL1HSU2
          ((WithLp.instProdNormedAddCommGroup (2 : ℝ≥0∞) ℝ ℂ).toUniformSpace.toTopologicalSpace))
        (Matrix2 × NativeWL1HSU2)
        (@instTopologicalSpaceProd Matrix2 NativeWL1HSU2
          (@instTopologicalSpaceMatrix (Fin 2) (Fin 2) ℂ (inferInstance : TopologicalSpace ℂ))
          (WithLp.instProdTopologicalSpace (2 : ℝ≥0∞) ℝ ℂ)) :=
    @prodChartedSpace Matrix2
      ((Matrix.normedAddCommGroup : NormedAddCommGroup Matrix2).toUniformSpace.toTopologicalSpace)
      Matrix2
      (@instTopologicalSpaceMatrix (Fin 2) (Fin 2) ℂ (inferInstance : TopologicalSpace ℂ))
      kphiMatrixMixedChart
      NativeWL1HSU2
      ((WithLp.instProdNormedAddCommGroup (2 : ℝ≥0∞) ℝ ℂ).toUniformSpace.toTopologicalSpace)
      NativeWL1HSU2
      (WithLp.instProdTopologicalSpace (2 : ℝ≥0∞) ℝ ℂ)
      kphiHilbertMixedChart
  have hfun :
      (fun q : Complement K =>
        kphiNativeGaugeAction (kphiNativeLocalGaugeMatrix K A hA hreg hflat b p0 q) v) =
      kphiNativeDecodedConjugation ∘
        (fun q : Complement K =>
          (kphiNativeLocalGaugeMatrix K A hA hreg hflat b p0 q, v)) := by
    funext q
    exact kphiNativeGaugeAction_eq_decode
      (kphiNativeLocalGaugeMatrix K A hA hreg hflat b p0 q)
      (kphiNativeLocalGaugeMatrix_unitary K A hA hreg hflat b p0 q).1
      (kphiNativeLocalGaugeMatrix_unitary K A hA hreg hflat b p0 q).2 v
  rw [hfun]
  have hlocal := kphiNativeLocalGaugeMatrix_contMDiffAt K A hA hreg hflat b p0 p hp
  have hv : ContMDiffAt (𝓡 3) 𝓘(ℝ, NativeWL1HSU2) (↑(⊤ : ℕ∞) : ℕ∞ω)
      (fun _ : Complement K => v) p := contMDiffAt_const
  have hpair : ContMDiffAt (𝓡 3)
      (𝓘(ℝ, Matrix2).prod 𝓘(ℝ, NativeWL1HSU2)) (↑(⊤ : ℕ∞) : ℕ∞ω)
      (fun q : Complement K =>
        (kphiNativeLocalGaugeMatrix K A hA hreg hflat b p0 q, v)) p := hlocal.prodMk hv
  exact kphiNativeDecodedConjugation_contMDiff.contMDiffAt.comp_of_eq hpair rfl

private def kphiNativeEpsilonCovector (i j : Fin 3) : NativeWL1R3 →L[ℝ] ℝ :=
  ∑ l : Fin 3, kphiNativeEpsilon3 i j l •
    innerSL ℝ ((EuclideanSpace.basisFun (𝕜 := ℝ) (ι := Fin 3)) l)

private theorem kphiNativeEpsilonCovector_basis (i j m : Fin 3) :
    kphiNativeEpsilonCovector i j
      ((EuclideanSpace.basisFun (𝕜 := ℝ) (ι := Fin 3)) m) = kphiNativeEpsilon3 i j m := by
  classical
  have hinner (l : Fin 3) :
      ⟪(EuclideanSpace.basisFun (𝕜 := ℝ) (ι := Fin 3)) l,
        (EuclideanSpace.basisFun (𝕜 := ℝ) (ι := Fin 3)) m⟫_ℝ =
        if l = m then (1 : ℝ) else 0 := by
    rw [EuclideanSpace.basisFun_inner]
    simp [EuclideanSpace.basisFun_apply, eq_comm]
  simp only [kphiNativeEpsilonCovector, ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.smul_apply, innerSL_apply_apply, smul_eq_mul]
  simp only [hinner]
  simp

private def kphiNativeBetaSeed (K : Representative) (z0 : Circle)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K))
    (hA : ∀ p w, A p w ∈ su2) (hreg : kphiNativeCanonicalRegularity K A)
    (hflat : ∀ p, complementCurvature K A p = 0) (b p0 : Complement K)
    (i j : Fin 3) (v : NativeWL1HSU2) (p : Complement K) : NativeOneForm K p :=
  ((kphiNativeEpsilonCovector i j).comp
    (mfderiv (𝓡 3) 𝓘(ℝ, NativeWL1R3) (kphiNativeCenteredCoordinates K z0 p0) p)).smulRight
      (kphiNativeGaugeAction (kphiNativeLocalGaugeMatrix K A hA hreg hflat b p0 p) v)

private theorem kphiNativeBetaSeed_coordinates
    (K : Representative) (z0 : Circle)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K))
    (hA : ∀ p w, A p w ∈ su2) (hreg : kphiNativeCanonicalRegularity K A)
    (hflat : ∀ p, complementCurvature K A p = 0) (b p0 : Complement K)
    (i j : Fin 3) (v : NativeWL1HSU2) (p q : Complement K) :
    ContinuousLinearMap.inCoordinates NativeWL1R3 (TangentSpace (𝓡 3))
        NativeWL1HSU2 (fun _ : Complement K => NativeWL1HSU2)
        p q p q (kphiNativeBetaSeed K z0 A hA hreg hflat b p0 i j v q) =
      ((kphiNativeEpsilonCovector i j).comp
        (inTangentCoordinates (𝓡 3) 𝓘(ℝ, NativeWL1R3) id
          (kphiNativeCenteredCoordinates K z0 p0)
          (mfderiv (𝓡 3) 𝓘(ℝ, NativeWL1R3) (kphiNativeCenteredCoordinates K z0 p0)) p q)).smulRight
        (kphiNativeGaugeAction (kphiNativeLocalGaugeMatrix K A hA hreg hflat b p0 q) v) := by
  ext w
  simp only [kphiNativeBetaSeed, inTangentCoordinates, ContinuousLinearMap.inCoordinates,
    Bundle.Trivial.fiberBundle_trivializationAt',
    Bundle.Trivial.continuousLinearMapAt_trivialization,
    TangentBundle.continuousLinearMapAt_model_space,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply]
  rfl

private theorem kphiNativeBetaSeed_contMDiffAt
    (K : Representative) (z0 : Circle)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K))
    (hA : ∀ p w, A p w ∈ su2) (hreg : kphiNativeCanonicalRegularity K A)
    (hflat : ∀ p, complementCurvature K A p = 0) (b p0 : Complement K)
    (i j : Fin 3) (v : NativeWL1HSU2) (p : Complement K)
    (hp : p ∈ (complementSimplyConnectedOpenCover K).baseSet (kphiNativePatchIndex K p0)) :
    ContMDiffAt (𝓡 3)
      ((𝓡 3).prod 𝓘(ℝ, NativeWL1R3 →L[ℝ] NativeWL1HSU2)) (↑(⊤ : ℕ∞) : ℕ∞ω)
      (fun q : Complement K =>
        (⟨q, kphiNativeBetaSeed K z0 A hA hreg hflat b p0 i j v q⟩ :
          Bundle.TotalSpace (NativeWL1R3 →L[ℝ] NativeWL1HSU2)
            (fun q : Complement K => NativeOneForm K q))) p := by
  apply (contMDiffAt_hom_bundle
    (fun q : Complement K =>
      (⟨q, kphiNativeBetaSeed K z0 A hA hreg hflat b p0 i j v q⟩ :
        Bundle.TotalSpace (NativeWL1R3 →L[ℝ] NativeWL1HSU2)
          (fun q : Complement K => NativeOneForm K q)))).mpr
  constructor
  · exact contMDiffAt_id
  · have hdf := ((kphiNativeCenteredCoordinates_contMDiff K z0 p0).contMDiffAt
      (x := p)).mfderiv_const (x₀ := p)
      (m := (↑(⊤ : ℕ∞) : ℕ∞ω)) (by simp)
    have hcov := (contMDiffAt_const.clm_comp hdf :
      ContMDiffAt (𝓡 3) 𝓘(ℝ, NativeWL1R3 →L[ℝ] ℝ) ∞
        (fun q : Complement K => (kphiNativeEpsilonCovector i j).comp
          (inTangentCoordinates (𝓡 3) 𝓘(ℝ, NativeWL1R3) id
            (kphiNativeCenteredCoordinates K z0 p0)
            (mfderiv (𝓡 3) 𝓘(ℝ, NativeWL1R3)
              (kphiNativeCenteredCoordinates K z0 p0)) p q)) p)
    have hq := kphiNativeLocalGaugeVector_contMDiffAt K A hA hreg hflat b p0 p hp v
    let c : Complement K → NativeWL1R3 →L[ℝ] ℝ := fun q =>
      (kphiNativeEpsilonCovector i j).comp
        (inTangentCoordinates (𝓡 3) 𝓘(ℝ, NativeWL1R3) id
          (kphiNativeCenteredCoordinates K z0 p0)
          (mfderiv (𝓡 3) 𝓘(ℝ, NativeWL1R3)
            (kphiNativeCenteredCoordinates K z0 p0)) p q)
    let Q : Complement K → NativeWL1HSU2 := fun q =>
      kphiNativeGaugeAction (kphiNativeLocalGaugeMatrix K A hA hreg hflat b p0 q) v
    have hpair : ContMDiffAt (𝓡 3)
        𝓘(ℝ, (NativeWL1R3 →L[ℝ] ℝ) × NativeWL1HSU2) (↑(⊤ : ℕ∞) : ℕ∞ω)
        (fun q : Complement K => (c q, Q q)) p := hcov.prodMk_space hq
    have hbil : ContDiffAt ℝ (↑(⊤ : ℕ∞) : ℕ∞ω)
        (fun z : (NativeWL1R3 →L[ℝ] ℝ) × NativeWL1HSU2 => z.1.smulRight z.2)
        (c p, Q p) := contDiffAt_fst.smulRight contDiffAt_snd
    have hrank : ContMDiffAt (𝓡 3) 𝓘(ℝ, NativeWL1R3 →L[ℝ] NativeWL1HSU2)
        (↑(⊤ : ℕ∞) : ℕ∞ω)
        (fun q : Complement K => (c q).smulRight (Q q)) p :=
      hbil.contMDiffAt.comp_of_eq hpair rfl
    have hfun :
        (fun q : Complement K => ContinuousLinearMap.inCoordinates NativeWL1R3 (TangentSpace (𝓡 3))
          NativeWL1HSU2 (fun _ : Complement K => NativeWL1HSU2) p q p q
          (kphiNativeBetaSeed K z0 A hA hreg hflat b p0 i j v q)) =
        (fun q : Complement K => (c q).smulRight (Q q)) := by
      funext q
      exact kphiNativeBetaSeed_coordinates K z0 A hA hreg hflat b p0 i j v p q
    rw [hfun]
    exact hrank

private theorem kphiNativePoint_memGaugePatch_of_coordinates_memPatch
    (K : Representative) (z0 : Circle) (p0 p : Complement K)
    (hp : kphiNativeCenteredCoordinates K z0 p0 p ∈ kphiNativeCenteredPatch K z0 p0) :
    p ∈ (complementSimplyConnectedOpenCover K).baseSet (kphiNativePatchIndex K p0) := by
  rcases hp with ⟨q, hq, hqp⟩
  have hqp' : q = p := by
    simpa only [kphiNativePsi_centeredCoordinates] using
      congrArg (kphiNativePsi K z0 p0) hqp
  simpa only [hqp'] using hq

private theorem kphiNativePullbackScalar_tsupport
    (K : Representative) (z0 : Circle) (p0 : Complement K)
    (b0 : ℝ) (φ : NativeWL1R3 → ℝ) :
    tsupport (fun p : Complement K => b0 * φ (kphiNativeCenteredCoordinates K z0 p0 p)) ⊆
      (kphiNativeCenteredCoordinates K z0 p0) ⁻¹' tsupport φ := by
  apply closure_minimal
  · intro p hp
    apply subset_closure
    intro hz
    exact hp (by simp [hz])
  · exact isClosed_closure.preimage
      (kphiNativeCenteredCoordinates_contMDiff K z0 p0).continuous

private def kphiNativeBetaFactory
    (K : Representative) (z0 : Circle)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K))
    (hA : ∀ p w, A p w ∈ su2) (hreg : kphiNativeCanonicalRegularity K A)
    (hflat : ∀ p, complementCurvature K A p = 0) (b p0 : Complement K)
    (R b0 : ℝ)
    (hpatch : Metric.closedBall (0 : NativeWL1R3) R ⊆ kphiNativeCenteredPatch K z0 p0)
    (i j : Fin 3) (φ : NativeWL1R3 → ℝ)
    (hφ : ContDiff ℝ (↑(⊤ : ℕ∞) : ℕ∞ω) φ)
    (hsupp : tsupport φ ⊆ Metric.ball (0 : NativeWL1R3) R)
    (v : NativeWL1HSU2) : ConeSmoothOneForm K NativeWL1HSU2 := by
  let U : Set (Complement K) :=
    (kphiNativeCenteredCoordinates K z0 p0) ⁻¹' Metric.ball (0 : NativeWL1R3) R
  let cutoff : Complement K → ℝ :=
    fun p => b0 * φ (kphiNativeCenteredCoordinates K z0 p0 p)
  have hU : IsOpen U := Metric.isOpen_ball.preimage
    (kphiNativeCenteredCoordinates_contMDiff K z0 p0).continuous
  have hcutoff : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) (↑(⊤ : ℕ∞) : ℕ∞ω) cutoff := by
    change ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) (↑(⊤ : ℕ∞) : ℕ∞ω)
      ((fun _ : Complement K => b0) * (φ ∘ kphiNativeCenteredCoordinates K z0 p0))
    exact contMDiff_const.mul
      (hφ.contMDiff.comp (kphiNativeCenteredCoordinates_contMDiff K z0 p0))
  have hcutoffSupport : tsupport cutoff ⊆ U := by
    intro p hp
    exact hsupp (kphiNativePullbackScalar_tsupport K z0 p0 b0 φ hp)
  have hseed : ContMDiffOn (𝓡 3)
      ((𝓡 3).prod 𝓘(ℝ, NativeWL1R3 →L[ℝ] NativeWL1HSU2)) (↑(⊤ : ℕ∞) : ℕ∞ω)
      (fun p : Complement K =>
        (⟨p, kphiNativeBetaSeed K z0 A hA hreg hflat b p0 i j v p⟩ :
          Bundle.TotalSpace (NativeWL1R3 →L[ℝ] NativeWL1HSU2)
            (fun p : Complement K => NativeOneForm K p))) U := by
    intro p hp
    have hpPatch := kphiNativePoint_memGaugePatch_of_coordinates_memPatch K z0 p0 p
      (hpatch (Metric.ball_subset_closedBall hp))
    exact (kphiNativeBetaSeed_contMDiffAt K z0 A hA hreg hflat b p0 i j v p hpPatch).contMDiffWithinAt
  exact kphiNativeSmulLocalSection K U hU cutoff
    (kphiNativeBetaSeed K z0 A hA hreg hflat b p0 i j v)
    hcutoff.contMDiffOn hcutoffSupport hseed

private theorem kphiNativeBetaFactory_apply
    (K : Representative) (z0 : Circle)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K))
    (hA : ∀ p w, A p w ∈ su2) (hreg : kphiNativeCanonicalRegularity K A)
    (hflat : ∀ p, complementCurvature K A p = 0) (b p0 : Complement K)
    (R b0 : ℝ)
    (hpatch : Metric.closedBall (0 : NativeWL1R3) R ⊆ kphiNativeCenteredPatch K z0 p0)
    (i j : Fin 3) (φ : NativeWL1R3 → ℝ)
    (hφ : ContDiff ℝ (↑(⊤ : ℕ∞) : ℕ∞ω) φ)
    (hsupp : tsupport φ ⊆ Metric.ball (0 : NativeWL1R3) R)
    (v : NativeWL1HSU2) (p : Complement K) :
    kphiNativeBetaFactory K z0 A hA hreg hflat b p0 R b0 hpatch i j φ hφ hsupp v p =
      (b0 * φ (kphiNativeCenteredCoordinates K z0 p0 p)) •
        kphiNativeBetaSeed K z0 A hA hreg hflat b p0 i j v p := rfl

private theorem kphiNativeCenteredDerivative_coordinateField
    (K : Representative) (z0 : Circle) (p0 : Complement K) (m : Fin 3) (p : Complement K) :
    mfderiv (𝓡 3) 𝓘(ℝ, NativeWL1R3) (kphiNativeCenteredCoordinates K z0 p0) p
      (kphiNativeCoordinateField K z0 p0 m p) =
      (EuclideanSpace.basisFun (𝕜 := ℝ) (ι := Fin 3)) m := by
  have h := DFunLike.congr_fun
    (kphiNativeCoordinateDerivative_inverse_pair K z0 p0 p).1
    ((EuclideanSpace.basisFun (𝕜 := ℝ) (ι := Fin 3)) m)
  exact h

private theorem kphiNativeBetaFactory_components
    (K : Representative) (z0 : Circle)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K))
    (hA : ∀ p w, A p w ∈ su2) (hreg : kphiNativeCanonicalRegularity K A)
    (hflat : ∀ p, complementCurvature K A p = 0) (b p0 : Complement K)
    (R b0 : ℝ)
    (hpatch : Metric.closedBall (0 : NativeWL1R3) R ⊆ kphiNativeCenteredPatch K z0 p0)
    (i j m : Fin 3) (φ : NativeWL1R3 → ℝ)
    (hφ : ContDiff ℝ (↑(⊤ : ℕ∞) : ℕ∞ω) φ)
    (hsupp : tsupport φ ⊆ Metric.ball (0 : NativeWL1R3) R)
    (v : NativeWL1HSU2) (p : Complement K) :
    kphiNativeBetaFactory K z0 A hA hreg hflat b p0 R b0 hpatch i j φ hφ hsupp v p
        (kphiNativeCoordinateField K z0 p0 m p) =
      (b0 * φ (kphiNativeCenteredCoordinates K z0 p0 p) * kphiNativeEpsilon3 i j m) •
        kphiNativeGaugeAction (kphiNativeLocalGaugeMatrix K A hA hreg hflat b p0 p) v := by
  rw [kphiNativeBetaFactory_apply]
  change (b0 * φ (kphiNativeCenteredCoordinates K z0 p0 p)) •
      ((kphiNativeEpsilonCovector i j)
        (mfderiv (𝓡 3) 𝓘(ℝ, NativeWL1R3) (kphiNativeCenteredCoordinates K z0 p0) p
          (kphiNativeCoordinateField K z0 p0 m p)) •
        kphiNativeGaugeAction (kphiNativeLocalGaugeMatrix K A hA hreg hflat b p0 p) v) =
      (b0 * φ (kphiNativeCenteredCoordinates K z0 p0 p) * kphiNativeEpsilon3 i j m) •
        kphiNativeGaugeAction (kphiNativeLocalGaugeMatrix K A hA hreg hflat b p0 p) v
  rw [kphiNativeCenteredDerivative_coordinateField, kphiNativeEpsilonCovector_basis, smul_smul]

private def kphiNativeBetaCompactSet (K : Representative) (z0 : Circle)
    (p0 : Complement K) (φ : NativeWL1R3 → ℝ) : Set (Complement K) :=
  kphiNativePsi K z0 p0 '' tsupport φ

private theorem kphiNativeBetaCompactSet_isCompact
    (K : Representative) (z0 : Circle) (p0 : Complement K) (R : ℝ)
    (hpatch : Metric.closedBall (0 : NativeWL1R3) R ⊆ kphiNativeCenteredPatch K z0 p0)
    (φ : NativeWL1R3 → ℝ) (hcompact : HasCompactSupport φ)
    (hsupp : tsupport φ ⊆ Metric.ball (0 : NativeWL1R3) R) :
    IsCompact (kphiNativeBetaCompactSet K z0 p0 φ) := by
  apply hcompact.image_of_continuousOn
  intro x hx
  have hxpatch : x ∈ kphiNativeCenteredPatch K z0 p0 :=
    hpatch (Metric.ball_subset_closedBall (hsupp hx))
  have hxdomain : x ∈ kphiNativeCenteredDomain K z0 p0 := by
    rcases hxpatch with ⟨p, hp, rfl⟩
    exact kphiNativeCenteredCoordinates_memDomain K z0 p0 p
  exact (kphiNativePsi_contMDiffAt K z0 p0 x hxdomain).continuousAt.continuousWithinAt

private theorem kphiNativeBetaFactory_eq_zero_off_compact
    (K : Representative) (z0 : Circle)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K))
    (hA : ∀ p w, A p w ∈ su2) (hreg : kphiNativeCanonicalRegularity K A)
    (hflat : ∀ p, complementCurvature K A p = 0) (b p0 : Complement K)
    (R b0 : ℝ)
    (hpatch : Metric.closedBall (0 : NativeWL1R3) R ⊆ kphiNativeCenteredPatch K z0 p0)
    (i j : Fin 3) (φ : NativeWL1R3 → ℝ)
    (hφ : ContDiff ℝ (↑(⊤ : ℕ∞) : ℕ∞ω) φ)
    (hsupp : tsupport φ ⊆ Metric.ball (0 : NativeWL1R3) R)
    (v : NativeWL1HSU2) (p : Complement K)
    (hp : p ∉ kphiNativeBetaCompactSet K z0 p0 φ) :
    kphiNativeBetaFactory K z0 A hA hreg hflat b p0 R b0 hpatch i j φ hφ hsupp v p = 0 := by
  have hz : φ (kphiNativeCenteredCoordinates K z0 p0 p) = 0 := by
    by_contra hn
    apply hp
    exact ⟨kphiNativeCenteredCoordinates K z0 p0 p, subset_closure hn,
      kphiNativePsi_centeredCoordinates K z0 p0 p⟩
  rw [kphiNativeBetaFactory_apply]
  ext w
  change (b0 * φ (kphiNativeCenteredCoordinates K z0 p0 p)) •
    (kphiNativeBetaSeed K z0 A hA hreg hflat b p0 i j v p w) = 0
  rw [hz, mul_zero, zero_smul]

private def kphiNativeBetaPackedTest
    (K : Representative) (nu : ℝ) (z0 : Circle)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K))
    (hA : ∀ p w, A p w ∈ su2) (hreg : kphiNativeCanonicalRegularity K A)
    (hflat : ∀ p, complementCurvature K A p = 0) (b p0 : Complement K)
    (R b0 : ℝ)
    (hpatch : Metric.closedBall (0 : NativeWL1R3) R ⊆ kphiNativeCenteredPatch K z0 p0)
    (i j : Fin 3) (φ : NativeWL1R3 → ℝ)
    (hφ : ContDiff ℝ (↑(⊤ : ℕ∞) : ℕ∞ω) φ) (hcompact : HasCompactSupport φ)
    (hsupp : tsupport φ ⊆ Metric.ball (0 : NativeWL1R3) R)
    (v : NativeWL1HSU2) : compactSmoothCore K nu z0 :=
  kphiNativePackedTest K nu z0
    (kphiNativeBetaFactory K z0 A hA hreg hflat b p0 R b0 hpatch i j φ hφ hsupp v)
    (kphiNativeBetaCompactSet K z0 p0 φ)
    (kphiNativeBetaCompactSet_isCompact K z0 p0 R hpatch φ hcompact hsupp)
    (kphiNativeBetaFactory_eq_zero_off_compact K z0 A hA hreg hflat b p0 R b0 hpatch i j φ hφ hsupp v)

/-- Actual native covariant parallelism, from the same local matrix PDE. -/
private theorem kphiNativeLocalGaugeVector_parallel
    (K : Representative) (A : TangentMatrixForm (𝓡 3) (M := Complement K))
    (hA : ∀ p w, A p w ∈ su2) (hreg : kphiNativeCanonicalRegularity K A)
    (hflat : ∀ p, complementCurvature K A p = 0) (b p0 p : Complement K)
    (hp : p ∈ (complementSimplyConnectedOpenCover K).baseSet (kphiNativePatchIndex K p0))
    (v : NativeWL1HSU2) (w : TangentSpace (𝓡 3) p) :
    hilbertNativeAdjointConnection (𝓡 3) A hA
      (fun q : Complement K =>
        kphiNativeGaugeAction (kphiNativeLocalGaugeMatrix K A hA hreg hflat b p0 q) v) p w = 0 := by
  letI : ChartedSpace Matrix2 Matrix2 := _root_.chartedSpaceSelf Matrix2
  letI : ChartedSpace su2 su2 := _root_.chartedSpaceSelf su2
  let g : Complement K → SU2 :=
    complementTransportedFrame K A hA (kphiNativeBoundaryRegularity K A hreg) hflat b
      (kphiNativePatchIndex K p0)
  let Q : Complement K → NativeWL1HSU2 := fun q =>
    kphiNativeGaugeAction (kphiNativeLocalGaugeMatrix K A hA hreg hflat b p0 q) v
  have hgfun : kphiNativeLocalGaugeMatrix K A hA hreg hflat b p0 =
      (fun q : Complement K => (g q : Matrix2)) := rfl
  have hg :=
    (kphiNativeLocalGaugeMatrix_contMDiffAt K A hA hreg hflat b p0 p hp).mdifferentiableAt (by simp)
  rw [hgfun] at hg
  have hpde : mvfderiv (𝓡 3) (fun q => (g q : Matrix2)) p w =
      -(A p w * (g p : Matrix2)) := by
    exact kphiNativeLocalGaugeMatrix_mvfderiv K A hA hreg hflat b p0 p hp w
  have hgi := su2Inverse_mdifferentiableAt (I := 𝓡 3) g hg
  have hginv : (g p : Matrix2) * (((g p)⁻¹ : SU2) : Matrix2) = 1 := by
    change ((g p * (g p)⁻¹ : SU2) : Matrix2) = 1
    simp
  have hgiPDE : mvfderiv (𝓡 3)
      (fun q => (((g q)⁻¹ : SU2) : Matrix2)) p w =
      (((g p)⁻¹ : SU2) : Matrix2) * A p w := by
    rw [su2Inverse_mvfderiv_apply (I := 𝓡 3) g w hg, hpde]
    simp only [mul_neg, neg_mul, neg_neg]
    calc
      (((g p)⁻¹ : SU2) : Matrix2) * (A p w * (g p : Matrix2)) *
          (((g p)⁻¹ : SU2) : Matrix2) =
          ((((g p)⁻¹ : SU2) : Matrix2) * A p w) *
            ((g p : Matrix2) * (((g p)⁻¹ : SU2) : Matrix2)) := by noncomm_ring
      _ = (((g p)⁻¹ : SU2) : Matrix2) * A p w := by rw [hginv, mul_one]
  have hQMatrix : ∀ q : Complement K,
      toMatrix (Q q) = (g q : Matrix2) * toMatrix v * (((g q)⁻¹ : SU2) : Matrix2) := by
    intro q
    have hgiq : (g q : Matrix2) * (((g q)⁻¹ : SU2) : Matrix2) = 1 := by
      change ((g q * (g q)⁻¹ : SU2) : Matrix2) = 1
      simp
    have huq : Matrix.conjTranspose (g q : Matrix2) * (g q : Matrix2) = 1 := by
      simpa only [g, kphiNativeLocalGaugeMatrix] using
        (kphiNativeLocalGaugeMatrix_unitary K A hA hreg hflat b p0 q).1
    have hinvq : Matrix.conjTranspose (g q : Matrix2) = (((g q)⁻¹ : SU2) : Matrix2) := by
      calc
        Matrix.conjTranspose (g q : Matrix2) = Matrix.conjTranspose (g q : Matrix2) * 1 :=
          (mul_one _).symm
        _ = Matrix.conjTranspose (g q : Matrix2) *
            ((g q : Matrix2) * (((g q)⁻¹ : SU2) : Matrix2)) := by rw [hgiq]
        _ = (((g q)⁻¹ : SU2) : Matrix2) := by rw [← mul_assoc, huq, one_mul]
    calc
      toMatrix (Q q) = (g q : Matrix2) * toMatrix v * Matrix.conjTranspose (g q : Matrix2) := by
        simpa only [Q, g, kphiNativeLocalGaugeMatrix] using
          kphiNativeGaugeAction_matrix
            (kphiNativeLocalGaugeMatrix K A hA hreg hflat b p0 q)
            (kphiNativeLocalGaugeMatrix_unitary K A hA hreg hflat b p0 q).1
            (kphiNativeLocalGaugeMatrix_unitary K A hA hreg hflat b p0 q).2 v
      _ = (g q : Matrix2) * toMatrix v * (((g q)⁻¹ : SU2) : Matrix2) := by rw [hinvq]
  have hQMatrixFun : (fun q : Complement K => toMatrix (Q q)) =
      (fun q : Complement K => (g q : Matrix2) * toMatrix v * (((g q)⁻¹ : SU2) : Matrix2)) :=
    funext hQMatrix
  have hconjDerivative :
      mvfderiv (𝓡 3)
        (fun q : Complement K => (g q : Matrix2) * toMatrix v * (((g q)⁻¹ : SU2) : Matrix2)) p w =
      -(A p w * ((g p : Matrix2) * toMatrix v * (((g p)⁻¹ : SU2) : Matrix2))) +
        ((g p : Matrix2) * toMatrix v * (((g p)⁻¹ : SU2) : Matrix2)) * A p w := by
    rw [matrix_mvfderiv_mul_apply (I := 𝓡 3) w
      (matrix_mdifferentiableAt_mul (I := 𝓡 3) hg mdifferentiableAt_const) hgi]
    rw [matrix_mvfderiv_mul_apply (I := 𝓡 3) w hg mdifferentiableAt_const, mvfderiv_const]
    simp only [ContinuousLinearMap.zero_apply, mul_zero, add_zero]
    rw [hpde, hgiPDE]
    noncomm_ring
  have hQDerivative : mvfderiv (𝓡 3) (fun q : Complement K => toMatrix (Q q)) p w =
      -(A p w * toMatrix (Q p)) + toMatrix (Q p) * A p w := by
    calc
      mvfderiv (𝓡 3) (fun q : Complement K => toMatrix (Q q)) p w =
          mvfderiv (𝓡 3)
            (fun q : Complement K => (g q : Matrix2) * toMatrix v * (((g q)⁻¹ : SU2) : Matrix2)) p w := by
        rw [hQMatrixFun]
      _ = -(A p w * ((g p : Matrix2) * toMatrix v * (((g p)⁻¹ : SU2) : Matrix2))) +
          ((g p : Matrix2) * toMatrix v * (((g p)⁻¹ : SU2) : Matrix2)) * A p w := hconjDerivative
      _ = -(A p w * toMatrix (Q p)) + toMatrix (Q p) * A p w := by rw [hQMatrix p]
  have hQ : MDifferentiableAt (𝓡 3) 𝓘(ℝ, NativeWL1HSU2) Q p :=
    (kphiNativeLocalGaugeVector_contMDiffAt K A hA hreg hflat b p0 p hp v).mdifferentiableAt (by simp)
  have hQa :=
    (toActual.toContinuousLinearMap.contMDiffAt.comp_of_eq
      (kphiNativeLocalGaugeVector_contMDiffAt K A hA hreg hflat b p0 p hp v) rfl).mdifferentiableAt (by simp)
  have hActual : toActual (hilbertNativeAdjointConnection (𝓡 3) A hA Q p w) = 0 := by
    apply Subtype.ext
    rw [hilbertNativeAdjointConnection_toActual (I := 𝓡 3) A hA Q p w hQ]
    rw [nativeAdjointConnection_matrix_apply (I := 𝓡 3) A hA
      (fun q => toActual (Q q)) p w hQa]
    change mvfderiv (𝓡 3) (fun q : Complement K => toMatrix (Q q)) p w +
      (A p w * toMatrix (Q p) - toMatrix (Q p) * A p w) = 0
    rw [hQDerivative]
    noncomm_ring
  apply toActual.injective
  simpa only [map_zero] using hActual

private def kphiNativeBetaScalarComponent (K : Representative) (z0 : Circle)
    (p0 : Complement K) (b0 : ℝ) (i j n : Fin 3) (φ : NativeWL1R3 → ℝ)
    (p : Complement K) : ℝ :=
  (b0 * kphiNativeEpsilon3 i j n) * φ (kphiNativeCenteredCoordinates K z0 p0 p)

private theorem kphiNativeBetaScalarComponent_contMDiff
    (K : Representative) (z0 : Circle) (p0 : Complement K) (b0 : ℝ)
    (i j n : Fin 3) (φ : NativeWL1R3 → ℝ)
    (hφ : ContDiff ℝ (↑(⊤ : ℕ∞) : ℕ∞ω) φ) :
    ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) (↑(⊤ : ℕ∞) : ℕ∞ω)
      (kphiNativeBetaScalarComponent K z0 p0 b0 i j n φ) := by
  change ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) (↑(⊤ : ℕ∞) : ℕ∞ω)
    ((fun _ : Complement K => b0 * kphiNativeEpsilon3 i j n) *
      (φ ∘ kphiNativeCenteredCoordinates K z0 p0))
  exact contMDiff_const.mul
    (hφ.contMDiff.comp (kphiNativeCenteredCoordinates_contMDiff K z0 p0))

private theorem kphiNativeBetaScalarComponent_mvfderiv
    (K : Representative) (z0 : Circle) (p0 : Complement K) (b0 : ℝ)
    (i j m n : Fin 3) (φ : NativeWL1R3 → ℝ)
    (hφ : ContDiff ℝ (↑(⊤ : ℕ∞) : ℕ∞ω) φ) (p : Complement K) :
    mvfderiv (𝓡 3) (kphiNativeBetaScalarComponent K z0 p0 b0 i j n φ) p
        (kphiNativeCoordinateField K z0 p0 m p) =
      (b0 * kphiNativeEpsilon3 i j n) *
        fderiv ℝ φ (kphiNativeCenteredCoordinates K z0 p0 p)
          ((EuclideanSpace.basisFun (𝕜 := ℝ) (ι := Fin 3)) m) := by
  let κ := kphiNativeCenteredCoordinates K z0 p0
  have hκ : MDifferentiableAt (𝓡 3) 𝓘(ℝ, NativeWL1R3) κ p :=
    (kphiNativeCenteredCoordinates_contMDiff K z0 p0).mdifferentiableAt (by simp)
  have hφp : MDifferentiableAt 𝓘(ℝ, NativeWL1R3) 𝓘(ℝ, ℝ) φ (κ p) :=
    hφ.contMDiff.mdifferentiableAt (by simp)
  have hφκ : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) (φ ∘ κ) p :=
    (hφ.contMDiff.comp (kphiNativeCenteredCoordinates_contMDiff K z0 p0)).mdifferentiableAt (by simp)
  have hbase : mvfderiv (𝓡 3) (φ ∘ κ) p (kphiNativeCoordinateField K z0 p0 m p) =
      fderiv ℝ φ (κ p) ((EuclideanSpace.basisFun (𝕜 := ℝ) (ι := Fin 3)) m) := by
    rw [mvfderiv_comp_apply p hφp hκ (kphiNativeCoordinateField K z0 p0 m p)]
    rw [kphiNativeCenteredDerivative_coordinateField, mvfderiv_eq_fderiv]
    rfl
  change mvfderiv (𝓡 3)
    ((fun _ : Complement K => b0 * kphiNativeEpsilon3 i j n) * (φ ∘ κ)) p
      (kphiNativeCoordinateField K z0 p0 m p) =
      (b0 * kphiNativeEpsilon3 i j n) *
        fderiv ℝ φ (κ p) ((EuclideanSpace.basisFun (𝕜 := ℝ) (ι := Fin 3)) m)
  rw [mvfderiv_mul mdifferentiableAt_const hφκ, mvfderiv_const]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.zero_apply, smul_eq_mul, mul_zero, add_zero, hbase]

private theorem kphiNativeBetaFactory_component_as_scalar_section
    (K : Representative) (z0 : Circle)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K))
    (hA : ∀ p w, A p w ∈ su2) (hreg : kphiNativeCanonicalRegularity K A)
    (hflat : ∀ p, complementCurvature K A p = 0) (b p0 : Complement K)
    (R b0 : ℝ)
    (hpatch : Metric.closedBall (0 : NativeWL1R3) R ⊆ kphiNativeCenteredPatch K z0 p0)
    (i j n : Fin 3) (φ : NativeWL1R3 → ℝ)
    (hφ : ContDiff ℝ (↑(⊤ : ℕ∞) : ℕ∞ω) φ)
    (hsupp : tsupport φ ⊆ Metric.ball (0 : NativeWL1R3) R)
    (v : NativeWL1HSU2) :
    (fun q : Complement K =>
      kphiNativeBetaFactory K z0 A hA hreg hflat b p0 R b0 hpatch i j φ hφ hsupp v q
        (kphiNativeCoordinateField K z0 p0 n q)) =
      kphiNativeBetaScalarComponent K z0 p0 b0 i j n φ •
        (fun q : Complement K =>
          kphiNativeGaugeAction (kphiNativeLocalGaugeMatrix K A hA hreg hflat b p0 q) v) := by
  funext q
  change kphiNativeBetaFactory K z0 A hA hreg hflat b p0 R b0 hpatch i j φ hφ hsupp v q
      (kphiNativeCoordinateField K z0 p0 n q) =
    ((b0 * kphiNativeEpsilon3 i j n) * φ (kphiNativeCenteredCoordinates K z0 p0 q)) •
      kphiNativeGaugeAction (kphiNativeLocalGaugeMatrix K A hA hreg hflat b p0 q) v
  rw [kphiNativeBetaFactory_components]
  congr 1
  ring

private theorem kphiNativeBetaFactory_component_covariant
    (K : Representative) (z0 : Circle)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K))
    (hA : ∀ p w, A p w ∈ su2) (hreg : kphiNativeCanonicalRegularity K A)
    (hflat : ∀ p, complementCurvature K A p = 0) (b p0 : Complement K)
    (R b0 : ℝ)
    (hpatch : Metric.closedBall (0 : NativeWL1R3) R ⊆ kphiNativeCenteredPatch K z0 p0)
    (i j : Fin 3) (φ : NativeWL1R3 → ℝ)
    (hφ : ContDiff ℝ (↑(⊤ : ℕ∞) : ℕ∞ω) φ)
    (hsupp : tsupport φ ⊆ Metric.ball (0 : NativeWL1R3) R)
    (v : NativeWL1HSU2) (p : Complement K)
    (hp : p ∈ (complementSimplyConnectedOpenCover K).baseSet (kphiNativePatchIndex K p0))
    (m n : Fin 3) :
    hilbertNativeAdjointConnection (𝓡 3) A hA
      (fun q : Complement K =>
        kphiNativeBetaFactory K z0 A hA hreg hflat b p0 R b0 hpatch i j φ hφ hsupp v q
          (kphiNativeCoordinateField K z0 p0 n q)) p
      (kphiNativeCoordinateField K z0 p0 m p) =
      ((b0 * kphiNativeEpsilon3 i j n) *
        fderiv ℝ φ (kphiNativeCenteredCoordinates K z0 p0 p)
          ((EuclideanSpace.basisFun (𝕜 := ℝ) (ι := Fin 3)) m)) •
        kphiNativeGaugeAction (kphiNativeLocalGaugeMatrix K A hA hreg hflat b p0 p) v := by
  let Q : Complement K → NativeWL1HSU2 := fun q =>
    kphiNativeGaugeAction (kphiNativeLocalGaugeMatrix K A hA hreg hflat b p0 q) v
  let f := kphiNativeBetaScalarComponent K z0 p0 b0 i j n φ
  let cov := hilbertNativeAdjointConnection (𝓡 3) A hA
  have hQsmooth : ContMDiffAt (𝓡 3) 𝓘(ℝ, NativeWL1HSU2) ∞ Q p :=
    kphiNativeLocalGaugeVector_contMDiffAt K A hA hreg hflat b p0 p hp v
  have hQsectionSmooth : ContMDiffAt (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, NativeWL1HSU2)) ∞
      (fun q : Complement K =>
        (⟨q, Q q⟩ : Bundle.TotalSpace NativeWL1HSU2 (fun _ : Complement K => NativeWL1HSU2))) p := by
    apply (Bundle.contMDiffAt_section (IB := 𝓡 3) (F := NativeWL1HSU2)
      (E := fun _ : Complement K => NativeWL1HSU2) (s := Q) p).mpr
    change ContMDiffAt (𝓡 3) 𝓘(ℝ, NativeWL1HSU2) ∞ Q p
    exact hQsmooth
  have hQsection := hQsectionSmooth.mdifferentiableAt (by simp)
  have hf : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) f p :=
    (kphiNativeBetaScalarComponent_contMDiff K z0 p0 b0 i j n φ hφ).mdifferentiableAt (by simp)
  have hleib := cov.isCovariantDerivativeOnUniv.leibniz (σ := Q) (g := f) hQsection hf
  have hparallel : cov Q p (kphiNativeCoordinateField K z0 p0 m p) = 0 :=
    kphiNativeLocalGaugeVector_parallel K A hA hreg hflat b p0 p hp v
      (kphiNativeCoordinateField K z0 p0 m p)
  rw [kphiNativeBetaFactory_component_as_scalar_section K z0 A hA hreg hflat b p0 R b0 hpatch i j n φ hφ hsupp v]
  change cov (f • Q) p (kphiNativeCoordinateField K z0 p0 m p) =
    ((b0 * kphiNativeEpsilon3 i j n) *
      fderiv ℝ φ (kphiNativeCenteredCoordinates K z0 p0 p)
        ((EuclideanSpace.basisFun (𝕜 := ℝ) (ι := Fin 3)) m)) • Q p
  rw [hleib]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smulRight_apply, hparallel, smul_zero, zero_add]
  rw [kphiNativeBetaScalarComponent_mvfderiv K z0 p0 b0 i j m n φ hφ p]

private theorem kphiNativeBetaFactory_D1_coordinateField_components
    (K : Representative) (z0 : Circle)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K))
    (hA : ∀ p w, A p w ∈ su2) (hreg : kphiNativeCanonicalRegularity K A)
    (hflat : ∀ p, complementCurvature K A p = 0) (b p0 : Complement K)
    (R b0 : ℝ)
    (hpatch : Metric.closedBall (0 : NativeWL1R3) R ⊆ kphiNativeCenteredPatch K z0 p0)
    (i j : Fin 3) (φ : NativeWL1R3 → ℝ)
    (hφ : ContDiff ℝ (↑(⊤ : ℕ∞) : ℕ∞ω) φ)
    (hsupp : tsupport φ ⊆ Metric.ball (0 : NativeWL1R3) R)
    (v : NativeWL1HSU2) (p : Complement K)
    (hp : p ∈ (complementSimplyConnectedOpenCover K).baseSet (kphiNativePatchIndex K p0))
    (m n : Fin 3) :
    nativeSmoothD1 (hilbertNativeAdjointConnection (𝓡 3) A hA)
      (kphiNativeBetaFactory K z0 A hA hreg hflat b p0 R b0 hpatch i j φ hφ hsupp v) p
      (kphiNativeCoordinateField K z0 p0 m p) (kphiNativeCoordinateField K z0 p0 n p) =
      (b0 *
        (fderiv ℝ φ (kphiNativeCenteredCoordinates K z0 p0 p)
            ((EuclideanSpace.basisFun (𝕜 := ℝ) (ι := Fin 3)) m) * kphiNativeEpsilon3 i j n -
          fderiv ℝ φ (kphiNativeCenteredCoordinates K z0 p0 p)
            ((EuclideanSpace.basisFun (𝕜 := ℝ) (ι := Fin 3)) n) * kphiNativeEpsilon3 i j m)) •
        kphiNativeGaugeAction (kphiNativeLocalGaugeMatrix K A hA hreg hflat b p0 p) v := by
  let β := kphiNativeBetaFactory K z0 A hA hreg hflat b p0 R b0 hpatch i j φ hφ hsupp v
  rw [nativeSmoothD1_apply]
  rw [nativeCovariantExteriorDerivative_apply
    (hilbertNativeAdjointConnection (𝓡 3) A hA) β
    ((nativeSmoothOneForm_evaluation_contMDiff β).mdifferentiable (by simp))
    (kphiNativeCoordinateField_mdifferentiableAt K z0 p0 m p)
    (kphiNativeCoordinateField_mdifferentiableAt K z0 p0 n p)]
  rw [kphiNativeCoordinateField_mlieBracket]
  simp only [map_zero, sub_zero]
  rw [kphiNativeBetaFactory_component_covariant K z0 A hA hreg hflat b p0 R b0 hpatch i j φ hφ hsupp v p hp m n,
    kphiNativeBetaFactory_component_covariant K z0 A hA hreg hflat b p0 R b0 hpatch i j φ hφ hsupp v p hp n m]
  rw [← sub_smul]
  congr 1
  ring

/-- The actual M6 output consumed by the fixed finite M7 coordinate calculation. -/
private theorem kphiNativeBetaFactory_D1_components
    (K : Representative) (z0 : Circle)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K))
    (hA : ∀ p w, A p w ∈ su2) (hreg : kphiNativeCanonicalRegularity K A)
    (hflat : ∀ p, complementCurvature K A p = 0) (b p0 : Complement K)
    (R b0 : ℝ)
    (hpatch : Metric.closedBall (0 : NativeWL1R3) R ⊆ kphiNativeCenteredPatch K z0 p0)
    (i j : Fin 3) (φ : NativeWL1R3 → ℝ)
    (hφ : ContDiff ℝ (↑(⊤ : ℕ∞) : ℕ∞ω) φ)
    (hsupp : tsupport φ ⊆ Metric.ball (0 : NativeWL1R3) R)
    (v : NativeWL1HSU2) (x : NativeWL1R3)
    (hx : x ∈ Metric.ball (0 : NativeWL1R3) R) (m n : Fin 3) :
    nativeSmoothD1 (hilbertNativeAdjointConnection (𝓡 3) A hA)
      (kphiNativeBetaFactory K z0 A hA hreg hflat b p0 R b0 hpatch i j φ hφ hsupp v)
      (kphiNativePsi K z0 p0 x)
      (kphiNativeCoordinateVector K z0 p0 m x) (kphiNativeCoordinateVector K z0 p0 n x) =
      (b0 *
        (fderiv ℝ φ x ((EuclideanSpace.basisFun (𝕜 := ℝ) (ι := Fin 3)) m) * kphiNativeEpsilon3 i j n -
          fderiv ℝ φ x ((EuclideanSpace.basisFun (𝕜 := ℝ) (ι := Fin 3)) n) * kphiNativeEpsilon3 i j m)) •
        kphiNativeGaugeAction
          (kphiNativeLocalGaugeMatrix K A hA hreg hflat b p0 (kphiNativePsi K z0 p0 x)) v := by
  have hxpatch : x ∈ kphiNativeCenteredPatch K z0 p0 :=
    hpatch (Metric.ball_subset_closedBall hx)
  have hxdomain : x ∈ kphiNativeCenteredDomain K z0 p0 := by
    rcases hxpatch with ⟨p, hp, rfl⟩
    exact kphiNativeCenteredCoordinates_memDomain K z0 p0 p
  have hp : kphiNativePsi K z0 p0 x ∈
      (complementSimplyConnectedOpenCover K).baseSet (kphiNativePatchIndex K p0) := by
    apply kphiNativePoint_memGaugePatch_of_coordinates_memPatch K z0 p0
    rw [kphiNativeCenteredCoordinates_psi K z0 p0 x hxdomain]
    exact hxpatch
  simpa only [kphiNativeCoordinateField_apply_psi K z0 p0 m x hxdomain,
    kphiNativeCoordinateField_apply_psi K z0 p0 n x hxdomain,
    kphiNativeCenteredCoordinates_psi K z0 p0 x hxdomain] using
    kphiNativeBetaFactory_D1_coordinateField_components K z0 A hA hreg hflat b p0 R b0 hpatch i j φ hφ hsupp v
      (kphiNativePsi K z0 p0 x) hp m n



/-- The SAME faithful native representative already has genuine original-measure
square-integrable coordinate norm. No pointwise regularity is asserted. -/
private theorem cp127_nativeCoordinates_L2_input
    (K : Representative) (nu : ℝ) (z0 : Circle)
    (Nq : NativeField K) (hNq : NativeMemL2 K nu z0 Nq) :
    AEStronglyMeasurable (fieldCoordinates K nu z0 Nq)
      (patchedConeMeasure K nu) ∧
    Integrable (fun p => ‖fieldCoordinates K nu z0 Nq p‖ ^ 2)
      (patchedConeMeasure K nu) := by
  change MemLp (fieldCoordinates K nu z0 Nq) 2
    (patchedConeMeasure K nu) at hNq
  exact ⟨hNq.aestronglyMeasurable,
    (memLp_two_iff_integrable_sq_norm hNq.aestronglyMeasurable).mp hNq⟩

/-- The actual fixed CE, with its genuine positive finite Haar multiplier.
The scalar is NNReal, hence it is finite; no Jacobian-one normalization occurs. -/
private theorem cp127_actualCE_map_volume :
    ∃ c : ℝ≥0, 0 < c ∧
      Measure.map kphiNativeActualCE (volume : Measure NativeChartR3) =
        c • (volume : Measure NativeWL1R3) := by
  let μ : Measure NativeWL1R3 :=
    Measure.map kphiNativeActualCE (volume : Measure NativeChartR3)
  letI : μ.IsAddHaarMeasure :=
    Measure.MapLinearEquiv.isAddHaarMeasure
      (volume : Measure NativeChartR3) kphiNativeActualCE.toLinearEquiv
  refine ⟨Measure.addHaarScalarFactor μ (volume : Measure NativeWL1R3),
    Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure μ
      (volume : Measure NativeWL1R3), ?_⟩
  exact Measure.isAddLeftInvariant_eq_smul μ (volume : Measure NativeWL1R3)

/-- Centering the actual CE preserves exactly the same Haar multiplier. -/
private theorem cp127_actualCE_centered_map_volume (q0 : NativeWL1R3) :
    ∃ c : ℝ≥0, 0 < c ∧
      Measure.map (fun x : NativeChartR3 => kphiNativeActualCE x - q0)
        (volume : Measure NativeChartR3) =
        c • (volume : Measure NativeWL1R3) := by
  obtain ⟨c, hc, hCE⟩ := cp127_actualCE_map_volume
  refine ⟨c, hc, ?_⟩
  calc
    Measure.map (fun x : NativeChartR3 => kphiNativeActualCE x - q0)
        (volume : Measure NativeChartR3) =
        Measure.map (fun y : NativeWL1R3 => y - q0)
          (Measure.map kphiNativeActualCE (volume : Measure NativeChartR3)) := by
      symm
      exact Measure.map_map (measurable_id.sub measurable_const)
        kphiNativeActualCE.continuous.measurable
    _ = c • (volume : Measure NativeWL1R3) := by
      rw [hCE, Measure.map_smul (f := fun y : NativeWL1R3 => y - q0) c
        (measurable_id.sub measurable_const).aemeasurable,
        MeasureTheory.map_sub_right_eq_self]

/-- Internal change-of-density lemma. Its measurable/left-inverse hypotheses
are generic implementation inputs, not new inputs to original contract 1498.
In the actual application f=the centered coordinates and g=the actual Psi.
-/
private theorem cp127_map_withDensity_leftInverse
    {α β : Type} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (f : α → β) (g : β → α)
    (w : α → ℝ≥0∞) (hf : Measurable f) (hg : Measurable g)
    (hw : Measurable w) (hgf : Function.LeftInverse g f) :
    Measure.map f (μ.withDensity w) =
      (Measure.map f μ).withDensity (fun y => w (g y)) := by
  refine Measure.ext_of_lintegral _ (fun φ hφ => ?_)
  calc
    (∫⁻ y, φ y ∂Measure.map f (μ.withDensity w)) =
        ∫⁻ x, φ (f x) ∂μ.withDensity w := lintegral_map hφ hf
    _ = ∫⁻ x, w x * φ (f x) ∂μ := by
      simpa only [Pi.mul_apply, Function.comp_def] using
        (lintegral_withDensity_eq_lintegral_mul μ hw (hφ.comp hf))
    _ = ∫⁻ x, w (g (f x)) * φ (f x) ∂μ := by
      apply lintegral_congr
      intro x
      rw [hgf x]
    _ = ∫⁻ y, w (g y) * φ y ∂Measure.map f μ := by
      symm
      simpa only [Pi.mul_apply, Function.comp_def] using
        (lintegral_map ((hw.comp hg).mul hφ) hf)
    _ = ∫⁻ y, φ y ∂(Measure.map f μ).withDensity (fun y => w (g y)) := by
      symm
      simpa only [Pi.mul_apply, Function.comp_def] using
        (lintegral_withDensity_eq_lintegral_mul (Measure.map f μ) (hw.comp hg) hφ)


/-- Exact actual centered-coordinate pushforward. The original patched measure
is transported, using its existing raw-coordinate volume theorem; the raw
coordinate density is evaluated at the literal affine CE inverse. -/
private theorem cp127_patchedMeasure_map_centeredCoordinates
    (K : Representative) (nu : ℝ) (z0 : Circle) (p0 : Complement K) :
    ∃ c : ℝ≥0, 0 < c ∧
      Measure.map (kphiNativeCenteredCoordinates K z0 p0)
        (patchedConeMeasure K nu) =
      (volume : Measure NativeWL1R3).withDensity
        (fun x => (c : ℝ≥0∞) * patchedConeCoordinateVolumeDensity K nu z0
          (kphiNativeActualCE.symm (x + kphiNativeChartCenter K z0 p0))) := by
  let F : NativeChartR3 → NativeWL1R3 :=
    fun x => kphiNativeActualCE x - kphiNativeChartCenter K z0 p0
  let G : NativeWL1R3 → NativeChartR3 :=
    fun x => kphiNativeActualCE.symm (x + kphiNativeChartCenter K z0 p0)
  have hF : Measurable F :=
    (kphiNativeActualCE.continuous.sub continuous_const).measurable
  have hG : Measurable G :=
    (kphiNativeActualCE.symm.continuous.comp
      (continuous_id.add continuous_const)).measurable
  have hGF : Function.LeftInverse G F := by
    intro x
    simp [F, G]
  obtain ⟨c, hc, hCE⟩ :=
    cp127_actualCE_centered_map_volume (kphiNativeChartCenter K z0 p0)
  have hFvol : Measure.map F (volume : Measure NativeChartR3) =
      c • (volume : Measure NativeWL1R3) := hCE
  have hw := patchedConeCoordinateVolumeDensity_measurable K nu z0
  refine ⟨c, hc, ?_⟩
  calc
    Measure.map (kphiNativeCenteredCoordinates K z0 p0)
        (patchedConeMeasure K nu) =
      Measure.map F
        (Measure.map (complementCoordinates K z0) (patchedConeMeasure K nu)) := by
      change Measure.map (F ∘ complementCoordinates K z0) (patchedConeMeasure K nu) = _
      exact (Measure.map_map hF
        (complementCoordinates_measurableEmbedding K z0).measurable).symm
    _ = Measure.map F ((volume : Measure NativeChartR3).withDensity
        (patchedConeCoordinateVolumeDensity K nu z0)) := by
      rw [patchedConeMeasure_map_coordinates K nu z0]
    _ = (Measure.map F (volume : Measure NativeChartR3)).withDensity
        (fun x => patchedConeCoordinateVolumeDensity K nu z0 (G x)) :=
      cp127_map_withDensity_leftInverse (volume : Measure NativeChartR3)
        F G (patchedConeCoordinateVolumeDensity K nu z0) hF hG hw hGF
    _ = (c • (volume : Measure NativeWL1R3)).withDensity
        (fun x => patchedConeCoordinateVolumeDensity K nu z0 (G x)) := by
      rw [hFvol]
    _ = (volume : Measure NativeWL1R3).withDensity
        (fun x => (c : ℝ≥0∞) * patchedConeCoordinateVolumeDensity K nu z0 (G x)) := by
      change ((c : ℝ≥0∞) • (volume : Measure NativeWL1R3)).withDensity
        (fun x => patchedConeCoordinateVolumeDensity K nu z0 (G x)) = _
      rw [withDensity_smul_measure]
      have hs := (withDensity_smul (μ := (volume : Measure NativeWL1R3))
        (c : ℝ≥0∞) (hw.comp hG)).symm
      have hweight :
          (c : ℝ≥0∞) • (patchedConeCoordinateVolumeDensity K nu z0 ∘ G) =
            (fun x => (c : ℝ≥0∞) * patchedConeCoordinateVolumeDensity K nu z0 (G x)) := by
        funext x
        simp only [Pi.smul_apply, Function.comp_def, smul_eq_mul]
      rw [hweight] at hs
      simpa only [Function.comp_def] using hs

/-- Literal M2 density J=c*rho, restricted to the actual centered domain.
No measurability assertion about Psi is needed for this measure equality:
its value here is identified pointwise with the genuine chart inverse. -/
private theorem cp127_patchedMeasure_map_centered_nativeDensity
    (K : Representative) (nu : ℝ) (z0 : Circle) (p0 : Complement K) :
    ∃ c : ℝ≥0, 0 < c ∧
      Measure.map (kphiNativeCenteredCoordinates K z0 p0)
        (patchedConeMeasure K nu) =
      ((volume : Measure NativeWL1R3).withDensity
        (fun x => (c : ℝ≥0∞) * ENNReal.ofReal
          (nativeConeCoordinateDensity K nu z0 (kphiNativePsi K z0 p0 x)))).restrict
        (kphiNativeCenteredDomain K z0 p0) := by
  classical
  obtain ⟨c, hc, hmap⟩ :=
    cp127_patchedMeasure_map_centeredCoordinates K nu z0 p0
  let J : NativeWL1R3 → ℝ≥0∞ := fun x => (c : ℝ≥0∞) * ENNReal.ofReal
    (nativeConeCoordinateDensity K nu z0 (kphiNativePsi K z0 p0 x))
  have hden :
      (fun x : NativeWL1R3 => (c : ℝ≥0∞) * patchedConeCoordinateVolumeDensity K nu z0
        (kphiNativeActualCE.symm (x + kphiNativeChartCenter K z0 p0))) =
      (kphiNativeCenteredDomain K z0 p0 : Set NativeWL1R3).indicator J := by
    funext x
    by_cases hx : x ∈ kphiNativeCenteredDomain K z0 p0
    · have hy : kphiNativeActualCE.symm (x + kphiNativeChartCenter K z0 p0) ∈
          complementCoordinateOpen K z0 := hx
      rw [Set.indicator_of_mem hx]
      simp only [patchedConeCoordinateVolumeDensity, dif_pos hy, J,
        kphiNativePsi, dif_pos hx, nativeConeCoordinateDensity_eq_sqrt_det]
    · have hy : kphiNativeActualCE.symm (x + kphiNativeChartCenter K z0 p0) ∉
          complementCoordinateOpen K z0 := hx
      simp only [patchedConeCoordinateVolumeDensity, dif_neg hy, mul_zero,
        Set.indicator_of_notMem hx]
  have hΩ : MeasurableSet (kphiNativeCenteredDomain K z0 p0 : Set NativeWL1R3) :=
    (kphiNativeCenteredDomain K z0 p0).isOpen.measurableSet
  refine ⟨c, hc, ?_⟩
  rw [hmap, hden, withDensity_indicator hΩ,
    ← restrict_withDensity hΩ]


/-- INTERNAL: Lp transport along an actual measurable embedding and its actual
left inverse. The arbitrary Lp representative needs no pointwise regularity. -/
private theorem cp127_memLp_transport_leftInverse
    {M X V : Type} [MeasurableSpace M] [MeasurableSpace X]
    [NormedAddCommGroup V] {μ : Measure M} {ν : Measure X}
    {κ : M → X} {ψ : X → M} {f : M → V} {p : ℝ≥0∞}
    (hκ : MeasurableEmbedding κ) (hleft : Function.LeftInverse ψ κ)
    (hmap : Measure.map κ μ = ν) (hf : MemLp f p μ) :
    MemLp (f ∘ ψ) p ν := by
  have hcomp : (f ∘ ψ) ∘ κ = f :=
    funext (fun x => congrArg f (hleft x))
  rw [← hmap]
  exact hκ.memLp_map_measure_iff.mpr (hcomp.symm ▸ hf)

/-- INTERNAL positive-density comparison, valid without measurability of the
weight or any replacement of the original measure. -/
private theorem cp127_memLp_restrict_of_density_lower
    {X V : Type} [MeasurableSpace X] [NormedAddCommGroup V]
    {μbase : Measure X} {B Ω : Set X} {J : X → ℝ≥0∞}
    {m p : ℝ≥0∞} {h : X → V}
    (hB : MeasurableSet B) (hBΩ : B ⊆ Ω)
    (hm0 : m ≠ 0) (hmTop : m ≠ (⊤ : ℝ≥0∞))
    (hJ : ∀ x ∈ B, m ≤ J x)
    (hh : MemLp h p ((μbase.withDensity J).restrict Ω)) :
    MemLp h p (μbase.restrict B) := by
  have hdom : m • (μbase.restrict B) ≤ (μbase.withDensity J).restrict Ω := by
    calc
      m • (μbase.restrict B) = (μbase.restrict B).withDensity (fun _ => m) :=
        (withDensity_const m).symm
      _ ≤ (μbase.restrict B).withDensity J :=
        withDensity_mono (ae_restrict_of_forall_mem hB hJ)
      _ = (μbase.withDensity J).restrict B := (restrict_withDensity hB J).symm
      _ ≤ (μbase.withDensity J).restrict Ω := Measure.restrict_mono_set _ hBΩ
  have hscaled : MemLp h p (m • (μbase.restrict B)) := MemLp.mono_measure hdom hh
  have hs : MemLp h p (m⁻¹ • (m • (μbase.restrict B))) :=
    MemLp.of_measure_le_smul (c := m⁻¹)
      (ENNReal.inv_ne_top.mpr hm0) le_rfl hscaled
  have hcancel : m⁻¹ * m = (1 : ℝ≥0∞) :=
    ENNReal.inv_mul_cancel hm0 hmTop
  rw [smul_smul, hcancel, one_smul] at hs
  exact hs

private theorem cp127_centeredCoordinates_measurableEmbedding
    (K : Representative) (z0 : Circle) (p0 : Complement K) :
    MeasurableEmbedding (kphiNativeCenteredCoordinates K z0 p0) := by
  have he :=
    (MeasurableEquiv.addRight (-kphiNativeChartCenter K z0 p0)).measurableEmbedding.comp
      (kphiNativeActualCE.toHomeomorph.measurableEmbedding.comp
        (complementCoordinates_measurableEmbedding K z0))
  change MeasurableEmbedding (fun p : Complement K =>
    kphiNativeActualCE (complementCoordinates K z0 p) +
      -kphiNativeChartCenter K z0 p0) at he
  change MeasurableEmbedding (fun p : Complement K =>
    kphiNativeActualCE (complementCoordinates K z0 p) -
      kphiNativeChartCenter K z0 p0)
  simpa only [sub_eq_add_neg] using he

/-- The actual centered pullback of the SAME native representative is in L2 on
the actual Euclidean ball. Compact positivity is derived from the genuine
native density; it is not a hypothesis in this statement. -/
private theorem cp127_nativeCoordinates_memLp_ball
    (K : Representative) {nu : ℝ} (hnu : 0 < nu) (z0 : Circle)
    (p0 : Complement K) (Nq : NativeField K)
    (hNq : NativeMemL2 K nu z0 Nq) (R : ℝ) (hR : 0 < R)
    (hpatch : Metric.closedBall (0 : NativeWL1R3) R ⊆
      kphiNativeCenteredPatch K z0 p0) :
    MemLp (fun x => fieldCoordinates K nu z0 Nq (kphiNativePsi K z0 p0 x)) 2
      (volume.restrict (Metric.ball (0 : NativeWL1R3) R)) := by
  let B : Set NativeWL1R3 := Metric.ball 0 R
  let C : Set NativeWL1R3 := Metric.closedBall 0 R
  let w : NativeWL1R3 → ℝ := fun x =>
    nativeConeCoordinateDensity K nu z0 (kphiNativePsi K z0 p0 x)
  have hCΩ : C ⊆ kphiNativeCenteredDomain K z0 p0 := by
    intro x hx
    obtain ⟨p, hp, hpx⟩ := hpatch hx
    rw [← hpx]
    exact kphiNativeCenteredCoordinates_memDomain K z0 p0 p
  have hBΩ : B ⊆ kphiNativeCenteredDomain K z0 p0 :=
    fun _ hx => hCΩ (Metric.ball_subset_closedBall hx)
  have hPsi : ContinuousOn (kphiNativePsi K z0 p0) C := by
    intro x hx
    exact (kphiNativePsi_contMDiffAt K z0 p0 x (hCΩ hx)).continuousAt.continuousWithinAt
  have hw : ContinuousOn w C :=
    (nativeConeCoordinateDensity_contMDiff K hnu.ne' z0).continuous.comp_continuousOn hPsi
  have hC : IsCompact C := isCompact_closedBall (0 : NativeWL1R3) R
  have hCne : C.Nonempty := by
    refine ⟨0, ?_⟩
    simpa only [C, Metric.mem_closedBall, dist_self] using hR.le
  obtain ⟨x0, hx0, hmin⟩ := hC.exists_isMinOn hCne hw
  have hw0 : 0 < w x0 :=
    nativeConeCoordinateDensity_pos K hnu.ne' z0 (kphiNativePsi K z0 p0 x0)
  obtain ⟨c, hc, hmap⟩ := cp127_patchedMeasure_map_centered_nativeDensity K nu z0 p0
  let m : ℝ≥0∞ := (c : ℝ≥0∞) * ENNReal.ofReal (w x0)
  have hm0 : m ≠ 0 :=
    mul_ne_zero (ENNReal.coe_ne_zero.mpr hc.ne')
      (ne_of_gt (ENNReal.ofReal_pos.mpr hw0))
  have hmTop : m ≠ (∞ : ℝ≥0∞) :=
    ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top
  have hJ : ∀ x ∈ B, m ≤ (c : ℝ≥0∞) * ENNReal.ofReal (w x) := by
    intro x hx
    exact mul_le_mul_of_nonneg_left
      (ENNReal.ofReal_le_ofReal (hmin (Metric.ball_subset_closedBall hx)))
      (show (0 : ℝ≥0∞) ≤ (c : ℝ≥0∞) from zero_le)
  have hpull := cp127_memLp_transport_leftInverse
    (cp127_centeredCoordinates_measurableEmbedding K z0 p0)
    (kphiNativePsi_centeredCoordinates K z0 p0) hmap hNq
  exact cp127_memLp_restrict_of_density_lower Metric.isOpen_ball.measurableSet
    hBΩ hm0 hmTop hJ hpull

private def cp127_nativeFrameCoeff
    (K : Representative) (nu : ℝ) (z0 : Circle) (p0 : Complement K)
    (i j : Fin 3) (p : Complement K) : ℝ :=
  patchedConeCoframe K nu z0 p j (kphiNativeCoordinateField K z0 p0 i p)

private theorem cp127_nativeFrameCoeff_continuous
    (K : Representative) {nu : ℝ} (hnu : 0 < nu) (z0 : Circle)
    (p0 : Complement K) (i j : Fin 3) :
    Continuous (cp127_nativeFrameCoeff K nu z0 p0 i j) :=
  ((patchedConeCoframe_contMDiff K hnu.ne' z0 j).comp
    (kphiNativeCoordinateField_contMDiff K z0 p0 i)).continuous

/-- Actual one-form evaluation in the genuine native coframe. -/
private theorem cp127_nativeField_coordinate_eval
    (K : Representative) {nu : ℝ} (hnu : 0 < nu) (z0 : Circle)
    (p0 : Complement K) (Nq : NativeField K) (i : Fin 3) (p : Complement K) :
    (Nq p).2 (kphiNativeCoordinateField K z0 p0 i p) =
      ∑ j : Fin 3, cp127_nativeFrameCoeff K nu z0 p0 i j p •
        fieldCoordinates K nu z0 Nq p j.succ := by
  have hrec := congrArg
    (fun u : ExtendedFiber K p => u.2 (kphiNativeCoordinateField K z0 p0 i p))
    (fiberReconstruct_coordinates K hnu.ne' z0 p (Nq p))
  simpa [fiberReconstruct, cp127_nativeFrameCoeff, fieldCoordinates] using hrec.symm


/-- INTERNAL restricted-measure AEstrong consequence of actual continuity on
one measurable set. This uses only the existing second-countability of the
actual finite-dimensional scalar/color targets in its applications. -/
private theorem cp127_continuousOn_aestronglyMeasurable_restrict
    {E F : Type} [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
    [NormedAddCommGroup F] [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F]
    (μ : Measure E) {s : Set E} (hs : MeasurableSet s)
    (f : E → F) (hf : ContinuousOn f s) :
    AEStronglyMeasurable f (μ.restrict s) := by
  classical
  have hext : Measurable (s.piecewise f (fun _ => 0)) :=
    hf.measurable_piecewise continuous_const.continuousOn hs
  have ha : AEStronglyMeasurable (s.piecewise f (fun _ => 0)) (μ.restrict s) :=
    hext.aemeasurable.aestronglyMeasurable
  exact ha.congr ((ae_restrict_mem hs).mono (fun x hx => by simp [hx]))

private theorem cp127_gaugeFamily_continuousOn_ball
    (K : Representative) (z0 : Circle)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K))
    (hA : ∀ p v, A p v ∈ su2) (hreg : kphiNativeCanonicalRegularity K A)
    (hflat : ∀ p, complementCurvature K A p = 0) (b p0 : Complement K)
    (R : ℝ) (hpatch : Metric.closedBall (0 : NativeWL1R3) R ⊆
      kphiNativeCenteredPatch K z0 p0) :
    ContinuousOn
      (fun q : NativeWL1R3 × NativeWL1HSU2 =>
        (kphiNativeGaugeAction (kphiNativeLocalGaugeMatrix K A hA hreg hflat b p0
          (kphiNativePsi K z0 p0 q.1))).symm q.2)
      (Metric.ball (0 : NativeWL1R3) R ×ˢ Set.univ) := by
  intro q hq
  obtain ⟨p, hp, hpx⟩ := hpatch (Metric.ball_subset_closedBall hq.1)
  have hxΩ : q.1 ∈ kphiNativeCenteredDomain K z0 p0 := by
    rw [← hpx]
    exact kphiNativeCenteredCoordinates_memDomain K z0 p0 p
  have hpPsi : kphiNativePsi K z0 p0 q.1 ∈
      (complementSimplyConnectedOpenCover K).baseSet (kphiNativePatchIndex K p0) := by
    rw [← hpx, kphiNativePsi_centeredCoordinates]
    exact hp
  have houter : ContinuousAt
      (fun z : Complement K × NativeWL1HSU2 =>
        (kphiNativeGaugeAction (kphiNativeLocalGaugeMatrix K A hA hreg hflat b p0
          z.1)).symm z.2)
      (kphiNativePsi K z0 p0 q.1, q.2) :=
    (kphiNativeGaugeAction_symm_local_contMDiffAt K A hA hreg hflat b p0
      (kphiNativePsi K z0 p0 q.1) hpPsi q.2).continuousAt
  have hinner : ContinuousAt
      (fun z : NativeWL1R3 × NativeWL1HSU2 =>
        (kphiNativePsi K z0 p0 z.1, z.2)) q :=
    (((kphiNativePsi_contMDiffAt K z0 p0 q.1 hxΩ).continuousAt.comp
      continuousAt_fst).prodMk continuousAt_snd)
  exact (ContinuousAt.comp'
    (f := fun z : NativeWL1R3 × NativeWL1HSU2 =>
      (kphiNativePsi K z0 p0 z.1, z.2)) houter hinner).continuousWithinAt

/-- The actual ORIGINAL coefficient L2 fact required by contract1498.
Every density lower bound, native-frame bound and gauge continuity input is
derived in this proof. There is no new local-L2 provider premise. -/
private theorem cp127_actualCoefficients_localL2
    (K : Representative) {nu : ℝ} (hnu : 0 < nu) (z0 : Circle)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K))
    (hA : ∀ p v, A p v ∈ su2) (hreg : kphiNativeCanonicalRegularity K A)
    (hflat : ∀ p, complementCurvature K A p = 0) (b p0 : Complement K)
    (Nq : NativeField K) (hNq : NativeMemL2 K nu z0 Nq)
    (R : ℝ) (hR : 0 < R)
    (hpatch : Metric.closedBall (0 : NativeWL1R3) R ⊆
      kphiNativeCenteredPatch K z0 p0) :
    ∀ i : Fin 3,
      AEStronglyMeasurable (kphiNativeCoefficients K z0 A hA hreg hflat b p0 Nq i)
        (volume.restrict (Metric.ball (0 : NativeWL1R3) R)) ∧
      Integrable (fun x => ‖kphiNativeCoefficients K z0 A hA hreg hflat b p0 Nq i x‖ ^ 2)
        (volume.restrict (Metric.ball (0 : NativeWL1R3) R)) := by
  classical
  intro i
  let B : Set NativeWL1R3 := Metric.ball 0 R
  let C : Set NativeWL1R3 := Metric.closedBall 0 R
  let μ : Measure NativeWL1R3 := volume.restrict B
  let f := fun x : NativeWL1R3 =>
    fieldCoordinates K nu z0 Nq (kphiNativePsi K z0 p0 x)
  let T : Fin 3 → NativeWL1R3 → ℝ := fun j x =>
    cp127_nativeFrameCoeff K nu z0 p0 i j (kphiNativePsi K z0 p0 x)
  let v : NativeWL1R3 → NativeWL1HSU2 := fun x => ∑ j : Fin 3, T j x • f x j.succ
  let Γ : NativeWL1R3 × NativeWL1HSU2 → NativeWL1HSU2 := fun q =>
    (kphiNativeGaugeAction (kphiNativeLocalGaugeMatrix K A hA hreg hflat b p0
      (kphiNativePsi K z0 p0 q.1))).symm q.2
  have hB : MeasurableSet B := Metric.isOpen_ball.measurableSet
  have hCΩ : C ⊆ kphiNativeCenteredDomain K z0 p0 := by
    intro x hx
    obtain ⟨p, hp, hpx⟩ := hpatch hx
    rw [← hpx]
    exact kphiNativeCenteredCoordinates_memDomain K z0 p0 p
  have hPsi : ContinuousOn (kphiNativePsi K z0 p0) C := by
    intro x hx
    exact (kphiNativePsi_contMDiffAt K z0 p0 x (hCΩ hx)).continuousAt.continuousWithinAt
  have hTC : ∀ j : Fin 3, ContinuousOn (T j) C := fun j =>
    (cp127_nativeFrameCoeff_continuous K hnu z0 p0 i j).comp_continuousOn hPsi
  have hf : MemLp f 2 μ :=
    cp127_nativeCoordinates_memLp_ball K hnu z0 p0 Nq hNq R hR hpatch
  have hTae : ∀ j : Fin 3, AEStronglyMeasurable (T j) μ := fun j =>
    cp127_continuousOn_aestronglyMeasurable_restrict volume hB (T j)
      ((hTC j).mono Metric.ball_subset_closedBall)
  have hfae : ∀ j : Fin 3, AEStronglyMeasurable (fun x => f x j.succ) μ := fun j =>
    (PiLp.continuous_apply 2 _ j.succ).comp_aestronglyMeasurable hf.aestronglyMeasurable
  have hvae : AEStronglyMeasurable v μ :=
    Finset.aestronglyMeasurable_fun_sum Finset.univ
      (fun j _ => (hTae j).smul (hfae j))
  have hΓC : ContinuousOn Γ (B ×ˢ Set.univ) :=
    cp127_gaugeFamily_continuousOn_ball K z0 A hA hreg hflat b p0 R hpatch
  have hΓext : Measurable ((B ×ˢ Set.univ).piecewise Γ (fun _ => 0)) :=
    hΓC.measurable_piecewise continuous_const.continuousOn (hB.prod MeasurableSet.univ)
  have hjoint : AEMeasurable (fun x => (x, v x)) μ :=
    measurable_id.aemeasurable.prodMk hvae.aemeasurable
  have hgaugeExt : AEStronglyMeasurable
      (fun x => (B ×ˢ Set.univ).piecewise Γ (fun _ => 0) (x, v x)) μ :=
    (hΓext.aemeasurable.comp_aemeasurable' hjoint).aestronglyMeasurable
  have hgauge : AEStronglyMeasurable (fun x => Γ (x, v x)) μ :=
    hgaugeExt.congr ((ae_restrict_mem hB).mono (fun x hx => by simp [hx]))
  have heq : ∀ x ∈ B,
      kphiNativeCoefficients K z0 A hA hreg hflat b p0 Nq i x = Γ (x, v x) := by
    intro x hx
    have hxpatch := hpatch (Metric.ball_subset_closedBall hx)
    have hxΩ := hCΩ (Metric.ball_subset_closedBall hx)
    have hX := kphiNativeCoordinateField_apply_psi K z0 p0 i x hxΩ
    have heval := cp127_nativeField_coordinate_eval K hnu z0 p0 Nq i
      (kphiNativePsi K z0 p0 x)
    simp only [kphiNativeCoefficients, dif_pos hxpatch]
    rw [← hX, heval]
  have hae : AEStronglyMeasurable
      (kphiNativeCoefficients K z0 A hA hreg hflat b p0 Nq i) μ :=
    hgauge.congr ((ae_restrict_mem hB).mono (fun x hx => (heq x hx).symm))
  let M : NativeWL1R3 → ℝ := fun x => ∑ j : Fin 3, ‖T j x‖
  have hMC : ContinuousOn M C := by
    have hsum := ((hTC 0).norm.add ((hTC 1).norm.add (hTC 2).norm))
    have hfun :
        ((fun x : NativeWL1R3 => ‖T 0 x‖) +
          ((fun x : NativeWL1R3 => ‖T 1 x‖) +
            (fun x : NativeWL1R3 => ‖T 2 x‖))) = M := by
      funext x
      simp [M, Fin.sum_univ_succ, Pi.add_apply]
    rw [hfun] at hsum
    exact hsum
  have hC : IsCompact C := isCompact_closedBall (0 : NativeWL1R3) R
  have hCne : C.Nonempty := by
    refine ⟨0, ?_⟩
    simpa only [C, Metric.mem_closedBall, dist_self] using hR.le
  obtain ⟨x0, hx0, hmax⟩ := hC.exists_isMaxOn hCne hMC
  let D : ℝ := M x0
  have hbound : ∀ x ∈ B,
      ‖kphiNativeCoefficients K z0 A hA hreg hflat b p0 Nq i x‖ ≤ D * ‖f x‖ := by
    intro x hx
    calc
      ‖kphiNativeCoefficients K z0 A hA hreg hflat b p0 Nq i x‖ = ‖v x‖ := by
        rw [heq x hx]
        exact (kphiNativeGaugeAction (kphiNativeLocalGaugeMatrix K A hA hreg hflat b p0
          (kphiNativePsi K z0 p0 x))).symm.norm_map (v x)
      _ ≤ ∑ j : Fin 3, ‖T j x • f x j.succ‖ := norm_sum_le _ _
      _ = ∑ j : Fin 3, ‖T j x‖ * ‖f x j.succ‖ := by simp only [norm_smul]
      _ ≤ ∑ j : Fin 3, ‖T j x‖ * ‖f x‖ := by
        exact Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left
          (PiLp.norm_apply_le (f x) j.succ) (norm_nonneg _))
      _ = M x * ‖f x‖ := by simp only [M, Finset.sum_mul]
      _ ≤ D * ‖f x‖ := mul_le_mul_of_nonneg_right
        (hmax (Metric.ball_subset_closedBall hx)) (norm_nonneg _)
  have hmajor : MemLp (fun x => D * ‖f x‖) 2 μ := hf.norm.const_mul D
  have hL2 : MemLp (kphiNativeCoefficients K z0 A hA hreg hflat b p0 Nq i) 2 μ :=
    hmajor.mono' hae ((ae_restrict_mem hB).mono (fun x hx => hbound x hx))
  exact ⟨hL2.aestronglyMeasurable,
    (memLp_two_iff_integrable_sq_norm hL2.aestronglyMeasurable).mp hL2⟩



/-- Internal map-integral identity with a genuine measurable left inverse.
The original native application supplies the actual centered chart and Ψ. -/
private theorem kphiNativeIntegral_leftInverse
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (κ : X → Y) (ψ : Y → X)
    (hκ : Measurable κ) (hψ : Measurable ψ) (hInv : Function.LeftInverse ψ κ)
    (F : X → ℝ) (hF : Integrable F μ) :
    (∫ p, F p ∂μ) = ∫ x, F (ψ x) ∂Measure.map κ μ := by
  have hback : Measure.map ψ (Measure.map κ μ) = μ := by
    calc
      Measure.map ψ (Measure.map κ μ) = Measure.map (ψ ∘ κ) μ :=
        Measure.map_map hψ hκ
      _ = μ := by
        rw [show ψ ∘ κ = id from funext hInv, Measure.map_id]
  have hQ : Measure.QuasiMeasurePreserving ψ (Measure.map κ μ) μ := by
    simpa only [hback] using hψ.quasiMeasurePreserving (Measure.map κ μ)
  have hAS : AEStronglyMeasurable (fun x => F (ψ x)) (Measure.map κ μ) :=
    hF.aestronglyMeasurable.comp_quasiMeasurePreserving hQ
  symm
  rw [integral_map hκ.aemeasurable hAS]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun p => congrArg F (hInv p))

/-- Internal actual-model density calculation. Neither hMap nor hPoint is a
new original premise: the actual M2 and actual β/M7 outputs discharge them. -/
private theorem kphiNativeIntegral_density_residual
    (K : Representative) (nu : ℝ) (z0 : Circle) (p0 : Complement K)
    (J : NativeWL1R3 → ℝ) (hJ : Measurable J) (hJnn : ∀ x, 0 ≤ J x)
    (hMap : Measure.map (kphiNativeCenteredCoordinates K z0 p0)
      (patchedConeMeasure K nu) =
      ((volume : Measure NativeWL1R3).withDensity
        (fun x => ENNReal.ofReal (J x))).restrict
          (kphiNativeCenteredDomain K z0 p0 : Set NativeWL1R3))
    (F : Complement K → ℝ) (hF : Integrable F (patchedConeMeasure K nu))
    (hFzero : (∫ p, F p ∂patchedConeMeasure K nu) = 0)
    (res : NativeWL1R3 → ℝ)
    (hPoint : ∀ x ∈ kphiNativeCenteredDomain K z0 p0,
      J x * F (kphiNativePsi K z0 p0 x) = -res x) :
    (∫ x in (kphiNativeCenteredDomain K z0 p0 : Set NativeWL1R3), res x) = 0 := by
  let Ω : Set NativeWL1R3 := kphiNativeCenteredDomain K z0 p0
  have hΩ : MeasurableSet Ω := (kphiNativeCenteredDomain K z0 p0).isOpen.measurableSet
  have hW : Measurable (fun x => ENNReal.ofReal (J x)) :=
    ENNReal.measurable_ofReal.comp hJ
  have hWtop : ∀ᵐ x ∂(volume : Measure NativeWL1R3).restrict Ω,
      ENNReal.ofReal (J x) < (∞ : ℝ≥0∞) := by
    exact Filter.Eventually.of_forall (fun x => by simp)
  have hChange : (∫ p, F p ∂patchedConeMeasure K nu) =
      ∫ x in Ω, J x * F (kphiNativePsi K z0 p0 x) := by
    calc
      (∫ p, F p ∂patchedConeMeasure K nu) =
          ∫ x, F (kphiNativePsi K z0 p0 x) ∂
            Measure.map (kphiNativeCenteredCoordinates K z0 p0)
              (patchedConeMeasure K nu) :=
        kphiNativeIntegral_leftInverse (patchedConeMeasure K nu)
          (kphiNativeCenteredCoordinates K z0 p0) (kphiNativePsi K z0 p0)
          (kphiNativeCenteredCoordinates_measurable K z0 p0)
          (kphiNativePsi_measurable K z0 p0)
          (kphiNativePsi_centeredCoordinates K z0 p0) F hF
      _ = ∫ x in Ω, F (kphiNativePsi K z0 p0 x) ∂
          (volume : Measure NativeWL1R3).withDensity
            (fun x => ENNReal.ofReal (J x)) := by rw [hMap]
      _ = ∫ x in Ω, (ENNReal.ofReal (J x)).toReal •
          F (kphiNativePsi K z0 p0 x) :=
        setIntegral_withDensity_eq_setIntegral_toReal_smul₀
          hW.aemeasurable hWtop _ hΩ
      _ = ∫ x in Ω, J x * F (kphiNativePsi K z0 p0 x) := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall (fun x => by
          simp only [ENNReal.toReal_ofReal (hJnn x), smul_eq_mul])
  have hneg : -(∫ x in Ω, res x) = 0 := by
    calc
      -(∫ x in Ω, res x) = ∫ x in Ω, -res x := (integral_neg _).symm
      _ = ∫ x in Ω, J x * F (kphiNativePsi K z0 p0 x) := by
        apply integral_congr_ae
        filter_upwards [ae_restrict_mem hΩ] with x hx
        exact (hPoint x hx).symm
      _ = ∫ p, F p ∂patchedConeMeasure K nu := hChange.symm
      _ = 0 := hFzero
  exact neg_eq_zero.mp hneg

private theorem kphiNativeSetIntegral_eq_ball
    (Ω : Set NativeWL1R3) (hΩ : MeasurableSet Ω) (R : ℝ)
    (hB : Metric.ball (0 : NativeWL1R3) R ⊆ Ω)
    (f : NativeWL1R3 → ℝ)
    (hzero : ∀ x, x ∉ Metric.ball (0 : NativeWL1R3) R → f x = 0) :
    (∫ x in Ω, f x) = ∫ x in Metric.ball (0 : NativeWL1R3) R, f x := by
  rw [← integral_indicator hΩ, ← integral_indicator measurableSet_ball]
  apply integral_congr_ae
  filter_upwards [] with x
  by_cases hxB : x ∈ Metric.ball (0 : NativeWL1R3) R
  · rw [Set.indicator_of_mem (hB hxB), Set.indicator_of_mem hxB]
  · rw [Set.indicator_of_notMem hxB]
    by_cases hxΩ : x ∈ Ω
    · rw [Set.indicator_of_mem hxΩ, hzero x hxB]
    · rw [Set.indicator_of_notMem hxΩ]


private theorem kphiNativeTest_tsupport_subset
    (K : Representative) (nu : ℝ) (z0 : Circle)
    (β : ConeSmoothOneForm K NativeWL1HSU2)
    (C : Set (Complement K)) (hC : IsCompact C)
    (hβ : ∀ p, p ∉ C → β p = 0) :
    tsupport (fieldCoordinates K nu z0 (smoothNativeField K (0, β))) ⊆ C := by
  apply closure_minimal _ hC.isClosed
  intro p hp
  by_contra hpC
  apply hp
  simp [fieldCoordinates, smoothNativeField, fiberCoordinates, hβ p hpC]

private theorem kphiNativeHodgeTest_zero_off_compact
    (K : Representative) {nu : ℝ} (hnu : 0 < nu) (z0 : Circle)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K))
    (hA : ∀ p v, A p v ∈ su2)
    (hreg : kphiNativeCanonicalRegularity K A)
    (Nq : NativeField K) (β : ConeSmoothOneForm K NativeWL1HSU2)
    (C : Set (Complement K)) (hC : IsCompact C)
    (hβ : ∀ p, p ∉ C → β p = 0) (p : Complement K) (hp : p ∉ C) :
    let cov := hilbertNativeAdjointConnection (𝓡 3) A hA
    ∑ k : Fin 3, inner ℝ ((Nq p).2 (patchedConeFrame K nu z0 p k))
      (nativeSmoothD1 cov β p
        (patchedConeFrame K nu z0 p (coneHodgeFirst k))
        (patchedConeFrame K nu z0 p (coneHodgeSecond k))) = 0 := by
  let cov := hilbertNativeAdjointConnection (𝓡 3) A hA
  let hcov := hilbertNativeAdjointConnection_contMDiff (𝓡 3) A hA hreg
  let W : ExtendedFiber K p :=
    ((nativeConeExtendedHessian K hnu.ne' z0 A hA hreg (0, β)).1 p,
     (nativeConeExtendedHessian K hnu.ne' z0 A hA hreg (0, β)).2 p)
  have hnot : p ∉ tsupport (fun q => fiberCoordinates K nu z0 q
      ((nativeConeExtendedHessian K hnu.ne' z0 A hA hreg (0, β)).1 q,
       (nativeConeExtendedHessian K hnu.ne' z0 A hA hreg (0, β)).2 q)) := by
    intro hmem
    exact hp ((kphiNativeTest_tsupport_subset K nu z0 β C hC hβ)
      ((nativeConeExtendedHessian_tsupport K hnu.ne' z0 A hA hreg (0, β)) hmem))
  have hcoords : fiberCoordinates K nu z0 p W = 0 := by
    have hzero := image_eq_zero_of_notMem_tsupport hnot
    exact hzero
  have hW : W = 0 := by
    calc
      W = fiberReconstruct K nu z0 p (fiberCoordinates K nu z0 p W) :=
        (fiberReconstruct_coordinates K hnu.ne' z0 p W).symm
      _ = 0 := by rw [hcoords]; simp [fiberReconstruct]
  have hHodge : nativeSmoothHodgeD1 K hnu.ne' z0 cov hcov β p = 0 := by
    have hsnd : W.2 = (0 : NativeOneForm K p) := congrArg Prod.snd hW
    simpa only [W, nativeConeExtendedHessian, coneSmoothExtendedHessian_apply,
      map_zero, neg_zero, zero_add] using hsnd
  dsimp only
  rw [← kphiNativeHodgeD1_pairing_nativeFrame K hnu.ne' z0 cov hcov p (Nq p).2 β]
  rw [hHodge, coloredCometric_frame K hnu.ne']
  simp

private def kphiNativeCurlResidual (a : Fin 3 → NativeWL1R3 → NativeWL1HSU2)
    (φ : NativeWL1R3 → ℝ) (v : NativeWL1HSU2) (i j : Fin 3) : NativeWL1R3 → ℝ :=
  fun x => inner ℝ (a j x) v *
      fderiv ℝ φ x ((EuclideanSpace.basisFun (𝕜 := ℝ) (ι := Fin 3)) i) -
    inner ℝ (a i x) v *
      fderiv ℝ φ x ((EuclideanSpace.basisFun (𝕜 := ℝ) (ι := Fin 3)) j)

private theorem kphiNativeCurlResidual_zero_off_ball
    (R : ℝ) (a : Fin 3 → NativeWL1R3 → NativeWL1HSU2)
    (φ : NativeWL1R3 → ℝ) (v : NativeWL1HSU2) (i j : Fin 3)
    (hsupp : tsupport φ ⊆ Metric.ball (0 : NativeWL1R3) R)
    (x : NativeWL1R3) (hx : x ∉ Metric.ball (0 : NativeWL1R3) R) :
    kphiNativeCurlResidual a φ v i j x = 0 := by
  have hxφ : x ∉ tsupport φ := fun hxφ => hx (hsupp hxφ)
  have hzero : φ =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) :=
    notMem_tsupport_iff_eventuallyEq.mp hxφ
  have hD : fderiv ℝ φ x = 0 := by
    calc
      fderiv ℝ φ x = fderiv ℝ (fun _ : NativeWL1R3 => (0 : ℝ)) x := hzero.fderiv_eq
      _ = 0 := by simp
  simp only [kphiNativeCurlResidual, hD, zero_apply, mul_zero, sub_self]


-- Actual raw-frame, Gram, signed determinant and constant ratio.
private def cp127_actualNativeCoordinateMatrix
    (K : Representative) (nu : ℝ) (z0 : Circle) (p0 p : Complement K) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  fun a i => patchedConeCoframe K nu z0 p a
    (kphiNativeCoordinateField K z0 p0 i p)

private theorem cp127_actualNativeCoordinateMatrix_atPsi
    (K : Representative) (nu : ℝ) (z0 : Circle) (p0 : Complement K)
    (x : NativeWL1R3) (hx : x ∈ kphiNativeCenteredDomain K z0 p0)
    (a i : Fin 3) :
    cp127_actualNativeCoordinateMatrix K nu z0 p0 (kphiNativePsi K z0 p0 x) a i =
      patchedConeCoframe K nu z0 (kphiNativePsi K z0 p0 x) a
        (kphiNativeCoordinateVector K z0 p0 i x) := by
  dsimp [cp127_actualNativeCoordinateMatrix]
  rw [kphiNativeCoordinateField_apply_psi K z0 p0 i x hx]

/-- This is the exact T^t T identity in the ACTUAL coordinate vectors.
It is not yet the raw-coordinate S^t G_raw S identity. -/
private theorem cp127_actualNativeCoordinateMatrix_gram
    (K : Representative) {nu : ℝ} (hnu : nu ≠ 0)
    (z0 : Circle) (p0 p : Complement K) :
    (cp127_actualNativeCoordinateMatrix K nu z0 p0 p).transpose *
        cp127_actualNativeCoordinateMatrix K nu z0 p0 p =
      fun i j => patchedConeInner K nu p
        (kphiNativeCoordinateField K z0 p0 i p)
        (kphiNativeCoordinateField K z0 p0 j p) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply,
    cp127_actualNativeCoordinateMatrix]
  exact (patchedConeInner_eq_coframe_sum K hnu z0 p _ _).symm

private theorem cp127_actualNativeCoordinateMatrix_entry_contMDiff
    (K : Representative) {nu : ℝ} (hnu : nu ≠ 0)
    (z0 : Circle) (p0 : Complement K) (a i : Fin 3) :
    ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞
      (fun p => cp127_actualNativeCoordinateMatrix K nu z0 p0 p a i) := by
  exact (patchedConeCoframe_contMDiff K hnu z0 a).comp
    (kphiNativeCoordinateField_contMDiff K z0 p0 i)

private theorem cp127_actualNativeCoordinateMatrix_det_contMDiff
    (K : Representative) {nu : ℝ} (hnu : nu ≠ 0)
    (z0 : Circle) (p0 : Complement K) :
    ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞
      (fun p => kphiNativeDet3 (cp127_actualNativeCoordinateMatrix K nu z0 p0 p)) := by
  let h := fun a i => cp127_actualNativeCoordinateMatrix_entry_contMDiff
    K hnu z0 p0 a i
  exact
    (((h 0 0).mul (((h 1 1).mul (h 2 2)).sub ((h 1 2).mul (h 2 1)))).sub
      ((h 0 1).mul (((h 1 0).mul (h 2 2)).sub ((h 1 2).mul (h 2 0))))).add
      ((h 0 2).mul (((h 1 0).mul (h 2 1)).sub ((h 1 1).mul (h 2 0))))

/-- c is the internally chosen NNReal Haar multiplier from
cp127_patchedMeasure_map_centered_nativeDensity; J is not set to one. -/
private def cp127_actualCenteredDensity
    (K : Representative) (nu : ℝ) (z0 : Circle) (p0 : Complement K)
    (c : ℝ≥0) (x : NativeWL1R3) : ℝ :=
  (c : ℝ) * nativeConeCoordinateDensity K nu z0 (kphiNativePsi K z0 p0 x)

private theorem cp127_actualCenteredDensity_pos
    (K : Representative) {nu : ℝ} (hnu : nu ≠ 0)
    (z0 : Circle) (p0 : Complement K)
    (c : ℝ≥0) (hc : 0 < c) (x : NativeWL1R3) :
    0 < cp127_actualCenteredDensity K nu z0 p0 c x := by
  exact mul_pos (by exact_mod_cast hc)
    (nativeConeCoordinateDensity_pos K hnu z0 _)

private def cp127_actualSignedRatio
    (K : Representative) (nu : ℝ) (z0 : Circle) (p0 : Complement K)
    (c : ℝ≥0) (x : NativeWL1R3) : ℝ :=
  kphiNativeDet3
      (cp127_actualNativeCoordinateMatrix K nu z0 p0 (kphiNativePsi K z0 p0 x)) /
    cp127_actualCenteredDensity K nu z0 p0 c x

private theorem cp127_actualSignedRatio_continuousAt
    (K : Representative) {nu : ℝ} (hnu : nu ≠ 0)
    (z0 : Circle) (p0 : Complement K)
    (c : ℝ≥0) (hc : 0 < c)
    (x : NativeWL1R3) (hx : x ∈ kphiNativeCenteredDomain K z0 p0) :
    ContinuousAt (cp127_actualSignedRatio K nu z0 p0 c) x := by
  have hd := (cp127_actualNativeCoordinateMatrix_det_contMDiff K hnu z0 p0).continuous
  have hr := (nativeConeCoordinateDensity_contMDiff K hnu z0).continuous
  have hcR : (c : ℝ) ≠ 0 := ne_of_gt (by exact_mod_cast hc)
  have hq : Continuous (fun p : Complement K =>
      kphiNativeDet3 (cp127_actualNativeCoordinateMatrix K nu z0 p0 p) /
        ((c : ℝ) * nativeConeCoordinateDensity K nu z0 p)) :=
    hd.div (continuous_const.mul hr)
      (fun p => mul_ne_zero hcR (ne_of_gt (nativeConeCoordinateDensity_pos K hnu z0 p)))
  exact hq.continuousAt.comp (kphiNativePsi_contMDiffAt K z0 p0 x hx).continuousAt

/-- The actual native cyclic cofactor contraction, with the existing Hodge
index constants.  It fixes the orientation used by the concrete minor test. -/
private theorem cp127_nativeCofactor_scalar
    (T : Fin 3 → Fin 3 → ℝ) (i j l : Fin 3) :
    (∑ k : Fin 3, T k l *
      (T (coneHodgeFirst k) i * T (coneHodgeSecond k) j -
       T (coneHodgeFirst k) j * T (coneHodgeSecond k) i)) =
      kphiNativeDet3 T * kphiNativeEpsilon3 i j l := by
  fin_cases i <;> fin_cases j <;> fin_cases l <;>
    simp [Fin.sum_univ_succ, coneHodgeFirst, coneHodgeSecond,
      kphiNativeDet3, kphiNativeEpsilon3] <;> ring

/-- ACTUAL M5, with c_i = mfderiv psi e_i, no c_i=F_i substitution.
For w=phi/J this is beta(c_l)=(phi*Delta/J)*epsilon_ijl*s.
No constancy of Delta/J is assumed or concluded. -/
private theorem cp127_actualMinor_coordinateValue
    (K : Representative) (nu : ℝ) (z0 : Circle) (p0 : Complement K)
    (x : NativeWL1R3) (hx : x ∈ kphiNativeCenteredDomain K z0 p0)
    (w : ℝ) (s : HilbertSU2) (i j l : Fin 3) :
    kphiNativeCoordinateMinorAt K nu z0 (kphiNativePsi K z0 p0 x)
      (fun m => kphiNativeCoordinateVector K z0 p0 m x) w s i j
      (kphiNativeCoordinateVector K z0 p0 l x) =
      (w *
        kphiNativeDet3
          (cp127_actualNativeCoordinateMatrix K nu z0 p0 (kphiNativePsi K z0 p0 x)) *
        kphiNativeEpsilon3 i j l) • s := by
  rw [kphiNativeCoordinateMinorAt_apply]
  rw [← kphiNativeCoordinateField_apply_psi K z0 p0 i x hx,
      ← kphiNativeCoordinateField_apply_psi K z0 p0 j x hx,
      ← kphiNativeCoordinateField_apply_psi K z0 p0 l x hx]
  let T := cp127_actualNativeCoordinateMatrix K nu z0 p0 (kphiNativePsi K z0 p0 x)
  change (∑ k : Fin 3, T k l •
    ((w * (T (coneHodgeFirst k) i * T (coneHodgeSecond k) j -
      T (coneHodgeFirst k) j * T (coneHodgeSecond k) i)) • s)) = _
  simp only [smul_smul, ← Finset.sum_smul]
  congr 1
  calc
    (∑ k : Fin 3, T k l *
      (w * (T (coneHodgeFirst k) i * T (coneHodgeSecond k) j -
        T (coneHodgeFirst k) j * T (coneHodgeSecond k) i))) =
      w * ∑ k : Fin 3, T k l *
        (T (coneHodgeFirst k) i * T (coneHodgeSecond k) j -
         T (coneHodgeFirst k) j * T (coneHodgeSecond k) i) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      ring
    _ = w * (kphiNativeDet3 T * kphiNativeEpsilon3 i j l) := by
      rw [cp127_nativeCofactor_scalar T i j l]
    _ = _ := by ring

/-- ACTUAL chart application of the native D1 formula.  The only remaining
terms are actual covariant derivatives of beta evaluated on the actual X_i.
No hD1 provider or derivative identity is assumed. -/
private theorem cp127_actualD1_coordinateKoszul
    (K : Representative) (z0 : Circle) (p0 : Complement K)
    (cov : CovariantDerivative (𝓡 3) HilbertSU2
      (Bundle.Trivial (Complement K) HilbertSU2))
    (β : ConeSmoothOneForm K HilbertSU2)
    (x : NativeWL1R3) (hx : x ∈ kphiNativeCenteredDomain K z0 p0)
    (m n : Fin 3) :
    nativeSmoothD1 cov β (kphiNativePsi K z0 p0 x)
      (kphiNativeCoordinateVector K z0 p0 m x)
      (kphiNativeCoordinateVector K z0 p0 n x) =
      cov (fun p => β p (kphiNativeCoordinateField K z0 p0 n p))
        (kphiNativePsi K z0 p0 x) (kphiNativeCoordinateVector K z0 p0 m x) -
      cov (fun p => β p (kphiNativeCoordinateField K z0 p0 m p))
        (kphiNativePsi K z0 p0 x) (kphiNativeCoordinateVector K z0 p0 n x) := by
  let q : Complement K := kphiNativePsi K z0 p0 x
  let E := TangentSpace (𝓡 3) q
  let F : E → E → HilbertSU2 := fun u v => nativeSmoothD1 cov β q u v
  let G : E → E → HilbertSU2 := fun u v =>
    cov (fun p => β p (kphiNativeCoordinateField K z0 p0 n p)) q u -
    cov (fun p => β p (kphiNativeCoordinateField K z0 p0 m p)) q v
  have hm : (kphiNativeCoordinateField K z0 p0 m q : E) =
      kphiNativeCoordinateVector K z0 p0 m x :=
    kphiNativeCoordinateField_apply_psi K z0 p0 m x hx
  have hn : (kphiNativeCoordinateField K z0 p0 n q : E) =
      kphiNativeCoordinateVector K z0 p0 n x :=
    kphiNativeCoordinateField_apply_psi K z0 p0 n x hx
  have h : F (kphiNativeCoordinateField K z0 p0 m q)
      (kphiNativeCoordinateField K z0 p0 n q) =
      G (kphiNativeCoordinateField K z0 p0 m q)
        (kphiNativeCoordinateField K z0 p0 n q) :=
    kphiNativeD1_onCommutingFields K cov β
      (p := q) (X := kphiNativeCoordinateField K z0 p0 m)
      (Y := kphiNativeCoordinateField K z0 p0 n)
      (kphiNativeCoordinateField_mdifferentiableAt K z0 p0 m q)
      (kphiNativeCoordinateField_mdifferentiableAt K z0 p0 n q)
      (kphiNativeCoordinateField_mlieBracket K z0 p0 m n q)
  exact (congrArg₂ F hm.symm hn.symm).trans (h.trans (congrArg₂ G hm hn))

/-- Signed determinant covariance now bound to the actual native X_i, original
coframe and original Hilbert pairing.  Alternation is an ordinary tensor input
here, discharged internally for nativeSmoothD1 by the following specialization. -/
private theorem cp127_actualAlternatingCoordinatePairing
    (K : Representative) {nu : ℝ} (hnu : nu ≠ 0)
    (z0 : Circle) (p0 p : Complement K)
    (α : NativeOneForm K p)
    (W : TangentSpace (𝓡 3) p →L[ℝ] TangentSpace (𝓡 3) p →L[ℝ] HilbertSU2)
    (hself : ∀ u, W u u = 0)
    (hanti : ∀ u v, W u v = -W v u) :
    kphiNativeDet3 (cp127_actualNativeCoordinateMatrix K nu z0 p0 p) *
        coloredCometric K nu z0 p α (patchedConeHodgeTwo K nu z0 p W) =
      inner ℝ (α (kphiNativeCoordinateField K z0 p0 0 p))
        (W (kphiNativeCoordinateField K z0 p0 1 p) (kphiNativeCoordinateField K z0 p0 2 p)) +
      inner ℝ (α (kphiNativeCoordinateField K z0 p0 1 p))
        (W (kphiNativeCoordinateField K z0 p0 2 p) (kphiNativeCoordinateField K z0 p0 0 p)) +
      inner ℝ (α (kphiNativeCoordinateField K z0 p0 2 p))
        (W (kphiNativeCoordinateField K z0 p0 0 p) (kphiNativeCoordinateField K z0 p0 1 p)) := by
  let F : Fin 3 → TangentSpace (𝓡 3) p := patchedConeFrame K nu z0 p
  let X : Fin 3 → TangentSpace (𝓡 3) p := fun i => kphiNativeCoordinateField K z0 p0 i p
  let T : Fin 3 → Fin 3 → ℝ := cp127_actualNativeCoordinateMatrix K nu z0 p0 p
  let P : Fin 3 → HilbertSU2 := fun a => α (F a)
  let Q : Fin 3 → HilbertSU2 := ![W (F 1) (F 2), W (F 2) (F 0), W (F 0) (F 1)]
  have hX (l : Fin 3) :
      T 0 l • F 0 + T 1 l • F 1 + T 2 l • F 2 = X l := by
    have h := patchedConeFrame_expansion K hnu z0 p (X l)
    change (∑ a : Fin 3, T a l • F a) = X l at h
    simpa [Fin.sum_univ_succ, add_assoc] using h
  have hOne (l : Fin 3) : kphiNativeAlgebraOne T P l = α (X l) := by
    simpa only [map_add, map_smul, kphiNativeAlgebraOne, P] using congrArg α (hX l)
  have hfinite (a0 a1 a2 b0 b1 b2 : ℝ) (u v w : HilbertSU2) :
      b0 • (a0 • (0 : HilbertSU2) + a1 • (-w) + a2 • v) +
      b1 • (a0 • w + a1 • (0 : HilbertSU2) + a2 • (-u)) +
      b2 • (a0 • (-v) + a1 • u + a2 • (0 : HilbertSU2)) =
      (a1 * b2 - a2 * b1) • u + (a2 * b0 - a0 * b2) • v +
        (a0 * b1 - a1 * b0) • w := by
    simp only [sub_smul]
    simp only [smul_add, smul_smul, smul_zero, smul_neg, sub_eq_add_neg,
      add_zero, mul_comm, add_comm, add_left_comm, add_assoc]
  have hTwo (m n : Fin 3) : kphiNativeAlgebraTwo T Q m n = W (X m) (X n) := by
    symm
    rw [← hX m, ← hX n]
    simp only [map_add, map_smul, add_apply, smul_apply]
    rw [hself (F 0), hself (F 1), hself (F 2),
      hanti (F 0) (F 2), hanti (F 1) (F 0), hanti (F 2) (F 1)]
    simpa [kphiNativeAlgebraTwo, Q] using
      hfinite (T 0 m) (T 1 m) (T 2 m) (T 0 n) (T 1 n) (T 2 n)
        (W (F 1) (F 2)) (W (F 2) (F 0)) (W (F 0) (F 1))
  have hframe : coloredCometric K nu z0 p α (patchedConeHodgeTwo K nu z0 p W) =
      inner ℝ (P 0) (Q 0) + inner ℝ (P 1) (Q 1) + inner ℝ (P 2) (Q 2) := by
    rw [coloredCometric_frame K hnu]
    simp [patchedConeHodgeTwo_frame K hnu, Fin.sum_univ_succ,
      coneHodgeFirst, coneHodgeSecond, P, Q, F, add_assoc]
  have hpoly := kphiNativeAlternatingContraction_det T P Q
  rw [hOne 0, hOne 1, hOne 2, hTwo 1 2, hTwo 2 0, hTwo 0 1] at hpoly
  rw [hframe]
  exact hpoly.symm

private theorem cp127_actualD1_alternatingCoordinatePairing
    (K : Representative) {nu : ℝ} (hnu : nu ≠ 0)
    (z0 : Circle) (p0 p : Complement K)
    (cov : CovariantDerivative (𝓡 3) HilbertSU2
      (Bundle.Trivial (Complement K) HilbertSU2))
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative cov ∞)
    (α : NativeOneForm K p) (β : ConeSmoothOneForm K HilbertSU2) :
    kphiNativeDet3 (cp127_actualNativeCoordinateMatrix K nu z0 p0 p) *
        coloredCometric K nu z0 p α (nativeSmoothHodgeD1 K hnu z0 cov hcov β p) =
      inner ℝ (α (kphiNativeCoordinateField K z0 p0 0 p))
        (nativeSmoothD1 cov β p (kphiNativeCoordinateField K z0 p0 1 p)
          (kphiNativeCoordinateField K z0 p0 2 p)) +
      inner ℝ (α (kphiNativeCoordinateField K z0 p0 1 p))
        (nativeSmoothD1 cov β p (kphiNativeCoordinateField K z0 p0 2 p)
          (kphiNativeCoordinateField K z0 p0 0 p)) +
      inner ℝ (α (kphiNativeCoordinateField K z0 p0 2 p))
        (nativeSmoothD1 cov β p (kphiNativeCoordinateField K z0 p0 0 p)
          (kphiNativeCoordinateField K z0 p0 1 p)) := by
  change kphiNativeDet3 (cp127_actualNativeCoordinateMatrix K nu z0 p0 p) *
    coloredCometric K nu z0 p α
      (patchedConeHodgeTwo K nu z0 p (nativeSmoothD1 cov β p)) = _
  apply cp127_actualAlternatingCoordinatePairing K hnu z0 p0 p α (nativeSmoothD1 cov β p)
  · intro u
    change nativeCovariantExteriorDerivative cov β
      ((nativeSmoothOneForm_evaluation_contMDiff β).mdifferentiable (by simp)) p u u = 0
    exact nativeCovariantExteriorDerivative_self cov β _ p u
  · exact nativeSmoothD1_antisymm cov β p

/- The following actual raw-frame bridge uses only the original raw coordinate
derivative, its public injectivity/right-inverse, and the centered actual CE. -/
private theorem cp127_actualCenteredDerivative
    (K : Representative) (z0 : Circle) (p0 p : Complement K) :
    mfderiv (𝓡 3) 𝓘(ℝ, NativeWL1R3)
        (kphiNativeCenteredCoordinates K z0 p0) p =
      kphiNativeActualCE.toContinuousLinearMap.comp
        (mvfderiv (𝓡 3) (complementCoordinates K z0) p) := by
  let F : NativeChartR3 → NativeWL1R3 :=
    fun r => kphiNativeActualCE r - kphiNativeChartCenter K z0 p0
  have ho : HasFDerivAt F kphiNativeActualCE.toContinuousLinearMap
      (complementCoordinates K z0 p) :=
    kphiNativeActualCE.toContinuousLinearMap.hasFDerivAt.sub_const _
  have hi : MDifferentiableAt (𝓡 3) 𝓘(ℝ, NativeChartR3)
      (complementCoordinates K z0) p :=
    (complementCoordinates_contMDiff K z0).mdifferentiableAt (by simp)
  have h := ho.hasMFDerivAt.comp p hi.hasMFDerivAt
  change mfderiv (𝓡 3) 𝓘(ℝ, NativeWL1R3)
      (F ∘ complementCoordinates K z0) p =
    kphiNativeActualCE.toContinuousLinearMap.comp
      (mfderiv (𝓡 3) 𝓘(ℝ, NativeChartR3) (complementCoordinates K z0) p)
  exact h.mfderiv

private theorem cp127_actualCenteredDerivative_coordinateField
    (K : Representative) (z0 : Circle) (p0 p : Complement K) (i : Fin 3) :
    mfderiv (𝓡 3) 𝓘(ℝ, NativeWL1R3)
      (kphiNativeCenteredCoordinates K z0 p0) p
      (kphiNativeCoordinateField K z0 p0 i p) =
      (EuclideanSpace.basisFun (𝕜 := ℝ) (ι := Fin 3)) i := by
  exact congrArg
    (fun f : NativeWL1R3 →L[ℝ] NativeWL1R3 =>
      f ((EuclideanSpace.basisFun (𝕜 := ℝ) (ι := Fin 3)) i))
    (kphiNativeCoordinateDerivative_inverse_pair K z0 p0 p).1

private theorem cp127_actualCoordinateField_rawFrame
    (K : Representative) (z0 : Circle) (p0 p : Complement K) (i : Fin 3) :
    kphiNativeCoordinateField K z0 p0 i p =
      complementCoordinateFrame K z0 p
        (kphiNativeActualCE.symm
          ((EuclideanSpace.basisFun (𝕜 := ℝ) (ι := Fin 3)) i)) := by
  apply complementCoordinateDerivative_injective K z0 p
  rw [complementCoordinateFrame_velocity]
  apply kphiNativeActualCE.injective
  rw [ContinuousLinearEquiv.apply_symm_apply]
  have h := cp127_actualCenteredDerivative_coordinateField K z0 p0 p i
  rw [cp127_actualCenteredDerivative K z0 p0 p] at h
  exact h

/-- S is the matrix of the ACTUAL fixed CE inverse in the raw Pi basis and
the original Euclidean basis; it is independent of p. -/
private def cp127_actualRawInverseMatrix : Matrix (Fin 3) (Fin 3) ℝ :=
  fun k i => (kphiNativeActualCE.symm
    ((EuclideanSpace.basisFun (𝕜 := ℝ) (ι := Fin 3)) i)) k

private theorem cp127_actualCoordinateField_rawExpansion
    (K : Representative) (z0 : Circle) (p0 p : Complement K) (i : Fin 3) :
    kphiNativeCoordinateField K z0 p0 i p =
      ∑ k : Fin 3, cp127_actualRawInverseMatrix k i •
        complementCoordinateFrame K z0 p (Pi.single k 1) := by
  rw [cp127_actualCoordinateField_rawFrame K z0 p0 p i]
  let r := kphiNativeActualCE.symm
    ((EuclideanSpace.basisFun (𝕜 := ℝ) (ι := Fin 3)) i)
  have hr : (∑ k : Fin 3, r k • Pi.single k 1) = r := by
    ext k
    fin_cases k <;> simp [Fin.sum_univ_succ]
  calc
    complementCoordinateFrame K z0 p r =
        complementCoordinateFrame K z0 p (∑ k : Fin 3, r k • Pi.single k 1) := by rw [hr]
    _ = _ := by simp only [map_sum, map_smul, cp127_actualRawInverseMatrix, r]

private def cp127_actualRawCoframeMatrix
    (K : Representative) (nu : ℝ) (z0 : Circle) (p : Complement K) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  fun a k => patchedConeCoframe K nu z0 p a
    (complementCoordinateFrame K z0 p (Pi.single k 1))

private theorem cp127_actualNativeCoordinateMatrix_eq_raw_mul
    (K : Representative) (nu : ℝ) (z0 : Circle) (p0 p : Complement K) :
    cp127_actualNativeCoordinateMatrix K nu z0 p0 p =
      cp127_actualRawCoframeMatrix K nu z0 p * cp127_actualRawInverseMatrix := by
  ext a i
  dsimp [cp127_actualNativeCoordinateMatrix]
  rw [cp127_actualCoordinateField_rawExpansion K z0 p0 p i]
  simp [map_sum, map_smul, Matrix.mul_apply, cp127_actualRawCoframeMatrix, mul_comm]

private theorem cp127_actualRawCoframeMatrix_gram
    (K : Representative) {nu : ℝ} (hnu : nu ≠ 0)
    (z0 : Circle) (p : Complement K) :
    (cp127_actualRawCoframeMatrix K nu z0 p).transpose *
        cp127_actualRawCoframeMatrix K nu z0 p =
      patchedConeCoordinateGram K nu z0 p := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply,
    cp127_actualRawCoframeMatrix, patchedConeCoordinateGram]
  exact (patchedConeInner_eq_coframe_sum K hnu z0 p _ _).symm

/-- ACTUAL M3 Gram congruence: no Euclidean-metric replacement and no new
hSignedRatio/hGram assumption occurs. -/
private theorem cp127_actualNativeCoordinateMatrix_rawGram
    (K : Representative) {nu : ℝ} (hnu : nu ≠ 0)
    (z0 : Circle) (p0 p : Complement K) :
    (cp127_actualNativeCoordinateMatrix K nu z0 p0 p).transpose *
        cp127_actualNativeCoordinateMatrix K nu z0 p0 p =
      cp127_actualRawInverseMatrix.transpose *
        patchedConeCoordinateGram K nu z0 p * cp127_actualRawInverseMatrix := by
  rw [cp127_actualNativeCoordinateMatrix_eq_raw_mul K nu z0 p0 p,
    Matrix.transpose_mul]
  calc
    (cp127_actualRawInverseMatrix.transpose *
        (cp127_actualRawCoframeMatrix K nu z0 p).transpose) *
      (cp127_actualRawCoframeMatrix K nu z0 p * cp127_actualRawInverseMatrix) =
      cp127_actualRawInverseMatrix.transpose *
        ((cp127_actualRawCoframeMatrix K nu z0 p).transpose *
          cp127_actualRawCoframeMatrix K nu z0 p) * cp127_actualRawInverseMatrix := by
      simp only [Matrix.mul_assoc]
    _ = _ := by rw [cp127_actualRawCoframeMatrix_gram K hnu z0 p]

private theorem cp127_det3_eq_matrixDet (T : Matrix (Fin 3) (Fin 3) ℝ) :
    kphiNativeDet3 T = T.det := by
  rw [Matrix.det_fin_three]
  dsimp [kphiNativeDet3]
  ring

private theorem cp127_actualNativeCoordinateMatrix_det_sq
    (K : Representative) {nu : ℝ} (hnu : nu ≠ 0)
    (z0 : Circle) (p0 p : Complement K) :
    kphiNativeDet3 (cp127_actualNativeCoordinateMatrix K nu z0 p0 p) ^ 2 =
      cp127_actualRawInverseMatrix.det ^ 2 *
        nativeConeCoordinateDensity K nu z0 p ^ 2 := by
  have hg := congrArg Matrix.det
    (cp127_actualNativeCoordinateMatrix_rawGram K hnu z0 p0 p)
  simp only [Matrix.det_mul, Matrix.det_transpose] at hg
  have hrho : nativeConeCoordinateDensity K nu z0 p ^ 2 =
      (patchedConeCoordinateGram K nu z0 p).det := by
    rw [nativeConeCoordinateDensity_eq_sqrt_det]
    apply Real.sq_sqrt
    exact le_of_lt (Real.sqrt_pos.mp
      (by simpa only [← nativeConeCoordinateDensity_eq_sqrt_det K nu z0 p]
        using nativeConeCoordinateDensity_pos K hnu z0 p))
  rw [cp127_det3_eq_matrixDet]
  calc
    (cp127_actualNativeCoordinateMatrix K nu z0 p0 p).det ^ 2 =
      (cp127_actualNativeCoordinateMatrix K nu z0 p0 p).det *
        (cp127_actualNativeCoordinateMatrix K nu z0 p0 p).det := by ring
    _ = (cp127_actualRawInverseMatrix.det *
      (patchedConeCoordinateGram K nu z0 p).det) * cp127_actualRawInverseMatrix.det := hg
    _ = _ := by rw [hrho]; ring

private def cp127_actualNativeCoordinateInverseMatrix
    (K : Representative) (nu : ℝ) (z0 : Circle) (p0 p : Complement K) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  fun i a => (show NativeWL1R3 from
    mfderiv (𝓡 3) 𝓘(ℝ, NativeWL1R3)
      (kphiNativeCenteredCoordinates K z0 p0) p
      (patchedConeFrame K nu z0 p a)) i

private theorem cp127_actualNativeCoordinateInverseMatrix_mul
    (K : Representative) {nu : ℝ} (hnu : nu ≠ 0)
    (z0 : Circle) (p0 p : Complement K) :
    cp127_actualNativeCoordinateInverseMatrix K nu z0 p0 p *
        cp127_actualNativeCoordinateMatrix K nu z0 p0 p = 1 := by
  ext i j
  let D : TangentSpace (𝓡 3) p →L[ℝ] NativeWL1R3 :=
    mfderiv (𝓡 3) 𝓘(ℝ, NativeWL1R3) (kphiNativeCenteredCoordinates K z0 p0) p
  have he := congrArg (fun v : NativeWL1R3 => v i)
    (cp127_actualCenteredDerivative_coordinateField K z0 p0 p j)
  have hx := congrArg (fun v : TangentSpace (𝓡 3) p => (D v) i)
    (patchedConeFrame_expansion K hnu z0 p
      (kphiNativeCoordinateField K z0 p0 j p))
  have h := hx.trans he
  simp only [map_sum, map_smul] at h
  simp [Matrix.mul_apply, Matrix.one_apply, cp127_actualNativeCoordinateInverseMatrix,
    cp127_actualNativeCoordinateMatrix, D, map_sum, map_add, map_smul,
    Fin.sum_univ_succ, mul_comm] at h ⊢ <;> exact h

private theorem cp127_actualNativeCoordinateMatrix_det_ne_zero
    (K : Representative) {nu : ℝ} (hnu : nu ≠ 0)
    (z0 : Circle) (p0 p : Complement K) :
    kphiNativeDet3 (cp127_actualNativeCoordinateMatrix K nu z0 p0 p) ≠ 0 := by
  rw [cp127_det3_eq_matrixDet]
  have hd := congrArg Matrix.det
    (cp127_actualNativeCoordinateInverseMatrix_mul K hnu z0 p0 p)
  rw [Matrix.det_mul, Matrix.det_one] at hd
  intro hz
  rw [hz, mul_zero] at hd
  norm_num at hd

private theorem cp127_actualSignedRatio_ne_zero
    (K : Representative) {nu : ℝ} (hnu : nu ≠ 0)
    (z0 : Circle) (p0 : Complement K)
    (c : ℝ≥0) (hc : 0 < c) (x : NativeWL1R3) :
    cp127_actualSignedRatio K nu z0 p0 c x ≠ 0 := by
  exact div_ne_zero (cp127_actualNativeCoordinateMatrix_det_ne_zero K hnu z0 p0 _)
    (ne_of_gt (cp127_actualCenteredDensity_pos K hnu z0 p0 c hc x))

private theorem cp127_actualSignedRatio_sq
    (K : Representative) {nu : ℝ} (hnu : nu ≠ 0)
    (z0 : Circle) (p0 : Complement K)
    (c : ℝ≥0) (hc : 0 < c) (x : NativeWL1R3) :
    cp127_actualSignedRatio K nu z0 p0 c x ^ 2 =
      (cp127_actualRawInverseMatrix.det / (c : ℝ)) ^ 2 := by
  have hcR : (c : ℝ) ≠ 0 := ne_of_gt (by exact_mod_cast hc)
  have hrho : nativeConeCoordinateDensity K nu z0 (kphiNativePsi K z0 p0 x) ≠ 0 :=
    ne_of_gt (nativeConeCoordinateDensity_pos K hnu z0 _)
  dsimp [cp127_actualSignedRatio, cp127_actualCenteredDensity]
  simp only [div_pow, mul_pow]
  rw [cp127_actualNativeCoordinateMatrix_det_sq K hnu z0 p0 _]
  field_simp [hcR, hrho]
  <;> ring

/-- ACTUAL signed ratio, constant on the connected genuine Euclidean ball.
The chart-domain containment is the internal output of the radius construction,
not a new original assumption or a signed-ratio provider. -/
private theorem cp127_actualSignedRatio_constant_on_ball
    (K : Representative) {nu : ℝ} (hnu : nu ≠ 0)
    (z0 : Circle) (p0 : Complement K)
    (c : ℝ≥0) (hc : 0 < c) (R : ℝ) (hR : 0 < R)
    (hball : Metric.closedBall (0 : NativeWL1R3) R ⊆
      (kphiNativeCenteredDomain K z0 p0 : Set NativeWL1R3)) :
    ∃ b0 : ℝ, b0 ≠ 0 ∧
      ∀ x ∈ Metric.ball (0 : NativeWL1R3) R,
        cp127_actualSignedRatio K nu z0 p0 c x = b0 := by
  let f := cp127_actualSignedRatio K nu z0 p0 c
  let b0 := f 0
  have hzero : (0 : NativeWL1R3) ∈ Metric.ball 0 R := by
    simpa only [Metric.mem_ball, dist_self] using hR
  have hcont : ContinuousOn f (Metric.ball (0 : NativeWL1R3) R) := by
    intro x hx
    exact (cp127_actualSignedRatio_continuousAt K hnu z0 p0 c hc x
      (hball (Metric.mem_closedBall.mpr (le_of_lt (Metric.mem_ball.mp hx))))).continuousWithinAt
  have hpre : IsPreconnected (Metric.ball (0 : NativeWL1R3) R) :=
    (convex_ball (0 : NativeWL1R3) R).isPreconnected
  have hdiscrete : IsDiscrete ({b0, -b0} : Set ℝ) := by
    have hfinite : ({b0, -b0} : Set ℝ).Finite :=
      (Set.finite_singleton (-b0)).insert b0
    exact hfinite.isDiscrete
  have hmaps : MapsTo f (Metric.ball (0 : NativeWL1R3) R) ({b0, -b0} : Set ℝ) := by
    intro x hx
    have hsq : f x ^ 2 = b0 ^ 2 :=
      (cp127_actualSignedRatio_sq K hnu z0 p0 c hc x).trans
        (cp127_actualSignedRatio_sq K hnu z0 p0 c hc 0).symm
    have hp : (f x - b0) * (f x + b0) = 0 := by nlinarith [hsq]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    rcases mul_eq_zero.mp hp with he | he
    · exact Or.inl (sub_eq_zero.mp he)
    · exact Or.inr (by linarith)
  refine ⟨b0, cp127_actualSignedRatio_ne_zero K hnu z0 p0 c hc 0, ?_⟩
  intro x hx
  exact hpre.constant_of_mapsTo hdiscrete hcont hmaps hx hzero

private theorem cp127_actualSignedDet_density_constant_on_ball
    (K : Representative) {nu : ℝ} (hnu : nu ≠ 0)
    (z0 : Circle) (p0 : Complement K)
    (c : ℝ≥0) (hc : 0 < c) (R : ℝ) (hR : 0 < R)
    (hball : Metric.closedBall (0 : NativeWL1R3) R ⊆
      (kphiNativeCenteredDomain K z0 p0 : Set NativeWL1R3)) :
    ∃ b0 : ℝ, b0 ≠ 0 ∧
      ∀ x ∈ Metric.ball (0 : NativeWL1R3) R,
        kphiNativeDet3
          (cp127_actualNativeCoordinateMatrix K nu z0 p0 (kphiNativePsi K z0 p0 x)) =
          b0 * cp127_actualCenteredDensity K nu z0 p0 c x := by
  obtain ⟨b0, hb0, hb⟩ :=
    cp127_actualSignedRatio_constant_on_ball K hnu z0 p0 c hc R hR hball
  refine ⟨b0, hb0, ?_⟩
  intro x hx
  exact (div_eq_iff (ne_of_gt (cp127_actualCenteredDensity_pos K hnu z0 p0 c hc x))).mp
    (hb x hx)

/-- The SAME internally derived b0 works for every test phi, every color section
s, and every i,j,l.  In the actual main, s(x)=U_G(psi x)(v).  Thus M5's constant
coefficient is an output, never an additional hSignedRatio input. -/
private theorem cp127_actualMinor_densityCancellation_on_ball
    (K : Representative) {nu : ℝ} (hnu : nu ≠ 0)
    (z0 : Circle) (p0 : Complement K)
    (c : ℝ≥0) (hc : 0 < c) (R : ℝ) (hR : 0 < R)
    (hball : Metric.closedBall (0 : NativeWL1R3) R ⊆
      (kphiNativeCenteredDomain K z0 p0 : Set NativeWL1R3)) :
    ∃ b0 : ℝ, b0 ≠ 0 ∧
      (∀ x ∈ Metric.ball (0 : NativeWL1R3) R,
        kphiNativeDet3
          (cp127_actualNativeCoordinateMatrix K nu z0 p0 (kphiNativePsi K z0 p0 x)) =
          b0 * cp127_actualCenteredDensity K nu z0 p0 c x) ∧
      ∀ (phi : NativeWL1R3 → ℝ) (s : NativeWL1R3 → HilbertSU2)
        (i j l : Fin 3) (x : NativeWL1R3),
        x ∈ Metric.ball (0 : NativeWL1R3) R →
        kphiNativeCoordinateMinorAt K nu z0 (kphiNativePsi K z0 p0 x)
          (fun m => kphiNativeCoordinateVector K z0 p0 m x)
          (phi x / cp127_actualCenteredDensity K nu z0 p0 c x) (s x) i j
          (kphiNativeCoordinateVector K z0 p0 l x) =
          (b0 * phi x * kphiNativeEpsilon3 i j l) • s x := by
  obtain ⟨b0, hb0, hDelta⟩ :=
    cp127_actualSignedDet_density_constant_on_ball K hnu z0 p0 c hc R hR hball
  refine ⟨b0, hb0, hDelta, ?_⟩
  intro phi s i j l x hx
  have hxdomain : x ∈ kphiNativeCenteredDomain K z0 p0 :=
    hball (Metric.mem_closedBall.mpr (le_of_lt (Metric.mem_ball.mp hx)))
  rw [cp127_actualMinor_coordinateValue K nu z0 p0 x hxdomain, hDelta x hx]
  congr 1
  field_simp [ne_of_gt (cp127_actualCenteredDensity_pos K hnu z0 p0 c hc x)]
  <;> ring



-- Exact actual pointwise M7.

private theorem cp127_actualCoefficients_inner
    (K : Representative) (z0 : Circle)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K))
    (hA : ∀ p w, A p w ∈ su2) (hreg : kphiNativeCanonicalRegularity K A)
    (hflat : ∀ p, complementCurvature K A p = 0) (b p0 : Complement K)
    (Nq : NativeField K) (x : NativeWL1R3)
    (hx : x ∈ kphiNativeCenteredPatch K z0 p0)
    (i : Fin 3) (v : NativeWL1HSU2) :
    inner ℝ ((Nq (kphiNativePsi K z0 p0 x)).2 (kphiNativeCoordinateVector K z0 p0 i x))
      (kphiNativeGaugeAction
        (kphiNativeLocalGaugeMatrix K A hA hreg hflat b p0 (kphiNativePsi K z0 p0 x)) v) =
      inner ℝ (kphiNativeCoefficients K z0 A hA hreg hflat b p0 Nq i x) v := by
  let U := kphiNativeGaugeAction
    (kphiNativeLocalGaugeMatrix K A hA hreg hflat b p0 (kphiNativePsi K z0 p0 x))
  let z := (Nq (kphiNativePsi K z0 p0 x)).2 (kphiNativeCoordinateVector K z0 p0 i x)
  rw [kphiNativeCoefficients_onPatch K z0 A hA hreg hflat b p0 Nq i x hx]
  simpa only [U, LinearIsometryEquiv.apply_symm_apply] using U.inner_map_map (U.symm z) v


private theorem cp127_actualM7_pointwise_calculation
    (K : Representative) {nu : ℝ} (hnu : nu ≠ 0) (z0 : Circle)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K))
    (hA : ∀ p w, A p w ∈ su2) (hreg : kphiNativeCanonicalRegularity K A)
    (hflat : ∀ p, complementCurvature K A p = 0) (b p0 : Complement K)
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative
      (hilbertNativeAdjointConnection (𝓡 3) A hA) ∞)
    (Nq : NativeField K) (c : ℝ≥0)
    (β : ConeSmoothOneForm K NativeWL1HSU2)
    (φ : NativeWL1R3 → ℝ) (v : NativeWL1HSU2) (i j : Fin 3)
    (x : NativeWL1R3)
    (hxdomain : x ∈ kphiNativeCenteredDomain K z0 p0)
    (hxpatch : x ∈ kphiNativeCenteredPatch K z0 p0)
    (b0 : ℝ) (hb0 : b0 ≠ 0)
    (hDelta :
      kphiNativeDet3
        (cp127_actualNativeCoordinateMatrix K nu z0 p0 (kphiNativePsi K z0 p0 x)) =
        b0 * cp127_actualCenteredDensity K nu z0 p0 c x)
    (hD1 : ∀ m n : Fin 3,
      nativeSmoothD1 (hilbertNativeAdjointConnection (𝓡 3) A hA) β
        (kphiNativePsi K z0 p0 x)
        (kphiNativeCoordinateVector K z0 p0 m x)
        (kphiNativeCoordinateVector K z0 p0 n x) =
        (b0 *
          (fderiv ℝ φ x ((EuclideanSpace.basisFun (𝕜 := ℝ) (ι := Fin 3)) m) *
              kphiNativeEpsilon3 i j n -
           fderiv ℝ φ x ((EuclideanSpace.basisFun (𝕜 := ℝ) (ι := Fin 3)) n) *
              kphiNativeEpsilon3 i j m)) •
          kphiNativeGaugeAction
            (kphiNativeLocalGaugeMatrix K A hA hreg hflat b p0 (kphiNativePsi K z0 p0 x)) v) :
    cp127_actualCenteredDensity K nu z0 p0 c x *
      coloredCometric K nu z0 (kphiNativePsi K z0 p0 x)
        (Nq (kphiNativePsi K z0 p0 x)).2
        (nativeSmoothHodgeD1 K hnu z0
          (hilbertNativeAdjointConnection (𝓡 3) A hA) hcov β
          (kphiNativePsi K z0 p0 x)) =
      - (inner ℝ (kphiNativeCoefficients K z0 A hA hreg hflat b p0 Nq j x) v *
            fderiv ℝ φ x ((EuclideanSpace.basisFun (𝕜 := ℝ) (ι := Fin 3)) i) -
         inner ℝ (kphiNativeCoefficients K z0 A hA hreg hflat b p0 Nq i x) v *
            fderiv ℝ φ x ((EuclideanSpace.basisFun (𝕜 := ℝ) (ι := Fin 3)) j)) := by
  let d := fun m : Fin 3 =>
    fderiv ℝ φ x ((EuclideanSpace.basisFun (𝕜 := ℝ) (ι := Fin 3)) m)
  let s := kphiNativeGaugeAction
    (kphiNativeLocalGaugeMatrix K A hA hreg hflat b p0 (kphiNativePsi K z0 p0 x)) v
  let a := fun m : Fin 3 =>
    (Nq (kphiNativePsi K z0 p0 x)).2 (kphiNativeCoordinateVector K z0 p0 m x)
  let P := coloredCometric K nu z0 (kphiNativePsi K z0 p0 x)
    (Nq (kphiNativePsi K z0 p0 x)).2
    (nativeSmoothHodgeD1 K hnu z0
      (hilbertNativeAdjointConnection (𝓡 3) A hA) hcov β (kphiNativePsi K z0 p0 x))
  have hpair := cp127_actualD1_alternatingCoordinatePairing K hnu z0 p0
    (kphiNativePsi K z0 p0 x)
    (hilbertNativeAdjointConnection (𝓡 3) A hA) hcov
    (Nq (kphiNativePsi K z0 p0 x)).2 β
  rw [kphiNativeCoordinateField_apply_psi K z0 p0 0 x hxdomain,
    kphiNativeCoordinateField_apply_psi K z0 p0 1 x hxdomain,
    kphiNativeCoordinateField_apply_psi K z0 p0 2 x hxdomain] at hpair
  rw [hD1 1 2, hD1 2 0, hD1 0 1] at hpair
  have hsign := kphiNativeCoordinateCurl_sign a d s b0 i j
  have hnum :
      kphiNativeDet3
        (cp127_actualNativeCoordinateMatrix K nu z0 p0 (kphiNativePsi K z0 p0 x)) * P =
      b0 * (inner ℝ (a i) s * d j - inner ℝ (a j) s * d i) :=
    hpair.trans hsign
  have hAi := cp127_actualCoefficients_inner K z0 A hA hreg hflat b p0 Nq x hxpatch i v
  have hAj := cp127_actualCoefficients_inner K z0 A hA hreg hflat b p0 Nq x hxpatch j v
  change inner ℝ (a i) s = _ at hAi
  change inner ℝ (a j) s = _ at hAj
  rw [hAi, hAj] at hnum
  have hcancel :
      cp127_actualCenteredDensity K nu z0 p0 c x * P =
        inner ℝ (kphiNativeCoefficients K z0 A hA hreg hflat b p0 Nq i x) v * d j -
        inner ℝ (kphiNativeCoefficients K z0 A hA hreg hflat b p0 Nq j x) v * d i := by
    apply mul_left_cancel₀ hb0
    calc
      b0 * (cp127_actualCenteredDensity K nu z0 p0 c x * P) =
          (b0 * cp127_actualCenteredDensity K nu z0 p0 c x) * P := by ring
      _ = kphiNativeDet3
          (cp127_actualNativeCoordinateMatrix K nu z0 p0 (kphiNativePsi K z0 p0 x)) * P := by
        rw [hDelta]
      _ = _ := hnum
  change cp127_actualCenteredDensity K nu z0 p0 c x * P = _
  rw [hcancel]
  dsimp only [d]
  ring

/-- Actual b0 is now fixed to the signed ratio at the chart center.  Both its
nonzero value and hDelta come from REV1, not from extra main inputs.
The actual beta-factory M6 derivative output is the internal calculation input, discharged in the final assembly. -/
private theorem cp127_actualM7_on_ball
    (K : Representative) {nu : ℝ} (hnu : nu ≠ 0) (z0 : Circle)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K))
    (hA : ∀ p w, A p w ∈ su2) (hreg : kphiNativeCanonicalRegularity K A)
    (hflat : ∀ p, complementCurvature K A p = 0) (b p0 : Complement K)
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative
      (hilbertNativeAdjointConnection (𝓡 3) A hA) ∞)
    (Nq : NativeField K) (c : ℝ≥0) (hc : 0 < c)
    (R : ℝ) (hR : 0 < R)
    (hball : Metric.closedBall (0 : NativeWL1R3) R ⊆
      (kphiNativeCenteredDomain K z0 p0 : Set NativeWL1R3))
    (β : ConeSmoothOneForm K NativeWL1HSU2)
    (φ : NativeWL1R3 → ℝ) (v : NativeWL1HSU2) (i j : Fin 3)
    (x : NativeWL1R3) (hx : x ∈ Metric.ball (0 : NativeWL1R3) R)
    (hxpatch : x ∈ kphiNativeCenteredPatch K z0 p0)
    (hD1 : ∀ m n : Fin 3,
      nativeSmoothD1 (hilbertNativeAdjointConnection (𝓡 3) A hA) β
        (kphiNativePsi K z0 p0 x)
        (kphiNativeCoordinateVector K z0 p0 m x)
        (kphiNativeCoordinateVector K z0 p0 n x) =
        (cp127_actualSignedRatio K nu z0 p0 c 0 *
          (fderiv ℝ φ x ((EuclideanSpace.basisFun (𝕜 := ℝ) (ι := Fin 3)) m) *
              kphiNativeEpsilon3 i j n -
           fderiv ℝ φ x ((EuclideanSpace.basisFun (𝕜 := ℝ) (ι := Fin 3)) n) *
              kphiNativeEpsilon3 i j m)) •
          kphiNativeGaugeAction
            (kphiNativeLocalGaugeMatrix K A hA hreg hflat b p0 (kphiNativePsi K z0 p0 x)) v) :
    cp127_actualCenteredDensity K nu z0 p0 c x *
      coloredCometric K nu z0 (kphiNativePsi K z0 p0 x)
        (Nq (kphiNativePsi K z0 p0 x)).2
        (nativeSmoothHodgeD1 K hnu z0
          (hilbertNativeAdjointConnection (𝓡 3) A hA) hcov β
          (kphiNativePsi K z0 p0 x)) =
      - (inner ℝ (kphiNativeCoefficients K z0 A hA hreg hflat b p0 Nq j x) v *
            fderiv ℝ φ x ((EuclideanSpace.basisFun (𝕜 := ℝ) (ι := Fin 3)) i) -
         inner ℝ (kphiNativeCoefficients K z0 A hA hreg hflat b p0 Nq i x) v *
            fderiv ℝ φ x ((EuclideanSpace.basisFun (𝕜 := ℝ) (ι := Fin 3)) j)) := by
  have hxdomain : x ∈ kphiNativeCenteredDomain K z0 p0 :=
    hball (Metric.mem_closedBall.mpr (le_of_lt (Metric.mem_ball.mp hx)))
  have hzero : (0 : NativeWL1R3) ∈ Metric.ball 0 R := by
    simpa only [Metric.mem_ball, dist_self] using hR
  obtain ⟨b0, hb0, hconst⟩ :=
    cp127_actualSignedRatio_constant_on_ball K hnu z0 p0 c hc R hR hball
  have hxratio :
      cp127_actualSignedRatio K nu z0 p0 c x =
        cp127_actualSignedRatio K nu z0 p0 c 0 :=
    (hconst x hx).trans (hconst 0 hzero).symm
  have hDelta :
      kphiNativeDet3
        (cp127_actualNativeCoordinateMatrix K nu z0 p0 (kphiNativePsi K z0 p0 x)) =
        cp127_actualSignedRatio K nu z0 p0 c 0 *
          cp127_actualCenteredDensity K nu z0 p0 c x :=
    (div_eq_iff (ne_of_gt (cp127_actualCenteredDensity_pos K hnu z0 p0 c hc x))).mp hxratio
  exact cp127_actualM7_pointwise_calculation K hnu z0 A hA hreg hflat b p0 hcov Nq c
    β φ v i j x hxdomain hxpatch (cp127_actualSignedRatio K nu z0 p0 c 0)
    (cp127_actualSignedRatio_ne_zero K hnu z0 p0 c hc 0) hDelta hD1



-- Genuine test integrability, not a totalized-integral shortcut.
private theorem kphi_native_test_products_integrable
    (R : ℝ) (_hR : 0 < R)
    (a : Fin 3 → NativeWL1R3 → NativeWL1HSU2)
    (ha : ∀ k : Fin 3,
      AEStronglyMeasurable (a k)
        ((volume : Measure NativeWL1R3).restrict (Metric.ball (0 : NativeWL1R3) R)) ∧
      Integrable (fun x => ‖a k x‖ ^ 2)
        ((volume : Measure NativeWL1R3).restrict (Metric.ball (0 : NativeWL1R3) R)))
    (i j : Fin 3) (φ : NativeWL1R3 → ℝ) (v : NativeWL1HSU2)
    (hφ : ContDiff ℝ (↑(⊤ : ℕ∞) : ℕ∞ω) φ)
    (_hCompact : HasCompactSupport φ)
    (_hSupport : tsupport φ ⊆ Metric.ball (0 : NativeWL1R3) R) :
    let μR : Measure NativeWL1R3 :=
      volume.restrict (Metric.ball (0 : NativeWL1R3) R)
    let e : Fin 3 → NativeWL1R3 := fun k =>
      (EuclideanSpace.basisFun (𝕜 := ℝ) (ι := Fin 3)) k
    Integrable (fun x => inner ℝ (a j x) v * (fderiv ℝ φ x (e i))) μR ∧
      Integrable (fun x => inner ℝ (a i x) v * (fderiv ℝ φ x (e j))) μR ∧
      (∫ x, (inner ℝ (a j x) v * (fderiv ℝ φ x (e i))) -
        (inner ℝ (a i x) v * (fderiv ℝ φ x (e j))) ∂μR) =
        (∫ x, inner ℝ (a j x) v * (fderiv ℝ φ x (e i)) ∂μR) -
          (∫ x, inner ℝ (a i x) v * (fderiv ℝ φ x (e j)) ∂μR) := by
  dsimp only
  let B := Metric.ball (0 : NativeWL1R3) R
  let μR : Measure NativeWL1R3 := volume.restrict B
  let e : Fin 3 → NativeWL1R3 := fun k =>
    (EuclideanSpace.basisFun (𝕜 := ℝ) (ι := Fin 3)) k
  change Integrable (fun x => inner ℝ (a j x) v * (fderiv ℝ φ x (e i))) μR ∧
    Integrable (fun x => inner ℝ (a i x) v * (fderiv ℝ φ x (e j))) μR ∧
    (∫ x, (inner ℝ (a j x) v * (fderiv ℝ φ x (e i))) -
      (inner ℝ (a i x) v * (fderiv ℝ φ x (e j))) ∂μR) =
      (∫ x, inner ℝ (a j x) v * (fderiv ℝ φ x (e i)) ∂μR) -
        (∫ x, inner ℝ (a i x) v * (fderiv ℝ φ x (e j)) ∂μR)
  have hCB : IsCompact (Metric.closedBall (0 : NativeWL1R3) R) :=
    isCompact_closedBall _ _
  have hClosedFinite :
      (volume : Measure NativeWL1R3) (Metric.closedBall (0 : NativeWL1R3) R) < ⊤ :=
    hCB.measure_lt_top
  have hBallFinite : (volume : Measure NativeWL1R3) B < ⊤ :=
    lt_of_le_of_lt (measure_mono Metric.ball_subset_closedBall) hClosedFinite
  letI : IsFiniteMeasure μR := ⟨by simpa [μR] using hBallFinite⟩
  have hBallAE : ∀ᵐ x ∂μR, x ∈ B :=
    ae_restrict_mem Metric.isOpen_ball.measurableSet
  have hCoeff2 (k : Fin 3) : MemLp (a k) 2 μR :=
    (memLp_two_iff_integrable_sq_norm (ha k).1).2 (ha k).2
  have hInner2 (k : Fin 3) : MemLp (fun x => inner ℝ (a k x) v) 2 μR :=
    (hCoeff2 k).inner_const v
  have hDerivativeC (k : Fin 3) : Continuous
      (fun x : NativeWL1R3 => fderiv ℝ φ x (e k)) :=
    (hφ.continuous_fderiv_apply (by simp)).comp
      (continuous_id.prodMk continuous_const)
  have hDerivative2 (k : Fin 3) : MemLp
      (fun x : NativeWL1R3 => fderiv ℝ φ x (e k)) 2 μR := by
    obtain ⟨M, hM⟩ := hCB.exists_bound_of_continuousOn (hDerivativeC k).continuousOn
    have hBound : ∀ᵐ x ∂μR, ‖fderiv ℝ φ x (e k)‖ ≤ max M 0 := by
      filter_upwards [hBallAE] with x hx
      exact (hM x (Metric.ball_subset_closedBall hx)).trans (le_max_left M 0)
    exact MemLp.of_bound (hDerivativeC k).aestronglyMeasurable (max M 0) hBound
  have hLeft : Integrable
      (fun x => inner ℝ (a j x) v * (fderiv ℝ φ x (e i))) μR := by
    exact ((hInner2 j).integrable_mul (hDerivative2 i)).congr
      (Filter.Eventually.of_forall (fun x => rfl))
  have hRight : Integrable
      (fun x => inner ℝ (a i x) v * (fderiv ℝ φ x (e j))) μR := by
    exact ((hInner2 i).integrable_mul (hDerivative2 j)).congr
      (Filter.Eventually.of_forall (fun x => rfl))
  exact ⟨hLeft, hRight, integral_sub hLeft hRight⟩



/-- Complete same-model native-to-volume weak-curl assembly on the chosen ball.
All test realization, density, and D1 facts below are internally constructed. -/
private theorem kphiNativeKernel_weakcurl_on_ball
    (K : Representative) {nu : ℝ} (hnu : 0 < nu) (z0 : Circle)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K))
    (hA : ∀ p w, A p w ∈ su2) (hreg : kphiNativeCanonicalRegularity K A)
    (hflat : ∀ p, complementCurvature K A p = 0) (b p0 : Complement K)
    (Nq : NativeField K) (hNq : NativeMemL2 K nu z0 Nq)
    (hGraph : (toH K nu z0 Nq hNq, 0) ∈
      (minimalHessian K hnu z0 A hA hreg).graph)
    (hScalar : ∀ᵐ p ∂patchedConeMeasure K nu, (Nq p).1 = 0)
    (R : ℝ) (hR : 0 < R)
    (hpatch : Metric.closedBall (0 : NativeWL1R3) R ⊆ kphiNativeCenteredPatch K z0 p0) :
    let a := kphiNativeCoefficients K z0 A hA hreg hflat b p0 Nq
    let μR : Measure NativeWL1R3 := volume.restrict (Metric.ball (0 : NativeWL1R3) R)
    let e : Fin 3 → NativeWL1R3 := fun i =>
      (EuclideanSpace.basisFun (𝕜 := ℝ) (ι := Fin 3)) i
    ∀ (i j : Fin 3) (φ : NativeWL1R3 → ℝ) (v : NativeWL1HSU2),
      ContDiff ℝ (↑(⊤ : ℕ∞) : ℕ∞ω) φ → HasCompactSupport φ →
      tsupport φ ⊆ Metric.ball (0 : NativeWL1R3) R →
      (∫ x, inner ℝ (a j x) v * fderiv ℝ φ x (e i) ∂μR) =
        (∫ x, inner ℝ (a i x) v * fderiv ℝ φ x (e j) ∂μR) := by
  classical
  dsimp only
  let a := kphiNativeCoefficients K z0 A hA hreg hflat b p0 Nq
  let cov := hilbertNativeAdjointConnection (𝓡 3) A hA
  let hcov := hilbertNativeAdjointConnection_contMDiff (𝓡 3) A hA hreg
  let Ω : Set NativeWL1R3 := kphiNativeCenteredDomain K z0 p0
  have hΩ : MeasurableSet Ω := (kphiNativeCenteredDomain K z0 p0).isOpen.measurableSet
  have hdomain : Metric.closedBall (0 : NativeWL1R3) R ⊆ Ω :=
    fun x hx => kphiNativeCenteredPatch_subset_domain K z0 p0 (hpatch hx)
  have ha := cp127_actualCoefficients_localL2 K hnu z0 A hA hreg hflat b p0 Nq hNq R hR hpatch
  obtain ⟨c, hc, hMap0⟩ := cp127_patchedMeasure_map_centered_nativeDensity K nu z0 p0
  let J : NativeWL1R3 → ℝ := cp127_actualCenteredDensity K nu z0 p0 c
  let b0 : ℝ := cp127_actualSignedRatio K nu z0 p0 c 0
  have hJm : Measurable J := by
    exact measurable_const.mul
      ((nativeConeCoordinateDensity_contMDiff K hnu.ne' z0).continuous.measurable.comp
        (kphiNativePsi_measurable K z0 p0))
  have hJnn : ∀ x, 0 ≤ J x := fun x =>
    le_of_lt (cp127_actualCenteredDensity_pos K hnu.ne' z0 p0 c hc x)
  have hMap : Measure.map (kphiNativeCenteredCoordinates K z0 p0)
      (patchedConeMeasure K nu) =
      ((volume : Measure NativeWL1R3).withDensity
        (fun x => ENNReal.ofReal (J x))).restrict Ω := by
    simpa only [J, cp127_actualCenteredDensity,
      ENNReal.ofReal_mul (NNReal.coe_nonneg c), ENNReal.ofReal_coe_nnreal] using hMap0
  intro i j φ v hφ hcompact hsupp
  let β : ConeSmoothOneForm K NativeWL1HSU2 :=
    kphiNativeBetaFactory K z0 A hA hreg hflat b p0 R b0 hpatch i j φ hφ hsupp v
  let C : Set (Complement K) := kphiNativeBetaCompactSet K z0 p0 φ
  have hC : IsCompact C :=
    kphiNativeBetaCompactSet_isCompact K z0 p0 R hpatch φ hcompact hsupp
  have hβoff : ∀ p, p ∉ C → β p = 0 := by
    intro p hp
    exact kphiNativeBetaFactory_eq_zero_off_compact
      K z0 A hA hreg hflat b p0 R b0 hpatch i j φ hφ hsupp v p hp
  let F : Complement K → ℝ := fun p =>
    coloredCometric K nu z0 p (Nq p).2
      (nativeSmoothHodgeD1 K hnu.ne' z0 cov hcov β p)
  let res : NativeWL1R3 → ℝ := kphiNativeCurlResidual a φ v i j
  have hFframe (p : Complement K) : F p =
      ∑ k : Fin 3, inner ℝ ((Nq p).2 (patchedConeFrame K nu z0 p k))
        (nativeSmoothD1 cov β p
          (patchedConeFrame K nu z0 p (coneHodgeFirst k))
          (patchedConeFrame K nu z0 p (coneHodgeSecond k))) :=
    kphiNativeHodgeD1_pairing_nativeFrame K hnu.ne' z0 cov hcov p (Nq p).2 β
  obtain ⟨hSumInt, hSumZero⟩ :=
    kphiNativeKernel_oneForm_test K hnu z0 A hA hreg Nq hNq hGraph hScalar β C hC hβoff
  have hFint : Integrable F (patchedConeMeasure K nu) :=
    hSumInt.congr (Filter.Eventually.of_forall (fun p => (hFframe p).symm))
  have hFzero : (∫ p, F p ∂patchedConeMeasure K nu) = 0 :=
    (integral_congr_ae (Filter.Eventually.of_forall hFframe)).trans hSumZero
  have hFoff (p : Complement K) (hp : p ∉ C) : F p = 0 :=
    (hFframe p).trans
      (kphiNativeHodgeTest_zero_off_compact K hnu z0 A hA hreg Nq β C hC hβoff p hp)
  have hpointBall (x : NativeWL1R3) (hx : x ∈ Metric.ball (0 : NativeWL1R3) R) :
      J x * F (kphiNativePsi K z0 p0 x) = -res x := by
    have hD1 (m n : Fin 3) :=
      kphiNativeBetaFactory_D1_components K z0 A hA hreg hflat b p0 R b0 hpatch
        i j φ hφ hsupp v x hx m n
    simpa only [J, F, res, kphiNativeCurlResidual, a, β, b0] using
      cp127_actualM7_on_ball K hnu.ne' z0 A hA hreg hflat b p0 hcov Nq c hc
        R hR hdomain β φ v i j x hx (hpatch (Metric.ball_subset_closedBall hx)) hD1
  have hpoint (x : NativeWL1R3) (hx : x ∈ Ω) :
      J x * F (kphiNativePsi K z0 p0 x) = -res x := by
    by_cases hxB : x ∈ Metric.ball (0 : NativeWL1R3) R
    · exact hpointBall x hxB
    · have hpC : kphiNativePsi K z0 p0 x ∉ C := by
        change kphiNativePsi K z0 p0 x ∉ kphiNativePsi K z0 p0 '' tsupport φ
        rintro ⟨y, hy, hyx⟩
        have hyB := hsupp hy
        have hyΩ : y ∈ kphiNativeCenteredDomain K z0 p0 :=
          hdomain (Metric.ball_subset_closedBall hyB)
        have hxy := congrArg (kphiNativeCenteredCoordinates K z0 p0) hyx
        have hyxeq : y = x := by
          simpa only [kphiNativeCenteredCoordinates_psi K z0 p0 y hyΩ,
            kphiNativeCenteredCoordinates_psi K z0 p0 x hx] using hxy
        exact hxB (hyxeq ▸ hyB)
      have hres0 : res x = 0 := kphiNativeCurlResidual_zero_off_ball R a φ v i j hsupp x hxB
      rw [hFoff _ hpC, hres0]
      simp
  have hResΩ : (∫ x in Ω, res x) = 0 :=
    kphiNativeIntegral_density_residual K nu z0 p0 J hJm hJnn hMap F hFint hFzero res hpoint
  have hBΩ : Metric.ball (0 : NativeWL1R3) R ⊆ Ω :=
    fun x hx => hdomain (Metric.ball_subset_closedBall hx)
  have hResBall : (∫ x in Metric.ball (0 : NativeWL1R3) R, res x) = 0 :=
    (kphiNativeSetIntegral_eq_ball Ω hΩ R hBΩ res
      (fun x hx => kphiNativeCurlResidual_zero_off_ball R a φ v i j hsupp x hx)).symm.trans hResΩ
  obtain ⟨hLeft, hRight, hSub⟩ :=
    kphi_native_test_products_integrable R hR a ha i j φ v hφ hcompact hsupp
  apply sub_eq_zero.mp
  exact hSub.symm.trans hResBall


/-- Fixed native-to-WL1 private contract. The following type is the exact
1498-byte C-infinity R1 proposal type (before the source indentation prefix). -/
theorem native_kernel_WL1_input :
  ∀ (K : Representative) {nu : ℝ} (hnu : 0 < nu) (z0 : Circle)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K))
    (hA : ∀ p v, A p v ∈ su2)
    (hreg : kphiNativeCanonicalRegularity K A)
    (hflat : ∀ p, complementCurvature K A p = 0)
    (b p0 : Complement K) (u : H K nu)
    (hu : (u, 0) ∈ (minimalHessian K hnu z0 A hA hreg).graph),
    ∃ (R : ℝ) (Nq : NativeField K) (hNq : NativeMemL2 K nu z0 Nq),
      let a : Fin 3 → NativeWL1R3 → NativeWL1HSU2 :=
        kphiNativeCoefficients K z0 A hA hreg hflat b p0 Nq
      let μR : Measure NativeWL1R3 :=
        volume.restrict (Metric.ball (0 : NativeWL1R3) R)
      let e : Fin 3 → NativeWL1R3 := fun i =>
        (EuclideanSpace.basisFun (𝕜 := ℝ) (ι := Fin 3)) i
      0 < R ∧
      Metric.closedBall (0 : NativeWL1R3) R ⊆
        kphiNativeCenteredPatch K z0 p0 ∧
      toH K nu z0 Nq hNq =
        u - _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalScalarProjection.scalarProjectionH K nu u ∧
      (∀ᵐ p ∂patchedConeMeasure K nu, (Nq p).1 = 0) ∧
      (∀ i : Fin 3,
        AEStronglyMeasurable (a i) μR ∧
          Integrable (fun x => ‖a i x‖ ^ 2) μR) ∧
      (∀ (i j : Fin 3) (φ : NativeWL1R3 → ℝ) (v : NativeWL1HSU2),
        ContDiff ℝ (↑(⊤ : ℕ∞) : ℕ∞ω) φ → HasCompactSupport φ →
        tsupport φ ⊆ Metric.ball (0 : NativeWL1R3) R →
        (∫ x, inner ℝ (a j x) v * (fderiv ℝ φ x (e i)) ∂μR) =
          (∫ x, inner ℝ (a i x) v * (fderiv ℝ φ x (e j)) ∂μR))
 := by
  intro K nu hnu z0 A hA hreg hflat b p0 u hu
  obtain ⟨Nq, hNq, hRep, hScalar, hGraph, hTests⟩ :=
    kphi_original_kernel_native_q K hnu z0 A hA hreg hflat u hu
  obtain ⟨R, hR, hRcompact, hpatch⟩ := kphiNativeCenteredPatch_radius K z0 p0
  refine ⟨R, Nq, hNq, ?_⟩
  dsimp only
  refine ⟨hR, hpatch, hRep, hScalar, ?_, ?_⟩
  · exact cp127_actualCoefficients_localL2 K hnu z0 A hA hreg hflat b p0 Nq hNq R hR hpatch
  · exact kphiNativeKernel_weakcurl_on_ball K hnu z0 A hA hreg hflat b p0 Nq hNq
      hGraph hScalar R hR hpatch

end KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput
end
