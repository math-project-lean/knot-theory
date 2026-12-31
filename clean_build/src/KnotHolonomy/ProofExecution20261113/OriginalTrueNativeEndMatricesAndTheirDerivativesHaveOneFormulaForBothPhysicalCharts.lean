import KnotHolonomy.ProofExecution20261113.OriginalEverySmoothNativeEndSectionAndItsFirstDerivativeSplitInTheSameScalarAndAdjointParts
import KnotHolonomy.ProofExecution20261113.OriginalSU2WeakGaugeRowsHaveTheirActualMatrixAlgebra
import KnotHolonomy.ProofExecution20261113.OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.ProofExecution20261113 KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SingularAnalysis
open scoped _root_.Topology ContDiff Manifold Bundle ENNReal NNReal BigOperators InnerProductSpace Classical
set_option maxHeartbeats 890000000
set_option maxRecDepth 85000
set_option synthInstance.maxHeartbeats 3500000
set_option synthInstance.maxSize 6800
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open scoped Matrix Matrix.Norms.Elementwise
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (matrixRead bracket the_original_adjoint_rows_read_the_same_unitary_matrix)
open OriginalSU2WeakGaugeRowsHaveTheirActualMatrixAlgebra (the_actual_adjoint_matrix_read_has_its_skew_trace_projection)
open private matrixOperator_read from KnotHolonomy.ProofExecution20261113.OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature
open OriginalEverySmoothNativeEndSectionAndItsFirstDerivativeSplitInTheSameScalarAndAdjointParts

namespace KnotHolonomy.ProofExecution20261113.OriginalTrueNativeEndMatricesAndTheirDerivativesHaveOneFormulaForBothPhysicalCharts

universe u

private abbrev Ad := ASDAdjoint.AdjointModel

private def pack (c : ℂ) (s t : Ad) : Matrix2 :=
  c • (1 : Matrix2) + matrixRead s + Complex.I • matrixRead t

private theorem pack_apply (c : ℂ) (s t : Ad) (y : SU2Model) :
    Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (pack c s t) y =
      c • y + ASDAdjoint.AdjointFiber.toEnd SU2Model s y +
        Complex.I • ASDAdjoint.AdjointFiber.toEnd SU2Model t y := by
  have h (a : Ad) : Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (matrixRead a) =
      ASDAdjoint.AdjointFiber.toEnd SU2Model a := matrixOperator_read a
  simp only [pack, map_add, map_smul, map_one, h]
  rfl

private theorem pack_bracket (c d : ℂ) (s t a b r : Ad) :
    pack d a b + matrixRead r * pack c s t - pack c s t * matrixRead r =
      pack d (a + bracket r s) (b + bracket r t) := by
  obtain ⟨_, _, ha, hb, _⟩ := the_original_adjoint_rows_read_the_same_unitary_matrix
  simp only [pack, ha, hb, mul_add, add_mul, mul_smul_comm, smul_mul_assoc,
    mul_one, one_mul, smul_add, smul_sub]
  abel

private theorem pack_calculus (c : Model 4 → ℂ) (s t : Model 4 → Ad) (z : Model 4) :
    let Y := fun w => pack (c w) (s w) (t w)
    (ContDiffAt ℝ ∞ c z → ContDiffAt ℝ ∞ s z → ContDiffAt ℝ ∞ t z →
      ContDiffAt ℝ ∞ Y z) ∧
    (DifferentiableAt ℝ c z → DifferentiableAt ℝ s z → DifferentiableAt ℝ t z →
      ∀ u, fderiv ℝ Y z u = pack (fderiv ℝ c z u) (fderiv ℝ s z u) (fderiv ℝ t z u)) := by
  obtain ⟨R, _, hR, _⟩ := the_actual_adjoint_matrix_read_has_its_skew_trace_projection
  let C : ℂ →L[ℝ] Matrix2 := ((ContinuousLinearMap.id ℂ ℂ).smulRight (1 : Matrix2)).restrictScalars ℝ
  let B : Ad →L[ℝ] Matrix2 := Complex.I • R
  have e (d : ℂ) (a b : Ad) : pack d a b = C d + R a + B b := by
    simp only [pack, ← hR]
    rfl
  intro Y
  have eqY : Y = fun w => C (c w) + R (s w) + B (t w) := funext fun w => e _ _ _
  rw [eqY]
  constructor
  · intro hc hs ht
    exact ((C.contDiff.contDiffAt.comp z hc).add (R.contDiff.contDiffAt.comp z hs)).add
      (B.contDiff.contDiffAt.comp z ht)
  · intro hc hs ht u
    have h := ((C.hasFDerivAt.comp z hc.hasFDerivAt).add
      (R.hasFDerivAt.comp z hs.hasFDerivAt)).add (B.hasFDerivAt.comp z ht.hasFDerivAt)
    exact (DFunLike.congr_fun h.fderiv u).trans (e _ _ _).symm

theorem the_actual_end_readout_has_the_same_first_matrix_derivative_in_every_frame_reading_the_adjoint_section :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    let E := S.bundle
    let J := S.adjoint
    let H := S.endGeometry
    letI := G.ambientCharts
    letI := G.ambientManifold
    let P := ASDGeometry.Complement G
    let D := S.nativeAdjoint
    let DE := S.nativeEnd
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    letI := H.fiberBundle
    letI := H.vectorBundle
    letI := H.smoothBundle
    let X := Model 4
    let V := ASDAdjoint.AdjointModel
    let op : Matrix2 ≃⋆ₐ[ℂ] (SU2Model →L[ℂ] SU2Model) := Matrix.toEuclideanCLM
    ∀ (T : ASDWeightedGauge.EndSection E), ASDWeightedGauge.SmoothEndSection E H T →
    ∀ (scalar : (P → ℂ) → X → ℂ) (obs : ASDAdjoint.Section E → X → V),
      ∃ Y : X → Matrix2, ∀ z : X,
        ((∀ c : P → ℂ, ContMDiff (𝓡 4) 𝓘(ℝ,ℂ) ∞ c → ContDiffAt ℝ ∞ (scalar c) z) →
         (∀ σ, ASDAdjoint.SmoothSection E J σ → ContDiffAt ℝ ∞ (obs σ) z) →
          ContDiffAt ℝ ∞ Y z) ∧
        ∀ (p : P) (F : E.Fiber p ≃ₗᵢ[ℂ] SU2Model),
          (∀ c, scalar c z = c p) →
          (∀ (σ : ASDAdjoint.Section E) (x : E.Fiber p),
            ASDAdjoint.AdjointFiber.toEnd SU2Model (obs σ z) (F x) =
              F (ASDAdjoint.AdjointFiber.toEnd _ (σ p) x)) →
          (∀ x, op (Y z) (F x) = F (ASDAdjoint.FrobeniusEnd.toEnd _ (T p) x)) ∧
          ∀ (u : X) (v : TangentSpace (𝓡 4) p) (r : V),
            (∀ c : P → ℂ, ContMDiff (𝓡 4) 𝓘(ℝ,ℂ) ∞ c →
              DifferentiableAt ℝ (scalar c) z ∧ fderiv ℝ (scalar c) z u = mvfderiv (𝓡 4) c p v) →
            (∀ σ, ASDAdjoint.SmoothSection E J σ →
              DifferentiableAt ℝ (obs σ) z ∧ ∀ x,
                ASDAdjoint.AdjointFiber.toEnd SU2Model
                  (fderiv ℝ (obs σ) z u + bracket r (obs σ z)) (F x) =
                F (ASDAdjoint.AdjointFiber.toEnd _ (D.val σ p v) x)) →
            ∀ x, op (fderiv ℝ Y z u + matrixRead r * Y z - Y z * matrixRead r) (F x) =
              F (ASDAdjoint.FrobeniusEnd.toEnd _ (DE.val T p v) x) := by
  intro Knot disk ν omega S G E J H P D DE X V op
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := J.fiberBundle
  let _ := J.vectorBundle
  let _ := J.smoothBundle
  let _ := H.fiberBundle
  let _ := H.vectorBundle
  let _ := H.smoothBundle
  intro T hT scalar obs
  obtain ⟨c, σ, τ, hc, hσ, hτ, ht⟩ :=
    one_actual_complex_scalar_and_two_adjoint_sections_resolve_both_the_native_end_and_its_covariant_derivative S T hT
  refine ⟨fun w => pack (scalar c w) (obs σ w) (obs τ w), ?_⟩
  intro z
  obtain ⟨smooth, deriv⟩ := pack_calculus (scalar c) (obs σ) (obs τ) z
  constructor
  · intro hs ho
    exact smooth (hs c hc) (ho σ hσ) (ho τ hτ)
  intro p F hsc had
  have read (d : ℂ) (a b : V) (y : SU2Model) :
      op (pack d a b) y = d • y + ASDAdjoint.AdjointFiber.toEnd SU2Model a y +
        Complex.I • ASDAdjoint.AdjointFiber.toEnd SU2Model b y := pack_apply d a b y
  constructor
  · intro x
    rw [read, hsc, had, had, (ht p x).1, map_add, map_add, map_smul, map_smul]
  intro u v r hdc hda x
  obtain ⟨dc, ec⟩ := hdc c hc
  obtain ⟨ds, es⟩ := hda σ hσ
  obtain ⟨dt, et⟩ := hda τ hτ
  rw [deriv dc ds dt u, pack_bracket, read, ec, es, et, (ht p x).2 v,
    map_add, map_add, map_smul, map_smul]

end KnotHolonomy.ProofExecution20261113.OriginalTrueNativeEndMatricesAndTheirDerivativesHaveOneFormulaForBothPhysicalCharts
