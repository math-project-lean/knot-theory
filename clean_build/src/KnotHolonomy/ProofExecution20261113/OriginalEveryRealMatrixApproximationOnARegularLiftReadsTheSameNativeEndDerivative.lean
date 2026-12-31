import KnotHolonomy.ProofExecution20261113.OriginalEverySmoothEndDerivativeHasTheActualMatrixLawInAllOrdinaryAndLiftedActingFrames
import KnotHolonomy.ProofExecution20261113.OriginalASDEndCoverHasItsActualNativeFrobeniusConnection
import KnotHolonomy.ProofExecution20261113.AdjointTensorChartReadout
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
open KnotHolonomy.Dots.Development.GaugeGeometry
open scoped _root_.Topology ContDiff Manifold Bundle ENNReal NNReal BigOperators InnerProductSpace Classical
set_option maxHeartbeats 890000000
set_option maxRecDepth 85000
set_option synthInstance.maxHeartbeats 3500000
set_option synthInstance.maxSize 6800
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (bracket)
open KnotHolonomy.Dots.Development.SingularAnalysis
open scoped Matrix Matrix.Norms.Elementwise
set_option maxHeartbeats 1050000000
set_option maxRecDepth 113000
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (matrixRead)
open OriginalEverySmoothEndDerivativeHasTheActualMatrixLawInAllOrdinaryAndLiftedActingFrames

namespace KnotHolonomy.ProofExecution20261113.OriginalEveryRealMatrixApproximationOnARegularLiftReadsTheSameNativeEndDerivative

universe u

theorem a_single_actual_frame_almost_everywhere_recovers_the_entire_first_matrix_law_on_an_affine_regular_lift :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    letI := G.ambientCharts
    letI := G.ambientManifold
    let E := S.bundle
    let J := S.adjoint
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    let P := ASDGeometry.Complement G
    let D := S.nativeAdjoint
    let X := Model 4
    let V := ASDAdjoint.AdjointModel
    let b := ASDDomains.coefficientBasis
    let H := S.endGeometry
    letI := H.fiberBundle
    letI := H.vectorBundle
    letI := H.smoothBundle
    let I := P ⊕ Completion.Surface disk
    let C := fun s => S.atlas.charts s
    let χ := fun a : P => extChartAt (𝓡 4) a
    let valid := fun i : I => Sum.elim (fun a => AdjointTensorChartReadout.chartDomain E J a)
      (fun s => ASDGeometry.uniformizingSource G ν (C s).chart) i
    let e := EuclideanSpace.basisFun (Fin 4) ℝ
    let op : Matrix2 ≃⋆ₐ[ℂ] (SU2Model →L[ℂ] SU2Model) := Matrix.toEuclideanCLM
    let Tr := fun a : P => trivializationAt V (ASDAdjoint.Fiber E) a
    let obs := fun i : I => Sum.elim
      (fun (a : P) (v : ASDAdjoint.Section E) (z : X) =>
        (Tr a).continuousLinearMapAt ℝ ((χ a).symm z) (v ((χ a).symm z)))
      (fun (s : Completion.Surface disk) (v : ASDAdjoint.Section E) (z : X) =>
        if h : z ∈ ASDAdjoint.OffAxisSource (G := G) ν (C s).chart then
          (C s).fiberIsometry ⟨z,h⟩ (v (ASDAdjoint.coverPoint ν (C s).chart ⟨z,h⟩)) else 0) i
    let Frame := fun (i : I) (y : X) (p : P) (F : E.Fiber p ≃ₗᵢ[ℂ] SU2Model) =>
      ∀ (γ : ASDAdjoint.Section E) (v : E.Fiber p),
        ASDAdjoint.AdjointFiber.toEnd SU2Model (obs i γ y) (F v) =
          F (ASDAdjoint.AdjointFiber.toEnd (E.Fiber p) (γ p) v)
    let Tan := fun p : P => TangentSpace (𝓡 4) p
    let Via := fun (i : I) (y w : X) (R : ∀ p : P, Tan p → Prop) => Sum.elim
      (fun a : P => R ((χ a).symm y)
        ((trivializationAt X (TangentSpace (𝓡 4) (M := P)) a).symmL ℝ ((χ a).symm y) w))
      (fun s => ∀ h : y ∈ ASDAdjoint.OffAxisSource (G := G) ν (C s).chart,
        R (ASDAdjoint.coverPoint ν (C s).chart ⟨y,h⟩)
          (ASDAdjoint.coverTangent ν (C s).chart ⟨y,h⟩ w)) i
    ∀ (i : I) (W : Set X) (r : Fin 4 → X → V),
      W ⊆ valid i →
      Sum.elim (fun a : P => ∀ z ∈ W, ∀ j (o l : Fin ASDDomains.coefficientDimension),
        b.repr (bracket (r j z) (b l)) o =
          CovariantWeakSobolev.connectionCoefficient V D.val b a j o l z)
        (fun s => ∃ B : X → X →L[ℝ] V →L[ℝ] V,
          ASDAdjoint.CoverConnectionCondition E (C s) J S.reference.val.val D B ∧
          ∀ j z, z ∈ W → bracket (r j z) = B z (e j)) i →
      ∀ (c : X) (L : X ≃L[ℝ] X) (U : Set X),
        let α := fun z => c + L z
        let Reg := fun y : X => Sum.elim (fun _ : P => True)
          (fun s => y ∈ ASDAdjoint.OffAxisSource (G := G) ν (C s).chart) i
        IsOpen U → α '' U ⊆ W → (∀ z ∈ U, Reg (α z)) →
        ∀ (T : ASDWeightedGauge.EndSection E) (A : X → Matrix2),
          ASDWeightedGauge.SmoothEndSection E H T →
          ContinuousOn A U →
          (∀ᵐ z ∂(volume : Measure X).restrict U,
            Via i (α z) 0 fun p _ =>
              ∃ F : E.Fiber p ≃ₗᵢ[ℂ] SU2Model, Frame i (α z) p F ∧
                ∀ x, op (A z) (F x) = F (ASDAdjoint.FrobeniusEnd.toEnd _ (T p) x)) →
          (∀ z ∈ U, ContDiffAt ℝ ∞ A z) ∧
          ∀ z ∈ U, ∀ w : X,
            Via i (α z) (L w) fun p v =>
              ∀ F : E.Fiber p ≃ₗᵢ[ℂ] SU2Model, Frame i (α z) p F → ∀ x,
                let R := matrixRead (∑ j : Fin 4, (L w).ofLp j • r j (α z))
                op (fderiv ℝ A z w + R * A z - A z * R) (F x) =
                  F (ASDAdjoint.FrobeniusEnd.toEnd _ (S.nativeEnd.val T p v) x) := by
  intro Knot disk ν omega S G
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro E J
  let _ := J.fiberBundle
  let _ := J.vectorBundle
  let _ := J.smoothBundle
  intro P D X V b H
  let _ := H.fiberBundle
  let _ := H.vectorBundle
  let _ := H.smoothBundle
  intro I C χ valid e op Tr obs Frame Tan Via i W r hW hr c L U α Reg hU hUW hReg T A hT hA hobs
  obtain ⟨Y, hY⟩ :=
    the_same_actual_native_end_section_reads_its_matrix_and_first_derivative_in_every_true_physical_direction
      S i W r hW hr T hT
  have hmem : ∀ z ∈ U, α z ∈ W := fun z hz => hUW ⟨z, hz, rfl⟩
  have hs : ∀ z ∈ U, ContDiffAt ℝ ∞ Y (α z) := by
    intro z hz
    have hy := hY (α z) (hmem z hz) 0
    have hreg := hReg z hz
    cases i with
    | inl a => exact And.left hy
    | inr s => exact And.left (hy hreg)
  have ha : ContDiff ℝ ∞ α := contDiff_const.add L.contDiff
  have hc : ∀ z ∈ U, ContDiffAt ℝ ∞ (Y ∘ α) z :=
    fun z hz => (hs z hz).comp z ha.contDiffAt
  have he : A =ᵐ[(volume : Measure X).restrict U] (Y ∘ α) := by
    filter_upwards [hobs, ae_restrict_mem hU.measurableSet] with z hzA hz
    have hy := hY (α z) (hmem z hz) 0
    have hreg := hReg z hz
    apply op.injective
    apply ContinuousLinearMap.ext
    intro y
    cases i with
    | inl a =>
      obtain ⟨F, hF, hread⟩ := hzA
      obtain ⟨x, rfl⟩ := F.surjective y
      exact (hread x).trans ((And.right hy F hF x).1.symm)
    | inr s =>
      obtain ⟨F, hF, hread⟩ := hzA hreg
      obtain ⟨x, rfl⟩ := F.surjective y
      exact (hread x).trans ((And.right (hy hreg) F hF x).1.symm)
  have hon : EqOn A (Y ∘ α) U :=
    Measure.eqOn_open_of_ae_eq he hU hA
      (fun z hz => (hc z hz).continuousAt.continuousWithinAt)
  have hg : ∀ z ∈ U, A =ᶠ[𝓝 z] (Y ∘ α) :=
    fun z hz => Filter.mem_of_superset (hU.mem_nhds hz) fun _ ht => hon ht
  refine ⟨fun z hz => (hc z hz).congr_of_eventuallyEq (hg z hz), ?_⟩
  intro z hz w
  have hd : HasFDerivAt α L.toContinuousLinearMap z := L.hasFDerivAt.const_add c
  have hdY := (hs z hz).differentiableAt (by simp)
  have heq : fderiv ℝ A z w = fderiv ℝ Y (α z) (L w) := by
    rw [(hg z hz).fderiv_eq, (hdY.hasFDerivAt.comp z hd).fderiv]
    rfl
  have hval : A z = Y (α z) := hon hz
  rw [heq, hval]
  have hy := hY (α z) (hmem z hz) (L w)
  cases i with
  | inl a =>
    intro F hF x
    exact (And.right hy F hF x).2
  | inr s =>
    intro h F hF x
    exact (And.right (hy h) F hF x).2

end KnotHolonomy.ProofExecution20261113.OriginalEveryRealMatrixApproximationOnARegularLiftReadsTheSameNativeEndDerivative
