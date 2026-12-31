import KnotHolonomy.ProofExecution20261113.OriginalAnOrdinaryAdjointAndScalarGermReadsTheTruePhysicalPullbackAndAllRealDirections
import KnotHolonomy.ProofExecution20261113.OriginalTrueNativeEndMatricesAndTheirDerivativesHaveOneFormulaForBothPhysicalCharts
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
open private cover_chain_rule from
  KnotHolonomy.ProofExecution20261113.OriginalASDEndCoverHasItsActualNativeFrobeniusConnection
open OriginalASDDataToCoulombQuotient (original_actual_cover_adjoint_coefficient_of_smooth_native_section)
open OriginalAnOrdinaryAdjointAndScalarGermReadsTheTruePhysicalPullbackAndAllRealDirections OriginalTrueNativeEndMatricesAndTheirDerivativesHaveOneFormulaForBothPhysicalCharts

namespace KnotHolonomy.ProofExecution20261113.OriginalEverySmoothEndDerivativeHasTheActualMatrixLawInAllOrdinaryAndLiftedActingFrames

universe u

theorem the_same_actual_native_end_section_reads_its_matrix_and_first_derivative_in_every_true_physical_direction :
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
      ∀ (T : ASDWeightedGauge.EndSection E), ASDWeightedGauge.SmoothEndSection E H T →
        ∃ Y : X → Matrix2, ∀ z ∈ W, ∀ w : X,
          Via i z w fun p v =>
            ContDiffAt ℝ ∞ Y z ∧
            ∀ F : E.Fiber p ≃ₗᵢ[ℂ] SU2Model, Frame i z p F → ∀ x,
              op (Y z) (F x) = F (ASDAdjoint.FrobeniusEnd.toEnd _ (T p) x) ∧
              let R := matrixRead (∑ j : Fin 4, w.ofLp j • r j z)
              op (fderiv ℝ Y z w + R * Y z - Y z * R) (F x) =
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
  intro I C χ valid e op Tr obs Frame Tan Via i W r hW hr T hT
  have hEnd :=
    the_actual_end_readout_has_the_same_first_matrix_derivative_in_every_frame_reading_the_adjoint_section
      S T hT
  cases i with
  | inl a =>
    let scalar : (P → ℂ) → X → ℂ := fun c => c ∘ (χ a).symm
    obtain ⟨Y,hY⟩ := hEnd scalar (obs (.inl a))
    refine ⟨Y, ?_⟩
    intro z hz w
    let p := (χ a).symm z
    let v := (trivializationAt X (TangentSpace (𝓡 4) (M := P)) a).symmL ℝ p w
    have h :=
      the_actual_ordinary_connection_coefficient_gives_the_full_scalar_and_adjoint_pullback_rule_in_true_tangent_vectors
        S a z (fun j => r j z) (hW hz) (hr z hz)
    refine ⟨(hY z).1 (fun c hc => (h.1 c hc).1) (fun σ hσ => (h.2 σ hσ).1), ?_⟩
    intro F hF x
    have hy := (hY z).2 p F (fun _ => rfl) hF
    refine ⟨hy.1 x, hy.2 w v (∑ j : Fin 4, w.ofLp j • r j z) ?_ ?_ x⟩
    · intro c hc
      exact ⟨(h.1 c hc).1.differentiableAt (by simp), (h.1 c hc).2 w⟩
    intro σ hσ
    refine ⟨(h.2 σ hσ).1.differentiableAt (by simp), ?_⟩
    intro y
    let γ : ASDAdjoint.Section E :=
      Function.update (fun q => (0 : ASDAdjoint.Fiber E q)) p (D.val σ p v)
    have hγ : γ p = D.val σ p v := Function.update_self _ _ _
    have hh := hF γ y
    change ASDAdjoint.AdjointFiber.toEnd SU2Model
      ((Tr a).continuousLinearMapAt ℝ p (γ p)) (F y) =
      F (ASDAdjoint.AdjointFiber.toEnd _ (γ p) y) at hh
    rw [hγ] at hh
    exact (congrArg (fun t : V => ASDAdjoint.AdjointFiber.toEnd SU2Model t (F y))
      ((h.2 σ hσ).2 w)).trans hh
  | inr s =>
    change ∃ B : X → X →L[ℝ] V →L[ℝ] V,
      ASDAdjoint.CoverConnectionCondition E (C s) J S.reference.val.val D B ∧
      ∀ j z, z ∈ W → bracket (r j z) = B z (e j) at hr
    obtain ⟨B,hB,hrB⟩ := hr
    let U := ASDAdjoint.OffAxisSource (G := G) ν (C s).chart
    let scalar (c : P → ℂ) (y : X) :=
      if h : y ∈ U then c (ASDAdjoint.coverPoint ν (C s).chart ⟨y,h⟩) else 0
    have hscalar (c : P → ℂ) (y : U) :
        scalar c y.val = c (ASDAdjoint.coverPoint ν (C s).chart y) := by
      unfold scalar
      rw [dite_eq_left y.property]
    have hlift (σ : ASDAdjoint.Section E) (y : U) :
        ASDAdjoint.localLift E (C s) σ y.val =
          (C s).fiberIsometry y (σ (ASDAdjoint.coverPoint ν (C s).chart y)) := by
      unfold ASDAdjoint.localLift
      rw [dite_eq_left y.property]
    have hsm (σ : ASDAdjoint.Section E) (hσ : ASDAdjoint.SmoothSection E J σ) (y : U) :
        ContDiffAt ℝ ∞ (ASDAdjoint.localLift E (C s) σ) y.val := by
      let O : TopologicalSpace.Opens X := ⟨U,(C s).offAxis_open⟩
      apply ContMDiffAt.contDiffAt
      apply (contMDiffAt_subtype_iff (x := (show O from y))).mp
      rw [show (fun u : O => ASDAdjoint.localLift E (C s) σ u.val) =
        (fun u : O => (C s).fiberIsometry u (σ (ASDAdjoint.coverPoint ν (C s).chart u)))
        from funext (hlift σ)]
      exact (original_actual_cover_adjoint_coefficient_of_smooth_native_section
        E J (C s) σ hσ).contMDiffAt
    obtain ⟨Y,hY⟩ := hEnd scalar (ASDAdjoint.localLift E (C s))
    refine ⟨Y, ?_⟩
    intro z hz w hoff
    let u : U := ⟨z,hoff⟩
    let p := ASDAdjoint.coverPoint ν (C s).chart u
    let v := ASDAdjoint.coverTangent ν (C s).chart u w
    have hc (c : P → ℂ) (h : ContMDiff (𝓡 4) 𝓘(ℝ,ℂ) ∞ c) :=
      cover_chain_rule G ν (C s).chart c h (scalar c) (hscalar c) u w
    refine ⟨(hY z).1 (fun c h => (hc c h).1) (fun σ h => hsm σ h u), ?_⟩
    intro F hF x
    have hy := (hY z).2 p F (fun c => hscalar c u) hF
    refine ⟨hy.1 x, hy.2 w v (∑ j : Fin 4, w.ofLp j • r j z) ?_ ?_ x⟩
    · intro c h
      exact ⟨(hc c h).1.differentiableAt (by simp), (hc c h).2⟩
    intro σ hσ
    refine ⟨(hsm σ hσ u).differentiableAt (by simp), ?_⟩
    intro y
    have hw : (∑ j : Fin 4, w.ofLp j • e j) = w := e.sum_repr w
    have hbr : bracket (∑ j : Fin 4, w.ofLp j • r j z) = B z w := by
      have hb (j : Fin 4) := hrB j z hz
      simpa only [map_sum, map_smul, hb] using congrArg (B z) hw
    have hd := hB.2.2 σ hσ u w
    rw [fderivWithin_of_mem_nhds ((C s).offAxis_open.mem_nhds u.property)] at hd
    let γ : ASDAdjoint.Section E :=
      Function.update (fun q => (0 : ASDAdjoint.Fiber E q)) p (D.val σ p v)
    have hγ : γ p = D.val σ p v := Function.update_self _ _ _
    have hh := hF γ y
    change ASDAdjoint.AdjointFiber.toEnd SU2Model
      (ASDAdjoint.localLift E (C s) γ u.val) (F y) =
      F (ASDAdjoint.AdjointFiber.toEnd _ (γ p) y) at hh
    rw [hlift γ u] at hh
    change ASDAdjoint.AdjointFiber.toEnd SU2Model ((C s).fiberIsometry u (γ p)) (F y) = _ at hh
    rw [hγ] at hh
    rw [hbr]
    exact (congrArg (fun t : V => ASDAdjoint.AdjointFiber.toEnd SU2Model t (F y)) hd).trans hh

end KnotHolonomy.ProofExecution20261113.OriginalEverySmoothEndDerivativeHasTheActualMatrixLawInAllOrdinaryAndLiftedActingFrames
