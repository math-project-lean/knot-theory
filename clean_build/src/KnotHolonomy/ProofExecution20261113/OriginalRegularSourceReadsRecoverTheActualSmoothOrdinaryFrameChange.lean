import KnotHolonomy.ProofExecution20261113.AdjointUnitaryFrame
import KnotHolonomy.ProofExecution20261113.OriginalASDReferenceAndAffineConnectionHaveTheirActualCartanAction
import KnotHolonomy.ProofExecution20261113.OriginalASDNativeGaugeActsOnOriginalConnections
import KnotHolonomy.ProofExecution20261113.OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature
import KnotHolonomy.ProofExecution20261113.OriginalASDOrbifoldOverlapCarriesItsActualFullEndTransition
import KnotHolonomy.ProofExecution20261113.OriginalFiniteDeckKeepsItsActualSpatialAndAdjointActions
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
open Set Filter Function MeasureTheory Manifold Bundle Module
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open scoped _root_.Topology ContDiff Manifold BigOperators Bundle ENNReal NNReal InnerProductSpace
open KnotHolonomy.ProofExecution20261113
open OriginalUnitBallDilationPreservesItsActualFormFiberNorms (E4 V)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (bracket matrixRead actualAd unitaryFrame the_original_adjoint_rows_read_the_same_unitary_matrix)
open OriginalFiniteDeckKeepsItsActualSpatialAndAdjointActions
set_option maxHeartbeats 23000000
set_option synthInstance.maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open ASDSectors (SU2Model)
open scoped Matrix Matrix.Norms.Elementwise
set_option maxHeartbeats 26000000
set_option maxRecDepth 20000

namespace KnotHolonomy.ProofExecution20261113.OriginalRegularSourceReadsRecoverTheActualSmoothOrdinaryFrameChange

universe u

open private globalize_section_germ from
  KnotHolonomy.ProofExecution20261113.OriginalASDReferenceAndAffineConnectionHaveTheirActualCartanAction
open private matrixOperator matrixOperator_read from
  KnotHolonomy.ProofExecution20261113.OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature

/-- Both adjoint coordinates come from the same original Hermitian fiber.
The unitary acting on the model goes from ordinary coordinates to source
coordinates, so that the ordinary frame occurs inverted on the right. -/
private theorem unitary_on_common_fiber
    {K : Representative} {disk : ImmersedDisk K}
    {G : Completion.Geometry disk}
    (E : ASDSectors.FramedSU2Bundle.{u} disk G)
    (p : ASDGeometry.Complement G)
    (R L : ASDAdjoint.Fiber E p ≃ₗᵢ[ℝ] V)
    (e f : E.Fiber p ≃ₗᵢ[ℂ] SU2Model)
    (he : ∀ t, ASDAdjoint.AdjointFiber.toEnd _ (R t) =
      ASDAdjoint.conjugateInFrame E p e t)
    (hf : ∀ t, ASDAdjoint.AdjointFiber.toEnd _ (L t) =
      ASDAdjoint.conjugateInFrame E p f t) :
    ∃ U : SU2Model ≃ₗᵢ[ℂ] SU2Model, ∀ (x : V) (v : SU2Model),
      U (ASDAdjoint.AdjointFiber.toEnd SU2Model x (U.symm v)) =
        ASDAdjoint.AdjointFiber.toEnd SU2Model ((R.symm.trans L) x) v := by
  let U := e.symm.trans f
  refine ⟨U, ?_⟩
  intro x v
  let t := R.symm x
  have hrt : R t = x := R.apply_symm_apply x
  have hx : ASDAdjoint.AdjointFiber.toEnd SU2Model x =
      ASDAdjoint.conjugateInFrame E p e t := by
    have h := he t
    rw [hrt] at h
    exact h
  have hu : U.symm v = e (f.symm v) := rfl
  have harg : e.symm (U.symm v) = f.symm v := by
    rw [hu, e.symm_apply_apply]
  have houtput (y : E.Fiber p) : U (e y) = f y := by
    change f (e.symm (e y)) = f y
    rw [e.symm_apply_apply]
  change U (ASDAdjoint.AdjointFiber.toEnd SU2Model x (U.symm v)) =
    ASDAdjoint.AdjointFiber.toEnd SU2Model (L t) v
  rw [hx, hf t]
  change U (e (ASDAdjoint.AdjointFiber.toEnd _ t (e.symm (U.symm v)))) =
    f (ASDAdjoint.AdjointFiber.toEnd _ t (f.symm v))
  rw [harg, houtput]

/-- Read the unitary on the original model in the fixed matrix convention.
Both identities follow from the corresponding inverse equations on vectors. -/
private theorem matrix_of_model_unitary
    (A : V ≃ₗᵢ[ℝ] V)
    (U : SU2Model ≃ₗᵢ[ℂ] SU2Model)
    (hU : ∀ (x : V) (v : SU2Model),
      U (ASDAdjoint.AdjointFiber.toEnd SU2Model x (U.symm v)) =
        ASDAdjoint.AdjointFiber.toEnd SU2Model (A x) v) :
    ∃ D : Matrix2, star D * D = 1 ∧ D * star D = 1 ∧
      ∀ x : V, matrixRead (A x) = D * matrixRead x * star D := by
  let D := matrixOperator.symm (U : SU2Model →L[ℂ] SU2Model)
  have hD : matrixOperator D = (U : SU2Model →L[ℂ] SU2Model) :=
    matrixOperator.apply_symm_apply _
  have hS : matrixOperator (star D) = (U.symm : SU2Model →L[ℂ] SU2Model) := by
    rw [map_star, hD]
    exact U.star_eq_symm
  refine ⟨D, ?_, ?_, ?_⟩
  · apply matrixOperator.injective
    change matrixOperator (star D * D) = matrixOperator 1
    rw [map_mul, hS, hD, map_one]
    apply ContinuousLinearMap.ext
    intro v
    exact U.symm_apply_apply v
  · apply matrixOperator.injective
    change matrixOperator (D * star D) = matrixOperator 1
    rw [map_mul, hD, hS, map_one]
    apply ContinuousLinearMap.ext
    intro v
    exact U.apply_symm_apply v
  · intro x
    apply matrixOperator.injective
    change matrixOperator (matrixRead (A x)) = matrixOperator (D * matrixRead x * star D)
    rw [matrixOperator_read, map_mul, map_mul, hD, hS, matrixOperator_read]
    apply ContinuousLinearMap.ext
    intro v
    exact (hU x v).symm

/-- The pointwise factorization is with respect to the forward linear map
of the specified trivialization, including at points away from its center. -/
private theorem factor_source_reading
    {K : Representative} {disk : ImmersedDisk K}
    {G : Completion.Geometry disk}
    (E : ASDSectors.FramedSU2Bundle.{u} disk G)
    (J : ASDAdjoint.Geometry E) :
    letI := J.fiberBundle
    letI := J.vectorBundle
    ∀ (a p : ASDGeometry.Complement G),
      let T := trivializationAt V (ASDAdjoint.Fiber E) a
      p ∈ T.baseSet →
      ∀ (r : ASDAdjoint.Fiber E p →L[ℝ] V)
        (L : ASDAdjoint.Fiber E p ≃ₗᵢ[ℝ] V)
        (f : E.Fiber p ≃ₗᵢ[ℂ] SU2Model),
        (∀ t, r t = L t) →
        (∀ t, ASDAdjoint.AdjointFiber.toEnd _ (L t) =
          ASDAdjoint.conjugateInFrame E p f t) →
        ∃ A : V ≃ₗᵢ[ℝ] V,
          (∀ t, r t = A (T.continuousLinearMapAt ℝ p t)) ∧
          ∃ D : Matrix2, star D * D = 1 ∧ D * star D = 1 ∧
            ∀ x : V, matrixRead (A x) = D * matrixRead x * star D := by
  letI := J.fiberBundle
  letI := J.vectorBundle
  intro a p T hp r L f hr hf
  let R := AdjointUnitaryFrame.frameIsometry E J a p hp
  let e := J.unitaryFrame a p hp
  have he : ∀ t, ASDAdjoint.AdjointFiber.toEnd _ (R t) =
      ASDAdjoint.conjugateInFrame E p e t := by
    intro t
    exact J.frame_conjugation a p hp t
  have hR (t : ASDAdjoint.Fiber E p) : T.continuousLinearMapAt ℝ p t = R t := by
    rw [T.continuousLinearMapAt_apply_of_mem ℝ hp]
    rfl
  let A := R.symm.trans L
  have hfactor (t : ASDAdjoint.Fiber E p) :
      r t = A (T.continuousLinearMapAt ℝ p t) := by
    rw [hr t, hR t]
    change L t = L (R.symm (R t))
    rw [R.symm_apply_apply]
  obtain ⟨U, hU⟩ := unitary_on_common_fiber E p R L e f he hf
  exact ⟨A, hfactor, matrix_of_model_unitary A U hU⟩

/-- A single smooth global section has the prescribed constant reading
throughout a neighborhood in the ordinary trivialization. -/
private theorem global_constant_reading
    {K : Representative} {disk : ImmersedDisk K}
    {G : Completion.Geometry disk}
    (E : ASDSectors.FramedSU2Bundle.{u} disk G)
    (J : ASDAdjoint.Geometry E) :
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    ∀ (a p : ASDGeometry.Complement G),
      let T := trivializationAt V (ASDAdjoint.Fiber E) a
      p ∈ T.baseSet → ∀ v : V,
        ∃ Y : ASDAdjoint.Section E, ASDAdjoint.SmoothSection E J Y ∧
          ∀ᶠ y in 𝓝 p, T.continuousLinearMapAt ℝ y (Y y) = v := by
  letI := G.ambientT2
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro a p T hp v
  let ψ : ASDAdjoint.Section E := fun y => T.symmL ℝ y v
  have hlocal (y : ASDGeometry.Complement G) (hy : y ∈ T.baseSet) :
      T.continuousLinearMapAt ℝ y (ψ y) = v :=
    T.continuousLinearMapAt_symmL hy v
  have hψ : ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, V)) ∞
      (fun x => (⟨x, ψ x⟩ : TotalSpace V (ASDAdjoint.Fiber E))) T.baseSet := by
    intro x hx
    apply ContMDiffAt.contMDiffWithinAt
    apply (T.contMDiffAt_section_iff (IB := 𝓡 4) hx).mpr
    apply (contMDiffAt_const (c := v)).congr_of_eventuallyEq
    filter_upwards [T.open_baseSet.mem_nhds hx] with y hy
    change (T ⟨y, ψ y⟩).2 = v
    rw [← T.continuousLinearMapAt_apply_of_mem ℝ hy]
    exact hlocal y hy
  obtain ⟨Y, hY, hnear⟩ :=
    globalize_section_germ T.baseSet T.open_baseSet ψ hψ p hp
  refine ⟨Y, hY, ?_⟩
  filter_upwards [hnear, T.open_baseSet.mem_nhds hp] with y hy hyT
  rw [hy]
  exact hlocal y hyT

/-- Smoothness is tested column by column. The witnesses can depend on
both the point and the vector, since the equality holds as a germ. -/
private theorem smooth_from_local_columns
    (W : Set (Model 4)) (τ : Model 4 → V ≃ₗᵢ[ℝ] V)
    (hcol : ∀ z ∈ W, ∀ v : V, ∃ g : Model 4 → V,
      ContDiffOn ℝ ∞ g W ∧ ∀ᶠ w in 𝓝 z, g w = τ w v) :
    ContDiffOn ℝ ∞ (fun z => (τ z).toContinuousLinearEquiv.toContinuousLinearMap) W := by
  apply contDiffOn_clm_apply.mpr
  intro v z hz
  obtain ⟨g, hg, hnear⟩ := hcol z hz v
  have hEq : (fun w => τ w v) =ᶠ[𝓝 z] g := by
    filter_upwards [hnear] with w hw
    exact hw.symm
  exact (hg z hz).congr_of_eventuallyEq_of_mem
    (hEq.filter_mono nhdsWithin_le_nhds) hz

theorem smooth_readings_of_global_sections_recover_the_physical_ordinary_transition_and_each_constant_germ :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    let E := S.bundle
    let J := S.adjoint
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    let P := ASDGeometry.Complement G
    ∀ (a : P) (W : Set (Model 4)) (q : Model 4 → P)
      (ρ : ∀ z, ASDAdjoint.Fiber E (q z) →L[ℝ] V),
      let T := trivializationAt V (ASDAdjoint.Fiber E) a
      let read := fun (Y : ASDAdjoint.Section E) z => ρ z (Y (q z))
      IsOpen W → ContinuousOn q W → MapsTo q W T.baseSet →
      (∀ z ∈ W, ∃ (L : ASDAdjoint.Fiber E (q z) ≃ₗᵢ[ℝ] V)
          (U : E.Fiber (q z) ≃ₗᵢ[ℂ] SU2Model),
        (∀ v, ρ z v = L v) ∧ ∀ v, ASDAdjoint.AdjointFiber.toEnd _ (L v) =
          ASDAdjoint.conjugateInFrame E (q z) U v) →
      (∀ Y : ASDAdjoint.Section E, ASDAdjoint.SmoothSection E J Y → ContDiffOn ℝ ∞ (read Y) W) →
      ∃ τ : Model 4 → V ≃ₗᵢ[ℝ] V,
        ContDiffOn ℝ ∞ (fun z => (τ z).toContinuousLinearEquiv.toContinuousLinearMap) W ∧
        (∀ z ∈ W, ∀ v, ρ z v = τ z (T.continuousLinearMapAt ℝ (q z) v)) ∧
        (∀ z ∈ W, ∃ D : Matrix2, star D * D = 1 ∧ D * star D = 1 ∧
          ∀ v : V, matrixRead (τ z v) = D * matrixRead v * star D) ∧
        ∀ z ∈ W, ∀ v : V, ∃ Y : ASDAdjoint.Section E, ASDAdjoint.SmoothSection E J Y ∧
          (∀ᶠ y in 𝓝 (q z), T.continuousLinearMapAt ℝ y (Y y) = v) ∧
          ∀ᶠ w in 𝓝 z, read Y w = τ w v := by
  classical
  intro K disk ν omega S G
  letI := G.ambientT2
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro E J
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro P a W q ρ T read hW hq hT hframes hsmooth
  have hpoint (z : Model 4) (hz : z ∈ W) :
      ∃ A : V ≃ₗᵢ[ℝ] V,
        (∀ t, ρ z t = A (T.continuousLinearMapAt ℝ (q z) t)) ∧
        ∃ D : Matrix2, star D * D = 1 ∧ D * star D = 1 ∧
          ∀ x : V, matrixRead (A x) = D * matrixRead x * star D := by
    obtain ⟨L, f, hr, hf⟩ := hframes z hz
    exact factor_source_reading E J a (q z) (hT hz) (ρ z) L f hr hf
  let τ : Model 4 → V ≃ₗᵢ[ℝ] V := fun z =>
    if hz : z ∈ W then (hpoint z hz).choose else LinearIsometryEquiv.refl ℝ V
  have hchosen (z : Model 4) (hz : z ∈ W) :
      (∀ t, ρ z t = τ z (T.continuousLinearMapAt ℝ (q z) t)) ∧
      ∃ D : Matrix2, star D * D = 1 ∧ D * star D = 1 ∧
        ∀ x : V, matrixRead (τ z x) = D * matrixRead x * star D := by
    dsimp only [τ]
    rw [dif_pos hz]
    exact (hpoint z hz).choose_spec
  have hread (z : Model 4) (hz : z ∈ W) (v : V) :
      ∃ Y : ASDAdjoint.Section E, ASDAdjoint.SmoothSection E J Y ∧
        (∀ᶠ y in 𝓝 (q z), T.continuousLinearMapAt ℝ y (Y y) = v) ∧
        ∀ᶠ w in 𝓝 z, read Y w = τ w v := by
    obtain ⟨Y, hY, hgerm⟩ := global_constant_reading E J a (q z) (hT hz) v
    refine ⟨Y, hY, hgerm, ?_⟩
    have hcont : ContinuousAt q z := hq.continuousAt (hW.mem_nhds hz)
    have hpull : ∀ᶠ w in 𝓝 z, T.continuousLinearMapAt ℝ (q w) (Y (q w)) = v :=
      hcont.tendsto.eventually hgerm
    filter_upwards [hW.mem_nhds hz, hpull] with w hw hvalue
    change ρ w (Y (q w)) = τ w v
    rw [(hchosen w hw).1, hvalue]
  refine ⟨τ, ?_, fun z hz => (hchosen z hz).1, fun z hz => (hchosen z hz).2, hread⟩
  apply smooth_from_local_columns W τ
  intro z hz v
  obtain ⟨Y, hY, _, hnear⟩ := hread z hz v
  exact ⟨read Y, hsmooth Y hY, hnear⟩

end KnotHolonomy.ProofExecution20261113.OriginalRegularSourceReadsRecoverTheActualSmoothOrdinaryFrameChange
