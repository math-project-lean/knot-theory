import KnotHolonomy.ProofExecution20261113.OriginalASDFinitePerturbedReferenceHasItsActualCanonicalAxisJets
import KnotHolonomy.ProofExecution20261113.OriginalASDFinitePerturbedReferenceSuppliesItsActualOrbifoldCore
import KnotHolonomy.ProofExecution20261113.OriginalASDActualAxisTensorDescentHasNativeSmoothness
import Mathlib.Analysis.Calculus.UniformLimitsDeriv

noncomputable section

open Set Function Filter Bundle Manifold
open scoped Topology Manifold ContDiff
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.FullContracts20261013.CobordismPerturbations
open KnotHolonomy.ProofExecution20261113.OriginalASDFinitePerturbedReferenceHasItsActualCanonicalAxisJets
open KnotHolonomy.ProofExecution20261113.OriginalASDFinitePerturbedReferenceSuppliesItsActualOrbifoldCore

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 6500000
set_option synthInstance.maxHeartbeats 650000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDPerturbedReferenceAxisJetsHaveTheirActualLimit

universe u

open private originalAxisTensorLift originalAxisTensorLift_value from KnotHolonomy.ProofExecution20261113.OriginalASDActualAxisTensorDescentHasNativeSmoothness

abbrev ReferenceAxisTensor :=
  ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Model 4) ASDAdjoint.AdjointModel

abbrev ReferenceAxisJet (j : ℕ) :=
  ContinuousMultilinearMap ℝ (fun _ : Fin j => Model 4) ReferenceAxisTensor

/-- The locally uniform limits and their order-zero identification are the analytic inputs. -/
def ExpectedWholeB2549 : Prop :=
  ∀ {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d ν omega) (P : Data K) (Pₙ : ℕ → Data K)
    (V : ∀ side, SmoothGradientOutput ν (P.family side))
    (hFamily : ∀ n, (Pₙ n).family = P.family),
    (∀ (n : ℕ) (side : Bool) (i : ℕ),
      (Pₙ n).fixed side i = if i < n then P.fixed side i else 0) →
    (∀ (n : ℕ) (side : Bool) (i : ℕ),
      (Pₙ n).transition side i = if i < n then P.transition side i else 0) →
    (ν : ℝ) ≠ 0 → S.GeometryConditions → P.CutoffConditions →
    (∀ n, (Pₙ n).CutoffConditions) →
    let G := S.completion
    let J := S.adjoint
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    ∀ (R0 : EndRestrictionOutput S S.reference.val.val)
      (W0 : ASDClosedGraph.TwoForm S.bundle) (Wₙ : ℕ → ASDClosedGraph.TwoForm S.bundle),
      (∀ (side : Bool) (r : Completion.PositiveTime) (hr : 1 < r.val),
        R0.connection side r hr = S.boundary side) →
      LiftRepresents S P V S.reference.val.val R0 W0 →
      (∀ n, LiftRepresents S (Pₙ n) ((hFamily n).symm ▸ V) S.reference.val.val R0 (Wₙ n)) →
      ∀ (L : ∀ (_s : Completion.Surface d) (j : ℕ), Model 4 → ReferenceAxisJet j),
        (∀ (s : Completion.Surface d) (j : ℕ),
          TendstoLocallyUniformlyOn
            (fun n => iteratedFDeriv ℝ j (canonicalFiniteAxisRead S (Wₙ n) s))
            (L s j) atTop
            (ASDGeometry.uniformizingSource G ν (S.atlas.charts s).chart)) →
        (∀ s : Completion.Surface d,
          EqOn (fun z => L s 0 z (fun _ : Fin 0 => 0)) (canonicalFiniteAxisRead S W0 s)
            (ASDGeometry.uniformizingSource G ν (S.atlas.charts s).chart)) →
        ∀ s : Completion.Surface d,
          let C := S.atlas.charts s
          let U := ASDGeometry.uniformizingSource G ν C.chart
          let F := canonicalFiniteAxisRead S W0 s
          ContDiffOn ℝ ∞ F U ∧
          (∀ j : ℕ, EqOn (L s j) (iteratedFDeriv ℝ j F) U) ∧
          (∀ (y : ASDAdjoint.OffAxisSource ν C.chart) (v : Fin 2 → Model 4),
            F y.val v = C.fiberIsometry y
              (W0 (ASDAdjoint.coverPoint ν C.chart y)
                (fun i => ASDAdjoint.coverTangent ν C.chart y (v i)))) ∧
          (∀ z ∈ U, ASDGeometry.normalProjection z = 0 →
            ∀ j : ℕ, iteratedFDeriv ℝ j F z = 0) ∧
          ∀ z ∈ U, LocalChartRead S W0 s z

private theorem smooth_of_locally_uniform_jet_limits
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {U : Set X} (hU : IsOpen U) (fₙ : ℕ → X → Y) (f : X → Y)
    (L : ∀ j : ℕ, X → ContinuousMultilinearMap ℝ (fun _ : Fin j => X) Y)
    (hSmooth : ∀ n, ContDiffOn ℝ ∞ (fₙ n) U)
    (hLimits : ∀ j, TendstoLocallyUniformlyOn (fun n => iteratedFDeriv ℝ j (fₙ n)) (L j) atTop U)
    (hRead : EqOn (fun x => L 0 x (fun _ : Fin 0 => 0)) f U) :
    ContDiffOn ℝ ∞ f U ∧ ∀ j : ℕ, EqOn (L j) (iteratedFDeriv ℝ j f) U := by
  have hDerivative (j : ℕ) (x : X) (hx : x ∈ U) :
      HasFDerivAt (L j)
        (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) => X) Y (L (j + 1) x)) x := by
    let curry := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) => X) Y
    have hNext := curry.isometry.uniformContinuous.comp_tendstoLocallyUniformlyOn (hLimits (j + 1))
    have hApprox (n : ℕ) (y : X) (hy : y ∈ U) :
        HasFDerivAt (iteratedFDeriv ℝ j (fₙ n))
          (curry (iteratedFDeriv ℝ (j + 1) (fₙ n) y)) y := by
      have hApproxSmooth : ContDiffAt ℝ 1 (iteratedFDeriv ℝ j (fₙ n)) y :=
        ((hSmooth n).contDiffAt (hU.mem_nhds hy)).iteratedFDeriv_right (by simp)
      simpa only [fderiv_iteratedFDeriv, Function.comp_apply, curry] using
        (hApproxSmooth.differentiableAt (by simp)).hasFDerivAt
    exact hasFDerivAt_of_tendstoLocallyUniformlyOn hU hNext hApprox
      (fun _ hy => (hLimits j).tendsto_at hy) hx
  let jets (x : X) : FormalMultilinearSeries ℝ X Y := fun j => L j x
  have hTaylor : HasFTaylorSeriesUpToOn (∞ : ℕ∞ω) f jets U := by
    refine ⟨?_, ?_, ?_⟩
    · intro x hx
      change (L 0 x).curry0 = f x
      rw [ContinuousMultilinearMap.curry0_apply]
      exact hRead hx
    · intro j _ x hx
      exact (hDerivative j x hx).hasFDerivWithinAt
    · intro j _ x hx
      exact (hDerivative j x hx).continuousAt.continuousWithinAt
  refine ⟨hTaylor.contDiffOn, ?_⟩
  intro j x hx
  exact (hTaylor.eq_iteratedFDerivWithin_of_uniqueDiffOn (by simp) hU.uniqueDiffOn hx).trans
    (iteratedFDerivWithin_of_isOpen j hU hx)

theorem the_same_reference_axis_jets_have_their_actual_limit : ExpectedWholeB2549.{u} := by
  intro K d ν omega S P Pₙ V hFamily hFix hTrans hν hGeom _hCut hCutₙ G J
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := J.fiberBundle
  let _ := J.vectorBundle
  let _ := J.smoothBundle
  intro R0 W0 Wₙ hRef _hLift hLiftₙ L hLimits hRead s C U F
  have hFinite (n : ℕ) := finiteReferenceHasItsActualCanonicalAxisJets
    S (Pₙ n) ((hFamily n).symm ▸ V) (fun _ => n) hν
    (fun side i hi => by rw [hFix n side i, ite_eq_right (not_lt_of_ge hi)])
    (fun side i hi => by rw [hTrans n side i, ite_eq_right (not_lt_of_ge hi)])
    hGeom (hCutₙ n) R0 (Wₙ n) hRef (hLiftₙ n)
  have hOpen : IsOpen U := C.uniformizing_open
  obtain ⟨hSmooth, hExact⟩ := smooth_of_locally_uniform_jet_limits hOpen
    (fun n => canonicalFiniteAxisRead S (Wₙ n) s) F (L s)
    (fun n => (hFinite n s).1) (hLimits s) (hRead s)
  have hPhysical (y : ASDAdjoint.OffAxisSource ν C.chart) (v : Fin 2 → Model 4) :
      F y.val v = C.fiberIsometry y
        (W0 (ASDAdjoint.coverPoint ν C.chart y)
          (fun i => ASDAdjoint.coverTangent ν C.chart y (v i))) := by
    have hy : y.val ∈ (ASDAdjoint.OffAxisSource ν (S.atlas.charts s).chart : Set (Model 4)) :=
      y.property
    have hBranch : F y.val =
        originalAxisTensorLift S.bundle C (fun q => (W0 q).toContinuousMultilinearMap) y := by
      change canonicalFiniteAxisRead S W0 s y.val = _
      unfold canonicalFiniteAxisRead
      rw [dite_eq_left hy]
    exact (congrArg (fun T => T v) hBranch).trans
      (originalAxisTensorLift_value S.bundle C (fun q => (W0 q).toContinuousMultilinearMap) y v)
  refine ⟨hSmooth, hExact, hPhysical, ?_, ?_⟩
  · intro z hz hzAxis j
    have hZero (n : ℕ) : iteratedFDeriv ℝ j (canonicalFiniteAxisRead S (Wₙ n) s) z = 0 := by
      obtain ⟨O, _, hzO, _, _, hZero⟩ := (hFinite n s).2.2.1 z hz hzAxis
      exact hZero j z hzO
    have hTendsto := (hLimits s j).tendsto_at hz
    have hTendstoZero :
        Tendsto (fun n => iteratedFDeriv ℝ j (canonicalFiniteAxisRead S (Wₙ n) s) z)
          atTop (𝓝 (0 : ReferenceAxisJet j)) := by
      simpa only [hZero] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ReferenceAxisJet j)) atTop (𝓝 0))
    exact (hExact j hz).symm.trans (tendsto_nhds_unique hTendsto hTendstoZero)
  · intro z hz
    exact ⟨U, F, hOpen, hz, subset_rfl, hSmooth, fun y _ v => hPhysical y v⟩

end KnotHolonomy.ProofExecution20261113.OriginalASDPerturbedReferenceAxisJetsHaveTheirActualLimit
