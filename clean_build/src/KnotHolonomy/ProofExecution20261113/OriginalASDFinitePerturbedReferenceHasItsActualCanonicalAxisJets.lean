import KnotHolonomy.ProofExecution20261113.OriginalASDFinitePerturbedReferenceSuppliesItsActualOrbifoldCore
import KnotHolonomy.ProofExecution20261113.OriginalASDFiniteEndLiftVanishesNearItsActualSurface
import KnotHolonomy.ProofExecution20261113.OriginalASDActualAxisTensorDescentHasNativeSmoothness
import KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalHodgePreservesItsNativeSmoothTwoForms

noncomputable section

open Set Function Filter Bundle Manifold
open scoped Topology Manifold ContDiff
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.FullContracts20261013.CobordismPerturbations
open KnotHolonomy.ProofExecution20261113.OriginalASDFinitePerturbedReferenceSuppliesItsActualOrbifoldCore
open KnotHolonomy.ProofExecution20261113.OriginalASDFiniteEndLiftVanishesNearItsActualSurface

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 650000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDFinitePerturbedReferenceHasItsActualCanonicalAxisJets

universe u

open private originalAxisTensorLift originalAxisTensorLift_value from KnotHolonomy.ProofExecution20261113.OriginalASDActualAxisTensorDescentHasNativeSmoothness
open private actual_off_axis_source_iff from KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalHodgePreservesItsNativeSmoothTwoForms

/-- The literal cover read with zero values at the points outside the off-axis source. -/
def canonicalFiniteAxisRead {K : Representative} {d : ImmersedDisk K}
    {ν : ℕ} {omega : ℝ} (S : ASDSetup.Raw.{u} d ν omega)
    (W0 : ASDClosedGraph.TwoForm S.bundle) (s : Completion.Surface d) :
    Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Model 4) ASDAdjoint.AdjointModel := by
  classical
  exact fun z =>
    if hz : z ∈ (ASDAdjoint.OffAxisSource ν (S.atlas.charts s).chart : Set (Model 4)) then
      originalAxisTensorLift S.bundle (S.atlas.charts s)
        (fun q => (W0 q).toContinuousMultilinearMap) ⟨z, hz⟩
    else 0

def ExpectedWholeB2548 : Prop :=
  ∀ {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d ν omega) (P : Data K)
    (V : ∀ side, SmoothGradientOutput ν (P.family side)) (n : Bool → ℕ),
    (ν : ℝ) ≠ 0 →
    (∀ (side : Bool) (i : ℕ), n side ≤ i → P.fixed side i = 0) →
    (∀ (side : Bool) (i : ℕ), n side ≤ i → P.transition side i = 0) →
    S.GeometryConditions → P.CutoffConditions →
    ∀ (R0 : EndRestrictionOutput S S.reference.val.val) (W0 : ASDClosedGraph.TwoForm S.bundle),
      (∀ (side : Bool) (r : Completion.PositiveTime) (hr : 1 < r.val),
        R0.connection side r hr = S.boundary side) →
      LiftRepresents S P V S.reference.val.val R0 W0 →
      ∀ s : Completion.Surface d,
        let G := S.completion
        let J := S.adjoint
        letI := G.ambientCharts
        letI := G.ambientManifold
        letI := J.fiberBundle
        letI := J.vectorBundle
        letI := J.smoothBundle
        let C := S.atlas.charts s
        let U := ASDGeometry.uniformizingSource G ν C.chart
        let F := canonicalFiniteAxisRead S W0 s
        ContDiffOn ℝ ∞ F U ∧
        (∀ (y : ASDAdjoint.OffAxisSource ν C.chart) (v : Fin 2 → Model 4),
          F y.val v = C.fiberIsometry y
            (W0 (ASDAdjoint.coverPoint ν C.chart y)
              (fun i => ASDAdjoint.coverTangent ν C.chart y (v i)))) ∧
        (∀ z ∈ U, ASDGeometry.normalProjection z = 0 →
          ∃ O : Set (Model 4), IsOpen O ∧ z ∈ O ∧ O ⊆ U ∧
            (∀ x ∈ O, F x = 0) ∧
            ∀ (j : ℕ) (x : Model 4), x ∈ O → iteratedFDeriv ℝ j F x = 0) ∧
        ∀ j : ℕ, ContDiffOn ℝ ∞ (iteratedFDeriv ℝ j F) U

theorem finiteReferenceHasItsActualCanonicalAxisJets : ExpectedWholeB2548.{u} := by
  intro K d ν omega S P V n hν hFix hTrans hGeom hCut R0 W0 hRef hLift s G J
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := J.fiberBundle
  let _ := J.vectorBundle
  let _ := J.smoothBundle
  intro C U F
  have hRead (y : ASDAdjoint.OffAxisSource ν C.chart) (v : Fin 2 → Model 4) :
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
    exact (congrArg (fun L => L v) hBranch).trans
      (originalAxisTensorLift_value S.bundle C (fun q => (W0 q).toContinuousMultilinearMap) y v)
  have hAxis := (actualFiniteEndLiftVanishesNearItsSurface S P V n hν hFix hTrans
    S.reference.val.val R0 W0 hLift).2.2.2.2.2.2.2
  have hZeroNear (z : Model 4) (hz : z ∈ U) (hz0 : ASDGeometry.normalProjection z = 0) :
      ∃ O : Set (Model 4), IsOpen O ∧ z ∈ O ∧ O ⊆ U ∧ ∀ x ∈ O, F x = 0 := by
    obtain ⟨O, f, ⟨hO, hzO, hSub, _, hfRead⟩, hfZero⟩ := hAxis s z hz hz0
    refine ⟨O, hO, hzO, hSub, ?_⟩
    intro x hx
    by_cases hOff : x ∈ (ASDAdjoint.OffAxisSource ν C.chart : Set (Model 4))
    · let y : ASDAdjoint.OffAxisSource ν C.chart := ⟨x, hOff⟩
      apply ContinuousMultilinearMap.ext
      intro v
      change F y.val v = _
      rw [hRead y v, ← hfRead y hx v, hfZero x hx]
    · change canonicalFiniteAxisRead S W0 s x = 0
      unfold canonicalFiniteAxisRead
      rw [dite_eq_right hOff]
  have hLocal := (finiteReferenceSuppliesItsActualOrbifoldCore
    S P V n hν hFix hTrans hGeom hCut).1 R0 W0 hRef hLift
  have hSmooth : ContDiffOn ℝ ∞ F U := by
    intro z hz
    apply ContDiffAt.contDiffWithinAt
    by_cases hz0 : ASDGeometry.normalProjection z = 0
    · obtain ⟨O, hO, hzO, _, hZero⟩ := hZeroNear z hz hz0
      have hNearZero : F =ᶠ[𝓝 z] (fun _ => 0) := by
        filter_upwards [hO.mem_nhds hzO] with x hx
        exact hZero x hx
      exact contDiffAt_const.congr_of_eventuallyEq hNearZero
    · have hzOff := (actual_off_axis_source_iff (ν := ν) C.chart z).mpr ⟨hz, hz0⟩
      obtain ⟨O, f, hO, hzO, _, hf, hfRead⟩ := hLocal s z hz
      have hNear : F =ᶠ[𝓝 z] f := by
        have hOpen : IsOpen (O ∩ (ASDAdjoint.OffAxisSource ν C.chart : Set (Model 4))) :=
          hO.inter C.offAxis_open
        filter_upwards [hOpen.mem_nhds ⟨hzO, hzOff⟩] with x hx
        let y : ASDAdjoint.OffAxisSource ν C.chart := ⟨x, hx.2⟩
        apply ContinuousMultilinearMap.ext
        intro v
        exact (hRead y v).trans (hfRead y hx.1 v).symm
      exact (hf.contDiffAt (hO.mem_nhds hzO)).congr_of_eventuallyEq hNear
  refine ⟨hSmooth, hRead, ?_, ?_⟩
  · intro z hz hz0
    obtain ⟨O, hO, hzO, hSub, hZero⟩ := hZeroNear z hz hz0
    refine ⟨O, hO, hzO, hSub, hZero, ?_⟩
    intro j x hx
    have hEq : F =ᶠ[𝓝 x] 0 := by
      filter_upwards [hO.mem_nhds hx] with y hy
      exact hZero y hy
    simpa only [iteratedFDeriv_zero, Pi.zero_apply] using (hEq.iteratedFDeriv ℝ j).eq_of_nhds
  · intro j x hx
    exact ((hSmooth.contDiffAt (C.uniformizing_open.mem_nhds hx)).iteratedFDeriv_right
      (by simp)).contDiffWithinAt

end KnotHolonomy.ProofExecution20261113.OriginalASDFinitePerturbedReferenceHasItsActualCanonicalAxisJets
