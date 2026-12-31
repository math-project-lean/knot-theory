import KnotHolonomy.FullContracts20261013.ASDReference
import KnotHolonomy.ProofExecution20261113.OriginalASDSameNormalChartKeepsItsActualOrbifoldFiberFrames
import KnotHolonomy.ProofExecution20261113.OriginalASDSameOrbifoldChartsKeepTheirActualTransitions

noncomputable section
open Bundle Manifold Set
open scoped Manifold ContDiff
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.FullContracts20261013.ASDSectors
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
set_option autoImplicit false

namespace KnotHolonomy.ProofExecution20261113.OriginalASDSameOrbifoldAtlasKeepsItsActualNormalReduction
universe u

set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

private structure ReductionFiberData (W : Type) (V : W → Type u) where
  [normedFiber : ∀ q, NormedAddCommGroup (V q)]
  [hermitianFiber : ∀ q, InnerProductSpace ℂ (V q)]

private abbrev frameOver {W : Type} {V : W → Type u} (Q : ReductionFiberData W V)
    (U : Set (Model 4)) (c : Model 4 → W) : Type u := by
  letI := Q.normedFiber
  letI := Q.hermitianFiber
  exact ∀ z : U, V (c z) ≃ₗᵢ[ℂ] SU2Model

private abbrev projectionOver {W : Type} [TopologicalSpace W] {V : W → Type u}
    (Q : ReductionFiberData W V) (N : TopologicalSpace.Opens W) : Type u := by
  letI := Q.normedFiber
  letI := Q.hermitianFiber
  exact ∀ q : N, V q.val →L[ℂ] V q.val

private def frameReductionRow {W : Type} [TopologicalSpace W] {V : W → Type u}
    (Q : ReductionFiberData W V) (U : Set (Model 4)) (c : Model 4 → W)
    (e : frameOver Q U c) (N : TopologicalSpace.Opens W) (p : projectionOver Q N) : Prop := by
  letI := Q.normedFiber
  letI := Q.hermitianFiber
  exact ∀ (z : U) (hz : c z ∈ N) (v : V (c z)),
    e z (p ⟨c z, hz⟩ v) =
      WithLp.toLp 2 (fun i => if i = 0 then e z v 0 else 0)

private theorem frameReductionRow_of_same_physical_data {W : Type} [TopologicalSpace W]
    {V V' : W → Type u} (Q : ReductionFiberData W V) (Q' : ReductionFiberData W V')
    (hF : V' = V) (hNorm : HEq Q'.normedFiber Q.normedFiber)
    (hHerm : HEq Q'.hermitianFiber Q.hermitianFiber)
    {U U' : Set (Model 4)} (hU : U' = U)
    {c c' : Model 4 → W} (hc : c' = c)
    (e : frameOver Q U c) (e' : frameOver Q' U' c') (he : HEq e' e)
    {N N' : TopologicalSpace.Opens W} (hN : N' = N)
    (p : projectionOver Q N) (p' : projectionOver Q' N')
    (hp : ∀ q : N', HEq (p' q)
      (p ⟨q.val, Eq.mp (congrArg (fun S : TopologicalSpace.Opens W => q.val ∈ S) hN)
        q.property⟩))
    (hOld : frameReductionRow Q U c e N p) :
    frameReductionRow Q' U' c' e' N' p' := by
  subst V'
  cases Q
  cases Q'
  cases hNorm
  cases hHerm
  subst U'
  subst c'
  subst N'
  have heq := eq_of_heq he
  subst e'
  intro z hz v
  have hProjection := eq_of_heq (hp ⟨c z, hz⟩)
  rw [hProjection]
  exact hOld z hz v

/-- The physical reduction row keeps its original projection, line, and
uniformizing frame in the transported atlas and its actual transitions. -/
theorem the_same_orbifold_atlas_keeps_its_actual_normal_reduction :
  ∀ (K : Representative) (d : ImmersedDisk K) (ν : ℕ) (omega : ℝ)
    (G G' : Completion.Geometry d)
    (E : FramedSU2Bundle.{u} d G) (E' : FramedSU2Bundle.{u} d G')
    (M : ASDGeometry.MetricData G) (M' : ASDGeometry.MetricData G')
    (R : ASDReference.NormalReduction E) (R' : ASDReference.NormalReduction E')
    (L : ASDAdjoint.OrbifoldAtlas E ν omega),
    let W := Completion.Ambient d
    let A := G.ambientCharts
    let B := G'.ambientCharts
    let outer := Completion.outerEnd d
    let inner := Completion.innerEndMap d
    let oldBundle := @FramedSU2BundleData.bundle W _ A outer inner E
    let newBundle := @FramedSU2BundleData.bundle W _ B outer inner E'
    E'.AmbientFiber = E.AmbientFiber →
    B.atlas = A.atlas →
    HEq (@NativeSU2Bundle.normedFiber W _ B newBundle)
      (@NativeSU2Bundle.normedFiber W _ A oldBundle) →
    HEq (@NativeSU2Bundle.hermitianFiber W _ B newBundle)
      (@NativeSU2Bundle.hermitianFiber W _ A oldBundle) →
    HEq (@NativeSU2Bundle.realNormedFiber W _ B newBundle)
      (@NativeSU2Bundle.realNormedFiber W _ A oldBundle) →
    HEq (@NativeSU2Bundle.scalarTower W _ B newBundle)
      (@NativeSU2Bundle.scalarTower W _ A oldBundle) →
    HEq (@NativeSU2Bundle.totalTopology W _ B newBundle)
      (@NativeSU2Bundle.totalTopology W _ A oldBundle) →
    HEq (@NativeSU2Bundle.fiberBundle W _ B newBundle)
      (@NativeSU2Bundle.fiberBundle W _ A oldBundle) →
    HEq (@NativeSU2Bundle.complexVectorBundle W _ B newBundle)
      (@NativeSU2Bundle.complexVectorBundle W _ A oldBundle) →
    HEq (@NativeSU2Bundle.realVectorBundle W _ B newBundle)
      (@NativeSU2Bundle.realVectorBundle W _ A oldBundle) →
    (∀ s : Completion.Surface d, (M'.normalCharts s).chart = (M.normalCharts s).chart) →
    ∀ (hN : R'.neighborhood = R.neighborhood),
    (∀ q : R'.neighborhood, HEq (R'.projection q)
      (R.projection ⟨q.val, Eq.mp
        (congrArg (fun V : TopologicalSpace.Opens W => q.val ∈ V) hN) q.property⟩)) →
    ASDReference.AtlasReductionCondition E M R L →
    ∃ L' : ASDAdjoint.OrbifoldAtlas E' ν omega,
      ASDReference.AtlasReductionCondition E' M' R' L' ∧
      (∀ s : Completion.Surface d, (L'.charts s).chart = M'.normalCharts s ∧
        (L'.charts s).ell = (L.charts s).ell ∧
        HEq (L'.charts s).fiberIsometry (L.charts s).fiberIsometry ∧
        HEq (L'.charts s).unitaryFrame (L.charts s).unitaryFrame ∧
        (L'.charts s).isotropy = (L.charts s).isotropy) ∧
      (∀ (s t : Completion.Surface d) (F : ASDAdjoint.OrbifoldTransition E (L.charts s) (L.charts t)),
        ∃ F' : ASDAdjoint.OrbifoldTransition E' (L'.charts s) (L'.charts t),
          F'.change = F.change ∧ F'.linear = F.linear) := by
  intro K d ν omega G G' E E' M M' R R' L W A B outer inner oldBundle newBundle
    hF hAtlas hNorm hHerm hReal hScalar hTop hFB hCV hRV hPhysical hN hProjection hReduction
  have hChart (s : Completion.Surface d) :
      (M'.normalCharts s).chart = (L.charts s).chart.chart :=
    (hPhysical s).trans
      (congrArg (fun C : ASDGeometry.AdaptedNormalChart G => C.chart) (hReduction.1 s)).symm
  have hCharts (s : Completion.Surface d) :=
    OriginalASDSameNormalChartKeepsItsActualOrbifoldFiberFrames.the_same_normal_chart_keeps_its_actual_orbifold_fiber_frames
      K d ν omega G G' E E' (L.charts s) (M'.normalCharts s)
      hF hAtlas hNorm hHerm hReal hScalar hTop hFB hCV hRV (hChart s)
  obtain ⟨L', hNewCharts, hTransitions⟩ :=
    OriginalASDSameOrbifoldChartsKeepTheirActualTransitions.the_same_orbifold_charts_keep_their_actual_atlas_transitions
      K d ν omega G G' E E' L M'.normalCharts hF hNorm hHerm hReal hScalar hChart hCharts
  refine ⟨L', ⟨fun s => (hNewCharts s).1, ?_⟩, hNewCharts, hTransitions⟩
  intro s
  let C := L.charts s
  let C' := L'.charts s
  have hSamePhysical : C'.chart.chart = C.chart.chart :=
    (congrArg (fun A' : ASDGeometry.AdaptedNormalChart G' => A'.chart)
      (hNewCharts s).1).trans (hChart s)
  have hMap : ASDGeometry.uniformizingMap G' ν C'.chart =
      ASDGeometry.uniformizingMap G ν C.chart := by
    simp only [ASDGeometry.uniformizingMap, hSamePhysical]
  have hSource : ASDGeometry.uniformizingSource G' ν C'.chart =
      ASDGeometry.uniformizingSource G ν C.chart := by
    simp only [ASDGeometry.uniformizingSource, hSamePhysical]
  have hOff : ASDAdjoint.OffAxisSource (G := G') ν C'.chart =
      ASDAdjoint.OffAxisSource (G := G) ν C.chart := by
    simp only [ASDAdjoint.OffAxisSource, hSource, hMap]
  let Q : ReductionFiberData W E.AmbientFiber :=
    { normedFiber := @NativeSU2Bundle.normedFiber W _ A oldBundle
      hermitianFiber := @NativeSU2Bundle.hermitianFiber W _ A oldBundle }
  let Q' : ReductionFiberData W E'.AmbientFiber :=
    { normedFiber := @NativeSU2Bundle.normedFiber W _ B newBundle
      hermitianFiber := @NativeSU2Bundle.hermitianFiber W _ B newBundle }
  exact frameReductionRow_of_same_physical_data Q Q' hF hNorm hHerm hOff hMap
    C.unitaryFrame C'.unitaryFrame (hNewCharts s).2.2.2.1
    hN R.projection R'.projection hProjection (hReduction.2 s)

#print axioms the_same_orbifold_atlas_keeps_its_actual_normal_reduction

end KnotHolonomy.ProofExecution20261113.OriginalASDSameOrbifoldAtlasKeepsItsActualNormalReduction
