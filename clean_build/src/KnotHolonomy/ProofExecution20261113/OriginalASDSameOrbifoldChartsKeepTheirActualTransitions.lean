import KnotHolonomy.FullContracts20261013.ASDReference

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
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDSameOrbifoldChartsKeepTheirActualTransitions
universe u

/-- Assemble the transported physical charts using the same actual overlap
maps and linear transitions as in the original atlas. -/
theorem the_same_orbifold_charts_keep_their_actual_atlas_transitions :
  ∀ (K : Representative) (d : ImmersedDisk K) (ν : ℕ) (omega : ℝ)
    (G G' : Completion.Geometry d)
    (E : FramedSU2Bundle.{u} d G) (E' : FramedSU2Bundle.{u} d G')
    (L : ASDAdjoint.OrbifoldAtlas E ν omega)
    (Cnew : Completion.Surface d → ASDGeometry.AdaptedNormalChart G'),
    let W := Completion.Ambient d
    let A := G.ambientCharts
    let B := G'.ambientCharts
    let outer := Completion.outerEnd d
    let inner := Completion.innerEndMap d
    let oldBundle := @FramedSU2BundleData.bundle W _ A outer inner E
    let newBundle := @FramedSU2BundleData.bundle W _ B outer inner E'
    E'.AmbientFiber = E.AmbientFiber →
    HEq (@NativeSU2Bundle.normedFiber W _ B newBundle)
      (@NativeSU2Bundle.normedFiber W _ A oldBundle) →
    HEq (@NativeSU2Bundle.hermitianFiber W _ B newBundle)
      (@NativeSU2Bundle.hermitianFiber W _ A oldBundle) →
    HEq (@NativeSU2Bundle.realNormedFiber W _ B newBundle)
      (@NativeSU2Bundle.realNormedFiber W _ A oldBundle) →
    HEq (@NativeSU2Bundle.scalarTower W _ B newBundle)
      (@NativeSU2Bundle.scalarTower W _ A oldBundle) →
    (∀ s : Completion.Surface d, (Cnew s).chart = (L.charts s).chart.chart) →
    (∀ s : Completion.Surface d, ∃ C' : ASDAdjoint.OrbifoldChart E' ν omega,
      C'.chart = Cnew s ∧ C'.ell = (L.charts s).ell ∧
      HEq C'.fiberIsometry (L.charts s).fiberIsometry ∧
      HEq C'.unitaryFrame (L.charts s).unitaryFrame ∧
      C'.isotropy = (L.charts s).isotropy) →
    ∃ L' : ASDAdjoint.OrbifoldAtlas E' ν omega,
      (∀ s : Completion.Surface d, (L'.charts s).chart = Cnew s ∧
        (L'.charts s).ell = (L.charts s).ell ∧
        HEq (L'.charts s).fiberIsometry (L.charts s).fiberIsometry ∧
        HEq (L'.charts s).unitaryFrame (L.charts s).unitaryFrame ∧
        (L'.charts s).isotropy = (L.charts s).isotropy) ∧
      (∀ (s t : Completion.Surface d) (F : ASDAdjoint.OrbifoldTransition E (L.charts s) (L.charts t)),
        ∃ F' : ASDAdjoint.OrbifoldTransition E' (L'.charts s) (L'.charts t),
          F'.change = F.change ∧ F'.linear = F.linear) := by
  classical
  intro K d ν omega G G' E E' L Cnew W A B outer inner oldBundle newBundle
    hFiber hNorm hHermitian hReal hScalar hCnew hFamily
  let Eold := E
  let Enew := E'
  cases E with
  | @mk oldNative out inr outLin inLin outMem inMem outEnd inEnd outU inU outDet inDet =>
   cases E' with
   | @mk newNative out' inr' outLin' inLin' outMem' inMem' outEnd' inEnd' outU' inU' outDet' inDet' =>
    cases oldNative with
    | @mk oldFiber oldNorm oldHerm oldReal oldScalar oldTop oldFB oldCV oldRV oldSV oldNS oldDet oldDN oldNormD oldSD =>
     cases newNative with
     | @mk newFiber newNorm newHerm newReal newScalar newTop newFB newCV newRV newSV newNS newDet newDN newNormD newSD =>
      change newFiber = oldFiber at hFiber
      subst newFiber
      change HEq newNorm oldNorm at hNorm
      cases hNorm
      change HEq newHerm oldHerm at hHermitian
      cases hHermitian
      change HEq newReal oldReal at hReal
      cases hReal
      change HEq newScalar oldScalar at hScalar
      cases hScalar
      have transportTransition
          (C₀ C₁ : ASDAdjoint.OrbifoldChart Eold ν omega)
          (C₀' C₁' : ASDAdjoint.OrbifoldChart Enew ν omega)
          (h₀ : C₀'.chart.chart = C₀.chart.chart)
          (h₁ : C₁'.chart.chart = C₁.chart.chart)
          (hf₀ : HEq C₀'.fiberIsometry C₀.fiberIsometry)
          (hf₁ : HEq C₁'.fiberIsometry C₁.fiberIsometry)
          (F : ASDAdjoint.OrbifoldTransition Eold C₀ C₁) :
          ∃ F' : ASDAdjoint.OrbifoldTransition Enew C₀' C₁',
            F'.change = F.change ∧ F'.linear = F.linear := by
        rcases C₀ with ⟨chart₀, _, _, _, _, _, frame₀, _, _, _, _, _, _, _, _, _, _, _, _⟩
        rcases C₁ with ⟨chart₁, _, _, _, _, _, frame₁, _, _, _, _, _, _, _, _, _, _, _, _⟩
        rcases C₀' with ⟨chart₀', _, _, _, _, _, frame₀', _, _, _, _, _, _, _, _, _, _, _, _⟩
        rcases C₁' with ⟨chart₁', _, _, _, _, _, frame₁', _, _, _, _, _, _, _, _, _, _, _, _⟩
        rcases chart₀ with ⟨physical₀, _, _, _⟩
        rcases chart₁ with ⟨physical₁, _, _, _⟩
        rcases chart₀' with ⟨physical₀', _, _, _⟩
        rcases chart₁' with ⟨physical₁', _, _, _⟩
        change physical₀' = physical₀ at h₀
        change physical₁' = physical₁ at h₁
        subst physical₀'
        subst physical₁'
        have hFrame₀ : frame₀' = frame₀ := eq_of_heq hf₀
        have hFrame₁ : frame₁' = frame₁ := eq_of_heq hf₁
        subst frame₀'
        subst frame₁'
        exact ⟨{
          change := F.change
          source_subset := F.source_subset
          target_subset := F.target_subset
          smooth := F.smooth
          smooth_inverse := F.smooth_inverse
          base_agreement := F.base_agreement
          linear := F.linear
          linear_smooth := F.linear_smooth
          linear_inverse_smooth := F.linear_inverse_smooth
          actual_transition := F.actual_transition }, rfl, rfl⟩
      let charts (s : Completion.Surface d) : ASDAdjoint.OrbifoldChart Enew ν omega :=
        Classical.choose (hFamily s)
      have hChartData (s : Completion.Surface d) :=
        Classical.choose_spec (hFamily s)
      have hPhysical (s : Completion.Surface d) :
          (charts s).chart.chart = (L.charts s).chart.chart :=
        (congrArg ASDGeometry.AdaptedNormalChart.chart (hChartData s).1).trans (hCnew s)
      have hSource (s : Completion.Surface d) :
          ASDGeometry.uniformizingSource G' ν (charts s).chart =
            ASDGeometry.uniformizingSource G ν (L.charts s).chart := by
        unfold ASDGeometry.uniformizingSource
        rw [hPhysical s]
      have hBaseMap (s : Completion.Surface d) :
          ASDGeometry.uniformizingMap G' ν (charts s).chart =
            ASDGeometry.uniformizingMap G ν (L.charts s).chart := by
        unfold ASDGeometry.uniformizingMap
        rw [hPhysical s]
      have hTransitions (s t : Completion.Surface d)
          (F : ASDAdjoint.OrbifoldTransition Eold (L.charts s) (L.charts t)) :
          ∃ F' : ASDAdjoint.OrbifoldTransition Enew (charts s) (charts t),
            F'.change = F.change ∧ F'.linear = F.linear :=
        transportTransition (L.charts s) (L.charts t) (charts s) (charts t)
          (hPhysical s) (hPhysical t) (hChartData s).2.2.1 (hChartData t).2.2.1 F
      let L' : ASDAdjoint.OrbifoldAtlas Enew ν omega :=
        { charts := charts
          covers_surface := fun s => by
            rw [hPhysical s]
            exact L.covers_surface s
          overlap := fun s t z w hz hw hzw => by
            rw [hSource s] at hz
            rw [hSource t] at hw
            rw [hBaseMap s, hBaseMap t] at hzw
            obtain ⟨F, hzF, hzwF⟩ := L.overlap s t z w hz hw hzw
            obtain ⟨F', hChange, _⟩ := hTransitions s t F
            exact ⟨F', by simpa only [hChange] using hzF, by simpa only [hChange] using hzwF⟩ }
      exact ⟨L', hChartData, hTransitions⟩

#print axioms the_same_orbifold_charts_keep_their_actual_atlas_transitions
end KnotHolonomy.ProofExecution20261113.OriginalASDSameOrbifoldChartsKeepTheirActualTransitions
