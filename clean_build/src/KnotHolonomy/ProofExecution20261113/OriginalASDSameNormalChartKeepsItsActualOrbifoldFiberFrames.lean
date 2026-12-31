import KnotHolonomy.FullContracts20261013.ASDReference
import KnotHolonomy.ProofExecution20261113.OriginalASDTheSameOpenComplementHasItsLiteralIdentityDiffeomorphism

noncomputable section
open Bundle Function Manifold Set TopologicalSpace
open scoped Manifold ContDiff _root_.Topology
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.FullContracts20261013.ASDSectors
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option linter.style.haveILetI false
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.ProofExecution20261113.OriginalASDSameNormalChartKeepsItsActualOrbifoldFiberFrames
universe u

/-- Rebuild the actual orbifold chart on the same physical native fiber data.
Only the base-chart dictionaries in the two smoothness fields are transported. -/
theorem the_same_normal_chart_keeps_its_actual_orbifold_fiber_frames :
    ∀ (K : Representative) (d : ImmersedDisk K) (ν : ℕ) (omega : ℝ)
      (G G' : Completion.Geometry d)
      (E : FramedSU2Bundle.{u} d G) (E' : FramedSU2Bundle.{u} d G')
      (C : ASDAdjoint.OrbifoldChart E ν omega)
      (Cnew : ASDGeometry.AdaptedNormalChart G'),
      let M := Completion.Ambient d
      let A := G.ambientCharts
      let B := G'.ambientCharts
      let outer := Completion.outerEnd d
      let inner := Completion.innerEndMap d
      let oldBundle := @FramedSU2BundleData.bundle M _ A outer inner E
      let newBundle := @FramedSU2BundleData.bundle M _ B outer inner E'
      E'.AmbientFiber = E.AmbientFiber →
      B.atlas = A.atlas →
        HEq (@NativeSU2Bundle.normedFiber M _ B newBundle)
          (@NativeSU2Bundle.normedFiber M _ A oldBundle) →
        HEq (@NativeSU2Bundle.hermitianFiber M _ B newBundle)
          (@NativeSU2Bundle.hermitianFiber M _ A oldBundle) →
        HEq (@NativeSU2Bundle.realNormedFiber M _ B newBundle)
          (@NativeSU2Bundle.realNormedFiber M _ A oldBundle) →
        HEq (@NativeSU2Bundle.scalarTower M _ B newBundle)
          (@NativeSU2Bundle.scalarTower M _ A oldBundle) →
        HEq (@NativeSU2Bundle.totalTopology M _ B newBundle)
          (@NativeSU2Bundle.totalTopology M _ A oldBundle) →
        HEq (@NativeSU2Bundle.fiberBundle M _ B newBundle)
          (@NativeSU2Bundle.fiberBundle M _ A oldBundle) →
        HEq (@NativeSU2Bundle.complexVectorBundle M _ B newBundle)
          (@NativeSU2Bundle.complexVectorBundle M _ A oldBundle) →
        HEq (@NativeSU2Bundle.realVectorBundle M _ B newBundle)
          (@NativeSU2Bundle.realVectorBundle M _ A oldBundle) →
        Cnew.chart = C.chart.chart →
        ∃ C' : ASDAdjoint.OrbifoldChart E' ν omega,
          C'.chart = Cnew ∧ C'.ell = C.ell ∧
          HEq C'.fiberIsometry C.fiberIsometry ∧
          HEq C'.unitaryFrame C.unitaryFrame ∧
          C'.isotropy = C.isotropy := by
  intro K d ν omega G G' E E' C Cnew M A B outer inner oldBundle newBundle
    hFiber hAtlas hNorm hHermitian hReal hScalar hTop hBundle hComplex hRealBundle hChart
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
      change HEq newTop oldTop at hTop
      cases hTop
      change HEq newFB oldFB at hBundle
      cases hBundle
      change HEq newCV oldCV at hComplex
      cases hComplex
      change HEq newRV oldRV at hRealBundle
      cases hRealBundle
      rcases C with ⟨oldChart, hPositive, hUniform, ell, hIntegral, hOffAxis, frame, unitary,
        hInverse, hEvaluate, hConjugate, isotropy, hIsoActual, hIsoZero, hIsoAdd, hIsoOrder,
        hDeckSource, hDeckBase, hDeckFiber⟩
      rcases oldChart with ⟨c, cSmooth, cInverse, cSurface⟩
      rcases Cnew with ⟨c', cSmooth', cInverse', cSurface'⟩
      change c' = c at hChart
      subst c'
      let Z := Model 4
      let I := 𝓡 4
      let P := ASDGeometry.Complement G
      let P' := ASDGeometry.Complement G'
      let PA := ASDGeometry.complementCharts G
      let PB := ASDGeometry.complementCharts G'
      let V := Eold.Fiber
      letI : ∀ q : P, NormedAddCommGroup (V q) := FramedSU2Bundle.normedFiber Eold
      letI : FiberBundle SU2Model V := FramedSU2Bundle.fiberBundle Eold
      let X := TotalSpace SU2Model V
      let H := ModelProd Z SU2Model
      let IX := I.prod 𝓘(ℝ,SU2Model)
      let CA : ASDGeometry.AdaptedNormalChart G := ⟨c, cSmooth, cInverse, cSurface⟩
      let CB : ASDGeometry.AdaptedNormalChart G' := ⟨c, cSmooth', cInverse', cSurface'⟩
      obtain ⟨e, he, _⟩ :=
        OriginalASDTheSameOpenComplementHasItsLiteralIdentityDiffeomorphism.the_same_actual_open_subtype_has_its_literal_identity_diffeomorphism
          M A B G.complementOpen G.ambientManifold G'.ambientManifold hAtlas
      have hAB : @ContMDiff ℝ _ Z _ _ Z _ I P _ PA Z _ _ Z _ I P' _ PB ∞ id := by
        have h := @Diffeomorph.contMDiff_invFun ℝ _ Z _ _ Z _ _ Z _ Z _ I I P' _ PB P _ PA ∞ e
        rw [he] at h
        exact h
      have hBA : @ContMDiff ℝ _ Z _ _ Z _ I P' _ PB Z _ _ Z _ I P _ PA ∞ id := by
        have h := @Diffeomorph.contMDiff_toFun ℝ _ Z _ _ Z _ _ Z _ Z _ I I P' _ PB P _ PA ∞ e
        rw [he] at h
        exact h
      let totalChart (S : ChartedSpace Z P) : ChartedSpace H X := by
        letI := S
        exact FiberBundle.chartedSpace (HB := Z) (B := P) (F := SU2Model) (E := V)
      have hTotal (S T : ChartedSpace Z P)
          (hST : @ContMDiff ℝ _ Z _ _ Z _ I P _ S Z _ _ Z _ I P _ T ∞ id) :
          @ContMDiff ℝ _ (Z × SU2Model) _ _ H _ IX X _ (totalChart S)
            (Z × SU2Model) _ _ H _ IX X _ (totalChart T) ∞ id := by
        intro x
        have hCoords := (@Bundle.contMDiffAt_totalSpace ∞ ℝ P SU2Model X V _ _ _ _ _
          Z _ _ Z _ I (Z × SU2Model) _ _ H _ IX _ (totalChart S) _ S _ id x).mp
          (@contMDiffAt_id ℝ _ (Z × SU2Model) _ _ H _ IX X _ (totalChart S) x ∞)
        refine (@Bundle.contMDiffAt_totalSpace ∞ ℝ P SU2Model X V _ _ _ _ _
          Z _ _ Z _ I (Z × SU2Model) _ _ H _ IX _ (totalChart S) _ T _ id x).mpr ⟨?_, hCoords.2⟩
        exact @ContMDiffAt.comp ℝ _ (Z × SU2Model) _ _ H _ IX X _
          Z _ _ Z _ I P _ Z _ _ Z _ I P _ (totalChart S) S T
          (TotalSpace.proj : X → P) ∞ id x (hST x.proj) hCoords.1
      let U : Opens Z := ⟨ASDAdjoint.OffAxisSource (G := G) ν CA, hOffAxis⟩
      have hInverseNew :=
        @ContMDiff.comp ℝ _ (Z × SU2Model) _ _ H _ IX (U × SU2Model) _
          (Z × SU2Model) _ _ H _ IX X _ (Z × SU2Model) _ _ H _ IX X _
          _ (totalChart PA) (totalChart PB) _ ∞ id (hTotal PA PB hAB) hInverse
      have hSectionOld (s : ASDAdjoint.OriginalSection Eold)
          (hS : ASDAdjoint.SmoothOriginalSection Enew s) : ASDAdjoint.SmoothOriginalSection Eold s := by
        let sec (p : P) : X := ⟨p, s p⟩
        have hPre := @ContMDiff.comp ℝ _ Z _ _ Z _ I P _ Z _ _ Z _ I P _
          (Z × SU2Model) _ _ H _ IX X _ PA PB (totalChart PB) id ∞ sec hS hAB
        exact @ContMDiff.comp ℝ _ Z _ _ Z _ I P _ (Z × SU2Model) _ _ H _ IX X _
          (Z × SU2Model) _ _ H _ IX X _ PA (totalChart PB) (totalChart PA)
          sec ∞ id (hTotal PB PA hBA) hPre
      let result : ASDAdjoint.OrbifoldChart Enew ν omega := {
        chart := CB
        positive_order := hPositive
        uniformizing_open := hUniform
        ell := ell
        original_cover_integrality := hIntegral
        offAxis_open := hOffAxis
        fiberIsometry := frame
        unitaryFrame := unitary
        frame_inverse_smooth := hInverseNew
        frame_evaluation_smooth := fun s hs => hEvaluate s (hSectionOld s hs)
        frame_conjugation := hConjugate
        isotropy := isotropy
        isotropy_actual := hIsoActual
        isotropy_zero := hIsoZero
        isotropy_add := hIsoAdd
        isotropy_order := hIsoOrder
        deck_source := hDeckSource
        deck_base := hDeckBase
        deck_fibers := hDeckFiber }
      exact ⟨result, rfl, rfl, HEq.rfl, HEq.rfl, rfl⟩

#print axioms the_same_normal_chart_keeps_its_actual_orbifold_fiber_frames

end KnotHolonomy.ProofExecution20261113.OriginalASDSameNormalChartKeepsItsActualOrbifoldFiberFrames
