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
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
set_option maxRecDepth 8192
set_option maxHeartbeats 9000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDSamePhysicalAdjointBundleKeepsItsSmoothSections
universe u

@[instance_reducible] private def bundleChart {P : Type} [TopologicalSpace P]
    (F : Type) [TopologicalSpace F] (V : P → Type u)
    [TopologicalSpace (TotalSpace F V)] [∀ q, TopologicalSpace (V q)] [FiberBundle F V]
    (A : ChartedSpace (Model 4) P) : ChartedSpace (ModelProd (Model 4) F) (TotalSpace F V) := by
  letI := A
  exact FiberBundle.chartedSpace (HB := Model 4) (B := P) (F := F) (E := V)

/-- On a fixed physical fiber bundle, the identity changes only its base chart. -/
private theorem bundleIdentity {P : Type} [hP : TopologicalSpace P]
    (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] (V : P → Type u)
    [TopologicalSpace (TotalSpace F V)] [∀ q, TopologicalSpace (V q)] [FiberBundle F V]
    (A B : ChartedSpace (Model 4) P) :
    let Z := Model 4
    let I := 𝓡 4
    let X := TotalSpace F V
    let H := ModelProd Z F
    let IX := I.prod 𝓘(ℝ,F)
    (@ContMDiff ℝ _ Z _ _ Z _ I P hP A Z _ _ Z _ I P hP B ∞ id) →
    @ContMDiff ℝ _ (Z × F) _ _ H _ IX X _ (bundleChart F V A)
      (Z × F) _ _ H _ IX X _ (bundleChart F V B) ∞ id := by
  intro Z I X H IX hAB x
  have hCoords := (@Bundle.contMDiffAt_totalSpace ∞ ℝ P F X V _ _ _ _ _
    Z _ _ Z _ I (Z × F) _ _ H _ IX _ (bundleChart F V A) hP A _ id x).mp
    (@contMDiffAt_id ℝ _ (Z × F) _ _ H _ IX X _ (bundleChart F V A) x ∞)
  refine (@Bundle.contMDiffAt_totalSpace ∞ ℝ P F X V _ _ _ _ _
    Z _ _ Z _ I (Z × F) _ _ H _ IX _ (bundleChart F V A) hP B _ id x).mpr ⟨?_, hCoords.2⟩
  exact @ContMDiffAt.comp ℝ _ (Z × F) _ _ H _ IX X _
    Z _ _ Z _ I P hP Z _ _ Z _ I P hP (bundleChart F V A) A B
    (TotalSpace.proj : X → P) ∞ id x (hAB x.proj) hCoords.1

private theorem sectionSmoothness {P : Type} [hP : TopologicalSpace P]
    (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] (V : P → Type u)
    [TopologicalSpace (TotalSpace F V)] [∀ q, TopologicalSpace (V q)] [FiberBundle F V]
    (A B : ChartedSpace (Model 4) P) :
    let Z := Model 4
    let I := 𝓡 4
    let X := TotalSpace F V
    let H := ModelProd Z F
    let IX := I.prod 𝓘(ℝ,F)
    (@ContMDiff ℝ _ Z _ _ Z _ I P hP A Z _ _ Z _ I P hP B ∞ id) →
    (@ContMDiff ℝ _ Z _ _ Z _ I P hP B Z _ _ Z _ I P hP A ∞ id) →
    ∀ s : ∀ q : P, V q,
      (@ContMDiff ℝ _ Z _ _ Z _ I P hP B (Z × F) _ _ H _ IX X _ (bundleChart F V B) ∞
        (fun q => (⟨q,s q⟩ : X))) ↔
      (@ContMDiff ℝ _ Z _ _ Z _ I P hP A (Z × F) _ _ H _ IX X _ (bundleChart F V A) ∞
        (fun q => (⟨q,s q⟩ : X))) := by
  intro Z I X H IX hAB hBA s
  let sec (q : P) : X := ⟨q, s q⟩
  let smooth (C : ChartedSpace Z P) :=
    @ContMDiff ℝ _ Z _ _ Z _ I P hP C (Z × F) _ _ H _ IX X _ (bundleChart F V C) ∞ sec
  have transport (C D : ChartedSpace Z P)
      (hCD : @ContMDiff ℝ _ Z _ _ Z _ I P hP C Z _ _ Z _ I P hP D ∞ id)
      (hDC : @ContMDiff ℝ _ Z _ _ Z _ I P hP D Z _ _ Z _ I P hP C ∞ id)
      (hs : smooth C) : smooth D := by
    have hPre := @ContMDiff.comp ℝ _ Z _ _ Z _ I P hP Z _ _ Z _ I P hP
      (Z × F) _ _ H _ IX X _ D C (bundleChart F V C) id ∞ sec hs hDC
    exact @ContMDiff.comp ℝ _ Z _ _ Z _ I P hP (Z × F) _ _ H _ IX X _
      (Z × F) _ _ H _ IX X _ D (bundleChart F V C) (bundleChart F V D)
      sec ∞ id (bundleIdentity F V C D hCD) hPre
  exact ⟨transport B A hBA hAB, transport A B hAB hBA⟩

/-- The actual adjoint geometry and its smooth sections use the same physical
fiber data under the two preferred-chart choices. -/
theorem the_same_physical_adjoint_bundle_keeps_its_smooth_sections :
  ∀ (K : Representative) (d : ImmersedDisk K) (G G' : Completion.Geometry d)
    (E : FramedSU2Bundle.{u} d G) (E' : FramedSU2Bundle.{u} d G')
    (J : ASDAdjoint.Geometry E),
    let W := Completion.Ambient d
    let A := G.ambientCharts
    let B := G'.ambientCharts
    let outer := Completion.outerEnd d
    let inner := Completion.innerEndMap d
    let oldBundle := @FramedSU2BundleData.bundle W _ A outer inner E
    let newBundle := @FramedSU2BundleData.bundle W _ B outer inner E'
    ∀ (hF : E'.AmbientFiber = E.AmbientFiber),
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
    ∃ (J' : ASDAdjoint.Geometry E') (hAdj : ASDAdjoint.Fiber E' = ASDAdjoint.Fiber E),
      HEq J'.fiberBundle J.fiberBundle ∧
      HEq J'.vectorBundle J.vectorBundle ∧
      HEq J'.unitaryFrame J.unitaryFrame ∧
      (∀ s : ASDAdjoint.OriginalSection E,
        ASDAdjoint.SmoothOriginalSection E'
          (fun q => cast (congrFun hF.symm q.val) (s q)) ↔
        ASDAdjoint.SmoothOriginalSection E s) ∧
      (∀ T : ASDAdjoint.Section E,
        ASDAdjoint.SmoothSection E' J'
          (fun q => cast (congrFun hAdj.symm q) (T q)) ↔
        ASDAdjoint.SmoothSection E J T) := by
  intro K d G G' E E' J W A B outer inner oldBundle newBundle
    hFiber hAtlas hNorm hHermitian hReal hScalar hTop hBundle hComplex hRealBundle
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
      let Z := Model 4
      let I := 𝓡 4
      let P := ASDGeometry.Complement G
      let P' := ASDGeometry.Complement G'
      let PA := ASDGeometry.complementCharts G
      let PB := ASDGeometry.complementCharts G'
      let V := Eold.Fiber
      let FA := ASDAdjoint.AdjointModel
      let VA := ASDAdjoint.Fiber Eold
      let FF := SU2Model →L[ℝ] SU2Model
      let VF (q : P) := V q →L[ℝ] V q
      letI : ∀ q : P, NormedAddCommGroup (V q) := FramedSU2Bundle.normedFiber Eold
      letI : ∀ q : P, InnerProductSpace ℂ (V q) := FramedSU2Bundle.hermitianFiber Eold
      letI : ∀ q : P, NormedSpace ℝ (V q) := FramedSU2Bundle.realNormedFiber Eold
      letI : ∀ q : P, IsScalarTower ℝ ℂ (V q) := FramedSU2Bundle.scalarTower Eold
      letI : FiberBundle SU2Model V := FramedSU2Bundle.fiberBundle Eold
      letI : VectorBundle ℝ SU2Model V := FramedSU2Bundle.realVectorBundle Eold
      letI : VectorBundle ℂ SU2Model V := FramedSU2Bundle.complexVectorBundle Eold
      letI : ∀ q : P, FiniteDimensional ℂ (V q) := ASDAdjoint.fiberFiniteDimensional Eold
      letI : ∀ q : P, CompleteSpace (V q) := ASDAdjoint.fiberCompleteSpace Eold
      letI : ∀ q : P, TopologicalSpace (VA q) := fun _ => instTopologicalSpaceSubtype
      letI : FiberBundle FA VA := J.fiberBundle
      letI : VectorBundle ℝ FA VA := J.vectorBundle
      obtain ⟨e, he, _⟩ :=
        OriginalASDTheSameOpenComplementHasItsLiteralIdentityDiffeomorphism.the_same_actual_open_subtype_has_its_literal_identity_diffeomorphism
          W A B G.complementOpen G.ambientManifold G'.ambientManifold hAtlas
      have hAB : @ContMDiff ℝ _ Z _ _ Z _ I P _ PA Z _ _ Z _ I P' _ PB ∞ id := by
        have h := @Diffeomorph.contMDiff_invFun ℝ _ Z _ _ Z _ _ Z _ Z _ I I P' _ PB P _ PA ∞ e
        rw [he] at h
        exact h
      have hBA : @ContMDiff ℝ _ Z _ _ Z _ I P' _ PB Z _ _ Z _ I P _ PA ∞ id := by
        have h := @Diffeomorph.contMDiff_toFun ℝ _ Z _ _ Z _ _ Z _ Z _ I I P' _ PB P _ PA ∞ e
        rw [he] at h
        exact h
      have hSmoothB : @ContMDiffVectorBundle ∞ ℝ P FA VA _ Z _ _ Z _ I _ PB _ _ _ _ _ _ _ _ := by
        letI : ChartedSpace Z P := PB
        constructor
        intro t t' ht ht'
        letI : MemTrivializationAtlas t := ht
        letI : MemTrivializationAtlas t' := ht'
        let O := t.baseSet ∩ t'.baseSet
        let L := FA →L[ℝ] FA
        have hTransition := J.smoothBundle.contMDiffOn_coordChangeL t t'
        have hIdOn := @ContMDiff.contMDiffOn ℝ _ Z _ _ Z _ I P _ PB
          Z _ _ Z _ I P _ PA id O ∞ hBA
        exact @ContMDiffOn.comp ℝ _ Z _ _ Z _ I P _ Z _ _ Z _ I P _ L _ _ L _ 𝓘(ℝ,L) L _
          PB PA _ id O ∞ O _ hTransition hIdOn (fun _ h => h)
      let XA := TotalSpace FA VA
      let XF := TotalSpace FF VF
      let HA := ModelProd Z FA
      let HF := ModelProd Z FF
      let IA := I.prod 𝓘(ℝ,FA)
      let IF := I.prod 𝓘(ℝ,FF)
      have hFirst := @ContMDiff.comp ℝ _ (Z × FA) _ _ HA _ IA XA _
        (Z × FA) _ _ HA _ IA XA _ (Z × FF) _ _ HF _ IF XF _
        (bundleChart FA VA PB) (bundleChart FA VA PA) (bundleChart FF VF PA)
        id ∞ _ J.inclusion_smooth (bundleIdentity FA VA PB PA hBA)
      have hNew := @ContMDiff.comp ℝ _ (Z × FA) _ _ HA _ IA XA _
        (Z × FF) _ _ HF _ IF XF _ (Z × FF) _ _ HF _ IF XF _
        (bundleChart FA VA PB) (bundleChart FF VF PA) (bundleChart FF VF PB)
        _ ∞ id (bundleIdentity FF VF PA PB hAB) hFirst
      let J' : ASDAdjoint.Geometry Enew := {
        fiberBundle := J.fiberBundle
        vectorBundle := J.vectorBundle
        smoothBundle := hSmoothB
        inclusion_smooth := hNew
        unitaryFrame := J.unitaryFrame
        frame_conjugation := J.frame_conjugation }
      refine ⟨J', rfl, HEq.rfl, HEq.rfl, HEq.rfl, ?_, ?_⟩
      · intro s
        exact sectionSmoothness SU2Model V PA PB hAB hBA s
      · intro T
        exact sectionSmoothness FA VA PA PB hAB hBA T

#print axioms the_same_physical_adjoint_bundle_keeps_its_smooth_sections

end KnotHolonomy.ProofExecution20261113.OriginalASDSamePhysicalAdjointBundleKeepsItsSmoothSections
