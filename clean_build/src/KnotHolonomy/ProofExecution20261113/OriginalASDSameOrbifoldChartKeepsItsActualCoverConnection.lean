import KnotHolonomy.FullContracts20261013.ASDReference
import KnotHolonomy.ProofExecution20261113.OriginalASDSameOrbifoldCoverKeepsItsNativeTangent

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
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.ProofExecution20261113.OriginalASDSameOrbifoldChartKeepsItsActualCoverConnection
universe u

private theorem value_heq_of_args {X : Type} {V : X → Type u}
    (f : ∀ x, Model 4 → V x) {a b : X} {x y : Model 4}
    (h : a = b) (hv : x = y) : HEq (f a x) (f b y) := by
  cases h
  cases hv
  rfl

/-- The transported chart reads the same sections and the same connection
coefficient on the actual cover. -/
theorem the_same_orbifold_chart_keeps_its_actual_cover_connection :
  ∀ (K : Representative) (d : ImmersedDisk K) (ν : ℕ) (omega : ℝ) (G G' : Completion.Geometry d)
    (E : FramedSU2Bundle.{u} d G) (E' : FramedSU2Bundle.{u} d G')
    (C : ASDAdjoint.OrbifoldChart E ν omega) (C' : ASDAdjoint.OrbifoldChart E' ν omega)
    (J : ASDAdjoint.Geometry E) (J' : ASDAdjoint.Geometry E')
    (Aref : ASDConfiguration.SmoothSU2Connection E) (Aref' : ASDConfiguration.SmoothSU2Connection E')
    (D : ASDAdjoint.NativeAdjointConnection E J Aref.val.val)
    (D' : ASDAdjoint.NativeAdjointConnection E' J' Aref'.val.val)
    (hAdj : ASDAdjoint.Fiber E' = ASDAdjoint.Fiber E),
    let P := ASDGeometry.Complement G
    let P' := ASDGeometry.Complement G'
    let Z := Model 4
    let F := ASDAdjoint.AdjointModel
    let dComp := fun q : P' =>
      @mfderiv ℝ _ Z _ _ Z _ (𝓡 4) P' (ASDGeometry.complementTopology G')
        (ASDGeometry.complementCharts G') Z _ _ Z _ (𝓡 4) P
        (ASDGeometry.complementTopology G) (ASDGeometry.complementCharts G) (id : P' → P) q
    let transport := fun (T : ASDAdjoint.Section E) (q : P') =>
      cast (congrFun hAdj.symm q) (T q)
    let value {I : Completion.Geometry d} (V : FramedSU2Bundle.{u} d I)
        (J0 : ASDAdjoint.Geometry V) (A0 : ASDConfiguration.SmoothSU2Connection V)
        (D0 : ASDAdjoint.NativeAdjointConnection V J0 A0.val.val)
        (T : ASDAdjoint.Section V) (q : ASDGeometry.Complement I) (v : Z) : ASDAdjoint.Fiber V q :=
      letI := I.ambientCharts
      letI := I.ambientManifold
      letI := J0.fiberBundle
      letI := J0.vectorBundle
      letI := J0.smoothBundle
      D0.val T q v
    let W := Completion.Ambient d
    let A := G.ambientCharts
    let B0 := G'.ambientCharts
    let outer := Completion.outerEnd d
    let inner := Completion.innerEndMap d
    let oldBundle := @FramedSU2BundleData.bundle W _ A outer inner E
    let newBundle := @FramedSU2BundleData.bundle W _ B0 outer inner E'
    E'.AmbientFiber = E.AmbientFiber →
    HEq (@NativeSU2Bundle.normedFiber W _ B0 newBundle)
      (@NativeSU2Bundle.normedFiber W _ A oldBundle) →
    HEq (@NativeSU2Bundle.hermitianFiber W _ B0 newBundle)
      (@NativeSU2Bundle.hermitianFiber W _ A oldBundle) →
    HEq (@NativeSU2Bundle.realNormedFiber W _ B0 newBundle)
      (@NativeSU2Bundle.realNormedFiber W _ A oldBundle) →
    HEq (@NativeSU2Bundle.scalarTower W _ B0 newBundle)
      (@NativeSU2Bundle.scalarTower W _ A oldBundle) →
    G'.ambientCharts.atlas = G.ambientCharts.atlas →
    C'.chart.chart = C.chart.chart →
    HEq C'.fiberIsometry C.fiberIsometry →
    (∀ T : ASDAdjoint.Section E,
      ASDAdjoint.SmoothSection E' J' (transport T) ↔ ASDAdjoint.SmoothSection E J T) →
    (∀ (T : ASDAdjoint.Section E), ASDAdjoint.SmoothSection E J T →
      ∀ (q : P') (v : Z),
        HEq (value E' J' Aref' D' (transport T) q v)
          (value E J Aref D T q (dComp q v))) →
    (∀ T : ASDAdjoint.Section E, ASDAdjoint.localLift E' C' (transport T) = ASDAdjoint.localLift E C T) ∧
    ∀ B : Z → Z →L[ℝ] F →L[ℝ] F,
      ASDAdjoint.CoverConnectionCondition E' C' J' Aref'.val.val D' B ↔
      ASDAdjoint.CoverConnectionCondition E C J Aref.val.val D B := by
  classical
  intro K d ν omega G G' E E' C C' J J' Aref Aref' D D' hAdj P P' Z F dComp transport value
    W A B0 outer inner oldBundle newBundle hFiber hNorm hHermitian hReal hScalar
    hAtlas hChart hFrame hSmooth hDerivative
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
      have hFrameApply :
          ∀ (z : ASDAdjoint.OffAxisSource (G := G') ν C'.chart)
            (w : ASDAdjoint.OffAxisSource (G := G) ν C.chart),
            z.val = w.val →
            ∀ (x' : ASDAdjoint.Fiber Enew (ASDAdjoint.coverPoint ν C'.chart z))
              (x : ASDAdjoint.Fiber Eold (ASDAdjoint.coverPoint ν C.chart w)),
              HEq x' x → C'.fiberIsometry z x' = C.fiberIsometry w x := by
        rcases C with ⟨chart, _, _, _, _, _, frame, _, _, _, _, _, _, _, _, _, _, _, _⟩
        rcases C' with ⟨chart', _, _, _, _, _, frame', _, _, _, _, _, _, _, _, _, _, _, _⟩
        rcases chart with ⟨c, _, _, _⟩
        rcases chart' with ⟨c', _, _, _⟩
        change c' = c at hChart
        subst c'
        have h : frame' = frame := eq_of_heq hFrame
        subst frame'
        intro z w hzw x' x hx
        have hzw' : z = w := Subtype.ext hzw
        subst w
        exact congrArg (frame z) (eq_of_heq hx)
      obtain ⟨hSource, _, hOff, hCover⟩ :=
        OriginalASDSameOrbifoldCoverKeepsItsNativeTangent.the_same_orbifold_cover_keeps_its_actual_native_tangent
          K d ν G G' C.chart C'.chart hAtlas hChart
      let Old := ASDAdjoint.OffAxisSource (G := G) ν C.chart
      let New := ASDAdjoint.OffAxisSource (G := G') ν C'.chart
      have hOff' : New = Old := hOff
      let toOld (z : New) : Old := ⟨z.val, by rw [← hOff']; exact z.property⟩
      let toNew (z : Old) : New := ⟨z.val, by rw [hOff']; exact z.property⟩
      have hLift (T : ASDAdjoint.Section Eold) :
          ASDAdjoint.localLift Enew C' (transport T) = ASDAdjoint.localLift Eold C T := by
        funext z
        by_cases hz : z ∈ New
        · let z' : New := ⟨z, hz⟩
          let w := toOld z'
          have hw : z ∈ Old := w.property
          unfold ASDAdjoint.localLift
          rw [dite_eq_left hz, dite_eq_left hw]
          have hPoint := (hCover z' w rfl).1
          refine hFrameApply z' w rfl _ _ ?_
          have hCast : HEq (transport T (ASDAdjoint.coverPoint ν C'.chart z'))
              (T (ASDAdjoint.coverPoint (G := G') ν C'.chart z')) :=
            cast_heq _ _
          exact hCast.trans (value_heq_of_args (fun q _ => T q) hPoint (rfl : (0 : Z) = 0))
        · have hw : z ∉ Old := fun hw => hz (by simpa only [hOff'] using hw)
          unfold ASDAdjoint.localLift
          rw [dite_eq_right hz, dite_eq_right hw]
      have hRead (T : ASDAdjoint.Section Eold) (hT : ASDAdjoint.SmoothSection Eold J T)
          (z : New) (w : Old) (hzw : z.val = w.val) (v : Z) :
          C'.fiberIsometry z
              (value Enew J' Aref' D' (transport T) (ASDAdjoint.coverPoint ν C'.chart z)
                (ASDAdjoint.coverTangent ν C'.chart z v)) =
            C.fiberIsometry w
              (value Eold J Aref D T (ASDAdjoint.coverPoint ν C.chart w)
                (ASDAdjoint.coverTangent ν C.chart w v)) := by
        obtain ⟨hp, ht⟩ := hCover z w hzw
        apply hFrameApply z w hzw
        exact (hDerivative T hT _ _).trans (value_heq_of_args (value Eold J Aref D T) hp (ht v))
      refine ⟨hLift, ?_⟩
      intro B
      have hLeft (T : ASDAdjoint.Section Eold) (x v : Z) :
          fderivWithin ℝ (ASDAdjoint.localLift Enew C' (transport T)) New x v +
              B x v (ASDAdjoint.localLift Enew C' (transport T) x) =
            fderivWithin ℝ (ASDAdjoint.localLift Eold C T) Old x v +
              B x v (ASDAdjoint.localLift Eold C T x) := by
        rw [hLift T, hOff']
      unfold ASDAdjoint.CoverConnectionCondition
      constructor
      · rintro ⟨hDiff, hSkew, hEqual⟩
        refine ⟨by simpa only [hSource] using hDiff, by simpa only [hSource] using hSkew, ?_⟩
        intro T hT w v
        let z := toNew w
        have h := hEqual (transport T) ((hSmooth T).mpr hT) z v
        change fderivWithin ℝ (ASDAdjoint.localLift Enew C' (transport T)) New z.val v +
            B z.val v (ASDAdjoint.localLift Enew C' (transport T) z.val) =
          C'.fiberIsometry z
            (value Enew J' Aref' D' (transport T) (ASDAdjoint.coverPoint ν C'.chart z)
              (ASDAdjoint.coverTangent ν C'.chart z v)) at h
        exact (hLeft T z.val v).symm.trans (h.trans (hRead T hT z w rfl v))
      · rintro ⟨hDiff, hSkew, hEqual⟩
        refine ⟨by simpa only [hSource] using hDiff, by simpa only [hSource] using hSkew, ?_⟩
        intro T' hT' z v
        let T : ASDAdjoint.Section Eold := fun q => cast (congrFun hAdj q) (T' q)
        have hTValue : transport T = T' := by
          funext q
          simp [transport, T]
        have hT : ASDAdjoint.SmoothSection Eold J T :=
          (hSmooth T).mp (hTValue.symm ▸ hT')
        let w := toOld z
        have h := hEqual T hT w v
        change fderivWithin ℝ (ASDAdjoint.localLift Enew C' T') New z.val v +
            B z.val v (ASDAdjoint.localLift Enew C' T' z.val) =
          C'.fiberIsometry z
            (value Enew J' Aref' D' T' (ASDAdjoint.coverPoint ν C'.chart z)
              (ASDAdjoint.coverTangent ν C'.chart z v))
        rw [← hTValue]
        exact (hLeft T z.val v).trans (h.trans (hRead T hT z w rfl v).symm)

#print axioms the_same_orbifold_chart_keeps_its_actual_cover_connection

end KnotHolonomy.ProofExecution20261113.OriginalASDSameOrbifoldChartKeepsItsActualCoverConnection
