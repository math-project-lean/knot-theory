import KnotHolonomy.FullContracts20261013.ASDReference
import KnotHolonomy.ProofExecution20261113.NativeAdjointConnectionConstruction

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
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.ProofExecution20261113.OriginalASDSamePhysicalAdjointReferenceKeepsItsNativeDerivative
universe u

open private smoothOriginalSection_surjective_at from
  KnotHolonomy.ProofExecution20261113.NativeAdjointConnectionConstruction

set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 12000000
set_option linter.style.haveILetI false

private theorem native_adjoint_value_on_test_section
    {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
    (E : FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E)
    (A : ASDConfiguration.SmoothSU2Connection E)
    (D : ASDAdjoint.NativeAdjointConnection E J A.val.val)
    (T : ASDAdjoint.Section E) (s : ASDAdjoint.OriginalSection E)
    (hT : ASDAdjoint.SmoothSection E J T) (hs : ASDAdjoint.SmoothOriginalSection E s)
    (q : ASDGeometry.Complement G) (v : Model 4) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    ASDAdjoint.AdjointFiber.toEnd _ (D.val T q v) (s q) =
      ASDAdjoint.derivativeAction E A.val.val T s q v := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  exact D.property.2 T s hT hs q v

/-- The actual induced adjoint derivative evaluates identically under the
physical fiber identification and the given pullback of the reference. -/
theorem the_same_physical_adjoint_reference_keeps_its_native_derivative :
  ∀ (K : Representative) (d : ImmersedDisk K) (G G' : Completion.Geometry d)
    (E : FramedSU2Bundle.{u} d G) (E' : FramedSU2Bundle.{u} d G')
    (J : ASDAdjoint.Geometry E) (J' : ASDAdjoint.Geometry E')
    (Aref : ASDConfiguration.SmoothSU2Connection E) (Aref' : ASDConfiguration.SmoothSU2Connection E')
    (D : ASDAdjoint.NativeAdjointConnection E J Aref.val.val)
    (hF : E'.AmbientFiber = E.AmbientFiber) (hAdj : ASDAdjoint.Fiber E' = ASDAdjoint.Fiber E),
    let W := Completion.Ambient d
    let A := G.ambientCharts
    let B := G'.ambientCharts
    let outer := Completion.outerEnd d
    let inner := Completion.innerEndMap d
    let oldBundle := @FramedSU2BundleData.bundle W _ A outer inner E
    let newBundle := @FramedSU2BundleData.bundle W _ B outer inner E'
    let P := ASDGeometry.Complement G
    let P' := ASDGeometry.Complement G'
    let Z := Model 4
    let dComp := fun q : P' =>
      @mfderiv ℝ _ Z _ _ Z _ (𝓡 4) P' (ASDGeometry.complementTopology G')
        (ASDGeometry.complementCharts G') Z _ _ Z _ (𝓡 4) P
        (ASDGeometry.complementTopology G) (ASDGeometry.complementCharts G) (id : P' → P) q
    let transportS := fun (s : ASDAdjoint.OriginalSection E) (q : P') =>
      cast (congrFun hF.symm q.val) (s q)
    let transportT := fun (T : ASDAdjoint.Section E) (q : P') =>
      cast (congrFun hAdj.symm q) (T q)
    let referenceValue {I : Completion.Geometry d} (F : FramedSU2Bundle.{u} d I)
        (C : ASDConfiguration.SmoothSU2Connection F) (s : ASDConfiguration.Section F)
        (q : ASDGeometry.Complement I) (v : Z) : F.Fiber q :=
      letI := I.ambientCharts
      C.val.val s q v
    let value {I : Completion.Geometry d} (F : FramedSU2Bundle.{u} d I)
        (J0 : ASDAdjoint.Geometry F) (A0 : ASDConfiguration.SmoothSU2Connection F)
        (D0 : ASDAdjoint.NativeAdjointConnection F J0 A0.val.val)
        (T : ASDAdjoint.Section F) (q : ASDGeometry.Complement I) (v : Z) : ASDAdjoint.Fiber F q :=
      letI := I.ambientCharts
      letI := I.ambientManifold
      letI := J0.fiberBundle
      letI := J0.vectorBundle
      letI := J0.smoothBundle
      D0.val T q v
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
    (∀ s : ASDAdjoint.OriginalSection E, ASDAdjoint.SmoothOriginalSection E s →
      ASDAdjoint.SmoothOriginalSection E' (transportS s)) →
    (∀ T : ASDAdjoint.Section E, ASDAdjoint.SmoothSection E J T →
      ASDAdjoint.SmoothSection E' J' (transportT T)) →
    (∀ (s : ASDAdjoint.OriginalSection E) (q : P') (v : Z),
      HEq (referenceValue E' Aref' (transportS s) q v)
        (referenceValue E Aref s q (dComp q v))) →
    let D' := NativeAdjointConnectionConstruction.nativeAdjointConnection E' J' Aref'
    ∀ (T : ASDAdjoint.Section E), ASDAdjoint.SmoothSection E J T →
      ∀ (q : P') (v : Z),
        HEq (value E' J' Aref' D' (transportT T) q v)
          (value E J Aref D T q (dComp q v)) := by
  intro K d G G' E E' J J' Aref Aref' D hF hAdj W A B outer inner oldBundle newBundle P P' Z dComp
    transportS transportT referenceValue value hNorm hHerm hReal hScalar hTop hFB hCV hRV
    hSmoothS hSmoothT hReference D' T hT q v
  let Eold := E
  let Enew := E'
  cases E with
  | @mk oldNative out inr outLin inLin outMem inMem outEnd inEnd outU inU outDet inDet =>
   cases E' with
   | @mk newNative out' inr' outLin' inLin' outMem' inMem' outEnd' inEnd' outU' inU' outDet' inDet' =>
    cases oldNative with
    | @mk oldFiber oldNorm oldHerm oldReal oldScalar oldTop oldFB oldCV oldRV oldSV
        oldNS oldDet oldDN oldNormD oldSD =>
     cases newNative with
     | @mk newFiber newNorm newHerm newReal newScalar newTop newFB newCV newRV newSV
         newNS newDet newDN newNormD newSD =>
      change newFiber = oldFiber at hF
      subst newFiber
      change HEq newNorm oldNorm at hNorm
      cases hNorm
      change HEq newHerm oldHerm at hHerm
      cases hHerm
      change HEq newReal oldReal at hReal
      cases hReal
      change HEq newScalar oldScalar at hScalar
      cases hScalar
      change HEq newTop oldTop at hTop
      cases hTop
      change HEq newFB oldFB at hFB
      cases hFB
      change HEq newCV oldCV at hCV
      cases hCV
      change HEq newRV oldRV at hRV
      cases hRV
      letI : ∀ x : P, NormedAddCommGroup (Eold.Fiber x) := FramedSU2Bundle.normedFiber Eold
      letI : ∀ x : P, InnerProductSpace ℂ (Eold.Fiber x) := FramedSU2Bundle.hermitianFiber Eold
      letI : ∀ x : P, FiniteDimensional ℂ (Eold.Fiber x) := ASDAdjoint.fiberFiniteDimensional Eold
      letI : ∀ x : P, CompleteSpace (Eold.Fiber x) := ASDAdjoint.fiberCompleteSpace Eold
      have hValue (s : ASDAdjoint.OriginalSection Eold) :
          referenceValue Enew Aref' s q v = referenceValue Eold Aref s q (dComp q v) :=
        eq_of_heq (hReference s q v)
      have hAction (s : ASDAdjoint.OriginalSection Eold) :
          ASDAdjoint.derivativeAction Enew Aref'.val.val T s q v =
            ASDAdjoint.derivativeAction Eold Aref.val.val T s q (dComp q v) := by
        let U : ASDAdjoint.OriginalSection Eold :=
          fun x => ASDAdjoint.AdjointFiber.toEnd (Eold.Fiber x) (T x) (s x)
        exact congrArg₂
          (fun a b : Eold.Fiber q => a - ASDAdjoint.AdjointFiber.toEnd (Eold.Fiber q) (T q) b)
          (hValue U) (hValue s)
      let oldDerivative := value Eold J Aref D T q (dComp q v)
      let newDerivative := value Enew J' Aref' D' (transportT T) q v
      change HEq newDerivative oldDerivative
      apply heq_of_eq
      apply Subtype.ext
      change ASDAdjoint.AdjointFiber.toEnd (Eold.Fiber q) newDerivative =
        ASDAdjoint.AdjointFiber.toEnd (Eold.Fiber q) oldDerivative
      apply ContinuousLinearMap.ext
      intro w
      obtain ⟨s, hs, heval⟩ := smoothOriginalSection_surjective_at Eold q w
      have hTestOld := native_adjoint_value_on_test_section Eold J Aref D T s hT hs q (dComp q v)
      have hTestNew := native_adjoint_value_on_test_section Enew J' Aref' D'
        (transportT T) (transportS s) (hSmoothT T hT) (hSmoothS s hs) q v
      change ASDAdjoint.AdjointFiber.toEnd (Eold.Fiber q) oldDerivative (s q) =
        ASDAdjoint.derivativeAction Eold Aref.val.val T s q (dComp q v) at hTestOld
      change ASDAdjoint.AdjointFiber.toEnd (Eold.Fiber q) newDerivative (s q) =
        ASDAdjoint.derivativeAction Enew Aref'.val.val T s q v at hTestNew
      rw [← heval, hTestNew, hTestOld]
      exact hAction s

#print axioms the_same_physical_adjoint_reference_keeps_its_native_derivative

end KnotHolonomy.ProofExecution20261113.OriginalASDSamePhysicalAdjointReferenceKeepsItsNativeDerivative
