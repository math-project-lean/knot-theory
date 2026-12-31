import KnotHolonomy.FullContracts20261013.ASDReference
import KnotHolonomy.ProofExecution20261113.OriginalASDSameFramedBundleKeepsItsActualSU2Reference
import KnotHolonomy.ProofExecution20261113.OriginalASDSameOpenSU2ConnectionKeepsItsActualDerivative

noncomputable section
open Bundle Manifold TopologicalSpace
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
set_option linter.style.haveILetI false
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.ProofExecution20261113.OriginalASDSameFramedBundleKeepsBothActualReferenceConnections
universe u

open private ReferenceDictionaries framedDictionaries same_reference_dictionaries
  referenceCov referenceCovSmooth readReferenceCov referenceCompatible
  ReferenceDictionaries.mk ReferenceDictionaries.normedFiber ReferenceDictionaries.hermitianFiber
  ReferenceDictionaries.realNormedFiber ReferenceDictionaries.scalarTower ReferenceDictionaries.totalTopology
  ReferenceDictionaries.fiberBundle ReferenceDictionaries.realVectorBundle ReferenceDictionaries.determinant
  from KnotHolonomy.ProofExecution20261113.OriginalASDSameFramedBundleKeepsItsActualSU2Reference

/-- Restriction uses the original pullback total space and its induced bundle
structures, together with the original determinant at each included point. -/
private def restrictReferenceDictionaries {M N : Type}
    [TopologicalSpace M] [TopologicalSpace N] {V : M → Type u}
    (Q : ReferenceDictionaries M V) (inc : C(N,M)) :
    ReferenceDictionaries N ((inc : N → M) *ᵖ V) := by
  letI := (ReferenceDictionaries.normedFiber Q)
  letI := (ReferenceDictionaries.realNormedFiber Q)
  letI := (ReferenceDictionaries.totalTopology Q)
  letI := (ReferenceDictionaries.fiberBundle Q)
  letI := (ReferenceDictionaries.realVectorBundle Q)
  exact @ReferenceDictionaries.mk N _ ((inc : N → M) *ᵖ V)
    (fun q => ReferenceDictionaries.normedFiber Q (inc q))
    (fun q => ReferenceDictionaries.hermitianFiber Q (inc q))
    (fun q => ReferenceDictionaries.realNormedFiber Q (inc q))
    (fun q => ReferenceDictionaries.scalarTower Q (inc q))
    (inferInstanceAs (TopologicalSpace (TotalSpace SU2Model ((inc : N → M) *ᵖ V))))
    (FiberBundle.pullback (F := SU2Model) (E := V) inc)
    (VectorBundle.pullback ℝ (F := SU2Model) (E := V) inc)
    (fun q => ReferenceDictionaries.determinant Q (inc q))

private theorem transport_restored_open_reference {M : Type} [hTop : TopologicalSpace M]
    (A B : ChartedSpace (Model 4) M) (U : Opens M)
    (hA : letI := A; IsManifold (𝓡 4) ∞ M)
    (hB : letI := B; IsManifold (𝓡 4) ∞ M)
    (hAtlas : B.atlas = A.atlas) {V V' : M → Type u} (hV : V' = V)
    (Q : ReferenceDictionaries M V) (Q' : ReferenceDictionaries M V') (hQ : HEq Q' Q) :
    let Aopen : ChartedSpace (Model 4) U := @TopologicalSpace.Opens.instChartedSpace (Model 4) M _ hTop A U
    let Bopen : ChartedSpace (Model 4) U := @TopologicalSpace.Opens.instChartedSpace (Model 4) M _ hTop B U
    let hAopen : letI := Aopen; IsManifold (𝓡 4) ∞ U := by
      letI := A
      letI := hA
      infer_instance
    let hBopen : letI := Bopen; IsManifold (𝓡 4) ∞ U := by
      letI := B
      letI := hB
      infer_instance
    let inc : C(U,M) := ⟨Subtype.val,continuous_subtype_val⟩
    let R := restrictReferenceDictionaries Q inc
    let R' := restrictReferenceDictionaries Q' inc
    ∀ (D : referenceCov R Aopen),
      referenceCovSmooth R Aopen hAopen D → referenceCompatible R Aopen D →
      ∃ D' : referenceCov R' Bopen,
        referenceCovSmooth R' Bopen hBopen D' ∧ referenceCompatible R' Bopen D' ∧
        ∀ (s : ∀ q : U, V q.val) (p : U) (z : Model 4),
          HEq (readReferenceCov R' Bopen D' (fun q => cast (congrFun hV.symm q.val) (s q)) p z)
            (readReferenceCov R Aopen D s p
              ((@mfderiv ℝ _ (Model 4) _ _ (Model 4) _ (𝓡 4) U _ Bopen
                (Model 4) _ _ (Model 4) _ (𝓡 4) U _ Aopen id p) z)) := by
  cases hV
  have h : Q' = Q := eq_of_heq hQ
  subst Q'
  intro Aopen Bopen hAopen hBopen inc R R' D hS hC
  letI := (ReferenceDictionaries.normedFiber R)
  letI := (ReferenceDictionaries.hermitianFiber R)
  letI := (ReferenceDictionaries.realNormedFiber R)
  letI := (ReferenceDictionaries.scalarTower R)
  letI := (ReferenceDictionaries.totalTopology R)
  letI := (ReferenceDictionaries.fiberBundle R)
  letI := (ReferenceDictionaries.realVectorBundle R)
  obtain ⟨D', hS', hC', hEval⟩ :=
    OriginalASDSameOpenSU2ConnectionKeepsItsActualDerivative.the_same_actual_open_su2_connection_keeps_the_native_derivative_and_compatibility
      M A B U hA hB hAtlas ((inc : U → M) *ᵖ V) (ReferenceDictionaries.determinant R) D hS hC
  exact ⟨D',hS',hC',fun s p z => heq_of_eq (hEval s p z)⟩

theorem the_same_framed_su2_bundle_keeps_both_actual_reference_connections :
    ∀ (K : Representative) (d : ImmersedDisk K) (G G' : Completion.Geometry d)
      (E : FramedSU2Bundle.{u} d G) (D : ASDReference.AmbientConnection E)
      (Aref : ASDConfiguration.SmoothSU2Connection E),
      let M := Completion.Ambient d
      let A := G.ambientCharts
      let B := G'.ambientCharts
      let outer := Completion.outerEnd d
      let inner := Completion.innerEndMap d
      let oldBundle := @FramedSU2BundleData.bundle M _ A outer inner E
      let Smooth {J : Completion.Geometry d} (F : FramedSU2Bundle.{u} d J)
          (C : ASDReference.AmbientConnection F) : Prop :=
        letI := J.ambientCharts
        letI := J.ambientManifold
        CovariantDerivative.ContMDiffCovariantDerivative C ∞
      let evalCov {J : Completion.Geometry d} (F : FramedSU2Bundle.{u} d J)
          (C : ASDReference.AmbientConnection F) (s : ∀ p, F.AmbientFiber p)
          (p : M) (z : Model 4) : F.AmbientFiber p :=
        letI := J.ambientCharts
        C s p z
      let evalComp {J : Completion.Geometry d} (F : FramedSU2Bundle.{u} d J)
          (C : ASDConfiguration.SmoothSU2Connection F) (s : ASDConfiguration.Section F)
          (p : ASDGeometry.Complement J) (z : Model 4) : F.Fiber p :=
        letI := J.ambientCharts
        C.val.val s p z
      B.atlas = A.atlas →
      Smooth E D → ASDReference.AmbientSU2Condition E D →
      ∃ (E' : FramedSU2Bundle.{u} d G') (hF : E'.AmbientFiber = E.AmbientFiber)
        (D' : ASDReference.AmbientConnection E') (Aref' : ASDConfiguration.SmoothSU2Connection E'),
        let newBundle := @FramedSU2BundleData.bundle M _ B outer inner E'
        HEq (@NativeSU2Bundle.normedFiber M _ B newBundle)
          (@NativeSU2Bundle.normedFiber M _ A oldBundle) ∧
        HEq (@NativeSU2Bundle.hermitianFiber M _ B newBundle)
          (@NativeSU2Bundle.hermitianFiber M _ A oldBundle) ∧
        HEq (@NativeSU2Bundle.realNormedFiber M _ B newBundle)
          (@NativeSU2Bundle.realNormedFiber M _ A oldBundle) ∧
        HEq (@NativeSU2Bundle.scalarTower M _ B newBundle)
          (@NativeSU2Bundle.scalarTower M _ A oldBundle) ∧
        HEq (@NativeSU2Bundle.totalTopology M _ B newBundle)
          (@NativeSU2Bundle.totalTopology M _ A oldBundle) ∧
        HEq (@NativeSU2Bundle.fiberBundle M _ B newBundle)
          (@NativeSU2Bundle.fiberBundle M _ A oldBundle) ∧
        HEq (@NativeSU2Bundle.complexVectorBundle M _ B newBundle)
          (@NativeSU2Bundle.complexVectorBundle M _ A oldBundle) ∧
        HEq (@NativeSU2Bundle.realVectorBundle M _ B newBundle)
          (@NativeSU2Bundle.realVectorBundle M _ A oldBundle) ∧
        HEq (@NativeSU2Bundle.determinant M _ B newBundle)
          (@NativeSU2Bundle.determinant M _ A oldBundle) ∧
        HEq (@FramedSU2BundleData.outer M _ B outer inner E') (@FramedSU2BundleData.outer M _ A outer inner E) ∧
        HEq (@FramedSU2BundleData.inner M _ B outer inner E') (@FramedSU2BundleData.inner M _ A outer inner E) ∧
        Smooth E' D' ∧ ASDReference.AmbientSU2Condition E' D' ∧
        (∀ (s : ∀ p, E.AmbientFiber p) (q : M) (z : Model 4),
          let s' := fun p => cast (congrFun hF.symm p) (s p)
          HEq (evalCov E' D' s' q z)
            (evalCov E D s q
              ((@mfderiv ℝ _ (Model 4) _ _ (Model 4) _ (𝓡 4) M _ B
                (Model 4) _ _ (Model 4) _ (𝓡 4) M _ A id q) z))) ∧
        let P := ASDGeometry.Complement G
        let P' := ASDGeometry.Complement G'
        let dId := fun q : P' =>
          @mfderiv ℝ _ (Model 4) _ _ (Model 4) _ (𝓡 4) P'
            (ASDGeometry.complementTopology G') (ASDGeometry.complementCharts G')
            (Model 4) _ _ (Model 4) _ (𝓡 4) P
            (ASDGeometry.complementTopology G) (ASDGeometry.complementCharts G) (id : P' → P) q
        ∀ (s : ASDConfiguration.Section E) (q : P') (z : Model 4),
          let s' : ASDConfiguration.Section E' :=
            fun p => cast (congrFun hF.symm p.val) (s p)
          HEq (evalComp E' Aref' s' q z) (evalComp E Aref s q (dId q z)) := by
  intro K d G G' E D Aref M A B outer inner oldBundle Smooth evalCov evalComp hAtlas hSmooth hSU2
  obtain ⟨E',hF,D',hN,hH,hR,hS,hT,hFB,hComplex,hReal,hDet,hOuter,hInner,hSmooth',hSU2',hAmbientEval⟩ :=
    OriginalASDSameFramedBundleKeepsItsActualSU2Reference.the_same_framed_su2_bundle_keeps_the_actual_ambient_reference
      K d G G' E D hAtlas hSmooth hSU2
  let Q := framedDictionaries E
  let Q' := framedDictionaries E'
  have hQ : HEq Q' Q := same_reference_dictionaries hF Q Q'
    hN hH hR hS hT hFB hReal hDet
  obtain ⟨C', hC', hCompat', hEval'⟩ :=
    transport_restored_open_reference A B G.complementOpen G.ambientManifold G'.ambientManifold hAtlas
      hF Q Q' hQ Aref.val.val Aref.val.property Aref.property
  let C : E'.SmoothConnection := ⟨C',hC'⟩
  let Aref' : ASDConfiguration.SmoothSU2Connection E' := ⟨C,hCompat'⟩
  exact ⟨E',hF,D',Aref',hN,hH,hR,hS,hT,hFB,hComplex,hReal,hDet,hOuter,hInner,
    hSmooth',hSU2',hAmbientEval,hEval'⟩

#print axioms the_same_framed_su2_bundle_keeps_both_actual_reference_connections

end KnotHolonomy.ProofExecution20261113.OriginalASDSameFramedBundleKeepsBothActualReferenceConnections
