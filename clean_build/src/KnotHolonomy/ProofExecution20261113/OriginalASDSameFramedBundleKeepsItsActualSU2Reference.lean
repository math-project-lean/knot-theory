import KnotHolonomy.FullContracts20261013.ASDReference
import KnotHolonomy.ProofExecution20261113.OriginalASDSamePhysicalSU2BundleKeepsItsFramings
import KnotHolonomy.ProofExecution20261113.OriginalASDSamePhysicalSU2DerivativeKeepsItsThreeCompatibilityRows

noncomputable section
open Bundle Manifold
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

namespace KnotHolonomy.ProofExecution20261113.OriginalASDSameFramedBundleKeepsItsActualSU2Reference
universe u

/-- The physical dictionaries used by a covariant derivative and its three
SU(2) compatibility laws. The chart structure is deliberately a separate input. -/
private structure ReferenceDictionaries (M : Type) [TopologicalSpace M] (V : M → Type u) where
  [normedFiber : ∀ q, NormedAddCommGroup (V q)]
  [hermitianFiber : ∀ q, InnerProductSpace ℂ (V q)]
  [realNormedFiber : ∀ q, NormedSpace ℝ (V q)]
  [scalarTower : ∀ q, IsScalarTower ℝ ℂ (V q)]
  [totalTopology : TopologicalSpace (TotalSpace SU2Model V)]
  [fiberBundle : FiberBundle SU2Model V]
  [realVectorBundle : VectorBundle ℝ SU2Model V]
  determinant : ∀ q, ContinuousAlternatingMap ℂ (V q) ℂ (Fin 2)

private def framedDictionaries {K : Representative} {d : ImmersedDisk K}
    {G : Completion.Geometry d} (E : FramedSU2Bundle.{u} d G) :
    ReferenceDictionaries (Completion.Ambient d) E.AmbientFiber := by
  letI := G.ambientCharts
  let N := E.bundle
  exact {
    normedFiber := N.normedFiber
    hermitianFiber := N.hermitianFiber
    realNormedFiber := N.realNormedFiber
    scalarTower := N.scalarTower
    totalTopology := N.totalTopology
    fiberBundle := N.fiberBundle
    realVectorBundle := N.realVectorBundle
    determinant := N.determinant }

private theorem same_reference_dictionaries {M : Type} [TopologicalSpace M]
    {V V' : M → Type u} (hV : V' = V)
    (Q : ReferenceDictionaries M V) (Q' : ReferenceDictionaries M V')
    (hN : HEq Q'.normedFiber Q.normedFiber)
    (hH : HEq Q'.hermitianFiber Q.hermitianFiber)
    (hR : HEq Q'.realNormedFiber Q.realNormedFiber)
    (hS : HEq Q'.scalarTower Q.scalarTower)
    (hT : HEq Q'.totalTopology Q.totalTopology)
    (hF : HEq Q'.fiberBundle Q.fiberBundle)
    (hB : HEq Q'.realVectorBundle Q.realVectorBundle)
    (hD : HEq Q'.determinant Q.determinant) : HEq Q' Q := by
  cases hV
  cases Q
  cases Q'
  cases hN
  cases hH
  cases hR
  cases hS
  cases hT
  cases hF
  cases hB
  cases hD
  rfl

private def referenceCov {M : Type} [TopologicalSpace M] {V : M → Type u}
    (Q : ReferenceDictionaries M V) (A : ChartedSpace (Model 4) M) : Type _ := by
  letI := A
  letI := Q.normedFiber
  letI := Q.realNormedFiber
  letI := Q.totalTopology
  letI := Q.fiberBundle
  letI := Q.realVectorBundle
  exact CovariantDerivative (𝓡 4) SU2Model V

private def referenceCovSmooth {M : Type} [TopologicalSpace M] {V : M → Type u}
    (Q : ReferenceDictionaries M V) (A : ChartedSpace (Model 4) M)
    (hA : letI := A; IsManifold (𝓡 4) ∞ M) (D : referenceCov Q A) : Prop := by
  letI := A
  letI := hA
  letI := Q.normedFiber
  letI := Q.realNormedFiber
  letI := Q.totalTopology
  letI := Q.fiberBundle
  letI := Q.realVectorBundle
  exact CovariantDerivative.ContMDiffCovariantDerivative D ∞

private def readReferenceCov {M : Type} [TopologicalSpace M] {V : M → Type u}
    (Q : ReferenceDictionaries M V) (A : ChartedSpace (Model 4) M)
    (D : referenceCov Q A) (s : ∀ q, V q) (q : M) (z : Model 4) : V q := by
  letI := A
  letI := Q.normedFiber
  letI := Q.realNormedFiber
  letI := Q.totalTopology
  letI := Q.fiberBundle
  letI := Q.realVectorBundle
  exact (show CovariantDerivative (𝓡 4) SU2Model V from D) s q z

private def referenceCompatible {M : Type} [TopologicalSpace M] {V : M → Type u}
    (Q : ReferenceDictionaries M V) (A : ChartedSpace (Model 4) M)
    (D : referenceCov Q A) : Prop := by
  letI := A
  letI := Q.normedFiber
  letI := Q.hermitianFiber
  letI := Q.realNormedFiber
  letI := Q.scalarTower
  letI := Q.totalTopology
  letI := Q.fiberBundle
  letI := Q.realVectorBundle
  letI := FiberBundle.chartedSpace (B := M) (HB := Model 4) (F := SU2Model) (E := V)
  let smoothSection (s : ∀ q, V q) :=
    ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,SU2Model)) ∞
      (fun q => (⟨q,s q⟩ : TotalSpace SU2Model V))
  let read := readReferenceCov Q A D
  exact
    (∀ (f : M → ℂ) (s : ∀ q, V q),
      ContMDiff (𝓡 4) 𝓘(ℝ,ℂ) ∞ f → smoothSection s →
      ∀ (q : M) (z : Model 4),
        read (fun p => f p • s p) q z = f q • read s q z + (mvfderiv (𝓡 4) f q z) • s q) ∧
    (∀ (s t : ∀ q, V q), smoothSection s → smoothSection t →
      ∀ (q : M) (z : Model 4),
        mvfderiv (𝓡 4) (fun p => inner ℂ (s p) (t p)) q z =
          inner ℂ (read s q z) (t q) + inner ℂ (s q) (read t q z)) ∧
    (∀ (s t : ∀ q, V q), smoothSection s → smoothSection t →
      ∀ (q : M) (z : Model 4),
        mvfderiv (𝓡 4) (fun p => Q.determinant p ![s p,t p]) q z =
          Q.determinant q ![read s q z,t q] + Q.determinant q ![s q,read t q z])

/-- Eliminate the heterogeneous equalities at independently quantified
dictionary arguments, keeping the two chart structures distinct. -/
private theorem transport_restored_reference {M : Type} [hTop : TopologicalSpace M]
    {V V' : M → Type u} (hV : V' = V)
    (Q : ReferenceDictionaries M V) (Q' : ReferenceDictionaries M V') (hQ : HEq Q' Q)
    (A B : ChartedSpace (Model 4) M)
    (hA : letI := A; IsManifold (𝓡 4) ∞ M)
    (hB : letI := B; IsManifold (𝓡 4) ∞ M)
    (hAtlas : B.atlas = A.atlas) (D : referenceCov Q A)
    (hS : referenceCovSmooth Q A hA D) (hC : referenceCompatible Q A D) :
    ∃ D' : referenceCov Q' B,
      referenceCovSmooth Q' B hB D' ∧ referenceCompatible Q' B D' ∧
      ∀ (s : ∀ p, V p) (q : M) (z : Model 4),
        HEq (readReferenceCov Q' B D' (fun p => cast (congrFun hV.symm p) (s p)) q z)
          (readReferenceCov Q A D s q
            ((@mfderiv ℝ _ (Model 4) _ _ (Model 4) _ (𝓡 4) M hTop B
              (Model 4) _ _ (Model 4) _ (𝓡 4) M hTop A id q) z)) := by
  cases hV
  have h : Q' = Q := eq_of_heq hQ
  subst Q'
  letI := Q.normedFiber
  letI := Q.hermitianFiber
  letI := Q.realNormedFiber
  letI := Q.scalarTower
  letI := Q.totalTopology
  letI := Q.fiberBundle
  letI := Q.realVectorBundle
  obtain ⟨D', hS', hC', hEval⟩ :=
    OriginalASDSamePhysicalSU2DerivativeKeepsItsThreeCompatibilityRows.the_same_smooth_su2_derivative_keeps_the_actual_complex_hermitian_and_determinant_rows
      M V Q.determinant A B hA hB hAtlas D hS hC
  refine ⟨D', hS', hC', ?_⟩
  intro s q z
  exact heq_of_eq (hEval s q z)

theorem the_same_framed_su2_bundle_keeps_the_actual_ambient_reference :
    ∀ (K : Representative) (d : ImmersedDisk K) (G G' : Completion.Geometry d)
      (E : FramedSU2Bundle.{u} d G) (D : ASDReference.AmbientConnection E),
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
      B.atlas = A.atlas →
      Smooth E D → ASDReference.AmbientSU2Condition E D →
      ∃ (E' : FramedSU2Bundle.{u} d G') (hF : E'.AmbientFiber = E.AmbientFiber)
        (D' : ASDReference.AmbientConnection E'),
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
        ∀ (s : ∀ p, E.AmbientFiber p) (q : M) (z : Model 4),
          let s' := fun p => cast (congrFun hF.symm p) (s p)
          HEq (evalCov E' D' s' q z)
            (evalCov E D s q
              ((@mfderiv ℝ _ (Model 4) _ _ (Model 4) _ (𝓡 4) M _ B
                (Model 4) _ _ (Model 4) _ (𝓡 4) M _ A id q) z)) := by
  intro K d G G' E D M A B outer inner oldBundle Smooth evalCov hAtlas hSmooth hCompatible
  obtain ⟨E', hF, hN, hH, hR, hS, hT, hFB, hComplex, hReal, hDet, hOuter, hInner⟩ :=
    OriginalASDSamePhysicalSU2BundleKeepsItsFramings.the_same_actual_framed_su2_bundle_keeps_its_physical_data
      K d G G' E hAtlas
  let Q := framedDictionaries E
  let Q' := framedDictionaries E'
  have hQ : HEq Q' Q := same_reference_dictionaries hF Q Q'
    hN hH hR hS hT hFB hReal hDet
  obtain ⟨D', hSmooth', hCompatible', hEval'⟩ :=
    transport_restored_reference hF Q Q' hQ A B G.ambientManifold G'.ambientManifold hAtlas
      D hSmooth hCompatible
  exact ⟨E',hF,D',hN,hH,hR,hS,hT,hFB,hComplex,hReal,hDet,hOuter,hInner,
    hSmooth',hCompatible',hEval'⟩

#print axioms the_same_framed_su2_bundle_keeps_the_actual_ambient_reference

end KnotHolonomy.ProofExecution20261113.OriginalASDSameFramedBundleKeepsItsActualSU2Reference
