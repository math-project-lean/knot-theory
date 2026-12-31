import KnotHolonomy.ProofExecution20261113.OriginalTheSameMeasuredReferencePreservesItsActualFirstColumn
import KnotHolonomy.ProofExecution20261113.OriginalTheMeasuredChangeKeepsTheWholeOuterFrameAndItsActualFirstProjection

noncomputable section
open Set Function Bundle Manifold
open scoped _root_.Topology Bundle Manifold ContDiff Matrix InnerProductSpace ComplexConjugate
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.ASDSectors
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 32768
set_option synthInstance.maxHeartbeats 3000000
set_option synthInstance.maxSize 8100
set_option maxHeartbeats 45000000
open KnotHolonomy.ProofExecution20261113.OriginalTheSameMeasuredReferencePreservesItsActualFirstColumn
open KnotHolonomy.ProofExecution20261113.OriginalTheMeasuredChangeKeepsTheWholeOuterFrameAndItsActualFirstProjection

namespace KnotHolonomy.ProofExecution20261113.OriginalTheActualMeasuredProjectionAlsoCommutesWithItsCartanCorrection

universe u

private theorem add_cartan {V : Type u}
    [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V]
    (L : V →L[ℂ] V) (p : V → V) (hp : ∀ w, p w = L w)
    (C : V → V) (t : ℝ)
    (hC : ∀ w, C w = t • (Complex.I • ((2 : ℂ) • p w - w)))
    (x y : V) :
    p x + C (p y) = p (x + C y) := by
  rw [hC (p y), hC y]
  simp only [hp]
  rw [map_add, ContinuousLinearMap.map_smul_of_tower, map_smul, map_sub, map_smul]

theorem the_actual_measured_projection_also_commutes_with_its_cartan_correction :
∀ {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S R : ASDSetup.Raw.{u} d ν omega)
    (hF : R.bundle.AmbientFiber = S.bundle.AmbientFiber)
    (hN : R.normalReduction.neighborhood = S.normalReduction.neighborhood),
    let A := S.completion.ambientCharts
    let B := R.completion.ambientCharts
    let W := Completion.Ambient d
    let outer := Completion.outerEnd d
    let inner := Completion.innerEndMap d
    let oldBundle := @FramedSU2BundleData.bundle W _ A outer inner S.bundle
    let newBundle := @FramedSU2BundleData.bundle W _ B outer inner R.bundle
    let G := S.completion
    let G' := R.completion
    let P := ASDGeometry.Complement G
    let P' := ASDGeometry.Complement G'
    let Z := Model 4
    let evalRef {I : Completion.Geometry d} (V : FramedSU2Bundle.{u} d I)
        (C : ASDConfiguration.SmoothSU2Connection V) (s : ASDConfiguration.Section V)
        (q : ASDGeometry.Complement I) (v : Z) : V.Fiber q :=
      letI := I.ambientCharts
      C.val.val s q v
    let dComp := fun q : P' =>
      @mfderiv ℝ _ Z _ _ Z _ (𝓡 4) P' (ASDGeometry.complementTopology G')
        (ASDGeometry.complementCharts G') Z _ _ Z _ (𝓡 4) P
        (ASDGeometry.complementTopology G) (ASDGeometry.complementCharts G) (id : P' → P) q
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
    HEq (@NativeSU2Bundle.determinant W _ B newBundle)
      (@NativeSU2Bundle.determinant W _ A oldBundle) →
    HEq (@FramedSU2BundleData.outer W _ B outer inner R.bundle)
      (@FramedSU2BundleData.outer W _ A outer inner S.bundle) →
    HEq (@FramedSU2BundleData.inner W _ B outer inner R.bundle)
      (@FramedSU2BundleData.inner W _ A outer inner S.bundle) →
    (∀ q : R.normalReduction.neighborhood, HEq (R.normalReduction.projection q)
      (S.normalReduction.projection ⟨q.val, Eq.mp
        (congrArg (fun V : TopologicalSpace.Opens W => q.val ∈ V) hN) q.property⟩)) →
    (∀ (s : ASDConfiguration.Section S.bundle) (q : P') (v : Z),
      let s' : ASDConfiguration.Section R.bundle := fun p => cast (congrFun hF.symm p.val) (s p)
      HEq (evalRef R.bundle R.reference s' q v)
        (evalRef S.bundle S.reference s q (dComp q v))) →
    let data := fun T : ASDSetup.Raw.{u} d ν omega =>
      let E := T.bundle
      let G := T.completion
      letI := G.ambientCharts
      letI := G.ambientManifold
      letI := E.bundle.normedFiber
      letI := E.bundle.hermitianFiber
      letI := E.bundle.realNormedFiber
      letI := E.bundle.scalarTower
      letI := E.bundle.totalTopology
      letI := E.bundle.fiberBundle
      letI := E.bundle.complexVectorBundle
      letI := E.bundle.realVectorBundle
      letI := E.bundle.smoothVectorBundle
      E.outer.baseSet = Set.univ ∧
      E.inner = E.outer ∧
      (∀ q (v w : SU2Model),
        Inner.inner ℂ (E.outer.symmL ℂ q v) (E.outer.symmL ℂ q w) = Inner.inner ℂ v w) ∧
      (∀ q (v w : SU2Model), E.bundle.determinant q
        ![E.outer.symmL ℂ q v, E.outer.symmL ℂ q w] = v 0 * w 1 - v 1 * w 0) ∧
      ∀ (q : T.normalReduction.neighborhood) (w : E.AmbientFiber q.val),
        E.outer.symmL ℂ q.val
          (((E.outer (⟨q.val, w⟩ : TotalSpace SU2Model E.AmbientFiber)).2 0) •
            EuclideanSpace.basisFun (Fin 2) ℂ 0) = T.normalReduction.projection q w
    let keeps := fun T : ASDSetup.Raw.{u} d ν omega =>
      let E := T.bundle
      let G := T.completion
      letI := G.ambientCharts
      letI := G.ambientManifold
      letI := E.bundle.normedFiber
      letI := E.bundle.hermitianFiber
      letI := E.bundle.realNormedFiber
      letI := E.bundle.scalarTower
      letI := E.bundle.totalTopology
      letI := E.bundle.fiberBundle
      letI := E.bundle.complexVectorBundle
      letI := E.bundle.realVectorBundle
      letI := E.bundle.smoothVectorBundle
      let Q := ASDGeometry.Complement G
      let p₀ := fun (q : Completion.Ambient d) (w : E.AmbientFiber q) =>
        E.outer.symmL ℂ q
          (((E.outer (⟨q, w⟩ : TotalSpace SU2Model E.AmbientFiber)).2 0) •
            EuclideanSpace.basisFun (Fin 2) ℂ 0)
      ∀ s : ASDConfiguration.Section E, ASDConfiguration.SmoothSection E s →
        ASDConfiguration.SmoothSection E (fun p => p₀ p.val (s p)) ∧
        ∀ (q : Q) (v : TangentSpace (𝓡 4) q),
          T.reference.val.val (fun p => p₀ p.val (s p)) q v =
            p₀ q.val (T.reference.val.val s q v)
    data S → keeps S → data R ∧ keeps R ∧
    let E := R.bundle
    letI := G'.ambientCharts
    letI := G'.ambientManifold
    letI := E.bundle.normedFiber
    letI := E.bundle.hermitianFiber
    letI := E.bundle.realNormedFiber
    letI := E.bundle.scalarTower
    letI := E.bundle.totalTopology
    letI := E.bundle.fiberBundle
    letI := E.bundle.complexVectorBundle
    letI := E.bundle.realVectorBundle
    letI := E.bundle.smoothVectorBundle
    let Tan := TangentSpace (𝓡 4) (M := P')
    let p₀ := fun (q : Completion.Ambient d) (w : E.AmbientFiber q) =>
      E.outer.symmL ℂ q
        (((E.outer (⟨q, w⟩ : TotalSpace SU2Model E.AmbientFiber)).2 0) •
          EuclideanSpace.basisFun (Fin 2) ℂ 0)
    ∀ (b : ASDAdjoint.CovariantTensor E 1)
      (U : ASDConfiguration.SmoothSU2Connection E),
      U.val.val = ASDAdjoint.addToConnection E R.reference.val.val b →
      (∀ (q : P') (v : Tan q), ∃ t : ℝ, ∀ w : E.Fiber q,
        ASDAdjoint.AdjointFiber.toEnd _ (b q ![v]) w =
          t • (Complex.I • ((2 : ℂ) • (show E.Fiber q from p₀ q.val w) - w))) →
      ∀ s : ASDConfiguration.Section E, ASDConfiguration.SmoothSection E s →
        ∀ (q : P') (v : Tan q),
          U.val.val (fun p => p₀ p.val (s p)) q v = p₀ q.val (U.val.val s q v) := by
  intro K d ν omega S R hF hN
    A B W outer inner oldBundle newBundle G G' P P' Z evalRef dComp
    hAtlas hNorm hHerm hReal hTower hTop hFB hCV hRV hDet hOuter hInner hProj hRef data keeps hData hKeep
  have hR : data R :=
    the_measured_change_keeps_the_whole_outer_frame_and_its_actual_first_projection
      S R hF hN hNorm hHerm hTop hDet hOuter hInner hProj hData
  have hK : keeps R :=
    the_same_measured_reference_preserves_its_actual_first_column
      S R hF hAtlas hNorm hHerm hReal hTower hTop hFB hCV hRV hOuter hRef hKeep
  refine ⟨hR, hK, ?_⟩
  intro E Tan p₀ b U hU hCartan s hs q v
  let _ := G'.ambientCharts
  let _ := G'.ambientManifold
  have hbase : q.val ∈ E.outer.baseSet := by
    have hb : E.outer.baseSet = Set.univ := hR.1
    rw [hb]
    exact Set.mem_univ _
  let C := E.outer.continuousLinearMapAt ℂ q.val
  let first : SU2Model →L[ℂ] SU2Model :=
    (EuclideanSpace.proj 0).smulRight (EuclideanSpace.basisFun (Fin 2) ℂ 0)
  let L : E.Fiber q →L[ℂ] E.Fiber q :=
    (E.outer.symmL ℂ q.val).comp (first.comp C)
  let p : E.Fiber q → E.Fiber q := fun w => p₀ q.val w
  have hp (w : E.Fiber q) : p w = L w := by
    have he : (E.outer (⟨q.val, w⟩ : TotalSpace SU2Model E.AmbientFiber)).2 = C w :=
      (Trivialization.continuousLinearMapAt_apply_of_mem ℂ E.outer hbase w).symm
    exact congrArg (fun z : SU2Model => E.outer.symmL ℂ q.val
      ((z 0) • EuclideanSpace.basisFun (Fin 2) ℂ 0)) he
  obtain ⟨t, ht⟩ := hCartan q v
  have hv : (fun _ : Fin 1 => v) = ![v] := by
    funext i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    rfl
  have hparallel :
      R.reference.val.val (fun r => p₀ r.val (s r)) q v =
        p₀ q.val (R.reference.val.val s q v) :=
    (hK s hs).2 q v
  rw [hU, ASDAdjoint.addToConnection_apply, ASDAdjoint.addToConnection_apply,
    hparallel, hv]
  exact add_cartan L p hp (fun w => ASDAdjoint.AdjointFiber.toEnd _ (b q ![v]) w)
    t ht (R.reference.val.val s q v) (s q)

private theorem checkedExpected :
  ∀ {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S R : ASDSetup.Raw.{u} d ν omega)
    (hF : R.bundle.AmbientFiber = S.bundle.AmbientFiber)
    (hN : R.normalReduction.neighborhood = S.normalReduction.neighborhood),
    let A := S.completion.ambientCharts
    let B := R.completion.ambientCharts
    let W := Completion.Ambient d
    let outer := Completion.outerEnd d
    let inner := Completion.innerEndMap d
    let oldBundle := @FramedSU2BundleData.bundle W _ A outer inner S.bundle
    let newBundle := @FramedSU2BundleData.bundle W _ B outer inner R.bundle
    let G := S.completion
    let G' := R.completion
    let P := ASDGeometry.Complement G
    let P' := ASDGeometry.Complement G'
    let Z := Model 4
    let evalRef {I : Completion.Geometry d} (V : FramedSU2Bundle.{u} d I)
        (C : ASDConfiguration.SmoothSU2Connection V) (s : ASDConfiguration.Section V)
        (q : ASDGeometry.Complement I) (v : Z) : V.Fiber q :=
      letI := I.ambientCharts
      C.val.val s q v
    let dComp := fun q : P' =>
      @mfderiv ℝ _ Z _ _ Z _ (𝓡 4) P' (ASDGeometry.complementTopology G')
        (ASDGeometry.complementCharts G') Z _ _ Z _ (𝓡 4) P
        (ASDGeometry.complementTopology G) (ASDGeometry.complementCharts G) (id : P' → P) q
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
    HEq (@NativeSU2Bundle.determinant W _ B newBundle)
      (@NativeSU2Bundle.determinant W _ A oldBundle) →
    HEq (@FramedSU2BundleData.outer W _ B outer inner R.bundle)
      (@FramedSU2BundleData.outer W _ A outer inner S.bundle) →
    HEq (@FramedSU2BundleData.inner W _ B outer inner R.bundle)
      (@FramedSU2BundleData.inner W _ A outer inner S.bundle) →
    (∀ q : R.normalReduction.neighborhood, HEq (R.normalReduction.projection q)
      (S.normalReduction.projection ⟨q.val, Eq.mp
        (congrArg (fun V : TopologicalSpace.Opens W => q.val ∈ V) hN) q.property⟩)) →
    (∀ (s : ASDConfiguration.Section S.bundle) (q : P') (v : Z),
      let s' : ASDConfiguration.Section R.bundle := fun p => cast (congrFun hF.symm p.val) (s p)
      HEq (evalRef R.bundle R.reference s' q v)
        (evalRef S.bundle S.reference s q (dComp q v))) →
    let data := fun T : ASDSetup.Raw.{u} d ν omega =>
      let E := T.bundle
      let G := T.completion
      letI := G.ambientCharts
      letI := G.ambientManifold
      letI := E.bundle.normedFiber
      letI := E.bundle.hermitianFiber
      letI := E.bundle.realNormedFiber
      letI := E.bundle.scalarTower
      letI := E.bundle.totalTopology
      letI := E.bundle.fiberBundle
      letI := E.bundle.complexVectorBundle
      letI := E.bundle.realVectorBundle
      letI := E.bundle.smoothVectorBundle
      E.outer.baseSet = Set.univ ∧
      E.inner = E.outer ∧
      (∀ q (v w : SU2Model),
        Inner.inner ℂ (E.outer.symmL ℂ q v) (E.outer.symmL ℂ q w) = Inner.inner ℂ v w) ∧
      (∀ q (v w : SU2Model), E.bundle.determinant q
        ![E.outer.symmL ℂ q v, E.outer.symmL ℂ q w] = v 0 * w 1 - v 1 * w 0) ∧
      ∀ (q : T.normalReduction.neighborhood) (w : E.AmbientFiber q.val),
        E.outer.symmL ℂ q.val
          (((E.outer (⟨q.val, w⟩ : TotalSpace SU2Model E.AmbientFiber)).2 0) •
            EuclideanSpace.basisFun (Fin 2) ℂ 0) = T.normalReduction.projection q w
    let keeps := fun T : ASDSetup.Raw.{u} d ν omega =>
      let E := T.bundle
      let G := T.completion
      letI := G.ambientCharts
      letI := G.ambientManifold
      letI := E.bundle.normedFiber
      letI := E.bundle.hermitianFiber
      letI := E.bundle.realNormedFiber
      letI := E.bundle.scalarTower
      letI := E.bundle.totalTopology
      letI := E.bundle.fiberBundle
      letI := E.bundle.complexVectorBundle
      letI := E.bundle.realVectorBundle
      letI := E.bundle.smoothVectorBundle
      let Q := ASDGeometry.Complement G
      let p₀ := fun (q : Completion.Ambient d) (w : E.AmbientFiber q) =>
        E.outer.symmL ℂ q
          (((E.outer (⟨q, w⟩ : TotalSpace SU2Model E.AmbientFiber)).2 0) •
            EuclideanSpace.basisFun (Fin 2) ℂ 0)
      ∀ s : ASDConfiguration.Section E, ASDConfiguration.SmoothSection E s →
        ASDConfiguration.SmoothSection E (fun p => p₀ p.val (s p)) ∧
        ∀ (q : Q) (v : TangentSpace (𝓡 4) q),
          T.reference.val.val (fun p => p₀ p.val (s p)) q v =
            p₀ q.val (T.reference.val.val s q v)
    data S → keeps S → data R ∧ keeps R ∧
    let E := R.bundle
    letI := G'.ambientCharts
    letI := G'.ambientManifold
    letI := E.bundle.normedFiber
    letI := E.bundle.hermitianFiber
    letI := E.bundle.realNormedFiber
    letI := E.bundle.scalarTower
    letI := E.bundle.totalTopology
    letI := E.bundle.fiberBundle
    letI := E.bundle.complexVectorBundle
    letI := E.bundle.realVectorBundle
    letI := E.bundle.smoothVectorBundle
    let Tan := TangentSpace (𝓡 4) (M := P')
    let p₀ := fun (q : Completion.Ambient d) (w : E.AmbientFiber q) =>
      E.outer.symmL ℂ q
        (((E.outer (⟨q, w⟩ : TotalSpace SU2Model E.AmbientFiber)).2 0) •
          EuclideanSpace.basisFun (Fin 2) ℂ 0)
    ∀ (b : ASDAdjoint.CovariantTensor E 1)
      (U : ASDConfiguration.SmoothSU2Connection E),
      U.val.val = ASDAdjoint.addToConnection E R.reference.val.val b →
      (∀ (q : P') (v : Tan q), ∃ t : ℝ, ∀ w : E.Fiber q,
        ASDAdjoint.AdjointFiber.toEnd _ (b q ![v]) w =
          t • (Complex.I • ((2 : ℂ) • (show E.Fiber q from p₀ q.val w) - w))) →
      ∀ s : ASDConfiguration.Section E, ASDConfiguration.SmoothSection E s →
        ∀ (q : P') (v : Tan q),
          U.val.val (fun p => p₀ p.val (s p)) q v = p₀ q.val (U.val.val s q v) := the_actual_measured_projection_also_commutes_with_its_cartan_correction.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheActualMeasuredProjectionAlsoCommutesWithItsCartanCorrection
