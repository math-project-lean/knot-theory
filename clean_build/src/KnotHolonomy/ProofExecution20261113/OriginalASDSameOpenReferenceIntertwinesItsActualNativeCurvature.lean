import KnotHolonomy.ProofExecution20261113.OriginalASDSameOpenReferenceTransportsItsActualSectionsAndDerivatives
import KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalCurvatureHasItsActualKappaAndEnergy
import KnotHolonomy.ProofExecution20261113.NativeAdjointConnectionConstruction

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 159000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 9000000
set_option linter.style.haveILetI false
open Bundle Manifold Set Filter
open scoped Manifold ContDiff Bundle Topology
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.FullContracts20261013.ASDSectors
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113

namespace KnotHolonomy.ProofExecution20261113.OriginalASDSameOpenReferenceIntertwinesItsActualNativeCurvature

universe u

open private smooth_extend_germ from
  KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalCurvatureHasItsActualKappaAndEnergy
open private originalFiberSmooth from
  KnotHolonomy.ProofExecution20261113.NativeAdjointConnectionConstruction

/-- A test through an arbitrary fiber vector is obtained before invoking either
representation identity. Only the value at the center of its germ is prescribed. -/
private theorem smooth_section_at_vector
    {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
    (E : FramedSU2Bundle.{u} d G)
    (q : ASDGeometry.Complement G) (v : E.Fiber q) :
    ∃ s : ASDConfiguration.Section E,
      ASDConfiguration.SmoothSection E s ∧ s q = v := by
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := G.ambientT2
  let _ := originalFiberSmooth E
  obtain ⟨s, hs, hGerm⟩ := smooth_extend_germ (V := SU2Model) q v
  exact ⟨s, hs, hGerm.self_of_nhds.trans (FiberBundle.extend_apply_self SU2Model v)⟩

section Endomorphisms

variable {V W : Type u} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedAddCommGroup W] [NormedSpace ℂ W]

private theorem inverse_action
    (U : V ≃ₗᵢ[ℂ] W) (T' : V →L[ℂ] V) (T : W →L[ℂ] W)
    (h : ∀ v, U (T' v) = T (U v)) (w : W) :
    U.symm (T w) = T' (U.symm w) := by
  apply U.injective
  rw [U.apply_symm_apply, h, U.apply_symm_apply]

private theorem conjugate_action
    (U : V ≃ₗᵢ[ℂ] W) (T' : V →L[ℂ] V) (T : W →L[ℂ] W)
    (h : ∀ v, U (T' v) = T (U v)) :
    T.toLinearMap = U.toLinearEquiv.conj T'.toLinearMap := by
  apply LinearMap.ext
  intro w
  change T w = U (T' (U.symm w))
  rw [h, U.apply_symm_apply]

private theorem transported_op_norm_le
    (U : V ≃ₗᵢ[ℂ] W) (T' : V →L[ℂ] V) (T : W →L[ℂ] W)
    (h : ∀ v, U (T' v) = T (U v)) :
    ‖T'‖ ≤ ‖T‖ := by
  apply T'.opNorm_le_bound (norm_nonneg _)
  intro v
  calc
    ‖T' v‖ = ‖U (T' v)‖ := (U.norm_map _).symm
    _ = ‖T (U v)‖ := by rw [h]
    _ ≤ ‖T‖ * ‖U v‖ := T.le_opNorm _
    _ = ‖T‖ * ‖v‖ := by rw [U.norm_map]

private theorem transported_op_norm
    (U : V ≃ₗᵢ[ℂ] W) (T' : V →L[ℂ] V) (T : W →L[ℂ] W)
    (h : ∀ v, U (T' v) = T (U v)) :
    ‖T'‖ = ‖T‖ :=
  le_antisymm (transported_op_norm_le U T' T h)
    (transported_op_norm_le U.symm T T' (inverse_action U T' T h))

/-- The second operator may come from another pair of tangent vectors at the
same point. The order of multiplication is fixed before taking the trace. -/
private theorem transported_product_trace
    (U : V ≃ₗᵢ[ℂ] W) (T' : V →L[ℂ] V) (T : W →L[ℂ] W)
    (hT : ∀ v, U (T' v) = T (U v))
    (S' : V →L[ℂ] V) (S : W →L[ℂ] W)
    (hS : ∀ v, U (S' v) = S (U v)) :
    LinearMap.trace ℂ V (T'.toLinearMap.comp S'.toLinearMap) =
      LinearMap.trace ℂ W (T.toLinearMap.comp S.toLinearMap) := by
  have hProduct : T.toLinearMap.comp S.toLinearMap =
      U.toLinearEquiv.conj (T'.toLinearMap.comp S'.toLinearMap) := by
    apply LinearMap.ext
    intro w
    change T (S w) = U (T' (S' (U.symm w)))
    rw [hT, hS, U.apply_symm_apply]
  rw [hProduct, LinearMap.trace_conj']

end Endomorphisms

/-- The bracket is evaluated on the two original charted spaces. The equality
needed below concerns that single tangent vector at the test point. -/
private theorem cartan_expansion
    {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
    (E : FramedSU2Bundle.{u} d G)
    (Aref : ASDConfiguration.SmoothSU2Connection E)
    (X Y : ASDConfiguration.VectorField (G := G))
    (s : ASDConfiguration.Section E)
    (q : ASDGeometry.Complement G) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    let C := Aref.val.val
    ASDClosedGraph.nativeCurvatureAction E C X Y s q =
      C (fun p => C s p (Y p)) q (X q) -
      C (fun p => C s p (X p)) q (Y q) -
      C s q (_root_.VectorField.mlieBracket (𝓡 4) X Y q) := by
  rfl

/-- Smooth tests distinguish the two actual curvature endomorphisms on every
fiber vector because each such vector occurs as the value of a smooth test. -/
private theorem represented_action
    {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
    (E : FramedSU2Bundle.{u} d G)
    (Aref : ASDConfiguration.SmoothSU2Connection E)
    (F : ASDClosedGraph.TwoForm E)
    (hF : ASDClosedGraph.CurvatureRepresents E Aref.val.val F)
    (X Y : ASDConfiguration.VectorField (G := G))
    (hX : ASDConfiguration.SmoothVectorField X)
    (hY : ASDConfiguration.SmoothVectorField Y)
    (s : ASDConfiguration.Section E) (hs : ASDConfiguration.SmoothSection E s)
    (q : ASDGeometry.Complement G) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ASDClosedGraph.nativeCurvatureAction E Aref.val.val X Y s q =
      ASDAdjoint.AdjointFiber.toEnd _ (F q ![X q,Y q]) (s q) := by
  exact hF X Y s hX hY hs q

/-- The action on arbitrary sections uses only the two ordered derivatives
and the bracket identity. Smoothness is needed for the tensor assertion. -/
theorem the_same_open_reference_intertwines_its_actual_native_curvature :
    ∀ (K : Representative) (d : ImmersedDisk K) (G G' : Completion.Geometry d)
      (E : FramedSU2Bundle.{u} d G) (E' : FramedSU2Bundle.{u} d G')
      (Aref : ASDConfiguration.SmoothSU2Connection E)
      (Aref' : ASDConfiguration.SmoothSU2Connection E'),
      let M := Completion.Ambient d
      let A := G.ambientCharts
      let B := G'.ambientCharts
      let outer := Completion.outerEnd d
      let inner := Completion.innerEndMap d
      let oldBundle := @FramedSU2BundleData.bundle M _ A outer inner E
      let newBundle := @FramedSU2BundleData.bundle M _ B outer inner E'
      let evalComp {J : Completion.Geometry d} (F : FramedSU2Bundle.{u} d J)
          (C : ASDConfiguration.SmoothSU2Connection F) (s : ASDConfiguration.Section F)
          (p : ASDGeometry.Complement J) (z : Model 4) : F.Fiber p :=
        letI := J.ambientCharts
        C.val.val s p z
      let Z := Model 4
      let P := ASDGeometry.Complement G
      let P' := ASDGeometry.Complement G'
      let D := fun q : P' =>
        @mfderiv ℝ _ Z _ _ Z _ (𝓡 4) P' (ASDGeometry.complementTopology G')
          (ASDGeometry.complementCharts G') Z _ _ Z _ (𝓡 4) P
          (ASDGeometry.complementTopology G) (ASDGeometry.complementCharts G) (id : P' → P) q
      ∀ (hF : E'.AmbientFiber = E.AmbientFiber),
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
        (∀ (s : ASDConfiguration.Section E) (q : P') (z : Z),
          let s' : ASDConfiguration.Section E' := fun p => cast (congrFun hF.symm p.val) (s p)
          HEq (evalComp E' Aref' s' q z) (evalComp E Aref s q (D q z))) →
        let push : ASDConfiguration.Section E' → ASDConfiguration.Section E :=
          fun s' p => cast (congrFun hF p.val) (s' p)
        let bracket (J : Completion.Geometry d)
            (X Y : ASDConfiguration.VectorField (G := J)) (p : ASDGeometry.Complement J) : Z :=
          letI := J.ambientCharts
          letI := J.ambientManifold
          _root_.VectorField.mlieBracket (𝓡 4) X Y p
        let readEnd {J : Completion.Geometry d} (H : FramedSU2Bundle.{u} d J)
            (F : ASDClosedGraph.TwoForm H) (p : ASDGeometry.Complement J)
            (x y : Z) : H.Fiber p →L[ℂ] H.Fiber p :=
          letI := J.ambientCharts
          letI := J.ambientManifold
          ASDAdjoint.AdjointFiber.toEnd _ (F p ![x,y])
        ∃ U : ∀ q : P', E'.Fiber q ≃ₗᵢ[ℂ] E.Fiber q,
          (∀ (q : P') (v : E'.Fiber q), U q v = cast (congrFun hF q.val) v) ∧
          ∀ (q : P') (X' Y' : ASDConfiguration.VectorField (G := G'))
            (X Y : ASDConfiguration.VectorField (G := G)),
            (∀ p : P', D p (X' p) = X p) →
            (∀ p : P', D p (Y' p) = Y p) →
            D q (bracket G' X' Y' q) = bracket G X Y q →
            (∀ s' : ASDConfiguration.Section E',
              cast (congrFun hF q.val)
                (ASDClosedGraph.nativeCurvatureAction E' Aref'.val.val X' Y' s' q) =
              ASDClosedGraph.nativeCurvatureAction E Aref.val.val X Y (push s') q) ∧
            ∀ (F' : ASDClosedGraph.TwoForm E') (F : ASDClosedGraph.TwoForm E),
              ASDClosedGraph.CurvatureRepresents E' Aref'.val.val F' →
              ASDClosedGraph.CurvatureRepresents E Aref.val.val F →
              ASDConfiguration.SmoothVectorField X' →
              ASDConfiguration.SmoothVectorField Y' →
              ASDConfiguration.SmoothVectorField X →
              ASDConfiguration.SmoothVectorField Y →
              let T' := readEnd E' F' q (X' q) (Y' q)
              let T := readEnd E F q (X q) (Y q)
              (∀ v : E'.Fiber q, U q (T' v) = T (U q v)) ∧
              (∀ w : E.Fiber q, (U q).symm (T w) = T' ((U q).symm w)) ∧
              T.toLinearMap = (U q).toLinearEquiv.conj T'.toLinearMap ∧
              ‖T'‖ = ‖T‖ ∧
              ∀ (S' : E'.Fiber q →L[ℂ] E'.Fiber q) (S : E.Fiber q →L[ℂ] E.Fiber q),
                (∀ v : E'.Fiber q, U q (S' v) = S (U q v)) →
                LinearMap.trace ℂ (E'.Fiber q) (T'.toLinearMap.comp S'.toLinearMap) =
                  LinearMap.trace ℂ (E.Fiber q) (T.toLinearMap.comp S.toLinearMap) := by
  intro K d G G' E E' Aref Aref' M A B outer inner oldBundle newBundle evalComp Z P P' D
    hF hAtlas hNorm hHermitian hReal hTower hTop hFB hComplexVector hRealVector hOpen push bracket readEnd
  obtain ⟨U, hU, _, _, _, hSmooth, hFirst, _, _, _, hSecond⟩ :=
    OriginalASDSameOpenReferenceTransportsItsActualSectionsAndDerivatives.the_same_open_reference_transports_its_actual_sections_and_derivatives
      K d G G' E E' Aref Aref' hF hAtlas hNorm hHermitian hReal hTower hTop hFB
      hComplexVector hRealVector hOpen
  refine ⟨U, hU, ?_⟩
  intro q X' Y' X Y hX hY hBracket
  have hTransport (s' : ASDConfiguration.Section E') :
      U q (ASDClosedGraph.nativeCurvatureAction E' Aref'.val.val X' Y' s' q) =
        ASDClosedGraph.nativeCurvatureAction E Aref.val.val X Y (push s') q := by
    have hXY := hSecond s' Y' Y hY q (X' q)
    have hYX := hSecond s' X' X hX q (Y' q)
    have hLie := hFirst s' q (bracket G' X' Y' q)
    rw [hX q] at hXY
    rw [hY q] at hYX
    rw [hBracket] at hLie
    let xy' := evalComp E' Aref' (fun p => evalComp E' Aref' s' p (Y' p)) q (X' q)
    let yx' := evalComp E' Aref' (fun p => evalComp E' Aref' s' p (X' p)) q (Y' q)
    let lie' := evalComp E' Aref' s' q (bracket G' X' Y' q)
    let xy := evalComp E Aref (fun p => evalComp E Aref (push s') p (Y p)) q (X q)
    let yx := evalComp E Aref (fun p => evalComp E Aref (push s') p (X p)) q (Y q)
    let lie := evalComp E Aref (push s') q (bracket G X Y q)
    have hOld : ASDClosedGraph.nativeCurvatureAction E Aref.val.val X Y (push s') q =
        xy - yx - lie :=
      cartan_expansion E Aref X Y (push s') q
    have hNew : ASDClosedGraph.nativeCurvatureAction E' Aref'.val.val X' Y' s' q =
        xy' - yx' - lie' :=
      cartan_expansion E' Aref' X' Y' s' q
    change U q xy' = xy at hXY
    change U q yx' = yx at hYX
    change U q lie' = lie at hLie
    rw [hNew, hOld, map_sub, map_sub, hXY, hYX, hLie]
  constructor
  · intro s'
    have h := hTransport s'
    rw [hU] at h
    exact h
  intro F' F hF' hRep hX' hY' hXS hYS T' T
  have hIntertwine (v : E'.Fiber q) : U q (T' v) = T (U q v) := by
    obtain ⟨s', hs', hv⟩ := smooth_section_at_vector E' q v
    have hs : ASDConfiguration.SmoothSection E (push s') := (hSmooth s').mp hs'
    have hvOld : push s' q = U q v := by
      have hValue : push s' q = U q (s' q) := (hU q (s' q)).symm
      rw [hv] at hValue
      exact hValue
    have hNew :
        ASDClosedGraph.nativeCurvatureAction E' Aref'.val.val X' Y' s' q = T' (s' q) :=
      represented_action E' Aref' F' hF' X' Y' hX' hY' s' hs' q
    have hOld :
        ASDClosedGraph.nativeCurvatureAction E Aref.val.val X Y (push s') q = T (push s' q) :=
      represented_action E Aref F hRep X Y hXS hYS (push s') hs q
    rw [hv] at hNew
    rw [hvOld] at hOld
    calc
      U q (T' v) =
          U q (ASDClosedGraph.nativeCurvatureAction E' Aref'.val.val X' Y' s' q) :=
        congrArg (fun w => U q w) hNew.symm
      _ = ASDClosedGraph.nativeCurvatureAction E Aref.val.val X Y (push s') q :=
        hTransport s'
      _ = T (U q v) := hOld
  exact ⟨hIntertwine, inverse_action (U q) T' T hIntertwine,
    conjugate_action (U q) T' T hIntertwine,
    transported_op_norm (U q) T' T hIntertwine,
    transported_product_trace (U q) T' T hIntertwine⟩

private theorem checkedExpected :
  ∀ (K : Representative) (d : ImmersedDisk K) (G G' : Completion.Geometry d)
      (E : FramedSU2Bundle.{u} d G) (E' : FramedSU2Bundle.{u} d G')
      (Aref : ASDConfiguration.SmoothSU2Connection E)
      (Aref' : ASDConfiguration.SmoothSU2Connection E'),
      let M := Completion.Ambient d
      let A := G.ambientCharts
      let B := G'.ambientCharts
      let outer := Completion.outerEnd d
      let inner := Completion.innerEndMap d
      let oldBundle := @FramedSU2BundleData.bundle M _ A outer inner E
      let newBundle := @FramedSU2BundleData.bundle M _ B outer inner E'
      let evalComp {J : Completion.Geometry d} (F : FramedSU2Bundle.{u} d J)
          (C : ASDConfiguration.SmoothSU2Connection F) (s : ASDConfiguration.Section F)
          (p : ASDGeometry.Complement J) (z : Model 4) : F.Fiber p :=
        letI := J.ambientCharts
        C.val.val s p z
      let Z := Model 4
      let P := ASDGeometry.Complement G
      let P' := ASDGeometry.Complement G'
      let D := fun q : P' =>
        @mfderiv ℝ _ Z _ _ Z _ (𝓡 4) P' (ASDGeometry.complementTopology G')
          (ASDGeometry.complementCharts G') Z _ _ Z _ (𝓡 4) P
          (ASDGeometry.complementTopology G) (ASDGeometry.complementCharts G) (id : P' → P) q
      ∀ (hF : E'.AmbientFiber = E.AmbientFiber),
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
        (∀ (s : ASDConfiguration.Section E) (q : P') (z : Z),
          let s' : ASDConfiguration.Section E' := fun p => cast (congrFun hF.symm p.val) (s p)
          HEq (evalComp E' Aref' s' q z) (evalComp E Aref s q (D q z))) →
        let push : ASDConfiguration.Section E' → ASDConfiguration.Section E :=
          fun s' p => cast (congrFun hF p.val) (s' p)
        let bracket (J : Completion.Geometry d)
            (X Y : ASDConfiguration.VectorField (G := J)) (p : ASDGeometry.Complement J) : Z :=
          letI := J.ambientCharts
          letI := J.ambientManifold
          _root_.VectorField.mlieBracket (𝓡 4) X Y p
        let readEnd {J : Completion.Geometry d} (H : FramedSU2Bundle.{u} d J)
            (F : ASDClosedGraph.TwoForm H) (p : ASDGeometry.Complement J)
            (x y : Z) : H.Fiber p →L[ℂ] H.Fiber p :=
          letI := J.ambientCharts
          letI := J.ambientManifold
          ASDAdjoint.AdjointFiber.toEnd _ (F p ![x,y])
        ∃ U : ∀ q : P', E'.Fiber q ≃ₗᵢ[ℂ] E.Fiber q,
          (∀ (q : P') (v : E'.Fiber q), U q v = cast (congrFun hF q.val) v) ∧
          ∀ (q : P') (X' Y' : ASDConfiguration.VectorField (G := G'))
            (X Y : ASDConfiguration.VectorField (G := G)),
            (∀ p : P', D p (X' p) = X p) →
            (∀ p : P', D p (Y' p) = Y p) →
            D q (bracket G' X' Y' q) = bracket G X Y q →
            (∀ s' : ASDConfiguration.Section E',
              cast (congrFun hF q.val)
                (ASDClosedGraph.nativeCurvatureAction E' Aref'.val.val X' Y' s' q) =
              ASDClosedGraph.nativeCurvatureAction E Aref.val.val X Y (push s') q) ∧
            ∀ (F' : ASDClosedGraph.TwoForm E') (F : ASDClosedGraph.TwoForm E),
              ASDClosedGraph.CurvatureRepresents E' Aref'.val.val F' →
              ASDClosedGraph.CurvatureRepresents E Aref.val.val F →
              ASDConfiguration.SmoothVectorField X' →
              ASDConfiguration.SmoothVectorField Y' →
              ASDConfiguration.SmoothVectorField X →
              ASDConfiguration.SmoothVectorField Y →
              let T' := readEnd E' F' q (X' q) (Y' q)
              let T := readEnd E F q (X q) (Y q)
              (∀ v : E'.Fiber q, U q (T' v) = T (U q v)) ∧
              (∀ w : E.Fiber q, (U q).symm (T w) = T' ((U q).symm w)) ∧
              T.toLinearMap = (U q).toLinearEquiv.conj T'.toLinearMap ∧
              ‖T'‖ = ‖T‖ ∧
              ∀ (S' : E'.Fiber q →L[ℂ] E'.Fiber q) (S : E.Fiber q →L[ℂ] E.Fiber q),
                (∀ v : E'.Fiber q, U q (S' v) = S (U q v)) →
                LinearMap.trace ℂ (E'.Fiber q) (T'.toLinearMap.comp S'.toLinearMap) =
                  LinearMap.trace ℂ (E.Fiber q) (T.toLinearMap.comp S.toLinearMap) := the_same_open_reference_intertwines_its_actual_native_curvature.{u}

end KnotHolonomy.ProofExecution20261113.OriginalASDSameOpenReferenceIntertwinesItsActualNativeCurvature
