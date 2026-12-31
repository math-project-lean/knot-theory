import KnotHolonomy.ProofExecution20261113.OriginalASDTheOpenIdentityPreservesActualBracketsAndPositiveFrames
import KnotHolonomy.ProofExecution20261113.OriginalASDSameOpenReferenceIntertwinesItsActualNativeCurvature

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 159000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 16000000
set_option linter.style.haveILetI false
open Bundle Manifold Set Filter MeasureTheory
open scoped Manifold ContDiff Bundle _root_.Topology ENNReal BigOperators
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.FullContracts20261013.ASDSectors
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113

namespace KnotHolonomy.ProofExecution20261113.OriginalASDTheIdentityIntertwinesEveryActualReferenceCurvature

universe u

/-- Keep the two chart structures visible in the four field types. At the
center the fields read the prescribed vectors and their images under D.
The bracket is transported with the derivative of the literal identity. -/
private theorem smooth_pair_for_the_identity
    {K : Representative} {d : ImmersedDisk K}
    (G G' : Completion.Geometry d) (hAtlas : G'.ambientCharts.atlas = G.ambientCharts.atlas) :
    let Z := Model 4
    let P := ASDGeometry.Complement G
    let P' := ASDGeometry.Complement G'
    let dComp := fun q : P' =>
      @mfderiv ℝ _ Z _ _ Z _ (𝓡 4) P' (ASDGeometry.complementTopology G')
        (ASDGeometry.complementCharts G') Z _ _ Z _ (𝓡 4) P
        (ASDGeometry.complementTopology G) (ASDGeometry.complementCharts G) (id : P' → P) q
    ∀ (D : P' → Z ≃L[ℝ] Z), (∀ q v, D q v = dComp q v) →
    ∀ (q : P') (v w : Z),
      ∃ (X' Y' : ASDConfiguration.VectorField (G := G'))
        (X Y : ASDConfiguration.VectorField (G := G)),
        ASDConfiguration.SmoothVectorField (G := G') X' ∧
        ASDConfiguration.SmoothVectorField (G := G') Y' ∧
        ASDConfiguration.SmoothVectorField (G := G) X ∧
        ASDConfiguration.SmoothVectorField (G := G) Y ∧
        (∀ p : P', dComp p (X' p) = X p) ∧
        (∀ p : P', dComp p (Y' p) = Y p) ∧
        dComp q (_root_.VectorField.mlieBracket (𝓡 4) X' Y' q) =
          _root_.VectorField.mlieBracket (𝓡 4) X Y ((id : P' → P) q) ∧
        X' q = v ∧ Y' q = w ∧ X q = D q v ∧ Y q = D q w := by
  intro Z P P' dComp D hD q v w
  obtain ⟨_, _, hTests, _⟩ :=
    OriginalASDTheOpenIdentityPreservesActualBracketsAndPositiveFrames.the_open_identity_preserves_actual_brackets_and_positive_frames
      G G' hAtlas
  obtain ⟨X', Y', hPair⟩ := hTests q v w
  let X : ASDConfiguration.VectorField (G := G) := fun p => dComp p (X' p)
  let Y : ASDConfiguration.VectorField (G := G) := fun p => dComp p (Y' p)
  obtain ⟨hX', hY', hX, hY, hx', hy', hx, hy, _, _, hBracket⟩ := hPair
  have hxD : X q = D q v := hx.trans (hD q v).symm
  have hyD : Y q = D q w := hy.trans (hD q w).symm
  exact ⟨X', Y', X, Y, hX', hY', hX, hY, fun _ => rfl, fun _ => rfl,
    hBracket q, hx', hy', hxD, hyD⟩

/-- The inverse identity derivative supplies the inverse of D. No inversion
of a coordinate Gram matrix is needed. In particular the orientation test
uses the entire four-tuple, before any positive frame is chosen. -/
private theorem actual_oriented_tangent_map
    {K : Representative} {d : ImmersedDisk K}
    (G G' : Completion.Geometry d)
    (g : ASDGeometry.Metric G) (g' : ASDGeometry.Metric G')
    (hAtlas : G'.ambientCharts.atlas = G.ambientCharts.atlas) :
    let Z := Model 4
    let P := ASDGeometry.Complement G
    let P' := ASDGeometry.Complement G'
    let dComp := fun q : P' =>
      @mfderiv ℝ _ Z _ _ Z _ (𝓡 4) P' (ASDGeometry.complementTopology G')
        (ASDGeometry.complementCharts G') Z _ _ Z _ (𝓡 4) P
        (ASDGeometry.complementTopology G) (ASDGeometry.complementCharts G) (id : P' → P) q
    (∀ (q : P') (v w : Z),
      @SmoothMetric.tensor 4 P' _ (ASDGeometry.complementCharts G') g' q v w =
      @SmoothMetric.tensor 4 P _ (ASDGeometry.complementCharts G) g q
        (dComp q v) (dComp q w)) →
    (∀ (q : P') (v : Fin 4 → Z),
      ASDGeometry.orientationForm G' q v =
        ASDGeometry.orientationForm G q (fun i => dComp q (v i))) →
    ∃ D : P' → Z ≃L[ℝ] Z,
      (∀ (q : P') (v : Z), D q v = dComp q v) ∧
      (∀ (q : P') (v : Fin 4 → Z),
        ASDGeometry.orientationForm G' q v =
          ASDGeometry.orientationForm G q (fun i => D q (v i))) ∧
      (∀ (q : P') (v w : Z),
        @SmoothMetric.tensor 4 P' _ (ASDGeometry.complementCharts G') g' q v w =
        @SmoothMetric.tensor 4 P _ (ASDGeometry.complementCharts G) g q (D q v) (D q w)) := by
  intro Z P P' dComp hMetric hOrientation
  obtain ⟨_, _, _, _, _, _, ⟨D, hD, _⟩, _⟩ :=
    OriginalASDTheOpenIdentityTransportsTheActualSmoothVectorFields.the_open_identity_transports_the_actual_smooth_vector_fields
      G G' hAtlas
  refine ⟨D, hD, ?_, ?_⟩
  · intro q v
    have hFrame : (fun i => D q (v i)) = fun i => dComp q (v i) :=
      funext fun i => hD q (v i)
    rw [hFrame]
    exact hOrientation q v
  · intro q v w
    rw [hD q v, hD q w]
    exact hMetric q v w

section Fiber

variable {V W : Type u} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedAddCommGroup W] [NormedSpace ℂ W]

/-- The second operator is left free for the complementary curvature slot. -/
private def paired_reading
    (L : V ≃ₗᵢ[ℂ] W) (T' : V →L[ℂ] V) (T : W →L[ℂ] W) : Prop :=
  (∀ z : V, L (T' z) = T (L z)) ∧
  (∀ z : W, L.symm (T z) = T' (L.symm z)) ∧
  ‖T'‖ = ‖T‖ ∧
  ∀ (S' : V →L[ℂ] V) (S : W →L[ℂ] W),
    (∀ z : V, L (S' z) = S (L z)) →
    LinearMap.trace ℂ V (T'.toLinearMap.comp S'.toLinearMap) =
      LinearMap.trace ℂ W (T.toLinearMap.comp S.toLinearMap)

/-- Substitute only in the four arguments of the two endomorphisms.
This keeps the field values in their own tangent spaces up to the point
where the two tests have already been evaluated. -/
private theorem reading_at_specified_vectors
    (L : V ≃ₗᵢ[ℂ] W)
    (T' : Model 4 → Model 4 → V →L[ℂ] V)
    (U : Model 4 → Model 4 → W →L[ℂ] W)
    {a b c d v w x y : Model 4}
    (ha : a = v) (hb : b = w) (hc : c = x) (hd : d = y)
    (h : paired_reading L (T' a b) (U c d)) :
    paired_reading L (T' v w) (U x y) := by
  rw [← ha, ← hb, ← hc, ← hd]
  exact h

/-- Apply the second test in the same fiber, with the same isometry.
The operator order here is the order in the curvature wedge. -/
private theorem readings_on_two_pairs
    (L : V ≃ₗᵢ[ℂ] W)
    (T' : Model 4 → Model 4 → V →L[ℂ] V)
    (T : Model 4 → Model 4 → W →L[ℂ] W)
    (h : ∀ v w, paired_reading L (T' v w) (T v w)) :
    (∀ (v w : Model 4) (z : V), L (T' v w z) = T v w (L z)) ∧
    (∀ (v w : Model 4) (z : W), L.symm (T v w z) = T' v w (L.symm z)) ∧
    (∀ v w : Model 4, ‖T' v w‖ = ‖T v w‖) ∧
    ∀ v w x y : Model 4,
      LinearMap.trace ℂ V ((T' v w).toLinearMap.comp (T' x y).toLinearMap) =
        LinearMap.trace ℂ W ((T v w).toLinearMap.comp (T x y).toLinearMap) := by
  refine ⟨fun v w => (h v w).1, fun v w => (h v w).2.1,
    fun v w => (h v w).2.2.1, ?_⟩
  intro v w x y
  exact (h v w).2.2.2 (T' x y) (T x y) (h x y).1

/-- Recover the actual casts in both directions. Inverting a fiber cast
does not identify the two Hermitian structures by definitional equality. -/
private theorem inverse_is_cast (hF : V = W) (L : V ≃ₗᵢ[ℂ] W)
    (hL : ∀ z, L z = cast hF z) (z : W) :
    L.symm z = cast hF.symm z := by
  apply L.injective
  rw [L.apply_symm_apply, hL]
  exact (eq_of_heq ((cast_heq hF _).trans (cast_heq hF.symm z))).symm

/-- Removing the auxiliary equivalences leaves a statement specifically
about the differential and the maps of fibers given in the setup. -/
private theorem literal_fiber_readings
    (hF : V = W) (L : V ≃ₗᵢ[ℂ] W)
    (hL : ∀ z, L z = cast hF z)
    (D : Model 4 ≃L[ℝ] Model 4) (dComp : Model 4 →L[ℝ] Model 4)
    (hD : ∀ v, D v = dComp v)
    (T' : Model 4 → Model 4 → V →L[ℂ] V)
    (U : Model 4 → Model 4 → W →L[ℂ] W)
    (h : ∀ v w, paired_reading L (T' v w) (U (D v) (D w))) :
    let T := fun v w => U (dComp v) (dComp w)
    (∀ (v w : Model 4) (z : V), L (T' v w z) = U (D v) (D w) (L z)) ∧
    (∀ (v w : Model 4) (z : V), cast hF (T' v w z) = T v w (cast hF z)) ∧
    (∀ (v w : Model 4) (z : W), cast hF.symm (T v w z) = T' v w (cast hF.symm z)) ∧
    (∀ v w : Model 4, ‖T' v w‖ = ‖T v w‖) ∧
    ∀ v w x y : Model 4,
      LinearMap.trace ℂ V ((T' v w).toLinearMap.comp (T' x y).toLinearMap) =
        LinearMap.trace ℂ W ((T v w).toLinearMap.comp (T x y).toLinearMap) := by
  intro T
  have hActual (v w : Model 4) : paired_reading L (T' v w) (T v w) := by
    have hPair := h v w
    rw [hD v, hD w] at hPair
    exact hPair
  obtain ⟨hForward, hReverse, hNorm, hTrace⟩ :=
    readings_on_two_pairs L T' T hActual
  refine ⟨fun v w => (h v w).1, ?_, ?_, hNorm, hTrace⟩
  · intro v w z
    calc
      cast hF (T' v w z) = L (T' v w z) := (hL _).symm
      _ = T v w (L z) := hForward v w z
      _ = T v w (cast hF z) := congrArg (T v w) (hL z)
  · intro v w z
    have hBack := inverse_is_cast hF L hL
    calc
      cast hF.symm (T v w z) = L.symm (T v w z) := (hBack _).symm
      _ = T' v w (L.symm z) := hReverse v w z
      _ = T' v w (cast hF.symm z) := congrArg (T' v w) (hBack z)

end Fiber

/-- Choose both identifications before quantifying over the curvature
representatives. The tangent identification is the actual open derivative
and the fiber identification acts by the original ambient cast. -/
theorem the_identity_intertwines_every_actual_reference_curvature :
  ∀ (K : Representative) (d : ImmersedDisk K) (G G' : Completion.Geometry d)
      (g : ASDGeometry.Metric G) (g' : ASDGeometry.Metric G')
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
      let dComp := fun q : P' =>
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
          HEq (evalComp E' Aref' s' q z) (evalComp E Aref s q (dComp q z))) →
        (∀ (q : P') (v w : Z),
          @SmoothMetric.tensor 4 P' _ (ASDGeometry.complementCharts G') g' q v w =
          @SmoothMetric.tensor 4 P _ (ASDGeometry.complementCharts G) g q
            (dComp q v) (dComp q w)) →
        (∀ (q : P') (v : Fin 4 → Z),
          ASDGeometry.orientationForm G' q v =
            ASDGeometry.orientationForm G q (fun i => dComp q (v i))) →
        ∃ (D : P' → Z ≃L[ℝ] Z) (L : ∀ q : P', E'.Fiber q ≃ₗᵢ[ℂ] E.Fiber q),
          (∀ (q : P') (v : Z), D q v = dComp q v) ∧
          (∀ (q : P') (z : E'.Fiber q), L q z = cast (congrFun hF q.val) z) ∧
          ∀ q : P',
            (∀ v : Fin 4 → Z,
              ASDGeometry.orientationForm G' q v =
                ASDGeometry.orientationForm G q (fun i => D q (v i))) ∧
            (∀ v w : Z,
              @SmoothMetric.tensor 4 P' _ (ASDGeometry.complementCharts G') g' q v w =
              @SmoothMetric.tensor 4 P _ (ASDGeometry.complementCharts G) g q (D q v) (D q w)) ∧
            ∀ (F : ASDClosedGraph.TwoForm E) (F' : ASDClosedGraph.TwoForm E'),
              ASDClosedGraph.CurvatureRepresents E Aref.val.val F →
              ASDClosedGraph.CurvatureRepresents E' Aref'.val.val F' →
              let T' := fun v w : Z => ASDAdjoint.AdjointFiber.toEnd _ (F' q ![v,w])
              let U := fun x y : Z => ASDAdjoint.AdjointFiber.toEnd _ (F q ![x,y])
              let T := fun v w : Z => U (dComp q v) (dComp q w)
              (∀ (v w : Z) (z : E'.Fiber q),
                L q (T' v w z) = U (D q v) (D q w) (L q z)) ∧
              (∀ (v w : Z) (z : E'.Fiber q),
                cast (congrFun hF q.val) (T' v w z) = T v w (cast (congrFun hF q.val) z)) ∧
              (∀ (v w : Z) (z : E.Fiber q),
                cast (congrFun hF.symm q.val) (T v w z) =
                  T' v w (cast (congrFun hF.symm q.val) z)) ∧
              (∀ v w : Z, ‖T' v w‖ = ‖T v w‖) ∧
              ∀ v w x y : Z,
                LinearMap.trace ℂ (E'.Fiber q)
                  ((T' v w).toLinearMap.comp (T' x y).toLinearMap) =
                LinearMap.trace ℂ (E.Fiber q)
                  ((T v w).toLinearMap.comp (T x y).toLinearMap) := by
  intro K d G G' g g' E E' Aref Aref' M A B outer inner oldBundle newBundle
    evalComp Z P P' dComp hF hAtlas hNorm hHermitian hReal hTower hTotal hFB
    hComplexVector hRealVector hReference hMetric hOrientation
  obtain ⟨D, hD, ho, hg⟩ :=
    actual_oriented_tangent_map G G' g g' hAtlas hMetric hOrientation
  obtain ⟨L, hL, hAction⟩ :=
    OriginalASDSameOpenReferenceIntertwinesItsActualNativeCurvature.the_same_open_reference_intertwines_its_actual_native_curvature
      K d G G' E E' Aref Aref' hF hAtlas hNorm hHermitian hReal hTower hTotal hFB
      hComplexVector hRealVector hReference
  refine ⟨D, L, hD, hL, ?_⟩
  intro q
  refine ⟨ho q, hg q, ?_⟩
  intro F F' hRep hRep' T' U T
  refine literal_fiber_readings (V := E'.Fiber q) (W := E.Fiber q)
    (congrFun hF q.val) (L q) (hL q)
    (D q) (dComp q) (hD q) T' U ?_
  intro v w
  obtain ⟨X', Y', X, Y, hX', hY', hX, hY, hDX, hDY, hBracket, hx', hy', hx, hy⟩ :=
    smooth_pair_for_the_identity G G' hAtlas D hD q v w
  have hCartan := hAction q X' Y' X Y hDX hDY hBracket
  have hRead := hCartan.2 F' F hRep' hRep hX' hY' hX hY
  have hPair : paired_reading (L q)
      (T' (X' q) (Y' q)) (U (X q) (Y q)) :=
    ⟨hRead.1, hRead.2.1, hRead.2.2.2.1, hRead.2.2.2.2⟩
  exact reading_at_specified_vectors (L q) T' U hx' hy' hx hy hPair

private theorem checkedExpected :
  ∀ (K : Representative) (d : ImmersedDisk K) (G G' : Completion.Geometry d)
      (g : ASDGeometry.Metric G) (g' : ASDGeometry.Metric G')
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
      let dComp := fun q : P' =>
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
          HEq (evalComp E' Aref' s' q z) (evalComp E Aref s q (dComp q z))) →
        (∀ (q : P') (v w : Z),
          @SmoothMetric.tensor 4 P' _ (ASDGeometry.complementCharts G') g' q v w =
          @SmoothMetric.tensor 4 P _ (ASDGeometry.complementCharts G) g q
            (dComp q v) (dComp q w)) →
        (∀ (q : P') (v : Fin 4 → Z),
          ASDGeometry.orientationForm G' q v =
            ASDGeometry.orientationForm G q (fun i => dComp q (v i))) →
        ∃ (D : P' → Z ≃L[ℝ] Z) (L : ∀ q : P', E'.Fiber q ≃ₗᵢ[ℂ] E.Fiber q),
          (∀ (q : P') (v : Z), D q v = dComp q v) ∧
          (∀ (q : P') (z : E'.Fiber q), L q z = cast (congrFun hF q.val) z) ∧
          ∀ q : P',
            (∀ v : Fin 4 → Z,
              ASDGeometry.orientationForm G' q v =
                ASDGeometry.orientationForm G q (fun i => D q (v i))) ∧
            (∀ v w : Z,
              @SmoothMetric.tensor 4 P' _ (ASDGeometry.complementCharts G') g' q v w =
              @SmoothMetric.tensor 4 P _ (ASDGeometry.complementCharts G) g q (D q v) (D q w)) ∧
            ∀ (F : ASDClosedGraph.TwoForm E) (F' : ASDClosedGraph.TwoForm E'),
              ASDClosedGraph.CurvatureRepresents E Aref.val.val F →
              ASDClosedGraph.CurvatureRepresents E' Aref'.val.val F' →
              let T' := fun v w : Z => ASDAdjoint.AdjointFiber.toEnd _ (F' q ![v,w])
              let U := fun x y : Z => ASDAdjoint.AdjointFiber.toEnd _ (F q ![x,y])
              let T := fun v w : Z => U (dComp q v) (dComp q w)
              (∀ (v w : Z) (z : E'.Fiber q),
                L q (T' v w z) = U (D q v) (D q w) (L q z)) ∧
              (∀ (v w : Z) (z : E'.Fiber q),
                cast (congrFun hF q.val) (T' v w z) = T v w (cast (congrFun hF q.val) z)) ∧
              (∀ (v w : Z) (z : E.Fiber q),
                cast (congrFun hF.symm q.val) (T v w z) =
                  T' v w (cast (congrFun hF.symm q.val) z)) ∧
              (∀ v w : Z, ‖T' v w‖ = ‖T v w‖) ∧
              ∀ v w x y : Z,
                LinearMap.trace ℂ (E'.Fiber q)
                  ((T' v w).toLinearMap.comp (T' x y).toLinearMap) =
                LinearMap.trace ℂ (E.Fiber q)
                  ((T v w).toLinearMap.comp (T x y).toLinearMap) := the_identity_intertwines_every_actual_reference_curvature.{u}

end KnotHolonomy.ProofExecution20261113.OriginalASDTheIdentityIntertwinesEveryActualReferenceCurvature
