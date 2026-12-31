import KnotHolonomy.ProofExecution20261113.OriginalASDTheOpenIdentityTransportsTheActualSmoothVectorFields
import KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalCurvatureHasItsActualKappaAndEnergy
import Mathlib.Geometry.Manifold.VectorField.LieBracket

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 159000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Bundle Function Manifold Filter Set
open scoped _root_.Topology Manifold ContDiff
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.FullContracts20261013.ASDSectors
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113

namespace KnotHolonomy.ProofExecution20261113.OriginalASDTheOpenIdentityPreservesActualBracketsAndPositiveFrames

section Brackets

variable {U V : Type} [TopologicalSpace U] [TopologicalSpace V]
  [ChartedSpace (Model 4) U] [ChartedSpace (Model 4) V]
  [IsManifold (𝓡 4) ∞ U] [IsManifold (𝓡 4) ∞ V]

/-- Compute the pullback of the bracket using the same fiber map as the
one used for both vector fields. In this lemma the bases are unrelated. -/
private theorem bracket_with_actual_inverse
    (f : U → V)
    (L : ∀ p : U, TangentSpace (𝓡 4) (f p) →L[ℝ] TangentSpace (𝓡 4) p)
    (hf : ContMDiff (𝓡 4) (𝓡 4) ∞ f)
    (hL : ∀ p, (mfderiv (𝓡 4) (𝓡 4) f p).inverse = L p)
    (X Y : ∀ x : V, TangentSpace (𝓡 4) x)
    (hX : ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,Model 4)) ∞
      (fun x => (⟨x,X x⟩ : TotalSpace (Model 4) (TangentSpace (𝓡 4)))))
    (hY : ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,Model 4)) ∞
      (fun x => (⟨x,Y x⟩ : TotalSpace (Model 4) (TangentSpace (𝓡 4)))))
    (q : U) :
    L q (_root_.VectorField.mlieBracket (𝓡 4) X Y (f q)) =
      _root_.VectorField.mlieBracket (𝓡 4)
        (fun p => L p (X (f p))) (fun p => L p (Y (f p))) q := by
  let _ : IsManifold (𝓡 4) (minSmoothness ℝ 2) U :=
    IsManifold.of_le (n := (∞ : ℕ∞ω)) (by simp)
  let _ : IsManifold (𝓡 4) (minSmoothness ℝ 2) V :=
    IsManifold.of_le (n := (∞ : ℕ∞ω)) (by simp)
  have hPull (T : ∀ x : V, TangentSpace (𝓡 4) x) :
      _root_.VectorField.mpullback (𝓡 4) (𝓡 4) f T =
        fun p => L p (T (f p)) := by
    funext p
    change (mfderiv (𝓡 4) (𝓡 4) f p).inverse (T (f p)) = _
    rw [hL]
  have h := _root_.VectorField.mpullback_mlieBracket
    (I := 𝓡 4) (I' := 𝓡 4) (f := f) (V := X) (W := Y) (x₀ := q)
    ((hX (f q)).mdifferentiableAt (by simp))
    ((hY (f q)).mdifferentiableAt (by simp))
    (hf q) (by simp)
  rw [hPull, hPull, hPull] at h
  exact h

end Brackets

open private smooth_extend_germ from
  KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalCurvatureHasItsActualKappaAndEnergy

/-- The chosen field agrees with the trivialization extension near the point.
This provides the smooth tests on the actual base, including their germ. -/
private theorem smooth_tangent_test
    {K : Representative} {d : ImmersedDisk K}
    (G : Completion.Geometry d) (q : ASDGeometry.Complement G)
    (v : TangentSpace (𝓡 4) q) :
    ∃ X : ASDConfiguration.VectorField (G := G),
      ASDConfiguration.SmoothVectorField (G := G) X ∧
      X q = v ∧
      (∀ᶠ p in 𝓝 q, X p = FiberBundle.extend (Model 4) v p) := by
  obtain ⟨X, hX, hGerm⟩ :=
    smooth_extend_germ (V := Model 4) (E := TangentSpace (𝓡 4)) q v
  refine ⟨X, hX, ?_, hGerm⟩
  have hAt : X q = FiberBundle.extend (Model 4) v q := hGerm.self_of_nhds
  simpa only [FiberBundle.extend_apply_self] using hAt

section Frames

/-- Tensor and orientation are compared separately, so the construction also
gives the converse for any specified array of four vectors. -/
private theorem compare_positive_frames
    (g g' : Model 4 → Model 4 → ℝ)
    (Orient Orient' : (Fin 4 → Model 4) → ℝ)
    (D : Model 4 →L[ℝ] Model 4)
    (hg : ∀ u v, g' u v = g (D u) (D v))
    (hOrient : ∀ v, Orient' v = Orient (fun i => D (v i)))
    (v : Fin 4 → Model 4) :
    ((∀ i j, g' (v i) (v j) = if i = j then 1 else 0) ∧
      0 < Orient' v) ↔
    ((∀ i j, g (D (v i)) (D (v j)) = if i = j then 1 else 0) ∧
      0 < Orient (fun i => D (v i))) := by
  constructor
  · rintro ⟨hGram, hPos⟩
    constructor
    · intro i j
      exact (hg (v i) (v j)).symm.trans (hGram i j)
    · rw [← hOrient v]
      exact hPos
  · rintro ⟨hGram, hPos⟩
    constructor
    · intro i j
      exact (hg (v i) (v j)).trans (hGram i j)
    · rw [hOrient v]
      exact hPos

/-- A single change of basis for all fibers preserves both the frame entries
and the inverse coordinates. -/
private theorem transport_frame_equivalences
    {P : Type}
    (D R : P → Model 4 →L[ℝ] Model 4)
    (e : P → Model 4 ≃L[ℝ] Model 4)
    (he : ∀ q v, e q v = D q v)
    (he' : ∀ q v, (e q).symm v = R q v)
    (a : P → Model 4 ≃L[ℝ] Model 4) :
    ∃ b : P → Model 4 ≃L[ℝ] Model 4,
      (∀ q v, b q v = D q (a q v)) ∧
      (∀ q v, (b q).symm v = (a q).symm (R q v)) := by
  refine ⟨fun q => (a q).trans (e q), ?_, ?_⟩
  · intro q v
    exact he q (a q v)
  · intro q v
    exact congrArg (fun w => (a q).symm w) (he' q v)

end Frames

/-- Transport arbitrary smooth tests and their Cartan bracket. Supply tests at
any two prescribed tangent vectors and transport positively oriented orthonormal
frames under the metric and orientation equalities of the measured completion. -/
theorem the_open_identity_preserves_actual_brackets_and_positive_frames :
  ∀ {K : Representative} {d : ImmersedDisk K}
    (G G' : Completion.Geometry d),
    G'.ambientCharts.atlas = G.ambientCharts.atlas →
    let Z := Model 4
    let P := ASDGeometry.Complement G
    let P' := ASDGeometry.Complement G'
    let D := fun q : P' =>
      @mfderiv ℝ _ Z _ _ Z _ (𝓡 4) P' (ASDGeometry.complementTopology G')
        (ASDGeometry.complementCharts G') Z _ _ Z _ (𝓡 4) P
        (ASDGeometry.complementTopology G) (ASDGeometry.complementCharts G) (id : P' → P) q
    let R := fun q : P =>
      @mfderiv ℝ _ Z _ _ Z _ (𝓡 4) P (ASDGeometry.complementTopology G)
        (ASDGeometry.complementCharts G) Z _ _ Z _ (𝓡 4) P'
        (ASDGeometry.complementTopology G') (ASDGeometry.complementCharts G') (id : P → P') q
    (∀ X' Y' : ASDConfiguration.VectorField (G := G'),
      ASDConfiguration.SmoothVectorField (G := G') X' →
      ASDConfiguration.SmoothVectorField (G := G') Y' →
      let X : ASDConfiguration.VectorField (G := G) := fun p => D p (X' p)
      let Y : ASDConfiguration.VectorField (G := G) := fun p => D p (Y' p)
      ASDConfiguration.SmoothVectorField (G := G) X ∧
      ASDConfiguration.SmoothVectorField (G := G) Y ∧
      ∀ q : P',
        D q (_root_.VectorField.mlieBracket (𝓡 4) X' Y' q) =
          _root_.VectorField.mlieBracket (𝓡 4) X Y ((id : P' → P) q)) ∧
    (∀ X Y : ASDConfiguration.VectorField (G := G),
      ASDConfiguration.SmoothVectorField (G := G) X →
      ASDConfiguration.SmoothVectorField (G := G) Y →
      let X' : ASDConfiguration.VectorField (G := G') := fun p => R p (X p)
      let Y' : ASDConfiguration.VectorField (G := G') := fun p => R p (Y p)
      ASDConfiguration.SmoothVectorField (G := G') X' ∧
      ASDConfiguration.SmoothVectorField (G := G') Y' ∧
      ∀ q : P,
        R q (_root_.VectorField.mlieBracket (𝓡 4) X Y q) =
          _root_.VectorField.mlieBracket (𝓡 4) X' Y' ((id : P → P') q)) ∧
    (∀ (q : P') (v w : TangentSpace (𝓡 4) q),
      ∃ X' Y' : ASDConfiguration.VectorField (G := G'),
        let X : ASDConfiguration.VectorField (G := G) := fun p => D p (X' p)
        let Y : ASDConfiguration.VectorField (G := G) := fun p => D p (Y' p)
        ASDConfiguration.SmoothVectorField (G := G') X' ∧
        ASDConfiguration.SmoothVectorField (G := G') Y' ∧
        ASDConfiguration.SmoothVectorField (G := G) X ∧
        ASDConfiguration.SmoothVectorField (G := G) Y ∧
        X' q = v ∧ Y' q = w ∧
        X q = D q v ∧ Y q = D q w ∧
        (∀ᶠ p in 𝓝 q, X' p = FiberBundle.extend (Model 4) v p) ∧
        (∀ᶠ p in 𝓝 q, Y' p = FiberBundle.extend (Model 4) w p) ∧
        (∀ p : P',
          D p (_root_.VectorField.mlieBracket (𝓡 4) X' Y' p) =
            _root_.VectorField.mlieBracket (𝓡 4) X Y ((id : P' → P) p))) ∧
    (∀ (q : P') (v : Fin 4 → TangentSpace (𝓡 4) q),
      ∃ T' : Fin 4 → ASDConfiguration.VectorField (G := G'),
        let T : Fin 4 → ASDConfiguration.VectorField (G := G) :=
          fun i p => D p (T' i p)
        (∀ i, ASDConfiguration.SmoothVectorField (G := G') (T' i)) ∧
        (∀ i, ASDConfiguration.SmoothVectorField (G := G) (T i)) ∧
        (∀ i, T' i q = v i) ∧
        (∀ i, T i q = D q (v i)) ∧
        (∀ i j, ∀ p : P',
          D p (_root_.VectorField.mlieBracket (𝓡 4) (T' i) (T' j) p) =
            _root_.VectorField.mlieBracket (𝓡 4) (T i) (T j) ((id : P' → P) p)) ∧
        (∀ l : Fin 6,
          D q (_root_.VectorField.mlieBracket (𝓡 4)
            (T' (ASDGeometry.pairFirst l)) (T' (ASDGeometry.pairSecond l)) q) =
          _root_.VectorField.mlieBracket (𝓡 4)
            (T (ASDGeometry.pairFirst l)) (T (ASDGeometry.pairSecond l))
            ((id : P' → P) q))) ∧
    (∀ (g : ASDGeometry.Metric G) (g' : ASDGeometry.Metric G'),
      (∀ (q : P') (v w : Z),
        @SmoothMetric.tensor 4 P' _ (ASDGeometry.complementCharts G') g' q v w =
        @SmoothMetric.tensor 4 P _ (ASDGeometry.complementCharts G) g q
          (D q v) (D q w)) →
      (∀ (q : P') (v : Fin 4 → Z),
        ASDGeometry.orientationForm G' q v =
          ASDGeometry.orientationForm G q (fun i => D q (v i))) →
      (∀ (q : P') (v : Fin 4 → Z),
        ((∀ i j, g'.tensor q (v i) (v j) = if i = j then 1 else 0) ∧
          0 < ASDGeometry.orientationForm G' q v) ↔
        ((∀ i j, g.tensor ((id : P' → P) q) (D q (v i)) (D q (v j)) =
          if i = j then 1 else 0) ∧
          0 < ASDGeometry.orientationForm G q (fun i => D q (v i)))) ∧
      (∀ (a : ∀ q : P', Z ≃L[ℝ] TangentSpace (𝓡 4) q),
        let axis := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ)
        (∀ q : P', ∀ i j : Fin 4,
          g'.tensor q (a q (axis i)) (a q (axis j)) = if i = j then 1 else 0) →
        (∀ q : P', 0 < ASDGeometry.orientationForm G' q (fun i => a q (axis i))) →
        ∃ b : ∀ q : P, Z ≃L[ℝ] TangentSpace (𝓡 4) q,
          (∀ (q : P') (v : Z), b q v = D q (a q v)) ∧
          (∀ (q : P) (v : Z), (b q).symm v = (a q).symm (R q v)) ∧
          (∀ q : P, ∀ i j : Fin 4,
            g.tensor q (b q (axis i)) (b q (axis j)) = if i = j then 1 else 0) ∧
          (∀ q : P, 0 < ASDGeometry.orientationForm G q (fun i => b q (axis i))))) := by
  intro K d G G' hAtlas Z P P' D R
  obtain ⟨hAB, hBA, _hRD, _hDR, hInvR, hInvD, ⟨e, he, he'⟩,
      _hChartD, _hChartR, _hIncl, hForward, hReverse, _hRest⟩ :=
    OriginalASDTheOpenIdentityTransportsTheActualSmoothVectorFields.the_open_identity_transports_the_actual_smooth_vector_fields
      G G' hAtlas
  have hBracketD (X' Y' : ASDConfiguration.VectorField (G := G'))
      (hX' : ASDConfiguration.SmoothVectorField (G := G') X')
      (hY' : ASDConfiguration.SmoothVectorField (G := G') Y')
      (q : P') :
      D q (_root_.VectorField.mlieBracket (𝓡 4) X' Y' q) =
        _root_.VectorField.mlieBracket (𝓡 4)
          (fun p : P => D p (X' p)) (fun p : P => D p (Y' p))
          ((id : P' → P) q) :=
    bracket_with_actual_inverse (U := P) (V := P')
      (id : P → P') D hAB hInvR X' Y' hX' hY' q
  have hBracketR (X Y : ASDConfiguration.VectorField (G := G))
      (hX : ASDConfiguration.SmoothVectorField (G := G) X)
      (hY : ASDConfiguration.SmoothVectorField (G := G) Y)
      (q : P) :
      R q (_root_.VectorField.mlieBracket (𝓡 4) X Y q) =
        _root_.VectorField.mlieBracket (𝓡 4)
          (fun p : P' => R p (X p)) (fun p : P' => R p (Y p))
          ((id : P → P') q) :=
    bracket_with_actual_inverse (U := P') (V := P)
      (id : P' → P) R hBA hInvD X Y hX hY q
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro X' Y' hX' hY' X Y
    exact ⟨(hForward X' hX').1, (hForward Y' hY').1, hBracketD X' Y' hX' hY'⟩
  · intro X Y hX hY X' Y'
    exact ⟨(hReverse X hX).1, (hReverse Y hY).1, hBracketR X Y hX hY⟩
  · intro q v w
    obtain ⟨X', hX', hXv, hGermX⟩ := smooth_tangent_test G' q v
    obtain ⟨Y', hY', hYw, hGermY⟩ := smooth_tangent_test G' q w
    refine ⟨X', Y', ?_⟩
    intro X Y
    exact ⟨hX', hY', (hForward X' hX').1, (hForward Y' hY').1, hXv, hYw,
      congrArg (D q) hXv, congrArg (D q) hYw, hGermX, hGermY,
      hBracketD X' Y' hX' hY'⟩
  · intro q v
    have hTests (i : Fin 4) := smooth_tangent_test G' q (v i)
    let T' := fun i => (hTests i).choose
    have hSmooth (i : Fin 4) : ASDConfiguration.SmoothVectorField (G := G') (T' i) :=
      (hTests i).choose_spec.1
    have hValue (i : Fin 4) : T' i q = v i :=
      (hTests i).choose_spec.2.1
    refine ⟨T', ?_⟩
    intro T
    have hSmoothT (i : Fin 4) : ASDConfiguration.SmoothVectorField (G := G) (T i) :=
      (hForward (T' i) (hSmooth i)).1
    have hValueT (i : Fin 4) : T i q = D q (v i) :=
      congrArg (D q) (hValue i)
    have hAll (i j : Fin 4) :=
      hBracketD (T' i) (T' j) (hSmooth i) (hSmooth j)
    refine ⟨hSmooth, hSmoothT, hValue, hValueT, hAll, ?_⟩
    intro l
    exact hAll (ASDGeometry.pairFirst l) (ASDGeometry.pairSecond l) q
  · intro g g' hMetric hOrientation
    have hFrame (q : P') (v : Fin 4 → Z) :=
      compare_positive_frames
        (fun u w => g.tensor ((id : P' → P) q) u w)
        (fun u w => g'.tensor q u w)
        (fun t => ASDGeometry.orientationForm G q t)
        (fun t => ASDGeometry.orientationForm G' q t)
        (D q) (hMetric q) (hOrientation q) v
    refine ⟨hFrame, ?_⟩
    intro a axis hGram hPos
    obtain ⟨b, hb, hb'⟩ := transport_frame_equivalences (P := P') D R e he he' a
    refine ⟨b, hb, hb', ?_, ?_⟩
    · intro q i j
      have h := (hFrame q (fun k => a q (axis k))).mp ⟨hGram q, hPos q⟩
      have hEq := congrArg₂ (fun x y : Z => g.tensor q x y)
        (hb q (axis i)) (hb q (axis j))
      exact hEq.trans (h.1 i j)
    · intro q
      have h := (hFrame q (fun k => a q (axis k))).mp ⟨hGram q, hPos q⟩
      have hv : (fun i : Fin 4 => b q (axis i)) = fun i => D q (a q (axis i)) :=
        funext fun i => hb q (axis i)
      have hEq := congrArg (fun t : Fin 4 → Z => ASDGeometry.orientationForm G q t) hv
      exact lt_of_lt_of_eq h.2 hEq.symm

private theorem checkedExpected :
  ∀ {K : Representative} {d : ImmersedDisk K}
    (G G' : Completion.Geometry d),
    G'.ambientCharts.atlas = G.ambientCharts.atlas →
    let Z := Model 4
    let P := ASDGeometry.Complement G
    let P' := ASDGeometry.Complement G'
    let D := fun q : P' =>
      @mfderiv ℝ _ Z _ _ Z _ (𝓡 4) P' (ASDGeometry.complementTopology G')
        (ASDGeometry.complementCharts G') Z _ _ Z _ (𝓡 4) P
        (ASDGeometry.complementTopology G) (ASDGeometry.complementCharts G) (id : P' → P) q
    let R := fun q : P =>
      @mfderiv ℝ _ Z _ _ Z _ (𝓡 4) P (ASDGeometry.complementTopology G)
        (ASDGeometry.complementCharts G) Z _ _ Z _ (𝓡 4) P'
        (ASDGeometry.complementTopology G') (ASDGeometry.complementCharts G') (id : P → P') q
    (∀ X' Y' : ASDConfiguration.VectorField (G := G'),
      ASDConfiguration.SmoothVectorField (G := G') X' →
      ASDConfiguration.SmoothVectorField (G := G') Y' →
      let X : ASDConfiguration.VectorField (G := G) := fun p => D p (X' p)
      let Y : ASDConfiguration.VectorField (G := G) := fun p => D p (Y' p)
      ASDConfiguration.SmoothVectorField (G := G) X ∧
      ASDConfiguration.SmoothVectorField (G := G) Y ∧
      ∀ q : P',
        D q (_root_.VectorField.mlieBracket (𝓡 4) X' Y' q) =
          _root_.VectorField.mlieBracket (𝓡 4) X Y ((id : P' → P) q)) ∧
    (∀ X Y : ASDConfiguration.VectorField (G := G),
      ASDConfiguration.SmoothVectorField (G := G) X →
      ASDConfiguration.SmoothVectorField (G := G) Y →
      let X' : ASDConfiguration.VectorField (G := G') := fun p => R p (X p)
      let Y' : ASDConfiguration.VectorField (G := G') := fun p => R p (Y p)
      ASDConfiguration.SmoothVectorField (G := G') X' ∧
      ASDConfiguration.SmoothVectorField (G := G') Y' ∧
      ∀ q : P,
        R q (_root_.VectorField.mlieBracket (𝓡 4) X Y q) =
          _root_.VectorField.mlieBracket (𝓡 4) X' Y' ((id : P → P') q)) ∧
    (∀ (q : P') (v w : TangentSpace (𝓡 4) q),
      ∃ X' Y' : ASDConfiguration.VectorField (G := G'),
        let X : ASDConfiguration.VectorField (G := G) := fun p => D p (X' p)
        let Y : ASDConfiguration.VectorField (G := G) := fun p => D p (Y' p)
        ASDConfiguration.SmoothVectorField (G := G') X' ∧
        ASDConfiguration.SmoothVectorField (G := G') Y' ∧
        ASDConfiguration.SmoothVectorField (G := G) X ∧
        ASDConfiguration.SmoothVectorField (G := G) Y ∧
        X' q = v ∧ Y' q = w ∧
        X q = D q v ∧ Y q = D q w ∧
        (∀ᶠ p in 𝓝 q, X' p = FiberBundle.extend (Model 4) v p) ∧
        (∀ᶠ p in 𝓝 q, Y' p = FiberBundle.extend (Model 4) w p) ∧
        (∀ p : P',
          D p (_root_.VectorField.mlieBracket (𝓡 4) X' Y' p) =
            _root_.VectorField.mlieBracket (𝓡 4) X Y ((id : P' → P) p))) ∧
    (∀ (q : P') (v : Fin 4 → TangentSpace (𝓡 4) q),
      ∃ T' : Fin 4 → ASDConfiguration.VectorField (G := G'),
        let T : Fin 4 → ASDConfiguration.VectorField (G := G) :=
          fun i p => D p (T' i p)
        (∀ i, ASDConfiguration.SmoothVectorField (G := G') (T' i)) ∧
        (∀ i, ASDConfiguration.SmoothVectorField (G := G) (T i)) ∧
        (∀ i, T' i q = v i) ∧
        (∀ i, T i q = D q (v i)) ∧
        (∀ i j, ∀ p : P',
          D p (_root_.VectorField.mlieBracket (𝓡 4) (T' i) (T' j) p) =
            _root_.VectorField.mlieBracket (𝓡 4) (T i) (T j) ((id : P' → P) p)) ∧
        (∀ l : Fin 6,
          D q (_root_.VectorField.mlieBracket (𝓡 4)
            (T' (ASDGeometry.pairFirst l)) (T' (ASDGeometry.pairSecond l)) q) =
          _root_.VectorField.mlieBracket (𝓡 4)
            (T (ASDGeometry.pairFirst l)) (T (ASDGeometry.pairSecond l))
            ((id : P' → P) q))) ∧
    (∀ (g : ASDGeometry.Metric G) (g' : ASDGeometry.Metric G'),
      (∀ (q : P') (v w : Z),
        @SmoothMetric.tensor 4 P' _ (ASDGeometry.complementCharts G') g' q v w =
        @SmoothMetric.tensor 4 P _ (ASDGeometry.complementCharts G) g q
          (D q v) (D q w)) →
      (∀ (q : P') (v : Fin 4 → Z),
        ASDGeometry.orientationForm G' q v =
          ASDGeometry.orientationForm G q (fun i => D q (v i))) →
      (∀ (q : P') (v : Fin 4 → Z),
        ((∀ i j, g'.tensor q (v i) (v j) = if i = j then 1 else 0) ∧
          0 < ASDGeometry.orientationForm G' q v) ↔
        ((∀ i j, g.tensor ((id : P' → P) q) (D q (v i)) (D q (v j)) =
          if i = j then 1 else 0) ∧
          0 < ASDGeometry.orientationForm G q (fun i => D q (v i)))) ∧
      (∀ (a : ∀ q : P', Z ≃L[ℝ] TangentSpace (𝓡 4) q),
        let axis := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ)
        (∀ q : P', ∀ i j : Fin 4,
          g'.tensor q (a q (axis i)) (a q (axis j)) = if i = j then 1 else 0) →
        (∀ q : P', 0 < ASDGeometry.orientationForm G' q (fun i => a q (axis i))) →
        ∃ b : ∀ q : P, Z ≃L[ℝ] TangentSpace (𝓡 4) q,
          (∀ (q : P') (v : Z), b q v = D q (a q v)) ∧
          (∀ (q : P) (v : Z), (b q).symm v = (a q).symm (R q v)) ∧
          (∀ q : P, ∀ i j : Fin 4,
            g.tensor q (b q (axis i)) (b q (axis j)) = if i = j then 1 else 0) ∧
          (∀ q : P, 0 < ASDGeometry.orientationForm G q (fun i => b q (axis i))))) := the_open_identity_preserves_actual_brackets_and_positive_frames

end KnotHolonomy.ProofExecution20261113.OriginalASDTheOpenIdentityPreservesActualBracketsAndPositiveFrames
