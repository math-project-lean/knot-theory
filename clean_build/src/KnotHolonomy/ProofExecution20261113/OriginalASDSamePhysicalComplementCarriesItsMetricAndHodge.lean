import KnotHolonomy.ProofExecution20261113.OriginalASDTheSameOpenComplementHasItsLiteralIdentityDiffeomorphism
import KnotHolonomy.ProofExecution20261113.OriginalASDSameComplementHasItsActualPulledBackMetric
import KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalHodgePreservesItsNativeSmoothTwoForms

noncomputable section
open Bundle Manifold
open scoped Manifold ContDiff
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
set_option autoImplicit false

namespace KnotHolonomy.ProofExecution20261113.OriginalASDSamePhysicalComplementCarriesItsMetricAndHodge
universe u

open scoped BigOperators
open private axis coordinate_sum bilinear_slots hodge_in_physical_axes
  physical_volume_coefficient_in_actual_axes native_ambient_inclusion_orientation_ne_zero from
  KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalHodgePreservesItsNativeSmoothTwoForms
open private alternating_pair_expansion from
  KnotHolonomy.ProofExecution20261113.FourCoordinatePhysicalHodgeCoefficients

set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

private theorem two_forms_eq_on_frame
    {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (e : Model 4 ≃L[ℝ] Model 4) (T Q : ContinuousAlternatingMap ℝ (Model 4) F (Fin 2))
    (h : ∀ l : Fin 6,
      T ![e (axis (ASDGeometry.pairFirst l)), e (axis (ASDGeometry.pairSecond l))] =
      Q ![e (axis (ASDGeometry.pairFirst l)), e (axis (ASDGeometry.pairSecond l))]) :
    T = Q := by
  let v := fun i : Fin 4 => e (axis i)
  have hAll (i j : Fin 4) : T ![v i, v j] = Q ![v i, v j] := by
    rw [alternating_pair_expansion T v i j, alternating_pair_expansion Q v i j]
    simp only [v, h]
  have hSum (w : Model 4) : (∑ i, (e.symm w).ofLp i • v i) = w := by
    simpa only [v, map_sum, map_smul, e.apply_symm_apply] using
      congrArg e (coordinate_sum (e.symm w))
  apply ContinuousAlternatingMap.ext
  intro x
  let a := (e.symm (x 0)).ofLp
  let b := (e.symm (x 1)).ofLp
  have hx : x = ![∑ i, a i • v i, ∑ j, b j • v j] := by
    funext i
    fin_cases i
    · exact (hSum (x 0)).symm
    · exact (hSum (x 1)).symm
  rw [hx]
  calc
    _ = ∑ i : Fin 4, ∑ j : Fin 4, (a i * b j) • T ![v i, v j] :=
      bilinear_slots T.toContinuousMultilinearMap v a b
    _ = ∑ i : Fin 4, ∑ j : Fin 4, (a i * b j) • Q ![v i, v j] := by
      simp only [hAll]
    _ = _ := (bilinear_slots Q.toContinuousMultilinearMap v a b).symm

/-- The actual open complement carries the pullbacks of the physical metric,
the orientation form, and the Hodge operator for every coefficient space. -/
theorem the_same_actual_open_complement_keeps_its_physical_metric_and_hodge :
    ∀ (K : Representative) (d : ImmersedDisk K) (G G' : Completion.Geometry d)
      (g : ASDGeometry.Metric G),
      let E := Model 4
      let P := ASDGeometry.Complement G
      let P' := ASDGeometry.Complement G'
      let D := fun q : P' =>
        @mfderiv ℝ _ E _ _ E _ (𝓡 4) P' (ASDGeometry.complementTopology G')
          (ASDGeometry.complementCharts G') E _ _ E _ (𝓡 4) P
          (ASDGeometry.complementTopology G) (ASDGeometry.complementCharts G) (id : P' → P) q
      G'.ambientCharts.atlas = G.ambientCharts.atlas →
      (∀ (p : Completion.Ambient d) (v : Fin 4 → E),
        @SmoothOrientation.topForm 4 (Completion.Ambient d) _ G'.ambientCharts
          G'.ambientOrientation p v =
          @SmoothOrientation.topForm 4 (Completion.Ambient d) _ G.ambientCharts
            G.ambientOrientation p
            (fun i => (@mfderiv ℝ _ E _ _ E _ (𝓡 4) (Completion.Ambient d) _ G'.ambientCharts
              E _ _ E _ (𝓡 4) (Completion.Ambient d) _ G.ambientCharts id p) (v i))) →
      ∃ g' : ASDGeometry.Metric G',
        (∀ (q : P') (v w : E),
          @SmoothMetric.tensor 4 P' _ (ASDGeometry.complementCharts G') g' q v w =
          @SmoothMetric.tensor 4 P _ (ASDGeometry.complementCharts G) g q (D q v) (D q w)) ∧
        (∀ (q : P') (v : Fin 4 → E),
          ASDGeometry.orientationForm G' q v =
            ASDGeometry.orientationForm G q (fun i => D q (v i))) ∧
        ∀ (F : Type u) [NormedAddCommGroup F] [NormedSpace ℝ F]
          (q : P') (T : ContinuousAlternatingMap ℝ E F (Fin 2)),
          let H : ContinuousAlternatingMap ℝ E F (Fin 2) := ASDGeometry.hodgeAt G g q T
          (ASDGeometry.hodgeAt G' g' q (T.compContinuousLinearMap (D q)) :
            ContinuousAlternatingMap ℝ E F (Fin 2)) = H.compContinuousLinearMap (D q) := by
  intro K d G G' g E P P' D hAtlas hAmbient
  obtain ⟨e, he, hIncl⟩ :=
    OriginalASDTheSameOpenComplementHasItsLiteralIdentityDiffeomorphism.the_same_actual_open_subtype_has_its_literal_identity_diffeomorphism
      (Completion.Ambient d) G.ambientCharts G'.ambientCharts G.complementOpen
      G.ambientManifold G'.ambientManifold hAtlas
  obtain ⟨g', hMetric⟩ :=
    OriginalASDSameComplementHasItsActualPulledBackMetric.the_same_actual_open_complement_keeps_its_physical_metric
      (Completion.Ambient d) G.ambientCharts G'.ambientCharts G.complementOpen
      G.ambientManifold G'.ambientManifold hAtlas g
  have hOrientation (q : P') (v : Fin 4 → E) :
      ASDGeometry.orientationForm G' q v =
      ASDGeometry.orientationForm G q (fun i => D q (v i)) := by
    let L := @mfderiv ℝ _ E _ _ E _ (𝓡 4) P (ASDGeometry.complementTopology G)
      (ASDGeometry.complementCharts G) E _ _ E _ (𝓡 4) (Completion.Ambient d) _
      G.ambientCharts (Subtype.val : P → Completion.Ambient d) q
    let L' := @mfderiv ℝ _ E _ _ E _ (𝓡 4) P' (ASDGeometry.complementTopology G')
      (ASDGeometry.complementCharts G') E _ _ E _ (𝓡 4) (Completion.Ambient d) _
      G'.ambientCharts (Subtype.val : P' → Completion.Ambient d) q
    let J := @mfderiv ℝ _ E _ _ E _ (𝓡 4) (Completion.Ambient d) _ G'.ambientCharts
      E _ _ E _ (𝓡 4) (Completion.Ambient d) _ G.ambientCharts id q.val
    let top := @SmoothOrientation.topForm 4 (Completion.Ambient d) _ G.ambientCharts
      G.ambientOrientation q.val
    change @SmoothOrientation.topForm 4 (Completion.Ambient d) _ G'.ambientCharts
      G'.ambientOrientation q.val (fun i => L' (v i)) = top (fun i => L (D q (v i)))
    calc
      _ = top (fun i => J (L' (v i))) := hAmbient q.val (fun i => L' (v i))
      _ = _ := congrArg top (funext fun i => (DFunLike.congr_fun (hIncl q) (v i)).symm)
  refine ⟨g', hMetric, hOrientation, ?_⟩
  intro F _ _ q T H
  have hD : (D q).IsInvertible := by
    let invertibleAt (f : P' ≃ P) : Prop :=
      (@mfderiv ℝ _ E _ _ E _ (𝓡 4) P' (ASDGeometry.complementTopology G')
        (ASDGeometry.complementCharts G') E _ _ E _ (𝓡 4) P
        (ASDGeometry.complementTopology G) (ASDGeometry.complementCharts G) (f : P' → P) q).IsInvertible
    have hDiff : invertibleAt
        (@Diffeomorph.toEquiv ℝ _ E _ _ E _ _ E _ E _ (𝓡 4) (𝓡 4)
          P' _ (ASDGeometry.complementCharts G') P _ (ASDGeometry.complementCharts G) ∞ e) :=
      @Diffeomorph.isInvertible_mfderiv ℝ _ E _ _ E _ _ E _ E _ (𝓡 4) (𝓡 4)
        P' _ (ASDGeometry.complementCharts G') P _ (ASDGeometry.complementCharts G) ∞ q e (by simp)
    have hId : invertibleAt (Equiv.refl P) := he ▸ hDiff
    exact hId
  obtain ⟨L, hL⟩ := hD
  let e' := (ASDGeometry.tangentCoordinates G' q).symm
  let eOld := e'.trans L
  let v' := fun i : Fin 4 => e' (axis i)
  let v := fun i : Fin 4 => eOld (axis i)
  have hAxis (i : Fin 4) : v i = D q (v' i) := DFunLike.congr_fun hL (v' i)
  let A' : Matrix (Fin 4) (Fin 4) ℝ := fun i j =>
    @SmoothMetric.tensor 4 P' _ (ASDGeometry.complementCharts G') g' q (v' i) (v' j)
  let A : Matrix (Fin 4) (Fin 4) ℝ := fun i j =>
    @SmoothMetric.tensor 4 P _ (ASDGeometry.complementCharts G) g q (v i) (v j)
  have hGram : A' = A := by
    ext i j
    change @SmoothMetric.tensor 4 P' _ (ASDGeometry.complementCharts G') g' q (v' i) (v' j) =
      @SmoothMetric.tensor 4 P _ (ASDGeometry.complementCharts G) g q (v i) (v j)
    rw [hAxis i, hAxis j]
    exact hMetric q (v' i) (v' j)
  have hPosNew : A'.PosDef := by
    have h := @CFCMetricReadout.metricGram_posDef 4 P' _ (ASDGeometry.complementCharts G')
      (ASDGeometry.complementManifold G') g' q
    change (ASDGeometry.metricGram G' g' q).PosDef at h
    have hFrame (i : Fin 4) : ASDGeometry.tangentFrame G' q i = v' i := by
      change e' (EuclideanSpace.basisFun (Fin 4) ℝ i) = e' (axis i)
      simp only [EuclideanSpace.basisFun_apply, axis]
    have hPreferredGram : ASDGeometry.metricGram G' g' q = A' := by
      ext i j
      change @SmoothMetric.tensor 4 P' _ (ASDGeometry.complementCharts G') g' q
          (ASDGeometry.tangentFrame G' q i) (ASDGeometry.tangentFrame G' q j) =
        @SmoothMetric.tensor 4 P' _ (ASDGeometry.complementCharts G') g' q (v' i) (v' j)
      rw [hFrame i, hFrame j]
    exact hPreferredGram ▸ h
  have hPosOld : A.PosDef := hGram ▸ hPosNew
  have hOnAxes : ASDGeometry.orientationForm G' q v' = ASDGeometry.orientationForm G q v :=
    (hOrientation q v').trans (congrArg (fun w : Fin 4 → E => ASDGeometry.orientationForm G q w)
      (funext hAxis).symm)
  let s := if 0 < ASDGeometry.orientationForm G q v then (1 : ℝ) else -1
  have hVolOld :=
    physical_volume_coefficient_in_actual_axes G g q eOld hPosOld
      (native_ambient_inclusion_orientation_ne_zero G q)
  have hVolNew :
      ASDGeometry.volumeCoefficient G' g' q *
        Matrix.det (fun i j => (ASDGeometry.tangentCoordinates G' q (v' j)).ofLp i) =
      s * Real.sqrt A'.det := by
    have hVolume := physical_volume_coefficient_in_actual_axes G' g' q e' hPosNew
      (native_ambient_inclusion_orientation_ne_zero G' q)
    change _ = (if 0 < ASDGeometry.orientationForm G' q v' then (1 : ℝ) else -1) *
      Real.sqrt A'.det at hVolume
    rw [hOnAxes] at hVolume
    exact hVolume
  let T' := T.compContinuousLinearMap (D q)
  let pair (w : Fin 4 → E) (l : Fin 6) :=
    ![w (ASDGeometry.pairFirst l), w (ASDGeometry.pairSecond l)]
  have hPair (l : Fin 6) : (fun j => D q (pair v' l j)) = pair v l := by
    funext j
    fin_cases j
    · exact (hAxis (ASDGeometry.pairFirst l)).symm
    · exact (hAxis (ASDGeometry.pairSecond l)).symm
  have hValues (l : Fin 6) : T' (pair v' l) = T (pair v l) := congrArg T (hPair l)
  apply two_forms_eq_on_frame e'
  intro l
  change ASDGeometry.hodgeAt G' g' q T' (pair v' l) =
    H.compContinuousLinearMap (D q) (pair v' l)
  calc
    _ = s • ∑ k : Fin 6, FourCoordinatePhysicalHodgeCoefficients.physicalHodgeCoefficient A' l k •
        T' (pair v' k) :=
      hodge_in_physical_axes G' g' q e' T' hPosNew s hVolNew l
    _ = s • ∑ k : Fin 6, FourCoordinatePhysicalHodgeCoefficients.physicalHodgeCoefficient A l k •
        T (pair v k) := by
      simp only [hGram, hValues]
    _ = H (pair v l) := (hodge_in_physical_axes G g q eOld T hPosOld s hVolOld l).symm
    _ = _ := congrArg H (hPair l).symm

#print axioms the_same_actual_open_complement_keeps_its_physical_metric_and_hodge

end KnotHolonomy.ProofExecution20261113.OriginalASDSamePhysicalComplementCarriesItsMetricAndHodge
