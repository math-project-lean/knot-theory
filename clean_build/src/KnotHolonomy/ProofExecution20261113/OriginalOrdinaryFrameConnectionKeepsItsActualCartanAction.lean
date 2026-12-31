import KnotHolonomy.ProofExecution20261113.OriginalOrdinaryNativeConnectionHasItsActualCoordinateCoefficient
import KnotHolonomy.ProofExecution20261113.OriginalASDReferenceAndAffineConnectionHaveTheirActualCartanAction
import KnotHolonomy.ProofExecution20261113.OriginalASDActualWeightedConnectionDifferenceHasItsFirstOrderFullCoverFormula
import KnotHolonomy.ProofExecution20261113.OriginalASDFlatReferenceGivesItsActualAffineCurvature

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter Function MeasureTheory Manifold Bundle Module Matrix
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise InnerProductSpace Matrix Matrix.Norms.Elementwise
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 900000
set_option maxHeartbeats 7000000
set_option backward.isDefEq.respectTransparency false
open KnotHolonomy.Dots.Development
open KnotHolonomy.Dots.Development.ManifoldConnections
open OriginalASDDataToCoulombQuotient
open KnotHolonomy.ProofExecution20261113.OriginalOrdinaryNativeConnectionHasItsActualCoordinateCoefficient

namespace KnotHolonomy.ProofExecution20261113.OriginalOrdinaryFrameConnectionKeepsItsActualCartanAction

universe u

open private smooth_test_through coordinateConnection coordinateCurvature coordinate_cartan_of_germs
  from KnotHolonomy.ProofExecution20261113.OriginalASDReferenceAndAffineConnectionHaveTheirActualCartanAction
open private original_adjoint_cartan_is_bracket actualFiberBracket actualFiberBracket_action
  from KnotHolonomy.ProofExecution20261113.OriginalASDFlatReferenceGivesItsActualAffineCurvature

theorem the_same_actual_ordinary_coordinate_connection_has_the_cartan_action_of_the_original_reference :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    let E := S.bundle
    let J := S.adjoint
    let V := ASDAdjoint.AdjointModel
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    ∀ a : ASDGeometry.Complement G,
      let χ := extChartAt (𝓡 4) a
      let T := trivializationAt V (ASDAdjoint.Fiber E) a
      let U := χ.target ∩ (χ.symm ⁻¹' T.baseSet)
      let read := fun (Y : ASDAdjoint.Section E) (z : Model 4) =>
        T.continuousLinearMapAt ℝ (χ.symm z) (Y (χ.symm z))
      ∃ B : Model 4 → Model 4 →L[ℝ] V →L[ℝ] V,
        ContDiffOn ℝ ∞ B U ∧
        (∀ z ∈ U, ∀ (i : Fin 4) (k l : Fin ASDDomains.coefficientDimension),
          ASDDomains.coefficientBasis.repr
            (B z (S4StereographicMetric.basis i) (ASDDomains.coefficientBasis l)) k =
            CovariantWeakSobolev.connectionCoefficient V S.nativeAdjoint.val
              ASDDomains.coefficientBasis a i k l z) ∧
        (∀ Y : ASDAdjoint.Section E, ASDAdjoint.SmoothSection E J Y →
          ContDiffOn ℝ ∞ (read Y) U ∧
          ∀ z ∈ U, ∀ v : Model 4,
            fderiv ℝ (read Y) z v + B z v (read Y z) =
              T.continuousLinearMapAt ℝ (χ.symm z) (S.nativeAdjoint.val Y (χ.symm z)
                (mfderiv 𝓘(ℝ,Model 4) (𝓡 4) χ.symm z v))) ∧
        ∀ Fref : ASDClosedGraph.TwoForm E,
          ASDClosedGraph.CurvatureRepresents E S.reference.val.val Fref →
          ∀ z ∈ U, ∀ i j : Fin 4,
            let e := S4StereographicMetric.basis
            (fderiv ℝ B z (e i)) (e j) - (fderiv ℝ B z (e j)) (e i) +
              (B z (e i)).comp (B z (e j)) - (B z (e j)).comp (B z (e i)) =
            originalModelCommutatorBilinear
              (T.continuousLinearMapAt ℝ (χ.symm z)
                (Fref (χ.symm z) ![chartFrame a z i, chartFrame a z j])) := by
  classical
  intro Knot disk ν omega S G
  let := G.ambientT2
  let := G.ambientCharts
  let := G.ambientManifold
  intro E J V
  let := J.fiberBundle
  let := J.vectorBundle
  let := J.smoothBundle
  intro a χ T U read
  obtain ⟨B, hB, hcoeff, hsec⟩ :=
    the_actual_native_ordinary_connection_has_its_same_smooth_coordinate_coefficient S a
  refine ⟨B, hB, hcoeff, hsec, ?_⟩
  intro F hF z hz i j basis
  let I := 𝓘(ℝ, Model 4)
  let D := S.nativeAdjoint
  let e : Model 4 → ASDGeometry.Complement G := χ.symm
  let q := e z
  let v := basis i
  let w := basis j
  have hu : IsOpen U := (continuousOn_extChartAt_symm (I := 𝓡 4) a).isOpen_inter_preimage
    (isOpen_extChartAt_target a) T.open_baseSet
  have he (y : Model 4) (hy : y ∈ U) : ContMDiffAt I (𝓡 4) ∞ e y :=
    ((contMDiffOn_extChartAt_symm (I := 𝓡 4) (n := ∞) a) y hy.1).contMDiffAt
      ((isOpen_extChartAt_target (I := 𝓡 4) a).mem_nhds hy.1)
  have hei (y : Model 4) (hy : y ∈ U) : (mfderiv I (𝓡 4) e y).IsInvertible := by
    have h := isInvertible_mfderivWithin_extChartAt_symm (I := 𝓡 4) (x := a) hy.1
    simpa only [modelWithCornersSelf_coe, Set.range_id, mfderivWithin_univ] using h
  have hq : q ∈ T.baseSet := hz.2
  let L := T.continuousLinearMapAt ℝ q
  let R := T.continuousLinearEquivAt ℝ q hq
  have hLR (u : ASDAdjoint.Fiber E q) : L u = R u :=
    (congrFun (T.coe_continuousLinearEquivAt_eq (R := ℝ) hq) u).symm
  have hBr (u s : ASDAdjoint.Fiber E q) :
      L (actualFiberBracket E q u s) = originalModelCommutatorBilinear (L u) (L s) := by
    rw [hLR, hLR u, hLR s]
    apply Subtype.ext
    change ASDAdjoint.AdjointFiber.toEnd ASDSectors.SU2Model (R _) =
      ASDAdjoint.AdjointFiber.toEnd ASDSectors.SU2Model (originalModelCommutatorBilinear _ _)
    unfold R T
    rw [J.frame_conjugation, originalModelCommutatorBilinear_full_value, J.frame_conjugation,
      J.frame_conjugation]
    apply ContinuousLinearMap.ext
    intro x
    let W := J.unitaryFrame a q hq
    change W (ASDAdjoint.AdjointFiber.toEnd _ (actualFiberBracket E q u s) (W.symm x)) =
      W (ASDAdjoint.AdjointFiber.toEnd _ u (W.symm (W (ASDAdjoint.AdjointFiber.toEnd _ s (W.symm x))))) -
      W (ASDAdjoint.AdjointFiber.toEnd _ s (W.symm (W (ASDAdjoint.AdjointFiber.toEnd _ u (W.symm x)))))
    rw [actualFiberBracket_action]
    simp only [map_sub, LinearIsometryEquiv.symm_apply_apply]
  obtain ⟨X,hX,hXq⟩ := smooth_test_through (F := Model 4)
    (E := TangentSpace (𝓡 4)) q (chartFrame a z i)
  obtain ⟨Y,hY,hYq⟩ := smooth_test_through (F := Model 4)
    (E := TangentSpace (𝓡 4)) q (chartFrame a z j)
  change coordinateCurvature B z v w =
    originalModelCommutatorBilinear (L (F q ![chartFrame a z i, chartFrame a z j]))
  apply ContinuousLinearMap.ext
  intro t
  obtain ⟨Z,hZ,hZq⟩ := smooth_test_through (F := V)
    (E := ASDAdjoint.Fiber E) q (R.symm t)
  let dX : ASDAdjoint.Section E := fun y => D.val Z y (X y)
  let dY : ASDAdjoint.Section E := fun y => D.val Z y (Y y)
  let pull := _root_.VectorField.mpullback I (𝓡 4) e
  let mbr := _root_.VectorField.mlieBracket (𝓡 4) X Y
  have hDx (W : ASDConfiguration.VectorField (G := G)) (hW : ASDConfiguration.SmoothVectorField W) :
      ASDAdjoint.SmoothSection E J (fun y => D.val Z y (W y)) := by
    have h := D.property.1.contMDiff.contMDiff (σ := Z) (by simpa using hZ.contMDiffOn)
    intro p
    exact ((h p (mem_univ p)).contMDiffAt Filter.univ_mem).clm_bundle_apply (hW p)
  have hRead (y : Model 4) (hy : y ∈ U) (Y₀ : ASDAdjoint.Section E)
      (hY₀ : ASDAdjoint.SmoothSection E J Y₀) (W : ASDConfiguration.VectorField (G := G)) :
      coordinateConnection B (pull W) (read Y₀) y =
        T.continuousLinearMapAt ℝ (e y) (D.val Y₀ (e y) (W (e y))) := by
    have htan : mfderiv I (𝓡 4) e y (pull W y) = W (e y) := by
      change mfderiv I (𝓡 4) e y ((mfderiv I (𝓡 4) e y).inverse (W (e y))) = _
      exact ((hei y hy).inverse_apply_eq.mp rfl).symm
    exact ((hsec Y₀ hY₀).2 y hy (pull W y)).trans
      (congrArg (fun u => T.continuousLinearMapAt ℝ (e y) (D.val Y₀ (e y) u)) htan)
  have hReadAt (Y₀ : ASDAdjoint.Section E) (hY₀ : ASDAdjoint.SmoothSection E J Y₀)
      (W : ASDConfiguration.VectorField (G := G)) :
      coordinateConnection B (pull W) (read Y₀) z = L (D.val Y₀ q (W q)) :=
    hRead z hz Y₀ hY₀ W
  have hRX : read dX =ᶠ[𝓝 z] coordinateConnection B (pull X) (read Z) := by
    filter_upwards [hu.mem_nhds hz] with y hy
    exact (hRead y hy Z hZ X).symm
  have hRY : read dY =ᶠ[𝓝 z] coordinateConnection B (pull Y) (read Z) := by
    filter_upwards [hu.mem_nhds hz] with y hy
    exact (hRead y hy Z hZ Y).symm
  have hPullX : pull X z = v := by
    change (mfderiv I (𝓡 4) e z).inverse (X q) = v
    rw [hXq]
    apply (hei z hz).inverse_apply_eq.mpr
    unfold chartFrame
    simp only [EuclideanSpace.basisFun_apply]
    rfl
  have hPullY : pull Y z = w := by
    change (mfderiv I (𝓡 4) e z).inverse (Y q) = w
    rw [hYq]
    apply (hei z hz).inverse_apply_eq.mpr
    unfold chartFrame
    simp only [EuclideanSpace.basisFun_apply]
    rfl
  have hReadZ : read Z z = t :=
    (hLR (Z q)).trans ((congrArg R hZq).trans (R.apply_symm_apply t))
  have hLie : pull mbr z = _root_.VectorField.lieBracket ℝ (pull X) (pull Y) z := by
    let : IsManifold (𝓡 4) (minSmoothness ℝ 2) (ASDGeometry.Complement G) :=
      IsManifold.of_le (n := (∞ : ℕ∞ω)) (by simp)
    have hb := _root_.VectorField.mpullback_mlieBracket (I := I) (I' := 𝓡 4)
      ((hX (e z)).mdifferentiableAt (by simp)) ((hY (e z)).mdifferentiableAt (by simp))
      (he z hz) (by simp : minSmoothness ℝ 2 ≤ (∞ : ℕ∞ω))
    convert hb using 1
    change _ = _root_.VectorField.mlieBracketWithin I (pull X) (pull Y) univ z
    rw [_root_.VectorField.mlieBracketWithin_eq_lieBracketWithin, _root_.VectorField.lieBracketWithin_univ]
  have hDiff (W : ASDConfiguration.VectorField (G := G)) (hW : ASDConfiguration.SmoothVectorField W) :
      DifferentiableAt ℝ (pull W) z := by
    have hp := (hW (e z)).mpullback_vectorField_preimage (he z hz) (hei z hz) (m := ∞) (by simp)
    exact ((contMDiffAt_vectorSpace_iff_contDiffAt).mp hp).differentiableAt (by simp)
  have hSlope := (hB.contDiffAt (hu.mem_nhds hz)).differentiableAt (by simp)
  have hZread := (hsec Z hZ).1.contDiffAt (hu.mem_nhds hz)
  have hCartan := coordinate_cartan_of_germs B (pull X) (pull Y) (pull mbr)
    (read Z) (read dX) (read dY) z hSlope (hDiff X hX) (hDiff Y hY) hZread hRX hRY hLie
  rw [hReadAt dY (hDx Y hY) X, hReadAt dX (hDx X hX) Y, hReadAt Z hZ mbr,
    hPullX, hPullY, hReadZ] at hCartan
  have hA := original_adjoint_cartan_is_bracket E J S.reference D F hF X Y Z hX hY hZ q
  have hLHS := congrArg L hA
  have ht : L (Z q) = t := hReadZ
  rw [map_sub, map_sub, hCartan, hBr, ht, hXq, hYq] at hLHS
  exact hLHS

end KnotHolonomy.ProofExecution20261113.OriginalOrdinaryFrameConnectionKeepsItsActualCartanAction
