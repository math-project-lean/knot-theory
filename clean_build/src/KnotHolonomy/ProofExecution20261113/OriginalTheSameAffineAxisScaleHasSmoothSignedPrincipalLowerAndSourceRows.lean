import KnotHolonomy.ProofExecution20261113.OriginalTheSameOrthonormalAxesRetainTheActualFullCoverSign

noncomputable section
open Set Function Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalASDLinearizationToNativeFredholm OriginalASDDataToCoulombQuotient
open OriginalASDRegularSourcePRO002HigherOrdinaryTwelveCoordinates (Twelve)
open OriginalASDRegularSourcePRO002HigherFullAxisAffineMetricRows
open OriginalASDRegularSourcePRO002HigherFullAxisSignedPrincipal (signedPrincipal pair3)
open OriginalASDRegularSourcePRO002HigherFullAxisSignedCoefficientExtension
open OriginalASDRegularSourcePRO002HigherFullAxisAffineSmoothData
open OriginalASDRegularSourcePRO002HigherFullAxisReferenceCoefficient
open OriginalASDRegularSourcePRO002HigherOrdinarySmoothReferenceGain (referenceCovariantMatrix)
open scoped Topology ContDiff Manifold BigOperators Matrix Matrix.Norms.Elementwise
open private color_dimension from
  KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002NativeBodyFullRankRead

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 24000
set_option maxHeartbeats 18000000
set_option synthInstance.maxHeartbeats 300000
local notation "V" => Model 4
open OriginalTheSameOrthonormalAxesRetainTheActualFullCoverSign

namespace KnotHolonomy.ProofExecution20261113.OriginalTheSameAffineAxisScaleHasSmoothSignedPrincipalLowerAndSourceRows

universe u

/-- Reassemble the componentwise Gram estimate with the elementwise matrix norm
used by the signed principal and lower coefficient theorems. -/
private theorem gram_smooth
    (G : V → Matrix (Fin 4) (Fin 4) ℝ)
    (h : ∀ i j, ContDiff ℝ ∞ (fun x => G x i j)) :
    ContDiff ℝ ∞ G := by
  let entries : V → Fin 4 → Fin 4 → ℝ := fun x i j => G x i j
  have he : ContDiff ℝ ∞ entries := by
    apply contDiff_pi.mpr
    intro i
    apply contDiff_pi.mpr
    intro j
    exact h i j
  let pack : (Fin 4 → Fin 4 → ℝ) →L[ℝ] Matrix (Fin 4) (Fin 4) ℝ :=
    (Matrix.ofLinearEquiv ℝ).toLinearMap.toContinuousLinearMap
  exact pack.contDiff.comp he

/-- The choice of unit weight removes the entire derivative term, also at
points outside the window, without using smoothness of the connection there. -/
private theorem lower_at_unit_weight
    (kappa : Fin 3 → Fin 3 → Fin 3 → ℝ)
    (G : V → Matrix (Fin 4) (Fin 4) ℝ) (ϵ : ℝ)
    (Gamma : V → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (Aref : V → Fin 3 → Fin 4 → ℝ)
    (x : V) (u : Twelve) :
    signedLowerCoefficient kappa G ϵ Gamma Aref (fun _ => 1) x u =
      ∑ j, signedPrincipal (G x) ϵ j
        (referenceCovariantMatrix kappa (Gamma x) (Aref x) j u) := by
  unfold signedLowerCoefficient
  rw [sum_apply]
  apply Finset.sum_congr rfl
  intro j _
  simp [ContinuousLinearMap.comp_apply]

/-- Both coefficients are read from one normalized Gram field. The derivative
of the reference connection is not needed to evaluate the lower row. -/
private theorem signed_rows
    (W : Set V) (hW : IsOpen W)
    (kappa : Fin 3 → Fin 3 → Fin 3 → ℝ)
    (G : V → Matrix (Fin 4) (Fin 4) ℝ) (ϵ : ℝ)
    (Gamma : V → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (Aref : V → Fin 3 → Fin 4 → ℝ)
    (h0 : G 0 = 1)
    (hpos : ∀ x, (G x).PosDef)
    (hentry : ∀ i j, ContDiff ℝ ∞ (fun x => G x i j))
    (hGamma : ContDiffOn ℝ ∞ Gamma W)
    (hAref : ContDiffOn ℝ ∞ Aref W) :
    let P := fun x j => signedPrincipal (G x) ϵ j
    let D := signedLowerCoefficient kappa G ϵ Gamma Aref (fun _ => 1)
    (∀ j, P 0 j = signedPrincipal 1 ϵ j) ∧
    (∀ j, ContDiffOn ℝ ∞ (fun x => P x j) W) ∧
    ContDiffOn ℝ ∞ D W ∧
    (∀ x u, D x u = ∑ j, P x j
      (referenceCovariantMatrix kappa (Gamma x) (Aref x) j u)) := by
  intro P D
  have hG : ContDiffOn ℝ ∞ G W := (gram_smooth G hentry).contDiffOn
  have hp : ∀ x ∈ W, (G x).PosDef := fun x _ => hpos x
  have hP0 (j : Fin 4) : P 0 j = signedPrincipal 1 ϵ j :=
    congrArg (fun g => signedPrincipal g ϵ j) h0
  have hP (j : Fin 4) : ContDiffOn ℝ ∞ (fun x => P x j) W :=
    OriginalASDRegularSourcePRO002HigherFullAxisSignedPrincipal.same_signed_principal_is_smooth_for_the_actual_smooth_metric
      W G ϵ hG hp j
  have hD : ContDiffOn ℝ ∞ D W :=
    same_signed_lower_is_smooth_for_the_actual_local_smooth_data
      W hW kappa G ϵ Gamma Aref (fun _ => 1)
      hG hGamma hAref contDiffOn_const hp (fun _ _ => one_pos)
  exact ⟨hP0, hP, hD, lower_at_unit_weight kappa G ϵ Gamma Aref⟩

/-- Evaluate the original two slots at constant translated basis vectors.
Only the base point depends on the affine coordinate. -/
private theorem source_pairs
    (U W : Set V) (c : V) (L : V ≃L[ℝ] V)
    (hmap : MapsTo (fun x => c + L x) W U)
    (Z : V → ContinuousMultilinearMap ℝ (fun _ : Fin 2 => V) ASDAdjoint.AdjointModel)
    (hZ : ContDiffOn ℝ ∞ Z U) :
    let e := EuclideanSpace.basisFun (Fin 4) ℝ
    ∀ l : Fin 6, ContDiffOn ℝ ∞ (fun x => Z (c + L x)
      ![L (e (ASDGeometry.pairFirst l)), L (e (ASDGeometry.pairSecond l))]) W := by
  intro e l
  let coord := fun x => c + L x
  have hcoord : ContDiff ℝ ∞ coord := contDiff_const.add L.contDiff
  have hpull : ContDiffOn ℝ ∞ (fun x => Z (coord x)) W :=
    hZ.comp hcoord.contDiffOn hmap
  let pair : Fin 2 → V :=
    ![L (e (ASDGeometry.pairFirst l)), L (e (ASDGeometry.pairSecond l))]
  let ev := ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => V)
    ASDAdjoint.AdjointModel pair
  exact ev.contDiff.comp_contDiffOn hpull

/-- The three trace entries vanish identically. Each other entry reads one
specified color of one of the three signed source pairs. -/
private theorem source_twelve
    (W : Set V) (Y : V → Fin 6 → ASDAdjoint.AdjointModel)
    (hY : ∀ l, ContDiffOn ℝ ∞ (fun x => Y x l) W) :
    let b := stdOrthonormalBasis ℝ ASDAdjoint.AdjointModel
    let idx := fun a : Fin 3 => Fin.cast color_dimension.symm a
    let F := fun x => (WithLp.toLp 2 (fun r : Fin 3 × Fin 4 =>
      Fin.cases (0 : ℝ) (fun l : Fin 3 => b.repr (Y x (pair3 l)) (idx r.1)) r.2) : Twelve)
    ContDiffOn ℝ ∞ F W := by
  intro b idx F
  have hcolor (a l : Fin 3) :
      ContDiffOn ℝ ∞ (fun x => b.repr (Y x (pair3 l)) (idx a)) W :=
    (contDiffOn_piLp 2).mp
      (show ContDiffOn ℝ ∞ (fun x => b.repr (Y x (pair3 l))) W from
        b.repr.toContinuousLinearMap.contDiff.comp_contDiffOn (hY (pair3 l))) (idx a)
  apply (contDiffOn_piLp 2).mpr
  rintro ⟨a, i⟩
  cases i using Fin.cases with
  | zero =>
    change ContDiffOn ℝ ∞ (fun _ : V => (0 : ℝ)) W
    exact contDiffOn_const
  | succ l =>
    change ContDiffOn ℝ ∞ (fun x => b.repr (Y x (pair3 l)) (idx a)) W
    exact hcolor a l

/-- A single normalization, including the axis, supplies every coefficient
and exactly the prescribed two-slot source in the signed twelve rows. -/
theorem the_same_affine_axis_scale_has_smooth_signed_principal_lower_and_source_rows :
    ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
      (S : ASDSetup.Raw.{u} disk ν omega) (hGeom : S.GeometryConditions)
      (s : Completion.Surface disk) (c : V)
      (_hc : ASDGeometry.normalProjection c = 0)
      (R : ℝ) (_hR : 0 < R)
      (_hBall : Metric.ball c R ⊆
        ASDGeometry.uniformizingSource S.completion ν (S.atlas.charts s).chart),
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    let C := S.atlas.charts s
    let U := ASDGeometry.uniformizingSource S.completion ν C.chart
    let Off := ASDAdjoint.OffAxisSource (G := S.completion) ν C.chart
    ∀ (Z : V → ContinuousMultilinearMap ℝ (fun _ : Fin 2 => V) ASDAdjoint.AdjointModel),
      ContDiffOn ℝ ∞ Z U →
    ∀ (B : V → V →L[ℝ] ASDAdjoint.AdjointModel →L[ℝ] ASDAdjoint.AdjointModel),
      ASDAdjoint.CoverConnectionCondition S.bundle C S.adjoint
        S.reference.val.val S.nativeAdjoint B →
    ∃ (L : V ≃L[ℝ] V) (ϵ : ℝ), (ϵ = 1 ∨ ϵ = -1) ∧
      let coord := fun x : V => c + L x
      let W := coord ⁻¹' Metric.ball c R
      let gc := actualCoverSmoothMetric ν (S.metricData.surfaceMetrics s)
        (S.metricData.normalConnections s) (hGeom.metric.2.1.2.1 s)
      let G := fun x => affineCoverGram (CovariantSobolev.metricGram gc (coord x)) L
      let e := EuclideanSpace.basisFun (Fin 4) ℝ
      let b := stdOrthonormalBasis ℝ ASDAdjoint.AdjointModel
      let idx := fun a : Fin 3 => Fin.cast color_dimension.symm a
      let kappa := fun a i l : Fin 3 => b.repr
        (originalModelCommutatorBilinear (b (idx i)) (b (idx l))) (idx a)
      let Gamma := fun (x : V) (j i o : Fin 4) =>
        (L.symm (originalCoverChristoffelLinear gc (coord x) (L (e j)) (L (e i)))).ofLp o
      let Aref := fun (x : V) (a : Fin 3) (j : Fin 4) =>
        b.repr (originalModelAdjointCoefficientRecovery (B (coord x) (L (e j)))) (idx a)
      let P := fun x j => signedPrincipal (G x) ϵ j
      let D := signedLowerCoefficient kappa G ϵ Gamma Aref (fun _ => 1)
      let Y := fun x (l : Fin 6) => Z (coord x)
        ![L (e (ASDGeometry.pairFirst l)), L (e (ASDGeometry.pairSecond l))]
      let F := fun x => (WithLp.toLp 2 (fun r : Fin 3 × Fin 4 =>
        Fin.cases (0 : ℝ) (fun l : Fin 3 => b.repr (Y x (pair3 l)) (idx r.1)) r.2) : Twelve)
      IsOpen W ∧ (0 : V) ∈ W ∧
      (∀ j, P 0 j = signedPrincipal 1 ϵ j) ∧
      (∀ j, ContDiffOn ℝ ∞ (fun x => P x j) W) ∧
      ContDiffOn ℝ ∞ D W ∧ ContDiffOn ℝ ∞ F W ∧
      (∀ x u, D x u = ∑ j, P x j (referenceCovariantMatrix kappa (Gamma x) (Aref x) j u)) ∧
      (∀ x ∈ W, ∀ hz : coord x ∈ Off,
        let z : ASDAdjoint.OffAxisSource (G := S.completion) ν C.chart := ⟨coord x,hz⟩
        let q := ASDAdjoint.coverPoint ν C.chart z
        let dir := fun i : Fin 4 => ASDAdjoint.coverTangent ν C.chart z (L (e i))
        (if 0 < ASDGeometry.orientationForm S.completion q dir then (1 : ℝ) else -1) = ϵ) := by
  intro K disk ν omega S hGeom s c hc R hR hBall
  let _ := S.completion.ambientCharts
  let _ := S.completion.ambientManifold
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  intro C U Off Z hZ B hB
  obtain ⟨L, h0, hpos, hentry, _, _, ϵ, hϵ, hsign⟩ :=
    the_same_orthonormal_axes_retain_the_actual_full_cover_sign
      S hGeom s c hc R hR hBall
  refine ⟨L, ϵ, hϵ, ?_⟩
  intro coord W gc G e b idx kappa Gamma Aref P D Y F
  have hcoord : ContDiff ℝ ∞ coord := contDiff_const.add L.contDiff
  have hW : IsOpen W := Metric.isOpen_ball.preimage hcoord.continuous
  have hz : (0 : V) ∈ W := by
    change c + L 0 ∈ Metric.ball c R
    rw [map_zero, add_zero]
    exact Metric.mem_ball_self hR
  have hmap : MapsTo coord W U := fun _ hx => hBall hx
  have hsub : W ⊆ coord ⁻¹' U := fun _ hx => hmap hx
  obtain ⟨_, hΓ, hA, _, _, _⟩ :=
    same_actual_affine_reference_christoffel_and_weight_coefficients_are_smooth
      S hGeom s B hB (fun _ => 1) contDiffOn_const (fun _ _ => one_pos)
      c L color_dimension
  have hGamma : ContDiffOn ℝ ∞ Gamma W := by
    simpa only [Gamma, coord, e, EuclideanSpace.basisFun_apply] using hΓ.mono hsub
  have hAref : ContDiffOn ℝ ∞ Aref W := by
    simpa only [Aref, coord, e, EuclideanSpace.basisFun_apply] using hA.mono hsub
  obtain ⟨hP0, hP, hD, hrow⟩ :=
    signed_rows W hW kappa G ϵ Gamma Aref h0 hpos hentry hGamma hAref
  have hY : ∀ l, ContDiffOn ℝ ∞ (fun x => Y x l) W :=
    source_pairs U W c L hmap Z hZ
  have hF : ContDiffOn ℝ ∞ F W := source_twelve W Y hY
  refine ⟨hW, hz, hP0, hP, hD, hF, hrow, ?_⟩
  intro x hx hxOff z q dir
  have he : (fun i : Fin 4 => e i) =
      (fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ)) := by
    funext i
    exact EuclideanSpace.basisFun_apply (Fin 4) ℝ i
  have hd : dir = (fun i : Fin 4 => ASDAdjoint.coverTangent ν C.chart z
      (L (EuclideanSpace.single i (1 : ℝ)))) := by
    funext i
    exact congrArg (fun v => ASDAdjoint.coverTangent ν C.chart z (L v))
      (congrFun he i)
  rw [hd]
  exact (hsign x hx hxOff).1

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
      (S : ASDSetup.Raw.{u} disk ν omega) (hGeom : S.GeometryConditions)
      (s : Completion.Surface disk) (c : V)
      (_hc : ASDGeometry.normalProjection c = 0)
      (R : ℝ) (_hR : 0 < R)
      (_hBall : Metric.ball c R ⊆
        ASDGeometry.uniformizingSource S.completion ν (S.atlas.charts s).chart),
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    let C := S.atlas.charts s
    let U := ASDGeometry.uniformizingSource S.completion ν C.chart
    let Off := ASDAdjoint.OffAxisSource (G := S.completion) ν C.chart
    ∀ (Z : V → ContinuousMultilinearMap ℝ (fun _ : Fin 2 => V) ASDAdjoint.AdjointModel),
      ContDiffOn ℝ ∞ Z U →
    ∀ (B : V → V →L[ℝ] ASDAdjoint.AdjointModel →L[ℝ] ASDAdjoint.AdjointModel),
      ASDAdjoint.CoverConnectionCondition S.bundle C S.adjoint
        S.reference.val.val S.nativeAdjoint B →
    ∃ (L : V ≃L[ℝ] V) (ϵ : ℝ), (ϵ = 1 ∨ ϵ = -1) ∧
      let coord := fun x : V => c + L x
      let W := coord ⁻¹' Metric.ball c R
      let gc := actualCoverSmoothMetric ν (S.metricData.surfaceMetrics s)
        (S.metricData.normalConnections s) (hGeom.metric.2.1.2.1 s)
      let G := fun x => affineCoverGram (CovariantSobolev.metricGram gc (coord x)) L
      let e := EuclideanSpace.basisFun (Fin 4) ℝ
      let b := stdOrthonormalBasis ℝ ASDAdjoint.AdjointModel
      let idx := fun a : Fin 3 => Fin.cast color_dimension.symm a
      let kappa := fun a i l : Fin 3 => b.repr
        (originalModelCommutatorBilinear (b (idx i)) (b (idx l))) (idx a)
      let Gamma := fun (x : V) (j i o : Fin 4) =>
        (L.symm (originalCoverChristoffelLinear gc (coord x) (L (e j)) (L (e i)))).ofLp o
      let Aref := fun (x : V) (a : Fin 3) (j : Fin 4) =>
        b.repr (originalModelAdjointCoefficientRecovery (B (coord x) (L (e j)))) (idx a)
      let P := fun x j => signedPrincipal (G x) ϵ j
      let D := signedLowerCoefficient kappa G ϵ Gamma Aref (fun _ => 1)
      let Y := fun x (l : Fin 6) => Z (coord x)
        ![L (e (ASDGeometry.pairFirst l)), L (e (ASDGeometry.pairSecond l))]
      let F := fun x => (WithLp.toLp 2 (fun r : Fin 3 × Fin 4 =>
        Fin.cases (0 : ℝ) (fun l : Fin 3 => b.repr (Y x (pair3 l)) (idx r.1)) r.2) : Twelve)
      IsOpen W ∧ (0 : V) ∈ W ∧
      (∀ j, P 0 j = signedPrincipal 1 ϵ j) ∧
      (∀ j, ContDiffOn ℝ ∞ (fun x => P x j) W) ∧
      ContDiffOn ℝ ∞ D W ∧ ContDiffOn ℝ ∞ F W ∧
      (∀ x u, D x u = ∑ j, P x j (referenceCovariantMatrix kappa (Gamma x) (Aref x) j u)) ∧
      (∀ x ∈ W, ∀ hz : coord x ∈ Off,
        let z : ASDAdjoint.OffAxisSource (G := S.completion) ν C.chart := ⟨coord x,hz⟩
        let q := ASDAdjoint.coverPoint ν C.chart z
        let dir := fun i : Fin 4 => ASDAdjoint.coverTangent ν C.chart z (L (e i))
        (if 0 < ASDGeometry.orientationForm S.completion q dir then (1 : ℝ) else -1) = ϵ) := the_same_affine_axis_scale_has_smooth_signed_principal_lower_and_source_rows.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheSameAffineAxisScaleHasSmoothSignedPrincipalLowerAndSourceRows
