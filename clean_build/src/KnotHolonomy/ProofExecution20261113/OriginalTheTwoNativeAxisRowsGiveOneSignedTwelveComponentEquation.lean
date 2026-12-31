import Pro002V004.OriginalActualBodyHigherAssembly

noncomputable section
open Set Function Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalASDLinearizationToNativeFredholm OriginalASDDataToCoulombQuotient
open OriginalASDRegularSourcePRO002HigherOrdinaryTwelveCoordinates
open OriginalASDRegularSourcePRO002HigherFullAxisAffineMetricRows
open OriginalASDRegularSourcePRO002HigherFullAxisSignedPrincipal
open scoped Topology ContDiff Manifold BigOperators Matrix
open private color_dimension from
  KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002NativeBodyFullRankRead

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 200000

open OriginalASDMeasuredPRO002ActualSignedTargetTensors
open OriginalASDMeasuredPRO002AxisHigherCorePhysicalRows
open private native_trace_on_metricFrame from
  KnotHolonomy.ProofExecution20261113.OriginalASDFrozenConnectionHasTheSameCompactNativeGraphDifference

namespace KnotHolonomy.ProofExecution20261113.OriginalTheTwoNativeAxisRowsGiveOneSignedTwelveComponentEquation

universe u

private theorem affine_trace_zero :
    ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
      (S : ASDSetup.Raw.{u} disk ν omega) (hGeom : S.GeometryConditions)
      (s : Completion.Surface disk),
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    let C := S.atlas.charts s
    ∀ (z : ASDAdjoint.OffAxisSource (G := S.completion) ν C.chart)
      (L : Model 4 ≃L[ℝ] Model 4),
    let q := ASDAdjoint.coverPoint ν C.chart z
    let gc := actualCoverSmoothMetric ν (S.metricData.surfaceMetrics s)
      (S.metricData.normalConnections s) (hGeom.metric.2.1.2.1 s)
    let e := EuclideanSpace.basisFun (Fin 4) ℝ
    let d := fun i : Fin 4 => ASDAdjoint.coverTangent ν C.chart z (L (e i))
    let g := S.metricData.metric
    let gram := affineCoverGram (CovariantSobolev.metricGram gc z.val) L
    let Tan := TangentSpace (𝓡 4) q
    let F := ASDAdjoint.Fiber S.bundle q
    ∀ D : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Tan) F,
      -(∑ i : Fin 4, D ![CovariantSobolev.metricFrame g q i,
        CovariantSobolev.metricFrame g q i]) = 0 →
      (∑ i : Fin 4, ∑ k : Fin 4, gram⁻¹ i k •
        C.fiberIsometry z (D ![d i,d k])) = 0 := by
  intro K disk ν omega S hGeom s
  let _ := S.completion.ambientCharts
  let _ := S.completion.ambientManifold
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  intro C z L q gc e d g gram Tan F D hDiag
  let E := L.trans (actualOriginalCoverNativeFrameEquiv S hGeom s z)
  have hGram : (fun i k : Fin 4 => g.tensor q
      (E (EuclideanSpace.single i (1 : ℝ)))
      (E (EuclideanSpace.single k (1 : ℝ)))) = gram :=
    same_actual_affine_cover_axes_have_the_retained_pullback_gram S hGeom s z L
  have hBasis := same_original_native_trace_in_any_actual_tangent_basis g q E D
  dsimp only at hBasis
  rw [hGram] at hBasis
  have hDiag' : (∑ i : Fin 4, D ![CovariantSobolev.metricFrame g q i,
      CovariantSobolev.metricFrame g q i]) = 0 := neg_eq_zero.mp hDiag
  have hZero : (∑ i : Fin 4, ∑ k : Fin 4, gram⁻¹ i k •
      D ![E (EuclideanSpace.single i (1 : ℝ)),
        E (EuclideanSpace.single k (1 : ℝ))]) = 0 :=
    hBasis.symm.trans ((native_trace_on_metricFrame S.completion g q D).trans hDiag')
  have hd (i : Fin 4) : d i = E (EuclideanSpace.single i (1 : ℝ)) := by
    dsimp only [d,e]
    rw [EuclideanSpace.basisFun_apply]
    rfl
  simpa only [map_sum,map_smul,map_zero,hd] using congrArg (C.fiberIsometry z) hZero

/-- The same signed six-by-six matrix acts on each of the two scalar forms.
Subtract the scalar rows first, then apply the fixed vector in the actual fiber. -/
private theorem subtract_hodge_rows
    (gram : Matrix (Fin 4) (Fin 4) ℝ) (ε : ℝ)
    (x y hx hy : Fin 6 → ℝ)
    (v : ASDAdjoint.AdjointModel)
    (rows : Fin 4 → Fin 4 → ASDAdjoint.AdjointModel)
    (hAlt : ∀ l : Fin 6, rows (ASDGeometry.pairFirst l) (ASDGeometry.pairSecond l) -
        rows (ASDGeometry.pairSecond l) (ASDGeometry.pairFirst l) =
      (x l - y l) • v)
    (hX : ∀ l : Fin 6, hx l = ε • ∑ k : Fin 6,
      FourCoordinatePhysicalHodgeCoefficients.physicalHodgeCoefficient gram l k • x k)
    (hY : ∀ l : Fin 6, hy l = ε • ∑ k : Fin 6,
      FourCoordinatePhysicalHodgeCoefficients.physicalHodgeCoefficient gram l k • y k)
    (l : Fin 6) :
    (hx l - hy l) • v = ε • ∑ k : Fin 6,
      FourCoordinatePhysicalHodgeCoefficients.physicalHodgeCoefficient gram l k •
        (rows (ASDGeometry.pairFirst k) (ASDGeometry.pairSecond k) -
          rows (ASDGeometry.pairSecond k) (ASDGeometry.pairFirst k)) := by
  rw [hX,hY,← smul_sub,← Finset.sum_sub_distrib,smul_assoc,Finset.sum_smul]
  apply congrArg (fun w : ASDAdjoint.AdjointModel => ε • w)
  apply Finset.sum_congr rfl
  intro k _
  rw [hAlt,← smul_sub,smul_assoc]

/-- Assemble the actual three colors without introducing a weight.
The projected half is canceled by the factor two in the target read. -/
private theorem unweighted_signed_row
    (gram : Matrix (Fin 4) (Fin 4) ℝ) (ε : ℝ)
    (rows : Fin 4 → Fin 4 → ASDAdjoint.AdjointModel)
    (exterior hodge R : Fin 6 → ASDAdjoint.AdjointModel)
    (Y : Fin 4 → Twelve)
    (hY : ∀ k i c,(Y k).ofLp (c,i) = (actualTargetColor (rows k i)).ofLp c)
    (hTrace : (∑ k : Fin 4, ∑ i : Fin 4, gram⁻¹ k i • rows k i) = 0)
    (hExterior : ∀ l : Fin 6, exterior l =
      rows (ASDGeometry.pairFirst l) (ASDGeometry.pairSecond l) -
        rows (ASDGeometry.pairSecond l) (ASDGeometry.pairFirst l))
    (hHodge : ∀ l : Fin 6, hodge l = ε •
      ∑ k : Fin 6, FourCoordinatePhysicalHodgeCoefficients.physicalHodgeCoefficient gram l k •
        (rows (ASDGeometry.pairFirst k) (ASDGeometry.pairSecond k) -
          rows (ASDGeometry.pairSecond k) (ASDGeometry.pairFirst k)))
    (hSource : ∀ l, exterior l + hodge l = R l) :
    (∑ i : Fin 4, signedPrincipal gram ε i (Y i)) =
      (WithLp.toLp 2 (fun r : Fin 3 × Fin 4 =>
        Fin.cases (0 : ℝ) (fun l : Fin 3 =>
          (actualTargetColor (R (pair3 l))).ofLp r.1) r.2) : Twelve) := by
  let color := actualTargetColor.toContinuousLinearEquiv.toContinuousLinearMap
  have hs := same_actual_tensor_trace_and_selfdual_columns_are_the_signed_twelve_row
    color gram ε 1 0 exterior hodge rows Y hY
    ((one_smul ℝ _).trans hTrace.symm)
    (fun l => (one_smul ℝ _).trans (hExterior l))
    (fun l => (one_smul ℝ _).trans (hHodge l))
  rw [← hs]
  apply PiLp.ext
  rintro ⟨c,i⟩
  refine Fin.cases ?_ (fun l => ?_) i
  · change (color ((1 : ℝ) • (0 : ASDAdjoint.AdjointModel))).ofLp c = 0
    rw [one_smul,map_zero]
    rfl
  · change 2 * (color ((1 : ℝ) • ((1/2 : ℝ) •
        (exterior (pair3 l) + hodge (pair3 l))))).ofLp c =
      (color (R (pair3 l))).ofLp c
    rw [one_smul,hSource,map_smul,PiLp.smul_apply,smul_eq_mul]
    ring

theorem the_two_native_axis_rows_give_one_signed_twelve_component_equation :
    ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
      (S : ASDSetup.Raw.{u} disk ν omega) (hGeom : S.GeometryConditions)
      (s : Completion.Surface disk),
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    let C := S.atlas.charts s
    ∀ (z : ASDAdjoint.OffAxisSource (G := S.completion) ν C.chart)
      (L : Model 4 ≃L[ℝ] Model 4),
    let q := ASDAdjoint.coverPoint ν C.chart z
    let gc := actualCoverSmoothMetric ν (S.metricData.surfaceMetrics s)
      (S.metricData.normalConnections s) (hGeom.metric.2.1.2.1 s)
    let e := EuclideanSpace.basisFun (Fin 4) ℝ
    let d := fun i : Fin 4 => ASDAdjoint.coverTangent ν C.chart z (L (e i))
    let g := S.metricData.metric
    let gram := affineCoverGram (CovariantSobolev.metricGram gc z.val) L
    let Tan := TangentSpace (𝓡 4) q
    let F := ASDAdjoint.Fiber S.bundle q
    let b := stdOrthonormalBasis ℝ ASDAdjoint.AdjointModel
    let idx := fun c : Fin 3 => Fin.cast color_dimension.symm c
    ∀ (D : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Tan) F)
      (j : F) (γ : Tan [⋀^Fin 2]→L[ℝ] ℝ) (Y : Fin 4 → Twelve) (ε : ℝ),
      (if 0 < ASDGeometry.orientationForm S.completion q d then (1 : ℝ) else -1) = ε →
      -(∑ i : Fin 4, D ![CovariantSobolev.metricFrame g q i,
        CovariantSobolev.metricFrame g q i]) = 0 →
      (∃ a : Tan [⋀^Fin 2]→L[ℝ] ℝ,
        a + ASDGeometry.hodgeAt S.completion g q a = 0 ∧
        ∀ u v, D ![u,v] - D ![v,u] + γ ![u,v] • j = a ![u,v] • j) →
      (∀ k i : Fin 4, ∀ c : Fin 3, (Y k).ofLp (c,i) =
        b.repr (C.fiberIsometry z (D ![d k,d i])) (idx c)) →
      let R := fun l : Fin 6 =>
        -((γ + ASDGeometry.hodgeAt S.completion g q γ)
          ![d (ASDGeometry.pairFirst l),d (ASDGeometry.pairSecond l)]) • C.fiberIsometry z j
      (∑ i : Fin 4, signedPrincipal gram ε i (Y i)) =
        (WithLp.toLp 2 (fun r : Fin 3 × Fin 4 =>
          Fin.cases (0 : ℝ) (fun l : Fin 3 => b.repr (R (pair3 l)) (idx r.1)) r.2) : Twelve) := by
  intro K disk ν omega S hGeom s
  let _ := S.completion.ambientCharts
  let _ := S.completion.ambientManifold
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  intro C z L q gc e d g gram Tan F b idx D j γ Y ε hSign hDiag hASD hY R
  obtain ⟨a,ha,hDiff⟩ := hASD
  let rows := fun k i : Fin 4 => C.fiberIsometry z (D ![d k,d i])
  let v := C.fiberIsometry z j
  let args := fun l : Fin 6 => ![d (ASDGeometry.pairFirst l),d (ASDGeometry.pairSecond l)]
  let val := fun (w : Tan [⋀^Fin 2]→L[ℝ] ℝ) (l : Fin 6) => w (args l)
  let star := fun (w : Tan [⋀^Fin 2]→L[ℝ] ℝ) =>
    val (ASDGeometry.hodgeAt S.completion g q w)
  let exterior := fun l => (val a l - val γ l) • v
  let hodge := fun l => (star a l - star γ l) • v
  have hRows : ∀ k i c, (Y k).ofLp (c,i) = (actualTargetColor (rows k i)).ofLp c :=
    hY
  have hTrace : (∑ k : Fin 4, ∑ i : Fin 4, gram⁻¹ k i • rows k i) = 0 :=
    affine_trace_zero S hGeom s z L D hDiag
  have hAlt (l : Fin 6) :
      rows (ASDGeometry.pairFirst l) (ASDGeometry.pairSecond l) -
        rows (ASDGeometry.pairSecond l) (ASDGeometry.pairFirst l) = exterior l := by
    let u := d (ASDGeometry.pairFirst l)
    let w := d (ASDGeometry.pairSecond l)
    have h : D ![u,w] - D ![w,u] = a ![u,w] • j - γ ![u,w] • j :=
      eq_sub_iff_add_eq.mpr (hDiff u w)
    change C.fiberIsometry z (D ![u,w]) - C.fiberIsometry z (D ![w,u]) =
      (a ![u,w] - γ ![u,w]) • C.fiberIsometry z j
    rw [← map_sub,h,map_sub,map_smul,map_smul,sub_smul]
  have hStar (w : Tan [⋀^Fin 2]→L[ℝ] ℝ) (l : Fin 6) :
      star w l = ε • ∑ k : Fin 6,
        FourCoordinatePhysicalHodgeCoefficients.physicalHodgeCoefficient gram l k • val w k := by
    rw [← hSign]
    have h := same_original_hodge_has_its_actual_affine_cover_row S hGeom s z L w l
    simpa only [star,val,args,d,e,EuclideanSpace.basisFun_apply] using h
  have hHodge (l : Fin 6) : hodge l = ε •
      ∑ k : Fin 6, FourCoordinatePhysicalHodgeCoefficients.physicalHodgeCoefficient gram l k •
        (rows (ASDGeometry.pairFirst k) (ASDGeometry.pairSecond k) -
          rows (ASDGeometry.pairSecond k) (ASDGeometry.pairFirst k)) :=
    subtract_hodge_rows gram ε (val a) (val γ) (star a) (star γ) v rows
      hAlt (hStar a) (hStar γ) l
  have hSource (l : Fin 6) : exterior l + hodge l = R l := by
    have hAnti : val a l + star a l = 0 :=
      congrArg (fun w : Tan [⋀^Fin 2]→L[ℝ] ℝ => w (args l)) ha
    change (val a l - val γ l) • v + (star a l - star γ l) • v =
      -(val γ l + star γ l) • v
    rw [← add_smul,sub_add_sub_comm,hAnti,zero_sub]
  exact unweighted_signed_row gram ε rows exterior hodge R Y hRows hTrace
    (fun l => (hAlt l).symm) hHodge hSource

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
      (S : ASDSetup.Raw.{u} disk ν omega) (hGeom : S.GeometryConditions)
      (s : Completion.Surface disk),
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    let C := S.atlas.charts s
    ∀ (z : ASDAdjoint.OffAxisSource (G := S.completion) ν C.chart)
      (L : Model 4 ≃L[ℝ] Model 4),
    let q := ASDAdjoint.coverPoint ν C.chart z
    let gc := actualCoverSmoothMetric ν (S.metricData.surfaceMetrics s)
      (S.metricData.normalConnections s) (hGeom.metric.2.1.2.1 s)
    let e := EuclideanSpace.basisFun (Fin 4) ℝ
    let d := fun i : Fin 4 => ASDAdjoint.coverTangent ν C.chart z (L (e i))
    let g := S.metricData.metric
    let gram := affineCoverGram (CovariantSobolev.metricGram gc z.val) L
    let Tan := TangentSpace (𝓡 4) q
    let F := ASDAdjoint.Fiber S.bundle q
    let b := stdOrthonormalBasis ℝ ASDAdjoint.AdjointModel
    let idx := fun c : Fin 3 => Fin.cast color_dimension.symm c
    ∀ (D : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Tan) F)
      (j : F) (γ : Tan [⋀^Fin 2]→L[ℝ] ℝ) (Y : Fin 4 → Twelve) (ε : ℝ),
      (if 0 < ASDGeometry.orientationForm S.completion q d then (1 : ℝ) else -1) = ε →
      -(∑ i : Fin 4, D ![CovariantSobolev.metricFrame g q i,
        CovariantSobolev.metricFrame g q i]) = 0 →
      (∃ a : Tan [⋀^Fin 2]→L[ℝ] ℝ,
        a + ASDGeometry.hodgeAt S.completion g q a = 0 ∧
        ∀ u v, D ![u,v] - D ![v,u] + γ ![u,v] • j = a ![u,v] • j) →
      (∀ k i : Fin 4, ∀ c : Fin 3, (Y k).ofLp (c,i) =
        b.repr (C.fiberIsometry z (D ![d k,d i])) (idx c)) →
      let R := fun l : Fin 6 =>
        -((γ + ASDGeometry.hodgeAt S.completion g q γ)
          ![d (ASDGeometry.pairFirst l),d (ASDGeometry.pairSecond l)]) • C.fiberIsometry z j
      (∑ i : Fin 4, signedPrincipal gram ε i (Y i)) =
        (WithLp.toLp 2 (fun r : Fin 3 × Fin 4 =>
          Fin.cases (0 : ℝ) (fun l : Fin 3 => b.repr (R (pair3 l)) (idx r.1)) r.2) : Twelve) := the_two_native_axis_rows_give_one_signed_twelve_component_equation.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheTwoNativeAxisRowsGiveOneSignedTwelveComponentEquation
