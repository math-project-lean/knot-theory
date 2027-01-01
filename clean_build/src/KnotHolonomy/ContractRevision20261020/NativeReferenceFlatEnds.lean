import KnotHolonomy.ContractRevision20261020.NativeEndChartCalculus
import KnotHolonomy.ContractRevision20261020.NativeTwoSlotAlgebra

/-! The SAME original reference curvature vanishes on the actual flat
product tails. This follows from the literal EndReferenceCondition and
the actual boundary IsFlat predicate through one common physical chart
and one common family of genuine global smooth test fields. -/
noncomputable section
open Set Function Bundle Manifold Filter
open scoped Topology Manifold ContDiff BigOperators Matrix Matrix.Norms.Elementwise
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 200000

namespace KnotHolonomy.ContractRevision20261020.NativeReferenceFlatEnds
open KnotHolonomy.FullContracts20261013 ASDSectors ASDAdjoint
open NativeEndReferenceCalculus NativeEndFrameRegularity NativeEndParameterGeometry
open NativeEndMatrixColumn NativeMatrixCartanCalculus NativeBoundaryPullbackRegularity
open NativeEndChartCalculus NativeCovariantCalculus NativeGlobalChartFields PositiveWeightSupply
open NativeFlatBoundaryCurvature NativeCurvatureUniqueness NativeTwoSlotAlgebra
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Dots.Development.BoundaryTransport
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry

attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology

universe u
variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
  (E : FramedSU2Bundle.{u} d G)
  (B : ASDReference.BoundaryConnections (K := K))
  (A : ASDConfiguration.SmoothSU2Connection E)
  (hA : ASDReference.EndReferenceCondition E B A)

include hA in
theorem originalFlatEnd_nativeCartan_zero
    (side : Bool)
    (hB : KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement.IsFlat (B side))
    (q : ASDGeometry.Complement G) (hq : q.val ∈ actualEndOpen G side)
    (ht : 1 < actualAttachedTime d q.val)
    (X : Fin 4 → ASDConfiguration.VectorField (G := G))
    (hX : ∀ i, ASDConfiguration.SmoothVectorField (X i))
    (hGerm : by
      letI := G.ambientCharts; letI := G.ambientManifold
      exact ∀ᶠ x in 𝓝 q, ∀ i, X i x = nativeFixedChartField q i x)
    (s : ASDConfiguration.Section E) (hs : ASDConfiguration.SmoothSection E s)
    (i j : Fin 4) :
    ASDClosedGraph.nativeCurvatureAction E A.val.val (X i) (X j) s q = 0 := by
  letI := G.ambientCharts; letI := G.ambientManifold
  let anchor : physicalEndOpen G side := ⟨q,hq⟩
  let z₀ : Model 4 := extChartAt (𝓡 4) q q
  have hz₀ : z₀ ∈ (extChartAt (𝓡 4) q).target := mem_extChartAt_target q
  have hq₀ : (extChartAt (𝓡 4) q).symm z₀ = q :=
    (extChartAt (𝓡 4) q).left_inv (mem_extChartAt_source q)
  have hinv := ((contMDiffWithinAt_extChartAt_symm_target (I := 𝓡 4) (n := ∞)
    q hz₀).contMDiffAt ((isOpen_extChartAt_target q).mem_nhds hz₀)).continuousAt
  have hinv' : Tendsto (extChartAt (𝓡 4) q).symm (𝓝 z₀) (𝓝 q) := by
    change Tendsto (extChartAt (𝓡 4) q).symm (𝓝 z₀)
      (𝓝 ((extChartAt (𝓡 4) q).symm z₀)) at hinv
    rw [hq₀] at hinv
    exact hinv
  have hend : ∀ᶠ x : ASDGeometry.Complement G in 𝓝 q,
      x.val ∈ actualEndOpen G side := (physicalEndOpen G side).isOpen.mem_nhds hq
  have htime : ∀ᶠ x : ASDGeometry.Complement G in 𝓝 q,
      1 < actualAttachedTime d x.val :=
    (isOpen_lt continuous_const ((actualAttachedTime_continuous d).comp continuous_subtype_val)).mem_nhds ht
  have htargetN : ∀ᶠ z in 𝓝 z₀, z ∈ (extChartAt (𝓡 4) q).target :=
    (isOpen_extChartAt_target q).mem_nhds hz₀
  have hpre := htargetN.and
    (hinv'.eventually (hend.and (htime.and hGerm)))
  obtain ⟨U,hUsub,hUopen,hzU⟩ := mem_nhds_iff.mp hpre
  have htarget (z : Model 4) (hz : z ∈ U) : z ∈ (extChartAt (𝓡 4) q).target :=
    (hUsub hz).1
  have hendU (z : Model 4) (hz : z ∈ U) :
      ((extChartAt (𝓡 4) q).symm z).val ∈ actualEndOpen G side := (hUsub hz).2.1
  have htimeU (z : Model 4) (hz : z ∈ U) :
      1 < actualAttachedTime d ((extChartAt (𝓡 4) q).symm z).val := (hUsub hz).2.2.1
  have hfield (z : Model 4) (hz : z ∈ U) (k : Fin 4) :
      X k ((extChartAt (𝓡 4) q).symm z) = chartFrame q z k :=
    ((hUsub hz).2.2.2 k).trans (nativeFixedChartField_on_chart q z (htarget z hz) k)
  let Γ := endChartConnection (G := G) B side anchor q
  let f := endChartSection E side q s
  have hf := endChartSection_contDiffAt E side q s hs z₀ hz₀ (by simpa only [hq₀] using hq)
  have hboundary : ContMDiffOn 𝓘(ℝ,Model 4) (𝓡 3) ∞
      (endChartBoundary (G := G) side anchor q) U := by
    intro z hz
    exact (endChartBoundary_contMDiffAt side anchor q z (htarget z hz) (hendU z hz)).contMDiffWithinAt
  have hΓ : DifferentiableAt ℝ Γ z₀ :=
    originalBoundary_coordinatePullback_differentiableAt (B side)
      (endChartBoundary (G := G) side anchor q) U hUopen hboundary z₀ hzU
  have hflat : matrixFormCurvature Γ z₀
      (EuclideanSpace.basisFun (Fin 4) ℝ i) (EuclideanSpace.basisFun (Fin 4) ℝ j) = 0 :=
    originalFlatBoundary_coordinatePullback_curvature (B side) hB
      (endChartBoundary (G := G) side anchor q) U hUopen hboundary z₀ hzU _ _
  have hpull (t : ASDConfiguration.Section E) (hts : ASDConfiguration.SmoothSection E t)
      (k : Fin 4) :
      matrixDirection Γ (endChartSection E side q t) (EuclideanSpace.basisFun (Fin 4) ℝ k)
        =ᶠ[𝓝 z₀] endChartSection E side q (fun x => A.val.val t x (X k x)) := by
    filter_upwards [hUopen.mem_nhds hzU] with z hz
    rw [endChartDirection_originalConnection E B A hA side anchor q t hts z
      (htarget z hz) (hendU z hz) (htimeU z hz) k]
    change firstColumn (ASDReference.endCoefficient E side ((extChartAt (𝓡 4) q).symm z)
        (A.val.val t ((extChartAt (𝓡 4) q).symm z) (chartFrame q z k))) =
      firstColumn (ASDReference.endCoefficient E side ((extChartAt (𝓡 4) q).symm z)
        (A.val.val t ((extChartAt (𝓡 4) q).symm z) (X k ((extChartAt (𝓡 4) q).symm z))))
    rw [hfield z hz k]
  let sᵢ : ASDConfiguration.Section E := fun x => A.val.val s x (X i x)
  let sⱼ : ASDConfiguration.Section E := fun x => A.val.val s x (X j x)
  have hsᵢ : ASDConfiguration.SmoothSection E sᵢ :=
    originalCovariantContraction_smooth E A.val s hs (X i) (hX i)
  have hsⱼ : ASDConfiguration.SmoothSection E sⱼ :=
    originalCovariantContraction_smooth E A.val s hs (X j) (hX j)
  have hcart := matrixDirection_Cartan Γ f z₀
    (EuclideanSpace.basisFun (Fin 4) ℝ i) (EuclideanSpace.basisFun (Fin 4) ℝ j) hf hΓ
  rw [hflat, zero_mul,
    matrixDirection_congr Γ _ _ _ z₀ (hpull s hs j),
    matrixDirection_congr Γ _ _ _ z₀ (hpull s hs i),
    (hpull sⱼ hsⱼ i).eq_of_nhds, (hpull sᵢ hsᵢ j).eq_of_nhds] at hcart
  let L : E.Fiber q →L[ℝ] Matrix2 := firstColumn.comp (endCoefficientLinear E side q)
  have hL (v : E.Fiber q) : L v = firstColumn (ASDReference.endCoefficient E side q v) := by
    dsimp only [L]
    rw [ContinuousLinearMap.comp_apply, endCoefficientLinear_apply E side q hq v]
  have hLi : Injective L := by
    intro v w hvw
    apply endCoefficient_injective E side q hq
    apply firstColumn_injective
    simpa only [hL] using hvw
  have haction : L (ASDClosedGraph.nativeCurvatureAction E A.val.val (X i) (X j) s q) = 0 := by
    rw [ASDClosedGraph.nativeCurvatureAction,
      globalFixedChartFields_bracket_zero q X hGerm i j, map_zero, sub_zero,
      map_sub, hL, hL]
    have hpoint (t : ASDConfiguration.Section E) :
        firstColumn (ASDReference.endCoefficient E side ((extChartAt (𝓡 4) q).symm z₀)
          (t ((extChartAt (𝓡 4) q).symm z₀))) =
        firstColumn (ASDReference.endCoefficient E side q (t q)) :=
      congrArg (fun x => firstColumn (ASDReference.endCoefficient E side x (t x))) hq₀
    dsimp only [endChartSection] at hcart
    rw [hpoint (fun x => A.val.val sⱼ x (X i x)),
      hpoint (fun x => A.val.val sᵢ x (X j x))] at hcart
    simpa only [sᵢ, sⱼ] using hcart
  apply hLi
  rw [map_zero]
  exact haction

include hA in
/-- Every value of the SAME represented original curvature is zero on
the literal product end beyond outward time one. -/
theorem originalReferenceCurvature_flatEnd
    (Fref : ASDClosedGraph.TwoForm E)
    (hFref : ASDClosedGraph.CurvatureRepresents E A.val.val Fref)
    (side : Bool)
    (hB : KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement.IsFlat (B side))
    (q : ASDGeometry.Complement G) (hq : q.val ∈ actualEndOpen G side)
    (ht : 1 < actualAttachedTime d q.val) : Fref q = 0 := by
  letI := G.ambientCharts; letI := G.ambientManifold
  obtain ⟨X,hX,hGerm⟩ := exists_globalFixedChartFields (n := 4) q
  have hzero (i j : Fin 4) : Fref q ![X i q,X j q] = 0 := by
    apply Subtype.ext
    apply ContinuousLinearMap.ext
    intro v
    obtain ⟨s,hs,hsq⟩ := smoothOriginalSection_value_exists E q v
    have h := originalFlatEnd_nativeCartan_zero E B A hA side hB q hq ht X hX hGerm s hs i j
    rw [hFref (X i) (X j) s (hX i) (hX j) hs q, hsq] at h
    exact h
  have hframe (i j : Fin 4) :
      Fref q ![nativeFixedChartField q i q,nativeFixedChartField q j q] = 0 := by
    have hXq : ∀ k, X k q = nativeFixedChartField q k q := mem_of_mem_nhds hGerm
    rw [← hXq i, ← hXq j]
    exact hzero i j
  apply ContinuousAlternatingMap.ext
  intro v
  change Fref q v = 0
  rw [← fin_two_eta v]
  rw [tangent_eq_sum_fixedChartFields q q (mem_extChartAt_source q) (v 0),
    tangent_eq_sum_fixedChartFields q q (mem_extChartAt_source q) (v 1)]
  let c (w : TangentSpace (𝓡 4) q) : Model 4 :=
    (NormedSpace.fromTangentSpace (𝕜 := ℝ) (extChartAt (𝓡 4) q q))
      (mfderiv (𝓡 4) 𝓘(ℝ,Model 4) (extChartAt (𝓡 4) q) q w)
  change (Fref q).toContinuousMultilinearMap.toMultilinearMap
    ![∑ i : Fin 4, c (v 0) i • nativeFixedChartField q i q,
      ∑ i : Fin 4, c (v 1) i • nativeFixedChartField q i q] = 0
  rw [twoSlot_sum (TangentSpace (𝓡 4) q) (Fiber E q)
    (Fref q).toContinuousMultilinearMap.toMultilinearMap (c (v 0)) (c (v 1))
    (fun i => nativeFixedChartField q i q)]
  have hframe' (i j : Fin 4) :
      (Fref q).toMultilinearMap
        ![nativeFixedChartField q i q,nativeFixedChartField q j q] = 0 := hframe i j
  simp only [hframe', smul_zero, Finset.sum_const_zero]

#print axioms originalFlatEnd_nativeCartan_zero
#print axioms originalReferenceCurvature_flatEnd

end KnotHolonomy.ContractRevision20261020.NativeReferenceFlatEnds
