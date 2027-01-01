import KnotHolonomy.ContractRevision20261029.ActualProductEndSpatialConnection

/-! Actual vector equality for the original product-end LC derivative.
Both metrics and the end map are the original ones. The zero temporal
component follows from the proved parallel actual time field; the spatial
components follow from the actual Koszul comparison. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter
open scoped Topology ContDiff Manifold BigOperators

namespace KnotHolonomy.ContractRevision20261029.ActualProductEndSpatialSplitting
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 CovariantSobolev
open KnotHolonomy.ContractRevision20261020
open NativeProductEndFields NativeProductEndInverse NativeProductEndSmoothOneForm
open NativeEndTranslation NativeEndParameterGeometry NativeCovariantCalculus
open NativeProductEndTangentBasis
open KnotHolonomy.ContractRevision20261021
open ActualProductEndTimeField ActualProductEndParallelTime ActualProductEndCoordinateChart
open ActualBoundaryConeMetric ActualProductEndSpatialConnection PositiveWeightSupply

variable {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d)
  (nu : ℕ) (D : ASDGeometry.MetricData G) (hD : ASDGeometry.MetricConditions G nu D)
  (side : Bool) (anchor : physicalEndOpen G side)

include hD in
theorem actualBoundarySpatialLift_time_metric_germ
    (Y : (x : KnotHolonomy.Family.KnotComplement.Complement (ASDGeometry.endKnot (K := K) side)) →
      TangentSpace (𝓡 3) x)
    (p : NativeEndProduct K side) (ht : 1 < p.2.val) :
    (fun q => D.metric.tensor q (actualBoundarySpatialLift G side anchor Y q)
      (actualOutwardTimeField G side anchor q)) =ᶠ[𝓝 (nativeProductEndPoint G side p)]
        (fun _ => (0 : ℝ)) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  let q := nativeProductEndPoint G side p
  have hq : q.val ∈ actualEndOpen G side := ⟨(p.1.val,p.2),rfl⟩
  have hrange : ∀ᶠ r : ASDGeometry.Complement G in 𝓝 q,
      r.val ∈ actualEndOpen G side := (physicalEndOpen G side).isOpen.mem_nhds hq
  have htq : 1 < actualComplementTime G q := by
    have hh : actualComplementTime G (nativeProductEndPoint G side p) = p.2.val :=
      actualComplementTime_endPoint G side (p.1.val,p.2) _
    exact hh.symm ▸ ht
  have htime : ∀ᶠ r in 𝓝 q, 1 < actualComplementTime G r :=
    (actualComplementTime_continuous G).continuousAt.eventually (isOpen_Ioi.mem_nhds htq)
  filter_upwards [hrange,htime] with r hr hrt
  let pr := nativeProductEndParameter G side anchor r
  have hpoint : nativeProductEndPoint G side pr = r :=
    nativeProductEndPoint_parameter G side anchor r hr
  have htr : 1 < pr.2.val := by
    have hh : actualComplementTime G (nativeProductEndPoint G side pr) = pr.2.val :=
      actualComplementTime_endPoint G side (pr.1.val,pr.2) _
    rw [hpoint] at hh
    rwa [hh] at hrt
  rw [← hpoint,D.metric.symmetric]
  change D.metric.tensor (nativeProductEndPoint G side pr)
    (actualOutwardTimeField G side anchor (nativeProductEndPoint G side pr))
    (nativeProductEndPushforward G side anchor (fun z => (Y z.1,0))
      (nativeProductEndPoint G side pr)) = 0
  rw [nativeProductEndPushforward_atPoint]
  exact actualOutwardTime_metric_pair G D hD side anchor pr htr (Y pr.1,0)

include hD in
theorem actualProductEnd_spatialLC_time_pair_zero
    (X Y : (x : KnotHolonomy.Family.KnotComplement.Complement (ASDGeometry.endKnot (K := K) side)) →
      TangentSpace (𝓡 3) x)
    (hY : ContMDiff (𝓡 3) (𝓡 3).tangent ∞
      (fun x => (⟨x,Y x⟩ : TangentBundle (𝓡 3) _)))
    (p : NativeEndProduct K side) (ht : 1 < p.2.val) :
    D.metric.tensor (nativeProductEndPoint G side p)
      (leviCivitaFormula D.metric (actualBoundarySpatialLift G side anchor Y)
        (actualBoundarySpatialLift G side anchor X) (nativeProductEndPoint G side p))
      (actualOutwardTimeField G side anchor (nativeProductEndPoint G side p)) = 0 := by
  letI := G.ambientCharts; letI := G.ambientManifold
  let q := nativeProductEndPoint G side p
  let L := actualBoundarySpatialLift G side anchor
  let T := actualOutwardTimeField G side anchor
  have hq : q.val ∈ actualEndOpen G side := ⟨(p.1.val,p.2),rfl⟩
  have hLY := nativeProductEndPushforward_contMDiffAt G side anchor _
    (nativeProductEndLeftLift_contMDiff side Y hY) q hq
  have hT := actualOutwardTimeField_contMDiffAt G side anchor q hq
  have hk := nativeLeviCivita_metricCompatibility D.metric q (L X) (L Y) T hLY hT
  have hd : mvfderiv (𝓡 4) (fun r => D.metric.tensor r (L Y r) (T r)) q (L X q) = 0 := by
    have he := actualBoundarySpatialLift_time_metric_germ G nu D hD side anchor Y p ht
    unfold mvfderiv
    rw [he.mfderiv_eq,mfderiv_const]
    simp only [ContinuousLinearMap.comp_zero,ContinuousLinearMap.zero_apply]
  rw [hd,actualOutwardTime_parallel G nu (1 : Circle) side anchor D hD p ht (L X),
    map_zero,add_zero] at hk
  exact hk.symm

/-- Positive original metric separates two actual physical vectors using
one genuine spanning basis. This adds no equation to the physical setup. -/
private theorem metric_ext_basis {n : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Model n) M] [IsManifold (𝓡 n) ∞ M]
    (g : SmoothMetric (n := n) M) (q : M)
    (b : Module.Basis (Fin n) ℝ (TangentSpace (𝓡 n) q))
    (v w : TangentSpace (𝓡 n) q)
    (h : ∀ i, g.tensor q v (b i) = g.tensor q w (b i)) : v = w := by
  have hzero (i : Fin n) : g.tensor q (v-w) (b i) = 0 := by
    simp only [map_sub,ContinuousLinearMap.sub_apply,h i,sub_self]
  have hself : g.tensor q (v-w) (v-w) = 0 := by
    calc
      _ = g.tensor q (v-w) (∑ i : Fin n, b.repr (v-w) i • b i) := by rw [b.sum_repr]
      _ = 0 := by simp only [map_sum,map_smul,hzero,smul_zero,Finset.sum_const_zero]
  apply sub_eq_zero.mp
  by_contra hn
  have hp := g.positive q (v-w) hn
  linarith

include hD in
/-- The SAME original four-dimensional LC derivative is the actual pushforward
of the SAME patched-cone LC derivative, with temporal component zero. -/
theorem actualProductEnd_spatialLC
    (X Y : (x : KnotHolonomy.Family.KnotComplement.Complement (ASDGeometry.endKnot (K := K) side)) →
      TangentSpace (𝓡 3) x)
    (hX : ContMDiff (𝓡 3) (𝓡 3).tangent ∞
      (fun x => (⟨x,X x⟩ : TangentBundle (𝓡 3) _)))
    (hY : ContMDiff (𝓡 3) (𝓡 3).tangent ∞
      (fun x => (⟨x,Y x⟩ : TangentBundle (𝓡 3) _)))
    (p : NativeEndProduct K side) (ht : 1 < p.2.val) :
    leviCivitaFormula D.metric (actualBoundarySpatialLift G side anchor Y)
      (actualBoundarySpatialLift G side anchor X) (nativeProductEndPoint G side p) =
    mfderiv Completion.ambientEndModel (𝓡 4) (nativeProductEndPoint G side) p
      (leviCivitaFormula (actualBoundaryConeMetric _ (Nat.cast_ne_zero.mpr hD.1.ne')) Y X p.1,0) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  let q := nativeProductEndPoint G side p
  let L := actualBoundarySpatialLift G side anchor
  let z₀ : Circle := 1
  let hp := (nativeOpenEnd_offAxis_iff G side (p.1.val,p.2)).mpr p.1.property
  let b : Module.Basis (Fin 4) ℝ (TangentSpace (𝓡 4) q) :=
    actualProductEndTangentBasis G nu z₀ side (p.1.val,p.2) hp D hD ht
  let W := leviCivitaFormula (actualBoundaryConeMetric _ (Nat.cast_ne_zero.mpr hD.1.ne')) Y X p.1
  apply metric_ext_basis D.metric q b
  intro i
  have he (j : Fin 4) : b j = actualParallelEndFrame G nu z₀ side anchor j q :=
    (actualProductEndTangentBasis_apply G nu z₀ side (p.1.val,p.2) hp D hD ht j).trans
      (actualParallelEndFrame_atPoint G nu z₀ side anchor p j).symm
  rw [he i]
  refine Fin.cases ?_ (fun j => ?_) i
  · change D.metric.tensor q (leviCivitaFormula D.metric (L Y) (L X) q)
        (actualOutwardTimeField G side anchor q) =
      D.metric.tensor q
        (mfderiv Completion.ambientEndModel (𝓡 4) (nativeProductEndPoint G side) p (W,0))
        (actualOutwardTimeField G side anchor q)
    rw [actualProductEnd_spatialLC_time_pair_zero G nu D hD side anchor X Y hY p ht,
      D.metric.symmetric]
    exact (actualOutwardTime_metric_pair G D hD side anchor p ht (W,0)).symm
  · let Z := fun x => patchedConeFrame (ASDGeometry.endKnot (K := K) side) (nu : ℝ) z₀ x j
    have hZ := patchedConeFrame_contMDiff (ASDGeometry.endKnot (K := K) side)
      (Nat.cast_ne_zero.mpr hD.1.ne') z₀ j
    change D.metric.tensor q (leviCivitaFormula D.metric (L Y) (L X) q) (L Z q) =
      D.metric.tensor q
        (mfderiv Completion.ambientEndModel (𝓡 4) (nativeProductEndPoint G side) p (W,0)) (L Z q)
    rw [actualProductEnd_spatialLC_pairing G nu D hD side anchor X Y Z hX hY hZ p ht]
    have hm := nativeProductEndPoint_metric G nu D hD side p ht (W,0) (Z p.1,0)
    simp only [zero_mul,zero_add] at hm
    have heval := congrArg (fun v : TangentSpace (𝓡 4) q => D.metric.tensor q
      (mfderiv Completion.ambientEndModel (𝓡 4) (nativeProductEndPoint G side) p (W,0)) v)
      (actualBoundarySpatialLift_atPoint G side anchor Z p)
    exact (heval.trans hm).symm

#print axioms actualProductEnd_spatialLC_time_pair_zero
#print axioms actualProductEnd_spatialLC
end KnotHolonomy.ContractRevision20261029.ActualProductEndSpatialSplitting
end
