import KnotHolonomy.ContractRevision20261029.ActualBoundaryConeMetric
import KnotHolonomy.ContractRevision20261021.ActualProductEndParallelTime
import KnotHolonomy.ContractRevision20261021.ActualProductEndCoordinateChart

/-! Spatial Levi-Civita comparison on the SAME original physical product end.
The original product metric, actual end map and original patched-cone metric
supply all identities. No product connection or scalar divergence conclusion
is added as an input. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter
open scoped Topology ContDiff Manifold BigOperators

namespace KnotHolonomy.ContractRevision20261029.ActualProductEndSpatialConnection
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 CovariantSobolev
open KnotHolonomy.ContractRevision20261020
open NativeProductEndFields NativeProductEndInverse NativeProductEndSmoothOneForm
open NativeEndTranslation NativeEndParameterGeometry NativeCovariantCalculus
open KnotHolonomy.ContractRevision20261021
open ActualProductEndTimeField ActualProductEndParallelTime ActualProductEndCoordinateChart
open ActualBoundaryConeMetric PositiveWeightSupply

variable {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d)
  (nu : ℕ) (D : ASDGeometry.MetricData G) (hD : ASDGeometry.MetricConditions G nu D)
  (side : Bool) (anchor : physicalEndOpen G side)

abbrev actualBoundarySpatialLift
    (X : (x : KnotHolonomy.Family.KnotComplement.Complement (ASDGeometry.endKnot (K := K) side)) →
      TangentSpace (𝓡 3) x) :=
  nativeProductEndPushforward G side anchor (fun p => (X p.1,0))

theorem actualBoundarySpatialLift_atPoint
    (X : (x : KnotHolonomy.Family.KnotComplement.Complement (ASDGeometry.endKnot (K := K) side)) →
      TangentSpace (𝓡 3) x) (p : NativeEndProduct K side) :
    actualBoundarySpatialLift G side anchor X (nativeProductEndPoint G side p) =
      mfderiv Completion.ambientEndModel (𝓡 4) (nativeProductEndPoint G side) p (X p.1,0) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  exact nativeProductEndPushforward_atPoint G side anchor (fun r => (X r.1,0)) p

include hD in
theorem actualBoundarySpatialLift_metric
    (X Y : (x : KnotHolonomy.Family.KnotComplement.Complement (ASDGeometry.endKnot (K := K) side)) →
      TangentSpace (𝓡 3) x)
    (p : NativeEndProduct K side) (ht : 1 < p.2.val) :
    D.metric.tensor (nativeProductEndPoint G side p)
      (actualBoundarySpatialLift G side anchor X (nativeProductEndPoint G side p))
      (actualBoundarySpatialLift G side anchor Y (nativeProductEndPoint G side p)) =
      patchedConeInner (ASDGeometry.endKnot (K := K) side) (nu : ℝ) p.1 (X p.1) (Y p.1) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  rw [actualBoundarySpatialLift_atPoint,actualBoundarySpatialLift_atPoint,
    nativeProductEndPoint_metric G nu D hD side p ht]
  simp only [zero_mul,zero_add]

include hD in
/-- Differentiate the SAME actual product metric, rather than postulating a
product Levi-Civita connection. -/
theorem actualBoundarySpatialLift_metric_directional
    (X Y Z : (x : KnotHolonomy.Family.KnotComplement.Complement (ASDGeometry.endKnot (K := K) side)) →
      TangentSpace (𝓡 3) x)
    (hY : ContMDiff (𝓡 3) (𝓡 3).tangent ∞
      (fun x => (⟨x,Y x⟩ : TangentBundle (𝓡 3) _)))
    (hZ : ContMDiff (𝓡 3) (𝓡 3).tangent ∞
      (fun x => (⟨x,Z x⟩ : TangentBundle (𝓡 3) _)))
    (p : NativeEndProduct K side) (ht : 1 < p.2.val) :
    mvfderiv (𝓡 4) (fun q => D.metric.tensor q
      (actualBoundarySpatialLift G side anchor Y q) (actualBoundarySpatialLift G side anchor Z q))
      (nativeProductEndPoint G side p)
      (actualBoundarySpatialLift G side anchor X (nativeProductEndPoint G side p)) =
    mvfderiv (𝓡 3) (fun x => patchedConeInner (ASDGeometry.endKnot (K := K) side)
      (nu : ℝ) x (Y x) (Z x)) p.1 (X p.1) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  let q := nativeProductEndPoint G side p
  let L := actualBoundarySpatialLift G side anchor
  let f := fun r => D.metric.tensor r (L Y r) (L Z r)
  let c := fun x => patchedConeInner (ASDGeometry.endKnot (K := K) side) (nu : ℝ) x (Y x) (Z x)
  have hq : q.val ∈ actualEndOpen G side := ⟨(p.1.val,p.2),rfl⟩
  have hLY := nativeProductEndPushforward_contMDiffAt G side anchor _
    (nativeProductEndLeftLift_contMDiff side Y hY) q hq
  have hLZ := nativeProductEndPushforward_contMDiffAt G side anchor _
    (nativeProductEndLeftLift_contMDiff side Z hZ) q hq
  have hf : MDifferentiableAt (𝓡 4) 𝓘(ℝ,ℝ) f q :=
    (nativeMetricPair_contMDiffAt D.metric (L Y) (L Z) q hLY hLZ).mdifferentiableAt (by simp)
  have hc : MDifferentiableAt (𝓡 3) 𝓘(ℝ,ℝ) c p.1 :=
    (actualBoundaryConePair_contMDiffAt _ (nu : ℝ) Y Z p.1 (hY p.1) (hZ p.1)).mdifferentiableAt (by simp)
  have htime : ∀ᶠ r : NativeEndProduct K side in 𝓝 p, 1 < r.2.val :=
    ((continuous_subtype_val.comp continuous_snd).continuousAt).eventually (isOpen_Ioi.mem_nhds ht)
  have he : f ∘ nativeProductEndPoint G side =ᶠ[𝓝 p] c ∘ Prod.fst := by
    filter_upwards [htime] with r hr
    exact actualBoundarySpatialLift_metric G nu D hD side anchor Y Z r hr
  have hd : mvfderiv Completion.ambientEndModel (f ∘ nativeProductEndPoint G side) p =
      mvfderiv Completion.ambientEndModel (c ∘ Prod.fst) p := he.mfderiv_eq
  have hv := congrArg (fun A => A (X p.1,0)) hd
  rw [mvfderiv_comp_apply p hf
    ((nativeProductEndPoint_contMDiff G side p).mdifferentiableAt (by simp)),
    mvfderiv_comp_apply p hc mdifferentiableAt_fst,mfderiv_fst] at hv
  change _ = mvfderiv (𝓡 3) c p.1 (X p.1) at hv
  rw [actualBoundarySpatialLift_atPoint]
  exact hv

include hD in
theorem actualBoundarySpatialLift_bracket_metric
    (X Y Z : (x : KnotHolonomy.Family.KnotComplement.Complement (ASDGeometry.endKnot (K := K) side)) →
      TangentSpace (𝓡 3) x)
    (hX : ContMDiff (𝓡 3) (𝓡 3).tangent ∞
      (fun x => (⟨x,X x⟩ : TangentBundle (𝓡 3) _)))
    (hY : ContMDiff (𝓡 3) (𝓡 3).tangent ∞
      (fun x => (⟨x,Y x⟩ : TangentBundle (𝓡 3) _)))
    (p : NativeEndProduct K side) (ht : 1 < p.2.val) :
    D.metric.tensor (nativeProductEndPoint G side p)
      (_root_.VectorField.mlieBracket (𝓡 4)
        (actualBoundarySpatialLift G side anchor X) (actualBoundarySpatialLift G side anchor Y)
        (nativeProductEndPoint G side p))
      (actualBoundarySpatialLift G side anchor Z (nativeProductEndPoint G side p)) =
    patchedConeInner (ASDGeometry.endKnot (K := K) side) (nu : ℝ) p.1
      (_root_.VectorField.mlieBracket (𝓡 3) X Y p.1) (Z p.1) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  rw [nativeProductEndLeftPushforward_mlieBracket G side anchor X Y hX hY p,
    actualBoundarySpatialLift_atPoint,nativeProductEndPoint_metric G nu D hD side p ht]
  simp only [zero_mul,zero_add]

include hD in
/-- The spatial pairings of the original four-dimensional LC derivative
are exactly those of the original three-dimensional patched-cone derivative. -/
theorem actualProductEnd_spatialLC_pairing
    (X Y Z : (x : KnotHolonomy.Family.KnotComplement.Complement (ASDGeometry.endKnot (K := K) side)) →
      TangentSpace (𝓡 3) x)
    (hX : ContMDiff (𝓡 3) (𝓡 3).tangent ∞
      (fun x => (⟨x,X x⟩ : TangentBundle (𝓡 3) _)))
    (hY : ContMDiff (𝓡 3) (𝓡 3).tangent ∞
      (fun x => (⟨x,Y x⟩ : TangentBundle (𝓡 3) _)))
    (hZ : ContMDiff (𝓡 3) (𝓡 3).tangent ∞
      (fun x => (⟨x,Z x⟩ : TangentBundle (𝓡 3) _)))
    (p : NativeEndProduct K side) (ht : 1 < p.2.val) :
    D.metric.tensor (nativeProductEndPoint G side p)
      (leviCivitaFormula D.metric
        (actualBoundarySpatialLift G side anchor Y) (actualBoundarySpatialLift G side anchor X)
        (nativeProductEndPoint G side p))
      (actualBoundarySpatialLift G side anchor Z (nativeProductEndPoint G side p)) =
    patchedConeInner (ASDGeometry.endKnot (K := K) side) (nu : ℝ) p.1
      (leviCivitaFormula (actualBoundaryConeMetric _ (Nat.cast_ne_zero.mpr hD.1.ne')) Y X p.1) (Z p.1) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  let q := nativeProductEndPoint G side p
  let L := actualBoundarySpatialLift G side anchor
  have hq : q.val ∈ actualEndOpen G side := ⟨(p.1.val,p.2),rfl⟩
  have hs (W : (x : KnotHolonomy.Family.KnotComplement.Complement (ASDGeometry.endKnot (K := K) side)) →
      TangentSpace (𝓡 3) x)
      (hW : ContMDiff (𝓡 3) (𝓡 3).tangent ∞
        (fun x => (⟨x,W x⟩ : TangentBundle (𝓡 3) _))) :=
    nativeProductEndPushforward_contMDiffAt G side anchor _
      (nativeProductEndLeftLift_contMDiff side W hW) q hq
  have h4 := nativeLeviCivita_koszul D.metric q (L X) (L Y) (L Z) (hs X hX) (hs Y hY) (hs Z hZ)
  have h3 := nativeLeviCivita_koszul
    (actualBoundaryConeMetric _ (Nat.cast_ne_zero.mpr hD.1.ne')) p.1 X Y Z (hX p.1) (hY p.1) (hZ p.1)
  have he : nativeKoszulScalar D.metric (L X) (L Y) (L Z) q =
      nativeKoszulScalar (actualBoundaryConeMetric _ (Nat.cast_ne_zero.mpr hD.1.ne')) X Y Z p.1 := by
    unfold nativeKoszulScalar
    rw [actualBoundarySpatialLift_metric_directional G nu D hD side anchor X Y Z hY hZ p ht,
      actualBoundarySpatialLift_metric_directional G nu D hD side anchor Y X Z hX hZ p ht,
      actualBoundarySpatialLift_metric_directional G nu D hD side anchor Z X Y hX hY p ht,
      actualBoundarySpatialLift_bracket_metric G nu D hD side anchor X Y Z hX hY p ht,
      actualBoundarySpatialLift_bracket_metric G nu D hD side anchor Y Z X hY hZ p ht,
      actualBoundarySpatialLift_bracket_metric G nu D hD side anchor Z X Y hZ hX p ht]
    rfl
  rw [he] at h4
  rw [actualBoundaryConeMetric_tensor] at h3
  exact mul_left_cancel₀ (by norm_num : (2 : ℝ) ≠ 0) (h4.trans h3.symm)

#print axioms actualBoundarySpatialLift_metric_directional
#print axioms actualProductEnd_spatialLC_pairing
end KnotHolonomy.ContractRevision20261029.ActualProductEndSpatialConnection
end
