import KnotHolonomy.ContractRevision20261109.SourceCapAmbientSphereMetric

/-! Smoothness on the actual punctured common collar is obtained from
the original product metric identity and original patched boundary metric.
No arbitrary smoothness of the cap projection across its axis is used. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold Filter Topology Metric Bundle
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261109.SourceCapAmbientSphereSmooth
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013
open KnotHolonomy.FullContracts20261013.FloerObjects KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Dots.Development.SphereIntegration
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapNormalCharts
open SourceCapCommonCollarExtension SourceCapPuncturedSpherePhysical SourceCapAmbientSphereMetric
open SourceCapFilledChartedSpace SourceCapFilledSmoothManifold SourceCapBranchedCarrier
open SourceActualCapCollarMetric SourceActualCapMetricCalculus

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
variable {omega : ℝ} (S : ASDSetup.Raw d.disk n omega) (hS : S.GeometryConditions)

include hS in
theorem capAmbientSphereTensor_quadratic_smooth (k : Circle) :
    letI := capFilledChartedSpace x d n hn
    letI := capFilledIsManifold x d n hn
    ContMDiffOn (𝓡∂ 4).tangent 𝓘(ℝ,ℝ) ∞
      (fun z : TangentBundle (𝓡∂ 4) (CapFilledCarrier x d n) =>
        capAmbientSphereTensor x d n hn S k z.proj z.2 z.2)
      {z | z.proj ∈ capPuncturedSphereOpen x d n} := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  let U := capPuncturedSphereOpen x d n
  have hf := capExtendedSphereProduct_smoothOn x d n hn k
  have hfs : ContMDiffOn (𝓡∂ 4) (𝓡 3) ∞
      (fun y => (capExtendedSphereProduct x d n hn k y).1) U :=
    contMDiff_fst.comp_contMDiffOn hf
  have hft : ContMDiffOn (𝓡∂ 4) 𝓘(ℝ,ℝ) ∞
      (fun y => (capExtendedSphereProduct x d n hn k y).2) U :=
    contMDiff_snd.comp_contMDiffOn hf
  have hs := (patchedConeInner_quadratic_contMDiff d.representative (n : ℝ)).comp_contMDiffOn
    (hfs.contMDiffOn_tangentMapWithin (m := ∞) (by simp) U.isOpen.uniqueMDiffOn)
  have ht := positiveTime_velocity_smooth.comp_contMDiffOn
    (hft.contMDiffOn_tangentMapWithin (m := ∞) (by simp) U.isOpen.uniqueMDiffOn)
  apply ((ht.mul ht).add hs).congr
  intro z hz
  have hDs := tangentMapWithin_eq_tangentMap (U.isOpen.uniqueMDiffOn z.proj hz)
    (((hfs z.proj hz).contMDiffAt (U.isOpen.mem_nhds hz)).mdifferentiableAt (by simp))
  have hDt := tangentMapWithin_eq_tangentMap (U.isOpen.uniqueMDiffOn z.proj hz)
    (((hft z.proj hz).contMDiffAt (U.isOpen.mem_nhds hz)).mdifferentiableAt (by simp))
  let tv : ℝ := (tangentMapWithin (𝓡∂ 4) 𝓘(ℝ,ℝ)
    (fun y => (capExtendedSphereProduct x d n hn k y).2) U z).2
  change capAmbientSphereTensor x d n hn S k z.proj z.2 z.2 =
    tv *
    tv +
      patchedConeInner d.representative (n : ℝ)
        (tangentMapWithin (𝓡∂ 4) (𝓡 3) (fun y => (capExtendedSphereProduct x d n hn k y).1) U z).proj
        (tangentMapWithin (𝓡∂ 4) (𝓡 3) (fun y => (capExtendedSphereProduct x d n hn k y).1) U z).2
        (tangentMapWithin (𝓡∂ 4) (𝓡 3) (fun y => (capExtendedSphereProduct x d n hn k y).1) U z).2
  dsimp only [tv]
  rw [hDs,hDt]
  exact capAmbientSphereTensor_product x d n hn S hS k z.proj hz z.2 z.2

#print axioms capAmbientSphereTensor_quadratic_smooth
end KnotHolonomy.ContractRevision20261109.SourceCapAmbientSphereSmooth
