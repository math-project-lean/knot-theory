import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13NativeEndChart
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13FundamentalCalculus
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold Matrix.Norms.Elementwise
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13FundamentalRegularity
open KnotHolonomy.FullContracts20261013 ASDSectors
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ContractRevision20261020
open NativeEndParameterGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13NativeEndChart
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Analysis.SU2AngularConnection
universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega)

theorem original_boundary_coordinatePullback_smooth (side : Bool)
    (g : Model 4 → KnotHolonomy.Family.KnotComplement.Complement
      (ASDGeometry.endKnot (K := K) side)) (U : Set (Model 4)) (hU : IsOpen U)
    (hg : ContMDiffOn (𝓡 4) (𝓡 3) ∞ g U) :
    ContDiffOn ℝ ∞ (coordinatePullback (𝓡 3) (S.boundary side).val g) U := by
  apply contDiffOn_clm_apply.mpr
  intro v
  have hs : ContMDiff (𝓡 4) (𝓡 4).tangent ∞
      (fun x : Model 4 => (⟨x, v⟩ : TangentBundle (𝓡 4) (Model 4))) :=
    contMDiff_vectorSpace_iff_contDiff.mpr contDiff_const
  have ht := hg.contMDiffOn_tangentMapWithin (m := ∞) (by simp) hU.uniqueMDiffOn
  have hc := ht.comp hs.contMDiffOn (by intro x hx; exact hx)
  have hb := (S.boundary side).property.2
  have he := hb.comp_contMDiffOn hc
  apply contMDiffOn_iff_contDiffOn.mp
  apply he.congr
  intro x hx
  have hd := mfderivWithin_eq_mfderiv (hU.uniqueMDiffOn x hx)
    (((hg x hx).contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp))
  symm
  change (S.boundary side).val (g x) ((mfderivWithin (𝓡 4) (𝓡 3) g U x) v) = _
  rw [hd, coordinatePullback_apply]
  rfl

theorem original_native_end_coefficient_smooth (side : Bool)
    (anchor : physicalEndOpen S.completion side)
    (q : ASDGeometry.Complement S.completion) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    ContDiffOn ℝ ∞ (coordinatePullback (𝓡 3) (S.boundary side).val
      (nativeEndChartBoundary S side anchor q)) (nativeEndChartDomain S side q) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  exact original_boundary_coordinatePullback_smooth S side _ _
    (nativeEndChartDomain_open S side q) (nativeEndChartBoundary_smooth S side anchor q)
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13FundamentalRegularity
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13FundamentalRegularity.original_boundary_coordinatePullback_smooth
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13FundamentalRegularity.original_native_end_coefficient_smooth
