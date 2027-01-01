import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21OutgoingEndDomain
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21PositiveNormalWindingProduct
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21FullChartDomain
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21EndBoundaryCurve
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21FullChartPosting
open KnotHolonomy.FullContracts20261013 ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261020 PositiveWeightSupply NativeEndParameterGeometry
open GG13 GG14 GG17 GG21PositiveAxisPoint GG21OutgoingEndDomain GG21PositiveNormalWinding

open GG21FullChartDomain
universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (anchor : Circle)

def chartRadius : ℝ := Classical.choose (exists_full_chart_product_radius S anchor)
theorem chartRadius_pos : 0<chartRadius S anchor :=
  (Classical.choose_spec (exists_full_chart_product_radius S anchor)).1
abbrev ActualProduct := ProductNormalChart (tangentBase S anchor) (chartRadius S anchor) (chartRadius S anchor)

def productCoordinates (q : ActualProduct S anchor) : Model 4 := fullCoordinates (q.1.val,q.2.val)

theorem productCoordinates_continuous : Continuous (productCoordinates S anchor) :=
  fullCoordinates_continuous.comp ((continuous_subtype_val.comp continuous_fst).prodMk
    (continuous_subtype_val.comp continuous_snd))

theorem productCoordinates_domain (q : ActualProduct S anchor) :
    productCoordinates S anchor q ∈ (S.atlas.charts (positiveAxisSurface (d:=d) anchor)).chart.chart.source ∧
    (S.atlas.charts (positiveAxisSurface (d:=d) anchor)).chart.chart (productCoordinates S anchor q) ∈
      actualEndOpen S.completion true :=
  (Classical.choose_spec (exists_full_chart_product_radius S anchor)).2
    (q.1.val,q.2.val) q.1.property q.2.property.1

def physicalPosting : C(ActualProduct S anchor,Complement S.completion) where
  toFun q := ⟨(S.atlas.charts (positiveAxisSurface (d:=d) anchor)).chart.chart
    (productCoordinates S anchor q),by
      intro hs
      have hz := ((S.atlas.charts (positiveAxisSurface (d:=d) anchor)).chart.surface_iff
        (productCoordinates S anchor q) (productCoordinates_domain S anchor q).1).mp hs
      have hn := (normalProjection_eq_zero_iff (productCoordinates S anchor q)).mpr hz
      change normalProjection (fullCoordinates (q.1.val,q.2.val))=0 at hn
      rw [fullCoordinates_normal] at hn
      exact q.2.property.2 (complexToNative.injective (hn.trans (map_zero complexToNative).symm))⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply continuous_iff_continuousAt.mpr
    intro q
    exact ((S.atlas.charts (positiveAxisSurface (d:=d) anchor)).chart.chart.continuousOn.continuousAt
      ((S.atlas.charts (positiveAxisSurface (d:=d) anchor)).chart.chart.open_source.mem_nhds
        (productCoordinates_domain S anchor q).1)).comp (productCoordinates_continuous S anchor).continuousAt

/-- Actual original endBoundary posting of the genuine full punctured chart;
the full product ball domain is constructed internally above. -/
def boundaryPosting (a0 : physicalEndOpen S.completion true) :
    C(ActualProduct S anchor,KnotHolonomy.Family.KnotComplement.Complement (endKnot (K:=K) true)) where
  toFun q := endBoundary S.completion true a0 (physicalPosting S anchor q)
  continuous_toFun := by
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    apply continuous_iff_continuousAt.mpr
    intro q
    exact (endBoundary_contMDiffAt S.completion true a0 (physicalPosting S anchor q)
      (productCoordinates_domain S anchor q).2).continuousAt.comp (physicalPosting S anchor).continuous.continuousAt

theorem boundaryPosting_readback (a0 : physicalEndOpen S.completion true) (q : ActualProduct S anchor) :
    boundaryPosting S anchor a0 q = endBoundary S.completion true a0
      ⟨(S.atlas.charts (positiveAxisSurface (d:=d) anchor)).chart.chart
        (fullCoordinates (q.1.val,q.2.val)),(physicalPosting S anchor q).property⟩ := rfl
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21FullChartPosting
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21FullChartPosting.physicalPosting
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21FullChartPosting.boundaryPosting
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21FullChartPosting.boundaryPosting_readback
