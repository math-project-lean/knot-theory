import P015OutgoingNativeRegion

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG41Original
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open SourceActualSeifertCap SourceActualCapNormalCharts SourceCapBranchedCarrier
open SourceActualCapIntrinsicCollar SourceActualCapBoundaryNormalTrivialization
open SourceActualCapNativeRootMetric SourceCapBoundaryRootData SourceCapNativeTubeDiffeomorph
open SourceCapFilledTubeDiffeomorph SourceActualCapNativeChartReadout SourceCapFilledChartedSpace
open SourceActualCapNativeBoundaryGerm SourceActualCapBoundaryTube
open SourceSphereBoundaryDifferential
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone
open KnotHolonomy.Family.KnotTubeMap

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
variable (R : CapMetricRootData x d n) (p : CapSurface x) (a₀ : CapSmoothFullDomain x d p)

def outgoingRootZeroInput (w : CollarNormalSource x d) :
    CollarNormalSource x d × CapCollarSource x d := (w,collarZero x d w.1.1)

theorem outgoingRootZeroInput_smooth :
    ContMDiff CollarNormalModel (CollarNormalModel.prod CapCollarModel) ∞
      (outgoingRootZeroInput x d) :=
  contMDiff_id.prodMk (contMDiff_fst.fst.prodMk contMDiff_const)

def outgoingRootZeroOpen : TopologicalSpace.Opens (CollarNormalSource x d) :=
  ⟨outgoingRootZeroInput x d ⁻¹' outgoingRootValid x d n R p,
    (outgoingRootValid_isOpen x d n R p).preimage (outgoingRootZeroInput_smooth x d).continuous⟩

/-- Reset the actual original cap collar time, leaving the same original root
normal coordinate fixed, and read the resulting literal full GG25 boundary. -/
def outgoingRootZeroBoundary (w : outgoingRootZeroOpen x d n R p) : OutgoingBoundary x d n := by
  refine ⟨(outgoingRootMoveCap x d n R p a₀ (outgoingRootZeroInput x d w.val),
    tubeMap d.representative (w.val.1.1,coverMap n (R.root w.val).2)),?_⟩
  have h := outgoingRootMoveCap_projection x d n R p a₀ (outgoingRootZeroInput x d w.val)
    w.property.2.1 w.property.2.2.1 w.property.2.2.2.1 w.property.2.2.2.2
  exact h.trans (capBoundaryTube_time_zero x d _)

theorem outgoingRootZeroBoundary_cap_smooth :
    letI := capFilledChartedSpace x d n hn
    ContMDiff CollarNormalModel (modelWithCornersEuclideanHalfSpace 4) ∞
      (fun w : outgoingRootZeroOpen x d n R p => (outgoingRootZeroBoundary x d n R p a₀ w).val.1) := by
  letI := capFilledChartedSpace x d n hn
  intro w
  change ContMDiffAt CollarNormalModel (modelWithCornersEuclideanHalfSpace 4) ∞
    (fun w : outgoingRootZeroOpen x d n R p =>
      outgoingRootMoveCap x d n R p a₀ (outgoingRootZeroInput x d w.val)) w
  have h₁ : ContMDiffAt (CollarNormalModel.prod CapCollarModel)
      (modelWithCornersEuclideanHalfSpace 4) ∞ (outgoingRootMoveCap x d n R p a₀)
      (outgoingRootZeroInput x d w.val) :=
    outgoingRootMoveCap_smoothAt x d n R hn p a₀ _ w.property.1 w.property.2.1
      w.property.2.2.2.1 w.property.2.2.2.2
  have h₂ : ContMDiffAt CollarNormalModel (CollarNormalModel.prod CapCollarModel) ∞
      (fun w : outgoingRootZeroOpen x d n R p => outgoingRootZeroInput x d w.val) w :=
    (outgoingRootZeroInput_smooth x d).contMDiffAt.comp w contMDiff_subtype_val.contMDiffAt
  exact h₁.comp (f := fun w : outgoingRootZeroOpen x d n R p => outgoingRootZeroInput x d w.val) w h₂

theorem outgoingRootZeroBoundary_smooth :
    letI := outgoingBoundaryChartedSpace x d n hn
    ContMDiff CollarNormalModel (modelWithCornersSelf ℝ (Fin 3 → ℝ)) ∞
      (outgoingRootZeroBoundary x d n R p a₀) := by
  letI := outgoingBoundaryChartedSpace x d n hn
  letI := capFilledChartedSpace x d n hn
  let f : outgoingRootZeroOpen x d n R p → GC01.actualBoundary x d n hn :=
    fun w => (outgoingBoundaryHomeomorph x d n hn).symm (outgoingRootZeroBoundary x d n R p a₀ w)
  have hc : ContMDiff CollarNormalModel (modelWithCornersEuclideanHalfSpace 4) ∞ (fun w => (f w).val) := by
    change ContMDiff CollarNormalModel (modelWithCornersEuclideanHalfSpace 4) ∞
      (fun w => ((outgoingBoundaryHomeomorph x d n hn).symm (outgoingRootZeroBoundary x d n R p a₀ w)).val)
    simpa only [outgoingBoundaryHomeomorph,
      GG40OriginalCollar.gc01ActualBoundaryOriginalGG25Homeomorph_symm_cap] using
        outgoingRootZeroBoundary_cap_smooth x d n hn R p a₀
  have h := outgoingBoundary_factor_smooth x d n hn CollarNormalModel f hc
  simpa only [f,Homeomorph.apply_symm_apply] using h

theorem outgoingRootMove_back (w : CollarNormalSource x d) (q : CapCollarSource x d)
    (hw : w.1 ∈ R.baseSet) (ht : (q,(R.root w).2) ∈ R.root.target) :
    outgoingRootMove x d n R (outgoingRootMove x d n R (w,q),w.1) = w := by
  change R.root.symm (w.1,(R.root (outgoingRootMove x d n R (w,q))).2) = w
  rw [outgoingRootMove_normal x d n R (w,q) ht]
  have he : (w.1,(R.root w).2) = R.root w := Prod.ext (R.base_eq w.1 hw w.2).symm rfl
  rw [he]
  exact R.root.left_inv (R.source_on ⟨hw,mem_univ _⟩)

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG41Original
