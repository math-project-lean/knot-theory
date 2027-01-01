import P015OutgoingNativeInverse

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG41Original
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open SourceActualCapIntrinsicCollar SourceActualCapBoundaryNormalTrivialization
open SourceCapBoundaryRootData SourceCapNativeTubeDiffeomorph SourceActualCapNormalCharts
open SourceCapFilledTubeDiffeomorph SourceCapFilledChartedSpace SourceActualCapNativeChartReadout
open KnotHolonomy.ContractRevision20261110.SourceActualCapAttachment

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
variable (R : CapMetricRootData x d n) (p : CapSurface x) (a₀ : CapSmoothFullDomain x d p)
variable (W : Set (CollarNormalSource x d)) (hW : IsOpen W)
variable (δ : ℝ) (hδ : δ ≤ capCollarWidth x d) (haδ : δ ≤ capAttachmentWidth x d)
variable (hpath : ∀ v ∈ W, ∀ s : CapCollarTime x d, s.val < δ → ∀ t : unitInterval,
  (v,outgoingRootTimePath x d v.1.1 s t) ∈ outgoingRootValid x d n R p)

def outgoingNativeSmallCapForward (z : OutgoingNativeSmallSource x d n hn R p a₀ W hW δ) :
    outgoingNativeSmallCapOpen x d n hn R p a₀ W hW δ haδ :=
  ⟨outgoingNativeSmallCapMap x d n hn R p a₀ W hW δ haδ z,⟨z,rfl⟩⟩

def outgoingNativeSmallCapInverse
    (c : outgoingNativeSmallCapOpen x d n hn R p a₀ W hW δ haδ) :
    OutgoingNativeSmallSource x d n hn R p a₀ W hW δ := by
  refine (⟨outgoingNativeSmallCapBoundary x d n hn R p a₀ W hW δ hδ haδ hpath c,?_⟩,
    ⟨outgoingNativeSmallCapClock x d n hn R p a₀ W hW δ hδ haδ hpath c,?_⟩)
  · obtain ⟨z,hz⟩ := c.property
    rw [outgoingNativeSmallCapBoundary_value x d n hn R p a₀ W hW δ hδ haδ hpath c z hz]
    exact z.1.property
  · obtain ⟨z,hz⟩ := c.property
    rw [outgoingNativeSmallCapClock_value x d n hn R p a₀ W hW δ hδ haδ hpath c z hz]
    exact z.2.property

theorem outgoingNativeSmallCapInverse_value
    (c : outgoingNativeSmallCapOpen x d n hn R p a₀ W hW δ haδ)
    (z : OutgoingNativeSmallSource x d n hn R p a₀ W hW δ)
    (hz : outgoingNativeSmallCapMap x d n hn R p a₀ W hW δ haδ z = c.val) :
    outgoingNativeSmallCapInverse x d n hn R p a₀ W hW δ hδ haδ hpath c = z := by
  apply Prod.ext
  · exact Subtype.ext (outgoingNativeSmallCapBoundary_value x d n hn R p a₀ W hW δ hδ haδ hpath c z hz)
  · exact Subtype.ext (outgoingNativeSmallCapClock_value x d n hn R p a₀ W hW δ hδ haδ hpath c z hz)

theorem outgoingNativeSmallCapInverse_smooth :
    letI := capFilledChartedSpace x d n hn
    letI := outgoingBoundaryChartedSpace x d n hn
    ContMDiff (modelWithCornersEuclideanHalfSpace 4)
      ((modelWithCornersSelf ℝ (Fin 3 → ℝ)).prod (modelWithCornersSelf ℝ ℝ)) ∞
      (outgoingNativeSmallCapInverse x d n hn R p a₀ W hW δ hδ haδ hpath) := by
  letI := capFilledChartedSpace x d n hn
  letI := outgoingBoundaryChartedSpace x d n hn
  have hb : ContMDiff (modelWithCornersEuclideanHalfSpace 4) (modelWithCornersSelf ℝ (Fin 3 → ℝ)) ∞
      (fun c => (outgoingNativeSmallCapInverse x d n hn R p a₀ W hW δ hδ haδ hpath c).1) := by
    apply (ContMDiff.subtypeVal_comp_iff (outgoingNativeBoundaryOpen x d n hn R p a₀ W hW) _).mp
    exact outgoingNativeSmallCapBoundary_smooth x d n hn R p a₀ W hW δ hδ haδ hpath
  have ht : ContMDiff (modelWithCornersEuclideanHalfSpace 4) (modelWithCornersSelf ℝ ℝ) ∞
      (fun c => (outgoingNativeSmallCapInverse x d n hn R p a₀ W hW δ hδ haδ hpath c).2) := by
    apply (ContMDiff.subtypeVal_comp_iff (outgoingSmallTime δ) _).mp
    exact outgoingNativeSmallCapClock_smooth x d n hn R p a₀ W hW δ hδ haδ hpath
  exact hb.prodMk ht

/-- An actual diffeomorphism to the original native cap atlas on a proved open
image. Both maps retain the original q and the physical attachment clock s. -/
def outgoingNativeSmallCapDiffeomorph :
    letI := capFilledChartedSpace x d n hn
    letI := outgoingBoundaryChartedSpace x d n hn
    Diffeomorph ((modelWithCornersSelf ℝ (Fin 3 → ℝ)).prod (modelWithCornersSelf ℝ ℝ))
      (modelWithCornersEuclideanHalfSpace 4)
      (OutgoingNativeSmallSource x d n hn R p a₀ W hW δ)
      (outgoingNativeSmallCapOpen x d n hn R p a₀ W hW δ haδ) ∞ := by
  letI := capFilledChartedSpace x d n hn
  letI := outgoingBoundaryChartedSpace x d n hn
  refine {
    toEquiv := {
      toFun := outgoingNativeSmallCapForward x d n hn R p a₀ W hW δ haδ
      invFun := outgoingNativeSmallCapInverse x d n hn R p a₀ W hW δ hδ haδ hpath
      left_inv := ?_
      right_inv := ?_ }
    contMDiff_toFun := ?_
    contMDiff_invFun := outgoingNativeSmallCapInverse_smooth x d n hn R p a₀ W hW δ hδ haδ hpath }
  · intro z
    exact outgoingNativeSmallCapInverse_value x d n hn R p a₀ W hW δ hδ haδ hpath _ z rfl
  · intro c
    obtain ⟨z,hz⟩ := c.property
    rw [outgoingNativeSmallCapInverse_value x d n hn R p a₀ W hW δ hδ haδ hpath c z hz]
    exact Subtype.ext hz
  · apply (ContMDiff.subtypeVal_comp_iff (outgoingNativeSmallCapOpen x d n hn R p a₀ W hW δ haδ) _).mp
    exact outgoingNativeSmallProduct_cap_smooth x d n hn R p a₀ W hW δ hδ haδ hpath

def outgoingNativeSmallCapToFull
    (c : outgoingNativeSmallCapOpen x d n hn R p a₀ W hW δ haδ) : outgoingFilledCapCollarOpen x d n := by
  refine ⟨c.val,?_⟩
  obtain ⟨z,hz⟩ := c.property
  rw [← hz]
  exact (outgoingFullCapHomeomorph x d n hn
    (outgoingNativeSmallProduct x d n hn R p a₀ W hW δ haδ z)).property

theorem outgoingNativeSmallCapInverse_is_fullInverse
    (c : outgoingNativeSmallCapOpen x d n hn R p a₀ W hW δ haδ) :
    (outgoingFullCapHomeomorph x d n hn).symm
        (outgoingNativeSmallCapToFull x d n hn R p a₀ W hW δ haδ c) =
      outgoingNativeSmallProduct x d n hn R p a₀ W hW δ haδ
        (outgoingNativeSmallCapInverse x d n hn R p a₀ W hW δ hδ haδ hpath c) := by
  obtain ⟨z,hz⟩ := c.property
  rw [outgoingNativeSmallCapInverse_value x d n hn R p a₀ W hW δ hδ haδ hpath c z hz]
  apply (outgoingFullCapHomeomorph x d n hn).injective
  rw [Homeomorph.apply_symm_apply]
  exact Subtype.ext hz.symm

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG41Original
