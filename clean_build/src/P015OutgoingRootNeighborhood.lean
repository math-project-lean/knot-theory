import P015OutgoingRootPath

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
open SourceCapFilledTubeDiffeomorph SourceActualCapNativeChartReadout
open SourceActualCapNativeBoundaryGerm SourceActualCapBoundaryTube
open KnotHolonomy.Dots.SharedGeometry

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
variable (R : CapMetricRootData x d n)

/-- The actual open domain on which the original root and native full chart
can be used together. Every condition concerns the published source or target. -/
def outgoingRootValid (p : CapSurface x) :
    Set (CollarNormalSource x d × CapCollarSource x d) :=
  {z | z.1 ∈ R.root.source ∧ (z.2,(R.root z.1).2) ∈ R.root.target ∧
    (outgoingRootMove x d n R z).1 ∈ R.baseSet ∧
    capCollarParameter x d (outgoingRootMove x d n R z).1 ∈ capSmoothSurfaceOpen x d p ∧
    (outgoingRootMove x d n R z).2 ∈ capSmoothNormalDisk x d}

theorem outgoingRootValid_isOpen (p : CapSurface x) :
    IsOpen (outgoingRootValid x d n R p) := by
  rw [isOpen_iff_mem_nhds]
  intro z hz
  have hr : ContinuousAt (fun z : CollarNormalSource x d × CapCollarSource x d => R.root z.1) z :=
    (R.root.contMDiffOn_toFun.contMDiffAt (R.root.open_source.mem_nhds hz.1)).continuousAt.comp
      continuousAt_fst
  have hm := (outgoingRootMove_smoothAt x d n R z hz.1 hz.2.1).continuousAt
  have h₁ : ∀ᶠ y in 𝓝 z, y.1 ∈ R.root.source :=
    continuousAt_fst.preimage_mem_nhds (R.root.open_source.mem_nhds hz.1)
  have h₂ : ∀ᶠ y in 𝓝 z, (y.2,(R.root y.1).2) ∈ R.root.target :=
    (continuousAt_snd.prodMk hr.snd).preimage_mem_nhds (R.root.open_target.mem_nhds hz.2.1)
  have h₃ : ∀ᶠ y in 𝓝 z, (outgoingRootMove x d n R y).1 ∈ R.baseSet :=
    hm.fst.preimage_mem_nhds (R.baseSet_open.mem_nhds hz.2.2.1)
  have hbase := (capCollarParameter_smooth x d).continuous.continuousAt.comp hm.fst
  have h₄ : ∀ᶠ y in 𝓝 z,
      capCollarParameter x d (outgoingRootMove x d n R y).1 ∈ capSmoothSurfaceOpen x d p :=
    hbase.preimage_mem_nhds ((capSmoothSurfaceOpen x d p).isOpen.mem_nhds hz.2.2.2.1)
  have h₅ : ∀ᶠ y in 𝓝 z, (outgoingRootMove x d n R y).2 ∈ capSmoothNormalDisk x d :=
    hm.snd.preimage_mem_nhds ((capSmoothNormalDisk x d).isOpen.mem_nhds hz.2.2.2.2)
  exact h₁.and (h₂.and (h₃.and (h₄.and h₅)))

theorem outgoingRootValid_same (p : CapSurface x) (w : CollarNormalSource x d)
    (hR : w.1 ∈ R.baseSet) (hb : capCollarParameter x d w.1 ∈ capSmoothSurfaceOpen x d p)
    (hv : w.2 ∈ capSmoothNormalDisk x d) :
    (w,w.1) ∈ outgoingRootValid x d n R p := by
  have hs := R.source_on (show w ∈ R.baseSet ×ˢ univ from ⟨hR,mem_univ _⟩)
  have ht : (w.1,(R.root w).2) ∈ R.root.target := R.target_on ⟨hR,mem_univ _⟩
  exact ⟨hs,ht,by simpa only [outgoingRootMove_same x d n R w hR] using hR,
    by simpa only [outgoingRootMove_same x d n R w hR] using hb,
    by simpa only [outgoingRootMove_same x d n R w hR] using hv⟩

def outgoingRootPathInput
    (z : unitInterval × (CollarNormalSource x d × CapCollarTime x d)) :
    CollarNormalSource x d × CapCollarSource x d :=
  (z.2.1,outgoingRootTimePath x d z.2.1.1.1 z.2.2 z.1)

theorem outgoingRootPathInput_continuous : Continuous (outgoingRootPathInput x d) := by
  unfold outgoingRootPathInput outgoingRootTimePath
  simp only [ContinuousMap.coe_mk]
  fun_prop

/-- Compactness of the whole physical time segment gives a genuine open
source neighborhood. This eliminates the pointwise path-window premises;
the chosen root, normal coordinate and native cap chart stay unchanged. -/
theorem outgoingRootPath_exists_open (p : CapSurface x) (w : CollarNormalSource x d)
    (hR : w.1 ∈ R.baseSet) (hzero : w.1.2.val = 0)
    (hb : capCollarParameter x d w.1 ∈ capSmoothSurfaceOpen x d p)
    (hv : w.2 ∈ capSmoothNormalDisk x d) :
    ∃ V : Set (CollarNormalSource x d × CapCollarTime x d), IsOpen V ∧ (w,w.1.2) ∈ V ∧
      ∀ z ∈ V, ∀ t : unitInterval,
        (z.1,outgoingRootTimePath x d z.1.1.1 z.2 t) ∈ outgoingRootValid x d n R p := by
  have hconst (t : unitInterval) : outgoingRootPathInput x d (t,(w,w.1.2)) = (w,w.1) := by
    refine Prod.ext rfl ?_
    refine Prod.ext rfl ?_
    apply Subtype.ext
    change (t : ℝ) * w.1.2.val = w.1.2.val
    rw [hzero,mul_zero]
  have hsub : (univ : Set unitInterval) ×ˢ {(w,w.1.2)} ⊆
      outgoingRootPathInput x d ⁻¹' outgoingRootValid x d n R p := by
    rintro ⟨t,z⟩ ⟨_,rfl⟩
    rw [mem_preimage,hconst]
    exact outgoingRootValid_same x d n R p w hR hb hv
  obtain ⟨U,V,_,hV,hU,hpoint,hUV⟩ := generalized_tube_lemma isCompact_univ isCompact_singleton
    ((outgoingRootValid_isOpen x d n R p).preimage (outgoingRootPathInput_continuous x d)) hsub
  refine ⟨V,hV,hpoint (mem_singleton _),?_⟩
  intro z hz t
  exact hUV (show (t,z) ∈ U ×ˢ V from ⟨hU (mem_univ t),hz⟩)

theorem outgoingRootPath_exists_window (p : CapSurface x) (w : CollarNormalSource x d)
    (hR : w.1 ∈ R.baseSet) (hzero : w.1.2.val = 0)
    (hb : capCollarParameter x d w.1 ∈ capSmoothSurfaceOpen x d p)
    (hv : w.2 ∈ capSmoothNormalDisk x d) :
    ∃ W : Set (CollarNormalSource x d), ∃ δ : ℝ, IsOpen W ∧ w ∈ W ∧ 0 < δ ∧
      ∀ v ∈ W, ∀ s : CapCollarTime x d, s.val < δ → ∀ t : unitInterval,
        (v,outgoingRootTimePath x d v.1.1 s t) ∈ outgoingRootValid x d n R p := by
  obtain ⟨V,hV,hw,hpath⟩ := outgoingRootPath_exists_open x d n R p w hR hzero hb hv
  obtain ⟨δ,hδ,hball⟩ := Metric.isOpen_iff.mp hV (w,w.1.2) hw
  refine ⟨Metric.ball w δ,δ,Metric.isOpen_ball,Metric.mem_ball_self hδ,hδ,?_⟩
  intro v hv s hs t
  apply hpath (v,s) (hball ?_) t
  change max (dist v w) (dist s w.1.2) < δ
  refine max_lt hv ?_
  change |s.val - w.1.2.val| < δ
  rw [hzero,sub_zero,abs_of_nonneg s.property.1]
  exact hs

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG41Original
