import P015OutgoingRootShift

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
open SourceActualCapNativeBoundaryGerm SourceActualCapBoundaryTube SourceActualCapSphereCoordinates
open SourceSphereBoundaryDifferential
open KnotHolonomy.ContractRevision20261110.SourceActualCapAttachment
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
variable (R : CapMetricRootData x d n)

theorem outgoingRootMoveCap_projection (p : CapSurface x) (a₀ : CapSmoothFullDomain x d p)
    (z : CollarNormalSource x d × CapCollarSource x d)
    (ht : (z.2,(R.root z.1).2) ∈ R.root.target)
    (hR : (outgoingRootMove x d n R z).1 ∈ R.baseSet)
    (hb : capCollarParameter x d (outgoingRootMove x d n R z).1 ∈ capSmoothSurfaceOpen x d p)
    (hnorm : (outgoingRootMove x d n R z).2 ∈ capSmoothNormalDisk x d) :
    (capBranchedProjection x d n (outgoingRootMoveCap x d n R p a₀ z)).val =
      capBoundaryTube x d ((z.2.1, coverMap n (R.root z.1).2), z.2.2.val) := by
  let a := outgoingRootMoveCoordinates x d n R p a₀ z
  have hav := outgoingRootMoveCoordinates_value x d n R p a₀ z hb hnorm
  have h1 : a.1.val = capCollarParameter x d (outgoingRootMove x d n R z).1 := congrArg Prod.fst hav
  have h2 : a.2.val = (outgoingRootMove x d n R z).2 := congrArg Prod.snd hav
  have hs : (outgoingRootMove x d n R z).1 ∈ (capIntrinsicCollar x d).source := by
    change (outgoingRootMove x d n R z).1.2.val < capCollarWidth x d
    exact (R.depth hR).trans (capNativeCollarWidth_lt x d)
  have ha : a.1.val ∈ capIntrinsicCollarRegion x d := by
    rw [h1]
    exact (capIntrinsicCollar x d).map_source hs
  change (capBranchedProjection x d n (capFullChartMap x d n p a)).val = _
  rw [capFilledChart_collar_projection x d n p a ha, h1, h2, capIntrinsicCollarInverse_left]
  rw [R.projection_eq _ hR]
  rw [outgoingRootMove_normal x d n R z ht, outgoingRootMove_base x d n R z ht hR]

theorem outgoingRootMoveCap_same (p : CapSurface x) (a₀ a : CapSmoothFullDomain x d p)
    (ha : a.1.val ∈ capIntrinsicCollarRegion x d)
    (hR : capIntrinsicCollarInverse x d a.1.val ∈ R.baseSet) :
    outgoingRootMoveCap x d n R p a₀
      ((capIntrinsicCollarInverse x d a.1.val,a.2.val),capIntrinsicCollarInverse x d a.1.val) =
      capFullChartMap x d n p a := by
  have hm := outgoingRootMove_same x d n R
    (capIntrinsicCollarInverse x d a.1.val,a.2.val) hR
  have hb : capCollarParameter x d (outgoingRootMove x d n R
      ((capIntrinsicCollarInverse x d a.1.val,a.2.val),capIntrinsicCollarInverse x d a.1.val)).1 ∈
        capSmoothSurfaceOpen x d p := by
    rw [hm]
    simpa only [capIntrinsicCollarInverse_right x d a.1.val ha] using a.1.property
  have hnrm : (outgoingRootMove x d n R
      ((capIntrinsicCollarInverse x d a.1.val,a.2.val),capIntrinsicCollarInverse x d a.1.val)).2 ∈
        capSmoothNormalDisk x d := by simpa only [hm] using a.2.property
  unfold outgoingRootMoveCap
  apply congrArg (capFullChartMap x d n p)
  have hv := outgoingRootMoveCoordinates_value x d n R p a₀
    ((capIntrinsicCollarInverse x d a.1.val,a.2.val),capIntrinsicCollarInverse x d a.1.val) hb hnrm
  rw [hm] at hv
  simp only [capIntrinsicCollarInverse_right x d a.1.val ha] at hv
  exact Prod.ext (Subtype.ext (congrArg Prod.fst hv)) (Subtype.ext (congrArg Prod.snd hv))

def outgoingRootTimePath (k : Circle) (s : CapCollarTime x d) : C(unitInterval, CapCollarSource x d) :=
  ⟨fun t => (k, ⟨(t : ℝ) * s.val, mul_nonneg t.property.1 s.property.1,
    (mul_le_of_le_one_left s.property.1 t.property.2).trans s.property.2⟩), by fun_prop⟩

@[simp] theorem outgoingRootTimePath_zero (k : Circle) (s : CapCollarTime x d) :
    outgoingRootTimePath x d k s 0 = collarZero x d k := by
  refine Prod.ext ?_ ?_
  · rfl
  · apply Subtype.ext
    simp [outgoingRootTimePath, collarZero]

@[simp] theorem outgoingRootTimePath_one (k : Circle) (s : CapCollarTime x d) :
    outgoingRootTimePath x d k s 1 = (k,s) := by
  refine Prod.ext ?_ ?_
  · rfl
  · apply Subtype.ext
    simp [outgoingRootTimePath]

theorem outgoingRootMoveCap_path_continuous (hn : 0 < n) (p : CapSurface x) (a₀ : CapSmoothFullDomain x d p)
    (w : CollarNormalSource x d) (s : CapCollarTime x d)
    (hs : w ∈ R.root.source)
    (ht : ∀ t, (outgoingRootTimePath x d w.1.1 s t,(R.root w).2) ∈ R.root.target)
    (hb : ∀ t, capCollarParameter x d (outgoingRootMove x d n R (w,outgoingRootTimePath x d w.1.1 s t)).1 ∈
      capSmoothSurfaceOpen x d p)
    (hnorm : ∀ t, (outgoingRootMove x d n R (w,outgoingRootTimePath x d w.1.1 s t)).2 ∈ capSmoothNormalDisk x d) :
    Continuous (fun t : unitInterval => outgoingRootMoveCap x d n R p a₀ (w,outgoingRootTimePath x d w.1.1 s t)) := by
  letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
  apply continuous_iff_continuousAt.mpr
  intro t
  have h₁ : ContinuousAt (outgoingRootMoveCap x d n R p a₀)
      (w,outgoingRootTimePath x d w.1.1 s t) :=
    (outgoingRootMoveCap_smoothAt x d n R hn p a₀ _ hs (ht t) (hb t) (hnorm t)).continuousAt
  have h₂ : ContinuousAt (fun t : unitInterval => (w,outgoingRootTimePath x d w.1.1 s t)) t :=
    (continuous_const.prodMk (outgoingRootTimePath x d w.1.1 s).continuous).continuousAt
  have h₃ := h₁.comp (f := fun t : unitInterval => (w,outgoingRootTimePath x d w.1.1 s t)) h₂
  exact h₃

/-- The actual native root expression agrees with the full original graph
on every genuine source window where the whole original time segment stays
inside the same native chart and root. -/
theorem outgoingFullProductMap_native_formula (hn : 0 < n) (p : CapSurface x)
    (a₀ a : CapSmoothFullDomain x d p) (z : OutgoingProductCollar x d n)
    (ha : capFullChartMap x d n p a = z.1.val.1)
    (hareg : a.1.val ∈ capIntrinsicCollarRegion x d)
    (hR : capIntrinsicCollarInverse x d a.1.val ∈ R.baseSet)
    (hzero : (capIntrinsicCollarInverse x d a.1.val).2.val = 0)
    (s : CapCollarTime x d) (hclock : s.val = z.2.val)
    (ht : ∀ t, (outgoingRootTimePath x d (capIntrinsicCollarInverse x d a.1.val).1 s t,
      (R.root (capIntrinsicCollarInverse x d a.1.val,a.2.val)).2) ∈ R.root.target)
    (hbase : ∀ t, (outgoingRootMove x d n R ((capIntrinsicCollarInverse x d a.1.val,a.2.val),
      outgoingRootTimePath x d (capIntrinsicCollarInverse x d a.1.val).1 s t)).1 ∈ R.baseSet)
    (hchart : ∀ t, capCollarParameter x d (outgoingRootMove x d n R
      ((capIntrinsicCollarInverse x d a.1.val,a.2.val),outgoingRootTimePath x d
        (capIntrinsicCollarInverse x d a.1.val).1 s t)).1 ∈ capSmoothSurfaceOpen x d p)
    (hnormal : ∀ t, (outgoingRootMove x d n R ((capIntrinsicCollarInverse x d a.1.val,a.2.val),
      outgoingRootTimePath x d (capIntrinsicCollarInverse x d a.1.val).1 s t)).2 ∈ capSmoothNormalDisk x d) :
    (outgoingFullProductMap x d n z).val.2 = outgoingRootMoveCap x d n R p a₀
      ((capIntrinsicCollarInverse x d a.1.val,a.2.val),((capIntrinsicCollarInverse x d a.1.val).1,s)) := by
  let w : CollarNormalSource x d := (capIntrinsicCollarInverse x d a.1.val,a.2.val)
  have hs : w ∈ R.root.source := R.source_on ⟨hR,mem_univ _⟩
  let K : C(unitInterval, CapFilledCarrier x d n) :=
    ⟨fun t => outgoingRootMoveCap x d n R p a₀ (w,outgoingRootTimePath x d w.1.1 s t),
      outgoingRootMoveCap_path_continuous x d n R hn p a₀ w s hs ht hchart hnormal⟩
  have hwzero : collarZero x d w.1.1 = w.1 := Prod.ext rfl (Subtype.ext hzero.symm)
  have hstart : K 0 = z.1.val.1 := by
    change outgoingRootMoveCap x d n R p a₀ (w,outgoingRootTimePath x d w.1.1 s 0) = _
    rw [outgoingRootTimePath_zero, hwzero]
    exact (outgoingRootMoveCap_same x d n R p a₀ a hareg hR).trans ha
  have hspatial : (KnotHolonomy.Family.KnotTubeMap.tubeMap d.representative
      (w.1.1,coverMap n (R.root w).2)).val = z.1.val.2.val := by
    have hp0 := outgoingRootMoveCap_projection x d n R p a₀
      (w,outgoingRootTimePath x d w.1.1 s 0) (ht 0) (hbase 0) (hchart 0) (hnormal 0)
    change (capBranchedProjection x d n (K 0)).val = _ at hp0
    rw [hstart, outgoingRootTimePath_zero] at hp0
    change (capBranchedProjection x d n z.1.val.1).val = capBoundaryTube x d ((w.1.1,coverMap n (R.root w).2),0) at hp0
    rw [capBoundaryTube_time_zero] at hp0
    exact hp0.symm.trans z.1.property
  have hphysical (t : unitInterval) : (capBranchedProjection x d n (K t)).val =
      SourceActualCapSphereCoordinates.capSphereTimeMap x d (z.1.val.2,(t : ℝ) * z.2.val) := by
    change (capBranchedProjection x d n (outgoingRootMoveCap x d n R p a₀
      (w,outgoingRootTimePath x d w.1.1 s t))).val = _
    rw [outgoingRootMoveCap_projection x d n R p a₀ _ (ht t) (hbase t) (hchart t) (hnormal t)]
    rw [capBoundaryTube_apply]
    change capFlow x d (KnotHolonomy.Family.KnotTubeMap.tubeMap d.representative
      (w.1.1,coverMap n (R.root w).2)).val ((t : ℝ) * s.val) = _
    rw [hspatial, hclock]
    rfl
  have he := outgoingFullProduct_eq_of_physicalPath x d n z K hstart hphysical
  simpa only [K, ContinuousMap.coe_mk, outgoingRootTimePath_one] using he

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG41Original
