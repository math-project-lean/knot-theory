import P015OutgoingRootInverse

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
open SourceActualCapNativeBoundaryGerm SourceActualCapBoundaryTube SourceSphereBoundaryDifferential
open KnotHolonomy.Dots.SharedGeometry

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
variable (R : CapMetricRootData x d n) (p : CapSurface x) (a₀ : CapSmoothFullDomain x d p)

theorem outgoingRootZeroInput_of_move (w : CollarNormalSource x d) (s : CapCollarTime x d)
    (hzero : w.1.2.val = 0) (ht : ((w.1.1,s),(R.root w).2) ∈ R.root.target)
    (hbase : (outgoingRootMove x d n R (w,(w.1.1,s))).1 ∈ R.baseSet) :
    outgoingRootZeroInput x d (outgoingRootMove x d n R (w,(w.1.1,s))) =
      (outgoingRootMove x d n R (w,(w.1.1,s)),w.1) := by
  refine Prod.ext rfl ?_
  have hb := outgoingRootMove_base x d n R (w,(w.1.1,s)) ht hbase
  change collarZero x d (outgoingRootMove x d n R (w,(w.1.1,s))).1.1 = w.1
  refine Prod.ext ?_ ?_
  · change (outgoingRootMove x d n R (w,(w.1.1,s))).1.1 = w.1.1
    have hh := congrArg (fun q : CapCollarSource x d => q.1) hb
    exact hh
  · exact Subtype.ext hzero.symm

theorem outgoingRootMove_mem_zeroOpen (w : CollarNormalSource x d) (s : CapCollarTime x d)
    (hR : w.1 ∈ R.baseSet) (hzero : w.1.2.val = 0)
    (hb : capCollarParameter x d w.1 ∈ capSmoothSurfaceOpen x d p)
    (hv : w.2 ∈ capSmoothNormalDisk x d)
    (ht : ((w.1.1,s),(R.root w).2) ∈ R.root.target)
    (hbase : (outgoingRootMove x d n R (w,(w.1.1,s))).1 ∈ R.baseSet) :
    outgoingRootMove x d n R (w,(w.1.1,s)) ∈ outgoingRootZeroOpen x d n R p := by
  change outgoingRootZeroInput x d (outgoingRootMove x d n R (w,(w.1.1,s))) ∈ outgoingRootValid x d n R p
  rw [outgoingRootZeroInput_of_move x d n R w s hzero ht hbase]
  have hback := outgoingRootMove_back x d n R w (w.1.1,s) hR ht
  refine ⟨R.root.map_target ht,?_,?_,?_,?_⟩
  · rw [outgoingRootMove_normal x d n R (w,(w.1.1,s)) ht]
    exact R.target_on ⟨hR,mem_univ _⟩
  · simpa only [hback] using hR
  · simpa only [hback] using hb
  · simpa only [hback] using hv

theorem outgoingBoundary_eq_of_cap (a b : OutgoingBoundary x d n) (hcap : a.val.1 = b.val.1) : a = b := by
  apply Subtype.ext
  refine Prod.ext hcap ?_
  apply Subtype.ext
  have ha : (capBranchedProjection x d n a.val.1).val = a.val.2.val := a.property
  have hb : (capBranchedProjection x d n b.val.1).val = b.val.2.val := b.property
  exact ha.symm.trans ((congrArg (fun c => (capBranchedProjection x d n c).val) hcap).trans hb)

theorem outgoingRootZeroBoundary_of_move (a : CapSmoothFullDomain x d p)
    (y : OutgoingBoundary x d n) (ha : capFullChartMap x d n p a = y.val.1)
    (hareg : a.1.val ∈ capIntrinsicCollarRegion x d)
    (hR : capIntrinsicCollarInverse x d a.1.val ∈ R.baseSet)
    (hzero : (capIntrinsicCollarInverse x d a.1.val).2.val = 0)
    (s : CapCollarTime x d)
    (ht : (((capIntrinsicCollarInverse x d a.1.val).1,s),
      (R.root (capIntrinsicCollarInverse x d a.1.val,a.2.val)).2) ∈ R.root.target)
    (hbase : (outgoingRootMove x d n R ((capIntrinsicCollarInverse x d a.1.val,a.2.val),
      ((capIntrinsicCollarInverse x d a.1.val).1,s))).1 ∈ R.baseSet)
    (hz : outgoingRootMove x d n R ((capIntrinsicCollarInverse x d a.1.val,a.2.val),
      ((capIntrinsicCollarInverse x d a.1.val).1,s)) ∈ outgoingRootZeroOpen x d n R p) :
    outgoingRootZeroBoundary x d n R p a₀ ⟨outgoingRootMove x d n R
      ((capIntrinsicCollarInverse x d a.1.val,a.2.val),((capIntrinsicCollarInverse x d a.1.val).1,s)),hz⟩ = y := by
  let w : CollarNormalSource x d := (capIntrinsicCollarInverse x d a.1.val,a.2.val)
  apply outgoingBoundary_eq_of_cap x d n
  change outgoingRootMoveCap x d n R p a₀
    (outgoingRootZeroInput x d (outgoingRootMove x d n R (w,(w.1.1,s)))) = y.val.1
  rw [outgoingRootZeroInput_of_move x d n R w s hzero ht hbase]
  have hback := outgoingRootMove_back x d n R w (w.1.1,s) hR ht
  have hb : capCollarParameter x d
      (outgoingRootMove x d n R (outgoingRootMove x d n R (w,(w.1.1,s)),w.1)).1 ∈ capSmoothSurfaceOpen x d p := by
    rw [hback]
    simpa only [w,capIntrinsicCollarInverse_right x d a.1.val hareg] using a.1.property
  have hv : (outgoingRootMove x d n R
      (outgoingRootMove x d n R (w,(w.1.1,s)),w.1)).2 ∈ capSmoothNormalDisk x d := by
    rw [hback]
    exact a.2.property
  have hc := outgoingRootMoveCoordinates_value x d n R p a₀
    (outgoingRootMove x d n R (w,(w.1.1,s)),w.1) hb hv
  rw [hback] at hc
  change ((outgoingRootMoveCoordinates x d n R p a₀
      (outgoingRootMove x d n R (w,(w.1.1,s)),w.1)).1.val,
      (outgoingRootMoveCoordinates x d n R p a₀
      (outgoingRootMove x d n R (w,(w.1.1,s)),w.1)).2.val) =
    (capCollarParameter x d (capIntrinsicCollarInverse x d a.1.val),a.2.val) at hc
  rw [capIntrinsicCollarInverse_right x d a.1.val hareg] at hc
  have he := Prod.ext (Subtype.ext (congrArg Prod.fst hc)) (Subtype.ext (congrArg Prod.snd hc))
  exact (congrArg (capFullChartMap x d n p) he).trans ha


end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG41Original
