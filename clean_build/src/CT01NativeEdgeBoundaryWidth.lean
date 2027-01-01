import CT01NativeOpenEdgeClock
open Lean Elab Command in
run_cmd do
  let names := ["portGraph_mem_bowl","firstClock_lt_lastClock","physicalEnd_covers_box",
    "endClock","endClock_formula","bandRectanglePoint_mem","trimmedBandSource_subset_boxBand",
    "firstWidthClock","lastWidthClock","strandSign","positiveBoundaryCircleMap","positiveBoundaryCircle_continuous",
    "mem_boundary_iff","widthClock_gap_pos","boxBandSource","bandCoordinates"]
  let prefixes := ["KnotHolonomy.Geometry.SeifertPositiveSurfaceSpine",
    "KnotHolonomy.Family.DoubleTwistSeifertPositiveBandSurface",
    "KnotHolonomy.Family.DoubleTwistSeifertNegativeBowl",
    "KnotHolonomy.Family.DoubleTwistSeifertCarrierEndTrimming",
    "KnotHolonomy.Family.SmoothTwistBox","KnotHolonomy.Family.DoubleTwistSeifertBandDomain","ModelWithCorners"]
  let env ← getEnv
  for k in names do
    for pre in prefixes do
      let n := (pre ++ "." ++ k).toName
      if let some c := env.find? n then
        Elab.Command.liftTermElabM do
          logInfo m!"{n} : {c.type}"
noncomputable section
set_option autoImplicit false
open Set Manifold
open KnotHolonomy.Geometry.SeifertPositiveSurfaceSpine
open KnotHolonomy.Topology.FiniteMultigraphRealization
open KnotHolonomy.Family.DoubleTwistSeifertPositiveBandSurface
open KnotHolonomy.Family.DoubleTwistSeifertNegativeBowl
namespace CT01NativeEdgeBoundaryWidth
def lowerWidth : Width := ⟨-1,le_rfl,by norm_num⟩
def upperWidth : Width := ⟨1,by norm_num,le_rfl⟩
theorem exact_band_free_width
    (m : ℕ) (hm : 0 < m) (p : Fin 2) (u : unitInterval)
    (hu₀ : 0 < u.val) (hu₁ : u.val < 1)
    (w : Width) :
    letI := positiveChartedSpace m hm
    (modelWithCornersEuclideanHalfSpace 2).IsBoundaryPoint (bandSquare m hm p (u,w)) ↔
    w = lowerWidth ∨ w = upperWidth := by
  let _ := positiveChartedSpace m hm
  have haxes : attachingAxes m hm ⊆ negativeBowlSet m hm := by
    intro a ha
    rcases mem_iUnion.mp ha with ⟨i,hi⟩
    rcases hi with ⟨r,hr,rfl⟩
    exact portGraph_mem_bowl m hm i r (abs_le.mpr hr)
  let z : Rect := (u,w)
  let q := bandRectangleHomeomorph m hm z
  have hnot : (bandSquare m hm p z).val ∉ negativeBowlSet m hm := by
    intro h
    rcases (bandSquare_mem_bowl_iff m hm p z).1 h with h | h
    · exact (ne_of_gt hu₀) (congrArg (fun t : unitInterval => t.val) h)
    · exact (ne_of_lt hu₁) (congrArg (fun t : unitInterval => t.val) h)
  let b : BandOffAxis m hm := ⟨p, ⟨q.val,q.property,fun h => hnot (haxes h)⟩⟩
  have he : positiveAtlasPoint m hm (Sum.inr (Sum.inl b)) = bandSquare m hm p z :=
    Subtype.ext rfl
  change (modelWithCornersEuclideanHalfSpace 2).IsBoundaryPoint (bandSquare m hm p z) ↔ _
  rw [← he,bandOffAxis_intrinsic_boundary_iff]
  change |(bandRectanglePoint m hm z).ofLp 1| = 1 ↔ _
  rw [bandRectanglePoint_width]
  change |w.val| = 1 ↔ _
  rw [abs_eq (by norm_num : (0 : ℝ) ≤ 1)]
  constructor
  · rintro (h | h)
    · exact Or.inr (Subtype.ext h)
    · exact Or.inl (Subtype.ext h)
  · rintro (rfl | rfl)
    · exact Or.inr rfl
    · exact Or.inl rfl
#print axioms exact_band_free_width
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109.SourceEndpointContracts
open KnotHolonomy.ContractRevision20261109.SourceActualSeifertCap
open KnotHolonomy.ContractRevision20261109.SourceActualCapBoundaryParameter

theorem original_boundary_two_point_retract_fiber
    (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (p : Fin 2)
    (u : unitInterval) (hu₀ : 0 < u.val) (hu₁ : u.val < 1) :
    ∃ thetaLo thetaHi : Circle, thetaLo ≠ thetaHi ∧ ∀ θ : Circle,
      surfaceRho x.m (lt_of_lt_of_le (by decide : 0 < (2:ℕ)) x.hm)
        (sourceCapBoundaryMap x d θ) = edgeMap source target p u ↔ θ = thetaLo ∨ θ = thetaHi := by
  let hm : 0 < x.m := lt_of_lt_of_le (by decide : 0 < (2:ℕ)) x.hm
  let _ := positiveChartedSpace x.m hm
  let lo := bandSquare x.m hm p (u, lowerWidth)
  let hi := bandSquare x.m hm p (u, upperWidth)
  have hlo := (exact_band_free_width x.m hm p u hu₀ hu₁ lowerWidth).2 (Or.inl rfl)
  have hhi := (exact_band_free_width x.m hm p u hu₀ hu₁ upperWidth).2 (Or.inr rfl)
  change lo ∈ (modelWithCornersEuclideanHalfSpace 2).boundary (PositiveCarrier x.m hm) at hlo
  change hi ∈ (modelWithCornersEuclideanHalfSpace 2).boundary (PositiveCarrier x.m hm) at hhi
  have eqRange : range (sourceCapBoundaryMap x d) =
      (modelWithCornersEuclideanHalfSpace 2).boundary (PositiveCarrier x.m hm) :=
    sourceCapBoundaryMap_whole_range x d
  rw [← eqRange] at hlo hhi
  obtain ⟨thetaLo,hl⟩ := hlo
  obtain ⟨thetaHi,hh⟩ := hhi
  have inj := (sourceCapBoundaryMap x d).isEmbedding.injective
  refine ⟨thetaLo,thetaHi,?_,?_⟩
  · intro h
    rw [h] at hl
    have eq := bandSquare_injective x.m hm p (hl.symm.trans hh)
    have realEq := congrArg (fun z : Rect => z.2.val) eq
    change (-1:ℝ) = 1 at realEq
    norm_num at realEq
  · intro θ
    change surfaceRho x.m hm (sourceCapBoundaryMap x d θ) = _ ↔ _
    refine (CT01NativeOpenEdgeClock.native_retract_fiber_at_open_edge x.m hm p u hu₀ hu₁
      (sourceCapBoundaryMap x d θ)).trans ?_
    constructor
    · rintro ⟨w,hw⟩
      have hmem : sourceCapBoundaryMap x d θ ∈
          (modelWithCornersEuclideanHalfSpace 2).boundary (PositiveCarrier x.m hm) := by
        rw [← eqRange]
        exact mem_range_self θ
      have hb : bandSquare x.m hm p (u,w) ∈
          (modelWithCornersEuclideanHalfSpace 2).boundary (PositiveCarrier x.m hm) := hw.symm ▸ hmem
      rcases (exact_band_free_width x.m hm p u hu₀ hu₁ w).1 hb with h | h
      · subst w
        exact Or.inl (inj (hw.symm.trans hl.symm))
      · subst w
        exact Or.inr (inj (hw.symm.trans hh.symm))
    · rintro (rfl | rfl)
      · exact ⟨lowerWidth,hl.symm⟩
      · exact ⟨upperWidth,hh.symm⟩
#print axioms original_boundary_two_point_retract_fiber
end CT01NativeEdgeBoundaryWidth
