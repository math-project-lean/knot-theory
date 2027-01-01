import Outgoing1100ActualGateV2
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapCyclicCover
open SourceActualCapCyclicFibers SourceActualCapPositiveDeck SourceActualCapSlitDeck
open SourceCapBranchedCarrier SourceCapFullDiskTransition SourceCapFilledDeckSmooth SourceCapFilledDeckPeriod
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)


theorem outgoing1100_cover_orbit_injective (hn : 0<n)
 (e : CapCyclicComplementCover x d n) :
 Injective (fun j : Fin n => (capPositiveDeck x d n)^[j.val] e) := by
 let y := capCyclicCoverProjection x d n e
 let b : capCyclicCoverProjection x d n ⁻¹' {y} := ⟨e,rfl⟩
 intro i j h
 apply outgoing1100_fiber_iterates_injective x d n hn y b
 apply Subtype.ext
 simpa only [capPositiveDeckFiber_iterate_val] using h

theorem outgoing1100_full_regular_orbit_injective (hn : 0<n)
 (z : CapFilledCarrier x d n) (hz : z∈Set.range (capCoverInclusion x d n)) :
 Injective (fun j : Fin n => (capFilledPositiveDeck x d n)^[j.val] z) := by
 obtain ⟨e,rfl⟩ := hz
 intro i j h
 dsimp only at h
 rw [capFilledPositiveDeck_iterate_cover,capFilledPositiveDeck_iterate_cover] at h
 exact outgoing1100_cover_orbit_injective x d n hn e (Sum.inl.inj h)

theorem outgoing1100_exact_saturation (hn : 0<n) (U : Set (CapFilledCarrier x d n)) :
 capBranchedProjection x d n ⁻¹' (capBranchedProjection x d n '' U) =
 ⋃ j : Fin n, (capFilledPositiveDeck x d n)^[j.val] '' U := by
 ext z
 constructor
 · rintro ⟨w,hw,he⟩
   obtain ⟨j,hj⟩ := (originalFullCapProjection_fiber_iff_orbit x d n hn z w).mp he.symm
   exact Set.mem_iUnion.mpr ⟨j,⟨w,hw,hj.symm⟩⟩
 · intro hz
   obtain ⟨j,w,hw,rfl⟩ := Set.mem_iUnion.mp hz
   exact ⟨w,hw,(originalFullCapProjection_iterate x d n w j.val).symm⟩

theorem outgoing1100_sheet_translates_disjoint (hn : 0<n)
 (e : CapCyclicComplementCover x d n) (U : Set (CapFilledCarrier x d n))
 (hU : U ⊆ Outgoing809.actual966Sheet x d n e) :
 Pairwise (fun i j : Fin n => Disjoint
   ((capFilledPositiveDeck x d n)^[i.val] '' U)
   ((capFilledPositiveDeck x d n)^[j.val] '' U)) := by
 intro i j hij
 apply Set.disjoint_left.mpr
 rintro z ⟨a,ha,ea⟩ ⟨b,hb,eb⟩
 have pe : capBranchedProjection x d n a=capBranchedProjection x d n b := by
   rw [←originalFullCapProjection_iterate x d n a i.val,
       ←originalFullCapProjection_iterate x d n b j.val,ea,eb]
 have ab := (Outgoing809.actual966_sheet_data x d n e).2.2 (hU ha) (hU hb) pe
 subst b
 have ar : a∈Set.range (capCoverInclusion x d n) := by
   obtain ⟨a',_,rfl⟩ := hU ha
   exact Set.mem_range_self _
 exact hij (outgoing1100_full_regular_orbit_injective x d n hn a ar (ea.trans eb.symm))
#print axioms outgoing1100_cover_orbit_injective
#print axioms outgoing1100_full_regular_orbit_injective
#print axioms outgoing1100_exact_saturation
#print axioms outgoing1100_sheet_translates_disjoint
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
