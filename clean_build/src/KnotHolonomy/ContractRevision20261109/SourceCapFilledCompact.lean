import KnotHolonomy.ContractRevision20261109.SourceFiniteCoverUltrafilter
import KnotHolonomy.ContractRevision20261109.SourceCapFilledAxisLimit
import KnotHolonomy.ContractRevision20261109.SourceCapFilledHausdorff

/-!
Compactness of the SAME actual finite branched cap, proved without a
properness input.  Project an ultrafilter to the original compact ball.
At a divisor limit the exact native-radius axis theorem gives the limit;
else the original finite covering gives a genuine limit upstairs.  The
set-theoretic cover readback is used only eventually away from the axis.
-/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology Metric
namespace KnotHolonomy.ContractRevision20261109.SourceCapFilledCompact
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013.FloerObjects
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapCyclicCover SourceActualCapCyclicFibers
open SourceCapBranchedCarrier SourceCapBranchedTopology SourceCapFilledAxisLimit
open SourceFiniteCoverUltrafilter SourceCapFilledHausdorff
open KnotHolonomy.Geometry.SeifertRadialPushIn (ClosedBall4)

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

def capCoverReadback (n : ℕ) : CapFilledCarrier x d n → CapCyclicComplementCover x d n :=
  Sum.elim id (fun _ => capCyclicCoverBasepoint x d n)

theorem capCoverReadback_reconstruct (n : ℕ) (z : CapFilledCarrier x d n)
    (hz : (capBranchedProjection x d n z).val∉sourceCapDivisor x d) :
    capCoverInclusion x d n (capCoverReadback x d n z)=z := by
  cases z with
  | inl z => rfl
  | inr p => exact False.elim (hz ⟨p,rfl⟩)

theorem capBallComplement_isOpen :
    IsOpen {q : ClosedBall4 | q.val∉sourceCapDivisor x d} :=
  (sourceCapDivisor_closed x d).isOpen_compl.preimage continuous_subtype_val

theorem capFilled_ultrafilter_lift_off_axis (n : ℕ) (hn : 0<n)
    (u : Ultrafilter (CapFilledCarrier x d n)) (p : ClosedBall4)
    (hp : Tendsto (capBranchedProjection x d n) (u : Filter _) (𝓝 p))
    (hdiv : p.val∉sourceCapDivisor x d) :
    ∃ e : CapCyclicComplementCover x d n,
      (u : Filter _)≤𝓝 (capCoverInclusion x d n e) := by
  let q : SourceCapComplement x d := ⟨p,hdiv⟩
  have hmem : ∀ᶠ z in (u : Filter _),
      (capBranchedProjection x d n z).val∉sourceCapDivisor x d :=
    hp.eventually ((capBallComplement_isOpen x d).mem_nhds hdiv)
  have hrec : ∀ᶠ z in (u : Filter _),
      capCoverInclusion x d n (capCoverReadback x d n z)=z := by
    filter_upwards [hmem] with z hz
    exact capCoverReadback_reconstruct x d n z hz
  have hprojection : Tendsto (fun z => capCyclicCoverProjection x d n
      (capCoverReadback x d n z)) (u : Filter _) (𝓝 q) := by
    apply tendsto_subtype_rng.mpr
    apply hp.congr'
    filter_upwards [hrec] with z hz
    exact (congrArg (capBranchedProjection x d n) hz).symm
  let v : Ultrafilter (CapCyclicComplementCover x d n) := u.map (capCoverReadback x d n)
  have hv : Tendsto (capCyclicCoverProjection x d n) (v : Filter _) (𝓝 q) :=
    tendsto_map'_iff.mpr hprojection
  obtain ⟨e₀,he₀⟩ := capCyclicCoverProjection_surjective x d n q
  letI : Nonempty (capCyclicCoverProjection x d n ⁻¹' {q}) := ⟨⟨e₀,he₀⟩⟩
  letI : Finite (capCyclicCoverProjection x d n ⁻¹' {q}) := capCyclicFiber_finite x d n hn q
  obtain ⟨e,_,he⟩ := finiteCover_ultrafilter_lift (capCyclicCoverProjection_isCovering x d n) q v hv
  have hread : Tendsto (capCoverReadback x d n) (u : Filter _) (𝓝 e) := he
  have hcov := (capCoverInclusion_continuous x d n).tendsto e |>.comp hread
  have hid : Tendsto id (u : Filter _) (𝓝 (capCoverInclusion x d n e)) := hcov.congr' hrec
  exact ⟨e,by simpa only [Tendsto,map_id] using hid⟩

theorem capFilled_compactSpace (n : ℕ) (hn : 0<n) : CompactSpace (CapFilledCarrier x d n) := by
  constructor
  apply isCompact_iff_ultrafilter_le_nhds.mpr
  intro u _
  let v : Ultrafilter ClosedBall4 := u.map (capBranchedProjection x d n)
  obtain ⟨p,_,hp⟩ := (isCompact_iff_ultrafilter_le_nhds.mp
    (isCompact_univ : IsCompact (univ : Set ClosedBall4))) v (by simp)
  have hp' : Tendsto (capBranchedProjection x d n) (u : Filter _) (𝓝 p) := hp
  by_cases hdiv : p.val∈sourceCapDivisor x d
  · obtain ⟨a,ha⟩ := hdiv
    have hpa : p=capAxisPointInBall x d a := Subtype.ext ha.symm
    rw [hpa] at hp'
    have h := tendsto_axis_of_projection x d n hn a id hp'
    exact ⟨capBranchInclusion x d n a,mem_univ _,by simpa only [Tendsto,map_id] using h⟩
  · obtain ⟨e,he⟩ := capFilled_ultrafilter_lift_off_axis x d n hn u p hp' hdiv
    exact ⟨capCoverInclusion x d n e,mem_univ _,he⟩

#print axioms capFilled_ultrafilter_lift_off_axis
#print axioms capFilled_compactSpace
end KnotHolonomy.ContractRevision20261109.SourceCapFilledCompact
