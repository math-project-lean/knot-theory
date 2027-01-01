import BoundaryDensityDeck
import KnotHolonomy.ContractRevision20261125.P003.BoundaryActualMetric

/-! Genuine local sheets within the exact native domain, on the original S3. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open Set Function MeasureTheory Manifold
open scoped Topology ENNReal Manifold ContDiff
namespace P038.BoundaryDensity
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ContractRevision20261125.P003
open BoundaryI01Atlas BoundaryActualChartSelection
local notation "E3" => BoundaryI01Atlas.E3
universe u
variable {K : Representative} {d : ImmersedDisk K} {n : ℕ} {omega : ℝ}

theorem fullProjection_exists_localBranch
    (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions) (side : Bool)
    (s : Circle) (p : Complement (ASDGeometry.endKnot (K := K) side)) (x : E3)
    (hx : x ∈ nativeDomain S hS side s) (hx0 : (splitModel x).2 ≠ 0)
    (hxp : fullProjection (ASDGeometry.endKnot (K := K) side) n s x ∈
      (regularProjectionPartial (ASDGeometry.endKnot (K := K) side) p).target) :
    ∃ l : OpenPartialHomeomorph E3 S3,
      x ∈ l.source ∧
      EqOn l (fullProjection (ASDGeometry.endKnot (K := K) side) n s) l.source ∧
      l.source ⊆ nativeDomain S hS side s ∧
      (∀ y ∈ l.source, (splitModel y).2 ≠ 0) ∧
      l.target ⊆ (regularProjectionPartial (ASDGeometry.endKnot (K := K) side) p).target := by
  let K' := ASDGeometry.endKnot (K := K) side
  let f := fullProjection K' n s
  let U := nativeDomain S hS side s
  let r := regularProjectionPartial K' p
  obtain ⟨phi,hphi,hEq⟩ := fullProjection_localDiffeomorph K' n hS.metric.1.ne' s x
    (nativeDomain_subset S hS side s hx) hx0
  let b := phi.toOpenPartialHomeomorph
  let W := (b.source ∩ U) ∩ {y : E3 | (splitModel y).2 ≠ 0}
  have hW : IsOpen W :=
    (b.open_source.inter (nativeDomain_open S hS side s)).inter
      (isClosed_singleton.isOpen_compl.preimage (continuous_snd.comp splitModel.continuous))
  let V := W ∩ b ⁻¹' r.target
  have hV : IsOpen V :=
    (b.continuousOn.mono (fun _ hy => hy.1.1)).isOpen_inter_preimage hW r.open_target
  let l := b.restrOpen V hV
  have hxV : x ∈ V := ⟨⟨⟨hphi,hx⟩,hx0⟩, by
    change phi x ∈ r.target
    rw [← hEq hphi]
    exact hxp⟩
  refine ⟨l,⟨hphi,hxV⟩,?_,?_,?_,?_⟩
  · intro y hy
    exact (hEq hy.1).symm
  · intro y hy
    exact hy.2.1.1.2
  · intro y hy
    exact hy.2.1.2
  · intro y hy
    have hs := l.map_target hy
    have ht := hs.2.2
    change b (l.symm y) ∈ r.target at ht
    have hi : b (l.symm y) = y := l.right_inv hy
    rwa [hi] at ht

theorem actualFullProjection_open_footprint
    (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions) (side : Bool) (s : Circle) :
    IsOpen (fullProjection (ASDGeometry.endKnot (K := K) side) n s '' nativeDomain S hS side s) :=
  fullProjection_open _ n hS.metric.1.ne' s _ (nativeDomain_open S hS side s)
    (nativeDomain_subset S hS side s)

#print axioms fullProjection_exists_localBranch
end P038.BoundaryDensity
