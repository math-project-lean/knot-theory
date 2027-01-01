import WeightRead
noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 10000

open Set
open Filter
open Topology
open scoped Topology

namespace Knot036.Coh

open KnotHolonomy.ContractRevision20261117.SourceForward0306
open P036OriginalTargetDensity
open NativeFiniteJets

universe u v

variable (D : OriginalNativeAnalyticChannel.{u,v})
  (B : NativeAdjointLaws D.atlas D.atlasLaws D.colour D.adjoint)

local notation "A" => D.atlas

theorem plain_off (i : (A).Chart) (K : Set (A).Model)
    (hc : IsCompact K) (hu : K ⊆ (A).domain i) (s : D.SourceCore)
    (hs : ∀ j z, z ∈ (A).domain j → (A).projection j z ∉ (A).projection i '' K →
      s.val j z = 0) :
    ∀ j z, z ∈ (A).domain j → (A).projection j z ∉ (A).projection i '' K →
    ((Knot036.NativeGraph.plain D B s).1.val j z Fin.elim0,
      (Knot036.NativeGraph.plain D B s).2.val.val j z) = 0 := by
  let p := Knot036.NativeGraph.plain D B s
  have hCompact : IsCompact ((A).projection i '' K) :=
    hc.image_of_continuousOn (((A).projection_continuous i).mono hu)
  have hOff (j : (A).Chart) (z : (A).Model) (hz : z ∈ (A).domain j)
      (hp : (A).projection j z ∉ (A).projection i '' K) :
      (p.1.val j z Fin.elim0, p.2.val.val j z) = 0 := by
    let zeroField : (A).Model → NativeOrdered (A).dimension 1 (D.colour j) := fun _ => 0
    have hOpen : IsOpen ((A).domain j ∩ (A).projection j ⁻¹' ((A).projection i '' K)ᶜ) :=
      ((A).projection_continuous j).isOpen_inter_preimage
        ((A).domain_open j) hCompact.isClosed.isOpen_compl
    have hGerm : s.val j =ᶠ[𝓝 z] zeroField := by
      filter_upwards [hOpen.mem_nhds ⟨hz, hp⟩] with y hy
      exact hs j y hy.1 hy.2
    have hCov := orderedCovariantTensor_congr_germ D.connection j _ _ z hGerm.eq_of_nhds hGerm
    have hZero : orderedCovariantTensor D.connection j zeroField z = 0 := by
      have hDiff : DifferentiableAt ℝ zeroField z := differentiableAt_const _
      simpa only [zeroField, zero_smul] using
        (orderedCovariantTensor_smul D.connection j zeroField z hDiff (0 : ℝ))
    have hPlain : (p.1.val j z Fin.elim0, p.2.val.val j z) = 0 := by
      change ((Knot036.NativeGraph.plain D B s).1.val j z Fin.elim0,
        (Knot036.NativeGraph.plain D B s).2.val.val j z) = 0
      rw [Knot036.NativeGraph.plain_read D B s j z hz, hCov, hZero, map_zero]
    exact hPlain
  exact hOff

#print axioms plain_off
end Knot036.Coh
end
