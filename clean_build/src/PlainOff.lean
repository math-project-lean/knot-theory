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

namespace Knot036.Chart

open KnotHolonomy.ContractRevision20261117.SourceForward0306
open P036OriginalTargetDensity
open NativeFiniteJets

universe u v

private theorem core_eq_on_footprint {M : Type u} [TopologicalSpace M] {A : NativeAtlasData M}
    (L : NativeAtlasLaws A) {F : A.Chart → Type v}
    [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)] {R : NativeLinearTransport A F}
    (p t : NativeCompactCore.Core A F R) (i : A.Chart) (K : Set A.Model)
    (hu : K ⊆ A.domain i) (h : ∀ y ∈ A.domain i, p.val i y = t.val i y)
    (hOff : ∀ j z, z ∈ A.domain j → A.projection j z ∉ A.projection i '' K →
      p.val j z = t.val j z) : p = t := by
  apply NativeCompactCore.ext_on
  intro j z hz
  by_cases hp : A.projection j z ∈ A.projection i '' K
  · obtain ⟨y, hy, hproj⟩ := hp
    obtain ⟨a, hsrc, htgt, ha, hmap⟩ := L.lift_complete i j y z (hu hy) hz hproj
    have hRead := h y (hu hy)
    have hpA := (NativeCompactCore.core_compatible p).2 a y ha
    have htA := (NativeCompactCore.core_compatible t).2 a y ha
    subst i
    subst j
    subst z
    exact hpA.trans ((congrArg (R.overlap a y) hRead).trans htA.symm)
  · exact hOff j z hz hp

private theorem scalar_eq_at_empty {d : ℕ} {V : Type v}
    [NormedAddCommGroup V] [NormedSpace ℝ V] {p t : NativeOrdered d 0 V}
    (h : p Fin.elim0 = t Fin.elim0) : p = t := by
  apply ContinuousMultilinearMap.ext
  intro a
  have ha : a = Fin.elim0 := Subsingleton.elim _ _
  rw [ha]
  exact h

variable (D : OriginalNativeAnalyticChannel.{u,v})
  (B : NativeAdjointLaws D.atlas D.atlasLaws D.colour D.adjoint)

local notation "A" => D.atlas

theorem plain_eq_supported (i : (A).Chart) (K : Set (A).Model)
    (hc : IsCompact K) (hu : K ⊆ (A).domain i) (s : D.SourceCore) (t : D.TargetCore)
    (hs : ∀ j z, z ∈ (A).domain j → (A).projection j z ∉ (A).projection i '' K →
      s.val j z = 0)
    (ht : ∀ j z, z ∈ (A).domain j → (A).projection j z ∉ (A).projection i '' K →
      (t.1.val j z Fin.elim0, t.2.val.val j z) = 0)
    (h : ∀ z ∈ (A).domain i,
      ((Knot036.NativeGraph.plain D B s).1.val i z Fin.elim0,
        (Knot036.NativeGraph.plain D B s).2.val.val i z) =
      (t.1.val i z Fin.elim0, t.2.val.val i z)) :
    Knot036.NativeGraph.plain D B s = t := by
  let p := Knot036.NativeGraph.plain D B s
  have hCompact : IsCompact ((A).projection i '' K) :=
    hc.image_of_continuousOn (((A).projection_continuous i).mono hu)
  have hOff (j : (A).Chart) (z : (A).Model) (hz : z ∈ (A).domain j)
      (hp : (A).projection j z ∉ (A).projection i '' K) :
      (p.1.val j z Fin.elim0, p.2.val.val j z) = (t.1.val j z Fin.elim0, t.2.val.val j z) := by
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
    exact hPlain.trans (ht j z hz hp).symm
  apply Prod.ext
  · exact core_eq_on_footprint D.atlasLaws p.1 t.1 i K hu
      (fun z hz => scalar_eq_at_empty (congrArg Prod.fst (h z hz)))
      (fun j z hz hp => scalar_eq_at_empty (congrArg Prod.fst (hOff j z hz hp)))
  · apply Subtype.ext
    exact core_eq_on_footprint D.atlasLaws p.2.val t.2.val i K hu
      (fun z hz => congrArg Prod.snd (h z hz))
      (fun j z hz hp => congrArg Prod.snd (hOff j z hz hp))

#print axioms plain_eq_supported

end Knot036.Chart
