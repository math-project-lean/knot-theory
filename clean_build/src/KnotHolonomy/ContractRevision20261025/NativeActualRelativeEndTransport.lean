import KnotHolonomy.ContractRevision20261025.NativeActualLocalEndTransportBundle
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
Construct a single global smooth Hom-section for the SAME given geometry.
On each original CLOSED nonnegative end tube pair its value is the actual
whole-seam tangent transport. On the complement the only constraint is the
original identity on the diagonal. The two end tubes are genuinely disjoint.

The local suppliers are the actual whole-seam transport near each closed end
pair and the already constructed diagonal transport off both closed pairs.
Their compatibility with the diagonal is proved, not assumed. The existing
convex-section theorem then constructs the global section from these actual
suppliers. No K, flow, normal map or desired end equality is an input.

Only canonical normed MODEL spaces enter the Hom bundle and the partition of
unity. All tangent fibers retain their original topology. The result is a
continuous-linear transport, not a claimed global groupoid action or a global
family of invertible maps. End flow agreement, the relative normal lift and
the original cone/end/joint Raw conditions remain later obligations.

This source depends on the unqualified local transport20 research bundle.
It is outside Source020 and Source021 and has not been executed.
-/

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open Set Function Filter Bundle Manifold
open scoped Topology ContDiff Manifold Bundle
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013.Completion
open KnotHolonomy.ContractRevision20261025.NativeActualDiagonalTangentTransport
open KnotHolonomy.ContractRevision20261025.NativeActualClosedEndTubeRegion
open KnotHolonomy.ContractRevision20261025.NativeActualWholeSeamTubeCoordinates
open KnotHolonomy.ContractRevision20261025.NativeActualWholeSeamTangentTransport

attribute [local instance]
  firstTangentPullbackAddCommGroup secondTangentPullbackAddCommGroup
  firstTangentPullbackIsTopologicalAddGroup secondTangentPullbackIsTopologicalAddGroup
  firstTangentPullbackContinuousSMul secondTangentPullbackContinuousSMul

run_cmd do
  let env ← Lean.getEnv
  for name in #[
    `KnotHolonomy.ContractRevision20261025.NativeActualRelativeEndTransport.relativeEndConstraint,
    `KnotHolonomy.ContractRevision20261025.NativeActualRelativeEndTransport.relativeEndConstraint_convex,
    `KnotHolonomy.ContractRevision20261025.NativeActualRelativeEndTransport.wholeSeamTransport_mem_relativeEndConstraint,
    `KnotHolonomy.ContractRevision20261025.NativeActualRelativeEndTransport.exists_local_relativeEndConstraint_section,
    `KnotHolonomy.ContractRevision20261025.NativeActualRelativeEndTransport.exists_relativeEndTangentTransport,
    `KnotHolonomy.ContractRevision20261025.NativeActualRelativeEndTransport.actualRelativeEndTransportSection,
    `KnotHolonomy.ContractRevision20261025.NativeActualRelativeEndTransport.actualRelativeEndTransport,
    `KnotHolonomy.ContractRevision20261025.NativeActualRelativeEndTransport.actualRelativeEndTransport_contMDiff,
    `KnotHolonomy.ContractRevision20261025.NativeActualRelativeEndTransport.actualRelativeEndTransport_diagonal,
    `KnotHolonomy.ContractRevision20261025.NativeActualRelativeEndTransport.actualRelativeEndTransport_eq_wholeSeam
  ] do
    if env.contains name then
      throwError "Actual relative-end tangent transport declaration already has an owner: {name}"

namespace KnotHolonomy.ContractRevision20261025.NativeActualRelativeEndTransport

variable {K : Representative} {d : ImmersedDisk K}

open scoped Classical in
/-- Actual singleton constraints on the two original closed end pairs; the
previous actual diagonal constraint elsewhere. -/
def relativeEndConstraint (G : Geometry d) (z : Ambient d × Ambient d) :
    letI : TopologicalSpace (Ambient d) :=
      (fun {t : TopologicalSpace (Ambient d)} (_ : @T2Space (Ambient d) t) => t) G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    Set (TangentTransportFiber (M := Ambient d) z) := by
  letI : TopologicalSpace (Ambient d) :=
    (fun {t : TopologicalSpace (Ambient d)} (_ : @T2Space (Ambient d) t) => t) G.ambientT2
  letI := G.ambientCharts
  letI := G.ambientManifold
  exact if z ∈ actualClosedEndTube d true ×ˢ actualClosedEndTube d true then
    {wholeSeamTransport G true z.1 z.2}
  else if z ∈ actualClosedEndTube d false ×ˢ actualClosedEndTube d false then
    {wholeSeamTransport G false z.1 z.2}
  else diagonalConstraint z

theorem relativeEndConstraint_convex (G : Geometry d) (z : Ambient d × Ambient d) :
    letI : TopologicalSpace (Ambient d) :=
      (fun {t : TopologicalSpace (Ambient d)} (_ : @T2Space (Ambient d) t) => t) G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    Convex ℝ (relativeEndConstraint G z) := by
  letI : TopologicalSpace (Ambient d) :=
    (fun {t : TopologicalSpace (Ambient d)} (_ : @T2Space (Ambient d) t) => t) G.ambientT2
  letI := G.ambientCharts
  letI := G.ambientManifold
  classical
  unfold relativeEndConstraint
  split_ifs
  · exact convex_singleton _
  · exact convex_singleton _
  · exact diagonalConstraint_convex z

/-- The actual local end section satisfies every constraint throughout its
TRUE whole-seam target pair, including diagonal points outside the closed
end pair. The opposite end is excluded by original disjointness. -/
theorem wholeSeamTransport_mem_relativeEndConstraint (G : Geometry d) (side : Bool)
    (z : Ambient d × Ambient d)
    (hz : z ∈ (wholeSeamTubeHomeomorph G side).target ×ˢ
      (wholeSeamTubeHomeomorph G side).target) :
    letI : TopologicalSpace (Ambient d) :=
      (fun {t : TopologicalSpace (Ambient d)} (_ : @T2Space (Ambient d) t) => t) G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    wholeSeamTransport G side z.1 z.2 ∈ relativeEndConstraint G z := by
  letI : TopologicalSpace (Ambient d) :=
    (fun {t : TopologicalSpace (Ambient d)} (_ : @T2Space (Ambient d) t) => t) G.ambientT2
  letI := G.ambientCharts
  letI := G.ambientManifold
  classical
  have hdiag : wholeSeamTransport G side z.1 z.2 ∈ diagonalConstraint z := by
    rcases z with ⟨p, x⟩
    by_cases h : p = x
    · subst x
      rw [diagonalConstraint, dif_pos rfl, mem_singleton_iff]
      exact wholeSeamTransport_self G side p hz.1
    · rw [diagonalConstraint, dif_neg h]
      exact mem_univ _
  cases side with
  | false =>
      have hnot : z ∉ actualClosedEndTube d true ×ˢ actualClosedEndTube d true := by
        intro h
        exact Set.disjoint_left.mp (actualWholeSeamTubeOpen_disjoint G)
          (actualClosedEndTube_subset_wholeSeamTube G true h.1)
          (by simpa only [wholeSeamTubeHomeomorph_target] using hz.1)
      rw [relativeEndConstraint, if_neg hnot]
      by_cases h : z ∈ actualClosedEndTube d false ×ˢ actualClosedEndTube d false
      · rw [if_pos h, mem_singleton_iff]
      · rw [if_neg h]
        exact hdiag
  | true =>
      have hnot : z ∉ actualClosedEndTube d false ×ˢ actualClosedEndTube d false := by
        intro h
        exact Set.disjoint_left.mp (actualWholeSeamTubeOpen_disjoint G)
          (by simpa only [wholeSeamTubeHomeomorph_target] using hz.1)
          (actualClosedEndTube_subset_wholeSeamTube G false h.1)
      rw [relativeEndConstraint]
      by_cases h : z ∈ actualClosedEndTube d true ×ˢ actualClosedEndTube d true
      · rw [if_pos h, mem_singleton_iff]
      · rw [if_neg h, if_neg hnot]
        exact hdiag

/-- Local sections are explicitly supplied. Outside the two closed end pairs
the genuine diagonal transport is used; no relative extension hypothesis is
introduced. -/
theorem exists_local_relativeEndConstraint_section (G : Geometry d)
    (z : Ambient d × Ambient d) :
    letI : TopologicalSpace (Ambient d) :=
      (fun {t : TopologicalSpace (Ambient d)} (_ : @T2Space (Ambient d) t) => t) G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∃ U ∈ 𝓝 z, ∃ s : (y : Ambient d × Ambient d) → TangentTransportFiber y,
      ContMDiffOn ((𝓡 4).prod (𝓡 4))
        (((𝓡 4).prod (𝓡 4)).prod 𝓘(ℝ, Model 4 →L[ℝ] Model 4)) ∞
        (fun y => TotalSpace.mk' (E := TangentTransportFiber (M := Ambient d))
          (Model 4 →L[ℝ] Model 4) y (s y)) U ∧
      ∀ y ∈ U, s y ∈ relativeEndConstraint G y := by
  letI : TopologicalSpace (Ambient d) :=
    (fun {t : TopologicalSpace (Ambient d)} (_ : @T2Space (Ambient d) t) => t) G.ambientT2
  letI := G.ambientCharts
  letI := G.ambientManifold
  classical
  have hend (side : Bool)
      (hz : z ∈ actualClosedEndTube d side ×ˢ actualClosedEndTube d side) :
      ∃ U ∈ 𝓝 z, ∃ s : (y : Ambient d × Ambient d) → TangentTransportFiber y,
        ContMDiffOn ((𝓡 4).prod (𝓡 4))
          (((𝓡 4).prod (𝓡 4)).prod 𝓘(ℝ, Model 4 →L[ℝ] Model 4)) ∞
          (fun y => TotalSpace.mk' (E := TangentTransportFiber (M := Ambient d))
            (Model 4 →L[ℝ] Model 4) y (s y)) U ∧
        ∀ y ∈ U, s y ∈ relativeEndConstraint G y := by
    let H := wholeSeamTubeHomeomorph G side
    refine ⟨H.target ×ˢ H.target, (H.open_target.prod H.open_target).mem_nhds
      ⟨wholeSeamTube_closed_end_subset_target G side hz.1,
        wholeSeamTube_closed_end_subset_target G side hz.2⟩,
      fun y => wholeSeamTransport G side y.1 y.2,
      wholeSeamTransport_contMDiffOn G side, ?_⟩
    exact fun y hy => wholeSeamTransport_mem_relativeEndConstraint G side y hy
  by_cases ht : z ∈ actualClosedEndTube d true ×ˢ actualClosedEndTube d true
  · exact hend true ht
  by_cases hf : z ∈ actualClosedEndTube d false ×ˢ actualClosedEndTube d false
  · exact hend false hf
  let U := (actualClosedEndTube d true ×ˢ actualClosedEndTube d true)ᶜ ∩
    (actualClosedEndTube d false ×ˢ actualClosedEndTube d false)ᶜ
  have hU : IsOpen U :=
    ((actualClosedEndTube_isClosed d true).prod
      (actualClosedEndTube_isClosed d true)).isOpen_compl.inter
        (((actualClosedEndTube_isClosed d false).prod
          (actualClosedEndTube_isClosed d false)).isOpen_compl)
  refine ⟨U, hU.mem_nhds ⟨ht, hf⟩,
    fun y => actualTangentTransport G y.1 y.2,
    (actualTangentTransport_contMDiff G).contMDiffOn, ?_⟩
  intro y hy
  rw [relativeEndConstraint, if_neg hy.1, if_neg hy.2]
  rcases y with ⟨p, x⟩
  by_cases h : p = x
  · subst x
    rw [diagonalConstraint, dif_pos rfl, mem_singleton_iff]
    exact actualTangentTransport_diagonal G p
  · rw [diagonalConstraint, dif_neg h]
    exact mem_univ _

/-- Actual construction by the existing convex-section theorem, with its
topological hypotheses obtained from the same original G. -/
theorem exists_relativeEndTangentTransport (G : Geometry d) :
    letI : TopologicalSpace (Ambient d) :=
      (fun {t : TopologicalSpace (Ambient d)} (_ : @T2Space (Ambient d) t) => t) G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∃ s : Cₛ^∞⟮(𝓡 4).prod (𝓡 4); (Model 4 →L[ℝ] Model 4),
        TangentTransportFiber (M := Ambient d)⟯,
      ∀ z : Ambient d × Ambient d, s z ∈ relativeEndConstraint G z := by
  letI : TopologicalSpace (Ambient d) :=
    (fun {t : TopologicalSpace (Ambient d)} (_ : @T2Space (Ambient d) t) => t) G.ambientT2
  letI := G.ambientT2
  letI := G.ambientSecondCountable
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : LocallyCompactSpace (Ambient d) :=
    ChartedSpace.locallyCompactSpace (Model 4) (Ambient d)
  letI : SigmaCompactSpace (Ambient d) := inferInstance
  letI : SigmaCompactSpace (Ambient d × Ambient d) := inferInstance
  exact exists_contMDiffSection_forall_mem_convex_of_local
    ((𝓡 4).prod (𝓡 4)) (n := (⊤ : ℕ∞))
    (TangentTransportFiber (M := Ambient d)) (relativeEndConstraint G)
    (relativeEndConstraint_convex G) (exists_local_relativeEndConstraint_section G)

/-- One chosen actual relative section, with no desired section among inputs. -/
def actualRelativeEndTransportSection (G : Geometry d) :
    letI : TopologicalSpace (Ambient d) :=
      (fun {t : TopologicalSpace (Ambient d)} (_ : @T2Space (Ambient d) t) => t) G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    Cₛ^∞⟮(𝓡 4).prod (𝓡 4); (Model 4 →L[ℝ] Model 4),
      TangentTransportFiber (M := Ambient d)⟯ := by
  letI : TopologicalSpace (Ambient d) :=
    (fun {t : TopologicalSpace (Ambient d)} (_ : @T2Space (Ambient d) t) => t) G.ambientT2
  letI := G.ambientCharts
  letI := G.ambientManifold
  exact Classical.choose (exists_relativeEndTangentTransport G)

def actualRelativeEndTransport (G : Geometry d) (p x : Ambient d) :
    letI := G.ambientCharts
    TangentSpace (𝓡 4) p →L[ℝ] TangentSpace (𝓡 4) x := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  exact actualRelativeEndTransportSection G (p, x)

theorem actualRelativeEndTransport_contMDiff (G : Geometry d) :
    letI : TopologicalSpace (Ambient d) :=
      (fun {t : TopologicalSpace (Ambient d)} (_ : @T2Space (Ambient d) t) => t) G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    ContMDiff ((𝓡 4).prod (𝓡 4))
      (((𝓡 4).prod (𝓡 4)).prod 𝓘(ℝ, Model 4 →L[ℝ] Model 4)) ∞
      (fun z : Ambient d × Ambient d =>
        TotalSpace.mk' (E := TangentTransportFiber (M := Ambient d))
          (Model 4 →L[ℝ] Model 4) z (actualRelativeEndTransport G z.1 z.2)) := by
  letI : TopologicalSpace (Ambient d) :=
    (fun {t : TopologicalSpace (Ambient d)} (_ : @T2Space (Ambient d) t) => t) G.ambientT2
  letI := G.ambientCharts
  letI := G.ambientManifold
  exact (actualRelativeEndTransportSection G).contMDiff

/-- The same global section retains the genuine identity at EVERY ambient
point, including points on either closed end. -/
theorem actualRelativeEndTransport_diagonal (G : Geometry d) (p : Ambient d) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    actualRelativeEndTransport G p p =
      ContinuousLinearMap.id ℝ (TangentSpace (𝓡 4) p) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  classical
  have hs := Classical.choose_spec (exists_relativeEndTangentTransport G) (p, p)
  change actualRelativeEndTransport G p p ∈ relativeEndConstraint G (p, p) at hs
  by_cases ht : p ∈ actualClosedEndTube d true
  · rw [relativeEndConstraint, if_pos ⟨ht, ht⟩, mem_singleton_iff] at hs
    exact hs.trans (wholeSeamTransport_self G true p
      (wholeSeamTube_closed_end_subset_target G true ht))
  have hnt : (p, p) ∉ actualClosedEndTube d true ×ˢ actualClosedEndTube d true :=
    fun h => ht h.1
  by_cases hf : p ∈ actualClosedEndTube d false
  · rw [relativeEndConstraint, if_neg hnt, if_pos ⟨hf, hf⟩, mem_singleton_iff] at hs
    exact hs.trans (wholeSeamTransport_self G false p
      (wholeSeamTube_closed_end_subset_target G false hf))
  have hnf : (p, p) ∉ actualClosedEndTube d false ×ˢ actualClosedEndTube d false :=
    fun h => hf h.1
  rw [relativeEndConstraint, if_neg hnt, if_neg hnf,
    diagonalConstraint, dif_pos rfl, mem_singleton_iff] at hs
  exact hs

/-- Exact prescribed transport on the original closed nonnegative end
regions. No rescaling of time, radius or side appears in this equality. -/
theorem actualRelativeEndTransport_eq_wholeSeam (G : Geometry d) (side : Bool)
    (p x : Ambient d) (hp : p ∈ actualClosedEndTube d side)
    (hx : x ∈ actualClosedEndTube d side) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    actualRelativeEndTransport G p x = wholeSeamTransport G side p x := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  classical
  have hs := Classical.choose_spec (exists_relativeEndTangentTransport G) (p, x)
  change actualRelativeEndTransport G p x ∈ relativeEndConstraint G (p, x) at hs
  cases side with
  | true =>
      rw [relativeEndConstraint, if_pos ⟨hp, hx⟩, mem_singleton_iff] at hs
      exact hs
  | false =>
      have hnot : (p, x) ∉ actualClosedEndTube d true ×ˢ actualClosedEndTube d true := by
        intro h
        exact Set.disjoint_left.mp (actualClosedEndTube_disjoint G) h.1 hp
      rw [relativeEndConstraint, if_neg hnot, if_pos ⟨hp, hx⟩, mem_singleton_iff] at hs
      exact hs

end KnotHolonomy.ContractRevision20261025.NativeActualRelativeEndTransport
end
