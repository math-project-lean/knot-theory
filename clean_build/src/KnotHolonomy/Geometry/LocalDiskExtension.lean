import KnotHolonomy.Geometry.StandardDiskAmbientSmooth
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Analysis.Calculus.TangentCone.Real

/-!
# Gluing actual local ambient extensions of the literal standard disk

The local ambient C∞ germs are an explicit hypothesis. Compactness and a
finite ambient smooth partition of unity produce one global C∞ map with the
same literal disk values. Unique differentiability on the actual closed disk
identifies every finite ambient jet, including at boundary points.

No theorem here asserts that arbitrary native ContMDiff∞ or IsImmersion
provides the local ambient germs. The halfspace-extension theorem and the
classical disk/surface comparison remain separate obligations.
-/
noncomputable section
open Set Function Filter Topology Manifold
open scoped Manifold ContDiff
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Geometry.LocalDiskExtension
open KnotHolonomy.Dots.SharedGeometry StandardDiskManifold StandardDiskAmbientSmooth
attribute [local instance] diskChartedSpace disk_isManifold diskCompactSpace diskPathConnectedSpace

/-- The literal unit closed disk is a genuine unique-differentiability domain. -/
theorem closedD2_uniqueDiffOn : UniqueDiffOn ℝ closedD2 := by
  apply uniqueDiffOn_convex (convex_closedBall (0 : E2) 1)
  exact ⟨0, Metric.ball_subset_interior_closedBall (by simp)⟩

/-- Localizing the true disk by an actual open ambient set preserves unique derivatives. -/
theorem closedD2_inter_open_uniqueDiffOn (U : Set E2) (hU : IsOpen U) :
    UniqueDiffOn ℝ (closedD2 ∩ U) := closedD2_uniqueDiffOn.inter hU

/-- Actual local ambient C∞ functions agreeing with h glue to one global C∞ map.
The local-extension hypothesis is explicit and is not inferred from native intrinsic smoothness. -/
theorem exists_global_extension_of_local
    (h : Disk → E4)
    (hLocal : ∀ p : Disk, ∃ U : Set E2,
      IsOpen U ∧ (p : E2) ∈ U ∧ ∃ g : E2 → E4,
        ContDiffOn ℝ ∞ g U ∧
        ∀ q : Disk, (q : E2) ∈ U → g (q : E2) = h q) :
    ∃ F : E2 → E4, ContDiff ℝ ∞ F ∧
      ∀ q : Disk, F (q : E2) = h q := by
  classical
  choose U hU hpU g hg hEq using hLocal
  have hcover : closedD2 ⊆ ⋃ p : Disk, U p := by
    intro x hx
    exact mem_iUnion.mpr ⟨⟨x, hx⟩, hpU ⟨x, hx⟩⟩
  obtain ⟨s, hs⟩ := disk_isCompact.elim_finite_subcover U hU hcover
  let V : s → Set E2 := fun i => U i.val
  have hV : ∀ i : s, IsOpen (V i) := fun i => hU i.val
  have hcoverV : closedD2 ⊆ ⋃ i : s, V i := by
    intro x hx
    obtain ⟨p, hp, hxp⟩ := mem_iUnion₂.mp (hs hx)
    exact mem_iUnion.mpr ⟨⟨p, hp⟩, hxp⟩
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, E2)
    (show IsClosed closedD2 from Metric.isClosed_closedBall) V hV hcoverV
  let F : E2 → E4 := fun x => ∑ᶠ i : s, ρ i x • g i.val x
  have hF : ContDiff ℝ ∞ F := by
    have hFm : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E4) ∞ F :=
      hρ.contMDiff_finsum_smul hV (fun i => (hg i.val).contMDiffOn)
    exact hFm.contDiff
  refine ⟨F, hF, ?_⟩
  intro q
  have hterm : ∀ i : s, ρ i (q : E2) • g i.val (q : E2) = ρ i (q : E2) • h q := by
    intro i
    by_cases hz : ρ i (q : E2) = 0
    · simp only [hz, zero_smul]
    · have hqV : (q : E2) ∈ V i := hρ i (subset_closure (mem_support.mpr hz))
      rw [hEq i.val q hqV]
  change (∑ᶠ i : s, ρ i (q : E2) • g i.val (q : E2)) = h q
  rw [finsum_congr hterm, ← finsum_smul, ρ.sum_eq_one q.property, one_smul]

/-- Actual ambient first derivatives agree at every disk point, including the boundary,
when two genuinely smooth ambient functions agree on the actual local disk. -/
theorem fderiv_eq_of_eqOn_disk
    (F g : E2 → E4) (U : Set E2) (p : E2)
    (hF : ContDiff ℝ ∞ F) (hU : IsOpen U)
    (hpD : p ∈ closedD2) (hpU : p ∈ U)
    (hg : ContDiffOn ℝ ∞ g U)
    (heq : Set.EqOn F g (closedD2 ∩ U)) :
    fderiv ℝ F p = fderiv ℝ g p := by
  have hp : p ∈ closedD2 ∩ U := ⟨hpD, hpU⟩
  have huniq := closedD2_inter_open_uniqueDiffOn U hU p hp
  have hFd : DifferentiableAt ℝ F p := hF.differentiable (by simp) p
  have hgd : DifferentiableAt ℝ g p :=
    ((hg p hpU).contDiffAt (hU.mem_nhds hpU)).differentiableAt (by simp)
  rw [← hFd.fderivWithin huniq, ← hgd.fderivWithin huniq]
  exact fderivWithin_congr' heq hp

/-- Every finite actual ambient jet is independent of the local ambient extension.
The equality uses unique within-derivatives on the literal disk, not ordinary
open-neighborhood equality at a boundary point. -/
theorem iteratedFDeriv_eq_of_eqOn_disk
    (F g : E2 → E4) (U : Set E2) (p : E2)
    (hF : ContDiff ℝ ∞ F) (hU : IsOpen U)
    (hpD : p ∈ closedD2) (hpU : p ∈ U)
    (hg : ContDiffOn ℝ ∞ g U)
    (heq : Set.EqOn F g (closedD2 ∩ U)) (k : ℕ) :
    iteratedFDeriv ℝ k F p = iteratedFDeriv ℝ k g p := by
  have hp : p ∈ closedD2 ∩ U := ⟨hpD, hpU⟩
  have huniq := closedD2_inter_open_uniqueDiffOn U hU
  have hFk : ContDiffAt ℝ k F p := hF.contDiffAt.of_le (by simp)
  have hgk : ContDiffAt ℝ k g p :=
    ((hg p hpU).contDiffAt (hU.mem_nhds hpU)).of_le (by simp)
  rw [← iteratedFDerivWithin_eq_iteratedFDeriv huniq hFk hp,
    ← iteratedFDerivWithin_eq_iteratedFDeriv huniq hgk hp]
  exact iteratedFDerivWithin_congr heq hp k

/-- The actual global glued extension agrees in all finite jets with every
actual local C∞ ambient germ of h, whether or not their off-disk values agree. -/
theorem exists_global_extension_of_local_with_jets
    (h : Disk → E4)
    (hLocal : ∀ p : Disk, ∃ U : Set E2,
      IsOpen U ∧ (p : E2) ∈ U ∧ ∃ g : E2 → E4,
        ContDiffOn ℝ ∞ g U ∧
        ∀ q : Disk, (q : E2) ∈ U → g (q : E2) = h q) :
    ∃ F : E2 → E4, ContDiff ℝ ∞ F ∧
      (∀ q : Disk, F (q : E2) = h q) ∧
      ∀ (p : Disk) (U : Set E2) (g : E2 → E4),
        IsOpen U → (p : E2) ∈ U → ContDiffOn ℝ ∞ g U →
        (∀ q : Disk, (q : E2) ∈ U → g (q : E2) = h q) →
        fderiv ℝ F (p : E2) = fderiv ℝ g (p : E2) ∧
          ∀ k : ℕ, iteratedFDeriv ℝ k F (p : E2) = iteratedFDeriv ℝ k g (p : E2) := by
  obtain ⟨F, hF, hEq⟩ := exists_global_extension_of_local h hLocal
  refine ⟨F, hF, hEq, ?_⟩
  intro p U g hU hpU hg hEqg
  have heq : Set.EqOn F g (closedD2 ∩ U) := by
    intro x hx
    exact (hEq ⟨x, hx.1⟩).trans (hEqg ⟨x, hx.1⟩ hx.2).symm
  exact ⟨fderiv_eq_of_eqOn_disk F g U p hF hU p.property hpU hg heq,
    fun k => iteratedFDeriv_eq_of_eqOn_disk F g U p hF hU p.property hpU hg heq k⟩

/-- Explicit local ambient germs imply actual intrinsic C∞ regularity for the
frozen named disk atlas. This is only this direction of the comparison. -/
theorem local_extensions_contMDiff
    (h : Disk → E4)
    (hLocal : ∀ p : Disk, ∃ U : Set E2,
      IsOpen U ∧ (p : E2) ∈ U ∧ ∃ g : E2 → E4,
        ContDiffOn ℝ ∞ g U ∧
        ∀ q : Disk, (q : E2) ∈ U → g (q : E2) = h q) :
    ContMDiff (𝓡∂ 2) 𝓘(ℝ, E4) ∞ h := by
  obtain ⟨F, hF, hEq⟩ := exists_global_extension_of_local h hLocal
  have heq : restriction F = h := funext hEq
  rw [← heq]
  exact restriction_contMDiff F univ isOpen_univ (subset_univ _) hF.contDiffOn

/-- The actual global glued extension computes the literal intrinsic differential
using the already proved geometric disk inclusion derivative, including at the boundary. -/
theorem exists_global_extension_of_local_with_intrinsic_derivative
    (h : Disk → E4)
    (hLocal : ∀ p : Disk, ∃ U : Set E2,
      IsOpen U ∧ (p : E2) ∈ U ∧ ∃ g : E2 → E4,
        ContDiffOn ℝ ∞ g U ∧
        ∀ q : Disk, (q : E2) ∈ U → g (q : E2) = h q) :
    ∃ F : E2 → E4, ContDiff ℝ ∞ F ∧
      (∀ q : Disk, F (q : E2) = h q) ∧
      ∀ p : Disk,
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) (h p)).toContinuousLinearMap.comp
            (mfderiv (𝓡∂ 2) 𝓘(ℝ, E4) h p) =
          (fderiv ℝ F (p : E2)).comp (inclusionDerivative p) := by
  obtain ⟨F, hF, hEq⟩ := exists_global_extension_of_local h hLocal
  have heq : restriction F = h := funext hEq
  refine ⟨F, hF, hEq, ?_⟩
  intro p
  have hd := restrictionDerivative_eq F univ isOpen_univ (subset_univ _) hF.contDiffOn p
  rw [← heq]
  simpa only [restrictionDerivative, inclusion_apply] using hd

end KnotHolonomy.Geometry.LocalDiskExtension

