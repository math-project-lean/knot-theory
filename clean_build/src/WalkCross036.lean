import AntiSlots036
import MovedPair036
import WalkOrientation036
import RetainedClosedOutside
import TwoInvariant036
import PullPair036
import PolarBook036
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option quotPrecheck false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2700000
set_option maxRecDepth 13300
set_option synthInstance.maxHeartbeats 420000
namespace Knot036.Tail
open Set Filter Function MeasureTheory Topology
open scoped ContDiff Topology BigOperators Matrix
open Knot036.Chart Knot036.Cutoff
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.FullContracts20261013.ASDGeometry
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.P007I13.GaugeTrace KnotHolonomy.P007I13.OperatorNormalization
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open NativeFiniteJets NativeInvariantSmoothing P038Geometry


open SC01 Manifold
open scoped Manifold
universe u v w
variable {M : Type u} [TopologicalSpace M] [ChartedSpace Plane M] {k : ℕ}
local notation "eu" => 𝓘(ℝ,Plane)

variable [IsManifold (eu) ∞ M]
local notation "PSC" n:arg => ((Plane × ℝ) [⋀^Fin n]→L[ℝ] ℂ)

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {Y : Type*}
  [TopologicalSpace Y] [ChartedSpace V Y] {γ : ℝ}

open P037MetricGluing
variable {ι : Type w} (C : ι → Patch M) (ρ : ι → Plane → ℝ) (R : ι → Plane → Frame4)
variable (e : PartialDiffeomorph (𝓘(ℝ,V).prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,Plane) (Y × ℝ) M ∞) (r : M → ℝ)
variable [CompactSpace Y] [T2Space M]
theorem moved_top (h : collared e γ r) (hs : straight_end C R e) (hb : energy_book C ρ R)
    (s : ℝ) (a : NForm M 4) (p : M) (hp : 0 < r p) (ht : 0 < r p+s) :
    top_reading C ρ (moved e r h s a).val p = top_reading C ρ a.val (walk e γ s p) := by
  obtain ⟨i,z,hz,rfl⟩ := chart_cases C ρ hb.1 p
  obtain ⟨j,hy⟩ := hb.1.1 (walk e γ s ((C i).symm z))
  let u := pathChart e γ s (C i) (C j) z
  let L := fderiv ℝ (pathChart e γ s (C i) (C j)) z
  have hu : u ∈ (C j).target := (C j).toPartialEquiv.map_source hy
  have he := top_read_chart C ρ hb.1 a.val j u hu
  rw [show (C j).symm u = walk e γ s ((C i).symm z) from (C j).toPartialEquiv.left_inv hy] at he
  have hv : ρ i z = L.det * ρ j u := by
    have hh := transported_volume C ρ R e r h hs hb s i j z hz hp ht hy
    rw [abs_of_pos (walk_det_pos C ρ R e r h hs hb s i j z hz hp ht hy)] at hh
    exact hh
  have hd : coord (C i) (moved e r h s a).val z unit =
      L.det • coord (C j) a.val u unit := by
    rw [moved_coord e r h s a _ _ _ hz hy]
    exact top_transform (coord (C j) a.val u) L unit
  rw [he,top_read_chart C ρ hb.1 _ i z hz,hd,Complex.smul_re,smul_eq_mul]
  apply (div_eq_div_iff (hb.1.2.2.1 i z hz).ne' (hb.1.2.2.1 j _ hu).ne').mpr
  rw [hv]
  ring

theorem moved_cross (h : collared e γ r) (hs : straight_end C R e) (hb : energy_book C ρ R)
    (s : ℝ) (a b : NForm M 2) (p : M) (hp : 0 < r p) (ht : 0 < r p+s) :
    cross C ρ (moved e r h s a) (moved e r h s b) p = cross C ρ a b (walk e γ s p) := by
  have he : moved e r h s (pair22 a b) = pair22 (moved e r h s a) (moved e r h s b) :=
    pb_pair22 a b (walk_smooth e r h s)
  unfold cross
  rw [← he]
  exact moved_top C ρ R e r h hs hb s _ p hp ht

theorem moved_two (h : collared e γ r) (hs : straight_end C R e)
    (s : ℝ) (a : NForm M 2) (i j : ι) (z : Plane) (hz : z ∈ (C i).target)
    (hp : 0 < r ((C i).symm z)) (ht : 0 < r ((C i).symm z)+s)
    (hy : walk e γ s ((C i).symm z) ∈ (C j).source) :
    (∑ k, ‖blocks C R (moved e r h s a) i z k‖ ^ 2) =
    ∑ k, ‖blocks C R a j (pathChart e γ s (C i) (C j) z) k‖ ^ 2 := by
  obtain ⟨g,h1,h2⟩ := transported_frames C R e r h hs s i j z hz hp ht hy
  apply two_invariant _ _ _ _ _ g h1 h2
  intro v w
  rw [moved_coord e r h s a _ _ _ hz hy,ContinuousAlternatingMap.compContinuousLinearMap_apply]
  apply congrArg (coord (C j) a.val (pathChart e γ s (C i) (C j) z))
  funext k
  fin_cases k <;> rfl

theorem moved_anti (h : collared e γ r) (hs : straight_end C R e) (hb : energy_book C ρ R)
    (s : ℝ) (a : NForm M 2) (ha : polar C R a (-1)) (i : ι) (z : Plane) (hz : z ∈ (C i).target)
    (hp : 0 < r ((C i).symm z)) (ht : 0 < r ((C i).symm z)+s) :
    ∀ k, blocks C R (moved e r h s a) i z (complementaryPair k) =
      (-1:ℝ) • blocks C R (moved e r h s a) i z k := by
  obtain ⟨j,hy⟩ := hb.1.1 (walk e γ s ((C i).symm z))
  apply anti_slots
  rw [← cross_chart C ρ R hb _ _ i z hz,moved_cross C ρ R e r h hs hb _ _ _ _ hp ht,
    moved_two C R e r h hs _ _ i j z hz hp ht hy]
  have he := cross_anti C ρ R hb a ha j _ ((C j).toPartialEquiv.map_source hy)
  rw [show (C j).symm ((C j) (walk e γ s ((C i).symm z))) = walk e γ s ((C i).symm z) from
    (C j).toPartialEquiv.left_inv hy] at he
  exact he
#print axioms moved_top
#print axioms moved_cross
#print axioms moved_two
#print axioms moved_anti
end Knot036.Tail
end
