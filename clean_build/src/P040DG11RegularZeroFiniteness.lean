import DG11R1005LocalDerivative
import Mathlib.Topology.DiscreteSubset

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
open Set Function Metric Filter Topology DifferentialGeometry.Topology
open scoped unitInterval

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P040DG11
open KnotHolonomy.Dots.SharedGeometry DG11R1005
variable {X : Type} [TopologicalSpace X]

/-- Local geometric transversality data in the actual source chart. The
normal zero set is identified with the actual diagonal preimage; neither
an isolated-zero assertion nor any homology or count is supplied. -/
structure RegularZeroCoordinates (Z : Set X) (p : X) where
  chart : OpenPartialHomeomorph X E4
  point_source : p ∈ chart.source
  centered : chart p = 0
  window : Set E4
  window_open : IsOpen window
  zero_window : (0:E4) ∈ window
  normal : E4 → E4
  normal_continuous : ContinuousOn normal window
  derivative : E4 ≃L[ℝ] E4
  has_derivative : HasFDerivAt normal (derivative:E4 →L[ℝ] E4) 0
  zeros : ∀ q ∈ chart.source, chart q ∈ window → (normal (chart q) = 0 ↔ q ∈ Z)

theorem RegularZeroCoordinates.isolated {Z : Set X} {p : X}
    (c : RegularZeroCoordinates Z p) (hp : p ∈ Z) :
    ∃ U : Set X, IsOpen U ∧ p ∈ U ∧ ∀ q ∈ U, q ∈ Z → q = p := by
  have hpw : c.chart p ∈ c.window := by
    rw [c.centered]
    exact c.zero_window
  have hz : c.normal 0 = 0 := by
    simpa only [c.centered] using (c.zeros p c.point_source hpw).mpr hp
  obtain ⟨r,hr,inside,F,Fval,Fpair,_⟩ := local_derivative_relative_sign
    c.normal c.window c.window_open c.zero_window c.normal_continuous c.derivative hz c.has_derivative
  have hb : ball (0:E4) r ∈ 𝓝 (c.chart p) := by
    rw [c.centered]
    exact Metric.ball_mem_nhds _ hr
  have hn : c.chart.source ∩ c.chart ⁻¹' ball (0:E4) r ∈ 𝓝 p :=
    inter_mem (c.chart.open_source.mem_nhds c.point_source)
      ((c.chart.continuousAt c.point_source).preimage_mem_nhds hb)
  obtain ⟨U,hU,Uopen,pU⟩ := mem_nhds_iff.mp hn
  refine ⟨U,Uopen,pU,?_⟩
  intro q qU qZ
  have qsource := (hU qU).1
  have qball := (hU qU).2
  have qzero : c.normal (c.chart q) = 0 := (c.zeros q qsource (inside qball)).mpr qZ
  have qcoord : c.chart q = 0 := by
    by_contra ne
    let w : ball (0:E4) r := ⟨c.chart q,qball⟩
    have wn : w ∈ ({(⟨0,mem_ball_self hr⟩ : ball (0:E4) r)} : Set (ball (0:E4) r))ᶜ := by
      intro e
      exact ne (congrArg Subtype.val (Set.mem_singleton_iff.mp e))
    have fw : F w = 0 := (Fval w).trans qzero
    exact (Fpair wn) (Set.mem_singleton_iff.mpr fw)
  exact c.chart.injOn qsource c.point_source (qcoord.trans c.centered.symm)

/-- Compactness and actual regularity construct the finite diagonal zero
set. Finiteness is an output of the local derivative argument. -/
theorem compact_regular_zeros_finite (Z : Set X) (compact : IsCompact Z)
    (coordinates : ∀ p : Z, RegularZeroCoordinates Z p.val) : Z.Finite := by
  apply compact.finite
  apply isDiscrete_iff_forall_mem_exists_isOpen.mpr
  intro p hp
  obtain ⟨U,Uopen,pU,unique⟩ := (coordinates ⟨p,hp⟩).isolated hp
  refine ⟨U,Uopen,?_⟩
  ext q
  constructor
  · intro hq
    exact Set.mem_singleton_iff.mpr (unique q hq.1 hq.2)
  · intro hq
    rw [Set.mem_singleton_iff.mp hq]
    exact ⟨pU,hp⟩

/-- The finite regular zero set admits disjoint actual source neighbourhoods.
Each can be intersected with its prescribed positive-chart window before
choosing the normal zero ball. -/
theorem compact_regular_zeros_separated [T2Space X] (Z : Set X) (compact : IsCompact Z)
    (coordinates : ∀ p : Z, RegularZeroCoordinates Z p.val) :
    Z.Finite ∧ ∃ U : X → Set X, (∀ p, p ∈ U p ∧ IsOpen (U p)) ∧ Z.PairwiseDisjoint U := by
  have fin := compact_regular_zeros_finite Z compact coordinates
  exact ⟨fin,fin.t2_separation⟩

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P040DG11
