import KnotHolonomy.FullContracts20261013.ASDSetup
import KnotHolonomy.ContractRevision20261020.PositiveWeights

/-!
Exact consequences of the fixed original weight and graph definitions.
These lemmas do not assert a counterexample to the full PRO002 contract.
They preserve the original Raw values except for its explicitly named weight.
-/

noncomputable section
open Set Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

namespace KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm

open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry

universe u v w

/-- Replacing the weight preserves all other literal fields of the original Raw. -/
def pro002_withWeight {K : Representative} {d : ImmersedDisk K}
    {ν : ℕ} {omega : ℝ} (S : ASDSetup.Raw.{u} d ν omega)
    (φ : ASDGeometry.Complement S.completion → ℝ) : ASDSetup.Raw.{u} d ν omega :=
  { S with weight := φ }

theorem pro002_withWeight_geometry_iff {K : Representative} {d : ImmersedDisk K}
    {ν : ℕ} {omega : ℝ} (S : ASDSetup.Raw.{u} d ν omega)
    (φ : ASDGeometry.Complement S.completion → ℝ) :
    (pro002_withWeight S φ).GeometryConditions ↔ S.GeometryConditions := by
  constructor <;> intro h
  · exact ⟨h.order_admissible, h.metric, h.volume, h.ambient_smooth, h.ambient_su2,
      h.parallelReduction, h.angular, h.normalReference, h.ends,
      h.atlasReduction, h.coverConnection⟩
  · exact ⟨h.order_admissible, h.metric, h.volume, h.ambient_smooth, h.ambient_su2,
      h.parallelReduction, h.angular, h.normalReference, h.ends,
      h.atlasReduction, h.coverConnection⟩

theorem pro002_withWeight_solution_eq {K : Representative} {d : ImmersedDisk K}
    {ν : ℕ} {omega : ℝ} (S : ASDSetup.Raw.{u} d ν omega)
    (φ : ASDGeometry.Complement S.completion → ℝ) :
    (pro002_withWeight S φ).Solution = S.Solution := rfl

theorem pro002_withWeight_boundaryIsFlat_iff
    {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d ν omega) (φ : ASDGeometry.Complement S.completion → ℝ) :
    (pro002_withWeight S φ).BoundaryIsFlat ↔ S.BoundaryIsFlat := Iff.rfl

theorem pro002_withWeight_endConditions_iff
    {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d ν omega) (φ : ASDGeometry.Complement S.completion → ℝ)
    (isR : Bool → Prop) :
    (pro002_withWeight S φ).EndWeightConditions isR ↔
      ASDDomains.OriginalEndRescalingCondition S.bundle S.atlas isR S.delta φ := Iff.rfl

/-- The original smooth orbifold scalar condition is closed under multiplication.
There is no positivity assumption on either complete-cover lift in this statement. -/
theorem pro002_originalOrbifoldScalar_mul
    {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
    (E : ASDSectors.FramedSU2Bundle.{u} d G) {ν : ℕ} {omega : ℝ}
    (atlas : ASDAdjoint.OrbifoldAtlas E ν omega)
    {φ ψ : ASDGeometry.Complement G → ℝ}
    (hφ : ASDDomains.OrbifoldScalar E atlas φ)
    (hψ : ASDDomains.OrbifoldScalar E atlas ψ) :
    ASDDomains.OrbifoldScalar E atlas (fun q => φ q * ψ q) := by
  intro s
  obtain ⟨f, hf, hmatchf, hdeckf⟩ := hφ s
  obtain ⟨g, hg, hmatchg, hdeckg⟩ := hψ s
  refine ⟨fun z => f z * g z, hf.mul hg, ?_, ?_⟩
  · intro z
    dsimp only
    rw [hmatchf z, hmatchg z]
  · intro k z hz
    dsimp only
    rw [hdeckf k z hz, hdeckg k z hz]

/-- A smooth positive complement multiplier with exact value one on both ends
preserves every original EndWeightConditions obligation, including the same rates.
Its complete-cover lift is allowed by the original condition to vanish on the axis. -/
theorem pro002_originalEndWeight_mul_neutral
    {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d ν omega) {isR : Bool → Prop}
    (hφ : S.EndWeightConditions isR)
    (ψ : ASDGeometry.Complement S.completion → ℝ)
    (hψ : ASDDomains.OriginalEndRescalingCondition S.bundle S.atlas
      (fun _ => False) (fun _ => 0) ψ) :
    (pro002_withWeight S (fun q => S.weight q * ψ q)).EndWeightConditions isR := by
  classical
  refine ⟨?_, pro002_originalOrbifoldScalar_mul S.bundle S.atlas hφ.2 hψ.2⟩
  refine ⟨hφ.1.1.mul hψ.1.1, ?_, hφ.1.2.2.1, ?_⟩
  · intro q
    refine ⟨mul_pos (hφ.1.2.1 q).1 (hψ.1.2.1 q).1, ?_⟩
    exact mul_le_one₀ (hφ.1.2.1 q).2 (hψ.1.2.1 q).1.le (hψ.1.2.1 q).2
  · intro side p ht hp
    dsimp only [pro002_withWeight]
    rw [hφ.1.2.2.2 side p ht hp, hψ.1.2.2.2 side p ht hp]
    simp

/-- Equality with the closure of a displayed graph forces one operator-norm
bound on every displayed graph pair. No totality assumption about the core is used. -/
theorem pro002_closedGraph_realization_bounds_every_core_row
    {X : Type v} {Y : Type w}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (P : Submodule ℝ X) (Q : Submodule ℝ Y) (L : P →L[ℝ] Q)
    (G : Set (X × Y))
    (hG : Set.range (fun x : P => ((x : X), ((L x : Q) : Y))) = closure G)
    {z : X × Y} (hz : z ∈ G) : ‖z.2‖ ≤ ‖L‖ * ‖z.1‖ := by
  have hz' : z ∈ Set.range (fun x : P => ((x : X), ((L x : Q) : Y))) := by
    rw [hG]
    exact subset_closure hz
  obtain ⟨x, hx⟩ := hz'
  rw [← hx]
  exact L.le_opNorm x

/-- An unbounded sequence of actual graph rows rules out any bounded exact
realization, even if some other input-core elements have no output row at all. -/
theorem pro002_unbounded_core_rows_exclude_bounded_closedGraph_realization
    {X : Type v} {Y : Type w}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (P : Submodule ℝ X) (Q : Submodule ℝ Y) (G : Set (X × Y))
    (hUnbounded : ∀ C : ℝ, ∃ z ∈ G, C * ‖z.1‖ < ‖z.2‖) :
    ¬ ∃ L : P →L[ℝ] Q,
      Set.range (fun x : P => ((x : X), ((L x : Q) : Y))) = closure G := by
  rintro ⟨L, hL⟩
  obtain ⟨z, hz, hlt⟩ := hUnbounded ‖L‖
  exact (not_lt_of_ge
    (pro002_closedGraph_realization_bounds_every_core_row P Q L G hL hz)) hlt

/-- The same bound is extracted directly from the original ASD `Realizes` value. -/
theorem pro002_originalRealizes_bounds_every_actual_core_row
    {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
    (E : ASDSectors.FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E)
    {ν : ℕ} {omega : ℝ} (atlas : ASDAdjoint.OrbifoldAtlas E ν omega)
    (g : ASDGeometry.Metric G) (μ : ASDGeometry.VolumeMeasure G)
    (Aref : ASDConfiguration.SmoothSU2Connection E)
    (Dref : ASDAdjoint.NativeAdjointConnection E J Aref.val.val)
    (m : ℕ) (φ : ASDGeometry.Complement G → ℝ)
    (a : ASDAdjoint.CovariantTensor E 1)
    (P : Submodule ℝ (ASDLinearization.SourceSpace μ m))
    (Q : Submodule ℝ (ASDLinearization.TargetSpace μ m))
    (L : P →L[ℝ] Q)
    (hL : ASDLinearization.Realizes E J atlas g μ Aref Dref m φ a P Q L)
    {z : ASDLinearization.SourceSpace μ m × ASDLinearization.TargetSpace μ m}
    (hz : z ∈ ASDLinearization.CoreGraph E J atlas g μ Aref Dref m φ a) :
    ‖z.2‖ ≤ ‖L‖ * ‖z.1‖ := by
  exact pro002_closedGraph_realization_bounds_every_core_row P Q L _ hL.2.2.2.2 hz

#print axioms pro002_withWeight_geometry_iff
#print axioms pro002_withWeight_solution_eq
#print axioms pro002_withWeight_boundaryIsFlat_iff
#print axioms pro002_withWeight_endConditions_iff
#print axioms pro002_originalOrbifoldScalar_mul
#print axioms pro002_originalEndWeight_mul_neutral
#print axioms pro002_closedGraph_realization_bounds_every_core_row
#print axioms pro002_unbounded_core_rows_exclude_bounded_closedGraph_realization
#print axioms pro002_originalRealizes_bounds_every_actual_core_row

end KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm
