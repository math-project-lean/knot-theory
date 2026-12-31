import Mathlib.Geometry.Manifold.ChartedSpace
import Mathlib.Topology.FiberBundle.Basic
import Mathlib.Topology.Compactness.Lindelof
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false

open Set TopologicalSpace MeasureTheory

run_cmd Lean.logInfo "COUNTABLE_CHART_COVER_BEGIN_NOT_PASS"

namespace KnotHolonomy.ProofExecution20261113.CountableChartCover

universe u v w z
variable {M : Type u} {H : Type v} {F : Type w} {V : M → Type z}
variable [TopologicalSpace M] [TopologicalSpace H] [TopologicalSpace F]
variable [TopologicalSpace (Bundle.TotalSpace F V)] [∀ p, TopologicalSpace (V p)]
variable [ChartedSpace H M] [FiberBundle F V]

/-- A genuine chart source intersected with the actual bundle base set. -/
def neighborhood (H : Type v) (F : Type w) (V : M → Type z)
    [TopologicalSpace H] [TopologicalSpace F]
    [TopologicalSpace (Bundle.TotalSpace F V)] [∀ p, TopologicalSpace (V p)]
    [ChartedSpace H M] [FiberBundle F V] (p : M) : Set M :=
  (chartAt H p).source ∩ (trivializationAt F V p).baseSet

theorem neighborhood_value (p : M) : neighborhood H F V p =
    (chartAt H p).source ∩ (trivializationAt F V p).baseSet := rfl

theorem neighborhood_open (p : M) : IsOpen (neighborhood H F V p) :=
  (chartAt H p).open_source.inter (trivializationAt F V p).open_baseSet

theorem neighborhood_self (p : M) : p ∈ neighborhood H F V p :=
  ⟨mem_chart_source H p, mem_baseSet_trivializationAt F V p⟩

variable [SecondCountableTopology M]

private theorem exists_centers : ∃ s : Set M, s.Countable ∧
    (Set.univ : Set M) ⊆ ⋃ p ∈ s, neighborhood H F V p := by
  apply isLindelof_univ.elim_countable_subcover (neighborhood H F V)
  · exact neighborhood_open
  · intro x hx
    exact Set.mem_iUnion.mpr ⟨x, neighborhood_self x⟩

/-- A chosen countable set of genuine chart and bundle centers. -/
noncomputable def selected : Set M := Classical.choose (exists_centers (H := H) (F := F) (V := V))

theorem selected_countable : (selected (H := H) (F := F) (V := V)).Countable :=
  (Classical.choose_spec (exists_centers (H := H) (F := F) (V := V))).1

theorem selected_cover : (Set.univ : Set M) ⊆
    ⋃ p ∈ selected (H := H) (F := F) (V := V), neighborhood H F V p :=
  (Classical.choose_spec (exists_centers (H := H) (F := F) (V := V))).2

/-- Decode without choosing a default point, including when the base is empty. -/
noncomputable def centers (n : ℕ) : Option M :=
  Option.map Subtype.val (@Encodable.decode (selected (H := H) (F := F) (V := V))
    (selected_countable (H := H) (F := F) (V := V)).toEncodable n)

theorem centers_value : centers (H := H) (F := F) (V := V) = fun n =>
    Option.map Subtype.val (@Encodable.decode (selected (H := H) (F := F) (V := V))
      (selected_countable (H := H) (F := F) (V := V)).toEncodable n) := rfl

/-- None gives the empty patch, and Some p gives the actual selected neighborhood. -/
noncomputable def patches (n : ℕ) : Set M :=
  match centers (H := H) (F := F) (V := V) n with
  | none => ∅
  | some p => neighborhood H F V p

theorem patches_value : patches (H := H) (F := F) (V := V) = fun n =>
    match centers (H := H) (F := F) (V := V) n with
    | none => ∅
    | some p => neighborhood H F V p := rfl

run_cmd Lean.logInfo "COUNTABLE_CHART_COVER_DATA_NOT_PASS"

theorem patches_open (n : ℕ) : IsOpen (patches (H := H) (F := F) (V := V) n) := by
  unfold patches
  split
  · exact isOpen_empty
  · exact neighborhood_open _

theorem patches_measurable [MeasurableSpace M] [BorelSpace M] (n : ℕ) :
    MeasurableSet (patches (H := H) (F := F) (V := V) n) :=
  (patches_open (H := H) (F := F) (V := V) n).measurableSet

theorem centers_enumerate (p : M) (hp : p ∈ selected (H := H) (F := F) (V := V)) :
    ∃ n, centers (H := H) (F := F) (V := V) n = some p := by
  let e := (selected_countable (H := H) (F := F) (V := V)).toEncodable
  let q : selected (H := H) (F := F) (V := V) := ⟨p, hp⟩
  refine ⟨@Encodable.encode _ e q, ?_⟩
  change Option.map Subtype.val (@Encodable.decode _ e (@Encodable.encode _ e q)) = some p
  rw [Encodable.encodek]
  rfl

theorem patches_cover (x : M) : ∃ n, x ∈ patches (H := H) (F := F) (V := V) n := by
  have hx := selected_cover (H := H) (F := F) (V := V) (Set.mem_univ x)
  rcases Set.mem_iUnion.mp hx with ⟨p, hp⟩
  rcases Set.mem_iUnion.mp hp with ⟨hps, hpx⟩
  obtain ⟨n, hn⟩ := centers_enumerate (H := H) (F := F) (V := V) p hps
  refine ⟨n, ?_⟩
  simpa [patches, hn] using hpx

theorem patches_membership (n : ℕ) (x : M)
    (hx : x ∈ patches (H := H) (F := F) (V := V) n) :
    ∃ p : M, centers (H := H) (F := F) (V := V) n = some p ∧
      x ∈ (chartAt H p).source ∧ x ∈ (trivializationAt F V p).baseSet := by
  cases hc : centers (H := H) (F := F) (V := V) n with
  | none => simp [patches, hc] at hx
  | some p =>
    refine ⟨p, rfl, ?_⟩
    simpa [patches, hc, neighborhood] using hx

run_cmd Lean.logInfo "COUNTABLE_CHART_COVER_SOURCE_EOF_NOT_PASS"
end KnotHolonomy.ProofExecution20261113.CountableChartCover
