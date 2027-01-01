import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG17DeckLinear
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG16ConsumerGG17
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Topology ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG17
open KnotHolonomy.FullContracts20261013 ASDAdjoint ASDGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG15Transport
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG14

/-- On the literal original branch axis every deck coordinate map fixes the
initial point. This does not require the generator to have primitive order. -/
theorem deck_axis_fixed (nu : ℕ) (k : ℤ) (z : Model 4)
    (hz : normalProjection z = 0) : deckCoordinates nu k z = z := by
  have h2 := congrArg (fun a : Model 2 => a 0) hz
  have h3 := congrArg (fun a : Model 2 => a 1) hz
  have hz2 : z 2 = 0 := by simpa [normalProjection_coordinates] using h2
  have hz3 : z 3 = 0 := by simpa [normalProjection_coordinates] using h3
  rw [deckCoordinates_coordinates]
  simp only [hz, map_zero]
  ext i
  fin_cases i <;> simp [hz2,hz3]

/-- These produced native boxes form an actual neighbourhood basis, so a
smaller box can be chosen inside simultaneous frame/deck-frame domains. -/
theorem exists_fixedNativeBox_subset (z : Model 4) (U : Set (Model 4))
    (hU : IsOpen U) (hz : z ∈ U) :
    ∃ δ : ℝ, 0 < δ ∧ fixedNativeBox z δ ⊆ U := by
  have ho : IsOpen ((nativeClockHomeomorph z) ⁻¹' U) :=
    hU.preimage (nativeClockHomeomorph z).continuous
  have h0 : (0 : Fin 4 → ℝ) ∈ (nativeClockHomeomorph z) ⁻¹' U := by
    simpa [nativeClockHomeomorph] using hz
  obtain ⟨δ,hδ,hd⟩ := Metric.isOpen_iff.mp ho 0 h0
  refine ⟨δ,hδ,?_⟩
  intro x hx
  rcases hx with ⟨a,ha,rfl⟩
  exact hd ha

/-- Positive actual overlap box for the original produced frame and its deck
translate. Both domain inclusions are constructed, not supplied as premises. -/
theorem exists_deck_frame_box (nu : ℕ) (k : ℤ) (z : Model 4)
    (hz : normalProjection z = 0) (r : ℝ) (hr : 0 < r) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ r ∧
      fixedNativeBox z δ ⊆ fixedNativeBox z r ∧
      Set.MapsTo (deckCoordinates nu k) (fixedNativeBox z δ) (fixedNativeBox z r) := by
  let U := fixedNativeBox z r
  have hU : IsOpen U := fixedNativeBox_isOpen z r
  have hc : z ∈ U := fixedNativeBox_center z hr
  have hDc : deckCoordinates nu k z ∈ U := by rw [deck_axis_fixed nu k z hz]; exact hc
  have ho : IsOpen (U ∩ (deckCoordinates nu k) ⁻¹' U) :=
    hU.inter (hU.preimage (deckCoordinateCLM nu k).continuous)
  obtain ⟨a,ha,hsub⟩ := exists_fixedNativeBox_subset z _ ho ⟨hc,hDc⟩
  refine ⟨min a r,lt_min ha hr,min_le_right _ _,?_,?_⟩
  · intro x hx
    exact (hsub (fixedNativeBox_mono z (min_le_left a r) hx)).1
  · intro x hx
    exact (hsub (fixedNativeBox_mono z (min_le_left a r) hx)).2

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG17
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG17.deck_axis_fixed
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG17.exists_deck_frame_box
