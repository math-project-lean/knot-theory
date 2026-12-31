import KnotHolonomy.ProofExecution20261113.OriginalAxisCoulombCoverKeepsItsActualFundamentalDeck
import KnotHolonomy.ProofExecution20261113.OriginalCoulombCocycleHasItsActualSmoothProjectionAndPolarMap
import KnotHolonomy.ProofExecution20261113.OriginalRelativeCoulombOverlapKeepsItsActualLimit

noncomputable section
open Set Filter Matrix KnotHolonomy.FullContracts20261013
open scoped _root_.Topology ContDiff BigOperators InnerProductSpace Matrix Matrix.Norms.L2Operator
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option maxHeartbeats 18000000

namespace KnotHolonomy.ProofExecution20261113.OriginalOrbitCocycleBuildsItsActualSmoothPolarCover

universe u

open KnotHolonomy.Analysis.SU2BoundaryPlane (SU2)
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4)
open OriginalFiniteDeckKeepsItsActualSpatialAndAdjointActions (DeckGroup actualFiniteDeckLift)
open OriginalAxisCoulombCoverKeepsItsActualFundamentalDeck (orbitCoverOpen orbitCoverCutoff orbitCoverPerm)
open OriginalFiniteCoulombCocycleHasItsAmbientProjection
  (AmbientMatrix actualWeight actualColumn localProjection SupportedCutoffs ActualCocycle deckBlocks)
open OriginalAmbientCoulombProjectionHasItsSmoothComparison (NativeDeckLaw quaternionicConj)
open OriginalCoulombCocycleHasItsActualSmoothProjectionAndPolarMap
  (actualSignProjection actualPolarComparison IsNativeProjection)

def orbitSaturation {ν : ℕ} (O : DeckGroup ν → E4 ≃ₗᵢ[ℝ] E4) (K : Set E4) : Set E4 :=
  ⋃ g : DeckGroup ν, O g '' K

def ExpectedActualFiniteCompactCoverHasSameSupportedCutoffs : Prop :=
  ∀ (I : Type u) [Fintype I] (K : Set E4) (U : I → Set E4),
    IsCompact K → (∀ i, IsOpen (U i)) → K ⊆ ⋃ i, U i →
    ∃ η : I → E4 → ℝ, (∀ i, ContDiff ℝ ∞ (η i) ∧ HasCompactSupport (η i)) ∧
      SupportedCutoffs U η ∧ ∀ x ∈ K, ∃ i, 0 < η i x

def ExpectedActualFiniteOrbitCutoffsGiveTheirOwnInvariantOpenBuffer : Prop :=
  ∀ (ν : ℕ) [NeZero ν] (I : Type u) [Fintype I]
    (O : DeckGroup ν → E4 ≃ₗᵢ[ℝ] E4) (c : I → E4) (r : I → ℝ)
    (K : Set E4) (η : I → E4 → ℝ),
    let U := fun i => Metric.ball (c i) (r i / 8)
    let V := orbitCoverOpen O U
    let ψ := orbitCoverCutoff O η
    let p := fun g : DeckGroup ν => orbitCoverPerm (I := I) g
    let K' := orbitSaturation O K
    let Ω := {x : E4 | ∃ q, 0 < ψ q x}
    IsCompact K → (∀ x, O 1 x = x) → (∀ g d x, O (g * d) x = O g (O d x)) →
    (∀ i, ContDiff ℝ ∞ (η i) ∧ HasCompactSupport (η i)) →
    SupportedCutoffs U η → (∀ x ∈ K, ∃ i, 0 < η i x) →
    IsCompact K' ∧ K ⊆ K' ∧ IsOpen Ω ∧ K' ⊆ Ω ∧ Ω ⊆ ⋃ q, V q ∧
    (∀ g, MapsTo (O g) K' K' ∧ MapsTo (O g) Ω Ω) ∧
    (∀ g q, O g '' V q = V (p g q)) ∧
    SupportedCutoffs V ψ ∧ (∀ q, ContDiff ℝ ∞ (ψ q) ∧ HasCompactSupport (ψ q)) ∧
    (∀ g q x, actualWeight ψ (p g q) (O g x) = actualWeight ψ q x) ∧
    ∀ x ∈ Ω, ∑ q, (actualWeight ψ q x)^2 = 1

def ExpectedActualOrbitCocycleAndCompactWindowGiveTheirSameSmoothPolarRealization : Prop :=
  ∀ (ν ell : ℕ) [NeZero ν] (I : Type u) [Fintype I] [DecidableEq I]
    (O : DeckGroup ν → E4 ≃ₗᵢ[ℝ] E4) (c : I → E4) (r : I → ℝ) (K : Set E4)
    (h : (DeckGroup ν × I) → (DeckGroup ν × I) → E4 → SU2),
    let τ := actualFiniteDeckLift ν ell
    let U := fun i => Metric.ball (c i) (r i / 8)
    let V := orbitCoverOpen O U
    let K' := orbitSaturation O K
    let p := fun g : DeckGroup ν => orbitCoverPerm (I := I) g
    let B := fun g : DeckGroup ν => deckBlocks (p g) (fun _ (_ : E4) => τ g) (0 : E4)
    IsCompact K → K ⊆ ⋃ i, U i →
    (∀ x, O 1 x = x) → (∀ g d x, O (g * d) x = O g (O d x)) →
    NativeDeckLaw (fun g x => O g x) B → ActualCocycle V h →
    (∀ i j, ContinuousOn (fun x => (h i j x : Matrix2)) (V i ∩ V j)) →
    (∀ g i j x, x ∈ V i → x ∈ V j → h (p g i) (p g j) (O g x) = τ g * h i j x * (τ g)⁻¹) →
    ∃ (η : I → E4 → ℝ) (P S : E4 → AmbientMatrix (DeckGroup ν × I)) (W : Set E4),
      let ψ := orbitCoverCutoff O η
      let Ω := {x : E4 | ∃ q, 0 < ψ q x}
      let Q := fun x => actualSignProjection (S x)
      let R := fun x => actualPolarComparison (P x) (Q x)
      SupportedCutoffs U η ∧ (∀ i, ContDiff ℝ ∞ (η i) ∧ HasCompactSupport (η i)) ∧
      (∀ x ∈ K, ∃ i, 0 < η i x) ∧ IsCompact K' ∧ K ⊆ K' ∧
      IsOpen W ∧ K' ⊆ W ∧ W ⊆ Ω ∧ (∀ g, MapsTo (O g) W W) ∧
      (∀ i x, x ∈ Ω → x ∈ V i → P x = localProjection ψ h i x) ∧
      (∀ x ∈ Ω, IsNativeProjection (P x)) ∧ ContinuousOn P Ω ∧ ContDiff ℝ ∞ S ∧
      ContDiffOn ℝ ∞ Q W ∧ (∀ x ∈ W, IsNativeProjection (Q x) ∧ ‖Q x - P x‖ < 1) ∧
      (∀ x ∈ K', ‖Q x - P x‖ < (1 / 4 : ℝ)) ∧ ContinuousOn R W ∧
      (∀ g x, x ∈ W → Q (O g x) = B g * Q x * (B g)ᴴ ∧ R (O g x) = B g * R x * (B g)ᴴ) ∧
      ∀ x ∈ W, (R x)ᴴ * R x = P x ∧ R x * (R x)ᴴ = Q x ∧
        Q x * R x = R x ∧ R x * P x = R x ∧ quaternionicConj (R x) = R x


open OriginalRelativeCoulombOverlapKeepsItsActualLimit
  (the_actual_compact_overlap_has_its_common_supported_cutoff)
open OriginalAxisCoulombCoverKeepsItsActualFundamentalDeck
  (the_actual_deck_orbit_cover_keeps_its_same_supports_and_weights)
open OriginalFiniteCoulombCocycleHasItsAmbientProjection
  (the_actual_finite_cutoffs_normalize_on_their_same_cover)
open OriginalCoulombCocycleHasItsActualSmoothProjectionAndPolarMap
  (the_actual_coulomb_cocycle_has_its_same_smooth_deck_equivariant_projection)

private theorem one_chart_cutoff (U : Set E4) (x : E4) (hU : IsOpen U) (hx : x ∈ U) :
    ∃ (f : E4 → ℝ) (N : Set E4), IsOpen N ∧ x ∈ N ∧
      ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ tsupport f ⊆ U ∧
      (∀ y, 0 ≤ f y) ∧ ∀ y ∈ N, f y = 1 := by
  obtain ⟨χ, N, hN, hxN, _, hχ, hc, hs, hOne⟩ :=
    the_actual_compact_overlap_has_its_common_supported_cutoff
      {x} U isCompact_singleton hU (singleton_subset_iff.mpr hx)
  refine ⟨χ * χ, N, hN, hxN (mem_singleton x), hχ.mul hχ, hc.mul_right,
    tsupport_mul_subset_left.trans hs, fun y => mul_self_nonneg (χ y), ?_⟩
  intro y hy
  simp [hOne y hy]

theorem the_actual_finite_compact_cover_has_same_supported_cutoffs :
    ExpectedActualFiniteCompactCoverHasSameSupportedCutoffs.{u} := by
  intro I _ K U hK hOpen hCover
  classical
  have hChart (x : K) : ∃ i, (x : E4) ∈ U i := mem_iUnion.mp (hCover x.2)
  choose i hi using hChart
  choose f N hN hxN hSmooth hCompact hSupport hNonneg hOne using
    fun x : K => one_chart_cutoff (U (i x)) x (hOpen (i x)) (hi x)
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover N hN
    (fun x hx => mem_iUnion.mpr ⟨(⟨x, hx⟩ : K), hxN ⟨x, hx⟩⟩)
  let slots (j : I) := s.filter (fun x => i x = j)
  let η (j : I) (x : E4) := ∑ y ∈ slots j, f y x
  let L (j : I) := ⋃ y ∈ slots j, tsupport (f y)
  have hL (j : I) : IsCompact (L j) :=
    (slots j).isCompact_biUnion fun y _ => hCompact y
  have hηL (j : I) : tsupport (η j) ⊆ L j := by
    apply (hL j).isClosed.closure_subset_iff.mpr
    intro x hx
    by_contra hxL
    apply hx
    exact Finset.sum_eq_zero fun y hy => by
      by_contra hfy
      exact hxL (mem_iUnion₂.mpr ⟨y, hy, subset_closure hfy⟩)
  have hLU (j : I) : L j ⊆ U j := by
    intro x hx
    obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.mp hx
    have hyj := (Finset.mem_filter.mp hy).2
    simpa only [hyj] using hSupport y hxy
  refine ⟨η, fun j => ⟨ContDiff.sum (fun y _ => hSmooth y),
    (hL j).of_isClosed_subset isClosed_closure (hηL j)⟩,
    fun j => ⟨fun x => Finset.sum_nonneg (fun y _ => hNonneg y x),
      (hηL j).trans (hLU j)⟩, ?_⟩
  intro x hx
  obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.mp (hs hx)
  have hSlot : y ∈ slots (i y) := Finset.mem_filter.mpr ⟨hy, rfl⟩
  refine ⟨i y, lt_of_lt_of_le (show 0 < f y x by rw [hOne y x hxy]; exact zero_lt_one) ?_⟩
  exact Finset.single_le_sum (fun j _ => hNonneg j x) hSlot

theorem the_actual_finite_orbit_cutoffs_give_their_own_invariant_open_buffer :
    ExpectedActualFiniteOrbitCutoffsGiveTheirOwnInvariantOpenBuffer.{u} := by
  intro ν _ I _ O c r K η U V ψ p K' Ω hK hOne hMul hη hSupport hPositive
  have hK' : IsCompact K' := isCompact_iUnion fun g => hK.image (O g).continuous
  have hKK' : K ⊆ K' := by
    intro x hx
    exact mem_iUnion.mpr ⟨1, x, hx, hOne x⟩
  have hDeckK (g : DeckGroup ν) : MapsTo (O g) K' K' := by
    intro y hy
    obtain ⟨d, x, hx, rfl⟩ := mem_iUnion.mp hy
    exact mem_iUnion.mpr ⟨g * d, x, hx, hMul g d x⟩
  -- The global transport identities have no compact-window hypothesis.
  obtain ⟨_, hIdentity, hDeckV, hDeckψ, hWeight, hSupportψ, hSmoothψ, _, _⟩ :=
    the_actual_deck_orbit_cover_keeps_its_same_supports_and_weights
      ν I O U η ∅ c r (fun _ => rfl) hOne hMul
      (fun _ _ hx => hx.elim) (fun _ hx => hx.elim) hSupport (fun i => (hη i).1)
  have hDeckΩ (g : DeckGroup ν) : MapsTo (O g) Ω Ω := by
    rintro x ⟨q, hq⟩
    have hTransport : ψ (p g q) (O g x) = ψ q x := hDeckψ g q x
    exact ⟨p g q, hTransport.symm ▸ hq⟩
  have hKΩ : K ⊆ Ω := by
    intro x hx
    obtain ⟨i, hi⟩ := hPositive x hx
    have hBase : ψ (1, i) x = η i x := congrFun (hIdentity i).2 x
    exact ⟨(1, i), hBase.symm ▸ hi⟩
  have hK'Ω : K' ⊆ Ω := by
    intro y hy
    obtain ⟨g, x, hx, rfl⟩ := mem_iUnion.mp hy
    exact hDeckΩ g (hKΩ hx)
  have hOpenΩ : IsOpen Ω := by
    have hUnion : Ω = ⋃ q, {x | 0 < ψ q x} := by
      ext x
      simp only [Ω, mem_ofPred_eq, mem_iUnion]
    rw [hUnion]
    exact isOpen_iUnion (fun q => isOpen_lt continuous_const (hSmoothψ q).continuous)
  have hΩV : Ω ⊆ ⋃ q, V q := by
    rintro x ⟨q, hq⟩
    exact mem_iUnion.mpr ⟨q, (hSupportψ q).2 (subset_closure (ne_of_gt hq))⟩
  have hCompactψ (q : DeckGroup ν × I) : HasCompactSupport (ψ q) :=
    (hη q.2).2.comp_homeomorph (O q.1).symm.toHomeomorph
  have hNorm := (the_actual_finite_cutoffs_normalize_on_their_same_cover
    (DeckGroup ν × I) V Ω ψ hSupportψ (fun _ hx => hx)).2.2.2.1
  exact ⟨hK', hKK', hOpenΩ, hK'Ω, hΩV, fun g => ⟨hDeckK g, hDeckΩ g⟩, hDeckV,
    hSupportψ, fun q => ⟨hSmoothψ q, hCompactψ q⟩, hWeight, hNorm⟩

theorem the_actual_orbit_cocycle_and_compact_window_give_their_same_smooth_polar_realization :
    ExpectedActualOrbitCocycleAndCompactWindowGiveTheirSameSmoothPolarRealization.{u} := by
  intro ν ell _ I _ _ O c r K h τ U V K' p B hK hCover hOne hMul hDeck hCocycle hCont hTransition
  obtain ⟨η, hη, hSupport, hPos⟩ :=
    the_actual_finite_compact_cover_has_same_supported_cutoffs I K U hK
      (fun _ => Metric.isOpen_ball) hCover
  let ψ := orbitCoverCutoff O η
  let Ω := {x : E4 | ∃ q, 0 < ψ q x}
  obtain ⟨hK', hKK', hOpenΩ, hK'Ω, hΩV, hDeckMaps, hDeckV, hSupportψ, hψ, hWeight, _⟩ :=
    the_actual_finite_orbit_cutoffs_give_their_own_invariant_open_buffer ν I O c r K η hK
      hOne hMul hη hSupport hPos
  have hOpenV (q : DeckGroup ν × I) : IsOpen (V q) :=
    (O q.1).toHomeomorph.isOpenMap _ Metric.isOpen_ball
  have hDeckChart (g : DeckGroup ν) (q : DeckGroup ν × I) :
      MapsTo (O g) (V q) (V (p g q)) := by
    intro x hx
    have hImage : O g '' V q = V (p g q) := hDeckV g q
    rw [← hImage]
    exact mem_image_of_mem (O g) hx
  obtain ⟨P, S, W, hPolar⟩ :=
    the_actual_coulomb_cocycle_has_its_same_smooth_deck_equivariant_projection
      (DeckGroup ν × I) (DeckGroup ν) (fun g x => O g x) p (fun g _ => τ g)
      V K' Ω ψ h hDeck hK' hOpenΩ hK'Ω hΩV hOpenV
      (fun g => ⟨(hDeckMaps g).2, (hDeckMaps g).1⟩) hDeckChart
      (fun q => (hψ q).1) hSupportψ (fun _ hx => hx) hWeight hCocycle hCont hTransition
  exact ⟨η, P, S, W, hSupport, hη, hPos, hK', hKK', hPolar⟩

end KnotHolonomy.ProofExecution20261113.OriginalOrbitCocycleBuildsItsActualSmoothPolarCover
