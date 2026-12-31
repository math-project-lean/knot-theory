import KnotHolonomy.Family.KnotComplement
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.Algebra.Support

/-!
# Actual compact support from knot-image collar locality

The domain is the literal open complement of the actual knot in S3. A
positive distance threshold constructs a closed compact set in S3, contained
in that open complement, and its genuine subtype lift is compact. Vanishing
on the distance collar supplies support containment, hence compact support.
No compact exterior, punctured tube compactness, or support certificate is input.
This generic supplier does not assert locality of any full connection or CS form.
-/
noncomputable section
open Set Function Filter Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
universe u v
namespace KnotHolonomy.Handoff20261011.KnotComplementCompactSupport
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Family.KnotComplement

/-- Actual metric distance in S3 to the original embedded knot image. -/
def knotImageDistance (K : Representative) (p : Complement K) : ℝ :=
  Metric.infDist (p : S3) (Set.range K)

/-- The literal closed distance carrier in the compact actual sphere. -/
def sphereCarrier (K : Representative) (δ : ℝ) : Set S3 :=
  {q | δ ≤ Metric.infDist q (Set.range K)}

/-- The literal lift of that distance carrier into the genuine open complement. -/
def compactCarrier (K : Representative) (δ : ℝ) : Set (Complement K) :=
  (fun p : Complement K => (p : S3)) ⁻¹' sphereCarrier K δ

theorem knotImageDistance_continuous (K : Representative) : Continuous (knotImageDistance K) :=
  (Metric.continuous_infDist_pt (Set.range K)).comp continuous_subtype_val

theorem sphereCarrier_isClosed (K : Representative) (δ : ℝ) : IsClosed (sphereCarrier K δ) :=
  isClosed_le continuous_const (Metric.continuous_infDist_pt (Set.range K))

/-- Compactness comes from the actual S3, not the noncompact open complement. -/
theorem sphereCarrier_isCompact (K : Representative) (δ : ℝ) : IsCompact (sphereCarrier K δ) :=
  (sphereCarrier_isClosed K δ).isCompact

/-- Positive separation removes the entire actual knot image. -/
theorem sphereCarrier_subset_complement (K : Representative) (δ : ℝ) (hδ : 0 < δ) :
    sphereCarrier K δ ⊆ (Set.range K)ᶜ := by
  intro q hq hqK
  have hzero := Metric.infDist_zero_of_mem hqK
  have hnonpos : δ ≤ 0 := by simpa only [sphereCarrier, Set.mem_setOf_eq, hzero] using hq
  exact (not_le_of_gt hδ) hnonpos

/-- The complement inclusion recovers the same actual sphere carrier. -/
theorem compactCarrier_image (K : Representative) (δ : ℝ) (hδ : 0 < δ) :
    (fun p : Complement K => (p : S3)) '' compactCarrier K δ = sphereCarrier K δ := by
  apply Set.image_preimage_eq_of_subset
  intro q hq
  exact ⟨⟨q, sphereCarrier_subset_complement K δ hδ hq⟩, rfl⟩

theorem compactCarrier_isClosed (K : Representative) (δ : ℝ) :
    IsClosed (compactCarrier K δ) :=
  (sphereCarrier_isClosed K δ).preimage continuous_subtype_val

/-- A compact S3 subset contained in the inclusion range has a compact subtype lift. -/
theorem compactCarrier_isCompact (K : Representative) (δ : ℝ) (hδ : 0 < δ) :
    IsCompact (compactCarrier K δ) := by
  apply (Topology.IsEmbedding.subtypeVal.isCompact_iff).mpr
  rw [compactCarrier_image K δ hδ]
  exact sphereCarrier_isCompact K δ

variable {α : Type u} [Zero α]

/-- Literal collar vanishing yields support containment without continuity of f. -/
theorem support_subset_compactCarrier (K : Representative) (δ : ℝ)
    (f : Complement K → α)
    (hlocal : ∀ p, knotImageDistance K p < δ → f p = 0) :
    Function.support f ⊆ compactCarrier K δ := by
  intro p hp
  change f p ≠ 0 at hp
  change δ ≤ knotImageDistance K p
  by_contra hn
  exact hp (hlocal p (lt_of_not_ge hn))

/-- Closed-carrier containment survives closure of the ordinary support. -/
theorem tsupport_subset_compactCarrier (K : Representative) (δ : ℝ)
    (f : Complement K → α)
    (hlocal : ∀ p, knotImageDistance K p < δ → f p = 0) :
    tsupport f ⊆ compactCarrier K δ := by
  exact closure_minimal (support_subset_compactCarrier K δ f hlocal)
    (compactCarrier_isClosed K δ)

/-- Actual locality alone supplies genuine HasCompactSupport on the open complement. -/
theorem hasCompactSupport_of_collar_zero (K : Representative) (δ : ℝ) (hδ : 0 < δ)
    (f : Complement K → α)
    (hlocal : ∀ p, knotImageDistance K p < δ → f p = 0) :
    HasCompactSupport f :=
  (compactCarrier_isCompact K δ hδ).of_isClosed_subset (isClosed_tsupport f)
    (tsupport_subset_compactCarrier K δ f hlocal)

/-- One actual distance threshold gives one explicit carrier for all parameters. -/
theorem family_tsupport_subset_compactCarrier {A : Type v} (K : Representative) (δ : ℝ)
    (f : A → Complement K → α)
    (hlocal : ∀ a p, knotImageDistance K p < δ → f a p = 0) :
    ∀ a, tsupport (f a) ⊆ compactCarrier K δ :=
  fun a => tsupport_subset_compactCarrier K δ (f a) (hlocal a)

/-- The common compact carrier is constructed, not passed in as a uniform support certificate. -/
theorem family_exists_common_compactCarrier {A : Type v} (K : Representative) (δ : ℝ)
    (hδ : 0 < δ) (f : A → Complement K → α)
    (hlocal : ∀ a p, knotImageDistance K p < δ → f a p = 0) :
    ∃ C : Set (Complement K), IsCompact C ∧ ∀ a, tsupport (f a) ⊆ C :=
  ⟨compactCarrier K δ, compactCarrier_isCompact K δ hδ,
    family_tsupport_subset_compactCarrier K δ f hlocal⟩

theorem family_hasCompactSupport {A : Type v} (K : Representative) (δ : ℝ) (hδ : 0 < δ)
    (f : A → Complement K → α)
    (hlocal : ∀ a p, knotImageDistance K p < δ → f a p = 0) :
    ∀ a, HasCompactSupport (f a) :=
  fun a => hasCompactSupport_of_collar_zero K δ hδ (f a) (hlocal a)

end KnotHolonomy.Handoff20261011.KnotComplementCompactSupport
