import KnotHolonomy.Unknotting.DiagramEquivalence.EmbeddingStability

/-!
# Collision confinement near an actual regular circle slice

Every actual distinct-source collision of the base slice lies in a prescribed
open subset of Circle². Joint smoothness and actual differential regularity
then force all nearby collisions to remain in that open subset. Nearby slice
regularity is also derived uniformly. The base slice may self-intersect.

The diagonal is controlled by the actual local injectivity neighborhoods from
circle_parameterized_local_embedding. Outside the protected set, distinct base
points have unequal values, which persist by continuity. Compactness of Circle²
combines these pointwise neighborhoods. No embedding, finite-collision, local
chart, or uniform injectivity hypothesis is added to the smooth-circle API.
-/

noncomputable section
open Set Function Filter Topology Manifold
open scoped Manifold ContDiff
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Unknotting.DiagramEquivalence.RelativeCrossingStability

/-- Literal ordered non-diagonal collisions of an actual map. -/
def collisionPairs {X Y : Type*} (f : X → Y) : Set (X × X) :=
  {z | z.1 ≠ z.2 ∧ f z.1 = f z.2}

/-- The compact topological step. For smooth circles, the local-injectivity
hypothesis here is constructed below from actual differential regularity. -/
theorem eventually_collisions_subset_of_local_injectivity
    {P X Y : Type*} [TopologicalSpace P] [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace Y] [T2Space Y]
    {F : P × X → Y} {p₀ : P} {B : Set (X × X)}
    (hF : Continuous F) (hB : IsOpen B)
    (hbase : collisionPairs (fun x => F (p₀, x)) ⊆ B)
    (hlocal : ∀ x : X, ∃ U ∈ 𝓝 (p₀, x),
      ∀ p a b, (p, a) ∈ U → (p, b) ∈ U → F (p, a) = F (p, b) → a = b) :
    ∀ᶠ p in 𝓝 p₀, collisionPairs (fun x => F (p, x)) ⊆ B := by
  have hpoint : ∀ z : X × X, ∀ᶠ q : P × (X × X) in 𝓝 (p₀, z),
      (q.2.1 ≠ q.2.2 ∧ F (q.1, q.2.1) = F (q.1, q.2.2)) → q.2 ∈ B := by
    rintro ⟨a, b⟩
    by_cases hprotected : (a, b) ∈ B
    · filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds (hB.mem_nhds hprotected)] with q hq
      exact fun _ => hq
    · by_cases hab : a = b
      · subst b
        obtain ⟨U, hU, hi⟩ := hlocal a
        have h₁ : Continuous (fun q : P × (X × X) => (q.1, q.2.1)) := by fun_prop
        have h₂ : Continuous (fun q : P × (X × X) => (q.1, q.2.2)) := by fun_prop
        filter_upwards [h₁.continuousAt.preimage_mem_nhds hU,
          h₂.continuousAt.preimage_mem_nhds hU] with q hq₁ hq₂
        intro hq
        exact False.elim (hq.1 (hi q.1 q.2.1 q.2.2 hq₁ hq₂ hq.2))
      · have hne : F (p₀, a) ≠ F (p₀, b) := fun he => hprotected (hbase ⟨hab, he⟩)
        have h₁ : Continuous (fun q : P × (X × X) => F (q.1, q.2.1)) := by fun_prop
        have h₂ : Continuous (fun q : P × (X × X) => F (q.1, q.2.2)) := by fun_prop
        filter_upwards [(isClosed_eq h₁ h₂).isOpen_compl.mem_nhds hne] with q hq
        exact fun h => False.elim (hq h.2)
  have he := isCompact_univ.eventually_forall_of_forall_eventually
    (P := fun p z => (z.1 ≠ z.2 ∧ F (p, z.1) = F (p, z.2)) → z ∈ B)
    (fun z (_ : z ∈ (univ : Set (X × X))) => hpoint z)
  filter_upwards [he] with p hp
  exact fun z hz => hp z (mem_univ _) hz

section SmoothCircle
variable {P E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Actual differential regularity is uniformly preserved near the base
parameter, including when the base circle has self-intersections. -/
theorem eventually_regular
    {F : P × Circle → E} {p₀ : P}
    (hF : ContMDiff (𝓘(ℝ, P).prod (𝓡 1)) 𝓘(ℝ, E) ∞ F)
    (hreg : ∀ x, IsDiffImmersionAt (𝓡 1) 𝓘(ℝ, E) (fun y => F (p₀, y)) x) :
    ∀ᶠ p in 𝓝 p₀, ∀ x, IsDiffImmersionAt (𝓡 1) 𝓘(ℝ, E) (fun y => F (p, y)) x := by
  have he := isCompact_univ.eventually_forall_of_forall_eventually
    (P := fun p x => IsDiffImmersionAt (𝓡 1) 𝓘(ℝ, E) (fun y => F (p, y)) x)
    (fun x (_ : x ∈ (univ : Set Circle)) => by
      obtain ⟨U, hU, _, hr⟩ := circle_parameterized_local_embedding hF (hreg x)
      exact Filter.eventually_of_mem hU hr)
  filter_upwards [he] with p hp
  exact fun x => hp x (mem_univ _)

/-- The ordered collision sets are upper semicontinuous at an actual regular
circle slice: every nearby collision lies in any chosen open protection set
containing all base collisions. No global embedding is assumed. -/
theorem eventually_collisions_subset
    {F : P × Circle → E} {p₀ : P} {B : Set (Circle × Circle)}
    (hF : ContMDiff (𝓘(ℝ, P).prod (𝓡 1)) 𝓘(ℝ, E) ∞ F)
    (hreg : ∀ x, IsDiffImmersionAt (𝓡 1) 𝓘(ℝ, E) (fun y => F (p₀, y)) x)
    (hB : IsOpen B) (hbase : collisionPairs (fun x => F (p₀, x)) ⊆ B) :
    ∀ᶠ p in 𝓝 p₀, collisionPairs (fun x => F (p, x)) ⊆ B := by
  apply eventually_collisions_subset_of_local_injectivity hF.continuous hB hbase
  intro x
  obtain ⟨U, hU, hi, _⟩ := circle_parameterized_local_embedding hF (hreg x)
  exact ⟨U, hU, hi⟩

/-- Source-only form suitable for a protected pair of event arcs. Coefficient
and time can be combined into the single finite-dimensional parameter P. -/
theorem eventually_collisions_mem
    {F : P × Circle → E} {p₀ : P} {B : Set (Circle × Circle)}
    (hF : ContMDiff (𝓘(ℝ, P).prod (𝓡 1)) 𝓘(ℝ, E) ∞ F)
    (hreg : ∀ x, IsDiffImmersionAt (𝓡 1) 𝓘(ℝ, E) (fun y => F (p₀, y)) x)
    (hB : IsOpen B)
    (hbase : ∀ x y, x ≠ y → F (p₀, x) = F (p₀, y) → (x, y) ∈ B) :
    ∀ᶠ p in 𝓝 p₀, ∀ x y, x ≠ y → F (p, x) = F (p, y) → (x, y) ∈ B := by
  have he := eventually_collisions_subset hF hreg hB
    (fun z hz => hbase z.1 z.2 hz.1 hz.2)
  filter_upwards [he] with p hp
  exact fun x y hxy heq => hp ⟨hxy, heq⟩

/-- One common neighborhood simultaneously preserves actual regularity and
confines every actual non-diagonal collision to the protected source pairs. -/
theorem eventually_regular_and_collisions_mem
    {F : P × Circle → E} {p₀ : P} {B : Set (Circle × Circle)}
    (hF : ContMDiff (𝓘(ℝ, P).prod (𝓡 1)) 𝓘(ℝ, E) ∞ F)
    (hreg : ∀ x, IsDiffImmersionAt (𝓡 1) 𝓘(ℝ, E) (fun y => F (p₀, y)) x)
    (hB : IsOpen B)
    (hbase : ∀ x y, x ≠ y → F (p₀, x) = F (p₀, y) → (x, y) ∈ B) :
    ∀ᶠ p in 𝓝 p₀,
      (∀ x, IsDiffImmersionAt (𝓡 1) 𝓘(ℝ, E) (fun y => F (p, y)) x) ∧
      (∀ x y, x ≠ y → F (p, x) = F (p, y) → (x, y) ∈ B) :=
  (eventually_regular hF hreg).and (eventually_collisions_mem hF hreg hB hbase)

/-- An explicit open parameter neighborhood carrying both proved properties. -/
theorem exists_open_regular_collision_neighborhood
    {F : P × Circle → E} {p₀ : P} {B : Set (Circle × Circle)}
    (hF : ContMDiff (𝓘(ℝ, P).prod (𝓡 1)) 𝓘(ℝ, E) ∞ F)
    (hreg : ∀ x, IsDiffImmersionAt (𝓡 1) 𝓘(ℝ, E) (fun y => F (p₀, y)) x)
    (hB : IsOpen B)
    (hbase : ∀ x y, x ≠ y → F (p₀, x) = F (p₀, y) → (x, y) ∈ B) :
    ∃ U : Set P, IsOpen U ∧ p₀ ∈ U ∧ ∀ p ∈ U,
      (∀ x, IsDiffImmersionAt (𝓡 1) 𝓘(ℝ, E) (fun y => F (p, y)) x) ∧
      (∀ x y, x ≠ y → F (p, x) = F (p, y) → (x, y) ∈ B) := by
  obtain ⟨U, hUsub, hU, hp₀⟩ := mem_nhds_iff.mp (eventually_regular_and_collisions_mem hF hreg hB hbase)
  exact ⟨U, hU, hp₀, hUsub⟩

/-- A positive parameter radius gives the same actual regularity and collision
confinement, with no embedding assumption on the base event slice. -/
theorem exists_radius_regular_and_collisions_mem
    {F : P × Circle → E} {p₀ : P} {B : Set (Circle × Circle)}
    (hF : ContMDiff (𝓘(ℝ, P).prod (𝓡 1)) 𝓘(ℝ, E) ∞ F)
    (hreg : ∀ x, IsDiffImmersionAt (𝓡 1) 𝓘(ℝ, E) (fun y => F (p₀, y)) x)
    (hB : IsOpen B)
    (hbase : ∀ x y, x ≠ y → F (p₀, x) = F (p₀, y) → (x, y) ∈ B) :
    ∃ r : ℝ, 0 < r ∧ ∀ p, dist p p₀ < r →
      (∀ x, IsDiffImmersionAt (𝓡 1) 𝓘(ℝ, E) (fun y => F (p, y)) x) ∧
      (∀ x y, x ≠ y → F (p, x) = F (p, y) → (x, y) ∈ B) := by
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (eventually_regular_and_collisions_mem hF hreg hB hbase)
  exact ⟨r, hr, fun p hp => hball hp⟩

end SmoothCircle
end KnotHolonomy.Unknotting.DiagramEquivalence.RelativeCrossingStability
