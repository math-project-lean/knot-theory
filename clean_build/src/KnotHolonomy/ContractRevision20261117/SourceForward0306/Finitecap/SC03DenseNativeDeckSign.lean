import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC02ActualCalibratedInteriorTransfers
noncomputable section
set_option autoImplicit false
open Set Function Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC03

/-- On an open deck-overlap, a continuous signed Jacobian of a local
diffeomorphism is positive even at omitted points: verify positivity
on a dense regular locus and use nonvanishing at the omitted points. -/
theorem nativeDeckSign_extend {X : Type*} [TopologicalSpace X]
    {U D : Set X} (hU : IsOpen U) (hD : Dense D)
    (j : X → ℝ) (hc : ContinuousOn j U) (hnz : ∀ x ∈ U, j x ≠ 0)
    (hp : ∀ x ∈ U ∩ D, 0 < j x) : ∀ x ∈ U, 0 < j x := by
  intro x hx
  have he : x ∈ closure (U ∩ D) := by
    rw [mem_closure_iff]
    intro V hV hxV
    obtain ⟨y,hy,hyD⟩ := hD.inter_open_nonempty (U ∩ V) (hU.inter hV) ⟨x,hx,hxV⟩
    exact ⟨y,hy.2,hy.1,hyD⟩
  have hj0 : 0 ≤ j x := by
    by_contra! hneg
    have hn : {z | j z < 0} ∈ 𝓝 x :=
      (hc.continuousAt (hU.mem_nhds hx)).preimage_mem_nhds (Iio_mem_nhds hneg)
    obtain ⟨y,hy,hy'⟩ := mem_closure_iff_nhds.mp he _ hn
    exact (not_lt_of_ge (le_of_lt (hp y hy'))) hy
  exact lt_of_le_of_ne hj0 (Ne.symm (hnz x hx))

theorem nativeDeckSign_extend_product {X : Type*} [TopologicalSpace X]
    {U D : Set X} (hU : IsOpen U) (hD : Dense D)
    (s t j : X → ℝ) (hs : ContinuousOn s U) (ht : ContinuousOn t U)
    (hj : ContinuousOn j U)
    (hs' : ∀ x ∈ U, s x ^ 2 = 1) (ht' : ∀ x ∈ U, t x ^ 2 = 1)
    (hj' : ∀ x ∈ U, j x ≠ 0)
    (hp : ∀ x ∈ U ∩ D, 0 < s x * j x * t x) :
    ∀ x ∈ U, 0 < s x * j x * t x := by
  apply nativeDeckSign_extend hU hD (fun x => s x * j x * t x) ((hs.mul hj).mul ht)
  · intro x hx
    have a : s x ≠ 0 := by intro h; simpa [h] using hs' x hx
    have b : t x ≠ 0 := by intro h; simpa [h] using ht' x hx
    exact mul_ne_zero (mul_ne_zero a (hj' x hx)) b
  · exact hp

#print axioms nativeDeckSign_extend_product
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC03
