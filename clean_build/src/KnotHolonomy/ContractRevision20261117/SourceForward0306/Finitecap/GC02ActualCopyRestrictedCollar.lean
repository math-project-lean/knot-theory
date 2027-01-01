import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC02SignedCollarRestriction
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC02ActualSignedCollarBiSmooth
noncomputable section
set_option autoImplicit false
open Set Filter Bundle Manifold
open scoped ContDiff Manifold Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC02
open KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01

/-- The literal two-copy image of a half-collar; both signs use the same
original clock and exactly the original gluing relation. -/
def originalDoubleCollarImage {A : Type*} (B : Set A) (γ : A × ℝ → A) (r : ℝ) : Set (Double B) :=
  projection B ⁻¹' (γ '' (B ×ˢ Ico 0 r))

private theorem abs_signedNormal_eq {t : ℝ} (h : 0 ≤ t) (side : Bool) :
    |signedNormal side t| = t := by
  cases side <;> simp [signedNormal,abs_of_nonneg h]

/-- Identification of the whole reduced collar, not just of points already
known to lie in a chart. The inverse is the literal original γ at absolute
time and the structurally correct original copy. -/
theorem originalDoubleCollar_restricted_geometry {A : Type*} [TopologicalSpace A]
    (B : Set A) (γ : A × ℝ → A) (ε r : ℝ) (hr : r ≤ ε)
    (Φ Ψ : OpenPartialHomeomorph (Double B) (B × ℝ))
    (hΦs : Φ.source = originalDoubleCollarImage B γ ε)
    (hcopy : ∀ (b : B) (side : Bool) (t : ℝ), t ∈ Ico 0 ε →
      Φ (inclusion B side (γ (b.val,t))) = (b,signedNormal side t))
    (hΨs : Ψ.source = Φ.source ∩ Φ ⁻¹' signedSlab B r)
    (hΨt : Ψ.target = signedSlab B r)
    (hmap : (Ψ : Double B → B × ℝ) = Φ) :
    Ψ.source = originalDoubleCollarImage B γ r ∧
    (∀ (b : B) (side : Bool) (t : ℝ), t ∈ Ico 0 r →
      Ψ (inclusion B side (γ (b.val,t))) = (b,signedNormal side t)) ∧
    ∀ z ∈ Ψ.target, Ψ.symm z =
      inclusion B (if 0 ≤ z.2 then true else false) (γ (z.1.val,|z.2|)) := by
  have hs : Ψ.source = originalDoubleCollarImage B γ r := by
    ext q
    obtain ⟨side,y,rfl⟩ := every_point_on_original_copy B q
    rw [hΨs,hΦs]
    constructor
    · rintro ⟨⟨⟨b,t⟩,hbt,he⟩,htime⟩
      have he' : γ (b,t) = y := he
      let b' : B := ⟨b,hbt.1⟩
      have hnormal := hcopy b' side t hbt.2
      change |(Φ (inclusion B side y)).2| < r at htime
      rw [← he', hnormal] at htime
      change |signedNormal side t| < r at htime
      rw [abs_signedNormal_eq hbt.2.1] at htime
      exact ⟨(b,t),⟨hbt.1,hbt.2.1,htime⟩,he⟩
    · rintro ⟨⟨b,t⟩,hbt,he⟩
      have he' : γ (b,t) = y := he
      let b' : B := ⟨b,hbt.1⟩
      have ht : t ∈ Ico 0 ε := ⟨hbt.2.1,lt_of_lt_of_le hbt.2.2 hr⟩
      refine ⟨⟨(b,t),⟨hbt.1,ht⟩,he⟩,?_⟩
      change |(Φ (inclusion B side y)).2| < r
      rw [← he', hcopy b' side t ht]
      change |signedNormal side t| < r
      rw [abs_signedNormal_eq hbt.2.1]
      exact hbt.2.2
  have hf : ∀ (b : B) (side : Bool) (t : ℝ), t ∈ Ico 0 r →
      Ψ (inclusion B side (γ (b.val,t))) = (b,signedNormal side t) := by
    intro b side t ht
    exact (congrFun hmap _).trans (hcopy b side t ⟨ht.1,lt_of_lt_of_le ht.2 hr⟩)
  refine ⟨hs,hf,?_⟩
  intro z hz
  let side : Bool := if 0 ≤ z.2 then true else false
  let q := inclusion B side (γ (z.1.val,|z.2|))
  rw [hΨt] at hz
  have htime : |z.2| ∈ Ico 0 r := ⟨abs_nonneg _,hz⟩
  have hq : q ∈ Ψ.source := by
    rw [hs]
    exact ⟨(z.1.val,|z.2|),⟨z.1.property,htime⟩,rfl⟩
  have hsign : signedNormal side |z.2| = z.2 := by
    by_cases h : 0 ≤ z.2
    · simp [side,h,signedNormal,abs_of_nonneg h]
    · simp [side,h,signedNormal,abs_of_neg (lt_of_not_ge h)]
  have hΨ : Ψ q = z := by
    change Ψ (inclusion B side (γ (z.1.val,|z.2|))) = _
    rw [hf z.1 side |z.2| htime,hsign]
  change Ψ.symm z = q
  rw [← hΨ, Ψ.left_inv hq]

theorem originalDoubleCollarImage_eq_range {A : Type*} (B : Set A) (γ : A × ℝ → A) (r : ℝ) :
    originalDoubleCollarImage B γ r =
      range (doubleSubsetMap B (range (fun z : ↥(B ×ˢ Ico 0 r) => γ z.val))) := by
  rw [doubleSubsetMap_range]
  have h : γ '' (B ×ˢ Ico 0 r) = range (fun z : ↥(B ×ˢ Ico 0 r) => γ z.val) := by
    ext x
    constructor
    · rintro ⟨z,hz,he⟩
      exact ⟨⟨z,hz⟩,he⟩
    · rintro ⟨⟨z,hz⟩,he⟩
      exact ⟨z,hz,he⟩
  change projection B ⁻¹' (γ '' (B ×ˢ Ico 0 r)) = _
  rw [h]

#print axioms originalDoubleCollar_restricted_geometry
#print axioms originalDoubleCollarImage_eq_range
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC02
