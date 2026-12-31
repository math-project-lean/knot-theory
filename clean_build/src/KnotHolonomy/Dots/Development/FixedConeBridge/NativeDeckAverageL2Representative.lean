import KnotHolonomy.Dots.Development.FixedConeBridge.NativeDeckAverageL2

/-! Exact representatives, AE well-definedness, and projection identities for
the original finite full tensor/color average on the native regular source. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
open Set Function Filter Topology Manifold MeasureTheory
open scoped Manifold ContDiff InnerProductSpace ENNReal

namespace KnotHolonomy.Dots.Development.FixedConeBridge
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Family.KnotTubeMap
open SingularAnalysis
open SingularAnalysis.FixedCone SphereIntegration ReferenceConnection SU2HilbertTrace SU2OneForm CompatibleCover
attribute [local instance] nativeTubeSourceBorel nativeTubeSourceBorelSpace

/-- Actual finite averaging respects AE equality by the proved measure-preserving
native deck rotations, so no representative choice is hidden in the operator. -/
theorem nativeRegularDeckAverage_ae_congr (K : Representative) {n : ℕ}
    (hn : n ≠ 0) (ell : ℕ) {R : ℝ} (hR : R ≤ innerRadius K)
    {F G : nativeTubeSourceOpen K → RealForm}
    (hFG : F =ᵐ[regularOpenSourceMeasure K R] G) :
    regularDeckAverage K hn ell F =ᵐ[regularOpenSourceMeasure K R]
      regularDeckAverage K hn ell G := by
  let := nativeDeckFintype hn
  have hc (c : deckSubgroup n) :
      (F ∘ nativeDeckRotation K c) =ᵐ[regularOpenSourceMeasure K R]
        (G ∘ nativeDeckRotation K c) :=
    (nativeDeckRotation_measurePreserving K c hR).quasiMeasurePreserving.ae_eq_comp hFG
  filter_upwards [Filter.eventually_all.mpr hc] with x hx
  change (Fintype.card (deckSubgroup n) : ℝ)⁻¹ •
      ∑ c : deckSubgroup n, extendedDeckAction ell (c : Circle)⁻¹ (F (nativeDeckRotation K c x)) =
    (Fintype.card (deckSubgroup n) : ℝ)⁻¹ •
      ∑ c : deckSubgroup n, extendedDeckAction ell (c : Circle)⁻¹ (G (nativeDeckRotation K c x))
  congr 1
  exact Finset.sum_congr rfl (fun c _ => congrArg (extendedDeckAction ell (c : Circle)⁻¹) (hx c))

/-- Literal agreement of the continuous quotient operator with the pre-existing
pointwise normalized finite native deck average. -/
theorem nativeRegularDeckAverageL2_ae (K : Representative) {n : ℕ}
    (hn : n ≠ 0) (ell : ℕ) {R : ℝ} (hR : R ≤ innerRadius K)
    (u : NativeRegularSourceL2 K R) :
    nativeRegularDeckAverageL2 K hn ell hR u =ᵐ[regularOpenSourceMeasure K R]
      regularDeckAverage K hn ell u := by
  let := nativeDeckFintype hn
  let A : deckSubgroup n → NativeRegularSourceL2 K R := fun c => nativeRegularDeckL2Action K ell c hR u
  have hs := Lp.coeFn_finsetSum Finset.univ A
  have ht := Lp.coeFn_smul (Fintype.card (deckSubgroup n) : ℝ)⁻¹ (∑ c, A c)
  have ha (c : deckSubgroup n) := nativeRegularDeckL2Action_ae K ell c hR u
  simp only [nativeRegularDeckAverageL2,smul_apply,sum_apply]
  filter_upwards [hs,ht,Filter.eventually_all.mpr ha] with x hx hy hz
  change ((Fintype.card (deckSubgroup n) : ℝ)⁻¹ • ∑ c, A c) x = _
  change ((Fintype.card (deckSubgroup n) : ℝ)⁻¹ • ∑ c, A c) x =
    (Fintype.card (deckSubgroup n) : ℝ)⁻¹ • (∑ c, A c) x at hy
  rw [hy,hx]
  simp only [Finset.sum_apply]
  change (Fintype.card (deckSubgroup n) : ℝ)⁻¹ • ∑ c, A c x =
    (Fintype.card (deckSubgroup n) : ℝ)⁻¹ • ∑ c : deckSubgroup n, regularDeckTestAction K ell c u x
  congr 1
  exact Finset.sum_congr rfl (fun c _ => hz c)

/-- Every genuine MemLp test is mapped to the quotient class of its literal
native finite average, independently of the Lp representative selection. -/
theorem nativeRegularDeckAverageL2_toLp (K : Representative) {n : ℕ}
    (hn : n ≠ 0) (ell : ℕ) {R : ℝ} (hR : R ≤ innerRadius K)
    (F : nativeTubeSourceOpen K → RealForm)
    (hF : MemLp F 2 (regularOpenSourceMeasure K R)) :
    nativeRegularDeckAverageL2 K hn ell hR (hF.toLp F) =
      (regularDeckAverage_memLp K hn ell hR F hF).toLp (regularDeckAverage K hn ell F) := by
  apply Lp.ext
  exact (nativeRegularDeckAverageL2_ae K hn ell hR (hF.toLp F)).trans
    ((nativeRegularDeckAverage_ae_congr K hn ell hR hF.coeFn_toLp).trans
      (regularDeckAverage_memLp K hn ell hR F hF).coeFn_toLp.symm)

/-- Actual equivariance fixes the quotient class under the native average. -/
theorem nativeRegularDeckAverageL2_fixed (K : Representative) {n : ℕ}
    (hn : n ≠ 0) (ell : ℕ) {R : ℝ} (hR : R ≤ innerRadius K)
    (F : nativeTubeSourceOpen K → RealForm)
    (hF : MemLp F 2 (regularOpenSourceMeasure K R))
    (heq : NativeTensorDeckEquivariant K n ell F) :
    nativeRegularDeckAverageL2 K hn ell hR (hF.toLp F) = hF.toLp F := by
  apply Lp.ext
  have h0 := (nativeRegularDeckAverageL2_ae K hn ell hR (hF.toLp F)).trans
    (nativeRegularDeckAverage_ae_congr K hn ell hR hF.coeFn_toLp)
  rw [regularDeckAverage_of_equivariant K hn ell F heq] at h0
  exact h0.trans hF.coeFn_toLp.symm

/-- The actual continuous average is a projection on the unchanged L2 carrier. -/
theorem nativeRegularDeckAverageL2_idempotent (K : Representative) {n : ℕ}
    (hn : n ≠ 0) (ell : ℕ) {R : ℝ} (hR : R ≤ innerRadius K)
    (u : NativeRegularSourceL2 K R) :
    nativeRegularDeckAverageL2 K hn ell hR (nativeRegularDeckAverageL2 K hn ell hR u) =
      nativeRegularDeckAverageL2 K hn ell hR u := by
  apply Lp.ext
  have h0 := nativeRegularDeckAverageL2_ae K hn ell hR u
  have h1 := (nativeRegularDeckAverageL2_ae K hn ell hR
    (nativeRegularDeckAverageL2 K hn ell hR u)).trans
      (nativeRegularDeckAverage_ae_congr K hn ell hR h0)
  rw [regularDeckAverage_of_equivariant K hn ell _
    (regularDeckAverage_equivariant K hn ell u)] at h1
  exact h1.trans h0.symm

end KnotHolonomy.Dots.Development.FixedConeBridge
