import KnotHolonomy.Dots.Development.SingularAnalysis.RegularDeckAverage
import KnotHolonomy.Dots.Development.SingularAnalysis.RegularDeckPairing

/-! Exact L2 pairing effect of the actual finite full tensor/color average. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
open Set Function Filter Topology Manifold MeasureTheory
open scoped Manifold ContDiff InnerProductSpace ENNReal
namespace KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Family.KnotTubeMap
open SphereIntegration ReferenceConnection SU2HilbertTrace SU2OneForm CompatibleCover
attribute [local instance] nativeTubeSourceBorel nativeTubeSourceBorelSpace

/-- The actual normalized finite test average preserves genuine L2 membership. -/
theorem regularDeckAverage_memLp (K : Representative) {n : ℕ} (hn : n ≠ 0) (ell : ℕ)
    {R : ℝ} (hR : R ≤ innerRadius K) (F : nativeTubeSourceOpen K → RealForm)
    (hF : MemLp F 2 (regularOpenSourceMeasure K R)) :
    MemLp (regularDeckAverage K hn ell F) 2 (regularOpenSourceMeasure K R) := by
  let := nativeDeckFintype hn
  rw [regularDeckAverage_eq]
  apply MemLp.const_smul
  exact memLp_finsetSum' Finset.univ (fun c _ => regularDeckTestAction_memLp K ell c hR F hF)

/-- Pairing with any actual equivariant L2 field is unchanged by the normalized
average; both true regular-volume integrabilities are proved. -/
theorem regularDeckAverage_integral (K : Representative) {n : ℕ} (hn : n ≠ 0) (ell : ℕ)
    {R : ℝ} (hR : R ≤ innerRadius K) (U F : nativeTubeSourceOpen K → RealForm)
    (hU : NativeTensorDeckEquivariant K n ell U)
    (hUL2 : MemLp U 2 (regularOpenSourceMeasure K R))
    (hFL2 : MemLp F 2 (regularOpenSourceMeasure K R)) :
    Integrable (fun x => ⟪U x,regularDeckAverage K hn ell F x⟫_ℝ) (regularOpenSourceMeasure K R) ∧
    Integrable (fun x => ⟪U x,F x⟫_ℝ) (regularOpenSourceMeasure K R) ∧
    (∫ x, ⟪U x,regularDeckAverage K hn ell F x⟫_ℝ ∂regularOpenSourceMeasure K R) =
      ∫ x, ⟪U x,F x⟫_ℝ ∂regularOpenSourceMeasure K R := by
  let := nativeDeckFintype hn
  refine ⟨regularSource_memLp_inner K R U _ hUL2 (regularDeckAverage_memLp K hn ell hR F hFL2),
    regularSource_memLp_inner K R U F hUL2 hFL2, ?_⟩
  have hi (c : deckSubgroup n) := regularDeckTestAction_integral K n ell c c.property hR U F hU hUL2 hFL2
  simp only [regularDeckAverage,inner_smul_right,inner_sum]
  rw [integral_const_mul,integral_finsetSum Finset.univ (fun c _ => (hi c).1)]
  simp_rw [(hi _).2]
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  have hcard : (Fintype.card (deckSubgroup n) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [← mul_assoc,inv_mul_cancel₀ hcard,one_mul]

/-- Application to the literal full physical lift of an actual native H
representative, so equivariance is proved rather than assumed for the weak input. -/
theorem regularCoverFunction_average_integral (K : Representative) {n : ℕ} (hn : n ≠ 0)
    (ell : ℕ) (z₀ : Circle) (b : Complement K) {R : ℝ} (hR : R ≤ innerRadius K)
    (u : H K (n : ℝ)) (F : nativeTubeSourceOpen K → RealForm)
    (hF : MemLp F 2 (regularOpenSourceMeasure K R)) :
    Integrable (fun x => ⟪regularCoverFunction K n ell z₀ u x,regularDeckAverage K hn ell F x⟫_ℝ)
      (regularOpenSourceMeasure K R) ∧
    Integrable (fun x => ⟪regularCoverFunction K n ell z₀ u x,F x⟫_ℝ) (regularOpenSourceMeasure K R) ∧
    (∫ x, ⟪regularCoverFunction K n ell z₀ u x,regularDeckAverage K hn ell F x⟫_ℝ
      ∂regularOpenSourceMeasure K R) =
    (∫ x, ⟪regularCoverFunction K n ell z₀ u x,F x⟫_ℝ ∂regularOpenSourceMeasure K R) :=
  regularDeckAverage_integral K hn ell hR _ F (regularCoverFunction_equivariant K hn ell z₀ u)
    (regularCoverFunction_memLp K hn ell z₀ b hR (Lp.memLp u)) hF

end KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone
