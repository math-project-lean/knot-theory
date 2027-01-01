import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD06OriginalCapCofinalOrientation
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
open Set Function CategoryTheory DifferentialGeometry.Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD06
open PD04 PD05 DG01 DG01.RationalCap
variable {X : Type} [TopologicalSpace X] [T2Space X]
private theorem readIntegralPoint {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (n : ℕ) (a : X → OpenPartialHomeomorph X E) (ac : ∀ p,p ∈ (a p).source) (p : X)
    (μ : integralLocalHomology n (0:E)) (v : integralLocalHomology n p)
    (h : physicalChartToZero n (a p) p (ac p) v = μ) :
    primitivePointOrientation n μ a ac p = (integerToRationalRelativeH ({p}ᶜ) n).hom v := by
  let J := actualPhysicalChartNormalizingIso n (a p) p (ac p)
  have vj : J.hom.hom v = μ := ((LinearMap.congr_fun (actualPhysicalChartNormalizingIso_hom n (a p) p (ac p)) v).trans h)
  have back : J.inv.hom μ = v := by
    rw [←vj];exact congrArg (fun f => f.hom v) J.hom_inv_id
  exact congrArg (integerToRationalRelativeH ({p}ᶜ) n).hom back
theorem originalPositiveRestriction_from_onePoint (a : X → OpenPartialHomeomorph X (V 4)) (ac : ∀ p,p ∈ (a p).source)
    {C F : Set X} (cf : C ⊆ F) (q : C) (inj : Injective (supportRestriction 4 (singleton_subset_iff.mpr q.property)))
    (z : supportH 4 F) (pos : positiveReadback 4 (trueFourPointOrientation a ac) z)
    (w : integralRelativeHomology 4 Cᶜ)
    (correct : physicalChartToZero 4 (a q.val) q.val (ac q.val)
      (integralSupportRestriction 4 (singleton_subset_iff.mpr q.property) w) = literalFourClass) :
    supportRestriction 4 cf z = (integerToRationalRelativeH Cᶜ 4).hom w := by
  apply inj
  exact (restricted_positiveReadback 4 _ cf pos q).trans ((readIntegralPoint 4 a ac q.val literalFourClass _ correct).trans (physicalRestriction_QZ 4 (singleton_subset_iff.mpr q.property) w).symm)
#print axioms originalPositiveRestriction_from_onePoint
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD06
