import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD05PrimitiveSignedPhysicalLeaf
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD04
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
open Set Function CategoryTheory DifferentialGeometry.Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD05
open PD04 DG01 DG01.RationalCap
variable {X E : Type} [TopologicalSpace X] [T2Space X] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem actualPD04SuppliedPhysicalStarLeaf
    (j : ℕ) (dim : Module.finrank ℝ E = j+2)
    (μ : integralLocalHomology (j+2) (0:E))
    (a : X → OpenPartialHomeomorph X E) (ac : ∀ p, p ∈ (a p).source)
    (e : OpenPartialHomeomorph X E)
    {K : Set X} (Kc : IsCompact K) (Ks : K ⊆ e.source)
    (ne : K.Nonempty) (star : StarConvex ℝ 0 (e '' K))
    (packet : PositiveSupportResult (j+2) μ e K)
    (positive : ∀ p ∈ K,
      DifferentiableAt ℝ (actualRelativeChartOverlap e (a p)) (e p) ∧
      0 < LinearMap.det (fderiv ℝ (actualRelativeChartOverlap e (a p)) (e p)).toLinearMap) :
    FiniteSupportFold (j+2) (primitivePointOrientation (j+2) μ a ac) K := by
  obtain ⟨ins,_,_,z,_,hz,_⟩ := packet
  refine actualChart_finiteSupport_leaf e Ks Kc star j dim ne _ ?_
  refine ⟨(integerToRationalRelativeH Kᶜ (j+2)).hom z,?_⟩
  intro p
  have c := physicalChartToZero_positive_overlap e (a p.val) p.val (Ks p.property) (ac p.val)
    (positive p.val p.property).1 (positive p.val p.property).2 (j+1) dim
  let A := actualPhysicalChartNormalizingIso (j+2) (a p.val) p.val (ac p.val)
  let IN := integralSupportRestriction (j+2) (singleton_subset_iff.mpr p.property) z
  have hE : physicalChartToZero (j+2) e p.val (Ks p.property) IN = μ := by
    rw [physicalChartToZero_readback]
    exact hz p
  have hA : A.hom.hom IN = μ :=
    ((LinearMap.congr_fun c IN).symm).trans hE
  have qe : IN = A.inv.hom μ := by
    apply A.toLinearEquiv.injective
    exact hA.trans (A.toLinearEquiv.apply_symm_apply _).symm
  exact (physicalRestriction_QZ (j+2) (singleton_subset_iff.mpr p.property) z).trans
    (congrArg (integerToRationalRelativeH ({p.val}ᶜ) (j+2)).hom qe)

#print axioms actualPD04SuppliedPhysicalStarLeaf
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD05
