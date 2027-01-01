import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD06CT08OriginalAffinePointNormalization
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
open Set CategoryTheory DifferentialGeometry.Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD06
open PD05
variable {X Y E : Type} [TopologicalSpace X] [T1Space X] [TopologicalSpace Y] [T2Space Y]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The native integer point-pair map sends an original cube to the
same literal native normalized generator, for the actual positive chart
overlap of the two genuine local readings. -/
theorem ct08_positive_chart_pair_map_transfer
    (j : ℕ) (dE : Module.finrank ℝ E = j+1)
    (f : C(X,Y)) (p : X) (U : Set X) (op : IsOpen U) (hp : p ∈ U)
    (a : OpenPartialHomeomorph X E) (c : OpenPartialHomeomorph X Y)
    (asrc : U ⊆ a.source) (csrc : U ⊆ c.source)
    (ceq : EqOn c f U) (mf : MapsTo f ({p}ᶜ) ({f p}ᶜ))
    (b : OpenPartialHomeomorph Y E) (bsrc : f p ∈ b.source)
    (bd : DifferentiableAt ℝ (actualRelativeChartOverlap a (c.trans b)) (a p))
    (bp : 0 < LinearMap.det (fderiv ℝ (actualRelativeChartOverlap a (c.trans b)) (a p)).toLinearMap)
    (v : integralLocalHomology (j+1) p) (mu : integralLocalHomology (j+1) (0:E))
    (origin : physicalChartToZero (j+1) a p (asrc hp) v = mu) :
    integralRelativeHomologyMap (j+1) f mf v =
      (actualPhysicalChartNormalizingIso (j+1) b (f p) bsrc).inv.hom mu := by
  let d := j+1
  have cp : c p ∈ b.source := (ceq hp).symm ▸ bsrc
  have src : p ∈ (c.trans b).source := ⟨csrc hp,cp⟩
  have same := physicalChartToZero_positive_overlap a (c.trans b) p (asrc hp) src bd bp j dE
  have nat := ct08_normalized_core_chart_naturality d f p c U op hp csrc ceq mf b bsrc v
  have read : physicalChartToZero d b (f p) bsrc (integralRelativeHomologyMap d f mf v) = mu :=
    nat.symm.trans ((LinearMap.congr_fun same v).symm.trans origin)
  let e := actualPhysicalChartNormalizingIso d b (f p) bsrc
  apply e.toLinearEquiv.injective
  change e.hom.hom (integralRelativeHomologyMap d f mf v) = e.hom.hom (e.inv.hom mu)
  exact read.trans (ConcreteCategory.congr_hom e.inv_hom_id mu).symm

#print axioms ct08_positive_chart_pair_map_transfer
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD06
