import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13FundamentalCalculus
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Topology ContDiff Manifold Matrix.Norms.Elementwise
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13FundamentalFlatness
open KnotHolonomy.FullContracts20261013 ASDSectors
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13FundamentalCalculus
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13MatrixCurvature
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13MatrixAction
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13EndChart
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ContractRevision20261020
open NativeEndParameterGeometry

theorem represented_fundamental_commutator
    (A : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) →L[ℝ] Matrix2) (f : EuclideanSpace ℝ (Fin 4) → SU2Model)
    (U : Set (EuclideanSpace ℝ (Fin 4))) (hU : IsOpen U)
    (hA : ContDiffOn ℝ ∞ A U) (hf : ContDiffOn ℝ ∞ f U)
    (x : EuclideanSpace ℝ (Fin 4)) (hx : x ∈ U) (v w : EuclideanSpace ℝ (Fin 4)) :
    actualFundamentalDirection (representedForm A)
      (actualFundamentalDirection (representedForm A) f w) v x -
    actualFundamentalDirection (representedForm A)
      (actualFundamentalDirection (representedForm A) f v) w x =
    matrixActionReal (matrixFormCurvature A x v w) (f x) := by
  have hB : ContDiffOn ℝ ∞ (representedForm A) U :=
    by
      have hc : ContDiffOn ℝ ∞ (fun _ : EuclideanSpace ℝ (Fin 4) => matrixActionReal) U :=
        contDiffOn_const
      change ContDiffOn ℝ ∞ (fun x => matrixActionReal.comp (A x)) U
      exact hc.clm_comp hA
  rw [actualFundamentalDirection_commutator (representedForm A) f U hU hB hf x hx v w,
    representedForm_curvature A x ((hA.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp))]

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega)

/- The smooth coefficient proof is an internal chart leaf supplied by the original
physical chart. Flatness itself is obtained from the original hAb, not assumed. -/
theorem actual_original_end_fundamental_commutator_zero
    (hAb : EndpointIndexContracts.AbelianBoundary S) (side : Bool)
    (a : physicalEndOpen S.completion side) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    let A := coordinatePullback (𝓡 3) (S.boundary side).val
      (actualEndChartBoundary S side a)
    ∀ (hA : ContDiffOn ℝ ∞ A (extChartAt (𝓡 4) a).target)
      (f : EuclideanSpace ℝ (Fin 4) → SU2Model) (hf : ContDiffOn ℝ ∞ f (extChartAt (𝓡 4) a).target)
      (x : EuclideanSpace ℝ (Fin 4)), x ∈ (extChartAt (𝓡 4) a).target → ∀ v w : EuclideanSpace ℝ (Fin 4),
    actualFundamentalDirection (representedForm A)
      (actualFundamentalDirection (representedForm A) f w) v x -
    actualFundamentalDirection (representedForm A)
      (actualFundamentalDirection (representedForm A) f v) w x = 0 := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  intro A hA f hf x hx v w
  rw [represented_fundamental_commutator A f _ (isOpen_extChartAt_target a) hA hf x hx v w]
  have hzero := original_physical_end_chart_curvature_zero S hAb side a x hx v w
  change matrixFormCurvature A x v w = 0 at hzero
  rw [hzero, map_zero]
  rfl

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13FundamentalFlatness
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13FundamentalFlatness.represented_fundamental_commutator
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13FundamentalFlatness.actual_original_end_fundamental_commutator_zero
