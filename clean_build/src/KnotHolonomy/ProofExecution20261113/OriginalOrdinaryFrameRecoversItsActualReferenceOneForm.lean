import KnotHolonomy.ProofExecution20261113.OriginalOrdinaryNativeAdjointConnectionIsSkewInItsActualFrame
import KnotHolonomy.ProofExecution20261113.OriginalOrdinaryFrameConnectionKeepsItsActualCartanAction
import KnotHolonomy.ProofExecution20261113.OriginalCompletedConfigurationCenteredNativeWeakRowsSupport

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter Function MeasureTheory Manifold Bundle Module Matrix
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise InnerProductSpace Matrix Matrix.Norms.Elementwise
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 900000
set_option maxHeartbeats 7000000
set_option backward.isDefEq.respectTransparency false
open KnotHolonomy.Dots.Development
open KnotHolonomy.Dots.Development.ManifoldConnections
open OriginalASDDataToCoulombQuotient
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (curvatureRow)
open OriginalCompletedConfigurationSuppliesItsActualCenteredCoverWeakRows
open KnotHolonomy.ProofExecution20261113.OriginalOrdinaryNativeAdjointConnectionIsSkewInItsActualFrame
open KnotHolonomy.ProofExecution20261113.OriginalOrdinaryFrameConnectionKeepsItsActualCartanAction

namespace KnotHolonomy.ProofExecution20261113.OriginalOrdinaryFrameRecoversItsActualReferenceOneForm

universe u

theorem the_actual_ordinary_reference_has_the_same_coefficients_and_cartan_rows_on_the_whole_chart :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    let E := S.bundle
    let J := S.adjoint
    let V := ASDAdjoint.AdjointModel
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    ∀ a : ASDGeometry.Complement G,
      let χ := extChartAt (𝓡 4) a
      let T := trivializationAt V (ASDAdjoint.Fiber E) a
      let U := χ.target ∩ (χ.symm ⁻¹' T.baseSet)
      let b := ASDDomains.coefficientBasis
      let e := S4StereographicMetric.basis
      ∃ r : Fin 4 → Model 4 → V,
        (∀ j, ContDiffOn ℝ ∞ (r j) U) ∧
        (∀ z ∈ U, ∀ i (m l : Fin ASDDomains.coefficientDimension),
          b.repr (originalModelCommutatorBilinear (r i z) (b l)) m =
            CovariantWeakSobolev.connectionCoefficient V S.nativeAdjoint.val b a i m l z) ∧
        ∀ Fref : ASDClosedGraph.TwoForm E,
          ASDClosedGraph.CurvatureRepresents E S.reference.val.val Fref →
          ∀ z ∈ U, ∀ i j, curvatureRow (fun i => r i z) (fun i j => fderiv ℝ (r j) z (e i)) i j =
            T.continuousLinearMapAt ℝ (χ.symm z) (Fref (χ.symm z) ![chartFrame a z i, chartFrame a z j]) := by
  classical
  intro Knot disk ν omega S G
  let := G.ambientT2
  let := G.ambientCharts
  let := G.ambientManifold
  intro E J V
  let := J.fiberBundle
  let := J.vectorBundle
  let := J.smoothBundle
  intro a χ T U b e
  have hU : IsOpen U :=
    (continuousOn_extChartAt_symm (I := 𝓡 4) a).isOpen_inter_preimage
      (isOpen_extChartAt_target a) T.open_baseSet
  obtain ⟨B, hB, hcoeff, hread, hcurv⟩ :=
    the_same_actual_ordinary_coordinate_connection_has_the_cartan_action_of_the_original_reference S a
  have hskew :=
    the_same_native_adjoint_connection_is_skew_in_every_actual_ordinary_read S a B hread
  obtain ⟨L, hL, hrecover⟩ :=
    ReferenceSupport.the_actual_skew_cover_operator_recovers_its_unique_adjoint_coefficient
  have hrec (z : Model 4) (hz : z ∈ U) (w : Model 4) :
      originalModelCommutatorBilinear (L (B z w)) = B z w :=
    hrecover (B z w) (hskew z hz w)
  let r := fun (i : Fin 4) (z : Model 4) => L (B z (e i))
  refine ⟨r, ?_, ?_, ?_⟩
  · intro j
    have hj : ContDiffOn ℝ ∞ (fun z => B z (e j)) U :=
      hB.clm_apply contDiffOn_const
    exact L.contDiff.comp_contDiffOn hj
  · intro z hz i m l
    unfold r
    rw [hrec z hz (e i)]
    exact hcoeff z hz i m l
  · intro Fref hFref z hz i j
    apply hL.injective
    have hcartan :=
      ReferenceCartanSupport.the_recovered_actual_reference_rows_have_their_same_cartan_coefficient
        U hU B hB L hrec z hz i j
    exact hcartan.trans (hcurv Fref hFref z hz i j)

end KnotHolonomy.ProofExecution20261113.OriginalOrdinaryFrameRecoversItsActualReferenceOneForm
