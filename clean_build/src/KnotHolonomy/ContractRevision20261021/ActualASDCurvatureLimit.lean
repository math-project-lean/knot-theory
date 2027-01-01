import KnotHolonomy.ContractRevision20261021.PointwiseFrameTransfer
import KnotHolonomy.ContractRevision20261021.CoreGraphSequence
import KnotHolonomy.ContractRevision20261020.NativeASDCurvatureLimit

/-!
SOURCE-ONLY E21 DRAFT. The same connection, first derivative and self-dual
target have three E21 L2 limits. A common almost-everywhere subsequence gives
pointwise limits at each actual point. Only then do scalar intrinsic norm
identities transfer those pointwise limits to the original finite coefficient
polynomial and actual Hodge formula. No old coefficient measurability or old
global Lp convergence is inferred. No L2 multiplication bound is assumed.
The conclusion concerns the SAME actual Fref+a'+[a,a].
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold BigOperators ENNReal

namespace KnotHolonomy.ContractRevision20261021.ActualASDCurvatureLimit
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ContractRevision20261021.CoreGraphSequence
open KnotHolonomy.ContractRevision20261021.PointwiseFrameTransfer
open KnotHolonomy.ContractRevision20261020.NativeWeakCurvatureConstruction
open KnotHolonomy.ContractRevision20261020.NativeCurvatureCoefficientPolynomial
open KnotHolonomy.ContractRevision20261020.NativeASDCurvatureLimit

universe u
variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
  (E : ASDSectors.FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E)
  (g : ASDGeometry.Metric G)

def curvatureCoefficients (F : KnotHolonomy.ContractRevision20261021.ASDClosedGraph.TwoForm E) :=
  nativeTensorCoefficient E J g (fun q => (F q).toContinuousMultilinearMap)

local instance actualASDLimitMeasurable : MeasurableSpace (ASDGeometry.Complement G) :=
  borel (ASDGeometry.Complement G)

/-- E21 L2 inputs and vanishing E21 targets suffice for this pointwise ASD
identification. This theorem does not assert finite global curvature energy. -/
theorem actualASD_of_new_L2_first_jet_and_target_limits
    (mu : ASDGeometry.VolumeMeasure G)
    (a : ℕ → ASDAdjoint.CovariantTensor E 1) (aLim : ASDAdjoint.CovariantTensor E 1)
    (da : ℕ → ASDAdjoint.CovariantTensor E 2) (daLim : ASDAdjoint.CovariantTensor E 2)
    (Fref : KnotHolonomy.ContractRevision20261021.ASDClosedGraph.TwoForm E)
    (ha : Tendsto (fun n => eLpNorm
      (nativeTensorCoefficient E J g (a n) - nativeTensorCoefficient E J g aLim)
      2 mu) atTop (𝓝 0))
    (hda : Tendsto (fun n => eLpNorm
      (nativeTensorCoefficient E J g (da n) - nativeTensorCoefficient E J g daLim)
      2 mu) atTop (𝓝 0))
    (htarget : Tendsto (fun n => eLpNorm
      (curvatureCoefficients E J g (KnotHolonomy.ContractRevision20261021.ASDClosedGraph.selfDualPart
        E g (actualWeakCurvature E (a n) (da n) Fref))) 2 mu) atTop (𝓝 0)) :
    ∀ᵐ q ∂mu, KnotHolonomy.ContractRevision20261021.ASDClosedGraph.selfDualPart
      E g (actualWeakCurvature E aLim daLim Fref) q = 0 := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  have haM := tendstoInMeasure_of_tendsto_eLpNorm
    (by norm_num : (2 : ℝ≥0∞) ≠ 0) ha
  have hdM := tendstoInMeasure_of_tendsto_eLpNorm
    (by norm_num : (2 : ℝ≥0∞) ≠ 0) hda
  have ht' : Tendsto (fun n => eLpNorm
      (curvatureCoefficients E J g (KnotHolonomy.ContractRevision20261021.ASDClosedGraph.selfDualPart
        E g (actualWeakCurvature E (a n) (da n) Fref)) - 0) 2 mu)
      atTop (𝓝 0) := by simpa only [sub_zero] using htarget
  have htM := tendstoInMeasure_of_tendsto_eLpNorm
    (by norm_num : (2 : ℝ≥0∞) ≠ 0) ht'
  obtain ⟨na,hna,hap⟩ := haM.exists_seq_tendsto_ae
  obtain ⟨nd,hnd,hdp⟩ := (hdM.comp hna.tendsto_atTop).exists_seq_tendsto_ae
  obtain ⟨nt,hnt,htp⟩ :=
    (htM.comp (hna.tendsto_atTop.comp hnd.tendsto_atTop)).exists_seq_tendsto_ae
  filter_upwards [hap,hdp,htp] with q hqa hqd hqt
  let s : ℕ → ℕ := fun n => na (nd (nt n))
  have has := weightedTensor_tendsto_original ASDAdjoint.AdjointModel g
    KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis
    (fun _ => 1) (fun n => a (s n)) aLim q
    (hqa.comp (hnd.tendsto_atTop.comp hnt.tendsto_atTop))
  have hds := weightedTensor_tendsto_original ASDAdjoint.AdjointModel g
    KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis
    (fun _ => 1) (fun n => da (s n)) daLim q (hqd.comp hnt.tendsto_atTop)
  have hpair : Tendsto (fun n =>
      (KnotHolonomy.ContractRevision20261020.ASDDomains.nativeTensorCoefficient E J g (a (s n)) q,
       KnotHolonomy.ContractRevision20261020.ASDDomains.nativeTensorCoefficient E J g (da (s n)) q)) atTop
      (𝓝 (KnotHolonomy.ContractRevision20261020.ASDDomains.nativeTensorCoefficient E J g aLim q,
          KnotHolonomy.ContractRevision20261020.ASDDomains.nativeTensorCoefficient E J g daLim q)) := by
    rw [nhds_prod_eq]
    exact has.prodMk hds
  have hpoly := ((coefficientPolynomial_continuous KnotHolonomy.FullContracts20261013.ASDDomains.coefficientBasis).tendsto
    (KnotHolonomy.ContractRevision20261020.ASDDomains.nativeTensorCoefficient E J g aLim q,
     KnotHolonomy.ContractRevision20261020.ASDDomains.nativeTensorCoefficient E J g daLim q)).comp hpair
  have hcurv : Tendsto (fun n =>
      KnotHolonomy.ContractRevision20261020.NativeCurvatureLpConvergence.curvatureCoefficients
        E J g (actualWeakCurvature E (a (s n)) (da (s n)) Fref) q) atTop
      (𝓝 (KnotHolonomy.ContractRevision20261020.NativeCurvatureLpConvergence.curvatureCoefficients
        E J g (actualWeakCurvature E aLim daLim Fref) q)) := by
    simp_rw [actualWeakCurvature_coefficient_formula]
    exact tendsto_const_nhds.add hpoly
  have hsd := originalSelfDualPart_coefficient_tendsto E J g
    (fun n => actualWeakCurvature E (a (s n)) (da (s n)) Fref)
    (actualWeakCurvature E aLim daLim Fref) q hcurv
  have hzero := weightedTensor_tendsto_zero_original ASDAdjoint.AdjointModel g
    KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis (fun _ => 1)
    (fun n x => (KnotHolonomy.ContractRevision20261021.ASDClosedGraph.selfDualPart E g
      (actualWeakCurvature E (a (s n)) (da (s n)) Fref) x).toContinuousMultilinearMap)
    q hqt
  have heq : KnotHolonomy.ContractRevision20261020.NativeCurvatureLpConvergence.curvatureCoefficients
      E J g (KnotHolonomy.ContractRevision20261021.ASDClosedGraph.selfDualPart E g
        (actualWeakCurvature E aLim daLim Fref)) q = 0 :=
    tendsto_nhds_unique hsd hzero
  exact curvature_eq_zero_of_coefficient_eq_zero E J g
    (KnotHolonomy.ContractRevision20261021.ASDClosedGraph.selfDualPart E g
      (actualWeakCurvature E aLim daLim Fref)) q heq

#print axioms actualASD_of_new_L2_first_jet_and_target_limits
end KnotHolonomy.ContractRevision20261021.ActualASDCurvatureLimit
