import KnotHolonomy.ContractRevision20261021.ActualHodgeSmoothTensor
import KnotHolonomy.ContractRevision20261020.NativeNormalCoverHodge
import KnotHolonomy.ContractRevision20261020.NativeModelTensorCoefficients
import KnotHolonomy.ContractRevision20261020.NativeOrbifoldTensorDeck

/-!
SOURCE ONLY. The original Hodge image of the SAME actual alternating two-form
has a smooth lift on every original full normal source. We reconstruct its
six-pair coefficient formula in the actual full-source metric and the SAME
fiber trivialization, then recover all sixteen entries. Matching with the
physical Hodge image uses the actual cover differential. The original deck
law follows from that matching and full-source smoothness.

The output lift, its smoothness, and its deck law are conclusions. There is
no new choice of physical form, no assumed smooth output, no arbitrary
nonalternating degree-two tensor claim, and no coefficient Lp transfer.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold BigOperators Matrix

namespace KnotHolonomy.ContractRevision20261021.ActualHodgeOrbifoldTensor
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint
open KnotHolonomy.ContractRevision20261021.ActualHodgeSmoothTensor
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ContractRevision20261020.NativeNormalCoverHodge
open KnotHolonomy.ContractRevision20261020.NativeNormalCoverScalarEnergy
open KnotHolonomy.ContractRevision20261020.NativeModelTensorCoefficients
open KnotHolonomy.ContractRevision20261020.NativeOrbifoldTensorDeck

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : KnotHolonomy.FullContracts20261013.ASDSetup.Raw.{u} d nu omega)
  (hS : S.GeometryConditions)

/-- One full-source tensor assembled from the SAME lift and the actual
normal-cover Hodge matrix. The original 31 pair has its original sign. -/
def actualHodgeCoverTensor (s : Completion.Surface d)
    (f : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Model 4) AdjointModel)
    (z : Model 4) : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Model 4) AdjointModel :=
  actualModelTensorFromCoefficients (fun index : Fin 2 → Fin 4 =>
    ∑ k : Fin 6, pairEntryWeight (index 0) (index 1) k •
      (∑ l : Fin 6, actualNormalCoverHodgeCoefficient S s z k l •
        f z ![EuclideanSpace.basisFun (Fin 4) ℝ (ASDGeometry.pairFirst l),
          EuclideanSpace.basisFun (Fin 4) ℝ (ASDGeometry.pairSecond l)]))

include hS in
/-- Smoothness is derived on the entire source, including its divisor. -/
theorem actualHodgeCoverTensor_contDiffOn (s : Completion.Surface d)
    (f : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Model 4) AdjointModel)
    (hf : ContDiffOn ℝ ∞ f
      (ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)) :
    ContDiffOn ℝ ∞ (actualHodgeCoverTensor S s f)
      (ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart) := by
  letI : NormedAddCommGroup (ContinuousMultilinearMap ℝ
      (fun _ : Fin 2 => Model 4) AdjointModel) :=
    ContinuousMultilinearMap.normedAddCommGroup
  letI : NormedSpace ℝ (ContinuousMultilinearMap ℝ
      (fun _ : Fin 2 => Model 4) AdjointModel) :=
    ContinuousMultilinearMap.normedSpace
  have hEval (v : Fin 2 → Model 4) : ContDiffOn ℝ ∞ (fun z => f z v)
      (ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart) := by
    let L : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Model 4) AdjointModel
        →L[ℝ] AdjointModel := actualCoverTensorEvaluation v
    exact L.contDiff.comp_contDiffOn hf
  unfold actualHodgeCoverTensor
  apply actualModelTensorFromCoefficients_contDiffOn
  intro index
  apply ContDiffOn.sum
  intro k hk
  have hweight : ContDiffOn ℝ ∞
      (fun _ : Model 4 => pairEntryWeight (index 0) (index 1) k)
      (ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart) :=
    contDiffOn_const
  have hsum : ContDiffOn ℝ ∞
      (fun z : Model 4 => ∑ l : Fin 6,
        actualNormalCoverHodgeCoefficient S s z k l •
          f z ![EuclideanSpace.basisFun (Fin 4) ℝ (ASDGeometry.pairFirst l),
            EuclideanSpace.basisFun (Fin 4) ℝ (ASDGeometry.pairSecond l)])
      (ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart) := by
    apply ContDiffOn.sum
    intro l hl
    simpa only [Pi.smul_def'] using
      (actualNormalCoverHodgeCoefficient_contDiffOn S hS s k l).smul
        (hEval ![EuclideanSpace.basisFun (Fin 4) ℝ (ASDGeometry.pairFirst l),
          EuclideanSpace.basisFun (Fin 4) ℝ (ASDGeometry.pairSecond l)])
  simpa only [Pi.smul_def'] using hweight.smul hsum

include hS in
/-- The constructed full-source tensor is the literal pullback of the SAME
physical Hodge image at every off-axis point and every pair of vectors. -/
theorem actualHodgeCoverTensor_eq_pullback (s : Completion.Surface d)
    (F : ASDClosedGraph.TwoForm S.bundle)
    (f : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Model 4) AdjointModel)
    (heq : ∀ (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart)
      (v : Fin 2 → Model 4),
      f z.val v = (S.atlas.charts s).fiberIsometry z
        ((F (coverPoint nu (S.atlas.charts s).chart z))
          (fun j => coverTangent nu (S.atlas.charts s).chart z (v j))))
    (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart)
    (v : Fin 2 → Model 4) :
    actualHodgeCoverTensor S s f z.val v =
      (S.atlas.charts s).fiberIsometry z
        ((ASDGeometry.hodgeAt S.completion S.metricData.metric
          (coverPoint nu (S.atlas.charts s).chart z)
          (F (coverPoint nu (S.atlas.charts s).chart z)))
          (fun j => coverTangent nu (S.atlas.charts s).chart z (v j))) := by
  classical
  let q := coverPoint nu (S.atlas.charts s).chart z
  let D := coverTangent nu (S.atlas.charts s).chart z
  let e := EuclideanSpace.basisFun (Fin 4) ℝ
  let L := (S.atlas.charts s).fiberIsometry z
  let A := ASDGeometry.hodgeAt S.completion S.metricData.metric q (F q)
  let P : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Model 4) AdjointModel :=
    L.toContinuousLinearMap.compContinuousMultilinearMap
      (A.toContinuousMultilinearMap.compContinuousLinearMap (fun _ => D))
  have hP (w : Fin 2 → Model 4) : P w = L (A (fun j => D (w j))) := rfl
  have hfcoeff (l : Fin 6) :
      f z.val ![e (ASDGeometry.pairFirst l), e (ASDGeometry.pairSecond l)] =
        L (actualTwoFormFrameCoefficient (F q) (fun i => D (e i)) l) := by
    have h := heq z ![e (ASDGeometry.pairFirst l), e (ASDGeometry.pairSecond l)]
    change f z.val ![e (ASDGeometry.pairFirst l), e (ASDGeometry.pairSecond l)] =
      L ((F q) (fun j => D (![e (ASDGeometry.pairFirst l),
        e (ASDGeometry.pairSecond l)] j))) at h
    have hargs : (fun j : Fin 2 => D (![e (ASDGeometry.pairFirst l),
        e (ASDGeometry.pairSecond l)] j)) =
        ![D (e (ASDGeometry.pairFirst l)), D (e (ASDGeometry.pairSecond l))] := by
      funext j
      fin_cases j <;> rfl
    rw [hargs] at h
    exact h
  have hTensor : actualHodgeCoverTensor S s f z.val = P := by
    apply actualModelTensor_ext_basis
    intro index
    rw [actualHodgeCoverTensor, actualModelTensorFromCoefficients_basis, hP]
    change (∑ k : Fin 6, pairEntryWeight (index 0) (index 1) k •
      (∑ l : Fin 6, actualNormalCoverHodgeCoefficient S s z.val k l •
        f z.val ![e (ASDGeometry.pairFirst l), e (ASDGeometry.pairSecond l)])) =
      L (A (fun j => D (e (index j))))
    have hargs : (fun j : Fin 2 => D (e (index j))) =
        ![D (e (index 0)), D (e (index 1))] := by
      funext j
      fin_cases j <;> rfl
    rw [hargs,
      actualTwoForm_pairExpansion A (fun i => D (e i)) (index 0) (index 1), map_sum]
    apply Finset.sum_congr rfl
    intro k hk
    rw [map_smul]
    congr 1
    rw [actualHodgeAt_coverCoefficients S hS s z (F q) k, map_sum]
    simp only [map_smul, hfcoeff, D, e]
  change actualHodgeCoverTensor S s f z.val v = P v
  exact congrArg (fun T => T v) hTensor

include hS in
/-- Hodge preserves the original full-cover smooth/deck predicate for an
actual alternating two-form. No smoothness of its image is assumed. -/
theorem actualHodge_orbifoldTensor (F : ASDClosedGraph.TwoForm S.bundle)
    (hF : OrbifoldSmoothTensor S.bundle S.atlas 2
      (fun q => (F q).toContinuousMultilinearMap)) :
    OrbifoldSmoothTensor S.bundle S.atlas 2
      (fun q => (ASDGeometry.hodgeAt S.completion S.metricData.metric q
        (F q)).toContinuousMultilinearMap) := by
  intro s
  obtain ⟨f, hf, heq, hdeck⟩ := hF s
  exact actualOrbifoldSmoothTensorInChart_of_smooth_pullback S.bundle (S.atlas.charts s)
    (fun q => (ASDGeometry.hodgeAt S.completion S.metricData.metric q
      (F q)).toContinuousMultilinearMap)
    (actualHodgeCoverTensor S s f)
    (actualHodgeCoverTensor_contDiffOn S hS s f hf)
    (actualHodgeCoverTensor_eq_pullback S hS s F f heq)

#print axioms actualHodgeCoverTensor_contDiffOn
#print axioms actualHodgeCoverTensor_eq_pullback
#print axioms actualHodge_orbifoldTensor
end KnotHolonomy.ContractRevision20261021.ActualHodgeOrbifoldTensor
