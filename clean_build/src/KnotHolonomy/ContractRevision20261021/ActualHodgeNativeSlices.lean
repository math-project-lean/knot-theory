import KnotHolonomy.ContractRevision20261021.ActualTwoFormNativeSlice
import KnotHolonomy.ContractRevision20261021.ActualHodgeNativeJets
import KnotHolonomy.ContractRevision20261020.NativeFixedChartTensorNorm
import KnotHolonomy.ContractRevision20261020.NativeFixedChartTensorAssembly

/-!
SOURCE ONLY. The all-order actual chart coefficient identity determines the
same native jets on arbitrary ordered derivative arguments. Reconstructing
only their original two alternating slots gives the ORIGINAL pointwise
hodgeAt of the SAME two-form slice.

The finite tangent basis and fiber coordinates are taken in one genuine
fixed chart. No preferred chart selector is differentiated. No new tensor,
parallelism premise, norm estimate, MemLp or core conclusion is an input.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold BigOperators Matrix

namespace KnotHolonomy.ContractRevision20261021.ActualHodgeNativeSlices
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.FullContracts20261013.CovariantSobolev
open KnotHolonomy.FullContracts20261013.CovariantWeakSobolev
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ContractRevision20261020.NativeMetricCoordinates
open KnotHolonomy.ContractRevision20261020.NativeFixedChartTensorAssembly
open ActualNativeJetSlotAlgebra ActualNativeJetSlices ActualTwoFormNativeSlice
open ActualHodgeSmoothTensor ActualHodgeNativeJets

universe u
variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
  (E : ASDSectors.FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E)
  {r : ℕ} (b : Module.Basis (Fin r) ℝ ASDAdjoint.AdjointModel)
  (g : ASDGeometry.Metric G) (Aref : ASDConfiguration.SmoothSU2Connection E)
  (Dref : ASDAdjoint.NativeAdjointConnection E J Aref.val.val)

/-- The actual finite Hodge matrix acts on the original pair slots after
EVERY arbitrary ordered derivative prefix, as an equality in the original
fiber. The equality is reconstructed from the same actual fiber basis. -/
theorem actualHodge_nativeJet_arbitraryPrefix_pairs (F : ASDClosedGraph.TwoForm E) :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    ∀ (hF : SmoothTensor ASDAdjoint.AdjointModel
        (fun x => (F x).toContinuousMultilinearMap)) (j : ℕ)
      (a : ASDGeometry.Complement G) (z : Model 4)
      (hz : z ∈ chartDomain ASDAdjoint.AdjointModel (V := ASDAdjoint.Fiber E) a)
      (leading : Fin j → TangentSpace (𝓡 4) ((extChartAt (𝓡 4) a).symm z))
      (k : Fin 6),
      (nativeSmoothTensorJet ASDAdjoint.AdjointModel b g Dref.val Dref.property.1
        (fun x => (ASDGeometry.hodgeAt G g x (F x)).toContinuousMultilinearMap)
        (actualHodge_smoothTensor E J b g F hF) j).val ((extChartAt (𝓡 4) a).symm z)
        (nativeJetConcat 2 j leading (fun t => chartFrame a z
          (![ASDGeometry.pairFirst k, ASDGeometry.pairSecond k] t))) =
      ∑ l : Fin 6, nativeChartHodgeCoefficient G g a z k l •
        (nativeSmoothTensorJet ASDAdjoint.AdjointModel b g Dref.val Dref.property.1
          (fun x => (F x).toContinuousMultilinearMap) hF j).val
          ((extChartAt (𝓡 4) a).symm z)
          (nativeJetConcat 2 j leading (fun t => chartFrame a z
            (![ASDGeometry.pairFirst l, ASDGeometry.pairSecond l] t))) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  intro hF j a z hz leading k
  let x : ASDGeometry.Complement G := (extChartAt (𝓡 4) a).symm z
  letI : NormedAddCommGroup (TangentSpace (𝓡 4) x) :=
    inferInstanceAs (NormedAddCommGroup (Model 4))
  letI : NormedSpace ℝ (TangentSpace (𝓡 4) x) :=
    inferInstanceAs (NormedSpace ℝ (Model 4))
  let e := trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) a
  let T := (nativeSmoothTensorJet ASDAdjoint.AdjointModel b g Dref.val Dref.property.1
    (fun y => (F y).toContinuousMultilinearMap) hF j).val
  let U := (nativeSmoothTensorJet ASDAdjoint.AdjointModel b g Dref.val Dref.property.1
    (fun y => (ASDGeometry.hodgeAt G g y (F y)).toContinuousMultilinearMap)
    (actualHodge_smoothTensor E J b g F hF) j).val
  apply (e.continuousLinearEquivAt ℝ x hz.2).injective
  apply b.repr.injective
  ext out
  let L : ASDAdjoint.Fiber E x →ₗ[ℝ] ℝ :=
    (b.coord out).comp (e.continuousLinearEquivAt ℝ x hz.2).toLinearMap
  change L (U x (nativeJetConcat 2 j leading (fun t => chartFrame a z
      (![ASDGeometry.pairFirst k, ASDGeometry.pairSecond k] t)))) =
    L (∑ l : Fin 6, nativeChartHodgeCoefficient G g a z k l •
      T x (nativeJetConcat 2 j leading (fun t => chartFrame a z
        (![ASDGeometry.pairFirst l, ASDGeometry.pairSecond l] t))))
  rw [map_sum]
  simp only [map_smul]
  refine nativeJetPrefix_linearImage_relation (actualFixedChartTangentBasis a z hz.1)
    L 2 (fun t => chartFrame a z
      (![ASDGeometry.pairFirst k, ASDGeometry.pairSecond k] t))
    (fun l t => chartFrame a z (![ASDGeometry.pairFirst l, ASDGeometry.pairSecond l] t))
    (nativeChartHodgeCoefficient G g a z k) j (T x) (U x) ?_ leading
  intro index
  have h := actualHodge_nativeSmoothTensorJet_coefficients E J b g Aref Dref
    F hF j a z hz index k out
  change L (U x (fun t => chartFrame a z (nativeJetConcat 2 j index
      ![ASDGeometry.pairFirst k, ASDGeometry.pairSecond k] t))) =
    ∑ l : Fin 6, nativeChartHodgeCoefficient G g a z k l *
      L (T x (fun t => chartFrame a z (nativeJetConcat 2 j index
        ![ASDGeometry.pairFirst l, ASDGeometry.pairSecond l] t))) at h
  simpa only [actualFixedChartTangentBasis_apply, nativeJetConcat_map, smul_eq_mul] using h

/-- At every point of one actual common chart, the original two-slot slice
of the SAME jet of star F is star of the SAME slice of the jet of F. -/
theorem actualHodge_nativeJetSlice_eq_in_chart (F : ASDClosedGraph.TwoForm E) :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    ∀ (hF : SmoothTensor ASDAdjoint.AdjointModel
        (fun x => (F x).toContinuousMultilinearMap)) (j : ℕ)
      (a : ASDGeometry.Complement G) (z : Model 4)
      (hz : z ∈ chartDomain ASDAdjoint.AdjointModel (V := ASDAdjoint.Fiber E) a)
      (leading : Fin j → TangentSpace (𝓡 4) ((extChartAt (𝓡 4) a).symm z)),
      actualTwoFormNativeSlice E J g Aref Dref b
        (fun x => ASDGeometry.hodgeAt G g x (F x))
        (actualHodge_smoothTensor E J b g F hF) j ((extChartAt (𝓡 4) a).symm z) leading =
      ASDGeometry.hodgeAt G g ((extChartAt (𝓡 4) a).symm z)
        (actualTwoFormNativeSlice E J g Aref Dref b F hF j
          ((extChartAt (𝓡 4) a).symm z) leading) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  intro hF j a z hz leading
  letI : NormedAddCommGroup (TangentSpace (𝓡 4) ((extChartAt (𝓡 4) a).symm z)) :=
    inferInstanceAs (NormedAddCommGroup (Model 4))
  letI : NormedSpace ℝ (TangentSpace (𝓡 4) ((extChartAt (𝓡 4) a).symm z)) :=
    inferInstanceAs (NormedSpace ℝ (Model 4))
  apply actualTwoForm_eq_of_basis_pairs (actualFixedChartTangentBasis a z hz.1)
  intro k
  simp only [actualTwoFormFrameCoefficient, actualFixedChartTangentBasis_apply]
  change actualTwoFormFrameCoefficient
      (actualTwoFormNativeSlice E J g Aref Dref b
        (fun x => ASDGeometry.hodgeAt G g x (F x))
        (actualHodge_smoothTensor E J b g F hF) j ((extChartAt (𝓡 4) a).symm z) leading)
      (chartFrame a z) k =
    actualTwoFormFrameCoefficient
      (ASDGeometry.hodgeAt G g ((extChartAt (𝓡 4) a).symm z)
        (actualTwoFormNativeSlice E J g Aref Dref b F hF j
          ((extChartAt (𝓡 4) a).symm z) leading)) (chartFrame a z) k
  rw [nativeHodgeAt_chartCoefficients G g a z hz.1]
  simp only [actualTwoFormFrameCoefficient, actualTwoFormNativeSlice_apply]
  have hargs (l : Fin 6) :
      (fun t : Fin 2 => chartFrame a z
        (![ASDGeometry.pairFirst l, ASDGeometry.pairSecond l] t)) =
      ![chartFrame a z (ASDGeometry.pairFirst l),
        chartFrame a z (ASDGeometry.pairSecond l)] := by
    funext t
    fin_cases t <;> rfl
  simpa only [hargs] using actualHodge_nativeJet_arbitraryPrefix_pairs
    E J b g Aref Dref F hF j a z hz leading k

/-- The physical all-order Hodge identity at every original point. The
chart is used only to prove the equality and disappears from the result. -/
theorem actualHodge_nativeJetSlice_eq (F : ASDClosedGraph.TwoForm E) :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    ∀ (hF : SmoothTensor ASDAdjoint.AdjointModel
        (fun x => (F x).toContinuousMultilinearMap)) (j : ℕ)
      (q : ASDGeometry.Complement G) (leading : Fin j → TangentSpace (𝓡 4) q),
      actualTwoFormNativeSlice E J g Aref Dref b
        (fun x => ASDGeometry.hodgeAt G g x (F x))
        (actualHodge_smoothTensor E J b g F hF) j q leading =
      ASDGeometry.hodgeAt G g q
        (actualTwoFormNativeSlice E J g Aref Dref b F hF j q leading) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  intro hF j q
  have hq := nativeTensorChartBase_self (n := 4) ASDAdjoint.AdjointModel (V := ASDAdjoint.Fiber E) q
  have hz := nativeTensorChartBase_chart_mem (n := 4) ASDAdjoint.AdjointModel q q hq
  have hx : (extChartAt (𝓡 4) q).symm ((extChartAt (𝓡 4) q) q) = q :=
    (extChartAt (𝓡 4) q).left_inv (mem_extChartAt_source q)
  exact hx ▸ actualHodge_nativeJetSlice_eq_in_chart E J b g Aref Dref
    F hF j q ((extChartAt (𝓡 4) q) q) hz

#print axioms actualHodge_nativeJet_arbitraryPrefix_pairs
#print axioms actualHodge_nativeJetSlice_eq_in_chart
#print axioms actualHodge_nativeJetSlice_eq
end KnotHolonomy.ContractRevision20261021.ActualHodgeNativeSlices
