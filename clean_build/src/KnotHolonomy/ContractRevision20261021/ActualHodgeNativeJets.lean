import KnotHolonomy.ContractRevision20261021.ActualHodgeNativeJetStep

/-!
SOURCE ONLY. Discharge the one-step interface using the SAME two literal
nativeSmoothTensorJet families generated from F and the original hodgeAt F.
No sequence of tensors, higher jet, or parallel-Hodge relation is supplied
as input. Every new direction remains first, and the original last two
slots remain alternating at every order.

The result is the all-order fixed-chart coefficient identity. Reconstruction
on arbitrary tangent arguments, all-jet intrinsic norm equality, NEW MemLp,
orbifold core and completion preservation are separate subsequent steps.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold BigOperators Matrix

namespace KnotHolonomy.ContractRevision20261021.ActualHodgeNativeJets
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.FullContracts20261013.CovariantSobolev
open KnotHolonomy.FullContracts20261013.CovariantWeakSobolev
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open ActualTwoFormJetAlternation ActualNativeJetSlotAlgebra
open ActualHodgeSmoothTensor ActualHodgeNativeJetStep

universe u
variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
  (E : ASDSectors.FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E)
  {r : ℕ} (b : Module.Basis (Fin r) ℝ ASDAdjoint.AdjointModel)
  (g : ASDGeometry.Metric G) (Aref : ASDConfiguration.SmoothSU2Connection E)
  (Dref : ASDAdjoint.NativeAdjointConnection E J Aref.val.val)

/-- The coefficient version of the proved physical alternating-slot
identity. The coordinate map is the SAME actual fiber linear map and every
derivative argument is held fixed before the last two slots are swapped. -/
theorem actualTwoForm_nativeJet_coefficient_swap (F : ASDClosedGraph.TwoForm E) :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    ∀ (hF : SmoothTensor ASDAdjoint.AdjointModel
        (fun x => (F x).toContinuousMultilinearMap)) (j : ℕ)
      (a : ASDGeometry.Complement G) (z : Model 4)
      (hz : z ∈ chartDomain ASDAdjoint.AdjointModel (V := ASDAdjoint.Fiber E) a)
      (leading : Fin j → Fin 4) (i l : Fin 4) (out : Fin r),
      tensorCoefficient ASDAdjoint.AdjointModel b
          (nativeSmoothTensorJet ASDAdjoint.AdjointModel b g Dref.val Dref.property.1
            (fun x => (F x).toContinuousMultilinearMap) hF j).val a
          (nativeJetConcat 2 j leading ![i,l]) out z =
        -tensorCoefficient ASDAdjoint.AdjointModel b
          (nativeSmoothTensorJet ASDAdjoint.AdjointModel b g Dref.val Dref.property.1
            (fun x => (F x).toContinuousMultilinearMap) hF j).val a
          (nativeJetConcat 2 j leading ![l,i]) out z := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  intro hF j a z hz leading i l out
  let x : ASDGeometry.Complement G := (extChartAt (𝓡 4) a).symm z
  let e := trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) a
  let L : ASDAdjoint.Fiber E x →ₗ[ℝ] ℝ :=
    (b.coord out).comp (e.continuousLinearEquivAt ℝ x hz.2).toLinearMap
  let T := (nativeSmoothTensorJet ASDAdjoint.AdjointModel b g Dref.val Dref.property.1
    (fun y => (F y).toContinuousMultilinearMap) hF j).val
  have htail :
      (fun t : Fin 2 => (![l,i] : Fin 2 → Fin 4) (Equiv.swap (0 : Fin 2) 1 t)) =
        ![i,l] := by
    funext t
    fin_cases t <;> simp
  have hindex :
      (fun t => nativeJetConcat 2 j leading ![l,i]
        (nativeJetReindex (Equiv.swap (0 : Fin 2) 1) j t)) =
        nativeJetConcat 2 j leading ![i,l] := by
    simpa only [htail] using
      nativeJetConcat_reindex (Equiv.swap (0 : Fin 2) 1) j leading ![l,i]
  have hargs :
      (fun t => chartFrame a z (nativeJetConcat 2 j leading ![l,i]
        (nativeJetReindex (Equiv.swap (0 : Fin 2) 1) j t))) =
        fun t => chartFrame a z (nativeJetConcat 2 j leading ![i,l] t) :=
    congrArg (fun index : Fin (tensorRank 2 j) → Fin 4 =>
      fun t => chartFrame a z (index t)) hindex
  have hswap := actualTwoForm_nativeSmoothTensorJet_swap E J g Aref Dref b F hF j x
    (fun t => chartFrame a z (nativeJetConcat 2 j leading ![l,i] t))
  change T x (fun t => chartFrame a z (nativeJetConcat 2 j leading ![l,i]
      (nativeJetReindex (Equiv.swap (0 : Fin 2) 1) j t))) =
    -T x (fun t => chartFrame a z (nativeJetConcat 2 j leading ![l,i] t)) at hswap
  rw [hargs] at hswap
  have hL := congrArg L hswap
  change L (T x (fun t => chartFrame a z (nativeJetConcat 2 j leading ![i,l] t))) =
    -L (T x (fun t => chartFrame a z (nativeJetConcat 2 j leading ![l,i] t)))
  simpa only [map_neg] using hL

/-- Every actual native jet of the original Hodge two-form is obtained by
the same genuine-chart Hodge matrix acting only on the original two slots
of the SAME jet of F. The recursive witnesses and both smoothness proofs
are constructed from the original F, g and native reference connection. -/
theorem actualHodge_nativeSmoothTensorJet_coefficients (F : ASDClosedGraph.TwoForm E) :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    ∀ (hF : SmoothTensor ASDAdjoint.AdjointModel
        (fun x => (F x).toContinuousMultilinearMap)) (j : ℕ)
      (a : ASDGeometry.Complement G) (z : Model 4)
      (hz : z ∈ chartDomain ASDAdjoint.AdjointModel (V := ASDAdjoint.Fiber E) a)
      (leading : Fin j → Fin 4) (k : Fin 6) (out : Fin r),
      tensorCoefficient ASDAdjoint.AdjointModel b
          (nativeSmoothTensorJet ASDAdjoint.AdjointModel b g Dref.val Dref.property.1
            (fun x => (ASDGeometry.hodgeAt G g x (F x)).toContinuousMultilinearMap)
            (actualHodge_smoothTensor E J b g F hF) j).val a
          (nativeJetConcat 2 j leading
            ![ASDGeometry.pairFirst k,ASDGeometry.pairSecond k]) out z =
        ∑ l : Fin 6, nativeChartHodgeCoefficient G g a z k l *
          tensorCoefficient ASDAdjoint.AdjointModel b
            (nativeSmoothTensorJet ASDAdjoint.AdjointModel b g Dref.val Dref.property.1
              (fun x => (F x).toContinuousMultilinearMap) hF j).val a
            (nativeJetConcat 2 j leading
              ![ASDGeometry.pairFirst l,ASDGeometry.pairSecond l]) out z := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  intro hF j
  induction j with
  | zero =>
      intro a z hz leading k out
      simpa only [nativeSmoothTensorJet_zero, nativeJetConcat_zero] using
        nativeHodgeAt_tensorCoefficient G g E J b F a z hz k out
  | succ j ih =>
      intro a z hz leading k out
      let starF : ASDClosedGraph.TwoForm E := fun x => ASDGeometry.hodgeAt G g x (F x)
      have hstar : SmoothTensor ASDAdjoint.AdjointModel
          (fun x => (starF x).toContinuousMultilinearMap) :=
        actualHodge_smoothTensor E J b g F hF
      let T := nativeSmoothTensorJet ASDAdjoint.AdjointModel b g Dref.val Dref.property.1
        (fun x => (F x).toContinuousMultilinearMap) hF j
      let U := nativeSmoothTensorJet ASDAdjoint.AdjointModel b g Dref.val Dref.property.1
        (fun x => (starF x).toContinuousMultilinearMap) hstar j
      have hantiT (derivArgs : Fin j → Fin 4) (i l : Fin 4) (input : Fin r) :
          tensorCoefficient ASDAdjoint.AdjointModel b T.val a
              (nativeJetConcat 2 j derivArgs ![i,l]) input z =
            -tensorCoefficient ASDAdjoint.AdjointModel b T.val a
              (nativeJetConcat 2 j derivArgs ![l,i]) input z :=
        actualTwoForm_nativeJet_coefficient_swap E J b g Aref Dref F hF j
          a z hz derivArgs i l input
      have hantiU (derivArgs : Fin j → Fin 4) (i l : Fin 4) (input : Fin r) :
          tensorCoefficient ASDAdjoint.AdjointModel b U.val a
              (nativeJetConcat 2 j derivArgs ![i,l]) input z =
            -tensorCoefficient ASDAdjoint.AdjointModel b U.val a
              (nativeJetConcat 2 j derivArgs ![l,i]) input z :=
        actualTwoForm_nativeJet_coefficient_swap E J b g Aref Dref starF hstar j
          a z hz derivArgs i l input
      have hrelation (w : Model 4)
          (hw : w ∈ chartDomain ASDAdjoint.AdjointModel (V := ASDAdjoint.Fiber E) a)
          (derivArgs : Fin j → Fin 4) (l : Fin 6) (input : Fin r) :
          tensorCoefficient ASDAdjoint.AdjointModel b U.val a
              (nativeJetConcat 2 j derivArgs
                ![ASDGeometry.pairFirst l,ASDGeometry.pairSecond l]) input w =
            ∑ t : Fin 6, nativeChartHodgeCoefficient G g a w l t *
              tensorCoefficient ASDAdjoint.AdjointModel b T.val a
                (nativeJetConcat 2 j derivArgs
                  ![ASDGeometry.pairFirst t,ASDGeometry.pairSecond t]) input w := by
        simpa only [T,U,starF] using ih a w hw derivArgs l input
      have hstep := actualHodge_nativeTensor_coefficient_step E J b g Aref Dref j
        T.val U.val a z T.property U.property hz hantiT hantiU hrelation
        (leading 0) (fun i => leading i.succ) k out
      exact hstep

#print axioms actualTwoForm_nativeJet_coefficient_swap
#print axioms actualHodge_nativeSmoothTensorJet_coefficients
end KnotHolonomy.ContractRevision20261021.ActualHodgeNativeJets
