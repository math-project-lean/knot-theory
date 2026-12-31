import KnotHolonomy.ProofExecution20261113.OriginalASDCoreGraphEqualsItsSameWeakPhysicalEquation
import KnotHolonomy.ProofExecution20261113.OriginalASDOrientationSignGivesItsNativeSelfDualProjection
import KnotHolonomy.ProofExecution20261113.OriginalASDSmoothPhysicalRealizationIdentifiesItsNativeCore

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 18000000
set_option synthInstance.maxHeartbeats 340000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDWeakSolutionSuppliesItsNativeReferenceOffset

universe u

open scoped Matrix

open private alternatingPair from
  KnotHolonomy.ProofExecution20261113.OriginalASDCoreGraphEqualsItsSameWeakPhysicalEquation
open private original_reference_has_its_curvature from
  KnotHolonomy.ProofExecution20261113.OriginalASDReferenceAndAffineConnectionHaveTheirActualCartanAction
open private unweighted_tensor_readout from
  KnotHolonomy.ProofExecution20261113.OriginalASDClosedAdjointJetsHaveTheirActualWeakWitness
open private original_curvature_has_smooth_cover_lift actual_reference_curvature_is_smooth from
  KnotHolonomy.ProofExecution20261113.OriginalASDFlatReferenceGivesItsActualAffineCurvature
open private smooth_native_cover_read_is_actual_deck_equivariant from
  KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalHodgePreservesItsNativeSmoothTwoForms

/-- A weak ASD solution supplies the finite-norm native core of the self-dual
reference curvature on the original Raw. -/
theorem the_same_original_weak_solution_supplies_its_native_reference_offset :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI := S.adjoint.fiberBundle;
  letI := S.adjoint.vectorBundle;
  letI := S.adjoint.smoothBundle;
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q;
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q;
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q;
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q;
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q;
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q;
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : MeasurableSpace P := borel P;
  let E := S.bundle;
  let J := S.adjoint;
  let g := S.metricData.metric;
  let Aref := S.reference.val.val;
  let Dref := S.nativeAdjoint;
  let μ := S.measure;
  let ad := ASDAdjoint.AdjointModel;
  let Tan := TangentSpace (𝓡 4) (M := P);
  0 < ν → S.GeometryConditions →
  AEMeasurable (fun q : P =>
    if 0 < ASDGeometry.orientationForm G q (ASDGeometry.tangentFrame G q) then (1 : ℝ) else -1) S.measure →
  ∀ x : S.Configuration,
    ASDClosedGraph.WeakASD E J S.atlas g μ S.reference Dref S.order (fun _ => 1) x →
    ∃ (Fref : ASDClosedGraph.TwoForm E)
      (bref : ASDClosedGraph.EquationCore E J S.atlas g μ S.reference Dref S.order),
      ASDClosedGraph.CurvatureRepresents E S.reference.val.val Fref ∧
      ∀ q, bref.val.val q = (ASDClosedGraph.selfDualPart E g Fref q).toContinuousMultilinearMap := by
  intro K disk ν omega S
  let G := S.completion
  let P := ASDGeometry.Complement G
  let E := S.bundle
  let J := S.adjoint
  let g := S.metricData.metric
  let μ := S.measure
  let A := S.reference
  let Dref := S.nativeAdjoint
  let m := S.order
  let ad := ASDAdjoint.AdjointModel
  let basis := ASDDomains.coefficientBasis
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.ambientT2
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI : MeasurableSpace P := borel P
  dsimp only
  intro hν hGeom hSign x hx
  let Tan := TangentSpace (𝓡 4) (M := P)
  let Form := ASDClosedGraph.TwoForm E
  let asTensor (F : Form) : ASDAdjoint.CovariantTensor E 2 :=
    fun q => (F q).toContinuousMultilinearMap
  let selfDual (F : Form) : ASDAdjoint.CovariantTensor E 2 :=
    asTensor (ASDClosedGraph.selfDualPart E g F)
  let X := AdjointCoreSubspace.sobolevSubmodule E J S.atlas g μ A.val.val Dref
  have hX (p k : ℕ) : (X p k : Set (ASDDomains.JetSpace μ p k)) =
      ASDDomains.SobolevJetSet E J S.atlas g μ A.val.val Dref p k :=
    AdjointCoreSubspace.sobolevSubmodule_carrier E J S.atlas g μ A.val.val Dref p k
  let intoA : X 1 (m - 1) := ⟨x.val, by
    change x.val ∈ (X 1 (m - 1) : Set (ASDDomains.JetSpace μ 1 (m - 1)))
    rw [hX]
    exact x.property⟩
  let intoEq (y : X 2 (m - 2)) :
      ASDDomains.Sobolev E J S.atlas g μ A.val.val Dref 2 (m - 2) :=
    ⟨y.val, by
      rw [← hX]
      exact y.property⟩

  obtain ⟨Fref, hRef⟩ := original_reference_has_its_curvature E A
  obtain ⟨D, Alt, B, _, _, _, _, _, _, _, _, _, hWeakRows⟩ :=
    OriginalASDUnweightedCurvatureIncrementOnItsNativeClosures.the_same_original_unweighted_connection_has_its_bounded_weak_curvature_increment
      S hGeom X hX
  let inc := Alt (D intoA) + B intoA intoA
  obtain ⟨a, da, c, ha, _, hWeak, hc, hDiag, hIncRead⟩ := hWeakRows intoA
  let Q : Form := fun q => alternatingPair (c q) (hDiag q)
  let full : Form := fun q => Fref q + Q q
  have hEqQ : asTensor Q = c := rfl
  have hCanonicalWeak : ASDClosedGraph.WeakCurvatureIdentity E μ a da Fref full := by
    change ∀ᵐ q ∂μ, ∀ (v w : Tan q) (s : E.Fiber q),
      ASDAdjoint.AdjointFiber.toEnd _ (full q ![v,w]) s =
        ASDAdjoint.AdjointFiber.toEnd _ (Fref q ![v,w]) s +
        ASDAdjoint.AdjointFiber.toEnd _ (da q ![v,w] - da q ![w,v]) s +
        ASDAdjoint.AdjointFiber.toEnd _ (a q ![v])
          (ASDAdjoint.AdjointFiber.toEnd _ (a q ![w]) s) -
        ASDAdjoint.AdjointFiber.toEnd _ (a q ![w])
          (ASDAdjoint.AdjointFiber.toEnd _ (a q ![v]) s)
    filter_upwards [hIncRead] with q hq
    intro v w s
    have hEndAdd (u t : ASDAdjoint.Fiber E q) :
        ASDAdjoint.AdjointFiber.toEnd _ (u+t) s =
          ASDAdjoint.AdjointFiber.toEnd _ u s + ASDAdjoint.AdjointFiber.toEnd _ t s := rfl
    change ASDAdjoint.AdjointFiber.toEnd _ (Fref q ![v,w] + asTensor Q q ![v,w]) s = _
    rw [hEqQ, hq v w, hEndAdd, hEndAdd, original_adjoint_commutator_toEnd_apply]
    abel
  have hAReal : ASDDomains.PhysicalRealization E J S.atlas g μ A.val.val Dref
      1 (m - 1) (fun _ => 1) x a := by
    convert ha using 1
  unfold ASDClosedGraph.WeakASD at hx
  obtain ⟨b, db, R, H, hb, hdb, hR, hWeakH, hSDH⟩ := hx
  have hCompare :=
    OriginalASDWeakCurvatureIsDeterminedByTheSameConfiguration.the_same_original_weak_curvature_is_determined_by_the_completed_configuration
      S hGeom x a b da db full H Fref R hAReal hb hWeak hdb hRef hR hCanonicalWeak hWeakH
  have hFullSD : ∀ᵐ q ∂μ, ASDClosedGraph.selfDualPart E g full q = 0 := by
    filter_upwards [hCompare, hSDH] with q hSame hZero
    simpa only [ASDClosedGraph.selfDualPart, hSame.2.2] using hZero

  obtain ⟨proj, _, _, hProjPhys⟩ :=
    OriginalASDOrientationSignGivesItsNativeSelfDualProjection.the_orientation_sign_gives_the_same_bounded_native_selfdual_projection
      S hν hGeom hSign (X 2 (m - 2)) (hX 2 (m - 2))
  let z := proj inc
  have hIncPhys : ASDDomains.PhysicalRealization E J S.atlas g μ A.val.val Dref
      2 (m - 2) (fun _ => 1) (intoEq inc) (asTensor Q) := by
    rw [hEqQ]
    exact hc
  let coef (U : ASDAdjoint.CovariantTensor E 2) :=
    CovariantWeakSobolev.weightedTensor ad g basis (fun _ => 1) U
  let readAt (q : P) :=
    CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E) (p := 2) ad g q basis
  have hCoef (U : ASDAdjoint.CovariantTensor E 2) (q : P) : coef U q = readAt q (U q) :=
    unweighted_tensor_readout basis g U q
  have hProjRead : coef (selfDual Q) =ᵐ[μ] (fun q => (z.val.ofLp 0) q) := by
    have h := hProjPhys inc Q hIncPhys
    simpa only [ASDDomains.PhysicalRealization, ASDDomains.zeroJet, one_smul] using h

  have hHodgeAdd (q : P) (A B : Tan q [⋀^Fin 2]→L[ℝ] ASDAdjoint.Fiber E q) :
      ASDGeometry.hodgeAt G g q (A+B) =
        ASDGeometry.hodgeAt G g q A + ASDGeometry.hodgeAt G g q B := by
    let FormAt := Tan q [⋀^Fin 2]→L[ℝ] ASDAdjoint.Fiber E q
    have hRaised (i j : Fin 4) :
        ASDGeometry.raisedCoefficient G g q (A+B) i j =
          ASDGeometry.raisedCoefficient G g q A i j + ASDGeometry.raisedCoefficient G g q B i j := by
      let w (k l : Fin 4) : ℝ :=
        ((ASDGeometry.metricGram G g q)⁻¹ i k) * ((ASDGeometry.metricGram G g q)⁻¹ j l)
      let e (k l : Fin 4) : Fin 2 → Tan q :=
        ![ASDGeometry.tangentFrame G q k, ASDGeometry.tangentFrame G q l]
      let term (C : FormAt) (k l : Fin 4) := w k l • C (e k l)
      have ht (k l : Fin 4) : term (A+B) k l = term A k l + term B k l := by
        change w k l • (A (e k l) + B (e k l)) =
          w k l • A (e k l) + w k l • B (e k l)
        exact smul_add _ _ _
      change (∑ k, ∑ l, term (A+B) k l) =
        (∑ k, ∑ l, term A k l) + ∑ k, ∑ l, term B k l
      calc
        _ = ∑ k, ∑ l, (term A k l + term B k l) :=
          Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun l _ => ht k l))
        _ = _ := by simp only [Finset.sum_add_distrib]
    apply ContinuousAlternatingMap.ext
    intro v
    simp only [ASDGeometry.hodgeAt, ContinuousAlternatingMap.sum_apply,
      ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smulRight_apply]
    let i (k : Fin 6) := ASDGeometry.pairFirst (ASDGeometry.complementaryPair k)
    let j (k : Fin 6) := ASDGeometry.pairSecond (ASDGeometry.complementaryPair k)
    let act (k : Fin 6) (a : ASDAdjoint.Fiber E q) :=
      (ASDGeometry.twoFormBasis G q k) v • ASDGeometry.volumeCoefficient G g q • a
    let term (C : FormAt) (k : Fin 6) :=
      act k (ASDGeometry.raisedCoefficient G g q C (i k) (j k))
    have ht (k : Fin 6) : term (A+B) k = term A k + term B k := by
      refine (congrArg (act k) (hRaised (i k) (j k))).trans ?_
      dsimp only [act, term]
      simp only [smul_add]
    change (∑ k, term (A+B) k) = (∑ k, term A k) + ∑ k, term B k
    calc
      _ = ∑ k, (term A k + term B k) := Finset.sum_congr rfl (fun k _ => ht k)
      _ = _ := Finset.sum_add_distrib
  have hDualAdd (F H : Form) (q : P) :
      selfDual (fun y => F y + H y) q = selfDual F q + selfDual H q := by
    have h : ASDClosedGraph.selfDualPart E g (fun q => F q + H q) q =
        ASDClosedGraph.selfDualPart E g F q + ASDClosedGraph.selfDualPart E g H q := by
      change (1/2 : ℝ) • ((F q + H q) + ASDGeometry.hodgeAt G g q (F q + H q)) =
        (1/2 : ℝ) • (F q + ASDGeometry.hodgeAt G g q (F q)) +
          (1/2 : ℝ) • (H q + ASDGeometry.hodgeAt G g q (H q))
      rw [hHodgeAdd]
      let f := ASDGeometry.hodgeAt G g q (F q)
      let h := ASDGeometry.hodgeAt G g q (H q)
      have rearrange : (F q + H q) + (f + h) = (F q + f) + (H q + h) := by abel
      exact (congrArg ((1 / 2 : ℝ) • ·) rearrange).trans
        (smul_add (1 / 2 : ℝ) (F q + f) (H q + h))
    exact congrArg (fun u : Tan q [⋀^Fin 2]→L[ℝ] ASDAdjoint.Fiber E q =>
      u.toContinuousMultilinearMap) h
  have hReadNeg : coef (selfDual Fref) =ᵐ[μ] (fun q => ((intoEq (-z)).val.ofLp 0) q) := by
    filter_upwards [hFullSD, hProjRead, Lp.coeFn_neg (z.val.ofLp 0)] with q hSD hZ hNeg
    have hZero : selfDual full q = 0 := by
      change (ASDClosedGraph.selfDualPart E g full q).toContinuousMultilinearMap = 0
      rw [hSD, ContinuousAlternatingMap.toContinuousMultilinearMap_zero]
    have hSum : selfDual Fref q + selfDual Q q = 0 := (hDualAdd Fref Q q).symm.trans hZero
    have hPoint : selfDual Fref q = -selfDual Q q := by
      calc
        selfDual Fref q = (selfDual Fref q + selfDual Q q) - selfDual Q q := by abel
        _ = -selfDual Q q := by rw [hSum, zero_sub]
    change coef (selfDual Fref) q = (-(z.val.ofLp 0)) q
    change (-(z.val.ofLp 0)) q = -((z.val.ofLp 0) q) at hNeg
    rw [hCoef (selfDual Fref) q, hPoint, map_neg, ← hCoef (selfDual Q) q, hZ, hNeg]
  have hReferencePhys : ASDDomains.PhysicalRealization E J S.atlas g μ A.val.val Dref
      2 (m - 2) (fun _ => 1) (intoEq (-z)) (selfDual Fref) := by
    simpa only [ASDDomains.PhysicalRealization, ASDDomains.zeroJet, one_smul] using hReadNeg

  have hSmoothRef : CovariantSobolev.SmoothTensor ad (asTensor Fref) :=
    actual_reference_curvature_is_smooth E J A Fref hRef
  have hOrbRef : ASDAdjoint.OrbifoldSmoothTensor E S.atlas 2 (asTensor Fref) := by
    intro s
    let C := S.atlas.charts s
    obtain ⟨B,gc,hB,hMetric,_⟩ :=
      OriginalASDDataToCoulombQuotient.same_original_raw_supplies_all_native_cover_tensor_jet_families S hGeom s
    obtain ⟨θ,hθ,_,hRead⟩ :=
      original_curvature_has_smooth_cover_lift E J g gc A Dref Fref hRef C B hB hMetric
    exact smooth_native_cover_read_is_actual_deck_equivariant E C 2 (asTensor Fref) θ hθ hRead
  have hHodge :=
    OriginalASDPhysicalHodgePreservesItsNativeSmoothTwoForms.the_same_original_metric_hodge_respects_its_physical_frames_and_orbifold_two_forms
      S hν hGeom Fref
  obtain ⟨bref, hValue, _⟩ :=
    OriginalASDSmoothPhysicalRealizationIdentifiesItsNativeCore.the_same_smooth_physical_realization_identifies_the_actual_native_core
      S hGeom 2 (m - 2) (intoEq (-z)) (selfDual Fref)
      (hHodge.2.1 hSmoothRef) (hHodge.2.2 hOrbRef) hReferencePhys
  exact ⟨Fref, bref, hRef, fun q => congrFun hValue q⟩

#print axioms the_same_original_weak_solution_supplies_its_native_reference_offset

end KnotHolonomy.ProofExecution20261113.OriginalASDWeakSolutionSuppliesItsNativeReferenceOffset
