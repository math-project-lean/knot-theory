import KnotHolonomy.ProofExecution20261113.OriginalASDFlatReferenceGivesItsActualAffineCurvature
import KnotHolonomy.ProofExecution20261113.OriginalASDUnweightedCurvatureIncrementOnItsNativeClosures
import KnotHolonomy.ProofExecution20261113.OriginalASDWeakCurvatureIsDeterminedByTheSameConfiguration
import KnotHolonomy.ProofExecution20261113.AdjointCoreSubspace
import KnotHolonomy.ProofExecution20261113.AdjointZeroJetFaithfulness

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 18000000
set_option linter.style.haveILetI false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 340000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDCoreGraphEqualsItsSameWeakPhysicalEquation

universe u

open KnotHolonomy.ProofExecution20261113 Module

open private curvature_unique from
  KnotHolonomy.ProofExecution20261113.OriginalASDReferenceAndAffineConnectionHaveTheirActualCartanAction
open private core_add jetMap_add from
  KnotHolonomy.ProofExecution20261113.AdjointCoreSubspace
open private unweighted_tensor_readout from
  KnotHolonomy.ProofExecution20261113.OriginalASDClosedAdjointJetsHaveTheirActualWeakWitness
open private pointTensorOfReadout pointTensor_readout from
  KnotHolonomy.ProofExecution20261113.OriginalASDHighNativeDomainHasItsPhysicalChartAndAffineConfiguration

private theorem pair_eta {T : Type*} (v : Fin 2 → T) : ![v 0, v 1] = v := by
  funext i
  fin_cases i <;> rfl

private def alternatingPair {U W : Type*}
    [AddCommMonoid U] [Module ℝ U] [TopologicalSpace U]
    [AddCommMonoid W] [Module ℝ W] [TopologicalSpace W]
    (c : U [×2]→L[ℝ] W) (h : ∀ v : U, c ![v,v] = 0) : U [⋀^Fin 2]→L[ℝ] W := by
  refine ⟨c, ?_⟩
  intro v i j he hij
  have h01 : v 0 = v 1 := by
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · exact he
    · exact he.symm
    · exact (hij rfl).elim
  rw [← pair_eta v, ← h01]
  exact h _

private def sameCarrierHomeomorph {Z : Type*} [TopologicalSpace Z] {A B : Set Z}
    (h : A = B) : A ≃ₜ B where
  toFun a := ⟨a.val, h ▸ a.property⟩
  invFun b := ⟨b.val, h.symm ▸ b.property⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl
  continuous_toFun := continuous_subtype_val.subtype_mk _
  continuous_invFun := continuous_subtype_val.subtype_mk _

private theorem closure_of_dense_graph {A B C : Type*}
    [TopologicalSpace A] [TopologicalSpace B] [T2Space B]
    (ι : C → A) (f : A → B) (hι : DenseRange ι) (hf : Continuous f)
    (x : A) (y : B) : (x,y) ∈ closure (range (fun a => (ι a, f (ι a)))) ↔ f x = y := by
  let s : Set (A × B) := range (fun a => (ι a, f (ι a)))
  let t : Set (A × B) := {p | f p.1 = p.2}
  have ht : IsClosed t := isClosed_eq (hf.comp continuous_fst) continuous_snd
  have hst : s ⊆ t := by
    rintro _ ⟨a,rfl⟩
    rfl
  constructor
  · exact fun h => closure_minimal hst ht h
  · intro h
    subst y
    let graph : A → A × B := fun z => (z, f z)
    have hg : Continuous graph := continuous_id.prodMk hf
    have hc : IsClosed (graph ⁻¹' closure s) := isClosed_closure.preimage hg
    have hd : range ι ⊆ graph ⁻¹' closure s := by
      rintro _ ⟨a,rfl⟩
      exact subset_closure (mem_range_self a)
    exact closure_minimal hd hc (hι x)

private def expectedType : Prop :=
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
  0 < ν → S.GeometryConditions → S.BoundaryIsFlat →
  let m := S.order;
  let Y := ASDClosedGraph.EquationSpace E J S.atlas g μ S.reference Dref m;
  let Core1 := ASDClosedGraph.ConnectionCore E J S.atlas g μ S.reference Dref m;
  let Core2 := ASDClosedGraph.EquationCore E J S.atlas g μ S.reference Dref m;
  let inj1 := ASDDomains.ofCore E J S.atlas g μ Aref Dref 1 (m-1);
  let inj2 := ASDDomains.ofCore E J S.atlas g μ Aref Dref 2 (m-2);
  let TForm := ASDClosedGraph.TwoForm E;
  let readSelfDual := fun (F : TForm) (q : P) =>
    (ASDClosedGraph.selfDualPart E g F q).toContinuousMultilinearMap;
  let Phys := fun (y : Y) (F : TForm) =>
    ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref 2 (m-2) (fun _ => 1) y (readSelfDual F);
  let X := AdjointCoreSubspace.sobolevSubmodule E J S.atlas g μ Aref Dref;
  let Yc := ↥(X 2 (m-2));
  let intoY := fun z : Yc => (⟨z.val, by
    change z.val ∈ ASDDomains.SobolevJetSet E J S.atlas g μ Aref Dref 2 (m-2)
    rw [← AdjointCoreSubspace.sobolevSubmodule_carrier E J S.atlas g μ Aref Dref 2 (m-2)]
    exact z.property⟩ : Y);
  let formTensor := fun (F : TForm) (q : P) => (F q).toContinuousMultilinearMap;
  let readForm := fun (x : Yc) (F : TForm) =>
    ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref 2 (m-2) (fun _ => 1)
      (intoY x) (formTensor F);
  let T := TangentSpace (𝓡 4) (M := P);
  ∀ (Fref : TForm) (bref : Core2),
    ASDClosedGraph.CurvatureRepresents E Aref Fref →
    (∀ q, bref.val.val q = readSelfDual Fref q) →
    (∀ a : Core1, ∃ Fa : TForm,
      ASDClosedGraph.CurvatureRepresents E
        (ASDClosedGraph.coreConnection E J S.atlas g μ S.reference Dref m (fun _ => 1) a) Fa ∧
      ∀ (q : P) (v w : T q) (s : E.Fiber q),
        let aa := a.val.val q;
        let da := CovariantSobolev.jetAt ad g Dref.val a.val.val 1 q;
        ASDAdjoint.AdjointFiber.toEnd _ (Fa q ![v,w]) s =
          ASDAdjoint.AdjointFiber.toEnd _ (Fref q ![v,w]) s +
          ASDAdjoint.AdjointFiber.toEnd _ (da ![v,w] - da ![w,v]) s +
          ASDAdjoint.AdjointFiber.toEnd _ (aa ![v])
            (ASDAdjoint.AdjointFiber.toEnd _ (aa ![w]) s) -
          ASDAdjoint.AdjointFiber.toEnd _ (aa ![w])
            (ASDAdjoint.AdjointFiber.toEnd _ (aa ![v]) s)) →
    ∀ proj : Yc →L[ℝ] Yc,
      (∀ (x : Yc) (a : Core2) (F : TForm),
        x.val = (inj2 a).val → a.val.val = formTensor F →
        ∃ b : Core2, (proj x).val = (inj2 b).val ∧ b.val.val = readSelfDual F) →
      (∀ (x : Yc) (F : TForm), readForm x F → Phys (intoY (proj x)) F) →
  ∃ Φ : S.Configuration → Y,
    Continuous Φ ∧
    (∀ (x : S.Configuration) (y : Y),
      (x,y) ∈ ASDClosedGraph.OriginalNonlinearGraph E J S.atlas g μ S.reference Dref m ↔ Φ x = y) ∧
    (∀ a : Core1, ∃ (b : Core2) (F : ASDClosedGraph.TwoForm E),
      Φ (inj1 a) = inj2 b ∧
      ASDClosedGraph.CurvatureRepresents E
        (ASDClosedGraph.coreConnection E J S.atlas g μ S.reference Dref m (fun _ => 1) a) F ∧
      ∀ q : P, b.val.val q = (ASDClosedGraph.selfDualPart E g F q).toContinuousMultilinearMap) ∧
    (∀ x : S.Configuration, ∃ F : TForm,
      ASDClosedGraph.OriginalCurvatureRepresents E J S.atlas g μ S.reference Dref m x F ∧ Phys (Φ x) F) ∧
    ASDClosedGraph.OriginalPDEAgreementGoal E J S.atlas g μ S.reference Dref m (fun _ => 1)

theorem the_same_original_affine_quadratic_curvature_gives_its_closed_graph_and_weak_equation : expectedType.{u} := by
  classical
  intro K disk ν omega S G P
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : MeasurableSpace P := borel P

  intro E J g Aref Dref μ ad _hν hGeom _hFlat m Y Core1 Core2 inj1 inj2 TForm readSelfDual Phys
    X Yc intoY formTensor readForm T Fref bref hRef hBref hCartan proj hProjCore hProjPhys
  let Tensor := ASDAdjoint.CovariantTensor E
  let Ac := ↥(X 1 (m-1))
  let coeffBasis := ASDDomains.coefficientBasis
  have hX (p k : ℕ) : (X p k : Set (ASDDomains.JetSpace μ p k)) =
      ASDDomains.SobolevJetSet E J S.atlas g μ Aref Dref p k :=
    AdjointCoreSubspace.sobolevSubmodule_carrier E J S.atlas g μ Aref Dref p k
  let intoA : S.Configuration ≃ₜ Ac := sameCarrierHomeomorph (hX 1 (m-1)).symm
  let ontoY : Yc ≃ₜ Y := sameCarrierHomeomorph (hX 2 (m-2))
  have hIntoY (z : Yc) : intoY z = ontoY z := Subtype.ext rfl
  have hYCont : Continuous intoY := by
    have h : intoY = (ontoY : Yc → Y) := funext hIntoY
    exact h.symm ▸ ontoY.continuous
  obtain ⟨D, Alt, B, _, _, _, _, _, hInc, _, _, hIncCore, hIncWeak⟩ :=
    OriginalASDUnweightedCurvatureIncrementOnItsNativeClosures.the_same_original_unweighted_connection_has_its_bounded_weak_curvature_increment
      S hGeom X hX
  let inc : Ac → Yc := fun x => Alt (D x) + B x x
  let brefc : Yc := ontoY.symm (inj2 bref)
  let Φ : S.Configuration → Y := fun x => intoY (brefc + proj (inc (intoA x)))
  have hΦCont : Continuous Φ :=
    hYCont.comp (continuous_const.add (proj.continuous.comp (hInc.comp intoA.continuous)))

  let coef (c : Tensor 2) := CovariantWeakSobolev.weightedTensor
    ad g coeffBasis (fun _ => 1) c
  let readAt (q : P) :=
    CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E) (p := 2)
      ad g q coeffBasis
  have hCoef (c : Tensor 2) (q : P) : coef c q = readAt q (c q) :=
    unweighted_tensor_readout coeffBasis g c q
  have hZeroRead (c : Tensor 2) (q : P) :
      CovariantSobolev.weightedJet ad g Dref.val coeffBasis (fun _ => 1) c 0 q = coef c q := by
    apply PiLp.ext
    intro i
    simp only [coef, CovariantSobolev.weightedJet, CovariantWeakSobolev.weightedTensor, one_mul]
    let v : Fin 2 → T q := fun j => CovariantSobolev.metricFrame g q (i.1 j)
    change CovariantSobolev.metricFiberCoefficient ad coeffBasis q
      (c q (fun j => FiberBundle.extend (Model 4) (v j) q)) i.2 =
      CovariantSobolev.metricFiberCoefficient ad coeffBasis q (c q v) i.2
    exact congrArg (fun u : Fin 2 → T q =>
      CovariantSobolev.metricFiberCoefficient ad coeffBasis q (c q u) i.2)
      (funext fun j => FiberBundle.extend_apply_self _ _)
  have hBRefCoef : coef (readSelfDual Fref) =ᵐ[μ] (fun q => brefc.val.ofLp 0 q) := by
    have hre : (fun q => (inj2 bref).val.ofLp 0 q) =ᵐ[μ]
        CovariantSobolev.weightedJet ad g Dref.val coeffBasis (fun _ => 1) bref.val.val 0 :=
      (bref.val.property.2 (0 : Fin (m-2+1))).coeFn_toLp
    filter_upwards [hre] with q hq
    change coef (readSelfDual Fref) q = (inj2 bref).val.ofLp 0 q
    rw [hq, hZeroRead, hCoef, hCoef, hBref]
  have hPhysSum (z w : Yc) (a b : Tensor 2)
      (ha : coef a =ᵐ[μ] (fun q => z.val.ofLp 0 q))
      (hb : coef b =ᵐ[μ] (fun q => w.val.ofLp 0 q)) :
      coef (a+b) =ᵐ[μ] (fun q => (z+w).val.ofLp 0 q) := by
    filter_upwards [ha, hb, Lp.coeFn_add (z.val.ofLp 0) (w.val.ofLp 0)] with q hqa hqb hsum
    change coef (a+b) q = (z.val.ofLp 0 + w.val.ofLp 0) q
    rw [hCoef, hsum, Pi.add_apply]
    change readAt q (a q + b q) = _
    rw [map_add, ← hCoef, ← hCoef, hqa, hqb]
    rfl

  have hHodgeAdd (q : P) (A B : T q [⋀^Fin 2]→L[ℝ] ASDAdjoint.Fiber E q) :
      ASDGeometry.hodgeAt G g q (A+B) =
        ASDGeometry.hodgeAt G g q A + ASDGeometry.hodgeAt G g q B := by
    let FormAt := T q [⋀^Fin 2]→L[ℝ] ASDAdjoint.Fiber E q
    have hRaised (i j : Fin 4) :
        ASDGeometry.raisedCoefficient G g q (A+B) i j =
          ASDGeometry.raisedCoefficient G g q A i j + ASDGeometry.raisedCoefficient G g q B i j := by
      let w (k l : Fin 4) : ℝ :=
        ((ASDGeometry.metricGram G g q)⁻¹ i k) * ((ASDGeometry.metricGram G g q)⁻¹ j l)
      let e (k l : Fin 4) : Fin 2 → T q :=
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
  have hDualAdd (F H : TForm) :
      readSelfDual (fun q => F q + H q) = readSelfDual F + readSelfDual H := by
    funext q
    have h : ASDClosedGraph.selfDualPart E g (fun q => F q + H q) q =
        ASDClosedGraph.selfDualPart E g F q + ASDClosedGraph.selfDualPart E g H q := by
      change (1/2 : ℝ) • ((F q + H q) + ASDGeometry.hodgeAt G g q (F q + H q)) =
        (1/2 : ℝ) • (F q + ASDGeometry.hodgeAt G g q (F q)) +
          (1/2 : ℝ) • (H q + ASDGeometry.hodgeAt G g q (H q))
      rw [hHodgeAdd]
      simp only [smul_add]
      abel
    exact congrArg (fun u : T q [⋀^Fin 2]→L[ℝ] ASDAdjoint.Fiber E q =>
      u.toContinuousMultilinearMap) h

  have hEndAdd (q : P) (x y : ASDAdjoint.Fiber E q) (s : E.Fiber q) :
      ASDAdjoint.AdjointFiber.toEnd _ (x+y) s =
        ASDAdjoint.AdjointFiber.toEnd _ x s + ASDAdjoint.AdjointFiber.toEnd _ y s := rfl
  have hAction (a : Tensor 1) (c : Tensor 2) (Q : TForm) (hQ : formTensor Q = c)
      (q : P) (v w : T q) (s : E.Fiber q) (t : ASDAdjoint.Fiber E q)
      (h : c q ![v,w] = t + originalAdjointCommutator (E.Fiber q) (a q ![v]) (a q ![w])) :
      ASDAdjoint.AdjointFiber.toEnd _ ((Fref q + Q q) ![v,w]) s =
        ASDAdjoint.AdjointFiber.toEnd _ (Fref q ![v,w]) s +
        ASDAdjoint.AdjointFiber.toEnd _ t s +
        ASDAdjoint.AdjointFiber.toEnd _ (a q ![v])
          (ASDAdjoint.AdjointFiber.toEnd _ (a q ![w]) s) -
        ASDAdjoint.AdjointFiber.toEnd _ (a q ![w])
          (ASDAdjoint.AdjointFiber.toEnd _ (a q ![v]) s) := by
    change ASDAdjoint.AdjointFiber.toEnd _ (Fref q ![v,w] + formTensor Q q ![v,w]) s = _
    rw [hQ, h, hEndAdd, hEndAdd, original_adjoint_commutator_toEnd_apply]
    abel
  have hForms (F F' : TForm) (h : ∀ (q : P) (v w : T q) (s : E.Fiber q),
      ASDAdjoint.AdjointFiber.toEnd _ (F q ![v,w]) s =
        ASDAdjoint.AdjointFiber.toEnd _ (F' q ![v,w]) s) : F = F' := by
    funext q
    apply ContinuousAlternatingMap.ext
    intro v
    apply Subtype.ext
    apply ContinuousLinearMap.ext
    intro s
    simpa only [pair_eta, ASDAdjoint.AdjointFiber.toEnd, ASDAdjoint.FrobeniusEnd.toEnd]
      using h q (v 0) (v 1) s

  have hWeakRows (x : S.Configuration) :
      ∃ (a : Tensor 1) (da : Tensor 2) (F : TForm),
      ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref 1 (m-1) (fun _ => 1) x a ∧
      CovariantWeakSobolev.WeakCovariantDerivative ad g Dref.val coeffBasis a da ∧
      ASDClosedGraph.WeakCurvatureIdentity E μ a da Fref F ∧ Phys (Φ x) F := by
    obtain ⟨a, da, c, ha, _, hWeak, hc, hDiag, hIncRead⟩ := hIncWeak (intoA x)
    let Q : TForm := fun q => alternatingPair (c q) (hDiag q)
    have hTensor : formTensor Q = c := rfl
    let F : TForm := fun q => Fref q + Q q
    have hWeakId : ASDClosedGraph.WeakCurvatureIdentity E μ a da Fref F := by
      change ∀ᵐ q ∂μ, ∀ (v w : T q) (s : E.Fiber q),
        ASDAdjoint.AdjointFiber.toEnd _ (F q ![v,w]) s =
          ASDAdjoint.AdjointFiber.toEnd _ (Fref q ![v,w]) s +
          ASDAdjoint.AdjointFiber.toEnd _ (da q ![v,w] - da q ![w,v]) s +
          ASDAdjoint.AdjointFiber.toEnd _ (a q ![v])
            (ASDAdjoint.AdjointFiber.toEnd _ (a q ![w]) s) -
          ASDAdjoint.AdjointFiber.toEnd _ (a q ![w])
            (ASDAdjoint.AdjointFiber.toEnd _ (a q ![v]) s)
      filter_upwards [hIncRead] with q hq
      intro v w s
      exact hAction a c Q hTensor q v w s _ (hq v w)
    have hReadQ : readForm (inc (intoA x)) Q := by
      change ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref 2 (m-2)
        (fun _ => 1) (intoY (inc (intoA x))) (formTensor Q)
      rw [hTensor]
      exact hc
    have hReadProj := hProjPhys (inc (intoA x)) Q hReadQ
    have hReadProj' : coef (readSelfDual Q) =ᵐ[μ]
        (fun q => (proj (inc (intoA x))).val.ofLp 0 q) := by
      change coef (readSelfDual Q) =ᵐ[μ]
        (fun q => (1 : ℝ) • (proj (inc (intoA x))).val.ofLp 0 q) at hReadProj
      simpa only [one_smul] using hReadProj
    refine ⟨a, da, F, ha, hWeak, hWeakId, ?_⟩
    change coef (readSelfDual F) =ᵐ[μ] (fun q => (1 : ℝ) • (brefc + proj (inc (intoA x))).val.ofLp 0 q)
    have hDual : readSelfDual F = readSelfDual Fref + readSelfDual Q := hDualAdd Fref Q
    rw [hDual]
    simpa only [one_smul] using hPhysSum brefc (proj (inc (intoA x)))
      (readSelfDual Fref) (readSelfDual Q) hBRefCoef hReadProj'

  have hCoreRows (a : Core1) : ∃ (b : Core2) (F : TForm),
      Φ (inj1 a) = inj2 b ∧
      ASDClosedGraph.CurvatureRepresents E
        (ASDClosedGraph.coreConnection E J S.atlas g μ S.reference Dref m (fun _ => 1) a) F ∧
      ∀ q : P, b.val.val q = readSelfDual F q := by
    let x : Ac := intoA (inj1 a)
    obtain ⟨c, hc, hC⟩ := hIncCore a x rfl
    have hDiag (q : P) (v : T q) : c.val.val q ![v,v] = 0 := by
      let da := CovariantSobolev.jetAt ad g Dref.val a.val.val 1 q
      have hd : c.val.val q ![v,v] = da ![v,v] - da ![v,v] +
          originalAdjointCommutator (E.Fiber q) (a.val.val q ![v]) (a.val.val q ![v]) := hC q v v
      rw [hd, sub_self, zero_add]
      apply Subtype.ext
      apply ContinuousLinearMap.ext
      intro s
      change ASDAdjoint.AdjointFiber.toEnd _
        (originalAdjointCommutator (E.Fiber q) (a.val.val q ![v]) (a.val.val q ![v])) s = 0
      rw [original_adjoint_commutator_toEnd_apply, sub_self]
    let Q : TForm := fun q => alternatingPair (c.val.val q) (hDiag q)
    have hTensor : formTensor Q = c.val.val := rfl
    obtain ⟨Fa, hFa, hCartanA⟩ := hCartan a
    have hForm : (fun q => Fref q + Q q) = Fa := by
      apply hForms
      intro q v w s
      exact (hAction a.val.val c.val.val Q hTensor q v w s _ (hC q v w)).trans
        (hCartanA q v w s).symm
    obtain ⟨b, hb, hB⟩ := hProjCore (inc x) c Q hc hTensor.symm
    let out : Core2 := core_add E J S.atlas g μ Aref Dref 2 (m-2) bref b
    refine ⟨out, Fa, ?_, hFa, ?_⟩
    · apply Subtype.ext
      change brefc.val + (proj (inc x)).val =
        ASDDomains.jetMap E J S.atlas g μ Aref Dref 2 (m-2)
          (core_add E J S.atlas g μ Aref Dref 2 (m-2) bref b)
      rw [jetMap_add]
      change (inj2 bref).val + (proj (inc x)).val = (inj2 bref).val + (inj2 b).val
      rw [hb]
    · intro q
      change bref.val.val q + b.val.val q = readSelfDual Fa q
      rw [hBref q, hB, ← hForm]
      exact (congrFun (hDualAdd Fref Q) q).symm

  let coreGraph := ASDClosedGraph.CoreGraph E J S.atlas g μ S.reference Dref m (fun _ => 1)
  have hCoreGraph : coreGraph = range (fun a : Core1 => (inj1 a, Φ (inj1 a))) := by
    ext p
    rcases p with ⟨x,y⟩
    constructor
    · intro hp
      obtain ⟨a, b, F, hx, hy, hF, hR⟩ := hp
      have hx' : x = inj1 a := Subtype.ext hx
      have hy' : y = inj2 b := Subtype.ext hy
      obtain ⟨c, Fc, hRow, hFc, hRc⟩ := hCoreRows a
      have hSame : F = Fc := curvature_unique E
        (ASDClosedGraph.coreConnection E J S.atlas g μ S.reference Dref m (fun _ => 1) a)
          F Fc hF hFc
      have hbc : b = c := by
        apply Subtype.ext
        apply Subtype.ext
        funext q
        simpa only [inv_one, one_smul, hSame, hRc] using hR q
      exact ⟨a, Prod.ext hx'.symm (hRow.trans ((congrArg inj2 hbc).symm.trans hy'.symm))⟩
    · rintro ⟨a, h⟩
      obtain ⟨b, F, hRow, hF, hR⟩ := hCoreRows a
      have heq : (x,y) = (inj1 a, inj2 b) :=
        h.symm.trans (congrArg (fun z => (inj1 a,z)) hRow)
      rw [heq]
      refine ⟨a,b,F,rfl,rfl,hF,?_⟩
      intro q
      simpa only [inv_one, one_smul] using hR q
  have hDense : DenseRange inj1 := by
    intro x
    apply closure_subtype.mpr
    have hImg : Subtype.val '' range inj1 =
        range (ASDDomains.jetMap E J S.atlas g μ Aref Dref 1 (m-1)) := by
      rw [← range_comp]
      rfl
    rw [hImg]
    exact x.property
  have hGraph (x : S.Configuration) (y : Y) :
      (x,y) ∈ ASDClosedGraph.OriginalNonlinearGraph E J S.atlas g μ S.reference Dref m ↔ Φ x = y := by
    change (x,y) ∈ closure coreGraph ↔ Φ x = y
    rw [hCoreGraph]
    exact closure_of_dense_graph inj1 Φ hDense hΦCont x y

  have hZeroPhysical (y : Y) (F : TForm) (hy : Phys y F) :
      y.val.ofLp 0 = 0 ↔ ∀ᵐ q ∂μ, ASDClosedGraph.selfDualPart E g F q = 0 := by
    change coef (readSelfDual F) =ᵐ[μ] (fun q => (1 : ℝ) • y.val.ofLp 0 q) at hy
    simp only [one_smul] at hy
    constructor
    · intro hz
      rw [hz] at hy
      filter_upwards [hy, Lp.coeFn_zero (E := CovariantSobolev.JetValue
        (n := 4) (r := ASDDomains.coefficientDimension) 2 0) (p := 2) (μ := μ)] with q hq h0
      have hn : readAt q (readSelfDual F q) = 0 :=
        (hCoef (readSelfDual F) q).symm.trans (hq.trans h0)
      have hT := pointTensor_readout E J g q 2 (readSelfDual F q)
      change pointTensorOfReadout E J g q 2 (readAt q (readSelfDual F q)) = readSelfDual F q at hT
      rw [hn, map_zero] at hT
      apply ContinuousAlternatingMap.ext
      intro v
      change readSelfDual F q v = 0
      rw [← hT]
      rfl
    · intro hz
      apply Lp.ext
      filter_upwards [hy, hz, Lp.coeFn_zero (E := CovariantSobolev.JetValue
        (n := 4) (r := ASDDomains.coefficientDimension) 2 0) (p := 2) (μ := μ)] with q hq hF h0
      rw [← hq, hCoef]
      change readAt q (ASDClosedGraph.selfDualPart E g F q).toContinuousMultilinearMap = _
      rw [hF, ContinuousAlternatingMap.toContinuousMultilinearMap_zero, map_zero]
      exact h0.symm

  refine ⟨Φ, hΦCont, hGraph, hCoreRows, ?_, ?_⟩
  · intro x
    obtain ⟨a, da, F, ha, hWeak, hId, hPhys⟩ := hWeakRows x
    exact ⟨F, ⟨a, da, Fref, ha, hWeak, hRef, hId⟩, hPhys⟩
  · intro x
    obtain ⟨a, da, F, ha, hWeak, hId, hPhys⟩ := hWeakRows x
    constructor
    · rintro ⟨y, hy, hxy⟩
      have hEq : Φ x = y := (hGraph x y).mp hxy
      have hz : (Φ x).val.ofLp 0 = 0 := by
        rw [hEq, hy]
        rfl
      exact ⟨a, da, Fref, F, ha, hWeak, hRef, hId, (hZeroPhysical (Φ x) F hPhys).mp hz⟩
    · rintro ⟨b, db, R, H, hb, hdb, hR, hIdH, hSDH⟩
      have hSame :=
        OriginalASDWeakCurvatureIsDeterminedByTheSameConfiguration.the_same_original_weak_curvature_is_determined_by_the_completed_configuration
          S hGeom x a b da db F H Fref R ha hb hWeak hdb hRef hR hId hIdH
      have hSD : ∀ᵐ q ∂μ, ASDClosedGraph.selfDualPart E g F q = 0 := by
        filter_upwards [hSame, hSDH] with q hq h0
        simpa only [ASDClosedGraph.selfDualPart, hq.2.2] using h0
      have hz := (hZeroPhysical (Φ x) F hPhys).mpr hSD
      let z : Y := intoY 0
      have hEq : Φ x = z := by
        apply AdjointZeroJetFaithfulness.zeroJet_injective E J S.atlas g μ Aref Dref 2 (m-2) hGeom.volume
        exact hz
      exact ⟨z, rfl, (hGraph x z).mpr hEq⟩

end KnotHolonomy.ProofExecution20261113.OriginalASDCoreGraphEqualsItsSameWeakPhysicalEquation
