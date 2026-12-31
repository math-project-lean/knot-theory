import KnotHolonomy.ProofExecution20261113.OriginalASDLiteralWeakIntertwiningGivesItsOrdinaryCartanRows
import KnotHolonomy.ProofExecution20261113.OriginalASDActualWeakFirstJetsHaveOrdinaryFrameApproximations
import KnotHolonomy.ProofExecution20261113.OriginalASDOrdinaryWeakCartanRowsGlueOnTheirNativeMeasure

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise
set_option autoImplicit false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 340000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDWeakCurvatureTransformsUnderItsActualGauge

universe u

open KnotHolonomy.ProofExecution20261113 CovariantSobolev ContinuousLinearMap

open private frameSet_open from
  KnotHolonomy.ProofExecution20261113.NativeAdjointConnectionConstruction
open private originalCompactChart_aeFromMetricVolume from
  KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalGaugeChartAndCartanReads
open private curvatureAt curvatureAt_action from
  KnotHolonomy.ProofExecution20261113.OriginalASDOrdinaryWeakCartanRowsGlueOnTheirNativeMeasure
open private ae_on_open_from_compacts from
  KnotHolonomy.ProofExecution20261113.OriginalASDLiteralWeakIntertwiningGivesItsOrdinaryCartanRows

private abbrev FrameOperator := SU2Model →L[ℝ] SU2Model

private abbrev StrongOn [Fact (1 ≤ (2 : ℝ≥0∞))] (C : Set (Model 4))
    (f : ℕ → Model 4 → FrameOperator) (f₀ : Model 4 → FrameOperator) :=
  let μC := (volume : Measure (Model 4)).restrict C
  ∃ (v : ℕ → Lp FrameOperator 2 μC) (v₀ : Lp FrameOperator 2 μC),
    Tendsto v atTop (𝓝 v₀) ∧ (∀ n, (v n : Model 4 → FrameOperator) =ᵐ[μC] f n) ∧
    (v₀ : Model 4 → FrameOperator) =ᵐ[μC] f₀

private abbrev OrdinaryApproximation [Fact (1 ≤ (2 : ℝ≥0∞))] (O : Set (Model 4))
    (f : Model 4 → FrameOperator) (df : Fin 4 → Model 4 → FrameOperator) :=
  ∃ s : ℕ → Model 4 → FrameOperator,
    (∀ n, ContDiffOn ℝ ∞ (s n) O) ∧
    (∀ C : Set (Model 4), IsCompact C → C ⊆ O → StrongOn C s f) ∧
    ∀ i : Fin 4, ∀ C : Set (Model 4), IsCompact C → C ⊆ O →
      StrongOn C
        (fun n z => fderiv ℝ (s n) z (EuclideanSpace.basisFun (Fin 4) ℝ i)) (df i)

private theorem ordinaryApproximation_congr [Fact (1 ≤ (2 : ℝ≥0∞))]
    {O : Set (Model 4)} {f f' : Model 4 → FrameOperator}
    {df df' : Fin 4 → Model 4 → FrameOperator}
    (h : OrdinaryApproximation O f df)
    (hf : ∀ᵐ z ∂(volume : Measure (Model 4)), z ∈ O → f z = f' z)
    (hdf : ∀ i, ∀ᵐ z ∂(volume : Measure (Model 4)), z ∈ O → df i z = df' i z) :
    OrdinaryApproximation O f' df' := by
  have transfer {a b : Model 4 → FrameOperator} {C : Set (Model 4)}
      (hC : IsCompact C) (hCO : C ⊆ O)
      (hab : ∀ᵐ z ∂(volume : Measure (Model 4)), z ∈ O → a z = b z) :
      a =ᵐ[(volume : Measure (Model 4)).restrict C] b :=
    (ae_restrict_iff' hC.measurableSet).2 (hab.mono fun z hz hzC => hz (hCO hzC))
  obtain ⟨s, hs, hBase, hDiff⟩ := h
  refine ⟨s, hs, ?_, ?_⟩
  · intro C hC hCO
    obtain ⟨v,v₀,ht,hv,hv₀⟩ := hBase C hC hCO
    exact ⟨v,v₀,ht,hv,hv₀.trans (transfer hC hCO hf)⟩
  · intro i C hC hCO
    obtain ⟨v,v₀,ht,hv,hv₀⟩ := hDiff i C hC hCO
    exact ⟨v,v₀,ht,hv,hv₀.trans (transfer hC hCO (hdf i))⟩

set_option maxHeartbeats 2500000 in
set_option linter.style.haveILetI false in
theorem the_same_original_weak_curvatures_and_equations_transform_under_the_gauge_witness :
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
  S.GeometryConditions →
  let H := S.endGeometry;
  let m := S.order;
  let TForm := ASDClosedGraph.TwoForm E;
  let Tan := TangentSpace (𝓡 4) (M := P);
  let inter := ASDWeightedGauge.Intertwines E H S.atlas g μ m J S.reference Dref S.nativeEnd (fun _ => 1);
  let gm := ASDWeightedGauge.gaugeMap E H S.atlas g μ Aref S.nativeEnd m;
  let represents := ASDClosedGraph.OriginalCurvatureRepresents E J S.atlas g μ S.reference Dref m;
  let weak := ASDClosedGraph.WeakASD E J S.atlas g μ S.reference Dref m (fun _ => 1);
  let conj := fun (u : S.Gauge) (Fa Fb : TForm) (q : P) =>
    ∀ (v w : Tan q) (s : E.Fiber q),
      ASDAdjoint.AdjointFiber.toEnd _ (Fb q ![v,w]) ((gm u).map q s) =
        (gm u).map q (ASDAdjoint.AdjointFiber.toEnd _ (Fa q ![v,w]) s);
  ∀ (a b : S.Configuration), S.Equivalent a b →
    ∃ u : S.Gauge,
      inter u a b ∧
      (∃ Fa Fb : TForm, represents a Fa ∧ represents b Fb) ∧
      (∀ Fa Fb : TForm, represents a Fa → represents b Fb →
        ∀ᵐ q ∂μ, conj u Fa Fb q ∧
          conj u (ASDClosedGraph.selfDualPart E g Fa) (ASDClosedGraph.selfDualPart E g Fb) q) ∧
      (weak a ↔ weak b) := by
  classical
  intro K disk ν omega S G P
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) := FramedSU2Bundle.normedFiber S.bundle
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) := FramedSU2Bundle.hermitianFiber S.bundle
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) := FramedSU2Bundle.realNormedFiber S.bundle
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) := FramedSU2Bundle.scalarTower S.bundle
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) := ASDAdjoint.fiberFiniteDimensional S.bundle
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) := ASDAdjoint.fiberCompleteSpace S.bundle
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : MeasurableSpace P := borel P
  intro E J g Aref Dref μ ad hGeom H
  letI := H.fiberBundle
  letI := H.vectorBundle
  letI := H.smoothBundle
  intro m TForm Tan inter gm represents weak conj
  refine OriginalASDOrdinaryWeakCartanRowsGlueOnTheirNativeMeasure.the_same_original_chart_rows_give_actual_weak_curvature_and_asd_invariance
    S hGeom ?_
  intro x y u hInter A B dA dB R Fa Fb hA hB hdA hdB hR hFa hFb
  obtain ⟨T,hm,hT,hRows⟩ :=
    OriginalASDLiteralWeakIntertwiningGivesItsOrdinaryCartanRows.the_same_original_weak_intertwining_supplies_its_actual_ordinary_cartan_rows
      S hGeom x y u hInter
  obtain ⟨A',dA',hA',hdA',hApproxA⟩ :=
    OriginalASDActualWeakFirstJetsHaveOrdinaryFrameApproximations.the_same_original_weak_first_jets_have_their_ordinary_frame_approximation
      S hGeom x u T hm hT
  obtain ⟨B',dB',hB',hdB',hApproxB⟩ :=
    OriginalASDActualWeakFirstJetsHaveOrdinaryFrameApproximations.the_same_original_weak_first_jets_have_their_ordinary_frame_approximation
      S hGeom y u T hm hT

  -- Supply the actual curvature of each approximation witness to the
  -- same-configuration uniqueness theorem, using the same reference curvature.
  let C (Q : ASDAdjoint.CovariantTensor E 1) (dQ : ASDAdjoint.CovariantTensor E 2) : TForm :=
    fun p => by
      letI : NormedAddCommGroup (TangentSpace (𝓡 4) p) :=
        inferInstanceAs (NormedAddCommGroup (Model 4))
      letI : NormedSpace ℝ (TangentSpace (𝓡 4) p) :=
        inferInstanceAs (NormedSpace ℝ (Model 4))
      exact curvatureAt (Q p) (dQ p) (R p)
  have hCurv (Q : ASDAdjoint.CovariantTensor E 1) (dQ : ASDAdjoint.CovariantTensor E 2) :
      ASDClosedGraph.WeakCurvatureIdentity E μ Q dQ R (C Q dQ) := by
    refine Eventually.of_forall (fun p v w s => ?_)
    letI : NormedAddCommGroup (TangentSpace (𝓡 4) p) :=
      inferInstanceAs (NormedAddCommGroup (Model 4))
    letI : NormedSpace ℝ (TangentSpace (𝓡 4) p) :=
      inferInstanceAs (NormedSpace ℝ (Model 4))
    exact curvatureAt_action (Q p) (dQ p) (R p) v w s
  have sameA :=
    OriginalASDWeakCurvatureIsDeterminedByTheSameConfiguration.the_same_original_weak_curvature_is_determined_by_the_completed_configuration
      S hGeom x A' A dA' dA (C A' dA') Fa R R hA' hA hdA' hdA hR hR (hCurv A' dA') hFa
  have sameB :=
    OriginalASDWeakCurvatureIsDeterminedByTheSameConfiguration.the_same_original_weak_curvature_is_determined_by_the_completed_configuration
      S hGeom y B' B dB' dB (C B' dB') Fb R R hB' hB hdB' hdB hR hR (hCurv B' dB') hFb

  intro c i j e q O
  letI := E.bundle.normedFiber
  letI := E.bundle.hermitianFiber
  letI := E.bundle.realNormedFiber
  letI := E.bundle.scalarTower
  letI := E.bundle.totalTopology
  letI := E.bundle.fiberBundle
  letI := E.bundle.complexVectorBundle
  letI := E.bundle.realVectorBundle
  letI := E.bundle.smoothVectorBundle
  letI : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  let L := FrameOperator
  let Δ (k : Fin 4) (f : Model 4 → L) (z : Model 4) :=
    fderiv ℝ f z (EuclideanSpace.basisFun (Fin 4) ℝ k)
  let W := fun x : P =>
    KnotHolonomy.ProofExecution20261113.HermitianLocalUnitaryFrame.localUnitaryFrame E c.val x.val
  let X := chartFrame (n := 4) c
  let read (z : Model 4) (B : E.Fiber (q z) →L[ℂ] E.Fiber (q z)) : L :=
    ((W (q z)).toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ).comp
      ((B.restrictScalars ℝ).comp
        ((W (q z)).symm.toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ))
  let r (i : Fin 4) (z : Model 4) : L :=
    (LinearMap.toContinuousLinearMap
      ((((EuclideanSpace.basisFun (Fin 2) ℂ).toBasis.constr ℂ))
        (fun j => W (q z) (Aref
          (fun y : P => (W y).symm (EuclideanSpace.basisFun (Fin 2) ℂ j))
          (q z) (X z i))))).restrictScalars ℝ
  let a (Q : ASDAdjoint.CovariantTensor E 1) (j : Fin 4) (z : Model 4) :=
    read z (ASDAdjoint.AdjointFiber.toEnd _ (Q (q z) ![X z j]))
  let d (dQ : ASDAdjoint.CovariantTensor E 2) (i j : Fin 4) (z : Model 4) :=
    read z (ASDAdjoint.AdjointFiber.toEnd _ (dQ (q z) ![X z i,X z j]))
  let b Q (i j : Fin 4) (z : Model 4) :=
    ∑ k : Fin 4, CovariantSobolev.christoffel g c z k i j • a Q k z
  let connection Q (j : Fin 4) (z : Model 4) := r j z + a Q j z
  let first Q dQ (i j : Fin 4) (z : Model 4) :=
    Δ i (r j) z + d dQ i j z + b Q i j z - (r i z * a Q j z - a Q j z * r i z)
  let U (z : Model 4) := read z (u.val.1.map (q z)).toContinuousLinearMap
  let D (i : Fin 4) (z : Model 4) :=
    read z (ASDAdjoint.FrobeniusEnd.toEnd _ (T ⟨1,by omega⟩ (q z) ![X z i]))
  let du (i : Fin 4) (z : Model 4) := D i z - (r i z * U z - U z * r i z)
  let row (F : TForm) (i j : Fin 4) (z : Model 4) :=
    read z (ASDAdjoint.AdjointFiber.toEnd _ (F (q z) ![X z i,X z j]))
  let curl Q dQ (i j : Fin 4) (z : Model 4) :=
    first Q dQ i j z - first Q dQ j i z
      + connection Q i z * connection Q j z - connection Q j z * connection Q i z

  have hOpen : IsOpen O :=
    (continuousOn_extChartAt_symm (I := 𝓡 4) c).isOpen_inter_preimage
      (isOpen_extChartAt_target c)
      (((frameSet_open E c).inter
        (trivializationAt ad (ASDAdjoint.Fiber E) c).open_baseSet).inter
        (trivializationAt ASDWeightedGauge.EndModel (ASDWeightedGauge.EndFiber E) c).open_baseSet)

  -- The approximation only asks for convergence on compact subsets of the
  -- common chart. Transport the native a.e. equality onto each such subset.
  have move {p : P → Prop} (hp : ∀ᵐ x ∂μ, p x) :
      ∀ᵐ z ∂(volume : Measure (Model 4)), z ∈ O → p (q z) := by
    apply ae_on_open_from_compacts hOpen
    intro K hK hKO
    exact originalCompactChart_aeFromMetricVolume G g μ hGeom.volume c K hK
      (fun z hz => (hKO hz).1) p hp
  have transferApprox (Q Q' : ASDAdjoint.CovariantTensor E 1)
      (dQ dQ' : ASDAdjoint.CovariantTensor E 2)
      (hSame : ∀ᵐ p ∂μ, Q' p = Q p ∧ dQ' p = dQ p)
      (hApprox : ∀ k, OrdinaryApproximation O (connection Q' k) (fun l => first Q' dQ' l k)) :
      ∀ k, OrdinaryApproximation O (connection Q k) (fun l => first Q dQ l k) := by
    intro k
    refine ordinaryApproximation_congr (hApprox k) ?_ ?_
    · filter_upwards [move hSame] with z hz hzO
      have hQ : Q' (q z) = Q (q z) := (hz hzO).1
      unfold connection a
      rw [hQ]
    · intro l
      filter_upwards [move hSame] with z hz hzO
      obtain ⟨hQ,hdQ⟩ := hz hzO
      have ha (t : Fin 4) : a Q' t z = a Q t z := by
        unfold a
        rw [hQ]
      have hd : d dQ' l k z = d dQ l k z := by
        unfold d
        rw [hdQ]
      have hb : b Q' l k z = b Q l k z := by
        unfold b
        simp only [ha]
      unfold first
      rw [hd,hb,ha]

  obtain ⟨hInterRow,hCurl,hNative⟩ := hRows A B dA dB R Fa Fb hA hB hdA hdB hR hFa hFb c
  have hCartan :=
    OriginalASDOrdinaryWeakCartanRowsGlueOnTheirNativeMeasure.the_same_ordinary_weak_cartan_rows_transform_under_the_fixed_gauge
      O hOpen (connection A) (connection B) U (first A dA) (first B dB) du
      (transferApprox A A' dA dA' (sameA.mono fun _ hz => ⟨hz.1,hz.2.1⟩) (hApproxA c).1)
      (transferApprox B B' dB dB' (sameB.mono fun _ hz => ⟨hz.1,hz.2.1⟩) (hApproxB c).1)
      (hApproxA c).2 hInterRow
  filter_upwards [hCartan i j,hCurl i j,hNative i j] with z hzCartan hzCurl hzNative hzO
  have hcov : curl B dB i j z * U z = U z * curl A dA i j z := hzCartan hzO
  have ha : curl A dA i j z = row Fa i j z := (hzCurl hzO).1
  have hb : curl B dB i j z = row Fb i j z := (hzCurl hzO).2
  have hRowCov : row Fb i j z * U z = U z * row Fa i j z :=
    (congrArg (fun Q : L => Q * U z) hb.symm).trans
      (hcov.trans (congrArg (fun Q : L => U z * Q) ha))
  exact hzNative hzO hRowCov

end KnotHolonomy.ProofExecution20261113.OriginalASDWeakCurvatureTransformsUnderItsActualGauge
