import KnotHolonomy.ProofExecution20261113.OriginalCompletedCartanTraceIsWeaklyClosedInEveryRegularChart
import KnotHolonomy.ProofExecution20261113.OriginalASDZeroJetHasItsExactPhysicalRepresentative

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise Matrix MatrixOrder InnerProductSpace
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 16384
set_option synthInstance.maxHeartbeats 900000
set_option maxHeartbeats 160000000
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.Dots.Development.GaugeGeometry CovariantSobolev InnerProductSpace
open OriginalASDNativeAdjointConnectionPreservesItsActualInnerProduct OriginalASDCompactChartDivergenceHasItsActualMetricVolumeCancellation
open PhysicalTangentMetric.PhysicalTangent
open OriginalCompletedCartanTraceIsWeaklyClosedInEveryRegularChart
open OriginalASDZeroJetHasItsExactPhysicalRepresentative

namespace KnotHolonomy.ProofExecution20261113.OriginalTheChosenUnitRepresentativeSuppliesAllSixClosedChartRows

universe u

private theorem choose_with_prescribed_value.{v} {X : Type u} {T : Type v} (R : X → T → Prop)
    (hex : ∀ y, ∃ t, R y t) (x : X) (D : T) (hD : R x D) :
    ∃ f : X → T, (∀ y, R y (f y)) ∧ f x = D := by
  classical
  obtain ⟨f, hf⟩ := Classical.axiomOfChoice hex
  refine ⟨fun y => if y = x then D else f y, ?_, ite_eq_left rfl⟩
  intro y
  change R y (if y = x then D else f y)
  by_cases h : y = x
  · subst y
    rw [ite_eq_left rfl]
    exact hD
  · rw [ite_eq_right h]
    exact hf y

theorem the_chosen_unit_representative_supplies_all_six_closed_chart_rows :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega), 0 < ν → S.GeometryConditions →
    let G := S.completion
    let P := ASDGeometry.Complement G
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
    let μ : Measure P := S.measure
    let E := S.bundle
    let g := S.metricData.metric
    let m := S.order
    let φ := S.weight
    let Dref := S.nativeAdjoint
    let Aref := S.reference
    let ad := ASDAdjoint.AdjointModel
    let Adj := ASDAdjoint.Fiber E
    let Tan := TangentSpace (𝓡 4) (M := P)
    let TanMap := Model 4 →L[ℝ] Model 4
    let fixedTan := fun a q : P =>
      ((trivializationAt (Model 4) Tan a).continuousLinearMapAt ℝ q).comp
        ((trivializationAt (Model 4) Tan q).symmL ℝ q)
    (∀ a : P, @Measurable P TanMap (borel P) (borel TanMap) (fixedTan a)) →
    let AdjMap := ad →L[ℝ] ad
    (∀ a : P, @Measurable P AdjMap (borel P) (borel AdjMap)
      (fun q => ((trivializationAt ad Adj q).continuousLinearMapAt ℝ q).comp
        ((trivializationAt ad Adj a).symmL ℝ q))) →
    (let H := S.endGeometry
     letI := H.fiberBundle
     letI := H.vectorBundle
     let F := ASDWeightedGauge.EndModel
     let V := ASDWeightedGauge.EndFiber E
     ∀ a : P, @Measurable P (F →L[ℝ] F) (borel P) (borel (F →L[ℝ] F))
       (fun q => ((trivializationAt F V q).continuousLinearMapAt ℝ q).comp
         ((trivializationAt F V a).symmL ℝ q))) →
    (∀ side : Bool,
      KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement.IsFlat (S.boundary side) ∧
      ∀ p v, ∃ t : ℝ, (S.boundary side).val p v = t • BoundaryModel.generator) →
    S.EndWeightConditions (fun _ => True) →
    ∀ (a : S.Solution) (U : ASDConfiguration.SmoothSU2Connection E)
      (n : ASDSectors.IntegerClass disk)
      (Line : ASDSectors.LineSector.{u} disk G (fun p => -n p))
      (e : ASDSectors.SplitBundleIso G Line.toFramedLine E),
    let pr := fun (q : Completion.Ambient disk) (w : E.AmbientFiber q) =>
      e.val q (((e.val q).symm w).1, 0)
    (∀ q : S.normalReduction.neighborhood, ∀ w : E.AmbientFiber q.val,
      pr q.val w = S.normalReduction.projection q w) →
    (∀ s : ASDConfiguration.Section E, ASDConfiguration.SmoothSection E s →
      ∀ (q : P) (v : Tan q),
        U.val.val (fun p => pr p.val (s p)) q v = pr q.val (U.val.val s q v)) →
    ∀ b : ASDAdjoint.CovariantTensor E 1,
    ASDLinearization.RepresentsBackground E S.adjoint S.atlas g μ Aref Dref m a.val b →
    U.val.val = ASDAdjoint.addToConnection E Aref.val.val b →
    ∀ J : ASDAdjoint.CovariantTensor E 0,
    (∀ (q : P) (w : E.Fiber q), ASDAdjoint.AdjointFiber.toEnd _ (J q 0) w =
        Complex.I • ((2 : ℂ) • (show E.Fiber q from pr q.val w) - w)) →
    ∀ Ah : Submodule ℝ (ASDLinearization.SourceSpace μ m),
    ∀ hX : (Ah : Set _) = ASDLinearization.SourceSet E S.adjoint S.atlas g μ Aref Dref m,
    let encAh : Ah ≃ₜ ASDDomains.Sobolev E S.adjoint S.atlas g μ Aref.val.val Dref 1 m :=
      Homeomorph.setCongr hX
    let PhysOne := fun (x : Ah) (T : ASDAdjoint.CovariantTensor E 1) =>
      ASDDomains.PhysicalRealization E S.adjoint S.atlas g μ Aref.val.val Dref 1 m
        (fun _ => 1) (encAh x) T
    ∀ incl : Ah → S.Configuration,
    (∀ x T, PhysOne x T → ASDLinearization.RepresentsBackground E S.adjoint S.atlas g μ
      Aref Dref m (incl x) (fun q => b q + φ q • T q)) →
    ∀ (Y : Submodule ℝ (ASDLinearization.TargetSpace μ m)) (L₀ : Ah →L[ℝ] Y),
    ASDLinearization.Realizes E S.adjoint S.atlas g μ Aref Dref m φ b Ah Y L₀ →
    let Comm := fun (T : ASDAdjoint.CovariantTensor E 1) (q : P) =>
      ∀ (v : Tan q) (s : E.Fiber q),
        ASDAdjoint.AdjointFiber.toEnd _ (J q 0) (ASDAdjoint.AdjointFiber.toEnd _ (T q ![v]) s) =
        ASDAdjoint.AdjointFiber.toEnd _ (T q ![v]) (ASDAdjoint.AdjointFiber.toEnd _ (J q 0) s)
    ∀ x : Ah, L₀ x = 0 → ∀ D, PhysOne x D → (∀ᵐ q ∂μ, Comm D q) →
    ∀ a₀ : P,
    let c := extChartAt (𝓡 4) a₀
    let α := fun (i : Fin 4) (z : Model 4) =>
      φ (c.symm z) * ⟪D (c.symm z) ![KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.chartFrame a₀ z i],
        J (c.symm z) 0⟫_ℝ
    let e₀ := EuclideanSpace.basisFun (Fin 4) ℝ
    (∀ K₀ : Set (Model 4), IsCompact K₀ → K₀ ⊆ c.target →
      ∀ i, MemLp (α i) 2 (volume.restrict K₀)) ∧
    ∀ ψ : Model 4 → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ c.target →
      ∀ i j : Fin 4, Integrable (fun z => α j z * fderiv ℝ ψ z (e₀ i)) ∧
        (∫ z, α j z * fderiv ℝ ψ z (e₀ i)) = (∫ z, α i z * fderiv ℝ ψ z (e₀ j)) := by
  classical
  intro K disk ν omega S hν hGeom G P μ E g m φ Dref Aref ad Adj Tan TanMap
    fixedTan hTan AdjMap hAdj hEnd hAb hWeight a U n Line e pr hN hpar b hrep hA
    J hAct Ah hX encAh PhysOne incl hIncl Y L₀ hr Comm x hx D hD hComm a₀ c α e₀
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  let _ : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
  let _ : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
  let _ : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
  let _ : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
  let _ : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
  let _ : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
  let _ : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  let _ : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  let _ : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  let _ : MeasurableSpace P := borel P
  have hex : ∀ y : Ah, ∃ T, PhysOne y T := by
    intro y
    obtain ⟨T, _, hT⟩ :=
      (the_original_asd_zero_jet_has_its_exact_physical_representative S).1
        m (fun _ => 1) (encAh y)
    exact ⟨T, hT⟩
  obtain ⟨F, hF, hFx⟩ := choose_with_prescribed_value PhysOne hex x D hD
  let readAh : Ah → ASDAdjoint.CovariantTensor E 1 := fun y q => φ q • F y q
  have hSelected : readAh x = fun q => φ q • D q := by
    unfold readAh
    rw [hFx]
  have hEnc (y : Ah) : (encAh y).val = y.val := rfl
  have hBack (y : Ah) :
      ASDLinearization.RepresentsBackground E S.adjoint S.atlas g μ Aref Dref m
        (incl y) (b + readAh y) :=
    hIncl y (F y) (hF y)
  let basis := ASDDomains.coefficientBasis
  have hread (T : ASDAdjoint.CovariantTensor E 1) (q : P) :
      CovariantWeakSobolev.weightedTensor ad g basis (fun _ => 1) T q =
        CFCMetricReadout.originalTensorReadout (V := Adj) (p := 1) ad g q basis (T q) := by
    apply PiLp.ext
    intro i
    simp only [CovariantWeakSobolev.weightedTensor,
      CFCMetricReadout.originalTensorReadout_full_value, one_mul]
    rfl
  have hScale (y : Ah) (q : P) :
      CovariantWeakSobolev.weightedTensor ad g basis (fun _ => 1) (readAh y) q =
        φ q • CovariantWeakSobolev.weightedTensor ad g basis (fun _ => 1) (F y) q := by
    rw [hread, hread]
    exact (CFCMetricReadout.originalTensorReadout (V := Adj) (p := 1) ad g q basis).map_smul
      (φ q) (F y q)
  have hReal (y : Ah) :
      ASDDomains.PhysicalRealization E S.adjoint S.atlas g μ Aref.val.val Dref 1 m
        φ (encAh y) (readAh y) := by
    let jet := ASDDomains.zeroJet E S.adjoint S.atlas g μ Aref.val.val Dref 1 m (encAh y)
    have hy :
        (fun q => CovariantWeakSobolev.weightedTensor ad g basis (fun _ => 1) (F y) q)
          =ᵐ[μ] fun q => (1 : ℝ) • jet q := hF y
    change (fun q => CovariantWeakSobolev.weightedTensor ad g basis (fun _ => 1) (readAh y) q)
      =ᵐ[μ] fun q => φ q • jet q
    filter_upwards [hy] with q hq
    change CovariantWeakSobolev.weightedTensor ad g basis (fun _ => 1) (F y) q =
      (1 : ℝ) • jet q at hq
    exact (hScale y q).trans (congrArg (fun w => φ q • w) (hq.trans (one_smul ℝ _)))
  have hReadComm : ∀ᵐ q ∂μ, Comm (readAh x) q := by
    rw [hSelected]
    filter_upwards [hComm] with q hq
    change Comm D q at hq
    intro v s
    let A := ASDAdjoint.AdjointFiber.realEndInclusion (E.Fiber q)
    let B := A (J q 0)
    let t := D q ![v]
    change B (A (φ q • t) s) = A (φ q • t) (B s)
    rw [A.map_smul]
    change B (φ q • A t s) = φ q • A t (B s)
    rw [B.map_smul]
    exact congrArg (fun w : E.Fiber q => φ q • w) (hq v s)
  have rows :=
    the_same_actual_physical_axis_is_locally_square_integrable_and_weakly_closed
      S hν hGeom hTan hAdj hEnd hAb hWeight a U n Line e hN hpar b hrep hA J hAct
      Ah hX encAh readAh incl hEnc hReal hBack Y L₀ hr x hx hReadComm a₀
  let raw := fun (i : Fin 4) (z : Model 4) =>
    inner ℝ (J (c.symm z) 0)
      (readAh x (c.symm z) ![KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.chartFrame a₀ z i])
  have hraw : raw = α := by
    funext i z
    unfold raw α
    rw [hSelected]
    rw [real_inner_comm]
    exact real_inner_smul_left _ _ _
  rw [← hraw]
  exact rows

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega), 0 < ν → S.GeometryConditions →
    let G := S.completion
    let P := ASDGeometry.Complement G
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
    let μ : Measure P := S.measure
    let E := S.bundle
    let g := S.metricData.metric
    let m := S.order
    let φ := S.weight
    let Dref := S.nativeAdjoint
    let Aref := S.reference
    let ad := ASDAdjoint.AdjointModel
    let Adj := ASDAdjoint.Fiber E
    let Tan := TangentSpace (𝓡 4) (M := P)
    let TanMap := Model 4 →L[ℝ] Model 4
    let fixedTan := fun a q : P =>
      ((trivializationAt (Model 4) Tan a).continuousLinearMapAt ℝ q).comp
        ((trivializationAt (Model 4) Tan q).symmL ℝ q)
    (∀ a : P, @Measurable P TanMap (borel P) (borel TanMap) (fixedTan a)) →
    let AdjMap := ad →L[ℝ] ad
    (∀ a : P, @Measurable P AdjMap (borel P) (borel AdjMap)
      (fun q => ((trivializationAt ad Adj q).continuousLinearMapAt ℝ q).comp
        ((trivializationAt ad Adj a).symmL ℝ q))) →
    (let H := S.endGeometry
     letI := H.fiberBundle
     letI := H.vectorBundle
     let F := ASDWeightedGauge.EndModel
     let V := ASDWeightedGauge.EndFiber E
     ∀ a : P, @Measurable P (F →L[ℝ] F) (borel P) (borel (F →L[ℝ] F))
       (fun q => ((trivializationAt F V q).continuousLinearMapAt ℝ q).comp
         ((trivializationAt F V a).symmL ℝ q))) →
    (∀ side : Bool,
      KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement.IsFlat (S.boundary side) ∧
      ∀ p v, ∃ t : ℝ, (S.boundary side).val p v = t • BoundaryModel.generator) →
    S.EndWeightConditions (fun _ => True) →
    ∀ (a : S.Solution) (U : ASDConfiguration.SmoothSU2Connection E)
      (n : ASDSectors.IntegerClass disk)
      (Line : ASDSectors.LineSector.{u} disk G (fun p => -n p))
      (e : ASDSectors.SplitBundleIso G Line.toFramedLine E),
    let pr := fun (q : Completion.Ambient disk) (w : E.AmbientFiber q) =>
      e.val q (((e.val q).symm w).1, 0)
    (∀ q : S.normalReduction.neighborhood, ∀ w : E.AmbientFiber q.val,
      pr q.val w = S.normalReduction.projection q w) →
    (∀ s : ASDConfiguration.Section E, ASDConfiguration.SmoothSection E s →
      ∀ (q : P) (v : Tan q),
        U.val.val (fun p => pr p.val (s p)) q v = pr q.val (U.val.val s q v)) →
    ∀ b : ASDAdjoint.CovariantTensor E 1,
    ASDLinearization.RepresentsBackground E S.adjoint S.atlas g μ Aref Dref m a.val b →
    U.val.val = ASDAdjoint.addToConnection E Aref.val.val b →
    ∀ J : ASDAdjoint.CovariantTensor E 0,
    (∀ (q : P) (w : E.Fiber q), ASDAdjoint.AdjointFiber.toEnd _ (J q 0) w =
        Complex.I • ((2 : ℂ) • (show E.Fiber q from pr q.val w) - w)) →
    ∀ Ah : Submodule ℝ (ASDLinearization.SourceSpace μ m),
    ∀ hX : (Ah : Set _) = ASDLinearization.SourceSet E S.adjoint S.atlas g μ Aref Dref m,
    let encAh : Ah ≃ₜ ASDDomains.Sobolev E S.adjoint S.atlas g μ Aref.val.val Dref 1 m :=
      Homeomorph.setCongr hX
    let PhysOne := fun (x : Ah) (T : ASDAdjoint.CovariantTensor E 1) =>
      ASDDomains.PhysicalRealization E S.adjoint S.atlas g μ Aref.val.val Dref 1 m
        (fun _ => 1) (encAh x) T
    ∀ incl : Ah → S.Configuration,
    (∀ x T, PhysOne x T → ASDLinearization.RepresentsBackground E S.adjoint S.atlas g μ
      Aref Dref m (incl x) (fun q => b q + φ q • T q)) →
    ∀ (Y : Submodule ℝ (ASDLinearization.TargetSpace μ m)) (L₀ : Ah →L[ℝ] Y),
    ASDLinearization.Realizes E S.adjoint S.atlas g μ Aref Dref m φ b Ah Y L₀ →
    let Comm := fun (T : ASDAdjoint.CovariantTensor E 1) (q : P) =>
      ∀ (v : Tan q) (s : E.Fiber q),
        ASDAdjoint.AdjointFiber.toEnd _ (J q 0) (ASDAdjoint.AdjointFiber.toEnd _ (T q ![v]) s) =
        ASDAdjoint.AdjointFiber.toEnd _ (T q ![v]) (ASDAdjoint.AdjointFiber.toEnd _ (J q 0) s)
    ∀ x : Ah, L₀ x = 0 → ∀ D, PhysOne x D → (∀ᵐ q ∂μ, Comm D q) →
    ∀ a₀ : P,
    let c := extChartAt (𝓡 4) a₀
    let α := fun (i : Fin 4) (z : Model 4) =>
      φ (c.symm z) * ⟪D (c.symm z) ![KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.chartFrame a₀ z i],
        J (c.symm z) 0⟫_ℝ
    let e₀ := EuclideanSpace.basisFun (Fin 4) ℝ
    (∀ K₀ : Set (Model 4), IsCompact K₀ → K₀ ⊆ c.target →
      ∀ i, MemLp (α i) 2 (volume.restrict K₀)) ∧
    ∀ ψ : Model 4 → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ c.target →
      ∀ i j : Fin 4, Integrable (fun z => α j z * fderiv ℝ ψ z (e₀ i)) ∧
        (∫ z, α j z * fderiv ℝ ψ z (e₀ i)) = (∫ z, α i z * fderiv ℝ ψ z (e₀ j)) := the_chosen_unit_representative_supplies_all_six_closed_chart_rows.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheChosenUnitRepresentativeSuppliesAllSixClosedChartRows
