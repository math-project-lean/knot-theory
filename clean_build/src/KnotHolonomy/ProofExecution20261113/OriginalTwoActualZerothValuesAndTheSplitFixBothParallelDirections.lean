import KnotHolonomy.ProofExecution20261113.OriginalTheTwoActualConnectionsDifferByTheirSamePhysicalTensor
import KnotHolonomy.ProofExecution20261113.OriginalTheTwoZerothSlotsAlreadyBoundTheDifferenceOnTheSameWindow
import KnotHolonomy.ProofExecution20261113.OriginalTheWeakStabilizerAndTheCenterReadUseOneActualAxis

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise Matrix MatrixOrder InnerProductSpace
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 16384
set_option synthInstance.maxHeartbeats 900000
set_option maxHeartbeats 45000000
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm
open scoped Bundle
open OriginalTheTwoActualConnectionsDifferByTheirSamePhysicalTensor
open OriginalTheTwoZerothSlotsAlreadyBoundTheDifferenceOnTheSameWindow
open OriginalTheWeakStabilizerAndTheCenterReadUseOneActualAxis

namespace KnotHolonomy.ProofExecution20261113.OriginalTwoActualZerothValuesAndTheSplitFixBothParallelDirections

universe u

private theorem recover_and_subtract
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) :
    let G := S.completion
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    let E := S.bundle
    let ad := ASDAdjoint.AdjointModel
    S.EndWeightConditions (fun _ => True) →
    ∀ aa b : ASDAdjoint.CovariantTensor E 1,
      CovariantSobolev.SmoothTensor ad aa →
      CovariantSobolev.SmoothTensor ad
        (show ASDAdjoint.CovariantTensor E 1 from fun q => (S.weight q)⁻¹ • b q) →
      CovariantSobolev.SmoothTensor ad
        (show ASDAdjoint.CovariantTensor E 1 from fun q => aa q - b q) := by
  intro G
  let P := ASDGeometry.Complement G
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  intro E ad hWeight aa b haa hZ
  let V := ASDAdjoint.Fiber E
  let Tan := TangentSpace (𝓡 4) (M := P)
  let Z : ASDAdjoint.CovariantTensor E 1 := fun q => (S.weight q)⁻¹ • b q
  have hφ : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ S.weight := hWeight.1.1
  have recover (p : P) (v : Fin 1 → Tan p) :
      b p v = S.weight p • Z p v := by
    change b p v = S.weight p • ((S.weight p)⁻¹ • b p v)
    rw [smul_smul, mul_inv_cancel₀ (hWeight.1.2.1 p).1.ne', one_smul]
  have hb : CovariantSobolev.SmoothTensor ad b := by
    intro q index
    let e := trivializationAt ad V q
    let c := extChartAt (𝓡 4) q
    have hlocal : ContDiffOn ℝ ∞ (fun z => S.weight (c.symm z))
        (c.target ∩ c.symm ⁻¹' e.baseSet) :=
      ((hφ.comp_contMDiffOn (contMDiffOn_extChartAt_symm (I := 𝓡 4) q)).contDiffOn).mono
        (fun _ hz => hz.1)
    apply (hlocal.smul (hZ q index)).congr
    intro z hz
    let p := c.symm z
    let v : Fin 1 → Tan p := fun j => chartFrame q z (index j)
    have hp : p ∈ e.baseSet := hz.2
    change (e ⟨p, b p v⟩).2 = S.weight p • (e ⟨p, Z p v⟩).2
    rw [← e.continuousLinearMapAt_apply_of_mem ℝ hp (b p v),
        ← e.continuousLinearMapAt_apply_of_mem ℝ hp (Z p v),
        recover p v, map_smul]
  intro q index
  apply ((haa q index).sub (hb q index)).congr
  intro z hz
  let e := trivializationAt ad V q
  let p := (extChartAt (𝓡 4) q).symm z
  let v : Fin 1 → Tan p := fun j => chartFrame q z (index j)
  have hp : p ∈ e.baseSet := hz.2
  change (e ⟨p, aa p v - b p v⟩).2 = (e ⟨p, aa p v⟩).2 - (e ⟨p, b p v⟩).2
  rw [← e.continuousLinearMapAt_apply_of_mem ℝ hp (aa p v - b p v),
      ← e.continuousLinearMapAt_apply_of_mem ℝ hp (aa p v),
      ← e.continuousLinearMapAt_apply_of_mem ℝ hp (b p v),
      map_sub]

theorem two_actual_zeroth_values_and_the_split_fix_both_parallel_directions :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega), S.GeometryConditions →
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
    let Dref := S.nativeAdjoint
    let Aref := S.reference
    let ad := ASDAdjoint.AdjointModel
    let Tan := TangentSpace (𝓡 4) (M := P)
    (
      let G := S.completion
      let P := ASDGeometry.Complement G
      letI := G.ambientCharts
      letI := G.ambientManifold
      letI := S.adjoint.fiberBundle
      letI := S.adjoint.vectorBundle
      let Z := Model 4
      let T := TangentSpace (𝓡 4) (M := P)
      let F := ASDAdjoint.AdjointModel
      let V := ASDAdjoint.Fiber S.bundle
      let L := Z →L[ℝ] Z
      let M := F →L[ℝ] F
      (∀ a : P,
        @Measurable P M (borel P) (borel M)
          (fun q => ((trivializationAt F V q).continuousLinearMapAt ℝ q).comp
            ((trivializationAt F V a).symmL ℝ q)) ∧
        @Measurable P M (borel P) (borel M)
          (fun q => ((trivializationAt F V a).continuousLinearMapAt ℝ q).comp
            ((trivializationAt F V q).symmL ℝ q)) ∧
        @Measurable P L (borel P) (borel L)
          (fun q => ((trivializationAt Z T q).continuousLinearMapAt ℝ q).comp
            ((trivializationAt Z T a).symmL ℝ q)) ∧
        @Measurable P L (borel P) (borel L)
          (fun q => ((trivializationAt Z T a).continuousLinearMapAt ℝ q).comp
            ((trivializationAt Z T q).symmL ℝ q))) ∧
      (letI := S.endGeometry.fiberBundle
       letI := S.endGeometry.vectorBundle
       let X := ASDWeightedGauge.EndModel
       let Y := ASDWeightedGauge.EndFiber S.bundle
       ∀ a : P, @Measurable P (X →L[ℝ] X) (borel P) (borel (X →L[ℝ] X))
         (fun q => ((trivializationAt X Y q).continuousLinearMapAt ℝ q).comp
           ((trivializationAt X Y a).symmL ℝ q)))) →
    (∀ side : Bool,
      KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement.IsFlat (S.boundary side) ∧
      ∀ p v, ∃ t : ℝ, (S.boundary side).val p v = t • BoundaryModel.generator) →
    S.EndWeightConditions (fun _ => True) →
    ∀ (a : S.Solution) (U : ASDConfiguration.SmoothSU2Connection E)
      (n : ASDSectors.IntegerClass disk)
      (L : ASDSectors.LineSector.{u} disk G (fun p => -n p))
      (e : ASDSectors.SplitBundleIso G L.toFramedLine E),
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
    let par := fun (r : ASDAdjoint.CovariantTensor E 0)
        (B : ASDConfiguration.SmoothSU2Connection E) =>
      let R := fun (s : ASDAdjoint.OriginalSection E) (p : P) =>
        ASDAdjoint.AdjointFiber.toEnd _ (r p 0) (s p)
      ∀ s : ASDAdjoint.OriginalSection E, ASDAdjoint.SmoothOriginalSection E s →
        ASDAdjoint.SmoothOriginalSection E (R s) ∧
        ∀ (q : P) (d : Tan q),
          B.val.val (R s) q d =
            ASDAdjoint.AdjointFiber.toEnd _ (r q 0) (B.val.val s q d)
    ∀ (A : ASDConfiguration.SmoothSU2Connection E) (aa : ASDAdjoint.CovariantTensor E 1),
    A.val.val = ASDAdjoint.addToConnection E Aref.val.val aa →
    let SmoothRep := fun (x : S.Configuration) (t : ASDAdjoint.CovariantTensor E 1) =>
      ASDDomains.PhysicalRealization E S.adjoint S.atlas g μ Aref.val.val Dref
        1 (m-1) (fun _ => 1) x t ∧ CovariantSobolev.SmoothTensor ad t
    ∀ x : S.Configuration, SmoothRep x aa → S.Reducible x →
    0 < omega → omega < 1 / 2 →
    let ready := fun a : ASDAdjoint.CovariantTensor E 1 =>
      let Z : ASDAdjoint.CovariantTensor E 1 := fun q => (S.weight q)⁻¹ • a q
      let row := fun (j : ℕ) (q : P) => CovariantSobolev.weightedJet
        ASDAdjoint.AdjointModel g S.nativeAdjoint.val ASDDomains.coefficientBasis
          (fun _ => 1) Z j q
      CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel Z ∧
        ∃ k : ℕ, 4 ≤ k ∧ ∃ z : ASDDomains.Sobolev E S.adjoint S.atlas g μ Aref.val.val Dref 1 k,
          ⇑(z.val 0) =ᵐ[μ] row 0
    ready aa → ready b →
    let diff : ASDAdjoint.CovariantTensor E 1 := fun q => aa q - b q
    A.val.val = ASDAdjoint.addToConnection E U.val.val diff ∧
    CovariantSobolev.SmoothTensor ad diff ∧
    (∃ C : ℝ, 0 ≤ C ∧ ∀ (q : P) (i : Fin 4),
      ‖diff q ![CovariantSobolev.metricFrame g q i]‖ ≤ C * S.weight q) ∧
    ∃ N J : ASDAdjoint.CovariantTensor E 0,
      (∀ (q : P) (w : E.Fiber q), ASDAdjoint.AdjointFiber.toEnd _ (J q 0) w =
        Complex.I • ((2 : ℂ) • (show E.Fiber q from pr q.val w) - w)) ∧
      CovariantSobolev.SmoothTensor ad N ∧ CovariantSobolev.SmoothTensor ad J ∧
      par N A ∧ par J U ∧
      (∀ q, ‖N q 0‖ = 1 ∧ ‖J q 0‖ = 1) ∧
      (∀ (q : P) (v : E.Fiber q), ASDAdjoint.AdjointFiber.toEnd _ (N q 0)
        (ASDAdjoint.AdjointFiber.toEnd _ (N q 0) v) = -v) ∧
      (∀ (q : P) (v : E.Fiber q), ASDAdjoint.AdjointFiber.toEnd _ (J q 0)
        (ASDAdjoint.AdjointFiber.toEnd _ (J q 0) v) = -v) ∧
      ASDAdjoint.OrbifoldSmoothTensor E S.atlas 0 J ∧
      (∀ (q : P), q.val ∉ originalCompletionCompactBody disk 3 →
        ∀ v : Tan q, Dref.val (fun p => J p 0) q v = 0) ∧
    ∀ s : Completion.Surface disk,
      let C := (S.atlas.charts s).chart
      let x := C.chart.symm (Completion.surfaceMap disk s)
      ∃ f : Model 4 → ℝ, ContinuousAt f x ∧ (f x = 1 ∨ f x = -1) ∧
        ∀ᶠ z in 𝓝 x, ∀ hz : z ∈ ASDAdjoint.OffAxisSource (G := G) ν C,
          let p := ASDAdjoint.coverPoint ν C ⟨z, hz⟩
          f z = ⟪N p 0, J p 0⟫_ℝ := by
  intro K disk ν omega S hG G P μ E g m Dref Aref ad Tan hM hAb hWeight
    a U n L e pr hN hpar b hrep hU par A aa hA SmoothRep x hx hred
    hpos hsmall ready ha hb diff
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
  have hTan := fun p : P => (hM.1 p).2.2.2
  have hAdj := fun p : P => (hM.1 p).1
  have hs : CovariantSobolev.SmoothTensor ad diff :=
    recover_and_subtract S hWeight aa b hx.2 hb.1
  obtain ⟨hdiff, _, J, hJ, hJs, hOrb, hJu, hEnd, _, hJU, hJ2, _⟩ :=
    the_two_actual_connections_differ_by_their_same_physical_tensor
      S hG hTan hAdj hAb hWeight a U n L e hN hpar b hrep hU A aa hA
  obtain ⟨⟨C, hC, hbound, _, _⟩, hcenter⟩ :=
    the_two_zeroth_slots_already_bound_the_difference_on_the_same_window
      S hG hAdj hTan hWeight aa b ha hb
  have hlocal : ∀ s : Completion.Surface disk,
      let chart := (S.atlas.charts s).chart
      let y := chart.chart.symm (Completion.surfaceMap disk s)
      ∃ R : ℝ, 0 ≤ R ∧ ∀ᶠ z in 𝓝 y,
        ∀ hz : z ∈ ASDAdjoint.OffAxisSource (G := G) ν chart, ∀ v : Model 4,
          ‖aa (ASDAdjoint.coverPoint ν chart ⟨z, hz⟩)
            ![ASDAdjoint.coverTangent ν chart ⟨z, hz⟩ v]‖ ≤ R * ‖v‖ := by
    intro s chart y
    obtain ⟨R, hR, hwin⟩ := hcenter s y
    refine ⟨R, hR, ?_⟩
    filter_upwards [hwin] with z hz
    exact fun h v => (hz h v).1
  obtain ⟨N, hNs, hNA, _, hNu, hsign⟩ :=
    the_weak_stabilizer_and_the_center_read_use_one_actual_axis
      S hG hTan hM.2 A x aa hx hA hpos hsmall hlocal hred
  exact ⟨hdiff, hs, ⟨C, hC, hbound⟩, N, J, hJ, hNs, hJs, hNA, hJU,
    fun q => ⟨(hNu q).1, hJu q⟩, fun q => (hNu q).2, hJ2,
    hOrb, hEnd, hsign J hJu hOrb⟩

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega), S.GeometryConditions →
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
    let Dref := S.nativeAdjoint
    let Aref := S.reference
    let ad := ASDAdjoint.AdjointModel
    let Tan := TangentSpace (𝓡 4) (M := P)
    (
      let G := S.completion
      let P := ASDGeometry.Complement G
      letI := G.ambientCharts
      letI := G.ambientManifold
      letI := S.adjoint.fiberBundle
      letI := S.adjoint.vectorBundle
      let Z := Model 4
      let T := TangentSpace (𝓡 4) (M := P)
      let F := ASDAdjoint.AdjointModel
      let V := ASDAdjoint.Fiber S.bundle
      let L := Z →L[ℝ] Z
      let M := F →L[ℝ] F
      (∀ a : P,
        @Measurable P M (borel P) (borel M)
          (fun q => ((trivializationAt F V q).continuousLinearMapAt ℝ q).comp
            ((trivializationAt F V a).symmL ℝ q)) ∧
        @Measurable P M (borel P) (borel M)
          (fun q => ((trivializationAt F V a).continuousLinearMapAt ℝ q).comp
            ((trivializationAt F V q).symmL ℝ q)) ∧
        @Measurable P L (borel P) (borel L)
          (fun q => ((trivializationAt Z T q).continuousLinearMapAt ℝ q).comp
            ((trivializationAt Z T a).symmL ℝ q)) ∧
        @Measurable P L (borel P) (borel L)
          (fun q => ((trivializationAt Z T a).continuousLinearMapAt ℝ q).comp
            ((trivializationAt Z T q).symmL ℝ q))) ∧
      (letI := S.endGeometry.fiberBundle
       letI := S.endGeometry.vectorBundle
       let X := ASDWeightedGauge.EndModel
       let Y := ASDWeightedGauge.EndFiber S.bundle
       ∀ a : P, @Measurable P (X →L[ℝ] X) (borel P) (borel (X →L[ℝ] X))
         (fun q => ((trivializationAt X Y q).continuousLinearMapAt ℝ q).comp
           ((trivializationAt X Y a).symmL ℝ q)))) →
    (∀ side : Bool,
      KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement.IsFlat (S.boundary side) ∧
      ∀ p v, ∃ t : ℝ, (S.boundary side).val p v = t • BoundaryModel.generator) →
    S.EndWeightConditions (fun _ => True) →
    ∀ (a : S.Solution) (U : ASDConfiguration.SmoothSU2Connection E)
      (n : ASDSectors.IntegerClass disk)
      (L : ASDSectors.LineSector.{u} disk G (fun p => -n p))
      (e : ASDSectors.SplitBundleIso G L.toFramedLine E),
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
    let par := fun (r : ASDAdjoint.CovariantTensor E 0)
        (B : ASDConfiguration.SmoothSU2Connection E) =>
      let R := fun (s : ASDAdjoint.OriginalSection E) (p : P) =>
        ASDAdjoint.AdjointFiber.toEnd _ (r p 0) (s p)
      ∀ s : ASDAdjoint.OriginalSection E, ASDAdjoint.SmoothOriginalSection E s →
        ASDAdjoint.SmoothOriginalSection E (R s) ∧
        ∀ (q : P) (d : Tan q),
          B.val.val (R s) q d =
            ASDAdjoint.AdjointFiber.toEnd _ (r q 0) (B.val.val s q d)
    ∀ (A : ASDConfiguration.SmoothSU2Connection E) (aa : ASDAdjoint.CovariantTensor E 1),
    A.val.val = ASDAdjoint.addToConnection E Aref.val.val aa →
    let SmoothRep := fun (x : S.Configuration) (t : ASDAdjoint.CovariantTensor E 1) =>
      ASDDomains.PhysicalRealization E S.adjoint S.atlas g μ Aref.val.val Dref
        1 (m-1) (fun _ => 1) x t ∧ CovariantSobolev.SmoothTensor ad t
    ∀ x : S.Configuration, SmoothRep x aa → S.Reducible x →
    0 < omega → omega < 1 / 2 →
    let ready := fun a : ASDAdjoint.CovariantTensor E 1 =>
      let Z : ASDAdjoint.CovariantTensor E 1 := fun q => (S.weight q)⁻¹ • a q
      let row := fun (j : ℕ) (q : P) => CovariantSobolev.weightedJet
        ASDAdjoint.AdjointModel g S.nativeAdjoint.val ASDDomains.coefficientBasis
          (fun _ => 1) Z j q
      CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel Z ∧
        ∃ k : ℕ, 4 ≤ k ∧ ∃ z : ASDDomains.Sobolev E S.adjoint S.atlas g μ Aref.val.val Dref 1 k,
          ⇑(z.val 0) =ᵐ[μ] row 0
    ready aa → ready b →
    let diff : ASDAdjoint.CovariantTensor E 1 := fun q => aa q - b q
    A.val.val = ASDAdjoint.addToConnection E U.val.val diff ∧
    CovariantSobolev.SmoothTensor ad diff ∧
    (∃ C : ℝ, 0 ≤ C ∧ ∀ (q : P) (i : Fin 4),
      ‖diff q ![CovariantSobolev.metricFrame g q i]‖ ≤ C * S.weight q) ∧
    ∃ N J : ASDAdjoint.CovariantTensor E 0,
      (∀ (q : P) (w : E.Fiber q), ASDAdjoint.AdjointFiber.toEnd _ (J q 0) w =
        Complex.I • ((2 : ℂ) • (show E.Fiber q from pr q.val w) - w)) ∧
      CovariantSobolev.SmoothTensor ad N ∧ CovariantSobolev.SmoothTensor ad J ∧
      par N A ∧ par J U ∧
      (∀ q, ‖N q 0‖ = 1 ∧ ‖J q 0‖ = 1) ∧
      (∀ (q : P) (v : E.Fiber q), ASDAdjoint.AdjointFiber.toEnd _ (N q 0)
        (ASDAdjoint.AdjointFiber.toEnd _ (N q 0) v) = -v) ∧
      (∀ (q : P) (v : E.Fiber q), ASDAdjoint.AdjointFiber.toEnd _ (J q 0)
        (ASDAdjoint.AdjointFiber.toEnd _ (J q 0) v) = -v) ∧
      ASDAdjoint.OrbifoldSmoothTensor E S.atlas 0 J ∧
      (∀ (q : P), q.val ∉ originalCompletionCompactBody disk 3 →
        ∀ v : Tan q, Dref.val (fun p => J p 0) q v = 0) ∧
    ∀ s : Completion.Surface disk,
      let C := (S.atlas.charts s).chart
      let x := C.chart.symm (Completion.surfaceMap disk s)
      ∃ f : Model 4 → ℝ, ContinuousAt f x ∧ (f x = 1 ∨ f x = -1) ∧
        ∀ᶠ z in 𝓝 x, ∀ hz : z ∈ ASDAdjoint.OffAxisSource (G := G) ν C,
          let p := ASDAdjoint.coverPoint ν C ⟨z, hz⟩
          f z = ⟪N p 0, J p 0⟫_ℝ := two_actual_zeroth_values_and_the_split_fix_both_parallel_directions.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTwoActualZerothValuesAndTheSplitFixBothParallelDirections
