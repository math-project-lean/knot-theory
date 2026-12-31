import KnotHolonomy.ProofExecution20261113.OriginalTheSameActualSplitCircleGivesTheQuarterTurnOnEveryPhysicalHighRead
import KnotHolonomy.ProofExecution20261113.OriginalAllHigherNativeJetsHaveTheSameActualPhysicalRepresentative

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise Matrix MatrixOrder InnerProductSpace
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 16384
set_option synthInstance.maxHeartbeats 900000
set_option maxHeartbeats 23000000
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm
open scoped Bundle
open OriginalASDPhysicalSmallGaugeAndCoulombSlice
open OriginalASDRegularSourcePRO002RealizationNativeSubmodules
open OriginalAllHigherNativeJetsHaveTheSameActualPhysicalRepresentative

namespace KnotHolonomy.ProofExecution20261113.OriginalTheSameUnweightedPlacementReceivesTheEntireSplitCircleAndItsRotation

universe u

theorem the_same_unweighted_placement_receives_the_entire_split_circle_and_its_rotation :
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
    let inter := ASDWeightedGauge.Intertwines E S.endGeometry S.atlas g μ m S.adjoint Aref Dref S.nativeEnd (fun _ => 1)
    let central := ASDWeightedGauge.IsCentral E S.endGeometry S.atlas g μ m Aref S.nativeEnd
    ∀ J : ASDAdjoint.CovariantTensor E 0,
    (∀ (q : P) (w : E.Fiber q), ASDAdjoint.AdjointFiber.toEnd _ (J q 0) w =
        Complex.I • ((2 : ℂ) • (show E.Fiber q from pr q.val w) - w)) →
    ∀ Ah : Submodule ℝ (ASDLinearization.SourceSpace μ m),
    (Ah : Set _) = ASDLinearization.SourceSet E S.adjoint S.atlas g μ Aref Dref m →
    ∀ (encAh : Ah ≃ₜ ASDDomains.Sobolev E S.adjoint S.atlas g μ Aref.val.val Dref 1 m),
    (∀ x, (encAh x).val = x.val) →
    let PhysOne := fun (x : Ah) (D : ASDAdjoint.CovariantTensor E 1) =>
      ASDDomains.PhysicalRealization E S.adjoint S.atlas g μ Aref.val.val Dref 1 m
        (fun _ => 1) (encAh x) D
    ∀ incl : Ah → S.Configuration,
    (∀ x T, PhysOne x T → ASDLinearization.RepresentsBackground E S.adjoint S.atlas g μ
      Aref Dref m (incl x) (fun q => b q + φ q • T q)) →
    ∀ (_q₀ : P), 4 ≤ m →
    ∃ (δ : ℂ → S.Gauge) (ρ : ℂ → Ah →L[ℝ] Ah),
      Continuous (fun p : Circle × Ah => ρ p.1 p.2) ∧
      (∀ w v : Circle, ∀ x, ρ (w * v : Circle) x = ρ w (ρ v x)) ∧
      (∀ w : ℂ, ‖w‖ = 1 →
      (∀ (q : P) (s : E.Fiber q), (δ w).val.1.map q s =
        w.re • s + w.im • ASDAdjoint.AdjointFiber.toEnd _ (J q 0) s) ∧
      inter (δ w) a.val a.val ∧
      (central (δ w) ↔ w = 1 ∨ w = -1) ∧
      (∀ x, inter (δ w) (incl x) (incl (ρ w x)))) ∧
      let w₀ : ℂ := ⟨(Real.sqrt 2)⁻¹, (Real.sqrt 2)⁻¹⟩
      ‖w₀‖ = 1 ∧
      let R₁ := ρ w₀
      (∀ x, S.Equivalent (incl x) (incl (R₁ x))) ∧
      (∀ (x : Ah) (D D' : ASDAdjoint.CovariantTensor E 1), PhysOne x D → PhysOne (R₁ x) D' →
        ∀ᵐ q ∂μ, ∀ v : Tan q,
          let op := ASDAdjoint.AdjointFiber.toEnd (S.bundle.Fiber q)
          let x := D q ![v]
          let z := D' q ![v]
          ∀ t : S.bundle.Fiber q, (2 : ℂ) • op z t =
            (op x t - op x (op (J q 0) t)) +
              (op (J q 0) (op x t) - op (J q 0) (op x (op (J q 0) t)))) ∧
      ∃ readAh : Ah → ASDAdjoint.CovariantTensor E 1,
        (∀ x, ASDDomains.PhysicalRealization E S.adjoint S.atlas g μ Aref.val.val Dref
          1 m φ (encAh x) (readAh x)) ∧
        ∀ w : ℂ, ‖w‖ = 1 → ∀ x, ∀ᵐ q ∂μ, ∀ (v : Tan q) (s : E.Fiber q),
          ASDAdjoint.AdjointFiber.toEnd _ (readAh (ρ w x) q ![v]) s =
            (δ w).val.1.map q
              (ASDAdjoint.AdjointFiber.toEnd _ (readAh x q ![v]) (((δ w).val.1.map q).symm s)) := by
  classical
  intro K disk ν omega S hGeom G P μ E g m φ Dref Aref ad Adj Tan TanMap
    fixedTan hTan AdjMap hAdj hEnd hAb hWeight a U n L e pr hN hpar b hrep hA
    inter central J hAct Ah hX encAh hEnc PhysOne incl hPlace q₀ hm
  let _ := G.ambientT2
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
  let basis := ASDDomains.coefficientBasis
  have hExists (x : Ah) : ∃ D, PhysOne x D := by
    let y : originalNativeSobolevSubmodule S 1 m := ⟨(encAh x).val, (encAh x).property⟩
    obtain ⟨D, _, _, _, hPhys⟩ :=
      all_higher_native_jets_have_the_same_actual_physical_representative
        S hGeom hAdj hTan q₀ m hm y
    exact ⟨D, hPhys m (encAh x) rfl⟩
  choose D hD using hExists
  let readAh : Ah → ASDAdjoint.CovariantTensor E 1 := fun x q => φ q • D x q
  have hread (T : ASDAdjoint.CovariantTensor E 1) (q : P) :
      CovariantWeakSobolev.weightedTensor ad g basis (fun _ => 1) T q =
        CFCMetricReadout.originalTensorReadout (V := Adj) (p := 1) ad g q basis (T q) := by
    apply PiLp.ext
    intro i
    simp only [CovariantWeakSobolev.weightedTensor,
      CFCMetricReadout.originalTensorReadout_full_value, one_mul]
    rfl
  have hReal (x : Ah) :
      ASDDomains.PhysicalRealization E S.adjoint S.atlas g μ Aref.val.val Dref
        1 m φ (encAh x) (readAh x) := by
    filter_upwards [hD x] with q hd
    change CovariantWeakSobolev.weightedTensor ad g basis (fun _ => 1) (D x) q =
      (1 : ℝ) • (encAh x).val.ofLp 0 q at hd
    change CovariantWeakSobolev.weightedTensor ad g basis (fun _ => 1) (readAh x) q =
      φ q • (encAh x).val.ofLp 0 q
    rw [hread, one_smul] at hd
    rw [hread]
    change CFCMetricReadout.originalTensorReadout (V := Adj) (p := 1) ad g q basis
      (φ q • D x q) = φ q • (encAh x).val.ofLp 0 q
    rw [map_smul, hd]
  have hIncl (x : Ah) :
      ASDLinearization.RepresentsBackground E S.adjoint S.atlas g μ Aref Dref m
        (incl x) (b + readAh x) := hPlace x (D x) (hD x)
  obtain ⟨δ, ρ, hcont, hprod, hδ, hrot⟩ :=
    @OriginalTheSameActualSplitCircleGivesTheQuarterTurnOnEveryPhysicalHighRead.the_same_actual_split_circle_gives_the_quarter_turn_on_every_physical_high_read
      K disk ν omega S hGeom hTan hAdj hEnd hAb hWeight a U n L e hN hpar b hrep hA
      J hAct Ah hX encAh readAh incl hEnc hReal hIncl
  refine ⟨δ, ρ, hcont, hprod, ?_, ?_⟩
  · intro w hw
    obtain ⟨hphase, hfix, hcenter, haction, _⟩ := hδ w hw
    exact ⟨hphase, hfix, hcenter, haction⟩
  · obtain ⟨hw, hequiv, hturn⟩ := hrot
    exact ⟨hw, hequiv, hturn, readAh, hReal, fun w hw' => (hδ w hw').2.2.2.2⟩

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
    let inter := ASDWeightedGauge.Intertwines E S.endGeometry S.atlas g μ m S.adjoint Aref Dref S.nativeEnd (fun _ => 1)
    let central := ASDWeightedGauge.IsCentral E S.endGeometry S.atlas g μ m Aref S.nativeEnd
    ∀ J : ASDAdjoint.CovariantTensor E 0,
    (∀ (q : P) (w : E.Fiber q), ASDAdjoint.AdjointFiber.toEnd _ (J q 0) w =
        Complex.I • ((2 : ℂ) • (show E.Fiber q from pr q.val w) - w)) →
    ∀ Ah : Submodule ℝ (ASDLinearization.SourceSpace μ m),
    (Ah : Set _) = ASDLinearization.SourceSet E S.adjoint S.atlas g μ Aref Dref m →
    ∀ (encAh : Ah ≃ₜ ASDDomains.Sobolev E S.adjoint S.atlas g μ Aref.val.val Dref 1 m),
    (∀ x, (encAh x).val = x.val) →
    let PhysOne := fun (x : Ah) (D : ASDAdjoint.CovariantTensor E 1) =>
      ASDDomains.PhysicalRealization E S.adjoint S.atlas g μ Aref.val.val Dref 1 m
        (fun _ => 1) (encAh x) D
    ∀ incl : Ah → S.Configuration,
    (∀ x T, PhysOne x T → ASDLinearization.RepresentsBackground E S.adjoint S.atlas g μ
      Aref Dref m (incl x) (fun q => b q + φ q • T q)) →
    ∀ (_q₀ : P), 4 ≤ m →
    ∃ (δ : ℂ → S.Gauge) (ρ : ℂ → Ah →L[ℝ] Ah),
      Continuous (fun p : Circle × Ah => ρ p.1 p.2) ∧
      (∀ w v : Circle, ∀ x, ρ (w * v : Circle) x = ρ w (ρ v x)) ∧
      (∀ w : ℂ, ‖w‖ = 1 →
      (∀ (q : P) (s : E.Fiber q), (δ w).val.1.map q s =
        w.re • s + w.im • ASDAdjoint.AdjointFiber.toEnd _ (J q 0) s) ∧
      inter (δ w) a.val a.val ∧
      (central (δ w) ↔ w = 1 ∨ w = -1) ∧
      (∀ x, inter (δ w) (incl x) (incl (ρ w x)))) ∧
      let w₀ : ℂ := ⟨(Real.sqrt 2)⁻¹, (Real.sqrt 2)⁻¹⟩
      ‖w₀‖ = 1 ∧
      let R₁ := ρ w₀
      (∀ x, S.Equivalent (incl x) (incl (R₁ x))) ∧
      (∀ (x : Ah) (D D' : ASDAdjoint.CovariantTensor E 1), PhysOne x D → PhysOne (R₁ x) D' →
        ∀ᵐ q ∂μ, ∀ v : Tan q,
          let op := ASDAdjoint.AdjointFiber.toEnd (S.bundle.Fiber q)
          let x := D q ![v]
          let z := D' q ![v]
          ∀ t : S.bundle.Fiber q, (2 : ℂ) • op z t =
            (op x t - op x (op (J q 0) t)) +
              (op (J q 0) (op x t) - op (J q 0) (op x (op (J q 0) t)))) ∧
      ∃ readAh : Ah → ASDAdjoint.CovariantTensor E 1,
        (∀ x, ASDDomains.PhysicalRealization E S.adjoint S.atlas g μ Aref.val.val Dref
          1 m φ (encAh x) (readAh x)) ∧
        ∀ w : ℂ, ‖w‖ = 1 → ∀ x, ∀ᵐ q ∂μ, ∀ (v : Tan q) (s : E.Fiber q),
          ASDAdjoint.AdjointFiber.toEnd _ (readAh (ρ w x) q ![v]) s =
            (δ w).val.1.map q
              (ASDAdjoint.AdjointFiber.toEnd _ (readAh x q ![v]) (((δ w).val.1.map q).symm s)) := the_same_unweighted_placement_receives_the_entire_split_circle_and_its_rotation.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheSameUnweightedPlacementReceivesTheEntireSplitCircleAndItsRotation
