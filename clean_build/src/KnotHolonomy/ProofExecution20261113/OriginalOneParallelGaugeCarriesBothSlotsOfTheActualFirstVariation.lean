import KnotHolonomy.ProofExecution20261113.OriginalActualScalarGraphIsPreservedByTheSplitCircle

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
open KnotHolonomy.Dots.Development.GaugeGeometry
open PhysicalTangentMetric.PhysicalTangent
open OriginalASDNativeAdjointConnectionPreservesItsActualInnerProduct OriginalASDCompactChartDivergenceHasItsActualMetricVolumeCancellation
open private conjAdjointFiber conjAdjointFiber_toEnd conjAdjointTensor
  from KnotHolonomy.ProofExecution20261113.OriginalASDNativeStabilizerActsOnItsWeightedHighChart
open private derivative_conjugate_section extend_smooth_tangent one_form_slot_conjugation
  from KnotHolonomy.ProofExecution20261113.OriginalASDCoulombCodifferentialPreservedByTheActualStabilizer
open private smooth_smul_fun first_connection from KnotHolonomy.ProofExecution20261113.OriginalASDHighGaugePhysicalDiagonalTrace
open private equal_tensor_of_native_readout weak_stabilizer_end_regular
  section_of_smooth_end_coordinates smooth_parallel_gauge from KnotHolonomy.ProofExecution20261113.OriginalASDWeakStabilizerRecoversItsSmoothParallelLine

namespace KnotHolonomy.ProofExecution20261113.OriginalOneParallelGaugeCarriesBothSlotsOfTheActualFirstVariation

universe u

section SmoothCalculation

variable {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
variable (E : FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E)

local notation "ad" => ASDAdjoint.AdjointModel

/-- Carry the entire first tensor through the smooth parallel representative.
In particular neither tangent slot has yet been contracted or alternated. -/
private theorem carryFirstTensor :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    ∀ (g : ASDGeometry.Metric G) (A : ASDConfiguration.SmoothSU2Connection E)
      (Ac : E.NativeConnection) (DA : ASDAdjoint.NativeAdjointConnection E J Ac),
      A.val.val = Ac →
      ∀ (h : ASDConfiguration.SmoothGauge E), ASDConfiguration.Intertwines E h A A →
      ∀ (T : ASDAdjoint.CovariantTensor E 1) (hT : CovariantSobolev.SmoothTensor ad T),
        let c := ASDWeightedGauge.ContinuousGauge.ofSmooth E h
        let U := conjAdjointTensor E c T
        ∀ hU : CovariantSobolev.SmoothTensor ad U,
          ∀ (q : ASDGeometry.Complement G) (w : Fin 2 → TangentSpace (𝓡 4) q),
            AdjointFirstCovariantTensor.firstTensor E J g DA.val U hU q w =
              conjAdjointFiber E c q
                (AdjointFirstCovariantTensor.firstTensor E J g DA.val T hT q w) := by
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := J.fiberBundle
  let _ := J.vectorBundle
  let _ := J.smoothBundle
  intro g A Ac DA hAc h hPar T hT c U hU q w
  have ex (i : Fin 2) := extend_smooth_tangent (G := G) q (w i)
  choose X hX hw using ex
  have hXd (i : Fin 2) := (hX i q).mdifferentiableAt (by simp : (∞ : ℕ∞ω) ≠ 0)
  have hVal : (fun i => X i q) = w := funext hw
  have hTstep := AdjointFirstCovariantTensor.covariantStep_eq_firstTensor E J g DA.val T hT q X hXd
  have hUstep := AdjointFirstCovariantTensor.covariantStep_eq_firstTensor E J g DA.val U hU q X hXd
  rw [hVal] at hTstep hUstep
  rw [← hTstep, ← hUstep, AdjointFirstCovariantTensor.covariantStep_eq_firstStep,
    AdjointFirstCovariantTensor.covariantStep_eq_firstStep]
  let Y : Fin 1 → CovariantSobolev.VectorField (n := 4) (M := ASDGeometry.Complement G) := fun i => X i.succ
  let σ : ASDAdjoint.Section E := fun x => T x (fun i => Y i x)
  let τ : ASDAdjoint.Section E := fun x => U x (fun i => Y i x)
  have hσ : ASDAdjoint.SmoothSection E J σ := contMDiffOn_univ.mp
    (AdjointTensorEvaluation.tensorEvaluation_contMDiffOn E J T hT univ isOpen_univ Y
      (fun i => (hX i.succ).contMDiffOn))
  have hτ : ASDAdjoint.SmoothSection E J τ := contMDiffOn_univ.mp
    (AdjointTensorEvaluation.tensorEvaluation_contMDiffOn E J U hU univ isOpen_univ Y
      (fun i => (hX i.succ).contMDiffOn))
  have hD := derivative_conjugate_section E J A Ac DA hAc h hPar σ τ hσ hτ
    (fun _ => rfl) q (X 0 q)
  let C := (conjAdjointFiber E c q).toLinearEquiv
  let corr (i : Fin 1) := fun k => (Function.update Y i (CovariantSobolev.leviCivitaFormula g (Y i) (X 0))) k q
  change DA.val τ q (X 0 q) - ∑ i : Fin 1, C (T q (corr i)) =
    C (DA.val σ q (X 0 q) - ∑ i : Fin 1, T q (corr i))
  rw [hD, map_sub, map_sum]
  rfl

end SmoothCalculation

theorem one_parallel_gauge_carries_both_slots_of_the_actual_first_variation :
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
    let Tan := TangentSpace (𝓡 4) (M := P)
    S.EndWeightConditions (fun _ => True) →
    ∀ (a : S.Solution) (U : ASDConfiguration.SmoothSU2Connection E),
    ∀ b : ASDAdjoint.CovariantTensor E 1,
    ASDLinearization.RepresentsBackground E S.adjoint S.atlas g μ Aref Dref m a.val b →
    U.val.val = ASDAdjoint.addToConnection E Aref.val.val b →
    let inter := ASDWeightedGauge.Intertwines E S.endGeometry S.atlas g μ m S.adjoint Aref Dref S.nativeEnd (fun _ => 1)
    ∀ u : S.Gauge, inter u a.val a.val →
    let γ := u.val.1.map
    ∀ v t : ASDLinearization.InputCore E S.adjoint S.atlas g μ Aref Dref m,
    (∀ (q : P) (d : Tan q) (s : E.Fiber q),
      ASDAdjoint.AdjointFiber.toEnd _ (t.val.val q ![d]) (γ q s) =
        γ q (ASDAdjoint.AdjointFiber.toEnd _ (v.val.val q ![d]) s)) →
    let V := ASDLinearization.physicalVariation E S.adjoint S.atlas g μ Aref Dref m φ
    ∀ (q : P) (X Y : Tan q) (s : E.Fiber q),
      ASDLinearization.covariantAction E S.adjoint g Aref Dref b (V t) q X Y (γ q s) =
        γ q (ASDLinearization.covariantAction E S.adjoint g Aref Dref b (V v) q X Y s) := by
  classical
  intro K disk ν omega S hGeom G P μ E g m φ Dref Aref Tan hWeight a U b hrep hA inter
    u hu γ v t hγ V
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
  let J := S.adjoint
  let H := S.endGeometry
  let _ := H.fiberBundle
  let _ := H.vectorBundle
  let _ := H.smoothBundle
  let ad := ASDAdjoint.AdjointModel
  let Tensor := ASDAdjoint.CovariantTensor E
  let gm := ASDWeightedGauge.gaugeMap E H S.atlas g μ Aref.val.val S.nativeEnd m
  have hφsm : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ φ := hWeight.1.1
  let DA : ASDAdjoint.NativeAdjointConnection E J (ASDAdjoint.addToConnection E Aref.val.val b) := by
    rw [← hA]
    exact NativeAdjointConnectionConstruction.nativeAdjointConnection E J U
  let firstRef (p : ℕ) (T : Tensor p) (hT : CovariantSobolev.SmoothTensor ad T) : Tensor (p+1) :=
    fun q => AdjointFirstCovariantTensor.firstTensor E J g Dref.val T hT q
  -- Recover the actual smooth parallel gauge from the weak equation.
  let F := ASDWeightedGauge.EndModel
  let WEnd := ASDWeightedGauge.EndFiber E
  let DU := NativeEndConnectionConstruction.nativeEndConnection E H U
  have smoothStab : ∃ uS : ASDConfiguration.SmoothGauge E,
      ASDWeightedGauge.ContinuousGauge.ofSmooth E uS = gm u ∧
      ASDConfiguration.Intertwines E uS U U := by
    obtain ⟨a₁,a₂,T,h₁,h₂,hJet,hm,hEq⟩ := hu
    have hSame (a' : ASDAdjoint.CovariantTensor E 1)
        (ha' : ASDDomains.PhysicalRealization E J S.atlas g μ Aref.val.val S.nativeAdjoint 1 (m-1)
          (fun _ => 1) a.val a') : ∀ᵐ q ∂μ, a' q = b q := by
      have heq := ha'.trans hrep.symm
      filter_upwards [heq] with q hq
      exact equal_tensor_of_native_readout ASDAdjoint.AdjointModel g
        ASDDomains.coefficientBasis a' b q hq
    let j : Fin m := ⟨0,hm⟩
    let T₁ : CovariantSobolev.Tensor (n := 4) (V := WEnd) 1 := T j.succ
    have hW : CovariantWeakSobolev.WeakCovariantDerivative F g S.nativeEnd.val
        ASDWeightedGauge.endCoefficientBasis (ASDWeightedGauge.gaugeTensor E (gm u)) T₁ := by
      have hh := hJet.2.1 j
      change CovariantWeakSobolev.WeakCovariantDerivative F g S.nativeEnd.val
        ASDWeightedGauge.endCoefficientBasis (T 0) T₁ at hh
      rwa [hJet.1] at hh
    have hComm : ∀ᵐ q ∂μ, ∀ (v : Tan q) (w : E.Fiber q),
        ASDAdjoint.FrobeniusEnd.toEnd _ (T₁ q (fun _ => v)) w =
          (gm u).map q (ASDAdjoint.AdjointFiber.toEnd _ (b q (fun _ => v)) w) -
          ASDAdjoint.AdjointFiber.toEnd _ (b q (fun _ => v)) ((gm u).map q w) := by
      filter_upwards [hSame a₁ h₁, hSame a₂ h₂, hEq hm] with q hq₁ hq₂ hq
      intro v w
      have hq' := hq v w
      rw [hq₁, hq₂] at hq'
      exact eq_sub_of_add_eq hq'
    have hRest := weak_stabilizer_end_regular E H g μ hGeom.volume
      S.reference U S.nativeEnd DU b hA (gm u) T₁ hW hComm
    have hSmooth := section_of_smooth_end_coordinates E H (gm u) hRest.1
    obtain ⟨uS, huS, hInter⟩ := smooth_parallel_gauge E H (gm u) hSmooth U DU hRest.2
    exact ⟨uS,huS,hInter⟩
  obtain ⟨hS, hSame, hPar⟩ := smoothStab
  -- First identify the original unweighted sections, then commute the
  -- scalar through the real-linear conjugation in the same fibre.
  have hraw (q : P) : t.val.val q = conjAdjointTensor E (gm u) v.val.val q := by
    apply one_form_slot_conjugation E (gm u) v.val.val t.val.val q
    intro d s
    have hh := hγ q d ((γ q).symm s)
    rw [ContinuousLinearEquiv.apply_symm_apply] at hh
    exact hh
  have hphysical : V t = conjAdjointTensor E (gm u) (V v) := by
    funext q
    apply ContinuousMultilinearMap.ext
    intro w
    change φ q • t.val.val q w = conjAdjointFiber E (gm u) q (φ q • v.val.val q w)
    rw [hraw q]
    exact (map_smul (conjAdjointFiber E (gm u) q) (φ q) (v.val.val q w)).symm
  have hv : CovariantSobolev.SmoothTensor ad (V v) :=
    smooth_smul_fun E J φ hφsm v.val.val v.val.property.1
  have ht : CovariantSobolev.SmoothTensor ad (V t) :=
    smooth_smul_fun E J φ hφsm t.val.val t.val.property.1
  let firstAt (T : Tensor 1) (hT : CovariantSobolev.SmoothTensor ad T) : Tensor 2 :=
    fun q => AdjointFirstCovariantTensor.firstTensor E J g DA.val T hT q
  have carry (R : Tensor 1) (hR : CovariantSobolev.SmoothTensor ad R)
      (hEq : R = conjAdjointTensor E (gm u) (V v))
      (q : P) (w : Fin 2 → Tan q) :
      firstAt R hR q w = conjAdjointFiber E (gm u) q (firstAt (V v) hv q w) := by
    rw [← hSame] at hEq ⊢
    subst R
    exact carryFirstTensor E J g U _ DA hA hS hPar (V v) hv hR q w
  -- Recover the endomorphism on an arbitrary ordered pair by changing
  -- connections before evaluation.
  have read (T : Tensor 1) (hT : CovariantSobolev.SmoothTensor ad T)
      (q : P) (X Y : Tan q) (s : E.Fiber q) :
      ASDAdjoint.AdjointFiber.toEnd _ (firstAt T hT q ![X,Y]) s =
        ASDLinearization.covariantAction E J g Aref Dref b T q X Y s := by
    let Z := firstAt T hT q
    let ev : ASDAdjoint.Fiber E q →ₗ[ℝ] E.Fiber q :=
      { toFun := fun x => ASDAdjoint.AdjointFiber.realEndInclusion (E.Fiber q) x s
        map_add' := by intros; rw [map_add]; rfl
        map_smul' := by intros; rw [map_smul]; rfl }
    let xy : Fin 2 → Tan q := ![X,Y]
    have ht : (fun l : Fin 1 => xy l.succ) = ![Y] := funext fun l => by
      rw [Subsingleton.elim l 0]
      rfl
    have hc : (fun _ : Fin 1 => xy 0) = ![X] := funext fun l => by
      rw [Subsingleton.elim l 0]
      rfl
    have hconn : Z xy = firstRef 1 T hT q xy +
        originalAdjointCommutator (E.Fiber q) (b q (fun _ => xy 0)) (T q (fun l => xy l.succ)) :=
      first_connection S b DA T hT q xy
    rw [hc,ht] at hconn
    have hval : firstRef 1 T hT q xy = CovariantSobolev.jetAt ad g Dref.val T 1 q xy :=
      congrFun (AdjointFirstCovariantTensor.firstTensor_full_value E J g Dref.val T hT q) xy
    change ev (Z xy) = _
    rw [hconn,hval,map_add]
    exact (add_sub_assoc _ _ _).symm
  intro q X Y s
  refine (read (V t) ht q X Y (γ q s)).symm.trans ?_
  refine Eq.trans ?_ (congrArg (γ q) (read (V v) hv q X Y s))
  rw [carry (V t) ht hphysical,
    conjAdjointFiber_toEnd]
  change γ q (ASDAdjoint.AdjointFiber.toEnd _ (firstAt (V v) hv q ![X,Y])
    ((γ q).symm (γ q s))) = _
  rw [ContinuousLinearEquiv.symm_apply_apply]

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
    let Tan := TangentSpace (𝓡 4) (M := P)
    S.EndWeightConditions (fun _ => True) →
    ∀ (a : S.Solution) (U : ASDConfiguration.SmoothSU2Connection E),
    ∀ b : ASDAdjoint.CovariantTensor E 1,
    ASDLinearization.RepresentsBackground E S.adjoint S.atlas g μ Aref Dref m a.val b →
    U.val.val = ASDAdjoint.addToConnection E Aref.val.val b →
    let inter := ASDWeightedGauge.Intertwines E S.endGeometry S.atlas g μ m S.adjoint Aref Dref S.nativeEnd (fun _ => 1)
    ∀ u : S.Gauge, inter u a.val a.val →
    let γ := u.val.1.map
    ∀ v t : ASDLinearization.InputCore E S.adjoint S.atlas g μ Aref Dref m,
    (∀ (q : P) (d : Tan q) (s : E.Fiber q),
      ASDAdjoint.AdjointFiber.toEnd _ (t.val.val q ![d]) (γ q s) =
        γ q (ASDAdjoint.AdjointFiber.toEnd _ (v.val.val q ![d]) s)) →
    let V := ASDLinearization.physicalVariation E S.adjoint S.atlas g μ Aref Dref m φ
    ∀ (q : P) (X Y : Tan q) (s : E.Fiber q),
      ASDLinearization.covariantAction E S.adjoint g Aref Dref b (V t) q X Y (γ q s) =
        γ q (ASDLinearization.covariantAction E S.adjoint g Aref Dref b (V v) q X Y s) := one_parallel_gauge_carries_both_slots_of_the_actual_first_variation.{u}

end KnotHolonomy.ProofExecution20261113.OriginalOneParallelGaugeCarriesBothSlotsOfTheActualFirstVariation
