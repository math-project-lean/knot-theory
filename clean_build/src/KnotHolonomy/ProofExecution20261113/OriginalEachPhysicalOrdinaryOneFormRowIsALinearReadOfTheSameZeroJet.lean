import KnotHolonomy.ProofExecution20261113.OriginalASDHighNativeDomainHasItsPhysicalChartAndAffineConfiguration
import KnotHolonomy.ProofExecution20261113.OriginalASDClosedAdjointJetsHaveTheirActualWeakWitness
import KnotHolonomy.ProofExecution20261113.OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.SharedGeometry hiding E4
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SingularAnalysis
open scoped _root_.Topology ContDiff Manifold BigOperators Bundle ENNReal NNReal InnerProductSpace
open KnotHolonomy.ProofExecution20261113
open OriginalUnitBallDilationPreservesItsActualFormFiberNorms (V E4)
set_option maxRecDepth 48000
set_option maxHeartbeats 30000000
set_option synthInstance.maxHeartbeats 1200000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open private pointTensorOfReadout pointTensor_readout from
  KnotHolonomy.ProofExecution20261113.OriginalASDHighNativeDomainHasItsPhysicalChartAndAffineConfiguration
open private unweighted_tensor_readout from
  KnotHolonomy.ProofExecution20261113.OriginalASDClosedAdjointJetsHaveTheirActualWeakWitness

namespace KnotHolonomy.ProofExecution20261113.OriginalEachPhysicalOrdinaryOneFormRowIsALinearReadOfTheSameZeroJet

universe u

private abbrev FirstRead :=
  CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) 1 0

/-- At a fixed chart point, first decode the whole tensor, then evaluate it
on one member of the chart frame. The linear extension of the trivialization
is defined even when the chart point misses the bundle neighborhood. -/
private theorem chart_component
    {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) :
    let G := S.completion
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    let E := S.bundle
    let J := S.adjoint
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    let P := ASDGeometry.Complement G
    letI : MeasurableSpace P := borel _
    let b₀ := ASDDomains.coefficientBasis
    ∀ (a : P) (w : E4) (i : Fin 4),
    let χ := extChartAt (𝓡 4) a
    let T := trivializationAt V (ASDAdjoint.Fiber E) a
    let q := χ.symm w
    ∃ C : FirstRead →L[ℝ] V,
      q ∈ T.baseSet →
      ∀ H : ASDAdjoint.CovariantTensor E 1,
        C (CovariantWeakSobolev.weightedTensor V S.metricData.metric b₀
          (fun _ => 1) H q) =
          ∑ l, CovariantWeakSobolev.tensorCoefficient V b₀ H a ![i] l w • b₀ l := by
  intro G E J P b₀ a w i χ T q
  let := S.completion.ambientT2
  let := S.completion.ambientCharts
  let := S.completion.ambientManifold
  let fb := S.adjoint.fiberBundle
  let vb := S.adjoint.vectorBundle
  let sb := S.adjoint.smoothBundle
  let ng : ∀ p : P, NormedAddCommGroup (S.bundle.Fiber p) :=
    ASDSectors.FramedSU2Bundle.normedFiber S.bundle
  let ip : ∀ p : P, InnerProductSpace ℂ (S.bundle.Fiber p) :=
    ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle
  let rn : ∀ p : P, NormedSpace ℝ (S.bundle.Fiber p) :=
    ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle
  let st : ∀ p : P, IsScalarTower ℝ ℂ (S.bundle.Fiber p) :=
    ASDSectors.FramedSU2Bundle.scalarTower S.bundle
  let fd : ∀ p : P, FiniteDimensional ℂ (S.bundle.Fiber p) :=
    fun p => ASDAdjoint.fiberFiniteDimensional S.bundle p
  let cp : ∀ p : P, CompleteSpace (S.bundle.Fiber p) :=
    fun p => ASDAdjoint.fiberCompleteSpace S.bundle p
  let ag : ∀ p : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle p) :=
    fun p => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber p)))
  let ai : ∀ p : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle p) :=
    fun p => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber p)))
  let an : ∀ p : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle p) :=
    fun p => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber p)))
  let ms : MeasurableSpace P := borel P
  let bs : BorelSpace P := ⟨rfl⟩
  let v : Fin 1 → TangentSpace (𝓡 4) q :=
    fun k => chartFrame a w (![i] k)
  let decode := pointTensorOfReadout S.bundle S.adjoint S.metricData.metric q 1
  let eval : FirstRead →ₗ[ℝ] ASDAdjoint.Fiber S.bundle q :=
    { toFun := fun y => decode y v
      map_add' := by
        intro x y
        change decode (x + y) v = decode x v + decode y v
        rw [map_add, _root_.add_apply]
      map_smul' := by
        intro r x
        change decode (r • x) v = r • decode x v
        rw [map_smul, _root_.smul_apply] }
  let trivial := T.continuousLinearMapAt ℝ q
  let C := trivial.toLinearMap.comp eval
  refine ⟨C.toContinuousLinearMap, ?_⟩
  intro hq H
  let y : FirstRead :=
    CovariantWeakSobolev.weightedTensor V S.metricData.metric b₀ (fun _ => 1) H q
  have hd : decode y = H q := by
    have hu := unweighted_tensor_readout ASDDomains.coefficientBasis S.metricData.metric H q
    change decode (CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel
      S.metricData.metric ASDDomains.coefficientBasis (fun _ => 1) H q) = H q
    rw [hu]
    exact pointTensor_readout S.bundle S.adjoint S.metricData.metric q 1 (H q)
  have he : eval y = H q v := congrArg (fun F => F v) hd
  calc
    C.toContinuousLinearMap y = trivial (eval y) := rfl
    _ = trivial (H q v) := congrArg trivial he
    _ = (T ⟨q, H q v⟩).2 :=
      T.continuousLinearMapAt_apply_of_mem ℝ hq (H q v)
    _ = ∑ l, CovariantWeakSobolev.tensorCoefficient V b₀ H a ![i] l w • b₀ l :=
      (b₀.sum_repr (T ⟨q, H q v⟩).2).symm

/-- The same input supplies every component and every row. The scalars
act on the output in the prescribed order of the two indices of D. -/
private theorem mix_components
    (D : Fin 4 → Fin 4 → ℝ)
    (C : Fin 4 → FirstRead →L[ℝ] V) :
    ∃ L : FirstRead →L[ℝ] (Fin 4 → V),
      ∀ y j, L y j = ∑ i : Fin 4, D j i • C i y := by
  let row (j : Fin 4) : FirstRead →L[ℝ] V :=
    ∑ i : Fin 4, D j i • C i
  have hrow (y : FirstRead) (j : Fin 4) :
      row j y = ∑ i : Fin 4, D j i • C i y := by
    simp only [row, _root_.sum_apply, _root_.smul_apply]
  let L : FirstRead →L[ℝ] (Fin 4 → V) := ContinuousLinearMap.pi row
  refine ⟨L, ?_⟩
  intro y j
  exact hrow y j

/-- Choose the linear maps before any representative is supplied. Only
their action on K is prescribed. -/
private theorem common_chart_read
    {A : Type*} (K : Set E4) (D : Fin 4 → Fin 4 → ℝ)
    (input : A → E4 → FirstRead)
    (component : A → E4 → Fin 4 → V)
    (hc : ∀ z i, ∃ C : FirstRead →L[ℝ] V,
      z ∈ K → ∀ H, C (input H z) = component H z i) :
    ∃ L : E4 → FirstRead →L[ℝ] (Fin 4 → V),
      ∀ H z, z ∈ K →
        L z (input H z) = fun j => ∑ i : Fin 4, D j i • component H z i := by
  classical
  choose C hC using hc
  have assemble (z : E4) :
      ∃ M : FirstRead →L[ℝ] (Fin 4 → V),
        ∀ y j, M y j = ∑ i : Fin 4, D j i • C z i y :=
    mix_components D (C z)
  choose L hL using assemble
  refine ⟨L, ?_⟩
  intro H z hz
  funext j
  calc
    L z (input H z) j =
        ∑ i : Fin 4, D j i • C z i (input H z) := hL z _ _
    _ = ∑ i : Fin 4, D j i • component H z i := by
      refine Finset.sum_congr rfl ?_
      intro i _
      exact congrArg (fun w : V => D j i • w) (hC z i hz H)

/-- Transport the almost everywhere statement at weight one through
the given null pullback. No measurability of the chosen family is needed. -/
private theorem transport_physical_read
    {P : Type*} [MeasurableSpace P] (m : Measure P)
    (K : Set E4) (hK : MeasurableSet K) (q : E4 → P)
    (pull : ∀ p : P → Prop, (∀ᵐ c ∂m, p c) →
      ∀ᵐ z ∂(volume : Measure E4).restrict K, p (q z))
    (L : E4 → FirstRead →L[ℝ] (Fin 4 → V))
    (input zero : P → FirstRead)
    (read : E4 → Fin 4 → V)
    (hL : ∀ z, z ∈ K → L z (input (q z)) = read z)
    (hphys : input =ᵐ[m] fun c => (1 : ℝ) • zero c) :
    read =ᵐ[(volume : Measure E4).restrict K] fun z => L z (zero (q z)) := by
  let μ := (volume : Measure E4).restrict K
  have hweight : ∀ᵐ c ∂m, input c = zero c := by
    filter_upwards [hphys] with c hc
    calc
      input c = (1 : ℝ) • zero c := hc
      _ = zero c := one_smul ℝ _
  have hp : ∀ᵐ z ∂μ, input (q z) = zero (q z) :=
    pull (fun c => input c = zero c) hweight
  have hmem : ∀ᵐ z ∂μ, z ∈ K := ae_restrict_mem hK
  filter_upwards [hmem, hp] with z hz he
  calc
    read z = L z (input (q z)) := (hL z hz).symm
    _ = L z (zero (q z)) := congrArg (L z) he


theorem the_metric_readout_of_the_original_unweighted_configuration_recovers_every_ordinary_affine_component :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    let E := S.bundle
    let J := S.adjoint
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    let P := ASDGeometry.Complement G
    letI : MeasurableSpace P := borel _
    let b₀ := ASDDomains.coefficientBasis
    let phys := fun (x : S.Configuration) H => ASDDomains.PhysicalRealization E J S.atlas
      S.metricData.metric S.measure S.reference.val.val S.nativeAdjoint 1 (S.order - 1)
      (fun _ => 1) x H
    let zero := fun x : S.Configuration => ASDDomains.zeroJet E J S.atlas
      S.metricData.metric S.measure S.reference.val.val S.nativeAdjoint 1 (S.order - 1) x
    ∀ (a : P) (θ : E4 → E4) (D : Fin 4 → Fin 4 → ℝ) (K : Set E4),
    let χ := extChartAt (𝓡 4) a
    let T := trivializationAt V (ASDAdjoint.Fiber E) a
    let q := fun z => χ.symm (θ z)
    let μ := (volume : Measure E4).restrict K
    let read := fun (H : ASDAdjoint.CovariantTensor E 1) z (j : Fin 4) =>
      ∑ i : Fin 4, D j i •
        (∑ l, CovariantWeakSobolev.tensorCoefficient V b₀ H a ![i] l (θ z) • b₀ l)
    MeasurableSet K → MapsTo θ K (χ.target ∩ (χ.symm ⁻¹' T.baseSet)) →
    (∀ p : P → Prop, (∀ᵐ c ∂S.measure, p c) → ∀ᵐ z ∂μ, p (q z)) →
    ∃ L : E4 → CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) 1 0 →L[ℝ] (Fin 4 → V),
      (∀ (H : ASDAdjoint.CovariantTensor E 1) z, z ∈ K →
        L z (CovariantWeakSobolev.weightedTensor V S.metricData.metric b₀
          (fun _ => 1) H (q z)) = read H z) ∧
      ∀ (x : S.Configuration) (H : ASDAdjoint.CovariantTensor E 1), phys x H →
        (read H =ᵐ[μ] fun z => L z (zero x (q z))) := by
  intro Knot disk ν omega S G E J P b₀ phys zero a θ D K χ T q μ read hK hθ pull
  let := G.ambientT2
  let := G.ambientCharts
  let := G.ambientManifold
  let := J.fiberBundle
  let := J.vectorBundle
  let := J.smoothBundle
  let ms : MeasurableSpace P := borel _
  let A := ASDAdjoint.CovariantTensor E 1
  let input (H : A) (c : P) : FirstRead :=
    CovariantWeakSobolev.weightedTensor V S.metricData.metric b₀
      (fun _ => 1) H c
  let component (H : A) (z : E4) (i : Fin 4) : V :=
    ∑ l, CovariantWeakSobolev.tensorCoefficient V b₀ H a ![i] l (θ z) • b₀ l
  have hc (z : E4) (i : Fin 4) :
      ∃ C : FirstRead →L[ℝ] V,
        z ∈ K → ∀ H : A, C (input H (q z)) = component H z i := by
    obtain ⟨C, hC⟩ := chart_component S a (θ z) i
    refine ⟨C, ?_⟩
    intro hz
    have hq : q z ∈ T.baseSet := (hθ hz).2
    exact hC hq
  obtain ⟨L, hL⟩ :=
    common_chart_read K D (fun H z => input H (q z)) component hc
  have hread (H : A) (z : E4) (hz : z ∈ K) :
      L z (input H (q z)) = read H z :=
    hL H z hz
  refine ⟨L, hread, ?_⟩
  intro x H hx
  have hphys : input H =ᵐ[S.measure] fun c => (1 : ℝ) • zero x c := hx
  exact transport_physical_read S.measure K hK q pull L
    (input H) (fun c => zero x c) (read H) (hread H) hphys

end KnotHolonomy.ProofExecution20261113.OriginalEachPhysicalOrdinaryOneFormRowIsALinearReadOfTheSameZeroJet
