import KnotHolonomy.ProofExecution20261113.OriginalASDReferenceHasItsActualPerturbedEndRestrictions
import KnotHolonomy.ProofExecution20261113.NativeBoundaryNormalFormDescentAndHessian
import KnotHolonomy.ProofExecution20261113.OriginalASDDiagonalBoundaryHasItsActualMeridionalCartanInvariants
import KnotHolonomy.ProofExecution20261113.OriginalCompactInteriorHolonomyNativeSupport
import Mathlib.Analysis.Quaternion

noncomputable section
open Set Function Filter Topology Manifold MeasureTheory Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement KnotHolonomy.Dots.Development KnotHolonomy.Dots.Development.GaugeGeometry KnotHolonomy.Dots.Development.ManifoldConnections KnotHolonomy.Dots.Development.ReferenceConnection KnotHolonomy.Dots.Development.SingularAnalysis KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone KnotHolonomy.Dots.Development.FixedConeBridge KnotHolonomy.Dots.Development.FixedConeFamilyBridge KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotTubularNeighborhood KnotHolonomy.Dots.Development.SphereIntegration KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone KnotHolonomy.Unknotting.DiagramEquivalence KnotHolonomy.FullContracts20261013
open scoped Manifold ContDiff InnerProductSpace Matrix Matrix.Norms.Elementwise BigOperators Topology
open KnotHolonomy.Dots.Development.FlatCorrespondence
open KnotHolonomy.Dots.Development.RepresentationDeformation
open KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Family.KnotBoundaryTorus
open KnotHolonomy.Family
open KnotHolonomy.Dots.Development.SmoothTorusDescent
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 16500000
set_option maxRecDepth 14000
open KnotHolonomy.Dots.Development.BoundaryTransport (planeToTorus)
open KnotHolonomy.Analysis.SU2BoundaryAngular (transportPhase boundaryTransportMatrix)
open KnotHolonomy.Dots.Development.SingularAnalysis.CompatibleCover

open KnotHolonomy.Dots.Development.BoundaryTransport
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
open KnotHolonomy.FullContracts20261013.BoundaryFloerGauge
open KnotHolonomy.ProofExecution20261113.B2853CompactTupleTransport
open scoped Classical
open KnotHolonomy.Dots.Development.HolonomyPerturbation
open scoped unitInterval
open KnotHolonomy.FullContracts20261013.FloerPerturbations
open KnotHolonomy.FullContracts20261013.CobordismPerturbations
open KnotHolonomy.Dots.Development.GaugeGeometry
open scoped ENNReal NNReal ComplexConjugate
open KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement (act)
open KnotHolonomy.Dots.Development.SingularAnalysis.SU2HilbertTrace
open KnotHolonomy.Geometry

namespace KnotHolonomy.ProofExecution20261113.TheActualPulledScalarGraphTransportsTheFullFirstOrderQuaternionGaugeEquation

universe u

private abbrev GaugeSpace := EuclideanSpace ℝ (Fin 3)
private abbrev FirstJet := PiLp 2 (fun _ : Fin 4 => GaugeSpace)
private abbrev OpenBall := Metric.ball (0 : GaugeSpace) 1
private abbrev BallMeasure := (volume : Measure GaugeSpace).restrict OpenBall
private abbrev BallJets := Lp FirstJet 2 BallMeasure
private abbrev ClosedBall := Metric.closedBall (0 : GaugeSpace) 1
private abbrev ScalarValue := C(↥ClosedBall, ℝ)
private abbrev ScalarPair := ScalarValue × BallJets
private abbrev GaugeTuple := Fin 4 → ScalarPair
private abbrev Connection := Fin 3 → BallJets

private abbrev pack (r : ℝ) (v : Fin 3 → ℝ) : Quaternion ℝ :=
  ⟨r, v 0, v 1, v 2⟩

private abbrev extendValue (f : ScalarValue) (p : GaugeSpace) : ℝ :=
  if hp : p ∈ ClosedBall then f ⟨p, hp⟩ else 0

private abbrev gaugeValue (x : GaugeTuple) (p : GaugeSpace) : Quaternion ℝ :=
  pack (extendValue (x 0).1 p) (fun i => extendValue (x i.succ).1 p)

private abbrev direction (z : BallJets) (p v : GaugeSpace) : ℝ :=
  ∑ j : Fin 3, v j * z p 0 j

private abbrev gaugeDirection (x : GaugeTuple) (p v : GaugeSpace) : Quaternion ℝ :=
  pack (direction (x 0).2 p v) (fun i => direction (x i.succ).2 p v)

private abbrev fieldDirection (a : Connection) (p v : GaugeSpace) : Quaternion ℝ :=
  pack 0 (fun i => direction (a i) p v)

private abbrev gaugeColumn (x : GaugeTuple) (p : GaugeSpace) (j : Fin 3) : Quaternion ℝ :=
  pack ((x 0).2 p 0 j) (fun i => (x i.succ).2 p 0 j)

private abbrev fieldColumn (a : Connection) (p : GaugeSpace) (j : Fin 3) : Quaternion ℝ :=
  pack 0 (fun i => a i p 0 j)

private abbrev conjugate (τ q : Quaternion ℝ) : Quaternion ℝ :=
  star τ * q * τ

/-- Faithfulness identifies each pair from its continuous value on the closed ball. -/
private theorem pulled_graph_components
    (S : Submodule ℝ ScalarPair) (O : GaugeSpace ≃ₗᵢ[ℝ] GaugeSpace)
    (U : BallJets →L[ℝ] BallJets) (B : ScalarValue →L[ℝ] ScalarValue)
    (faithful : ∀ q ∈ S, ∀ r ∈ S, q.1 = r.1 → q = r)
    (hRead : ∀ (f : ScalarValue) (p q : ↥ClosedBall), q.val = O p.val → B f p = f q)
    (hGraph : ∀ q ∈ S, (B q.1, U q.2) ∈ S)
    (τ : Quaternion ℝ) (c : Fin 3 → Fin 3 → ℝ)
    (hConj : ∀ (r : ℝ) (s : Fin 3 → ℝ), pack r (fun i => ∑ j, c i j * s j) =
      conjugate τ (pack r s))
    (x y : GaugeTuple) (hx : ∀ k, x k ∈ S) (hy : ∀ k, y k ∈ S)
    (hValue : ∀ p q : ↥ClosedBall, q.val = O p.val →
      gaugeValue y p.val = conjugate τ (gaugeValue x q.val)) :
    let pull := fun k => (B (x k).1, U (x k).2)
    y 0 = pull 0 ∧ ∀ i : Fin 3, y i.succ = ∑ j, c i j • pull j.succ := by
  let pull (k : Fin 4) : ScalarPair := (B (x k).1, U (x k).2)
  have hPull (k : Fin 4) : pull k ∈ S := hGraph (x k) (hx k)
  have hCoordinates (p : ↥ClosedBall) :
      (y 0).1 p = (pull 0).1 p ∧
      ∀ i : Fin 3, (y i.succ).1 p = (∑ j : Fin 3, c i j • pull j.succ : ScalarPair).1 p := by
    have hp : O p.val ∈ ClosedBall := by
      simpa only [ClosedBall, Metric.mem_closedBall, dist_zero_right, O.norm_map] using p.property
    let q : ↥ClosedBall := ⟨O p.val, hp⟩
    have hq : q.val = O p.val := rfl
    have h := hValue p q hq
    simp only [gaugeValue, extendValue, dite_eq_left p.property, dite_eq_left q.property] at h
    have hPack : pack ((y 0).1 p) (fun i => (y i.succ).1 p) =
        pack ((x 0).1 q) (fun i => ∑ j, c i j * (x j.succ).1 q) :=
      h.trans (hConj ((x 0).1 q) (fun j => (x j.succ).1 q)).symm
    have hImag (i : Fin 3) : (y i.succ).1 p = ∑ j, c i j * (x j.succ).1 q := by
      fin_cases i
      · exact congrArg (fun z : Quaternion ℝ => z.imI) hPack
      · exact congrArg (fun z : Quaternion ℝ => z.imJ) hPack
      · exact congrArg (fun z : Quaternion ℝ => z.imK) hPack
    refine ⟨(congrArg (fun z : Quaternion ℝ => z.re) hPack).trans (hRead (x 0).1 p q hq).symm, ?_⟩
    intro i
    let ev : ScalarPair →ₗ[ℝ] ℝ :=
      (ContinuousMap.evalCLM ℝ p).toLinearMap.comp (LinearMap.fst ℝ ScalarValue BallJets)
    change (y i.succ).1 p = ev (∑ j : Fin 3, c i j • pull j.succ)
    rw [hImag i, map_sum]
    simp only [map_smul, smul_eq_mul]
    apply Finset.sum_congr rfl
    intro j _
    change c i j * (x j.succ).1 q = c i j * B (x j.succ).1 p
    rw [hRead (x j.succ).1 p q hq]
  refine ⟨faithful (y 0) (hy 0) (pull 0) (hPull 0)
    (ContinuousMap.ext fun p => (hCoordinates p).1), ?_⟩
  intro i
  apply faithful (y i.succ) (hy i.succ)
  · exact S.sum_mem (fun j _ => S.smul_mem (c i j) (hPull j.succ))
  · exact ContinuousMap.ext fun p => (hCoordinates p).2 i

/-- The same conull set reads all rows of the actual finite Lp combination. -/
private theorem pullback_row_directions
    (O : GaugeSpace ≃ₗᵢ[ℝ] GaugeSpace) (U : BallJets →L[ℝ] BallJets)
    (hU : ∀ z, ∀ᵐ p ∂BallMeasure, ∀ v, direction (U z) p v = direction z (O p) (O v))
    (c : Fin 3 → Fin 3 → ℝ) (T : Connection →L[ℝ] Connection)
    (hRows : ∀ a i, T a i = ∑ j, c i j • U (a j)) (a : Connection) :
    ∀ᵐ p ∂BallMeasure, ∀ v i, direction (T a i) p v =
      ∑ j, c i j * direction (a j) (O p) (O v) := by
  have hEval : ∀ᵐ p ∂BallMeasure, ∀ i,
      (T a i) p = ∑ j, c i j • U (a j) p := by
    apply ae_all_iff.mpr
    intro i
    rw [hRows]
    have hSum := Lp.coeFn_finsetSum Finset.univ (fun j => c i j • U (a j))
    have hSmul : ∀ᵐ p ∂BallMeasure, ∀ j : Fin 3,
        (c i j • U (a j) : BallJets) p = c i j • U (a j) p :=
      ae_all_iff.mpr fun j => Lp.coeFn_smul (c i j) (U (a j))
    filter_upwards [hSum, hSmul] with p hp hScale
    exact hp.trans (by simp only [Finset.sum_apply, hScale])
  have hUAll : ∀ᵐ p ∂BallMeasure, ∀ j v,
      direction (U (a j)) p v = direction (a j) (O p) (O v) :=
    ae_all_iff.mpr fun j => hU (a j)
  filter_upwards [hEval, hUAll] with p hp hTransport
  intro v i
  have hCoordinate (k : Fin 3) : (T a i) p 0 k = ∑ j, c i j * U (a j) p 0 k := by
    let read : FirstJet →L[ℝ] ℝ :=
      (PiLp.proj 2 (fun _ : Fin 3 => ℝ) k).comp (PiLp.proj 2 (fun _ : Fin 4 => GaugeSpace) 0)
    change read ((T a i) p) = _
    rw [hp i]
    simp only [map_sum, map_smul, smul_eq_mul]
    rfl
  calc
    direction (T a i) p v = ∑ k : Fin 3, ∑ j : Fin 3, v k * (c i j * U (a j) p 0 k) := by
      simp only [direction, hCoordinate, Finset.mul_sum]
    _ = ∑ j : Fin 3, c i j * direction (U (a j)) p v := by
      rw [Finset.sum_comm]
      simp only [direction, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
    _ = ∑ j : Fin 3, c i j * direction (a j) (O p) (O v) := by
      simp only [hTransport]

private theorem pack_directional_sum (v : GaugeSpace) (r : Fin 3 → ℝ)
    (s : Fin 3 → Fin 3 → ℝ) :
    pack (∑ j, v j * r j) (fun i => ∑ j, v j * s i j) =
      ∑ j, v j • pack (r j) (fun i => s i j) := by
  apply Quaternion.ext <;> simp [Fin.sum_univ_three, pack]

/-- A pointwise basis equation extends to every direction by bilinearity. -/
private theorem fit_at_direction (x : GaugeTuple) (a b : Connection) (p : GaugeSpace)
    (hBasis : ∀ j, gaugeColumn x p j =
      gaugeValue x p * fieldColumn a p j - fieldColumn b p j * gaugeValue x p) (v : GaugeSpace) :
    gaugeDirection x p v = gaugeValue x p * fieldDirection a p v -
      fieldDirection b p v * gaugeValue x p := by
  have hGauge : gaugeDirection x p v = ∑ j, v j • gaugeColumn x p j :=
    pack_directional_sum v (fun j => (x 0).2 p 0 j) (fun i j => (x i.succ).2 p 0 j)
  have hField (z : Connection) : fieldDirection z p v = ∑ j, v j • fieldColumn z p j := by
    simpa only [mul_zero, Finset.sum_const_zero] using
      pack_directional_sum v (fun _ => 0) (fun i j => z i p 0 j)
  rw [hGauge, hField a, hField b, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ => by
    rw [hBasis j, smul_sub, Algebra.mul_smul_comm, Algebra.smul_mul_assoc]

private theorem conjugate_intertwining_difference (τ : Quaternion ℝ)
    (hτ : Quaternion.normSq τ = 1) (q a b : Quaternion ℝ) :
    conjugate τ (q * a - b * q) =
      conjugate τ q * conjugate τ a - conjugate τ b * conjugate τ q := by
  have hUnit : τ * star τ = 1 := by
    rw [Quaternion.self_mul_star, hτ, Quaternion.coe_one]
  have hMul (s t : Quaternion ℝ) : conjugate τ s * conjugate τ t = conjugate τ (s * t) := by
    calc
      conjugate τ s * conjugate τ t = star τ * s * (τ * star τ) * t * τ := by
        simp only [conjugate, mul_assoc]
      _ = conjugate τ (s * t) := by simp only [conjugate, hUnit, mul_one, mul_assoc]
  simp only [hMul, conjugate, mul_sub, sub_mul]

theorem closed_graph_faithfulness_transports_the_weak_gauge_equation_in_every_direction :
  let E := EuclideanSpace ℝ (Fin 3)
    let V := PiLp 2 (fun _ : Fin 4 => E)
    let B := Metric.ball (0 : E) 1
    let μ := (volume : Measure E).restrict B
    let H := Lp V 2 μ
    let K := Metric.closedBall (0 : E) 1
    let X := C(↥K, ℝ)
    let ext := fun (u : X) (x : E) => if h : x ∈ K then u ⟨x, h⟩ else 0
      let dir := fun (z : H) (p v : E) => ∑ i : Fin 3, v i * z p 0 i
      let Q₀ := Quaternion ℝ
      let q₃ := fun (r : ℝ) (x : Fin 3 → ℝ) => (⟨r, x 0, x 1, x 2⟩ : Q₀)
      let V₃ := Fin 3 → H
      let field := fun (a : V₃) (p v : E) => q₃ 0 (fun i => dir (a i) p v)
      let Y₀ := X × H
      let G₀ := Fin 4 → Y₀
      let val := fun (x : G₀) (p : E) =>
        q₃ (ext (x 0).1 p) (fun i => ext (x i.succ).1 p)
      let dx := fun (x : G₀) (p : E) (j : Fin 3) =>
        q₃ ((x 0).2 p 0 j) (fun i => (x i.succ).2 p 0 j)
      let A := fun (a : V₃) (p : E) (j : Fin 3) => q₃ 0 (fun i => a i p 0 j)
      let fit := fun (x : G₀) (a b : V₃) =>
        ∀ᵐ p ∂μ, ∀ j : Fin 3, dx x p j = val x p * A a p j - A b p j * val x p
    ∀ (S₀ : Submodule ℝ Y₀) (O : E ≃ₗᵢ[ℝ] E) (U : H →L[ℝ] H) (B₀ : X →L[ℝ] X),
      (∀ q ∈ S₀, ∀ r ∈ S₀, q.1 = r.1 → q = r) →
      MeasurePreserving O μ μ →
      (∀ (f : X) (p q : ↥K), q.val = O p.val → B₀ f p = f q) →
      (∀ z, ∀ᵐ p ∂μ, ∀ v : E, dir (U z) p v = dir z (O p) (O v)) →
      (∀ q ∈ S₀, (B₀ q.1, U q.2) ∈ S₀) →
      ∀ τ : Q₀, Quaternion.normSq τ = 1 →
      let Ad := fun (q : Q₀) => star τ * q * τ
      ∀ (c : Fin 3 → Fin 3 → ℝ) (T₃ : V₃ →L[ℝ] V₃),
        (∀ r x, q₃ r (fun i => ∑ j, c i j * x j) = Ad (q₃ r x)) →
        (∀ a i, T₃ a i = ∑ j, c i j • U (a j)) →
        (∀ a, ∀ᵐ p ∂μ, ∀ v, field (T₃ a) p v = Ad (field a (O p) (O v))) →
      ∀ (x y : G₀), (∀ k, x k ∈ S₀) → (∀ k, y k ∈ S₀) →
        (∀ p q : ↥K, q.val = O p.val → val y p.val = Ad (val x q.val)) →
        ∀ a b, fit x a b → fit y (T₃ a) (T₃ b) := by
  dsimp only
  intro S₀ O U B₀ hFaith hMeasure hRead hU hGraph τ hτ c T₃ hConj hRows hField
    x y hx hy hValue a b hFit
  obtain ⟨hyReal, hyImag⟩ :=
    pulled_graph_components S₀ O U B₀ hFaith hRead hGraph τ c hConj x y hx hy hValue
  let xi : Connection := fun i => (x i.succ).2
  have hyRealJet : (y 0).2 = U (x 0).2 := congrArg Prod.snd hyReal
  have hyImagJet (i : Fin 3) : (y i.succ).2 = T₃ xi i := by
    rw [hRows]
    have h := congrArg (LinearMap.snd ℝ ScalarValue BallJets) (hyImag i)
    simp only [map_sum, map_smul] at h
    exact h
  have hDerivative : ∀ᵐ p ∂BallMeasure, ∀ v,
      gaugeDirection y p v = conjugate τ (gaugeDirection x (O p) (O v)) := by
    filter_upwards [hU (x 0).2, pullback_row_directions O U hU c T₃ hRows xi]
      with p hReal hImag
    intro v
    change pack (direction (y 0).2 p v) (fun i => direction (y i.succ).2 p v) = _
    have hRealV : direction (U (x 0).2) p v = direction (x 0).2 (O p) (O v) := hReal v
    rw [hyRealJet, hRealV]
    simp only [hyImagJet, hImag]
    exact hConj (direction (x 0).2 (O p) (O v)) (fun i => direction (xi i) (O p) (O v))
  have hFitPull : ∀ᵐ p ∂BallMeasure, ∀ v,
      gaugeDirection x (O p) v = gaugeValue x (O p) * fieldDirection a (O p) v -
        fieldDirection b (O p) v * gaugeValue x (O p) :=
    hMeasure.quasiMeasurePreserving.ae (hFit.mono fun p hp v => fit_at_direction x a b p hp v)
  have hBall : ∀ᵐ p ∂BallMeasure, p ∈ OpenBall :=
    ae_restrict_mem Metric.isOpen_ball.measurableSet
  filter_upwards [hDerivative, hFitPull, hField a, hField b, hBall]
    with p hDy hSource hA hB hp
  have hpK : p ∈ ClosedBall := Metric.ball_subset_closedBall hp
  have hOpK : O p ∈ ClosedBall := by
    simpa only [ClosedBall, Metric.mem_closedBall, dist_zero_right, O.norm_map] using hpK
  have hValueAt : gaugeValue y p = conjugate τ (gaugeValue x (O p)) :=
    hValue ⟨p, hpK⟩ ⟨O p, hOpK⟩ rfl
  intro j
  let v : GaugeSpace := EuclideanSpace.single j 1
  have hDirBasis (z : BallJets) : direction z p v = z p 0 j := by
    simp [direction, v, ite_mul]
  have hTarget : gaugeDirection y p v =
      gaugeValue y p * fieldDirection (T₃ a) p v - fieldDirection (T₃ b) p v * gaugeValue y p := by
    calc
      gaugeDirection y p v = conjugate τ (gaugeDirection x (O p) (O v)) := hDy v
      _ = conjugate τ (gaugeValue x (O p) * fieldDirection a (O p) (O v) -
            fieldDirection b (O p) (O v) * gaugeValue x (O p)) := by rw [hSource (O v)]
      _ = gaugeValue y p * fieldDirection (T₃ a) p v -
            fieldDirection (T₃ b) p v * gaugeValue y p := by
        have ha : fieldDirection (T₃ a) p v = conjugate τ (fieldDirection a (O p) (O v)) :=
          hA v
        have hb : fieldDirection (T₃ b) p v = conjugate τ (fieldDirection b (O p) (O v)) :=
          hB v
        rw [conjugate_intertwining_difference τ hτ, ← hValueAt, ← ha, ← hb]
  simpa only [gaugeDirection, fieldDirection, hDirBasis] using hTarget

end KnotHolonomy.ProofExecution20261113.TheActualPulledScalarGraphTransportsTheFullFirstOrderQuaternionGaugeEquation
