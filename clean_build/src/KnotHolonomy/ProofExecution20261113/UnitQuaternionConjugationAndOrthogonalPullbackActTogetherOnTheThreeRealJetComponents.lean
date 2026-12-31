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

namespace KnotHolonomy.ProofExecution20261113.UnitQuaternionConjugationAndOrthogonalPullbackActTogetherOnTheThreeRealJetComponents

universe u


private abbrev Q := Quaternion ℝ

private def imaginaryQuaternion : (Fin 3 → ℝ) →ₗ[ℝ] Q where
  toFun x := ⟨0, x 0, x 1, x 2⟩
  map_add' x y := by
    apply Quaternion.ext
    · change 0 = (0 : ℝ) + 0
      simp
    · rfl
    · rfl
    · rfl
  map_smul' r x := by
    apply Quaternion.ext
    · change 0 = r * 0
      simp
    · rfl
    · rfl
    · rfl

private def imaginaryCoordinates : Q →ₗ[ℝ] (Fin 3 → ℝ) where
  toFun q := ![q.imI, q.imJ, q.imK]
  map_add' q s := by
    funext i
    fin_cases i <;> rfl
  map_smul' r q := by
    funext i
    fin_cases i <;> rfl

private def conjugation (τ : Q) : Q →ₗ[ℝ] Q where
  toFun q := star τ * q * τ
  map_add' x y := by simp only [mul_add, add_mul]
  map_smul' r x := by simp only [RingHom.id_apply, Algebra.mul_smul_comm, Algebra.smul_mul_assoc]

/-- Unit quaternion conjugation fixes the real coordinate and mixes the three imaginary
coordinates by its values on the three pure basis quaternions. -/
private theorem conjugation_coordinates (τ : Q) (hτ : Quaternion.normSq τ = 1) :
    ∃ c : Fin 3 → Fin 3 → ℝ, ∀ (r : ℝ) (x : Fin 3 → ℝ),
      (⟨r, ∑ j, c 0 j * x j, ∑ j, c 1 j * x j, ∑ j, c 2 j * x j⟩ : Q) =
        conjugation τ ⟨r, x 0, x 1, x 2⟩ := by
  let basis := fun j : Fin 3 => imaginaryQuaternion (Pi.single j 1)
  let c := fun i j : Fin 3 => imaginaryCoordinates (conjugation τ (basis j)) i
  refine ⟨c, ?_⟩
  have hRight : τ * star τ = 1 := by
    rw [Quaternion.self_mul_star, hτ, Quaternion.coe_one]
  have hReal (q : Q) : (conjugation τ q).re = q.re := by
    change (star τ * q * τ).re = q.re
    calc
      (star τ * q * τ).re = (τ * (star τ * q)).re := by
        simp only [Quaternion.re_mul]
        ring
      _ = ((τ * star τ) * q).re := by rw [mul_assoc]
      _ = q.re := by rw [hRight, one_mul]
  have hScalar (r : ℝ) : conjugation τ (r • (1 : Q)) = r • (1 : Q) := by
    rw [map_smul]
    change r • (star τ * 1 * τ) = r • (1 : Q)
    rw [mul_one, Quaternion.star_mul_self, hτ, Quaternion.coe_one]
  have hScalarRead (r : ℝ) : imaginaryCoordinates (r • (1 : Q)) = 0 := by
    funext i
    fin_cases i <;> change r * 0 = 0 <;> simp
  intro r x
  have hBasis : x = ∑ j : Fin 3, x j • Pi.single j (1 : ℝ) := by
    funext i
    rw [Finset.sum_apply, Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      simp [Pi.single_eq_of_ne (Ne.symm hj)]
    · simp
  have hPack : (⟨r, x 0, x 1, x 2⟩ : Q) = r • (1 : Q) + imaginaryQuaternion x := by
    apply Quaternion.ext
    · change r = r * 1 + 0
      simp
    · change x 0 = r * 0 + x 0
      simp
    · change x 1 = r * 0 + x 1
      simp
    · change x 2 = r * 0 + x 2
      simp
  have hLinear : imaginaryQuaternion x = ∑ j, x j • basis j := by
    calc
      imaginaryQuaternion x = imaginaryQuaternion (∑ j, x j • Pi.single j (1 : ℝ)) :=
        congrArg imaginaryQuaternion hBasis
      _ = ∑ j, x j • basis j := by simp only [basis, map_sum, map_smul]
  have hImag (i : Fin 3) :
      imaginaryCoordinates (conjugation τ ⟨r, x 0, x 1, x 2⟩) i =
        ∑ j, c i j * x j := by
    rw [hPack, map_add, hScalar, hLinear]
    simp only [map_add, hScalarRead, zero_add, map_sum, map_smul, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  apply Quaternion.ext
  · exact (hReal ⟨r, x 0, x 1, x 2⟩).symm
  · exact (hImag 0).symm
  · exact (hImag 1).symm
  · exact (hImag 2).symm

section RealRows

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

private def mixRows (c : Fin 3 → Fin 3 → ℝ) (U : H →L[ℝ] H) :
    (Fin 3 → H) →L[ℝ] (Fin 3 → H) :=
  ContinuousLinearMap.pi fun i =>
    ∑ j : Fin 3, c i j • U.comp (ContinuousLinearMap.proj j)

private theorem mixRows_apply (c : Fin 3 → Fin 3 → ℝ) (U : H →L[ℝ] H)
    (a : Fin 3 → H) (i : Fin 3) : mixRows c U a i = ∑ j, c i j • U (a j) := by
  simp only [mixRows, ContinuousLinearMap.pi_apply, sum_apply,
    smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply]

end RealRows

private abbrev BallSpace := EuclideanSpace ℝ (Fin 3)
private abbrev Jet := PiLp 2 (fun _ : Fin 4 => BallSpace)
private abbrev BallMeasure := (volume : Measure BallSpace).restrict (Metric.ball 0 1)
private abbrev BallJets := Lp Jet 2 BallMeasure

/-- Evaluation of a finite linear combination of the actual Lp representatives. -/
private theorem coeFn_linearCombination (d : Fin 3 → ℝ) (b : Fin 3 → BallJets)
    (s : Finset (Fin 3)) :
    ∀ᵐ p ∂BallMeasure, (∑ j ∈ s, d j • b j : BallJets) p = ∑ j ∈ s, d j • b j p := by
  have hSum := Lp.coeFn_finsetSum s (fun j => d j • b j)
  have hSmul : ∀ᵐ p ∂BallMeasure, ∀ j, (d j • b j : BallJets) p = d j • b j p :=
    ae_all_iff.mpr fun j => Lp.coeFn_smul (d j) (b j)
  filter_upwards [hSum, hSmul] with p hp hScale
  calc
    (∑ j ∈ s, d j • b j : BallJets) p = (∑ j ∈ s, ⇑(d j • b j : BallJets)) p := hp
    _ = ∑ j ∈ s, d j • b j p := by simp only [Finset.sum_apply, hScale]

private def directionalValue (z : BallJets) (p v : BallSpace) : ℝ :=
  ∑ k : Fin 3, v k * z p 0 k

/-- A single full-measure set works for all output rows and all directions. -/
private theorem directional_mixing (c : Fin 3 → Fin 3 → ℝ)
    (U : BallJets →L[ℝ] BallJets) (O : BallSpace ≃ₗᵢ[ℝ] BallSpace)
    (hU : ∀ z, ∀ᵐ p ∂BallMeasure, ∀ v, directionalValue (U z) p v =
      directionalValue z (O p) (O v))
    (a : Fin 3 → BallJets) :
    ∀ᵐ p ∂BallMeasure, ∀ v i, directionalValue (mixRows c U a i) p v =
      ∑ j, c i j * directionalValue (a j) (O p) (O v) := by
  have hRows : ∀ᵐ p ∂BallMeasure, ∀ i,
      (mixRows c U a i) p = ∑ j, c i j • U (a j) p := by
    apply ae_all_iff.mpr
    intro i
    rw [mixRows_apply]
    exact coeFn_linearCombination (c i) (fun j => U (a j)) Finset.univ
  have hPullback : ∀ᵐ p ∂BallMeasure, ∀ j v,
      directionalValue (U (a j)) p v = directionalValue (a j) (O p) (O v) :=
    ae_all_iff.mpr fun j => hU (a j)
  filter_upwards [hRows, hPullback] with p hp hTransport
  intro v i
  have hCoordinate (k : Fin 3) :
      (mixRows c U a i) p 0 k = ∑ j, c i j * U (a j) p 0 k := by
    let coordinate : Jet →L[ℝ] ℝ :=
      (PiLp.proj 2 (fun _ : Fin 3 => ℝ) k).comp
        (PiLp.proj 2 (fun _ : Fin 4 => BallSpace) 0)
    change coordinate ((mixRows c U a i) p) = _
    rw [hp i]
    simp only [map_sum, map_smul, smul_eq_mul]
    rfl
  calc
    directionalValue (mixRows c U a i) p v =
        ∑ k : Fin 3, ∑ j : Fin 3, v k * (c i j * U (a j) p 0 k) := by
      simp only [directionalValue, hCoordinate, Finset.mul_sum]
    _ = ∑ j : Fin 3, c i j * directionalValue (U (a j)) p v := by
      rw [Finset.sum_comm]
      simp only [directionalValue, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
    _ = ∑ j, c i j * directionalValue (a j) (O p) (O v) := by
      simp only [hTransport]


theorem the_combined_isotropy_operator_intertwines_the_actual_projection_primitives_and_directional_values :
  let E := EuclideanSpace ℝ (Fin 3)
    let V := PiLp 2 (fun _ : Fin 4 => E)
    let B := Metric.ball (0 : E) 1
    let μ := (volume : Measure E).restrict B
    let H := Lp V 2 μ
    let K := Metric.closedBall (0 : E) 1
    let X := C(↥K, ℝ)
      let dir := fun (z : H) (p v : E) => ∑ i : Fin 3, v i * z p 0 i
      let Q₀ := Quaternion ℝ
      let q₃ := fun (r : ℝ) (x : Fin 3 → ℝ) => (⟨r, x 0, x 1, x 2⟩ : Q₀)
      let V₃ := Fin 3 → H
      let field := fun (a : V₃) (p v : E) => q₃ 0 (fun i => dir (a i) p v)
    ∀ (Z₀ : Submodule ℝ H) (R : H →L[ℝ] H) (L : H →L[ℝ] X)
      (O : E ≃ₗᵢ[ℝ] E) (U : H →L[ℝ] H),
      (∀ z ∈ Z₀, U z ∈ Z₀) →
      (∀ z ∈ Z₀, R (U z) = U (R z)) →
      (∀ z, R z = z → R (U z) = U z ∧ ∀ p q : ↥K, q.val = O p.val → L (U z) p = L z q) →
      (∀ z, ∀ᵐ p ∂μ, ∀ v : E, dir (U z) p v = dir z (O p) (O v)) →
      let π₀ := fun (a : V₃) (i : Fin 3) => R (a i)
      let pot := fun (a : V₃) (p : ↥K) => q₃ 0 (fun i => L (a i) p)
      let reg := fun (a : V₃) => ∀ i, a i ∈ Z₀
      ∀ τ : Q₀, Quaternion.normSq τ = 1 →
      let Ad := fun (q : Q₀) => star τ * q * τ
      ∃ (c : Fin 3 → Fin 3 → ℝ) (T₃ : V₃ →L[ℝ] V₃),
        (∀ r x, q₃ r (fun i => ∑ j, c i j * x j) = Ad (q₃ r x)) ∧
        (∀ a i, T₃ a i = ∑ j, c i j • U (a j)) ∧
        (∀ a, reg a → reg (T₃ a) ∧ π₀ (T₃ a) = T₃ (π₀ a)) ∧
        (∀ a, π₀ a = a → π₀ (T₃ a) = T₃ a ∧
          ∀ p q : ↥K, q.val = O p.val → pot (T₃ a) p = Ad (pot a q)) ∧
        (∀ a, ∀ᵐ p ∂μ, ∀ v, field (T₃ a) p v = Ad (field a (O p) (O v))) := by
  dsimp only
  intro Z₀ R L O U hStable hComm hFixed hDirection τ hτ
  obtain ⟨c, hQuaternion⟩ := conjugation_coordinates τ hτ
  let T := mixRows c U
  have hRow (a : Fin 3 → BallJets) (i : Fin 3) : T a i = ∑ j, c i j • U (a j) :=
    mixRows_apply c U a i
  refine ⟨c, T, hQuaternion, hRow, ?_, ?_, ?_⟩
  · intro a hReg
    constructor
    · intro i
      rw [hRow]
      exact Submodule.sum_mem Z₀ fun j _ => Z₀.smul_mem _ (hStable _ (hReg j))
    · funext i
      rw [hRow, hRow]
      simp only [map_sum, map_smul]
      exact Finset.sum_congr rfl fun j _ => by rw [hComm _ (hReg j)]
  · intro a ha
    have hFix (j : Fin 3) : R (a j) = a j := congrFun ha j
    constructor
    · funext i
      rw [hRow]
      simp only [map_sum, map_smul, fun j => (hFixed _ (hFix j)).1]
    · intro p q hpq
      have hValues (i : Fin 3) :
          L (T a i) p = ∑ j, c i j * L (a j) q := by
        let ev := (ContinuousMap.evalCLM ℝ p).comp L
        change ev (T a i) = _
        rw [hRow, map_sum]
        exact Finset.sum_congr rfl fun j _ => by
          rw [map_smul]
          change c i j * L (U (a j)) p = c i j * L (a j) q
          rw [(hFixed _ (hFix j)).2 p q hpq]
      simp only [hValues]
      exact hQuaternion 0 (fun j => L (a j) q)
  · intro a
    filter_upwards [directional_mixing c U O hDirection a] with p hp
    intro v
    change (⟨0, directionalValue (T a 0) p v, directionalValue (T a 1) p v,
      directionalValue (T a 2) p v⟩ : Q) =
        conjugation τ ⟨0, directionalValue (a 0) (O p) (O v),
          directionalValue (a 1) (O p) (O v), directionalValue (a 2) (O p) (O v)⟩
    have hAt (i : Fin 3) : directionalValue (T a i) p v =
        ∑ j, c i j * directionalValue (a j) (O p) (O v) := hp v i
    simp only [hAt]
    exact hQuaternion 0 (fun j => directionalValue (a j) (O p) (O v))

end KnotHolonomy.ProofExecution20261113.UnitQuaternionConjugationAndOrthogonalPullbackActTogetherOnTheThreeRealJetComponents
