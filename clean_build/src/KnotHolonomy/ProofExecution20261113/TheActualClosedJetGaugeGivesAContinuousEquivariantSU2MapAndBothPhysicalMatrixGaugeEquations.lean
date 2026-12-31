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

namespace KnotHolonomy.ProofExecution20261113.TheActualClosedJetGaugeGivesAContinuousEquivariantSU2MapAndBothPhysicalMatrixGaugeEquations

universe u

/-- Read four continuous real coordinate functions as one quaternion-valued map. -/
private theorem continuousQuaternionRows {P : Type*} [TopologicalSpace P]
    (r i j k : P → ℝ)
    (hr : Continuous r) (hi : Continuous i) (hj : Continuous j) (hk : Continuous k) :
    Continuous (fun p => (⟨r p, i p, j p, k p⟩ : Quaternion ℝ)) := by
  let one : Quaternion ℝ := ⟨1, 0, 0, 0⟩
  let qi : Quaternion ℝ := ⟨0, 1, 0, 0⟩
  let qj : Quaternion ℝ := ⟨0, 0, 1, 0⟩
  let qk : Quaternion ℝ := ⟨0, 0, 0, 1⟩
  have hrows :
      (fun p => (⟨r p, i p, j p, k p⟩ : Quaternion ℝ)) =
        fun p => r p • one + i p • qi + j p • qj + k p • qk := by
    funext p
    ext <;>
      simp [one, qi, qj, qk]
  rw [hrows]
  exact ((hr.smul continuous_const).add (hi.smul continuous_const)).add
    (hj.smul continuous_const) |>.add (hk.smul continuous_const)

/-- The quaternion pullback convention reverses the physical conjugation.
Cancel the actual SU(2) group element on both sides to restore its order. -/
private theorem fromInverseConjugation (τ : SU2) (a b : Matrix2)
    (h : a = (τ⁻¹ : SU2).val * b * τ.val) :
    b = τ.val * a * (τ⁻¹ : SU2).val := by
  have hcancel : τ.val * (τ⁻¹ : SU2).val = 1 :=
    congrArg (fun g : SU2 => g.val) (mul_inv_cancel τ)
  symm
  calc
    τ.val * a * (τ⁻¹ : SU2).val =
        (τ.val * (τ⁻¹ : SU2).val) * b * (τ.val * (τ⁻¹ : SU2).val) := by
          rw [h]
          simp only [mul_assoc]
    _ = b := by rw [hcancel, one_mul, mul_one]

/-- Transport the same inverse-conjugation identity through the fixed matrix realization. -/
private theorem physicalConjugation
    (ρ : Quaternion ℝ →L[ℝ] Matrix2) (ψ : Matrix2 →L[ℝ] Quaternion ℝ)
    (hMul : ∀ q r, ρ (q * r) = ρ q * ρ r)
    (hGroup : ∀ g : SU2, ρ (ψ g.val) = g.val ∧ Quaternion.normSq (ψ g.val) = 1 ∧
      ψ (g⁻¹ : SU2).val = star (ψ g.val))
    (τ : SU2) (q r : Quaternion ℝ)
    (h : q = star (ψ τ.val) * r * ψ τ.val) :
    ρ r = τ.val * ρ q * (τ⁻¹ : SU2).val := by
  apply fromInverseConjugation τ
  rw [h, hMul, hMul, ← (hGroup τ).2.2, (hGroup τ⁻¹).1, (hGroup τ).1]

/-- The real weighted sum acts separately on all four Hamilton coordinates. -/
private theorem weightedQuaternion
    (c r : Fin 3 → ℝ) (z : Fin 3 → Fin 3 → ℝ) :
    (⟨∑ j, c j * r j, ∑ j, c j * z 0 j, ∑ j, c j * z 1 j, ∑ j, c j * z 2 j⟩ :
      Quaternion ℝ) =
      ∑ j, c j • (⟨r j, z 0 j, z 1 j, z 2 j⟩ : Quaternion ℝ) := by
  simp only [Fin.sum_univ_three]
  rfl

/-- The basis identities imply the identity in every real direction by bilinearity. -/
private theorem sumGaugeEquation (c : Fin 3 → ℝ)
    (q : Quaternion ℝ) (d a w : Fin 3 → Quaternion ℝ)
    (h : ∀ j, d j = q * a j - w j * q) :
    (∑ j, c j • d j) = q * (∑ j, c j • a j) - (∑ j, c j • w j) * q := by
  rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [h j, smul_sub, mul_smul_comm, smul_mul_assoc]

theorem the_same_quaternion_unit_jet_and_directional_derivative_give_both_su2_gauge_equations_and_isotropy :
  let E := EuclideanSpace ℝ (Fin 3)
    let e := fun i : Fin 3 => EuclideanSpace.single i (1 : ℝ)
    let V := PiLp 2 (fun _ : Fin 4 => E)
    let jet := fun (b : E → E) (p : E) =>
      (WithLp.toLp 2 (Fin.cases (motive := fun _ : Fin 4 => E)
        (b p) (fun i => fderiv ℝ b p (e i))) : V)
    let B := Metric.ball (0 : E) 1
    let μ := (volume : Measure E).restrict B
    let H := Lp V 2 μ
    let d := fun (i : Fin 3) (f : E → ℝ) (p : E) => fderiv ℝ f p (e i)
    let grad := fun (f : E → ℝ) (p : E) =>
      (WithLp.toLp 2 (fun i : Fin 3 => d i f p) : E)
    let K := Metric.closedBall (0 : E) 1
    let Z := {z : H | ∃ b : E → E, ContDiff ℝ 1 b ∧ (⇑z =ᵐ[μ] jet b)}
    let X := C(↥K, ℝ)
    let S := {q : X × H | ∃ f : E → ℝ, ContDiff ℝ 2 f ∧
      (∀ x : ↥K, q.1 x = f x.val) ∧ (⇑q.2 =ᵐ[μ] jet (grad f))}
    let Z₀ := closure Z
      let dir := fun (z : H) (p v : E) => ∑ i : Fin 3, v i * z p 0 i
      let Q₀ := Quaternion ℝ
      let q₃ := fun (r : ℝ) (x : Fin 3 → ℝ) => (⟨r, x 0, x 1, x 2⟩ : Q₀)
      let V₃ := Fin 3 → H
      let field := fun (a : V₃) (p v : E) => q₃ 0 (fun i => dir (a i) p v)
    let reg := fun (a : V₃) => ∀ i, a i ∈ Z₀
    let ext := fun (u : X) (x : E) => if h : x ∈ K then u ⟨x, h⟩ else 0
      let Y₀ := X × H
      let G₀ := Fin 4 → Y₀
      let val := fun (x : G₀) (p : E) =>
        q₃ (ext (x 0).1 p) (fun i => ext (x i.succ).1 p)
      let dx := fun (x : G₀) (p : E) (j : Fin 3) =>
        q₃ ((x 0).2 p 0 j) (fun i => (x i.succ).2 p 0 j)
      let A := fun (a : V₃) (p : E) (j : Fin 3) => q₃ 0 (fun i => a i p 0 j)
      let fit := fun (x : G₀) (a b : V₃) =>
        ∀ᵐ p ∂μ, ∀ j : Fin 3, dx x p j = val x p * A a p j - A b p j * val x p
      let curv := fun (a : V₃) (p : E) (i j : Fin 3) =>
        q₃ 0 (fun k => a k p i.succ j) - q₃ 0 (fun k => a k p j.succ i) +
          (A a p i * A a p j - A a p j * A a p i)
    let M₂ := Fin 3 → Fin 3 → Matrix2
    let en := fun (b : E → M₂) => ∫ p, ‖b p‖ ^ 2 ∂μ
      let unit := fun (x : G₀) => (∀ k, x k ∈ closure S) ∧
        (∀ p : ↥K, Quaternion.normSq (val x p.val) = 1)
    let W := E →L[ℝ] Matrix2
    ∀ (ρ : Quaternion ℝ →L[ℝ] Matrix2) (ψ : Matrix2 →L[ℝ] Quaternion ℝ),
      ρ 1 = 1 ∧ (∀ q, ψ (ρ q) = q) ∧
      (∀ q r, ρ (q * r) = ρ q * ρ r) ∧ (∀ q, ρ (star q) = star (ρ q)) ∧
      (∀ q, (ρ q).det = ((Quaternion.normSq q : ℝ) : ℂ)) ∧
      (∀ q, ρ q ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ ↔ Quaternion.normSq q = 1) ∧
      (∀ q, ρ q ∈ su2 ↔ q.re = 0) ∧
      (∀ A : Matrix2, A ∈ su2 → ρ (ψ A) = A ∧ (ψ A).re = 0) ∧
      (∀ g : SU2, ρ (ψ g.val) = g.val ∧ Quaternion.normSq (ψ g.val) = 1 ∧
        ψ (g⁻¹ : SU2).val = star (ψ g.val)) →
      let d₁ := fun (x : G₀) (p v : E) =>
        ρ (q₃ (dir (x 0).2 p v) (fun i => dir (x i.succ).2 p v))
      let b := fun (w : V₃) (p v : E) => ρ (field w p v)
      ∀ (Γ : Type u) (O : Γ → E ≃ₗᵢ[ℝ] E) (τ : Γ → SU2) (A₀ : E → W),
        let Ad := fun (γ : Γ) (q : Q₀) => star (ψ (τ γ).val) * q * ψ (τ γ).val
          let D₀ := {a : V₃ | reg a ∧ ∀ γ, ∀ᵐ p ∂μ, ∀ v,
            field a p v = Ad γ (field a (O γ p) (O γ v))}
          let G₁ := {x : G₀ | unit x ∧ ∀ γ, ∀ p q : ↥K,
            q.val = O γ p.val → val x p.val = Ad γ (val x q.val)}
        (∀ p v, A₀ p v ∈ su2) →
        ∀ (a : V₃) (x : G₀) (w : V₃),
        (∀ᵐ p ∂μ, ∀ v, field a p v = ψ (A₀ p v)) →
        x ∈ G₁ → w ∈ D₀ → fit x a w →
        ∃ g : ↥K → SU2, Continuous g ∧
          (∀ p : ↥K, (g p).val = ρ (val x p.val)) ∧
          (∀ γ, ∀ p q : ↥K, q.val = O γ p.val → g q = τ γ * g p * (τ γ)⁻¹) ∧
          (∀ p v, b w p v ∈ su2) ∧
          (∀ γ, ∀ᵐ p ∂μ, ∀ v, b w (O γ p) (O γ v) =
            (τ γ : Matrix2) * b w p v * ((τ γ)⁻¹ : SU2).val) ∧
          (∀ᵐ p ∂μ, ∀ v, d₁ x p v =
            ρ (val x p) * A₀ p v - b w p v * ρ (val x p)) ∧
          (∀ᵐ p ∂μ, ∀ (hp : p ∈ K) (v : E), b w p v =
            ((g ⟨p,hp⟩).val * A₀ p v - d₁ x p v) * ((g ⟨p,hp⟩)⁻¹ : SU2).val) := by
  intro E e V jet B μ H d grad K Z X S Z₀ dir Q₀ q₃ V₃ field reg extend
    Y₀ G₀ val dx A fit curv M₂ en unit W ρ ψ hCoordinates d₁ b Γ O τ A₀
    Ad D₀ G₁ hLie a x w ha hx hw hfit
  obtain ⟨_, _, hMul, _, _, hUnit, hPure, hLieInverse, hGroup⟩ := hCoordinates
  have hxUnit : ∀ p : ↥K, Quaternion.normSq (val x p.val) = 1 := hx.1.2
  let g : ↥K → SU2 := fun p => ⟨ρ (val x p.val), (hUnit _).2 (hxUnit p)⟩
  have hgVal (p : ↥K) : (g p).val = ρ (val x p.val) := rfl
  -- On the closed ball the extension evaluates on its original continuous row.
  have hclosedValue (p : ↥K) :
      val x p.val = q₃ ((x 0).1 p) (fun i => (x i.succ).1 p) := by
    change q₃ (extend (x 0).1 p.val) (fun i => extend (x i.succ).1 p.val) = _
    simp only [extend, dite_eq_left p.property]
  have hvalCont : Continuous (fun p : ↥K => val x p.val) := by
    simpa only [hclosedValue] using
      continuousQuaternionRows (x 0).1 (x (0 : Fin 3).succ).1
        (x (1 : Fin 3).succ).1 (x (2 : Fin 3).succ).1
        (x 0).1.continuous (x (0 : Fin 3).succ).1.continuous
        (x (1 : Fin 3).succ).1.continuous (x (2 : Fin 3).succ).1.continuous
  have hgCont : Continuous g :=
    (ρ.continuous.comp hvalCont).subtype_mk _
  have hgEquiv (γ : Γ) (p q : ↥K) (hpq : q.val = O γ p.val) :
      g q = τ γ * g p * (τ γ)⁻¹ := by
    apply Subtype.ext
    exact physicalConjugation ρ ψ hMul hGroup (τ γ)
      (val x p.val) (val x q.val) (hx.2 γ p q hpq)
  have hwLie (p v : E) : b w p v ∈ su2 :=
    (hPure (field w p v)).2 rfl
  have hwEquiv (γ : Γ) :
      ∀ᵐ p ∂μ, ∀ v, b w (O γ p) (O γ v) =
        (τ γ : Matrix2) * b w p v * ((τ γ)⁻¹ : SU2).val := by
    filter_upwards [hw.2 γ] with p hp
    intro v
    exact physicalConjugation ρ ψ hMul hGroup (τ γ)
      (field w p v) (field w (O γ p) (O γ v)) (hp v)
  have hfield (y : V₃) (p v : E) :
      field y p v = ∑ j : Fin 3, v j • A y p j := by
    simpa [field, q₃, dir, A] using
      (weightedQuaternion (fun j => v j) (fun _ => 0) (fun i j => y i p 0 j))
  let δ := fun (p v : E) =>
    q₃ (dir (x 0).2 p v) (fun i => dir (x i.succ).2 p v)
  have hδ (p v : E) : δ p v = ∑ j : Fin 3, v j • dx x p j :=
    weightedQuaternion (fun j => v j) (fun j => (x 0).2 p 0 j)
      (fun i j => (x i.succ).2 p 0 j)
  -- Intersect the conull sets for the fitted basis equation and the source reading.
  have hmatrix : ∀ᵐ p ∂μ, ∀ v, d₁ x p v =
      ρ (val x p) * A₀ p v - b w p v * ρ (val x p) := by
    filter_upwards [hfit, ha] with p hp hpa
    intro v
    have hq : δ p v = val x p * field a p v - field w p v * val x p := by
      rw [hδ, hfield a, hfield w]
      exact sumGaugeEquation (fun j => v j) (val x p) (dx x p) (A a p) (A w p) hp
    change ρ (δ p v) = ρ (val x p) * A₀ p v - ρ (field w p v) * ρ (val x p)
    rw [hq, map_sub, hMul, hMul, hpa v, (hLieInverse _ (hLie p v)).1]
  refine ⟨g, hgCont, hgVal, hgEquiv, hwLie, hwEquiv, hmatrix, ?_⟩
  filter_upwards [hmatrix] with p hp
  intro hpK v
  let gp := g ⟨p, hpK⟩
  have hgp : gp.val = ρ (val x p) := rfl
  -- Solve the directional equation by right multiplication by the actual inverse.
  have hcancel : gp.val * (gp⁻¹ : SU2).val = 1 :=
    congrArg (fun k : SU2 => k.val) (mul_inv_cancel gp)
  change b w p v = (gp.val * A₀ p v - d₁ x p v) * (gp⁻¹ : SU2).val
  rw [hgp, hp, sub_sub_cancel, ← hgp, mul_assoc, hcancel, mul_one]

end KnotHolonomy.ProofExecution20261113.TheActualClosedJetGaugeGivesAContinuousEquivariantSU2MapAndBothPhysicalMatrixGaugeEquations
