import KnotHolonomy.ProofExecution20261113.OriginalRemovedSphereChartsBuildTheirSameNativeSU2Connection
import KnotHolonomy.ProofExecution20261113.OriginalFiniteDeckKeepsItsActualSpatialAndAdjointActions

noncomputable section
set_option autoImplicit false
open Set Filter MeasureTheory Matrix Bundle Manifold
open scoped _root_.Topology ContDiff Manifold ENNReal BigOperators InnerProductSpace Matrix Matrix.Norms.Elementwise

namespace KnotHolonomy.ProofExecution20261113.OriginalCyclicSphereQuotientKeepsItsSameAngularConnection

universe u

private def ExpectedActualType0 : Prop := (
  let X4 := RoundS4CyclicGeometry.S4
  let normal := fun p : X4 => Complex.mk (p.1 3) (p.1 4)
  let axis := RoundS4CyclicGeometry.axis
  ∀ θ p, normal (RoundS4CyclicGeometry.sphereRotate θ p) =
      Complex.exp ((θ : ℂ) * Complex.I) * normal p ∧
      (∀ j : Fin 3, (RoundS4CyclicGeometry.sphereRotate θ p).1 (Fin.castLE (by decide : 3 ≤ 5) j) =
        p.1 (Fin.castLE (by decide : 3 ≤ 5) j)) ∧ (p ∈ axis ↔ normal p = 0)
)

private def ExpectedActualType1 : Prop := (
  ∀ (ν : ℕ) [NeZero ν],
    let qN := fun z : ℂ => if z = 0 then 0 else z ^ ν / ((‖z‖ ^ (ν - 1) : ℝ) : ℂ)
    
    Continuous qN ∧ ContDiffOn ℝ ∞ qN ({0}ᶜ : Set ℂ) ∧ (∀ z, ‖qN z‖ = ‖z‖) ∧
    ∀ (r θ : ℝ), 0 < r →
      qN ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) =
        (r : ℂ) * Complex.exp ((ν : ℂ) * (θ : ℂ) * Complex.I)
)

private def ExpectedActualType2 : Prop := (
  ∀ (ν : ℕ) [NeZero ν],
    let angle := fun d : KnotHolonomy.ProofExecution20261113.OriginalFiniteDeckKeepsItsActualSpatialAndAdjointActions.DeckGroup ν => 2 * Real.pi * ((Multiplicative.toAdd d).val : ℝ) / (ν : ℝ)
    let qN := fun z : ℂ => if z = 0 then 0 else z ^ ν / ((‖z‖ ^ (ν - 1) : ℝ) : ℂ)
    
    Function.Surjective qN ∧
    ∀ z w, qN z = qN w ↔ ∃ d, w = Complex.exp ((angle d : ℂ) * Complex.I) * z
)

private def ExpectedActualType3 : Prop := (
  let X4 := RoundS4CyclicGeometry.S4
  let E := KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4
  let I := 𝓘(ℝ, E)
  let axis := RoundS4CyclicGeometry.axis
  let reg : Set X4 := axisᶜ
  ∀ (ν : ℕ) [NeZero ν],
    let angle := fun d : KnotHolonomy.ProofExecution20261113.OriginalFiniteDeckKeepsItsActualSpatialAndAdjointActions.DeckGroup ν => 2 * Real.pi * ((Multiplicative.toAdd d).val : ℝ) / (ν : ℝ)
    let move := fun d (p : X4) => RoundS4CyclicGeometry.sphereRotate (angle d) p
    
    (∀ p, move 1 p = p) ∧ (∀ d d' p, move (d' * d) p = move d' (move d p)) ∧
    (∀ p ∈ axis, ∀ d, move d p = p) ∧ (∀ p ∈ reg, ∀ d, move d p = p → d = 1) ∧
    ∀ d, ContMDiff I I ∞ (move d)
)

private def ExpectedActualType4 : Prop := (
  let X4 := RoundS4CyclicGeometry.S4
  let E := KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4
  let I := 𝓘(ℝ, E)
  let normal := fun p : X4 => Complex.mk (p.1 3) (p.1 4)
  let axis := RoundS4CyclicGeometry.axis
  let reg : Set X4 := axisᶜ
  ∀ (ν : ℕ) [NeZero ν],
    let angle := fun d : KnotHolonomy.ProofExecution20261113.OriginalFiniteDeckKeepsItsActualSpatialAndAdjointActions.DeckGroup ν => 2 * Real.pi * ((Multiplicative.toAdd d).val : ℝ) / (ν : ℝ)
    let move := fun d (p : X4) => RoundS4CyclicGeometry.sphereRotate (angle d) p
    let qN := fun z : ℂ => if z = 0 then 0 else z ^ ν / ((‖z‖ ^ (ν - 1) : ℝ) : ℂ)
    
    ∃ q : X4 → X4,
      (∀ p (j : Fin 3), (q p).1 (Fin.castLE (by decide : 3 ≤ 5) j) =
        p.1 (Fin.castLE (by decide : 3 ≤ 5) j)) ∧
      (∀ p, normal (q p) = qN (normal p)) ∧
      Topology.IsQuotientMap q ∧
      (∀ p ∈ axis, q p = p) ∧ (∀ p, q p ∈ axis ↔ p ∈ axis) ∧
      (∀ p p', q p = q p' ↔ ∃ d, p' = move d p) ∧
      ContMDiffOn I I ∞ q reg ∧
      ∃ R : Setoid X4, ∃ e : Quotient R ≃ₜ X4,
        (∀ p p', R.r p p' ↔ ∃ d, p' = move d p) ∧ ∀ p, e (Quotient.mk R p) = q p
)

private def ExpectedActualType5 : Prop := (
  let X4 := RoundS4CyclicGeometry.S4
  let normal := fun p : X4 => Complex.mk (p.1 3) (p.1 4)
  ∀ (ν : ℕ) [NeZero ν],
    let qN := fun z : ℂ => if z = 0 then 0 else z ^ ν / ((‖z‖ ^ (ν - 1) : ℝ) : ℂ)
    ∀ (q : X4 → X4),
    (∀ p (j : Fin 3), (q p).1 (Fin.castLE (by decide : 3 ≤ 5) j) =
      p.1 (Fin.castLE (by decide : 3 ≤ 5) j)) →
    (∀ p, normal (q p) = qN (normal p)) →
    
    ∀ (R : ℝ), 0 < R →
      let In := RoundS4CyclicGeometry.chartInfinity '' Metric.ball (0 : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) (R * (3 / 32))
      let Out := RoundS4CyclicGeometry.chartZero '' Metric.ball (0 : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) (32 / R)
      (∀ p, p ∈ In ↔ q p ∈ In) ∧ (∀ p, p ∈ Out ↔ q p ∈ Out)
)

private def ExpectedActualType6 : Prop := (
  let X4 := RoundS4CyclicGeometry.S4
  let E := KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4
  let I := 𝓘(ℝ, E)
  let normal := fun p : X4 => Complex.mk (p.1 3) (p.1 4)
  let axis := RoundS4CyclicGeometry.axis
  let reg : Set X4 := axisᶜ
  ∀ (ν : ℕ) [NeZero ν],
    let qN := fun z : ℂ => if z = 0 then 0 else z ^ ν / ((‖z‖ ^ (ν - 1) : ℝ) : ℂ)
    ∀ (q : X4 → X4),
    (∀ p (j : Fin 3), (q p).1 (Fin.castLE (by decide : 3 ≤ 5) j) =
      p.1 (Fin.castLE (by decide : 3 ≤ 5) j)) →
    (∀ p, normal (q p) = qN (normal p)) →
    let dAngle := fun (p : X4) (v : TangentSpace I p) => (mvfderiv I normal p v / normal p).im
    let argRow := fun (p : X4) (θ : ℝ) => normal p / (‖normal p‖ : ℂ) = Complex.exp ((θ : ℂ) * Complex.I)
    
    (∀ p ∈ reg, Function.Bijective (mfderiv I I q p) ∧ ∃ θ, argRow p θ) ∧
    (∀ p ∈ reg, ∀ θ, argRow p θ → argRow (q p) ((ν : ℝ) * θ)) ∧
    ∀ p ∈ reg, ∀ (v : TangentSpace I p),
      dAngle (q p) (mfderiv I I q p v) = (ν : ℝ) * dAngle p v
)

private def ExpectedActualType7 : Prop := (
  ∀ (ν : ℕ) [NeZero ν],
    let angle := fun d : KnotHolonomy.ProofExecution20261113.OriginalFiniteDeckKeepsItsActualSpatialAndAdjointActions.DeckGroup ν => 2 * Real.pi * ((Multiplicative.toAdd d).val : ℝ) / (ν : ℝ)
    ∀ ell : ℕ,
    let tau := fun d : KnotHolonomy.ProofExecution20261113.OriginalFiniteDeckKeepsItsActualSpatialAndAdjointActions.DeckGroup ν => KnotHolonomy.ProofExecution20261113.OriginalFiniteDeckKeepsItsActualSpatialAndAdjointActions.actualFiniteDeckLift ν ell d
    let K := fun θ : ℝ => KnotHolonomy.Dots.Development.SingularAnalysis.CompatibleCover.deckGauge ell (Circle.exp θ)
    let H := KnotHolonomy.Analysis.SU2AngularConnection.H
    
    (∀ θ, (K θ : KnotHolonomy.Analysis.SU2AngularConnection.Matrix2) =
      !![Complex.exp (-(ell : ℂ) * (θ : ℂ) * Complex.I),0;0,Complex.exp ((ell : ℂ) * (θ : ℂ) * Complex.I)]) ∧
    (∀ θ d, K (θ + angle d) = tau d * K θ) ∧
    (∀ θ, K (θ + 2 * Real.pi) = K θ) ∧
    ∀ θ, HasDerivAt (fun t => (K t : KnotHolonomy.Analysis.SU2AngularConnection.Matrix2)) ((-(ell : ℝ)) • ((K θ : KnotHolonomy.Analysis.SU2AngularConnection.Matrix2) * H)) θ
)

private def ExpectedActualType8 : Prop := (
  let X4 := RoundS4CyclicGeometry.S4
  let E := KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4
  let I := 𝓘(ℝ, E)
  let normal := fun p : X4 => Complex.mk (p.1 3) (p.1 4)
  let axis := RoundS4CyclicGeometry.axis
  let reg : Set X4 := axisᶜ
  ∀ (ν : ℕ) [NeZero ν],
    let angle := fun d : KnotHolonomy.ProofExecution20261113.OriginalFiniteDeckKeepsItsActualSpatialAndAdjointActions.DeckGroup ν => 2 * Real.pi * ((Multiplicative.toAdd d).val : ℝ) / (ν : ℝ)
    let move := fun d (p : X4) => RoundS4CyclicGeometry.sphereRotate (angle d) p
    let qN := fun z : ℂ => if z = 0 then 0 else z ^ ν / ((‖z‖ ^ (ν - 1) : ℝ) : ℂ)
    ∀ (q : X4 → X4),
    (∀ p (j : Fin 3), (q p).1 (Fin.castLE (by decide : 3 ≤ 5) j) =
      p.1 (Fin.castLE (by decide : 3 ≤ 5) j)) →
    (∀ p, normal (q p) = qN (normal p)) →
    let argRow := fun (p : X4) (θ : ℝ) => normal p / (‖normal p‖ : ℂ) = Complex.exp ((θ : ℂ) * Complex.I)
    ∀ ell : ℕ,
    let tau := fun d : KnotHolonomy.ProofExecution20261113.OriginalFiniteDeckKeepsItsActualSpatialAndAdjointActions.DeckGroup ν => KnotHolonomy.ProofExecution20261113.OriginalFiniteDeckKeepsItsActualSpatialAndAdjointActions.actualFiniteDeckLift ν ell d
    let K := fun θ : ℝ => KnotHolonomy.Dots.Development.SingularAnalysis.CompatibleCover.deckGauge ell (Circle.exp θ)
    ∀ W : Set X4, IsOpen W → (∀ p, p ∈ W ↔ q p ∈ W) →
    let Wr := W ∩ reg
    ∀ g : X4 → KnotHolonomy.Analysis.SU2BoundaryPlane.SU2,
      (∀ p ∈ Wr, ∀ d, g (move d p) = tau d * g p * (tau d)⁻¹) →
      (∀ a b : Fin 2, ContMDiffOn I 𝓘(ℝ,ℂ) ∞ (fun p => (g p : KnotHolonomy.Analysis.SU2AngularConnection.Matrix2) a b) Wr) →
      
      ∃ gDown : X4 → KnotHolonomy.Analysis.SU2BoundaryPlane.SU2,
        (∀ p ∈ Wr, ∀ θ, argRow p θ → gDown (q p) = (K θ)⁻¹ * g p * K θ) ∧
        ∀ a b : Fin 2, ContMDiffOn I 𝓘(ℝ,ℂ) ∞ (fun p => (gDown p : KnotHolonomy.Analysis.SU2AngularConnection.Matrix2) a b) Wr
)

private def ExpectedActualType9 : Prop := (
  let X4 := RoundS4CyclicGeometry.S4
  let E := KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4
  let I := 𝓘(ℝ, E)
  let normal := fun p : X4 => Complex.mk (p.1 3) (p.1 4)
  let axis := RoundS4CyclicGeometry.axis
  let reg : Set X4 := axisᶜ
  ∀ (ν : ℕ) [NeZero ν],
    let angle := fun d : KnotHolonomy.ProofExecution20261113.OriginalFiniteDeckKeepsItsActualSpatialAndAdjointActions.DeckGroup ν => 2 * Real.pi * ((Multiplicative.toAdd d).val : ℝ) / (ν : ℝ)
    let move := fun d (p : X4) => RoundS4CyclicGeometry.sphereRotate (angle d) p
    let qN := fun z : ℂ => if z = 0 then 0 else z ^ ν / ((‖z‖ ^ (ν - 1) : ℝ) : ℂ)
    ∀ (q : X4 → X4),
    (∀ p (j : Fin 3), (q p).1 (Fin.castLE (by decide : 3 ≤ 5) j) =
      p.1 (Fin.castLE (by decide : 3 ≤ 5) j)) →
    (∀ p, normal (q p) = qN (normal p)) →
    let dAngle := fun (p : X4) (v : TangentSpace I p) => (mvfderiv I normal p v / normal p).im
    let argRow := fun (p : X4) (θ : ℝ) => normal p / (‖normal p‖ : ℂ) = Complex.exp ((θ : ℂ) * Complex.I)
    ∀ ell : ℕ,
    let tau := fun d : KnotHolonomy.ProofExecution20261113.OriginalFiniteDeckKeepsItsActualSpatialAndAdjointActions.DeckGroup ν => KnotHolonomy.ProofExecution20261113.OriginalFiniteDeckKeepsItsActualSpatialAndAdjointActions.actualFiniteDeckLift ν ell d
    let K := fun θ : ℝ => KnotHolonomy.Dots.Development.SingularAnalysis.CompatibleCover.deckGauge ell (Circle.exp θ)
    let H := KnotHolonomy.Analysis.SU2AngularConnection.H
    ∀ W : Set X4, IsOpen W → (∀ p, p ∈ W ↔ q p ∈ W) →
    let Wr := W ∩ reg
    ∀ aForm : Fin 2 → Fin 2 → (p : X4) → TangentSpace I p →L[ℝ] ℂ,
      let up := fun p v => Matrix.of (fun a b => aForm a b p v)
      (∀ i j, ContMDiffOn I (I.prod 𝓘(ℝ,E →L[ℝ] ℂ)) ∞
        (fun p : X4 => (⟨p, aForm i j p⟩ :
          Bundle.TotalSpace (E →L[ℝ] ℂ) (fun p : X4 => TangentSpace I p →L[ℝ] ℂ))) Wr) →
      (∀ p ∈ Wr, ∀ d (v : TangentSpace I p),
        up (move d p) (mfderiv I I (move d) p v) = (tau d : KnotHolonomy.Analysis.SU2AngularConnection.Matrix2) * up p v * ((tau d)⁻¹ : KnotHolonomy.Analysis.SU2BoundaryPlane.SU2)) →
      
      ∃ aDown : Fin 2 → Fin 2 → (p : X4) → TangentSpace I p →L[ℝ] ℂ,
        let down := fun p v => Matrix.of (fun a b => aDown a b p v)
        (∀ i j, ContMDiffOn I (I.prod 𝓘(ℝ,E →L[ℝ] ℂ)) ∞
          (fun p : X4 => (⟨p, aDown i j p⟩ :
            Bundle.TotalSpace (E →L[ℝ] ℂ) (fun p : X4 => TangentSpace I p →L[ℝ] ℂ))) Wr) ∧
        ∀ p ∈ Wr, ∀ θ (v : TangentSpace I p), argRow p θ →
          down (q p) (mfderiv I I q p v) =
            ((K θ)⁻¹ : KnotHolonomy.Analysis.SU2BoundaryPlane.SU2) * up p v * (K θ : KnotHolonomy.Analysis.SU2AngularConnection.Matrix2) -
              (((ell : ℝ) / (ν : ℝ)) * dAngle (q p) (mfderiv I I q p v)) • H
)

private def ExpectedActualType10 : Prop := (
  let X4 := RoundS4CyclicGeometry.S4
  let normal := fun p : X4 => Complex.mk (p.1 3) (p.1 4)
  let axis := RoundS4CyclicGeometry.axis
  let reg : Set X4 := axisᶜ
  ∀ (ν : ℕ) [NeZero ν],
    let angle := fun d : KnotHolonomy.ProofExecution20261113.OriginalFiniteDeckKeepsItsActualSpatialAndAdjointActions.DeckGroup ν => 2 * Real.pi * ((Multiplicative.toAdd d).val : ℝ) / (ν : ℝ)
    let move := fun d (p : X4) => RoundS4CyclicGeometry.sphereRotate (angle d) p
    let qN := fun z : ℂ => if z = 0 then 0 else z ^ ν / ((‖z‖ ^ (ν - 1) : ℝ) : ℂ)
    ∀ (q : X4 → X4),
    (∀ p (j : Fin 3), (q p).1 (Fin.castLE (by decide : 3 ≤ 5) j) =
      p.1 (Fin.castLE (by decide : 3 ≤ 5) j)) →
    (∀ p, normal (q p) = qN (normal p)) →
    let argRow := fun (p : X4) (θ : ℝ) => normal p / (‖normal p‖ : ℂ) = Complex.exp ((θ : ℂ) * Complex.I)
    ∀ ell : ℕ,
    let tau := fun d : KnotHolonomy.ProofExecution20261113.OriginalFiniteDeckKeepsItsActualSpatialAndAdjointActions.DeckGroup ν => KnotHolonomy.ProofExecution20261113.OriginalFiniteDeckKeepsItsActualSpatialAndAdjointActions.actualFiniteDeckLift ν ell d
    let K := fun θ : ℝ => KnotHolonomy.Dots.Development.SingularAnalysis.CompatibleCover.deckGauge ell (Circle.exp θ)
    ∀ W : Set X4, IsOpen W → (∀ p, p ∈ W ↔ q p ∈ W) →
    let Wr := W ∩ reg
    ∀ g : X4 → KnotHolonomy.Analysis.SU2BoundaryPlane.SU2,
      (∀ p ∈ Wr, ∀ d, g (move d p) = tau d * g p * (tau d)⁻¹) →
      
      ContinuousOn g W →
      (∀ p ∈ W ∩ axis, (g p : KnotHolonomy.Analysis.SU2AngularConnection.Matrix2) 0 1 = 0 ∧ (g p : KnotHolonomy.Analysis.SU2AngularConnection.Matrix2) 1 0 = 0) →
      ∀ gDown : X4 → KnotHolonomy.Analysis.SU2BoundaryPlane.SU2,
        (∀ p ∈ Wr, ∀ θ, argRow p θ → gDown (q p) = (K θ)⁻¹ * g p * K θ) →
      ∃ gCont : X4 → KnotHolonomy.Analysis.SU2BoundaryPlane.SU2, ContinuousOn gCont W ∧ (∀ p ∈ Wr, gCont p = gDown p) ∧
        ∀ p ∈ W ∩ axis, gCont p = g p
)

private def ExpectedActualType11 : Prop := (
  let X4 := RoundS4CyclicGeometry.S4
  let normal := fun p : X4 => Complex.mk (p.1 3) (p.1 4)
  ∀ (ν : ℕ) [NeZero ν],
    let qN := fun z : ℂ => if z = 0 then 0 else z ^ ν / ((‖z‖ ^ (ν - 1) : ℝ) : ℂ)
    ∀ (q : X4 → X4),
    (∀ p (j : Fin 3), (q p).1 (Fin.castLE (by decide : 3 ≤ 5) j) =
      p.1 (Fin.castLE (by decide : 3 ≤ 5) j)) →
    (∀ p, normal (q p) = qN (normal p)) →
    
      ∀ (R : ℝ), 0 < R →
        let S := Metric.sphere (0 : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) 1
        let refPt := fun θ : S => RoundS4CyclicGeometry.chartInfinity (R • θ.1)
        ∃ qLink : S → S, Topology.IsQuotientMap qLink ∧
          (∀ θ, refPt (qLink θ) = q (refPt θ)) ∧
          ∀ θ, KnotHolonomy.FullContracts20261013.ASDGeometry.normalProjection θ.1 = 0 → qLink θ = θ
)


open RoundS4CyclicGeometry
open OriginalFiniteDeckKeepsItsActualSpatialAndAdjointActions
  (DeckGroup actualFiniteDeckLift the_same_original_finite_deck_keeps_its_actual_spatial_and_adjoint_actions)
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Analysis.SU2BoundaryPlane (SU2)
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2 H)
open KnotHolonomy.Dots.Development.SingularAnalysis.CompatibleCover (deckGauge deckGauge_mul deckGauge_one)
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false

private abbrev I := 𝓘(ℝ, E4)
private abbrev I5 := 𝓘(ℝ, E5)
private abbrev regular : Set S4 := axisᶜ
private abbrev phase (θ : ℝ) : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
private abbrev angle (ν : ℕ) (d : DeckGroup ν) : ℝ :=
  2 * Real.pi * ((Multiplicative.toAdd d).val : ℝ) / ν
private abbrev deckCircle (ν : ℕ) (d : DeckGroup ν) : Circle := Circle.exp (angle ν d)
private abbrev move (ν : ℕ) (d : DeckGroup ν) (p : S4) := sphereRotate (angle ν d) p
private abbrev tangentIndex (j : Fin 3) : Fin 5 := Fin.castLE (by decide : 3 ≤ 5) j
private abbrev normal5 (x : E5) : ℂ := Complex.mk (x 3) (x 4)
private abbrev normal (p : S4) : ℂ := normal5 p.1
private abbrev qN (ν : ℕ) (z : ℂ) : ℂ :=
  if z = 0 then 0 else z ^ ν / ((‖z‖ ^ (ν - 1) : ℝ) : ℂ)

private theorem phase_mul (θ φ : ℝ) : phase (θ + φ) = phase θ * phase φ := by
  unfold phase
  rw [Complex.ofReal_add, add_mul, Complex.exp_add]

private theorem phase_pow (ν : ℕ) (θ : ℝ) : phase (ν * θ) = phase θ ^ ν := by
  unfold phase
  rw [← Complex.exp_nat_mul, Complex.ofReal_mul, Complex.ofReal_natCast, mul_assoc]

private theorem norm_phase (θ : ℝ) : ‖phase θ‖ = 1 := by
  rw [Complex.norm_exp]
  simp

private theorem polar_read (z : ℂ) : (‖z‖ : ℂ) * phase z.arg = z :=
  Complex.norm_mul_exp_arg_mul_I z

private theorem normal_zero (p : S4) : p ∈ axis ↔ normal p = 0 := by
  change (p.1 3 = 0 ∧ p.1 4 = 0) ↔ Complex.mk (p.1 3) (p.1 4) = 0
  rw [Complex.ext_iff]
  rfl

private theorem normal_rotate (θ : ℝ) (p : S4) :
    normal (sphereRotate θ p) = phase θ * normal p := by
  apply Complex.ext <;> simp [sphereRotate_value, ambientRotate, Complex.exp_mul_I, Complex.mul_re, Complex.mul_im,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin, mul_comm, add_comm]

private theorem tangent_rotate (θ : ℝ) (p : S4) (j : Fin 3) :
    (sphereRotate θ p).1 (tangentIndex j) = p.1 (tangentIndex j) := by
  fin_cases j <;> rfl

private theorem sphere_ext {p q : S4} (ht : ∀ j, p.1 (tangentIndex j) = q.1 (tangentIndex j))
    (hn : normal p = normal q) : p = q := by
  apply Subtype.ext
  ext i
  fin_cases i
  · exact ht 0
  · exact ht 1
  · exact ht 2
  · exact congrArg Complex.re hn
  · exact congrArg Complex.im hn

theorem the_actual_sphere_rotation_keeps_the_tangential_and_normal_coordinates :
    ExpectedActualType0 := by
  dsimp only [ExpectedActualType0]
  intro θ p
  exact ⟨normal_rotate θ p, tangent_rotate θ p, normal_zero p⟩

private theorem norm_qN (ν : ℕ) [NeZero ν] (z : ℂ) : ‖qN ν z‖ = ‖z‖ := by
  by_cases hz : z = 0
  · simp [hz]
  have hn : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hpow : 0 < ‖z‖ ^ (ν - 1) := pow_pos hn _
  rw [qN, ite_eq_right hz, norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpow]
  apply (div_eq_iff hpow.ne').2
  rw [← pow_succ', Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr (NeZero.ne ν))]

private theorem qN_polar (ν : ℕ) [NeZero ν] (r θ : ℝ) (hr : 0 < r) :
    qN ν ((r : ℂ) * phase θ) = (r : ℂ) * phase ((ν : ℝ) * θ) := by
  have hn : ‖(r : ℂ) * phase θ‖ = r := by simp [Complex.norm_real, abs_of_pos hr]
  have hz : (r : ℂ) * phase θ ≠ 0 := norm_pos_iff.mp (hn.symm ▸ hr)
  have hd : ((r ^ (ν - 1) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (pow_pos hr (ν - 1)).ne'
  rw [qN, ite_eq_right hz, hn, mul_pow, phase_pow]
  apply (div_eq_iff hd).2
  rw [Complex.ofReal_pow]
  have hv : ν - 1 + 1 = ν := Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr (NeZero.ne ν))
  have hrp : (r : ℂ) ^ ν = (r : ℂ) * (r : ℂ) ^ (ν - 1) := by
    calc
      _ = (r : ℂ) ^ (ν - 1 + 1) := congrArg ((r : ℂ) ^ ·) hv.symm
      _ = _ := pow_succ' _ _
  rw [hrp]
  ring

private theorem qN_smooth (ν : ℕ) : ContDiffOn ℝ ∞ (qN ν) ({0}ᶜ : Set ℂ) := by
  have hnorm : ContDiffOn ℝ ∞ (fun z : ℂ => ‖z‖) ({0}ᶜ : Set ℂ) :=
    fun z hz => (contDiffAt_norm ℝ (by simpa using hz)).contDiffWithinAt
  have hd : ContDiffOn ℝ ∞ (fun z : ℂ => (‖z‖ ^ (ν - 1))⁻¹) ({0}ᶜ : Set ℂ) :=
    (hnorm.pow (ν - 1)).inv (fun z hz => (pow_pos (norm_pos_iff.mpr (by simpa using hz)) _).ne')
  have hp : ContDiffOn ℝ ∞ (fun z : ℂ => z ^ ν) ({0}ᶜ : Set ℂ) := (contDiff_id.pow ν).contDiffOn
  have hm := hp.mul (Complex.ofRealCLM.contDiff.comp_contDiffOn hd)
  apply hm.congr
  intro z hz
  simp only [qN, ite_eq_right (show z ≠ 0 by simpa using hz), div_eq_mul_inv,
    Function.comp_def, Complex.ofRealCLM_apply, Complex.ofReal_inv]

private theorem qN_cont (ν : ℕ) [NeZero ν] : Continuous (qN ν) := by
  rw [continuous_iff_continuousAt]
  intro z
  by_cases hz : z = 0
  · subst z
    change Tendsto (qN ν) (𝓝 (0 : ℂ)) (𝓝 (qN ν 0))
    have hzero : qN ν 0 = 0 := ite_eq_left rfl
    rw [hzero, tendsto_zero_iff_norm_tendsto_zero]
    simp only [norm_qN]
    have ht : Tendsto (fun z : ℂ => ‖z‖) (𝓝 0) (𝓝 ‖(0 : ℂ)‖) := continuous_norm.continuousAt
    rwa [norm_zero] at ht
  · exact ((qN_smooth ν).contDiffAt (isOpen_compl_singleton.mem_nhds (by simpa using hz))).continuousAt

theorem the_actual_radial_power_keeps_the_same_radius_and_multiplies_the_angle :
    ExpectedActualType1 := by
  dsimp only [ExpectedActualType1]
  intro ν _
  refine ⟨qN_cont ν, qN_smooth ν, norm_qN ν, ?_⟩
  simpa only [phase, Complex.ofReal_mul, Complex.ofReal_natCast] using qN_polar ν

private theorem qN_surjective (ν : ℕ) [NeZero ν] : Function.Surjective (qN ν) := by
  intro z
  by_cases hz : z = 0
  · exact ⟨0, by simp [hz]⟩
  have hν : (ν : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne ν
  refine ⟨(‖z‖ : ℂ) * phase (z.arg / ν), ?_⟩
  rw [qN_polar ν _ _ (norm_pos_iff.mpr hz), mul_div_cancel₀ _ hν, polar_read]

private theorem deckCircle_value (ν : ℕ) (d : DeckGroup ν) :
    deckCircle ν d = ASDAdjoint.deckCircle ν (Int.ofNat (Multiplicative.toAdd d).val) := by
  rfl

private theorem deckCircle_facts (ν : ℕ) [NeZero ν] :
    Function.Injective (deckCircle ν) ∧ ∀ c : Circle, (∃ d, deckCircle ν d = c) ↔ c ^ ν = 1 := by
  obtain ⟨_, _, hi, hr, _⟩ :=
    the_same_original_finite_deck_keeps_its_actual_spatial_and_adjoint_actions ν 1
  simpa only [← deckCircle_value] using And.intro hi hr

private theorem deckCircle_pow (ν : ℕ) [NeZero ν] (d : DeckGroup ν) :
    phase (angle ν d) ^ ν = 1 := by
  have hc := ((deckCircle_facts ν).2 (deckCircle ν d)).mp ⟨d, rfl⟩
  simpa only [phase, deckCircle, Circle.coe_exp, Circle.coe_pow, Circle.coe_one] using congrArg (fun c : Circle => (c : ℂ)) hc

private theorem qN_fibers (ν : ℕ) [NeZero ν] (z w : ℂ) :
    qN ν z = qN ν w ↔ ∃ d : DeckGroup ν, w = phase (angle ν d) * z := by
  constructor
  · intro h
    have hn : ‖w‖ = ‖z‖ := by rw [← norm_qN ν w, ← norm_qN ν z, h]
    by_cases hz : z = 0
    · subst z
      have hw : w = 0 := norm_eq_zero.mp (hn.trans norm_zero)
      exact ⟨1, by simp [hw]⟩
    have hw : w ≠ 0 := norm_pos_iff.mp (hn.symm ▸ norm_pos_iff.mpr hz)
    have hv : ‖w / z‖ = 1 := by rw [norm_div, hn, div_self (norm_ne_zero_iff.mpr hz)]
    let c : Circle := ⟨w / z, mem_sphere_zero_iff_norm.mpr hv⟩
    have he : z ^ ν = w ^ ν := by
      simp only [qN, ite_eq_right hz, ite_eq_right hw, hn] at h
      exact (div_left_inj' (by exact_mod_cast (pow_pos (norm_pos_iff.mpr hz) (ν - 1)).ne')).mp h
    have hc : c ^ ν = 1 := by
      apply Subtype.ext
      change (w / z) ^ ν = 1
      rw [div_pow, ← he, div_self (pow_ne_zero _ hz)]
    obtain ⟨d, hd⟩ := ((deckCircle_facts ν).2 c).mpr hc
    refine ⟨d, ?_⟩
    have hh : phase (angle ν d) = w / z := congrArg (fun c : Circle => (c : ℂ)) hd
    rw [hh, div_mul_cancel₀ _ hz]
  · rintro ⟨d, rfl⟩
    by_cases hz : z = 0
    · simp [hz]
    have hp : phase (angle ν d) ≠ 0 := Complex.exp_ne_zero _
    simp only [qN, ite_eq_right hz, ite_eq_right (mul_ne_zero hp hz), norm_mul, norm_phase, one_mul, mul_pow,
      deckCircle_pow ν d]

theorem the_actual_radial_power_fibers_are_the_same_divided_angle_orbits :
    ExpectedActualType2 := by
  dsimp only [ExpectedActualType2]
  intro ν _
  exact ⟨qN_surjective ν, qN_fibers ν⟩

private theorem deckGauge_one_injective : Function.Injective (deckGauge 1) := by
  intro c d h
  have he := congrArg (fun M : SU2 => (M : Matrix2) 1 1) h
  apply Subtype.ext
  change ((Dots.Development.SingularAnalysis.CompatibleCover.circleDiagonal ((c ^ 1)⁻¹) : SU2) : Matrix2) 1 1 =
    ((Dots.Development.SingularAnalysis.CompatibleCover.circleDiagonal ((d ^ 1)⁻¹) : SU2) : Matrix2) 1 1 at he
  simpa [Dots.Development.SingularAnalysis.CompatibleCover.circleDiagonal_coe] using he

private theorem deckCircle_one (ν : ℕ) [NeZero ν] : deckCircle ν 1 = 1 := by
  apply deckGauge_one_injective
  have h := Classical.choose_spec
    (the_same_original_finite_deck_keeps_its_actual_spatial_and_adjoint_actions ν 1)
  simpa only [deckCircle_value, actualFiniteDeckLift, deckGauge_one] using h.2.2.2.2.2.2.1

private theorem deckCircle_mul (ν : ℕ) [NeZero ν] (d d' : DeckGroup ν) :
    deckCircle ν (d * d') = deckCircle ν d * deckCircle ν d' := by
  apply deckGauge_one_injective
  have h := Classical.choose_spec
    (the_same_original_finite_deck_keeps_its_actual_spatial_and_adjoint_actions ν 1)
  simpa only [deckGauge_mul, deckCircle_value, actualFiniteDeckLift] using
    h.2.2.2.2.2.2.2.1 d d'

private theorem move_one (ν : ℕ) [NeZero ν] (p : S4) : move ν 1 p = p := by
  apply sphere_ext (tangent_rotate _ p)
  have h : phase (angle ν 1) = 1 := congrArg (fun c : Circle => (c : ℂ)) (deckCircle_one ν)
  rw [normal_rotate, h, one_mul]

private theorem move_mul (ν : ℕ) [NeZero ν] (d d' : DeckGroup ν) (p : S4) :
    move ν (d' * d) p = move ν d' (move ν d p) := by
  apply sphere_ext (fun j => (tangent_rotate _ p j).trans
    ((tangent_rotate _ (move ν d p) j).trans (tangent_rotate _ p j)).symm)
  have h : phase (angle ν (d' * d)) = phase (angle ν d') * phase (angle ν d) :=
    congrArg (fun c : Circle => (c : ℂ)) (deckCircle_mul ν d' d)
  simp only [move, normal_rotate, h, mul_assoc]

private theorem move_axis (ν : ℕ) (d : DeckGroup ν) {p : S4} (hp : p ∈ axis) :
    move ν d p = p :=
  axis_fixed _ p hp

private theorem move_free (ν : ℕ) [NeZero ν] (d : DeckGroup ν) {p : S4}
    (hp : p ∈ regular) (he : move ν d p = p) : d = 1 := by
  have hn : normal p ≠ 0 := fun hz => hp ((normal_zero p).mpr hz)
  have h := congrArg normal he
  rw [normal_rotate] at h
  apply (deckCircle_facts ν).1
  rw [deckCircle_one]
  apply Subtype.ext
  change phase (angle ν d) = 1
  apply mul_right_cancel₀ hn
  simpa only [one_mul] using h

theorem the_actual_sphere_deck_action_has_its_native_group_laws_and_fixed_axis :
    ExpectedActualType3 := by
  dsimp only [ExpectedActualType3]
  intro ν _
  exact ⟨move_one ν, move_mul ν, fun _ hp d => move_axis ν d hp,
    fun _ hp d he => move_free ν d hp he, fun d => sphereRotate_smooth (angle ν d)⟩


private theorem sq_norm_complex (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  ring

private abbrev normal4 (x : E4) : ℂ := Complex.mk (x 2) (x 3)
private def replace4 (x : E4) (z : ℂ) : E4 := !₂[x 0, x 1, z.re, z.im]
private def replace5 (x : E5) (z : ℂ) : E5 := !₂[x 0, x 1, x 2, z.re, z.im]

private theorem normal_replace4 (x : E4) (z : ℂ) : normal4 (replace4 x z) = z := by
  apply Complex.ext <;> rfl

private theorem normal_replace5 (x : E5) (z : ℂ) : normal5 (replace5 x z) = z := by
  apply Complex.ext <;> rfl

private theorem replace4_self (x : E4) : replace4 x (normal4 x) = x := by
  ext i
  fin_cases i <;> rfl

private theorem replace5_self (x : E5) : replace5 x (normal5 x) = x := by
  ext i
  fin_cases i <;> rfl

private theorem replace4_replace4 (x : E4) (z w : ℂ) :
    replace4 (replace4 x z) w = replace4 x w := by
  ext i
  fin_cases i <;> rfl

private theorem replace5_replace5 (x : E5) (z w : ℂ) :
    replace5 (replace5 x z) w = replace5 x w := by
  ext i
  fin_cases i <;> rfl

private theorem norm_replace4 {x : E4} {z : ℂ} (h : ‖z‖ = ‖normal4 x‖) :
    ‖replace4 x z‖ = ‖x‖ := by
  have he := congrArg (fun r : ℝ => r ^ 2) h
  simp only [sq_norm_complex, normal4] at he
  have hs : ‖replace4 x z‖ ^ 2 = ‖x‖ ^ 2 := by
    simp only [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ, Fin.sum_univ_zero,
      replace4, Matrix.cons_val_zero, Matrix.cons_val_succ]
    norm_num
    linarith only [he]
  nlinarith [norm_nonneg (replace4 x z), norm_nonneg x]

private theorem norm_replace5 {x : E5} {z : ℂ} (h : ‖z‖ = ‖normal5 x‖) :
    ‖replace5 x z‖ = ‖x‖ := by
  have he := congrArg (fun r : ℝ => r ^ 2) h
  simp only [sq_norm_complex, normal5] at he
  have hs : ‖replace5 x z‖ ^ 2 = ‖x‖ ^ 2 := by
    simp only [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ, Fin.sum_univ_zero,
      replace5, Matrix.cons_val_zero, Matrix.cons_val_succ]
    norm_num
    linarith only [he]
  nlinarith [norm_nonneg (replace5 x z), norm_nonneg x]

private def normal4L : E4 →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp (PiLp.proj 2 (fun _ : Fin 4 => ℝ) 2) +
    Complex.I • (Complex.ofRealCLM.comp (PiLp.proj 2 (fun _ : Fin 4 => ℝ) 3))

private def normal5L : E5 →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp (PiLp.proj 2 (fun _ : Fin 5 => ℝ) 3) +
    Complex.I • (Complex.ofRealCLM.comp (PiLp.proj 2 (fun _ : Fin 5 => ℝ) 4))

private theorem normal4L_apply (x : E4) : normal4L x = normal4 x := by
  apply Complex.ext <;> simp [normal4L, Complex.mul_re, Complex.mul_im]

private theorem normal5L_apply (x : E5) : normal5L x = normal5 x := by
  apply Complex.ext <;> simp [normal5L, Complex.mul_re, Complex.mul_im]

private theorem normal_smooth : ContMDiff I 𝓘(ℝ, ℂ) ∞ normal := by
  have h := normal5L.contDiff.contMDiff.comp
    (contMDiff_coe_sphere : ContMDiff I I5 ∞ ((↑) : S4 → E5))
  simpa only [Function.comp_def, normal5L_apply] using h

private theorem regular_open : IsOpen regular := by
  have he : regular = normal ⁻¹' ({0}ᶜ : Set ℂ) := by
    ext p
    change p ∉ axis ↔ normal p ∈ ({0}ᶜ : Set ℂ)
    simp [normal_zero]
  rw [he]
  exact isOpen_compl_singleton.preimage normal_smooth.continuous

private abbrev q4 (ν : ℕ) (x : E4) : E4 := replace4 x (qN ν (normal4 x))
private abbrev q5 (ν : ℕ) (x : E5) : E5 := replace5 x (qN ν (normal5 x))

private theorem q4_norm (ν : ℕ) [NeZero ν] (x : E4) : ‖q4 ν x‖ = ‖x‖ :=
  norm_replace4 (norm_qN ν (normal4 x))

private theorem q4_surj (ν : ℕ) [NeZero ν] : Function.Surjective (q4 ν) := by
  intro x
  obtain ⟨z, hz⟩ := qN_surjective ν (normal4 x)
  refine ⟨replace4 x z, ?_⟩
  simp only [q4, normal_replace4, hz, replace4_replace4, replace4_self]

private theorem replace4_contDiffAt {f : E4 → ℂ} {x : E4} (hf : ContDiffAt ℝ ∞ f x) :
    ContDiffAt ℝ ∞ (fun y => replace4 y (f y)) x := by
  apply (contDiffAt_piLp 2).2
  intro i
  fin_cases i
  · exact (PiLp.proj 2 (fun _ : Fin 4 => ℝ) 0 : E4 →L[ℝ] ℝ).contDiff.contDiffAt
  · exact (PiLp.proj 2 (fun _ : Fin 4 => ℝ) 1 : E4 →L[ℝ] ℝ).contDiff.contDiffAt
  · exact Complex.reCLM.contDiff.contDiffAt.comp x hf
  · exact Complex.imCLM.contDiff.contDiffAt.comp x hf

private theorem q4_smooth_at (ν : ℕ) {x : E4} (hx : normal4 x ≠ 0) :
    ContDiffAt ℝ ∞ (q4 ν) x := by
  apply replace4_contDiffAt
  have hq := (qN_smooth ν).contDiffAt (isOpen_compl_singleton.mem_nhds (by simpa using hx))
  have hs : ContDiffAt ℝ ∞ normal4 x := by rw [← funext normal4L_apply]; exact normal4L.contDiff.contDiffAt
  exact hq.comp x hs

private def qSphere (ν : ℕ) [NeZero ν] (p : S4) : S4 :=
  ⟨q5 ν p.1, mem_sphere_zero_iff_norm.mpr
    ((norm_replace5 (norm_qN ν (normal p))).trans (mem_sphere_zero_iff_norm.mp p.2))⟩

private theorem qSphere_tangential (ν : ℕ) [NeZero ν] (p : S4) (j : Fin 3) :
    (qSphere ν p).1 (tangentIndex j) = p.1 (tangentIndex j) := by
  fin_cases j <;> rfl

private theorem qSphere_normal (ν : ℕ) [NeZero ν] (p : S4) :
    normal (qSphere ν p) = qN ν (normal p) :=
  normal_replace5 _ _

private theorem qSphere_unique (ν : ℕ) [NeZero ν] {q : S4 → S4}
    (ht : ∀ p j, (q p).1 (tangentIndex j) = p.1 (tangentIndex j))
    (hn : ∀ p, normal (q p) = qN ν (normal p)) : q = qSphere ν :=
  funext fun p => sphere_ext (fun j => (ht p j).trans (qSphere_tangential ν p j).symm)
    ((hn p).trans (qSphere_normal ν p).symm)

private theorem qSphere_axis {ν : ℕ} [NeZero ν] {p : S4} (hp : p ∈ axis) : qSphere ν p = p := by
  apply sphere_ext (qSphere_tangential ν p)
  rw [qSphere_normal, (normal_zero p).mp hp]
  simp [qN]

private theorem qSphere_axis_iff (ν : ℕ) [NeZero ν] (p : S4) :
    qSphere ν p ∈ axis ↔ p ∈ axis := by
  rw [normal_zero, normal_zero, qSphere_normal]
  exact (norm_eq_zero.symm.trans ((congrArg (· = (0 : ℝ)) (norm_qN ν (normal p))).to_iff)).trans norm_eq_zero

private theorem qSphere_regular_iff (ν : ℕ) [NeZero ν] (p : S4) :
    qSphere ν p ∈ regular ↔ p ∈ regular :=
  not_congr (qSphere_axis_iff ν p)

private theorem qSphere_cont (ν : ℕ) [NeZero ν] : Continuous (qSphere ν) := by
  apply Continuous.subtype_mk
  have hf : Continuous (fun x : E5 => q5 ν x) := by
    apply (PiLp.continuous_toLp 2 (fun _ : Fin 5 => ℝ)).comp
    apply continuous_pi
    intro i
    have hn : Continuous normal5 := by
      rw [← funext normal5L_apply]; exact normal5L.continuous
    have hq := (qN_cont ν).comp hn
    fin_cases i
    · exact (PiLp.proj 2 (fun _ : Fin 5 => ℝ) 0 : E5 →L[ℝ] ℝ).continuous
    · exact (PiLp.proj 2 (fun _ : Fin 5 => ℝ) 1 : E5 →L[ℝ] ℝ).continuous
    · exact (PiLp.proj 2 (fun _ : Fin 5 => ℝ) 2 : E5 →L[ℝ] ℝ).continuous
    · exact Complex.continuous_re.comp hq
    · exact Complex.continuous_im.comp hq
  exact hf.comp continuous_subtype_val

private theorem qSphere_surj (ν : ℕ) [NeZero ν] : Function.Surjective (qSphere ν) := by
  intro p
  obtain ⟨z, hz⟩ := qN_surjective ν (normal p)
  have hn : ‖z‖ = ‖normal p‖ := by rw [← norm_qN ν z, hz]
  let u : S4 := ⟨replace5 p.1 z, mem_sphere_zero_iff_norm.mpr
    ((norm_replace5 hn).trans (mem_sphere_zero_iff_norm.mp p.2))⟩
  refine ⟨u, Subtype.ext ?_⟩
  change replace5 (replace5 p.1 z) (qN ν (normal5 (replace5 p.1 z))) = p.1
  rw [normal_replace5, hz, replace5_replace5, replace5_self]

private theorem qSphere_quotient (ν : ℕ) [NeZero ν] : Topology.IsQuotientMap (qSphere ν) :=
  (qSphere_cont ν).isClosedMap.isQuotientMap (qSphere_cont ν) (qSphere_surj ν)

private theorem qSphere_fibers (ν : ℕ) [NeZero ν] (p p' : S4) :
    qSphere ν p = qSphere ν p' ↔ ∃ d : DeckGroup ν, p' = move ν d p := by
  constructor
  · intro he
    have hn := congrArg normal he
    rw [qSphere_normal, qSphere_normal] at hn
    obtain ⟨d, hd⟩ := (qN_fibers ν (normal p) (normal p')).mp hn
    refine ⟨d, sphere_ext ?_ ?_⟩
    · intro j
      calc
        p'.1 (tangentIndex j) = (qSphere ν p').1 (tangentIndex j) :=
          (qSphere_tangential ν p' j).symm
        _ = (qSphere ν p).1 (tangentIndex j) := congrArg (fun s : S4 => s.1 (tangentIndex j)) he.symm
        _ = p.1 (tangentIndex j) := qSphere_tangential ν p j
        _ = (move ν d p).1 (tangentIndex j) := (tangent_rotate _ p j).symm
    · exact hd.trans (normal_rotate _ p).symm
  · rintro ⟨d, rfl⟩
    apply sphere_ext
    · intro j
      rw [qSphere_tangential, qSphere_tangential, tangent_rotate]
    · rw [qSphere_normal, qSphere_normal]
      exact (qN_fibers ν _ _).mpr ⟨d, normal_rotate _ _⟩

private theorem qSphere_move (ν : ℕ) [NeZero ν] (d : DeckGroup ν) (p : S4) :
    qSphere ν (move ν d p) = qSphere ν p :=
  ((qSphere_fibers ν p (move ν d p)).mpr ⟨d, rfl⟩).symm

private abbrev chartMap (i : Bool) : E4 → S4 := if i then chartInfinity else chartZero
private abbrev chartRead (i : Bool) : OpenPartialHomeomorph S4 E4 :=
  if i then chartInfinityOPH else chartZeroOPH
private abbrev window (R : ℝ) (i : Bool) : Set E4 :=
  if i then Metric.ball 0 (R * (3 / 32)) else Metric.ball 0 (32 / R)
private abbrev chartSet (R : ℝ) (i : Bool) : Set S4 := chartMap i '' window R i

private theorem chartRead_left (i : Bool) {p : S4} (hp : p ∈ (chartRead i).source) :
    chartMap i (chartRead i p) = p := by
  cases i
  · exact chartZero_leftInverse p ((chartZero_source p).mp hp)
  · exact chartInfinity_leftInverse p ((chartInfinity_source p).mp hp)

private theorem chartRead_right (i : Bool) (x : E4) : chartRead i (chartMap i x) = x :=
  Bool.rec (chartZero_inverse x) (chartInfinity_inverse x) i

private theorem chart_source_mem (i : Bool) (x : E4) : chartMap i x ∈ (chartRead i).source := by
  cases i
  · change chartZero x ∈ chartZeroOPH.source
    rw [← chartZeroOPH_inverse_literal]
    exact chartZeroOPH.map_target (by rw [chartZero_target]; trivial)
  · change chartInfinity x ∈ chartInfinityOPH.source
    rw [← chartInfinityOPH_inverse_literal]
    exact chartInfinityOPH.map_target (by rw [chartInfinity_target]; trivial)

private theorem chartRead_smooth (i : Bool) :
    ContMDiffOn I I ∞ (chartRead i) (chartRead i).source :=
  Bool.rec chartZeroOPH_smooth chartInfinityOPH_smooth i

private theorem chartMap_smooth (i : Bool) : ContMDiff I I ∞ (chartMap i) :=
  Bool.rec chartZero_smooth chartInfinity_smooth i

private theorem chart_cover (p : S4) : ∃ i : Bool, p ∈ (chartRead i).source := by
  open OriginalRemovedSphereChartsBuildTheirSameNativeSU2Connection in
  have h := the_actual_sphere_balls_cover_and_index_the_same_points 1 zero_lt_one
  have he : chartSet 1 false ∪ chartSet 1 true = univ := h.2.2.1
  have hp : p ∈ chartSet 1 false ∪ chartSet 1 true := by
    rw [he]
    trivial
  rcases hp with ⟨x, _, rfl⟩ | ⟨x, _, rfl⟩
  · exact ⟨false, chart_source_mem false x⟩
  · exact ⟨true, chart_source_mem true x⟩

private theorem normal_chart (i : Bool) (x : E4) :
    normal (chartMap i x) = ((2 / (1 + ‖x‖ ^ 2) : ℝ) : ℂ) * normal4 x := by
  let c : ℝ := 2 / (1 + ‖x‖ ^ 2)
  change normal (chartMap i x) = (c : ℂ) * normal4 x
  have hr : ((c : ℂ) * normal4 x).re = c * x 2 := by
    simp [Complex.mul_re]
  have hi : ((c : ℂ) * normal4 x).im = c * x 3 := by
    simp [Complex.mul_im]
  cases i <;> apply Complex.ext <;> first
    | rw [hr]; change 2 * x 2 / (1 + ‖x‖ ^ 2) = c * x 2; unfold c; ring
    | rw [hi]; change 2 * x 3 / (1 + ‖x‖ ^ 2) = c * x 3; unfold c; ring


private theorem qN_scale (ν : ℕ) [NeZero ν] (r : ℝ) (hr : 0 < r) (z : ℂ) :
    qN ν ((r : ℂ) * z) = (r : ℂ) * qN ν z := by
  by_cases hz : z = 0
  · simp [hz]
  have hs := norm_pos_iff.mpr hz
  calc
    _ = qN ν (((r * ‖z‖ : ℝ) : ℂ) * phase z.arg) := by
      rw [Complex.ofReal_mul, mul_assoc, polar_read]
    _ = ((r * ‖z‖ : ℝ) : ℂ) * phase ((ν : ℝ) * z.arg) := qN_polar ν _ _ (mul_pos hr hs)
    _ = (r : ℂ) * qN ν z := by
      rw [Complex.ofReal_mul, mul_assoc, ← qN_polar ν _ _ hs, polar_read]

private theorem qSphere_chart (ν : ℕ) [NeZero ν] (i : Bool) (x : E4) :
    qSphere ν (chartMap i x) = chartMap i (q4 ν x) := by
  apply sphere_ext
  · intro j
    rw [qSphere_tangential]
    have hn : ‖q4 ν x‖ = ‖x‖ := q4_norm ν x
    have h0 : q4 ν x 0 = x 0 := rfl
    have h1 : q4 ν x 1 = x 1 := rfl
    cases i
    · change chartZeroAmbient x (tangentIndex j) = chartZeroAmbient (q4 ν x) (tangentIndex j)
      fin_cases j <;> simp [chartZeroAmbient, hn, h0, h1, tangentIndex]
    · change chartInfinityAmbient x (tangentIndex j) = chartInfinityAmbient (q4 ν x) (tangentIndex j)
      fin_cases j <;> simp [chartInfinityAmbient, hn, h0, h1, tangentIndex]
  · rw [qSphere_normal, normal_chart, normal_chart, q4_norm, q4, normal_replace4]
    exact qN_scale ν _ (by positivity) (normal4 x)

private theorem chart_rotate (i : Bool) (θ : ℝ) (x : E4) :
    sphereRotate θ (chartMap i x) = chartMap i (normalRotate θ x) :=
  Bool.rec (chartZero_equivariant θ x) (chartInfinity_equivariant θ x) i

private theorem window_norm {R : ℝ} {i : Bool} {x y : E4} (h : ‖x‖ = ‖y‖) :
    x ∈ window R i ↔ y ∈ window R i := by
  cases i <;> simp only [window, ite_true, Bool.false_eq_true, ite_false, Metric.mem_ball,
    dist_zero_right, h]

private theorem qSphere_chartSet (ν : ℕ) [NeZero ν] (R : ℝ) (i : Bool) (p : S4) :
    p ∈ chartSet R i ↔ qSphere ν p ∈ chartSet R i := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨q4 ν x, (window_norm (q4_norm ν x)).2 hx, (qSphere_chart ν i x).symm⟩
  · rintro ⟨y, hy, he⟩
    obtain ⟨x, rfl⟩ := q4_surj ν y
    rw [← qSphere_chart] at he
    obtain ⟨d, hd⟩ := (qSphere_fibers ν (chartMap i x) p).mp he
    exact ⟨normalRotate (angle ν d) x, (window_norm (normalRotate_norm _ _)).2
      ((window_norm (q4_norm ν x)).1 hy), (chart_rotate i _ x).symm.trans hd.symm⟩

private theorem qSphere_smooth_at (ν : ℕ) [NeZero ν] {p : S4} (hp : p ∈ regular) :
    ContMDiffAt I I ∞ (qSphere ν) p := by
  obtain ⟨i, hi⟩ := chart_cover p
  have hread := (chartRead_smooth i).contMDiffAt ((chartRead i).open_source.mem_nhds hi)
  have hn : normal4 (chartRead i p) ≠ 0 := by
    intro hz
    apply hp
    apply (normal_zero p).2
    rw [← chartRead_left i hi, normal_chart, hz, mul_zero]
  have hh := (chartMap_smooth i).contMDiffAt.comp p
    ((q4_smooth_at ν hn).contMDiffAt.comp p hread)
  apply hh.congr_of_eventuallyEq
  filter_upwards [(chartRead i).open_source.mem_nhds hi] with s hs
  change qSphere ν s = chartMap i (q4 ν (chartRead i s))
  rw [← qSphere_chart, chartRead_left i hs]

theorem the_actual_cyclic_sphere_quotient_has_its_same_radius_preserving_map :
    ExpectedActualType4 := by
  dsimp only [ExpectedActualType4]
  intro ν _
  refine ⟨qSphere ν, qSphere_tangential ν, qSphere_normal ν, qSphere_quotient ν,
    fun _ hp => qSphere_axis hp, qSphere_axis_iff ν, qSphere_fibers ν,
    fun _ hp => (qSphere_smooth_at ν hp).contMDiffWithinAt, ?_⟩
  let R := Setoid.ker (qSphere ν)
  let lift : Quotient R → S4 := Quotient.lift (qSphere ν) (fun _ _ h => h)
  have hbij : Function.Bijective lift := by
    constructor
    · intro a b
      refine Quotient.inductionOn₂ a b ?_
      intro x y he
      exact Quotient.sound he
    · intro p
      obtain ⟨x, hx⟩ := qSphere_surj ν p
      exact ⟨Quotient.mk R x, hx⟩
  let e := Equiv.ofBijective lift hbij
  have hcont : Continuous e :=
    isQuotientMap_quotient_mk'.continuous_iff.mpr (qSphere_cont ν)
  exact ⟨R, hcont.homeoOfEquivCompactToT2, qSphere_fibers ν, fun _ => rfl⟩

theorem the_same_sphere_quotient_keeps_the_actual_two_stereographic_chart_sets :
    ExpectedActualType5 := by
  dsimp only [ExpectedActualType5]
  intro ν _ q ht hn R _hR
  rw [qSphere_unique ν ht hn]
  exact ⟨qSphere_chartSet ν R true, qSphere_chartSet ν R false⟩


private abbrev argRow (p : S4) (θ : ℝ) := normal p / (‖normal p‖ : ℂ) = phase θ
private abbrev dAngle (p : S4) (v : TangentSpace I p) := (mvfderiv I normal p v / normal p).im

private theorem arg_of_nonzero {z : ℂ} (hz : z ≠ 0) : z / (‖z‖ : ℂ) = phase z.arg := by
  apply (div_eq_iff (by exact_mod_cast (norm_ne_zero_iff.mpr hz))).2
  rw [mul_comm]
  exact (polar_read z).symm

private theorem argRow_exists {p : S4} (hp : p ∈ regular) : ∃ θ, argRow p θ :=
  ⟨(normal p).arg, arg_of_nonzero (fun h => hp ((normal_zero p).mpr h))⟩

private theorem qSphere_angle (ν : ℕ) [NeZero ν] {p : S4} (hp : p ∈ regular)
    {θ : ℝ} (hθ : argRow p θ) : argRow (qSphere ν p) ((ν : ℝ) * θ) := by
  have hn : 0 < ‖normal p‖ := norm_pos_iff.mpr (fun h => hp ((normal_zero p).mpr h))
  have hx := (div_eq_iff (by exact_mod_cast hn.ne')).mp hθ
  change normal (qSphere ν p) / (‖normal (qSphere ν p)‖ : ℂ) = _
  have hval : qN ν (normal p) = (‖normal p‖ : ℂ) * phase ((ν : ℝ) * θ) := by
    conv_lhs => rw [hx, mul_comm (phase θ)]
    exact qN_polar ν _ _ hn
  rw [qSphere_normal, norm_qN, hval]
  rw [mul_comm, mul_div_cancel_right₀ _ (by exact_mod_cast hn.ne')]

private theorem phase_contDiff : ContDiff ℝ ∞ phase :=
  Complex.contDiff_exp.comp (Complex.ofRealCLM.contDiff.mul contDiff_const)

private theorem arg_smooth_one : ContDiffAt ℝ ∞ Complex.arg 1 := by
  have hn : ContDiffAt ℝ ∞ (fun z : ℂ => ‖z‖) 1 := contDiffAt_norm ℝ one_ne_zero
  have h : ContDiffAt ℝ ∞ (fun z : ℂ => z.im / ‖z‖) 1 :=
    Complex.imCLM.contDiff.contDiffAt.div hn (by simp)
  have ha : ContDiffAt ℝ ∞ Real.arcsin ((1 : ℂ).im / ‖(1 : ℂ)‖) :=
    Real.contDiffAt_arcsin (by norm_num) (by norm_num)
  exact (ha.comp 1 h).congr_of_eventuallyEq (Complex.arg_eq_nhds_of_re_pos (by norm_num))

private def localAngle (z : ℂ) (θ : ℝ) (t : ℂ) : ℝ := θ + (t / z).arg

private theorem localAngle_value {z : ℂ} (hz : z ≠ 0) (θ : ℝ) :
    localAngle z θ z = θ := by simp [localAngle, hz]

private theorem localAngle_smooth {z : ℂ} (hz : z ≠ 0) (θ : ℝ) :
    ContDiffAt ℝ ∞ (localAngle z θ) z := by
  let L : ℂ →L[ℝ] ℂ := ContinuousLinearMap.mul ℝ ℂ z⁻¹
  have h : ContDiffAt ℝ ∞ (fun t : ℂ => t / z) z := by
    have he : (fun t : ℂ => t / z) = L := funext fun t => by
      change t / z = z⁻¹ * t
      rw [div_eq_mul_inv, mul_comm]
    rw [he]
    exact L.contDiff.contDiffAt
  have ha : ContDiffAt ℝ ∞ Complex.arg (z / z) := by rw [div_self hz]; exact arg_smooth_one
  have hc : ContDiffAt ℝ ∞ (fun t : ℂ => (t / z).arg) z := ha.comp (f := fun t : ℂ => t / z) z h
  exact contDiffAt_const.add hc

private theorem localAngle_polar {z : ℂ} (hz : z ≠ 0) {θ : ℝ}
    (hθ : (‖z‖ : ℂ) * phase θ = z) (t : ℂ) :
    (‖t‖ : ℂ) * phase (localAngle z θ t) = t := by
  have hn : ‖z‖ * ‖t / z‖ = ‖t‖ := by
    rw [norm_div, mul_comm, div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hz)]
  unfold localAngle
  rw [phase_mul, ← hn, Complex.ofReal_mul]
  calc
    _ = ((‖z‖ : ℂ) * phase θ) * ((‖t / z‖ : ℂ) * phase (t / z).arg) := by ring
    _ = _ := by rw [hθ, polar_read, mul_comm, div_mul_cancel₀ _ hz]

private def normalLift (ν : ℕ) (z : ℂ) (t : ℂ) : ℂ :=
  (‖t‖ : ℂ) * phase (localAngle (qN ν z) ((ν : ℝ) * z.arg) t / ν)

private theorem normalLift_value (ν : ℕ) [NeZero ν] {z : ℂ} (hz : z ≠ 0) :
    normalLift ν z (qN ν z) = z := by
  have hν : (ν : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne ν
  have hm : qN ν z ≠ 0 := norm_ne_zero_iff.mp (by simpa only [norm_qN] using norm_ne_zero_iff.mpr hz)
  rw [normalLift, localAngle_value hm, mul_div_assoc, mul_div_cancel₀ _ hν, norm_qN, polar_read]

private theorem normalLift_right (ν : ℕ) [NeZero ν] {z : ℂ} (hz : z ≠ 0) (t : ℂ) :
    qN ν (normalLift ν z t) = t := by
  by_cases ht : t = 0
  · subst t
    simp [normalLift, qN]
  have hν : (ν : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne ν
  have hm : qN ν z ≠ 0 := norm_ne_zero_iff.mp (by simpa only [norm_qN] using norm_ne_zero_iff.mpr hz)
  have he : (‖qN ν z‖ : ℂ) * phase ((ν : ℝ) * z.arg) = qN ν z := by
    rw [norm_qN, ← qN_polar ν _ _ (norm_pos_iff.mpr hz), polar_read]
  rw [normalLift, qN_polar ν _ _ (norm_pos_iff.mpr ht), mul_div_cancel₀ _ hν]
  exact localAngle_polar hm he t

private theorem normalLift_smooth (ν : ℕ) [NeZero ν] {z : ℂ} (hz : z ≠ 0) :
    ContDiffAt ℝ ∞ (normalLift ν z) (qN ν z) := by
  have hm : qN ν z ≠ 0 := norm_ne_zero_iff.mp (by simpa only [norm_qN] using norm_ne_zero_iff.mpr hz)
  have hn : ContDiffAt ℝ ∞ (fun t : ℂ => (‖t‖ : ℂ)) (qN ν z) :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp (qN ν z) (contDiffAt_norm ℝ hm)
  have hν : (ν : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne ν
  have ht : ContDiffAt ℝ ∞ (fun t => localAngle (qN ν z) ((ν : ℝ) * z.arg) t / ν) (qN ν z) :=
    (localAngle_smooth hm ((ν : ℝ) * z.arg)).div contDiffAt_const hν
  exact hn.mul (phase_contDiff.contDiffAt.comp (qN ν z) ht)

private theorem qSphere_localSection (ν : ℕ) [NeZero ν] {p : S4} (hp : p ∈ regular) :
    ∃ s : S4 → S4, s (qSphere ν p) = p ∧
      ContMDiffAt I I ∞ s (qSphere ν p) ∧ qSphere ν ∘ s =ᶠ[𝓝 (qSphere ν p)] id := by
  obtain ⟨i, hi⟩ := chart_cover p
  let x : E4 := chartRead i p
  let z := normal4 x
  have hx : chartMap i x = p := chartRead_left i hi
  have hz : z ≠ 0 := by
    intro hz
    apply hp
    apply (normal_zero p).2
    rw [← hx, normal_chart, show normal4 x = 0 from hz, mul_zero]
  have hq : qSphere ν p = chartMap i (q4 ν x) := hx ▸ qSphere_chart ν i x
  let inv4 (y : E4) := replace4 y (normalLift ν z (normal4 y))
  have hnormal : normal4 (q4 ν x) = qN ν z := normal_replace4 _ _
  have hs4 : inv4 (q4 ν x) = x := by
    change replace4 (q4 ν x) (normalLift ν z (normal4 (q4 ν x))) = x
    rw [hnormal, normalLift_value ν hz, q4, replace4_replace4, replace4_self]
  have hs4r (y : E4) : q4 ν (inv4 y) = y := by
    change replace4 (replace4 y (normalLift ν z (normal4 y)))
      (qN ν (normal4 (replace4 y (normalLift ν z (normal4 y))))) = y
    rw [normal_replace4, normalLift_right ν hz, replace4_replace4, replace4_self]
  have hs4s : ContDiffAt ℝ ∞ inv4 (q4 ν x) := by
    apply replace4_contDiffAt
    have hs : ContDiffAt ℝ ∞ normal4 (q4 ν x) := by
      rw [← funext normal4L_apply]; exact normal4L.contDiff.contDiffAt
    have hl : ContDiffAt ℝ ∞ (normalLift ν z) (normal4 (q4 ν x)) := hnormal ▸ normalLift_smooth ν hz
    exact hl.comp _ hs
  have hsrc : qSphere ν p ∈ (chartRead i).source := hq ▸ chart_source_mem i (q4 ν x)
  have hread : chartRead i (qSphere ν p) = q4 ν x := by rw [hq, chartRead_right]
  let s := chartMap i ∘ inv4 ∘ chartRead i
  refine ⟨s, ?_, ?_, ?_⟩
  · simp only [s, Function.comp_def, hread, hs4, hx]
  · have h := (chartRead_smooth i).contMDiffAt ((chartRead i).open_source.mem_nhds hsrc)
    rw [← hread] at hs4s
    exact (chartMap_smooth i).contMDiffAt.comp _ (hs4s.contMDiffAt.comp _ h)
  · filter_upwards [(chartRead i).open_source.mem_nhds hsrc] with y hy
    change qSphere ν (chartMap i (inv4 (chartRead i y))) = y
    rw [qSphere_chart, hs4r, chartRead_left i hy]

private theorem qSphere_mdiff (ν : ℕ) [NeZero ν] {p : S4} (hp : p ∈ regular) :
    MDifferentiableAt I I (qSphere ν) p :=
  (qSphere_smooth_at ν hp).mdifferentiableAt (by simp)

private theorem qSphere_deriv_bijective (ν : ℕ) [NeZero ν] {p : S4} (hp : p ∈ regular) :
    Function.Bijective (mfderiv I I (qSphere ν) p) := by
  obtain ⟨s, hs, hsmooth, hright⟩ := qSphere_localSection ν hp
  have hsd := hsmooth.mdifferentiableAt (by simp)
  have hqd : MDifferentiableAt I I (qSphere ν) (s (qSphere ν p)) := by rw [hs]; exact qSphere_mdiff ν hp
  have h := (hqd.hasMFDerivAt.comp (qSphere ν p) hsd.hasMFDerivAt).congr_of_eventuallyEq hright.symm
  have hm := h.mfderiv
  rw [mfderiv_id, hs] at hm
  have hS : Function.Surjective (mfderiv I I (qSphere ν) p) := by
    intro v
    exact ⟨mfderiv I I s (qSphere ν p) v,
      (congrArg (fun L : E4 →L[ℝ] E4 => L v) hm).symm⟩
  exact ⟨LinearMap.injective_iff_surjective.mpr hS, hS⟩

private def radialFactor (ν : ℕ) (z : ℂ) : ℝ := (‖z‖ ^ (ν - 1))⁻¹

private theorem radialFactor_smooth (ν : ℕ) {z : ℂ} (hz : z ≠ 0) :
    ContDiffAt ℝ ∞ (radialFactor ν) z :=
  ((contDiffAt_norm ℝ hz).pow (ν - 1)).inv (pow_ne_zero _ (norm_ne_zero_iff.mpr hz))

private theorem qN_mul_factor (ν : ℕ) {z : ℂ} (hz : z ≠ 0) :
    qN ν z = z ^ ν * (radialFactor ν z : ℂ) := by
  simp only [qN, ite_eq_right hz, radialFactor, Complex.ofReal_inv, div_eq_mul_inv]

private theorem qN_deriv_angle (ν : ℕ) [NeZero ν] {z : ℂ} (hz : z ≠ 0) (w : ℂ) :
    ((fderiv ℝ (qN ν) z w) / qN ν z).im = (ν : ℝ) * (w / z).im := by
  let r := radialFactor ν
  have hd : DifferentiableAt ℝ r z := (radialFactor_smooth ν hz).differentiableAt (by simp)
  have hp : DifferentiableAt ℝ (fun t : ℂ => t ^ ν) z := differentiableAt_id.pow ν
  have hr : DifferentiableAt ℝ (fun t : ℂ => (r t : ℂ)) z :=
    Complex.ofRealCLM.differentiableAt.comp z hd
  have he : qN ν =ᶠ[𝓝 z] (fun t => t ^ ν * (r t : ℂ)) :=
    (isOpen_compl_singleton.eventually_mem (show z ∈ ({0}ᶜ : Set ℂ) by simpa using hz)).mono
      (fun t ht => qN_mul_factor ν (by simpa using ht))
  rw [he.fderiv_eq, qN_mul_factor ν hz]
  have hpder := (hasFDerivAt_pow (𝕜 := ℝ) (x := z) ν).fderiv
  have hrder : fderiv ℝ (fun t : ℂ => (r t : ℂ)) z = Complex.ofRealCLM.comp (fderiv ℝ r z) :=
    (Complex.ofRealCLM.hasFDerivAt.comp z hd.hasFDerivAt).fderiv
  rw [fderiv_fun_mul hp hr, hpder, hrder]
  let a := fderiv ℝ r z w
  let b := r z
  have hb : (b : ℂ) ≠ 0 := by
    exact_mod_cast inv_ne_zero (pow_ne_zero (ν - 1) (norm_ne_zero_iff.mpr hz))
  change ((z ^ ν * (a : ℂ) + (b : ℂ) * ((ν • z ^ (ν - 1)) * w)) /
    (z ^ ν * (b : ℂ))).im = _
  have hpow : z ^ ν = z ^ (ν - 1) * z := by
    conv_lhs => rw [← Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr (NeZero.ne ν))]
    rw [pow_succ]
  have hcalc : (z ^ ν * (a : ℂ) + (b : ℂ) * ((ν • z ^ (ν - 1)) * w)) /
      (z ^ ν * (b : ℂ)) = ((a / b : ℝ) : ℂ) + (ν : ℂ) * (w / z) := by
    push_cast
    rw [nsmul_eq_mul, hpow]
    field_simp [hz, hb]
  rw [hcalc]
  simp [Complex.mul_im]

private theorem qSphere_dAngle (ν : ℕ) [NeZero ν] {p : S4} (hp : p ∈ regular)
    (v : TangentSpace I p) :
    dAngle (qSphere ν p) (mfderiv I I (qSphere ν) p v) = (ν : ℝ) * dAngle p v := by
  have hz : normal p ≠ 0 := fun h => hp ((normal_zero p).mpr h)
  have hDiff := normal_smooth.mdifferentiable (by simp)
  have hD := ((qN_smooth ν).contDiffAt (isOpen_compl_singleton.mem_nhds
    (show normal p ∈ ({0}ᶜ : Set ℂ) by simpa using hz))).differentiableAt (by simp)
  have hR := hD.hasFDerivAt.hasMFDerivAt.mdifferentiableAt
  have he : normal ∘ qSphere ν = qN ν ∘ normal := funext (qSphere_normal ν)
  unfold dAngle
  rw [← mvfderiv_comp_apply p (hDiff (qSphere ν p)) (qSphere_mdiff ν hp) v, he,
    mvfderiv_comp_apply p hR (hDiff p) v, mvfderiv_eq_fderiv, qSphere_normal]
  exact qN_deriv_angle ν hz _

theorem the_same_sphere_quotient_has_its_regular_inverse_derivative_and_angle_row :
    ExpectedActualType6 := by
  dsimp only [ExpectedActualType6]
  intro ν _ q ht hn
  rw [qSphere_unique ν ht hn]
  exact ⟨fun _ hp => ⟨qSphere_deriv_bijective ν hp, argRow_exists hp⟩,
    fun _ hp _ h => qSphere_angle ν hp h, fun _ hp v => qSphere_dAngle ν hp v⟩


open KnotHolonomy.Dots.Development.SingularAnalysis.CompatibleCover
  (circleDiagonal circleDiagonal_coe circleDiagonal_exp)
open KnotHolonomy.Family.SU2Characters (meridian meridian_coe meridianMatrix_exponential)
open KnotHolonomy.Dots.Development.FlatCorrespondence (meridianMatrix_hasDerivAt)

private abbrev K (ell : ℕ) (θ : ℝ) := deckGauge ell (Circle.exp θ)
private abbrev τ (ν ell : ℕ) (d : DeckGroup ν) := actualFiniteDeckLift ν ell d

private theorem K_meridian (ell : ℕ) (θ : ℝ) : K ell θ = meridian (-(ell : ℝ) * θ) := by
  change circleDiagonal ((Circle.exp θ ^ ell)⁻¹) = _
  have he : (Circle.exp θ ^ ell)⁻¹ = Circle.exp (-(ell : ℝ) * θ) := by
    rw [← Circle.exp_natCast_mul, ← Circle.exp_neg]
    congr 1
    ring
  rw [he, circleDiagonal_exp]

private theorem K_matrix (ell : ℕ) (θ : ℝ) :
    (K ell θ : Matrix2) =
      !![phase (-(ell : ℝ) * θ), 0; 0, phase ((ell : ℝ) * θ)] := by
  rw [K_meridian, meridian_coe, meridianMatrix_exponential]
  congr 1
  simp [phase]

private theorem K_H_commutes (ell : ℕ) (θ : ℝ) : H * (K ell θ : Matrix2) = (K ell θ : Matrix2) * H := by
  rw [K_matrix]
  ext a b
  fin_cases a <;> fin_cases b <;> simp [H, Matrix.mul_apply, Fin.sum_univ_two, mul_comm]

private theorem K_shift (ν ell : ℕ) (θ : ℝ) (d : DeckGroup ν) :
    K ell (θ + angle ν d) = τ ν ell d * K ell θ := by
  unfold K
  rw [add_comm, Circle.exp_add, deckGauge_mul]
  change deckGauge ell (deckCircle ν d) * deckGauge ell (Circle.exp θ) = _
  rw [deckCircle_value]
  rfl

private theorem K_period (ell : ℕ) (θ : ℝ) : K ell (θ + 2 * Real.pi) = K ell θ := by
  simp [K, Circle.exp_add, Circle.exp_two_pi]

private theorem K_phase {ell : ℕ} {θ φ : ℝ} (h : phase θ = phase φ) : K ell θ = K ell φ := by
  exact congrArg (deckGauge ell) (Subtype.ext h : Circle.exp θ = Circle.exp φ)

private theorem phase_affine_derivative (c θ : ℝ) :
    HasDerivAt (fun t : ℝ => phase (c * t))
      (phase (c * θ) * ((c : ℂ) * Complex.I)) θ := by
  let L : ℝ →L[ℝ] ℂ := (ContinuousLinearMap.mul ℝ ℂ ((c : ℂ) * Complex.I)).comp Complex.ofRealCLM
  have he : (fun t : ℝ => phase (c * t)) = Complex.exp ∘ L := by
    funext t
    change Complex.exp (((c * t : ℝ) : ℂ) * Complex.I) = Complex.exp ((c : ℂ) * Complex.I * (t : ℂ))
    rw [Complex.ofReal_mul]
    congr 1
    ring
  rw [he]
  have hd := ((Complex.hasStrictFDerivAt_exp_real (L θ)).hasFDerivAt.comp θ L.hasFDerivAt).hasDerivAt
  convert hd using 1
  change phase (c * θ) * ((c : ℂ) * Complex.I) =
    Complex.exp ((c : ℂ) * Complex.I * (θ : ℂ)) * ((c : ℂ) * Complex.I * 1)
  rw [mul_one, phase, Complex.ofReal_mul, mul_right_comm (c : ℂ)]

theorem the_actual_angular_untwisting_uses_its_same_deck_gauge_and_negative_generator :
    ExpectedActualType7 := by
  dsimp only [ExpectedActualType7]
  intro ν _ ell
  refine ⟨?_, K_shift ν ell, K_period ell, ?_⟩
  · intro θ
    simpa only [phase, Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_natCast] using K_matrix ell θ
  · intro θ
    apply hasDerivAt_pi.mpr
    intro a
    apply hasDerivAt_pi.mpr
    intro b
    simp_rw [K_matrix]
    fin_cases a <;> fin_cases b <;> simp [H, Complex.real_smul, mul_comm, mul_left_comm]
    · simpa [mul_comm, mul_left_comm, mul_assoc] using phase_affine_derivative (-(ell : ℝ)) θ
    · exact hasDerivAt_const θ 0
    · exact hasDerivAt_const θ 0
    · simpa [mul_comm, mul_left_comm, mul_assoc] using phase_affine_derivative (ell : ℝ) θ


private theorem K_entry_smooth (ell : ℕ) (a b : Fin 2) :
    ContDiff ℝ ∞ (fun θ => (K ell θ : Matrix2) a b) := by
  simp_rw [K_matrix]
  fin_cases a <;> fin_cases b
  · exact phase_contDiff.comp (contDiff_const.mul contDiff_id)
  · exact contDiff_const
  · exact contDiff_const
  · exact phase_contDiff.comp (contDiff_const.mul contDiff_id)

private theorem K_inv_entry_smooth (ell : ℕ) (a b : Fin 2) :
    ContDiff ℝ ∞ (fun θ => (↑((K ell θ)⁻¹ : SU2) : Matrix2) a b) := by
  change ContDiff ℝ ∞ (fun θ => ((K ell θ : Matrix2)ᴴ) a b)
  change ContDiff ℝ ∞ (fun θ => Complex.conjCLE.toContinuousLinearMap ((K ell θ : Matrix2) b a))
  exact Complex.conjCLE.toContinuousLinearMap.contDiff.comp (K_entry_smooth ell b a)

private theorem smooth_matrix_mul {f g : S4 → Matrix2} {x : S4}
    (hf : ∀ a b, ContMDiffAt I 𝓘(ℝ, ℂ) ∞ (fun y => f y a b) x)
    (hg : ∀ a b, ContMDiffAt I 𝓘(ℝ, ℂ) ∞ (fun y => g y a b) x) (a b : Fin 2) :
    ContMDiffAt I 𝓘(ℝ, ℂ) ∞ (fun y => (f y * g y) a b) x := by
  simp only [Matrix.mul_apply]
  apply ContMDiffAt.sum
  intro k _
  exact ((ContinuousLinearMap.mul ℝ ℂ).contDiff.contMDiff.contMDiffAt.comp x (hf a k)).clm_apply (hg k b)

private theorem localArg {p : S4} (hp : p ∈ regular) :
    ∃ a : S4 → ℝ, ContMDiffAt I 𝓘(ℝ, ℝ) ∞ a p ∧ ∀ᶠ y in 𝓝 p, argRow y (a y) := by
  have hz : normal p ≠ 0 := fun he => hp ((normal_zero p).mpr he)
  let a := localAngle (normal p) (normal p).arg ∘ normal
  refine ⟨a, (localAngle_smooth hz _).contMDiffAt.comp p normal_smooth.contMDiffAt, ?_⟩
  filter_upwards [regular_open.eventually_mem hp] with y hy
  have hy0 : normal y ≠ 0 := fun he => hy ((normal_zero y).mpr he)
  have h := localAngle_polar hz (polar_read (normal p)) (normal y)
  exact (div_eq_iff (by exact_mod_cast (norm_ne_zero_iff.mpr hy0))).2 (by rw [mul_comm]; exact h.symm)

private theorem move_argRow (ν : ℕ) (d : DeckGroup ν) {p : S4} {θ : ℝ} (hθ : argRow p θ) :
    argRow (move ν d p) (θ + angle ν d) := by
  change normal (sphereRotate (angle ν d) p) /
    (‖normal (sphereRotate (angle ν d) p)‖ : ℂ) = _
  rw [normal_rotate, norm_mul, norm_phase, one_mul, mul_div_assoc, hθ, phase_mul, mul_comm]

private theorem row_twist (ν ell : ℕ) (d : DeckGroup ν) {p : S4} {θ φ : ℝ}
    (hθ : argRow p θ) (hφ : argRow (move ν d p) φ) :
    K ell φ = τ ν ell d * K ell θ :=
  (K_phase (hφ.symm.trans (move_argRow ν d hθ))).trans (K_shift ν ell θ d)

private abbrev regularWindow (W : Set S4) := W ∩ regular
private abbrev windowSaturated (ν : ℕ) [NeZero ν] (W : Set S4) :=
  ∀ p, p ∈ W ↔ qSphere ν p ∈ W
private abbrev equivariantGauge (ν ell : ℕ) (W : Set S4) (g : S4 → SU2) :=
  ∀ p ∈ regularWindow W, ∀ d, g (move ν d p) = τ ν ell d * g p * (τ ν ell d)⁻¹

private noncomputable def liftChoice (ν : ℕ) [NeZero ν] (x : S4) : S4 :=
  Classical.choose (qSphere_surj ν x)

private theorem liftChoice_right (ν : ℕ) [NeZero ν] (x : S4) :
    qSphere ν (liftChoice ν x) = x :=
  Classical.choose_spec (qSphere_surj ν x)

private theorem same_image_mem {ν : ℕ} [NeZero ν] {W : Set S4} (hW : windowSaturated ν W)
    {p x : S4} (he : qSphere ν p = x) : p ∈ regularWindow W ↔ x ∈ regularWindow W := by
  refine and_congr ?_ ?_
  · rw [hW p, he]
  · rw [← he, qSphere_regular_iff]

private abbrev untwist (ell : ℕ) (g : S4 → SU2) (p : S4) (θ : ℝ) :=
  (K ell θ)⁻¹ * g p * K ell θ

private theorem untwist_agrees (ν ell : ℕ) [NeZero ν] {W : Set S4} {g : S4 → SU2}
    (hg : equivariantGauge ν ell W g) {p p' : S4} (hp : p ∈ regularWindow W)
    (he : qSphere ν p = qSphere ν p') {θ φ : ℝ} (hθ : argRow p θ) (hφ : argRow p' φ) :
    untwist ell g p' φ = untwist ell g p θ := by
  obtain ⟨d, rfl⟩ := (qSphere_fibers ν p p').mp he
  simp only [untwist, hg p hp d, row_twist ν ell d hθ hφ]
  group

private def descendedGauge (ν ell : ℕ) [NeZero ν] (g : S4 → SU2) (x : S4) : SU2 :=
  untwist ell g (liftChoice ν x) ((normal (liftChoice ν x)).arg)

private theorem descendedGauge_value {ν ell : ℕ} [NeZero ν] {W : Set S4} {g : S4 → SU2}
    (hW : windowSaturated ν W) (hg : equivariantGauge ν ell W g) {p : S4}
    (hp : p ∈ regularWindow W) {θ : ℝ} (hθ : argRow p θ) :
    descendedGauge ν ell g (qSphere ν p) = untwist ell g p θ := by
  have he := liftChoice_right ν (qSphere ν p)
  have hs := (same_image_mem hW he).mpr ((same_image_mem hW rfl).mp hp)
  apply untwist_agrees ν ell hg hp he.symm hθ
  exact arg_of_nonzero (fun hn => hs.2 ((normal_zero _).mpr hn))

private theorem descendedGauge_smooth {ν ell : ℕ} [NeZero ν] {W : Set S4}
    (hWo : IsOpen W) (hW : windowSaturated ν W) {g : S4 → SU2}
    (hg : equivariantGauge ν ell W g)
    (hgs : ∀ a b, ContMDiffOn I 𝓘(ℝ, ℂ) ∞ (fun y => (g y : Matrix2) a b) (regularWindow W))
    (a b : Fin 2) : ContMDiffOn I 𝓘(ℝ, ℂ) ∞
      (fun y => (descendedGauge ν ell g y : Matrix2) a b) (regularWindow W) := by
  intro x hx
  apply ContMDiffAt.contMDiffWithinAt
  let p := liftChoice ν x
  have hpq : qSphere ν p = x := liftChoice_right ν x
  have hp := (same_image_mem hW hpq).mpr hx
  obtain ⟨s, hs, hsd, hright⟩ := qSphere_localSection ν hp.2
  rw [hpq] at hs hsd hright
  obtain ⟨α, hα, hrow⟩ := localArg hp.2
  have hnear : ∀ᶠ y in 𝓝 x, s y ∈ regularWindow W := by
    apply hsd.continuousAt.eventually
    rw [hs]
    exact (hWo.inter regular_open).eventually_mem hp
  have hnearα : ∀ᶠ y in 𝓝 x, argRow (s y) (α (s y)) :=
    hsd.continuousAt.eventually (by rw [hs]; exact hrow)
  have hαs : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ α (s x) := by rwa [hs]
  have hAS := hαs.comp x hsd
  let M₁ (y : S4) : Matrix2 := ↑((K ell (α (s y)))⁻¹ : SU2)
  let M₂ (y : S4) : Matrix2 := g (s y)
  let M₃ (y : S4) : Matrix2 := K ell (α (s y))
  have h₁ (i j : Fin 2) : ContMDiffAt I 𝓘(ℝ, ℂ) ∞ (fun y => M₁ y i j) x :=
    (K_inv_entry_smooth ell i j).contMDiff.contMDiffAt.comp x hAS
  have h₂ (i j : Fin 2) : ContMDiffAt I 𝓘(ℝ, ℂ) ∞ (fun y => M₂ y i j) x := by
    have hd := (hgs i j).contMDiffAt ((hWo.inter regular_open).mem_nhds hp)
    rw [← hs] at hd
    exact hd.comp x hsd
  have h₃ (i j : Fin 2) : ContMDiffAt I 𝓘(ℝ, ℂ) ∞ (fun y => M₃ y i j) x :=
    (K_entry_smooth ell i j).contMDiff.contMDiffAt.comp x hAS
  apply (smooth_matrix_mul (smooth_matrix_mul h₁ h₂) h₃ a b).congr_of_eventuallyEq
  filter_upwards [hnear, hnearα, hright] with y hy hya hq
  have he := descendedGauge_value hW hg hy hya
  change qSphere ν (s y) = y at hq
  rw [hq] at he
  exact congrArg (fun T : SU2 => (T : Matrix2) a b) he

theorem the_actual_regular_chart_gauge_descends_with_the_twist_on_its_exact_quotient :
    ExpectedActualType8 := by
  dsimp only [ExpectedActualType8]
  intro ν _ q ht hn ell W hWo hW g hg hgs
  have he := qSphere_unique ν ht hn
  subst q
  exact ⟨descendedGauge ν ell g, fun _ hp _ hθ => descendedGauge_value hW hg hp hθ,
    descendedGauge_smooth hWo hW hg hgs⟩

private theorem q4_smul (ν : ℕ) [NeZero ν] (R : ℝ) (hR : 0 < R) (x : E4) :
    q4 ν (R • x) = R • q4 ν x := by
  have hn : normal4 (R • x) = (R : ℂ) * normal4 x := by
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im, PiLp.smul_apply, smul_eq_mul]
  change replace4 (R • x) (qN ν (normal4 (R • x))) = R • replace4 x (qN ν (normal4 x))
  rw [hn, qN_scale ν R hR]
  generalize qN ν (normal4 x) = z
  ext j
  fin_cases j <;> simp [replace4, PiLp.smul_apply, smul_eq_mul, Complex.mul_re, Complex.mul_im]

private theorem q4_axis {ν : ℕ} [NeZero ν] {x : E4}
    (hx : ASDGeometry.normalProjection x = 0) : q4 ν x = x := by
  have hp : ASDGeometry.normalProjection x 0 = x 2 ∧ ASDGeometry.normalProjection x 1 = x 3 := by
    simp [ASDGeometry.normalProjection, EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left]
  rw [hx] at hp
  have h2 : x 2 = 0 := by simpa only [PiLp.zero_apply] using hp.1.symm
  have h3 : x 3 = 0 := by simpa only [PiLp.zero_apply] using hp.2.symm
  have hn : normal4 x = 0 := by apply Complex.ext <;> assumption
  change replace4 x (qN ν (normal4 x)) = x
  rw [hn, show qN ν 0 = 0 by simp [qN]]
  rw [← hn, replace4_self]

theorem the_actual_reference_direction_sphere_keeps_the_same_coarse_quotient :
    ExpectedActualType11 := by
  dsimp only [ExpectedActualType11]
  intro ν _ q ht hn R hR
  have he := qSphere_unique ν ht hn
  subst q
  let S := Metric.sphere (0 : E4) 1
  let qLink (x : S) : S :=
    ⟨q4 ν x.1, by rw [mem_sphere_zero_iff_norm, q4_norm]; exact mem_sphere_zero_iff_norm.mp x.2⟩
  have hQ4 : Continuous (q4 ν) := by
    apply (PiLp.continuous_toLp 2 (fun _ : Fin 4 => ℝ)).comp
    apply continuous_pi
    intro i
    have hn : Continuous normal4 := by rw [← funext normal4L_apply]; exact normal4L.continuous
    have hd := (qN_cont ν).comp hn
    fin_cases i
    · exact (PiLp.proj 2 (fun _ : Fin 4 => ℝ) 0 : E4 →L[ℝ] ℝ).continuous
    · exact (PiLp.proj 2 (fun _ : Fin 4 => ℝ) 1 : E4 →L[ℝ] ℝ).continuous
    · exact Complex.continuous_re.comp hd
    · exact Complex.continuous_im.comp hd
  have hc : Continuous qLink := (hQ4.comp continuous_subtype_val).subtype_mk _
  have hs : Function.Surjective qLink := by
    intro x
    obtain ⟨y, hy⟩ := q4_surj ν x.1
    have hmem : y ∈ S := by
      rw [mem_sphere_zero_iff_norm, ← q4_norm ν y, hy]
      exact mem_sphere_zero_iff_norm.mp x.2
    exact ⟨⟨y, hmem⟩, Subtype.ext hy⟩
  refine ⟨qLink, hc.isClosedMap.isQuotientMap hc hs, ?_, ?_⟩
  · intro x
    change chartInfinity (R • q4 ν x.1) = qSphere ν (chartMap true (R • x.1))
    rw [qSphere_chart, q4_smul ν R hR]
    rfl
  · exact fun x hx => Subtype.ext (q4_axis hx)


private theorem phase_neg (θ : ℝ) : phase (-θ) = (phase θ)⁻¹ := by
  unfold phase
  rw [Complex.ofReal_neg, neg_mul, Complex.exp_neg]

private theorem K_inv (ell : ℕ) (θ : ℝ) : (K ell θ)⁻¹ = K ell (-θ) := by
  have he : K ell (-θ) * K ell θ = 1 := by
    unfold K
    rw [← deckGauge_mul, ← Circle.exp_add, neg_add_cancel, Circle.exp_zero, deckGauge_one]
  exact (eq_inv_of_mul_eq_one_left he).symm

private abbrev twistScalar (ell : ℕ) (θ : ℝ) (a b : Fin 2) : ℂ :=
  if a = b then 1 else if a = 0 then phase (2 * ell * θ) else phase (-(2 * ell * θ))

private theorem phase_double (t : ℝ) : phase (2 * t) = phase t * phase t := by
  rw [two_mul, phase_mul]

private theorem norm_twistScalar (ell : ℕ) (θ : ℝ) (a b : Fin 2) :
    ‖twistScalar ell θ a b‖ = 1 := by
  unfold twistScalar
  split
  · exact norm_one
  · split <;> exact norm_phase _

private theorem twistScalar_smooth (ell : ℕ) (a b : Fin 2) :
    ContDiff ℝ ∞ (fun θ => twistScalar ell θ a b) := by
  unfold twistScalar
  split
  · exact contDiff_const
  · split
    · exact phase_contDiff.comp (contDiff_const.mul contDiff_id)
    · exact phase_contDiff.comp ((contDiff_const.mul contDiff_id).neg)

private theorem matrix_twist (ell : ℕ) (θ : ℝ) (M : Matrix2) (a b : Fin 2) :
    ((↑((K ell θ)⁻¹ : SU2) : Matrix2) * M * (K ell θ : Matrix2)) a b =
      twistScalar ell θ a b * M a b := by
  have hdiag (t : ℝ) : (K ell t : Matrix2) =
      Matrix.diagonal ![phase (-(ell : ℝ) * t), phase ((ell : ℝ) * t)] := by
    rw [K_matrix]
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  rw [K_inv, hdiag, hdiag, Matrix.mul_diagonal, Matrix.diagonal_mul]
  let z := phase ((ell : ℝ) * θ)
  have hz : z ≠ 0 := Complex.exp_ne_zero _
  have he : phase (-(ell : ℝ) * -θ) = z := by
    change phase (-(ell : ℝ) * -θ) = phase ((ell : ℝ) * θ)
    congr 1
    ring
  have hn : phase (-(ell : ℝ) * θ) = z⁻¹ := by
    rw [neg_mul, phase_neg]
  have hm : phase ((ell : ℝ) * -θ) = z⁻¹ := by
    rw [mul_neg, phase_neg]
  have hd : phase (2 * (ell : ℝ) * θ) = z * z := by
    rw [mul_assoc]
    exact phase_double _
  fin_cases a <;> fin_cases b
  · change phase (-(ell : ℝ) * -θ) * M 0 0 * phase (-(ell : ℝ) * θ) = 1 * M 0 0
    rw [he, hn, one_mul]
    field_simp
  · change phase (-(ell : ℝ) * -θ) * M 0 1 * z = phase (2 * (ell : ℝ) * θ) * M 0 1
    rw [he, hd]
    ring
  · change phase ((ell : ℝ) * -θ) * M 1 0 * phase (-(ell : ℝ) * θ) =
      phase (-(2 * (ell : ℝ) * θ)) * M 1 0
    rw [hm, hn, phase_neg, hd, _root_.mul_inv_rev]
    ring
  · change phase ((ell : ℝ) * -θ) * M 1 1 * z = 1 * M 1 1
    rw [hm, one_mul]
    field_simp

private theorem untwist_entry (ell : ℕ) (g : S4 → SU2) (p : S4) (θ : ℝ) (a b : Fin 2) :
    (untwist ell g p θ : Matrix2) a b = twistScalar ell θ a b * (g p : Matrix2) a b :=
  matrix_twist ell θ _ a b

private def untwistWithAxis (ell : ℕ) (g : S4 → SU2) (p : S4) : SU2 := by
  classical
  exact if p ∈ regular then untwist ell g p (normal p).arg else g p

private theorem untwistWithAxis_norm (ell : ℕ) (g : S4 → SU2) (p : S4) (a b : Fin 2) :
    ‖(untwistWithAxis ell g p : Matrix2) a b‖ = ‖(g p : Matrix2) a b‖ := by
  classical
  by_cases hp : p ∈ regular
  · rw [untwistWithAxis, ite_eq_left hp, untwist_entry, norm_mul, norm_twistScalar, one_mul]
  · simp [untwistWithAxis, hp]

private theorem untwistWithAxis_diag (ell : ℕ) (g : S4 → SU2) (p : S4) (a : Fin 2) :
    (untwistWithAxis ell g p : Matrix2) a a = (g p : Matrix2) a a := by
  classical
  by_cases hp : p ∈ regular
  · rw [untwistWithAxis, ite_eq_left hp, untwist_entry]
    simp [twistScalar]
  · simp [untwistWithAxis, hp]

private theorem untwistWithAxis_continuous {W : Set S4} (hWo : IsOpen W) (ell : ℕ) {g : S4 → SU2}
    (hg : ContinuousOn g W)
    (hAxis : ∀ p ∈ W ∩ axis, (g p : Matrix2) 0 1 = 0 ∧ (g p : Matrix2) 1 0 = 0) :
    ContinuousOn (untwistWithAxis ell g) W := by
  have hEntry (a b : Fin 2) : ContinuousOn (fun p => (untwistWithAxis ell g p : Matrix2) a b) W := by
    intro p hp
    apply ContinuousAt.continuousWithinAt
    have ha : Continuous (fun M : Matrix2 => M a b) :=
      (continuous_apply b).comp (continuous_apply a)
    have hgc : ContinuousAt (fun y => (g y : Matrix2) a b) p :=
      ha.continuousAt.comp
        (continuous_subtype_val.continuousAt.comp (hg.continuousAt (hWo.mem_nhds hp)))
    by_cases hr : p ∈ regular
    · obtain ⟨f, hf, hrel⟩ := localArg hr
      have hs := ((twistScalar_smooth ell a b).continuous.continuousAt.comp hf.continuousAt).mul hgc
      apply hs.congr
      filter_upwards [regular_open.eventually_mem hr, hrel] with y hyr hfy
      classical
      rw [untwistWithAxis, ite_eq_left hyr, untwist_entry]
      have ha : argRow y ((normal y).arg) := arg_of_nonzero (fun h0 => hyr ((normal_zero y).mpr h0))
      have hK : K ell (normal y).arg = K ell (f y) := K_phase (ha.symm.trans hfy)
      have he := congrArg (fun T : SU2 => (T : Matrix2) a b)
        (show untwist ell g y (normal y).arg = untwist ell g y (f y) by rw [untwist, untwist, hK])
      change twistScalar ell (f y) a b * (g y : Matrix2) a b =
        twistScalar ell (normal y).arg a b * (g y : Matrix2) a b
      exact (untwist_entry ell g y (f y) a b).symm.trans
        (he.symm.trans (untwist_entry ell g y (normal y).arg a b))
    · have hpa : p ∈ axis := not_not.mp hr
      by_cases hab : a = b
      · subst b
        simpa only [untwistWithAxis_diag] using hgc
      · have hz : (g p : Matrix2) a b = 0 := by
          fin_cases a <;> fin_cases b
          · exact False.elim (hab rfl)
          · exact (hAxis p ⟨hp, hpa⟩).1
          · exact (hAxis p ⟨hp, hpa⟩).2
          · exact False.elim (hab rfl)
        classical
        change Tendsto (fun y => (untwistWithAxis ell g y : Matrix2) a b) (𝓝 p)
          (𝓝 ((untwistWithAxis ell g p : Matrix2) a b))
        rw [untwistWithAxis, ite_eq_right hr, hz, tendsto_zero_iff_norm_tendsto_zero]
        have hh : Tendsto (fun y => ‖(g y : Matrix2) a b‖) (𝓝 p) (𝓝 ‖(g p : Matrix2) a b‖) :=
          continuous_norm.continuousAt.comp hgc
        have hn : (fun y => ‖(untwistWithAxis ell g y : Matrix2) a b‖) =
            (fun y => ‖(g y : Matrix2) a b‖) :=
          funext fun y => untwistWithAxis_norm ell g y a b
        rw [hn]
        rwa [hz, norm_zero] at hh
  rw [continuousOn_iff_continuous_domRestrict]
  have hM : Continuous (fun x : W => (untwistWithAxis ell g x : Matrix2)) :=
    continuous_pi fun a => continuous_pi fun b =>
      (continuousOn_iff_continuous_domRestrict.mp (hEntry a b))
  exact hM.subtype_mk _

private def restrictedQuotient (ν : ℕ) [NeZero ν] {W : Set S4} (hW : windowSaturated ν W)
    (p : W) : W := ⟨qSphere ν p, (hW p).mp p.2⟩

private theorem restrictedQuotient_isQuotientMap {ν : ℕ} [NeZero ν] {W : Set S4}
    (hW : windowSaturated ν W) : Topology.IsQuotientMap (restrictedQuotient ν hW) := by
  have hC : Continuous (restrictedQuotient ν hW) :=
    ((qSphere_cont ν).comp continuous_subtype_val).subtype_mk _
  have hS : Function.Surjective (restrictedQuotient ν hW) := by
    intro p
    obtain ⟨x, hx⟩ := qSphere_surj ν p.1
    exact ⟨⟨x, (hW x).mpr (hx.symm ▸ p.2)⟩, Subtype.ext hx⟩
  apply IsClosedMap.isQuotientMap ?_ hC hS
  intro D hD
  obtain ⟨U, hU, hEq⟩ := isClosed_induced_iff.mp hD
  have he : restrictedQuotient ν hW '' D = (Subtype.val : W → S4) ⁻¹' (qSphere ν '' U) := by
    rw [← hEq]
    ext p
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x.1, hx, rfl⟩
    · rintro ⟨x, hx, hxp⟩
      have hm : x ∈ W := (hW x).mpr (hxp.symm ▸ p.2)
      exact ⟨⟨x, hm⟩, hx, Subtype.ext hxp⟩
  rw [he]
  exact ((qSphere_cont ν).isClosedMap U hU).preimage continuous_subtype_val

theorem the_same_descended_gauge_extends_continuously_with_its_original_axis_value :
    ExpectedActualType10 := by
  dsimp only [ExpectedActualType10]
  intro ν _ q ht hn ell W hWo hW g hg hgc hAxis gDown hDown
  have he := qSphere_unique ν ht hn
  subst q
  classical
  let gCont (x : S4) := untwistWithAxis ell g (liftChoice ν x)
  have hvalue (p : S4) (hp : p ∈ W) : gCont (qSphere ν p) = untwistWithAxis ell g p := by
    let u := liftChoice ν (qSphere ν p)
    have he := liftChoice_right ν (qSphere ν p)
    have he' : qSphere ν u = qSphere ν p := he
    have hreg : u ∈ regular ↔ p ∈ regular := by rw [← qSphere_regular_iff ν u, he', qSphere_regular_iff]
    by_cases hr : p ∈ regular
    · change untwistWithAxis ell g u = _
      rw [untwistWithAxis, ite_eq_left (hreg.mpr hr), untwistWithAxis, ite_eq_left hr]
      exact untwist_agrees ν ell hg ⟨hp, hr⟩ he'.symm
        (arg_of_nonzero (fun hn => hr ((normal_zero p).mpr hn)))
        (arg_of_nonzero (fun hn => (hreg.mpr hr) ((normal_zero u).mpr hn)))
    · have hpu : u = p := by
        have hpa : p ∈ axis := not_not.mp hr
        have hua : u ∈ axis := not_not.mp ((not_congr hreg).mpr hr)
        exact (qSphere_axis hua).symm.trans (he'.trans (qSphere_axis hpa))
      change untwistWithAxis ell g u = _
      rw [hpu]
  refine ⟨gCont, ?_, ?_, ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    apply (restrictedQuotient_isQuotientMap hW).continuous_iff.mpr
    have he :
        (fun x : W => gCont x.1) ∘ restrictedQuotient ν hW =
          (fun x : W => untwistWithAxis ell g x.1) :=
      funext fun x => hvalue x.1 x.2
    change Continuous (((fun x : W => gCont x.1)) ∘ restrictedQuotient ν hW)
    rw [he]
    exact continuousOn_iff_continuous_domRestrict.mp (untwistWithAxis_continuous hWo ell hgc hAxis)
  · intro x hx
    obtain ⟨p, rfl⟩ := qSphere_surj ν x
    have hp := (same_image_mem hW rfl).mpr hx
    have hA := arg_of_nonzero (fun hn => hp.2 ((normal_zero p).mpr hn))
    rw [hvalue p hp.1, untwistWithAxis, ite_eq_left hp.2]
    exact (hDown p hp (normal p).arg hA).symm
  · intro x hx
    have he := hvalue x hx.1
    have hr : x ∉ regular := not_not.mpr hx.2
    rw [qSphere_axis hx.2, untwistWithAxis, ite_eq_right hr] at he
    exact he


private abbrev OneForm := (p : S4) → TangentSpace I p →L[ℝ] ℂ
private abbrev MatrixForm := Fin 2 → Fin 2 → OneForm

private abbrev formValue (A : MatrixForm) (p : S4) (v : TangentSpace I p) : Matrix2 :=
  Matrix.of (fun a b => A a b p v)

private abbrev formSmooth (A : OneForm) (W : Set S4) :=
  ContMDiffOn I (I.prod 𝓘(ℝ, E4 →L[ℝ] ℂ)) ∞
    (fun p : S4 => (⟨p, A p⟩ : Bundle.TotalSpace (E4 →L[ℝ] ℂ)
      (fun p : S4 => TangentSpace I p →L[ℝ] ℂ))) W

private abbrev formSmoothAt (A : OneForm) (x : S4) :=
  ContMDiffAt I (I.prod 𝓘(ℝ, E4 →L[ℝ] ℂ)) ∞
    (fun p : S4 => (⟨p, A p⟩ : Bundle.TotalSpace (E4 →L[ℝ] ℂ)
      (fun p : S4 => TangentSpace I p →L[ℝ] ℂ))) x

private abbrev tTriv (x : S4) := trivializationAt E4 (TangentSpace I) x

private abbrev formCoords (A : OneForm) (x y : S4) : E4 →L[ℝ] ℂ :=
  (A y).comp ((tTriv x).symmL ℝ y)

private theorem formSmoothAt_iff (A : OneForm) (x : S4) :
    formSmoothAt A x ↔ ContMDiffAt I 𝓘(ℝ, E4 →L[ℝ] ℂ) ∞ (formCoords A x) x := by
  have he (y : S4) : ContinuousLinearMap.inCoordinates E4 (TangentSpace I) ℂ (fun _ : S4 => ℂ)
        x y x y (A y) = formCoords A x y := by
    unfold ContinuousLinearMap.inCoordinates
    change ((Bundle.Trivial.trivialization S4 ℂ).continuousLinearMapAt ℝ y).comp _ = _
    rw [Bundle.Trivial.continuousLinearMapAt_trivialization, ContinuousLinearMap.id_comp]
  unfold formSmoothAt
  rw [contMDiffAt_hom_bundle]
  change (ContMDiffAt I I ∞ id x ∧ _) ↔ _
  simp only [contMDiffAt_id, true_and, he]

private theorem tTriv_base_nhds (x : S4) : (tTriv x).baseSet ∈ 𝓝 x :=
  (tTriv x).open_baseSet.mem_nhds (mem_baseSet_trivializationAt E4 (TangentSpace I) x)

private theorem smooth_pullback_form {s : S4 → S4} {x : S4} {A : OneForm}
    (hs : ContMDiffAt I I ∞ s x) (hA : formSmoothAt A (s x)) :
    formSmoothAt (fun y => (A (s y)).comp (mfderiv I I s y)) x := by
  apply (formSmoothAt_iff _ _).2
  have hcoords := ((formSmoothAt_iff _ _).1 hA).comp x hs
  have hd := hs.mfderiv_const (m := ∞) (by simp)
  apply (hcoords.clm_comp hd).congr_of_eventuallyEq
  filter_upwards [hs.continuousAt.eventually (tTriv_base_nhds (s x))] with y hy
  change formCoords (fun y => (A (s y)).comp (mfderiv I I s y)) x y =
    (formCoords A (s x) (s y)).comp (inTangentCoordinates I I id s (mfderiv I I s) x y)
  unfold formCoords inTangentCoordinates ContinuousLinearMap.inCoordinates
  ext v
  simp only [ContinuousLinearMap.comp_apply, id_eq,
    Bundle.Trivialization.symmL_continuousLinearMapAt (tTriv (s x)) hy]

private theorem smooth_scaled_form {f : S4 → ℂ} {x : S4} {A : OneForm}
    (hf : ContMDiffAt I 𝓘(ℝ, ℂ) ∞ f x) (hA : formSmoothAt A x) :
    formSmoothAt (fun y => (ContinuousLinearMap.mul ℝ ℂ (f y)).comp (A y)) x := by
  apply (formSmoothAt_iff _ _).2
  have hm := (ContinuousLinearMap.mul ℝ ℂ).contDiff.contMDiff.contMDiffAt.comp x hf
  have hc := hm.clm_comp ((formSmoothAt_iff _ _).1 hA)
  exact hc.congr_of_eventuallyEq (Filter.EventuallyEq.of_eq (funext fun _ => rfl))

private theorem smooth_sub_form {A B : OneForm} {x : S4}
    (hA : formSmoothAt A x) (hB : formSmoothAt B x) :
    formSmoothAt (fun y => A y - B y) x := by
  apply (formSmoothAt_iff _ _).2
  have h := ((formSmoothAt_iff _ _).1 hA).sub ((formSmoothAt_iff _ _).1 hB)
  apply h.congr_of_eventuallyEq
  exact Filter.EventuallyEq.of_eq (funext fun y => ContinuousLinearMap.ext fun v => rfl)

private def angleCLM (p : S4) : TangentSpace I p →L[ℝ] ℝ :=
  Complex.imCLM.comp ((ContinuousLinearMap.mul ℝ ℂ (normal p)⁻¹).comp (mvfderiv I normal p))

private theorem angleCLM_value (p : S4) (v : TangentSpace I p) :
    angleCLM p v = dAngle p v := by
  change ((normal p)⁻¹ * mvfderiv I normal p v).im = _
  rw [dAngle, div_eq_mul_inv, mul_comm]

private def correction (weightReal : ℝ) (a b : Fin 2) (p : S4) : TangentSpace I p →L[ℝ] ℂ :=
  (ContinuousLinearMap.mul ℝ ℂ (H a b)).comp (Complex.ofRealCLM.comp (weightReal • angleCLM p))

private theorem correction_value (weightReal : ℝ) (a b : Fin 2) (p : S4) (v : TangentSpace I p) :
    correction weightReal a b p v = (weightReal * dAngle p v) • H a b := by
  change H a b * ((weightReal * angleCLM p v : ℝ) : ℂ) = _
  rw [angleCLM_value, Complex.real_smul, mul_comm]

private theorem correction_smooth (weightReal : ℝ) (a b : Fin 2) {p : S4} (hp : p ∈ regular) :
    formSmoothAt (correction weightReal a b) p := by
  apply (formSmoothAt_iff _ _).2
  have hn : normal p ≠ 0 := fun h => hp ((normal_zero p).mpr h)
  have hInv := ((contDiffAt_inv ℝ hn : ContDiffAt ℝ ∞ Inv.inv (normal p)).contMDiffAt).comp p normal_smooth.contMDiffAt
  let F : ℂ →L[ℝ] ℂ := (ContinuousLinearMap.mul ℝ ℂ (H a b)).comp
    (Complex.ofRealCLM.comp (weightReal • Complex.imCLM))
  have hmult := (ContinuousLinearMap.mul ℝ ℂ).contDiff.contMDiff.contMDiffAt.comp p hInv
  have hD := (normal_smooth.contMDiffAt (x := p)).mfderiv_const (m := ∞) (by simp)
  have h := (contMDiffAt_const (c := F)).clm_comp (hmult.clm_comp hD)
  apply h.congr_of_eventuallyEq
  filter_upwards [] with y
  change (correction weightReal a b y).comp ((tTriv p).symmL ℝ y) =
    F.comp ((ContinuousLinearMap.mul ℝ ℂ (normal y)⁻¹).comp
      (inTangentCoordinates I 𝓘(ℝ, ℂ) id normal (mfderiv I 𝓘(ℝ, ℂ) normal) p y))
  unfold inTangentCoordinates ContinuousLinearMap.inCoordinates
  have he (w : ℂ) : (trivializationAt ℂ (TangentSpace 𝓘(ℝ, ℂ)) (normal p)).continuousLinearMapAt ℝ (normal y) w = w :=
    congrArg (fun L : ℂ →L[ℝ] ℂ => L w) (TangentBundle.continuousLinearMapAt_model_space (𝕜 := ℝ) (normal p) (normal y))
  ext v
  simp only [ContinuousLinearMap.comp_apply, he, id_eq]
  rfl

private abbrev equivariantForm (ν ell : ℕ) (W : Set S4) (A : MatrixForm) :=
  ∀ p ∈ regularWindow W, ∀ d (v : TangentSpace I p),
    formValue A (move ν d p) (mfderiv I I (move ν d) p v) =
      (τ ν ell d : Matrix2) * formValue A p v * (↑((τ ν ell d)⁻¹ : SU2) : Matrix2)

private theorem comp_given_invariant {q g : S4 → S4} {p : S4}
    (hq : MDifferentiableAt I I q (g p)) (hg : MDifferentiableAt I I g p)
    (hf : q ∘ g = q) (v : TangentSpace I p) :
    mfderiv I I q (g p) (mfderiv I I g p v) = mfderiv I I q p v := by
  rw [← mfderiv_comp_apply p hq hg v, hf]
private theorem qSphere_deriv_move {ν : ℕ} [NeZero ν] (d : DeckGroup ν)
    {p : S4} (hp : p ∈ regular) (v : TangentSpace I p) :
    mfderiv I I (qSphere ν) (move ν d p) (mfderiv I I (move ν d) p v) =
      mfderiv I I (qSphere ν) p v := by
  have hm : move ν d p ∈ regular := by
    rw [← qSphere_regular_iff ν (move ν d p), qSphere_move, qSphere_regular_iff]
    exact hp
  exact comp_given_invariant (q := qSphere ν) (g := move ν d) (p := p) (qSphere_mdiff ν hm)
    ((sphereRotate_smooth (angle ν d)).mdifferentiableAt (by simp)) (funext (qSphere_move ν d)) v

private def qInverse (ν : ℕ) [NeZero ν] (p : S4) : E4 →L[ℝ] E4 := by
  classical
  exact if hp : p ∈ regular then
    (LinearEquiv.ofBijective (mfderiv I I (qSphere ν) p : E4 →L[ℝ] E4).toLinearMap
      (qSphere_deriv_bijective ν hp)).symm.toLinearMap.toContinuousLinearMap
    else 0

private theorem qInverse_left {ν : ℕ} [NeZero ν] {p : S4} (hp : p ∈ regular)
    (v : TangentSpace I p) :
    qInverse ν p (mfderiv I I (qSphere ν) p v) = v := by
  classical
  let L : E4 ≃ₗ[ℝ] E4 := LinearEquiv.ofBijective (mfderiv I I (qSphere ν) p : E4 →L[ℝ] E4).toLinearMap (qSphere_deriv_bijective ν hp)
  rw [qInverse, dite_eq_left hp]
  change L.symm (L (v : E4)) = v
  exact L.symm_apply_apply _

private theorem qInverse_right {ν : ℕ} [NeZero ν] {p : S4} (hp : p ∈ regular)
    (v : TangentSpace I (qSphere ν p)) :
    mfderiv I I (qSphere ν) p (qInverse ν p v) = v := by
  classical
  let L : E4 ≃ₗ[ℝ] E4 := LinearEquiv.ofBijective (mfderiv I I (qSphere ν) p : E4 →L[ℝ] E4).toLinearMap (qSphere_deriv_bijective ν hp)
  rw [qInverse, dite_eq_left hp]
  change L (L.symm (v : E4)) = v
  exact L.apply_symm_apply _

private theorem cancel_deck_matrix (D L : SU2) (M : Matrix2) :
    (↑((D * L)⁻¹ : SU2) : Matrix2) * ((D : Matrix2) * M * (↑(D⁻¹ : SU2) : Matrix2)) *
      ((D * L : SU2) : Matrix2) = (↑(L⁻¹ : SU2) : Matrix2) * M * L := by
  have he (X : Matrix2) : (↑(D⁻¹ : SU2) : Matrix2) * ((D : Matrix2) * X) = X := by
    rw [← mul_assoc, show (↑(D⁻¹ : SU2) : Matrix2) * (D : Matrix2) = 1 by
      change ((↑(D⁻¹ * D : SU2)) : Matrix2) = 1; simp, one_mul]
  rw [_root_.mul_inv_rev]
  change ((↑(L⁻¹ : SU2) : Matrix2) * (↑(D⁻¹ : SU2) : Matrix2)) *
    ((D : Matrix2) * M * (↑(D⁻¹ : SU2) : Matrix2)) * ((D : Matrix2) * (L : Matrix2)) = _
  simp only [mul_assoc, he]

private def descendedForm (ν ell : ℕ) [NeZero ν] (A : MatrixForm) : MatrixForm :=
  fun a b x =>
    let p := liftChoice ν x
    (show TangentSpace I x →L[ℝ] ℂ from
      (ContinuousLinearMap.mul ℝ ℂ (twistScalar ell (normal p).arg a b)).comp
        ((A a b p).comp (qInverse ν p))) - correction ((ell : ℝ) / ν) a b x

private theorem descendedForm_value {ν ell : ℕ} [NeZero ν] {W : Set S4} {A : MatrixForm}
    (hW : windowSaturated ν W) (hA : equivariantForm ν ell W A)
    {p : S4} (hp : p ∈ regularWindow W) {θ : ℝ} (hθ : argRow p θ) (v : TangentSpace I p) :
    formValue (descendedForm ν ell A) (qSphere ν p) (mfderiv I I (qSphere ν) p v) =
      (↑((K ell θ)⁻¹ : SU2) : Matrix2) * formValue A p v * (K ell θ : Matrix2) -
        (((ell : ℝ) / ν) * dAngle (qSphere ν p) (mfderiv I I (qSphere ν) p v)) • H := by
  let p' := liftChoice ν (qSphere ν p)
  have hq : qSphere ν p' = qSphere ν p := liftChoice_right ν _
  have hp' := (same_image_mem hW hq).mpr ((same_image_mem hW rfl).mp hp)
  obtain ⟨d, he⟩ := (qSphere_fibers ν p p').mp hq.symm
  let v' : E4 := mfderiv I I (move ν d) p v
  have hd : mfderiv I I (qSphere ν) p' v' = mfderiv I I (qSphere ν) p v := by
    change mfderiv I I (qSphere ν) p' (mfderiv I I (move ν d) p v) = _
    rw [he]
    exact qSphere_deriv_move d hp.2 v
  have hv : formValue A p' v' =
      (τ ν ell d : Matrix2) * formValue A p v * (↑((τ ν ell d)⁻¹ : SU2) : Matrix2) := by
    change formValue A p' (mfderiv I I (move ν d) p v) = _
    rw [he]
    exact hA p hp d v
  have hAngle : argRow p' (normal p').arg :=
    arg_of_nonzero (fun h => hp'.2 ((normal_zero p').mpr h))
  have hK : K ell (normal p').arg = τ ν ell d * K ell θ := by
    rw [he] at hAngle ⊢
    exact row_twist ν ell d hθ hAngle
  have hcancel := cancel_deck_matrix (τ ν ell d) (K ell θ) (formValue A p v)
  ext a b
  change twistScalar ell (normal p').arg a b *
      A a b p' (qInverse ν p' (mfderiv I I (qSphere ν) p v)) -
      correction ((ell : ℝ) / ν) a b (qSphere ν p) (mfderiv I I (qSphere ν) p v) = _
  have hinv : qInverse ν p' (mfderiv I I (qSphere ν) p v) = v' := by
    rw [← hd]
    exact qInverse_left hp'.2 v'
  rw [hinv, correction_value]
  change _ - _ =
    ((↑((K ell θ)⁻¹ : SU2) : Matrix2) * formValue A p v * (K ell θ : Matrix2)) a b -
      (((ell : ℝ) / ν) * dAngle (qSphere ν p) (mfderiv I I (qSphere ν) p v)) • H a b
  congr 1
  change twistScalar ell (normal p').arg a b * (formValue A p' v') a b = _
  rw [← matrix_twist ell (normal p').arg (formValue A p' v') a b, hK, hv, hcancel]

private theorem localSection_chain {ν : ℕ} [NeZero ν] {x : S4} {s : S4 → S4}
    (hs : MDifferentiableAt I I s x) (hp : s x ∈ regular)
    (he : qSphere ν ∘ s =ᶠ[𝓝 x] id) (v : TangentSpace I x) :
    mfderiv I I (qSphere ν) (s x) (mfderiv I I s x v) = v := by
  have h := ((qSphere_mdiff ν hp).hasMFDerivAt.comp x hs.hasMFDerivAt).congr_of_eventuallyEq he.symm
  have hd := h.mfderiv
  rw [mfderiv_id] at hd
  exact (congrArg (fun L : E4 →L[ℝ] E4 => L v) hd).symm

private theorem descendedForm_smooth {ν ell : ℕ} [NeZero ν] {W : Set S4} {A : MatrixForm}
    (hWo : IsOpen W) (hW : windowSaturated ν W)
    (hAs : ∀ a b, formSmooth (A a b) (regularWindow W))
    (hA : equivariantForm ν ell W A) (a b : Fin 2) :
    formSmooth (descendedForm ν ell A a b) (regularWindow W) := by
  intro x hx
  apply ContMDiffAt.contMDiffWithinAt
  let p := liftChoice ν x
  have he : qSphere ν p = x := liftChoice_right ν x
  have hp := (same_image_mem hW he).mpr hx
  obtain ⟨s, hs, hsd, hright⟩ := qSphere_localSection ν hp.2
  rw [he] at hs hsd hright
  obtain ⟨α, hα, hrow⟩ := localArg hp.2
  have hNear : ∀ᶠ y in 𝓝 x, s y ∈ regularWindow W :=
    hsd.continuousAt.eventually (by rw [hs]; exact (hWo.inter regular_open).eventually_mem hp)
  have hAngles : ∀ᶠ y in 𝓝 x, argRow (s y) (α (s y)) :=
    hsd.continuousAt.eventually (by rw [hs]; exact hrow)
  have hDiffs : ∀ᶠ y in 𝓝 x, MDifferentiableAt I I s y :=
    by
      have h₁ : ContMDiffAt I I 1 s x := hsd.of_le (by simp)
      exact ((contMDiffAt_iff_contMDiffAt_nhds (n := 1) (by simp)).mp h₁).mono
        (fun _ h => h.mdifferentiableAt one_ne_zero)
  have hAng : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ α (s x) := by rwa [hs]
  have hCoeff := (twistScalar_smooth ell a b).contMDiff.contMDiffAt.comp x (hAng.comp x hsd)
  have hAAt : formSmoothAt (A a b) (s x) := by
    rw [hs]
    exact (hAs a b).contMDiffAt ((hWo.inter regular_open).mem_nhds hp)
  have hLocal := smooth_sub_form (smooth_scaled_form hCoeff (smooth_pullback_form hsd hAAt))
    (correction_smooth ((ell : ℝ) / ν) a b hx.2)
  apply hLocal.congr_of_eventuallyEq
  filter_upwards [hNear, hAngles, hDiffs, eventually_eventually_nhds.mpr hright] with
    y hpy hyθ hyD hyE
  have hqy : qSphere ν (s y) = y :=
    (show ∀ᶠ z in 𝓝 y, qSphere ν (s z) = z from hyE).self_of_nhds
  apply congrArg (fun w : TangentSpace I y →L[ℝ] ℂ =>
    (⟨y,w⟩ : Bundle.TotalSpace (E4 →L[ℝ] ℂ) (fun p : S4 => TangentSpace I p →L[ℝ] ℂ)))
  ext v
  have hValue := descendedForm_value hW hA hpy hyθ (mfderiv I I s y v)
  rw [localSection_chain hyD hpy.2 hyE v, hqy] at hValue
  have hEntry := congrArg (fun M : Matrix2 => M a b) hValue
  simp only [formValue, Matrix.of_apply, Matrix.sub_apply, Matrix.smul_apply, matrix_twist] at hEntry
  rw [← correction_value] at hEntry
  exact hEntry

theorem the_same_regular_chart_connection_descends_with_its_signed_angular_row :
    ExpectedActualType9 := by
  dsimp only [ExpectedActualType9]
  intro ν _ q ht hn ell W hWo hW A hAs hA
  have he := qSphere_unique ν ht hn
  subst q
  exact ⟨descendedForm ν ell A, descendedForm_smooth hWo hW hAs hA,
    fun _ hp _ v hθ => descendedForm_value hW hA hp hθ v⟩

end KnotHolonomy.ProofExecution20261113.OriginalCyclicSphereQuotientKeepsItsSameAngularConnection






