import KnotHolonomy.ProofExecution20261113.OriginalAngularDescentKeepsItsSameNativeChernDensity
import KnotHolonomy.ProofExecution20261113.OriginalNativeKillingReadbackGivesTheCoverChargeIntegral
import KnotHolonomy.ProofExecution20261113.OriginalASDRoundBubblesBoundTheirActualProtectedExtraction
import KnotHolonomy.ProofExecution20261113.OriginalObservedCountableConnectionHasItsSameInvertedExterior
import KnotHolonomy.ProofExecution20261113.OriginalUnitBallDilationPreservesItsActualFormFiberNorms
import KnotHolonomy.ProofExecution20261113.OriginalSphereChargeAndItsSameKernelExcludeSubthresholdEnergy

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 17000000
open Set Filter Function MeasureTheory Matrix Bundle Manifold CategoryTheory DifferentialGeometry.Topology Module KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofExecution20261113
open scoped _root_.Topology ContDiff Manifold ENNReal BigOperators InnerProductSpace Matrix Matrix.Norms.Elementwise Bundle MeasureTheory Interval

namespace KnotHolonomy.ProofExecution20261113.OriginalNativeSphereCurvatureHasItsSamePhysicalEnergy
universe u

def ExpectedActualType0 : Prop := (
  ∀ T : ASDAdjoint.AdjointModel, S4StereographicMetric.physicalFiberSquare (ASDAdjoint.modelMatrix T) = ‖T‖ ^ 2
)

def ExpectedActualType1 : Prop := (
  ∀ F : Fin 4 → Fin 4 → ASDAdjoint.AdjointModel,
   (∀ i j, F j i = -F i j) →
   S4StereographicMetric.physicalSixPair (fun i j => ASDAdjoint.modelMatrix (F i j)) =
   OriginalUnitBallDilationPreservesItsActualFormFiberNorms.coordinateTwoSquare F
)

def ExpectedActualType2 : Prop := (
  ∀ (g : KnotHolonomy.Analysis.SU2BoundaryPlane.SU2) (F : Fin 4 → Fin 4 → Matrix (Fin 2) (Fin 2) ℂ),
   let U := (g : Matrix (Fin 2) (Fin 2) ℂ)
   let D := (↑(g⁻¹) : Matrix (Fin 2) (Fin 2) ℂ)
   S4StereographicMetric.physicalSixPair (fun i j => U * F i j * D) = S4StereographicMetric.physicalSixPair F
)

def ExpectedActualType3 : Prop := (
  ∀ (c : Bool) (x : S4StereographicMetric.E4),
   S4OutwardRoundVolume.outwardRoundVolume (S4StereographicMetric.sphereMap c x) (S4StereographicMetric.nativeFrame c x) = 1 ∧
   ∀ i j, S4StereographicMetric.roundInner (S4StereographicMetric.sphereMap c x) (S4StereographicMetric.nativeFrame c x i) (S4StereographicMetric.nativeFrame c x j) =
     if i = j then 1 else 0
)

def ExpectedActualType4 : Prop := (
  let S4 := S4StereographicMetric.S4
   let X := S4StereographicMetric.E4
   let V := fun p : S4 => TangentSpace (𝓡 4) p
   ∃ (c : S4 → Bool) (x : S4 → X) (h : ∀ p, S4StereographicMetric.sphereMap (c p) (x p) = p)
     (e : (p : S4) → Fin 4 → V p),
     (∀ p i, e p i = Eq.mp (congrArg V (h p)) (S4StereographicMetric.nativeFrame (c p) (x p) i)) ∧
     (∀ p, S4OutwardRoundVolume.outwardRoundVolume p (e p) = 1) ∧
     ∀ p i j, S4StereographicMetric.roundInner p (e p i) (e p j) = if i = j then 1 else 0
)

def ExpectedActualType5 : Prop := (
  ∀ (E : ASDSectors.NativeSU2Bundle.{u} S4StereographicMetric.S4)
  (A : CovariantDerivative (𝓡 4) ASDSectors.SU2Model E.Fiber)
  (hA : CovariantDerivative.ContMDiffCovariantDerivative A ∞)
  (hC : ∀ (f : S4StereographicMetric.S4 → ℂ) (s : (q : S4StereographicMetric.S4) → E.Fiber q),
    ContMDiff (𝓡 4) 𝓘(ℝ, ℂ) ∞ f →
    ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
      (fun q => Bundle.TotalSpace.mk' ASDSectors.SU2Model q (s q)) →
    ∀ (q : S4StereographicMetric.S4) (v : TangentSpace (𝓡 4) q),
      A (fun t => f t • s t) q v = f q • A s q v + (mvfderiv (𝓡 4) f q v) • s q),
let S4 := S4StereographicMetric.S4;
let V := fun p : S4 => TangentSpace (𝓡 4) p;
let K := fun (a p : S4) (hp : p ∈ (S4LocalTwistedCharts.fundamentalChart E a).baseSet)
    (v w : V p) =>
  S4NativeGaugeCurvatureBivector.fundamentalGaugeCurvatureOnBivectors E A hA hC a p hp
    (exteriorPower.ιMulti ℝ 2 ![v,w]);
let _wedge := fun (a p : S4) (hp : p ∈ (S4LocalTwistedCharts.fundamentalChart E a).baseSet)
    (e : Fin 4 → V p) =>
  (2 : ℂ) * Matrix.trace
    (K a p hp (e 0) (e 1) * K a p hp (e 2) (e 3) -
      K a p hp (e 0) (e 2) * K a p hp (e 1) (e 3) +
      K a p hp (e 0) (e 3) * K a p hp (e 1) (e 2));
let X := S4StereographicMetric.E4
  ∀ (c : Bool) (x : X) (a : S4)
    (hp : S4StereographicMetric.sphereMap c x ∈ (S4LocalTwistedCharts.fundamentalChart E a).baseSet),
  let F := fun i j : Fin 4 => K a (S4StereographicMetric.sphereMap c x) hp
    (S4StereographicMetric.nativeTangent c x (S4StereographicMetric.basis i)) (S4StereographicMetric.nativeTangent c x (S4StereographicMetric.basis j));
  let Fhat := fun i j : Fin 4 => K a (S4StereographicMetric.sphereMap c x) hp
    (S4StereographicMetric.nativeFrame c x i) (S4StereographicMetric.nativeFrame c x j);
  (∀ i j, Fhat i j = (S4StereographicMetric.conformalFactor x)⁻¹ ^ 2 • F i j) ∧
   S4StereographicMetric.physicalSixPair Fhat * S4StereographicMetric.conformalDensity x = S4StereographicMetric.physicalSixPair F
)

def ExpectedActualType6 : Prop := (
  ∀ (E : ASDSectors.NativeSU2Bundle.{u} S4StereographicMetric.S4)
  (A : CovariantDerivative (𝓡 4) ASDSectors.SU2Model E.Fiber)
  (hA : CovariantDerivative.ContMDiffCovariantDerivative A ∞)
  (hC : ∀ (f : S4StereographicMetric.S4 → ℂ) (s : (q : S4StereographicMetric.S4) → E.Fiber q),
    ContMDiff (𝓡 4) 𝓘(ℝ, ℂ) ∞ f →
    ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
      (fun q => Bundle.TotalSpace.mk' ASDSectors.SU2Model q (s q)) →
    ∀ (q : S4StereographicMetric.S4) (v : TangentSpace (𝓡 4) q),
      A (fun t => f t • s t) q v = f q • A s q v + (mvfderiv (𝓡 4) f q v) • s q),
let S4 := S4StereographicMetric.S4;
let V := fun p : S4 => TangentSpace (𝓡 4) p;
let K := fun (a p : S4) (hp : p ∈ (S4LocalTwistedCharts.fundamentalChart E a).baseSet)
    (v w : V p) =>
  S4NativeGaugeCurvatureBivector.fundamentalGaugeCurvatureOnBivectors E A hA hC a p hp
    (exteriorPower.ιMulti ℝ 2 ![v,w]);
let _wedge := fun (a p : S4) (hp : p ∈ (S4LocalTwistedCharts.fundamentalChart E a).baseSet)
    (e : Fin 4 → V p) =>
  (2 : ℂ) * Matrix.trace
    (K a p hp (e 0) (e 1) * K a p hp (e 2) (e 3) -
      K a p hp (e 0) (e 2) * K a p hp (e 1) (e 3) +
      K a p hp (e 0) (e 3) * K a p hp (e 1) (e 2));
let X := S4StereographicMetric.E4
  ∀ (c : Bool) (x : X) (a : S4)
    (hp : S4StereographicMetric.sphereMap c x ∈ (S4LocalTwistedCharts.fundamentalChart E a).baseSet),
  let F := fun i j : Fin 4 => K a (S4StereographicMetric.sphereMap c x) hp
    (S4StereographicMetric.nativeTangent c x (S4StereographicMetric.basis i)) (S4StereographicMetric.nativeTangent c x (S4StereographicMetric.basis j));
  let Fhat := fun i j : Fin 4 => K a (S4StereographicMetric.sphereMap c x) hp
    (S4StereographicMetric.nativeFrame c x i) (S4StereographicMetric.nativeFrame c x j);
  
   (∀ i j, (F i j).conjTranspose = -F i j) →
   (F 2 3 = -F 0 1 ∧ F 1 3 = F 0 2 ∧ F 1 2 = -F 0 3) →
   (∀ i j, (Fhat i j).conjTranspose = -Fhat i j) ∧
    Fhat 2 3 = -Fhat 0 1 ∧ Fhat 1 3 = Fhat 0 2 ∧ Fhat 1 2 = -Fhat 0 3 ∧
    (∀ (i j : Fin 4), (Fhat i j = 0) ↔ (F i j = 0))
)

def ExpectedActualType7 : Prop := (
  ∀ (E : ASDSectors.NativeSU2Bundle.{u} S4StereographicMetric.S4)
  (A : CovariantDerivative (𝓡 4) ASDSectors.SU2Model E.Fiber)
  (hA : CovariantDerivative.ContMDiffCovariantDerivative A ∞)
  (hC : ∀ (f : S4StereographicMetric.S4 → ℂ) (s : (q : S4StereographicMetric.S4) → E.Fiber q),
    ContMDiff (𝓡 4) 𝓘(ℝ, ℂ) ∞ f →
    ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
      (fun q => Bundle.TotalSpace.mk' ASDSectors.SU2Model q (s q)) →
    ∀ (q : S4StereographicMetric.S4) (v : TangentSpace (𝓡 4) q),
      A (fun t => f t • s t) q v = f q • A s q v + (mvfderiv (𝓡 4) f q v) • s q),
let S4 := S4StereographicMetric.S4;
let V := fun p : S4 => TangentSpace (𝓡 4) p;
let K := fun (a p : S4) (hp : p ∈ (S4LocalTwistedCharts.fundamentalChart E a).baseSet)
    (v w : V p) =>
  S4NativeGaugeCurvatureBivector.fundamentalGaugeCurvatureOnBivectors E A hA hC a p hp
    (exteriorPower.ιMulti ℝ 2 ![v,w]);
let wedge := fun (a p : S4) (hp : p ∈ (S4LocalTwistedCharts.fundamentalChart E a).baseSet)
    (e : Fin 4 → V p) =>
  (2 : ℂ) * Matrix.trace
    (K a p hp (e 0) (e 1) * K a p hp (e 2) (e 3) -
      K a p hp (e 0) (e 2) * K a p hp (e 1) (e 3) +
      K a p hp (e 0) (e 3) * K a p hp (e 1) (e 2));
∀ (wedgeForm : (p : S4) → AlternatingMap ℝ (V p) ℂ (Fin 4)) (density : S4 → ℂ),
  (∀ (a p : S4) (hp : p ∈ (S4LocalTwistedCharts.fundamentalChart E a).baseSet)
    (e : Fin 4 → V p), wedgeForm p e = wedge a p hp e) →
  (∀ (p : S4) (e : Fin 4 → V p),
    wedgeForm p e = (S4OutwardRoundVolume.outwardRoundVolume p e : ℂ) * density p) →
let E4 := S4StereographicMetric.E4;
letI : MeasurableSpace S4 := S4RoundVolume.borelMeasurableSpace;
letI : BorelSpace S4 := S4RoundVolume.borelSpace;
let _μ := S4RoundVolume.roundVolume;
let _S := ↥(Metric.sphere (0 : E4) 1);
let _σ := (volume : Measure E4).toSphere;
let _O := {x : E4 | (1 / 2 : ℝ) < ‖x‖ ∧ ‖x‖ < 2};
let _U := Metric.ball (0 : E4) 2;
let _qIn := S4StereographicMetric.sphereMap true;
let _qOut := S4StereographicMetric.sphereMap false;
let _b := S4StereographicMetric.basis;
let Frame := Fin 2 → (p : S4) → E.Fiber p;
let _Good := fun (W : Set S4) (s : Frame) =>
  IsOpen W ∧
    (∀ j : Fin 2, ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
      (fun p => Bundle.TotalSpace.mk' ASDSectors.SU2Model p (s j p)) W) ∧
    ∀ p ∈ W, Orthonormal ℂ (fun j : Fin 2 => s j p) ∧
      E.determinant p (fun j : Fin 2 => s j p) = 1 ∧
      ∀ v : E.Fiber p, (∑ j : Fin 2, inner ℂ (s j p) v • s j p) = v;
∀ (chart : S4 → S4)
  (ok : ∀ p, p ∈ (S4LocalTwistedCharts.fundamentalChart E (chart p)).baseSet)
  (e : (p : S4) → Fin 4 → V p)
  (_hVol : ∀ p, S4OutwardRoundVolume.outwardRoundVolume p (e p) = 1),
  let F := fun (p : S4) (i j : Fin 4) => K (chart p) p (ok p) (e p i) (e p j)
  (∀ p i j, (F p i j).conjTranspose = -F p i j) → (∀ p, F p 2 3 = -F p 0 1 ∧ F p 1 3 = F p 0 2 ∧ F p 1 2 = -F p 0 3) →
  ∀ p, S4StereographicMetric.physicalSixPair (F p) = (density p).re / 2 ∧ 0 ≤ S4StereographicMetric.physicalSixPair (F p)
)

def ExpectedActualType8 : Prop := (
  let S4 := S4StereographicMetric.S4
  let X := S4StereographicMetric.E4
  letI : MeasurableSpace S4 := S4RoundVolume.borelMeasurableSpace
  letI : BorelSpace S4 := S4RoundVolume.borelSpace
  let μ := S4RoundVolume.roundVolume
  ∀ (energy : S4 → ℝ), Integrable energy μ →
  ∀ c : Bool,
    Integrable (fun x : X => energy (S4StereographicMetric.sphereMap c x) * S4StereographicMetric.conformalDensity x)
      (volume : Measure X) ∧
    (∫ p, energy p ∂μ) =
      ∫ x : X, energy (S4StereographicMetric.sphereMap c x) * S4StereographicMetric.conformalDensity x
)

def ExpectedActualType9 : Prop := (
  ∀ (E : ASDSectors.NativeSU2Bundle.{u} S4StereographicMetric.S4)
  (A : CovariantDerivative (𝓡 4) ASDSectors.SU2Model E.Fiber)
  (hA : CovariantDerivative.ContMDiffCovariantDerivative A ∞)
  (hC : ∀ (f : S4StereographicMetric.S4 → ℂ) (s : (q : S4StereographicMetric.S4) → E.Fiber q),
    ContMDiff (𝓡 4) 𝓘(ℝ, ℂ) ∞ f →
    ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
      (fun q => Bundle.TotalSpace.mk' ASDSectors.SU2Model q (s q)) →
    ∀ (q : S4StereographicMetric.S4) (v : TangentSpace (𝓡 4) q),
      A (fun t => f t • s t) q v = f q • A s q v + (mvfderiv (𝓡 4) f q v) • s q),
let S4 := S4StereographicMetric.S4;
let V := fun p : S4 => TangentSpace (𝓡 4) p;
let K := fun (a p : S4) (hp : p ∈ (S4LocalTwistedCharts.fundamentalChart E a).baseSet)
    (v w : V p) =>
  S4NativeGaugeCurvatureBivector.fundamentalGaugeCurvatureOnBivectors E A hA hC a p hp
    (exteriorPower.ιMulti ℝ 2 ![v,w]);
let wedge := fun (a p : S4) (hp : p ∈ (S4LocalTwistedCharts.fundamentalChart E a).baseSet)
    (e : Fin 4 → V p) =>
  (2 : ℂ) * Matrix.trace
    (K a p hp (e 0) (e 1) * K a p hp (e 2) (e 3) -
      K a p hp (e 0) (e 2) * K a p hp (e 1) (e 3) +
      K a p hp (e 0) (e 3) * K a p hp (e 1) (e 2));
∀ (wedgeForm : (p : S4) → AlternatingMap ℝ (V p) ℂ (Fin 4)) (density : S4 → ℂ),
  ∀ (hWedge : ∀ (a p : S4) (hp : p ∈ (S4LocalTwistedCharts.fundamentalChart E a).baseSet)
    (e : Fin 4 → V p), wedgeForm p e = wedge a p hp e),

  ∀ (hDensity : ∀ (p : S4) (e : Fin 4 → V p),
    wedgeForm p e = (S4OutwardRoundVolume.outwardRoundVolume p e : ℂ) * density p),

let E4 := S4StereographicMetric.E4;
letI : MeasurableSpace S4 := S4RoundVolume.borelMeasurableSpace;
letI : BorelSpace S4 := S4RoundVolume.borelSpace;
let μ := S4RoundVolume.roundVolume;
let _S := ↥(Metric.sphere (0 : E4) 1);
let _σ := (volume : Measure E4).toSphere;
let _O := {x : E4 | (1 / 2 : ℝ) < ‖x‖ ∧ ‖x‖ < 2};
let _U := Metric.ball (0 : E4) 2;
let _qIn := S4StereographicMetric.sphereMap true;
let _qOut := S4StereographicMetric.sphereMap false;
let _b := S4StereographicMetric.basis;
let Frame := Fin 2 → (p : S4) → E.Fiber p;
let _Good := fun (W : Set S4) (s : Frame) =>
  IsOpen W ∧
    (∀ j : Fin 2, ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
      (fun p => Bundle.TotalSpace.mk' ASDSectors.SU2Model p (s j p)) W) ∧
    ∀ p ∈ W, Orthonormal ℂ (fun j : Fin 2 => s j p) ∧
      E.determinant p (fun j : Fin 2 => s j p) = 1 ∧
      ∀ v : E.Fiber p, (∑ j : Fin 2, inner ℂ (s j p) v • s j p) = v;
∀ (chart : S4 → S4)
  (ok : ∀ p, p ∈ (S4LocalTwistedCharts.fundamentalChart E (chart p)).baseSet)
  (e : (p : S4) → Fin 4 → V p)
  (hVol : ∀ p, S4OutwardRoundVolume.outwardRoundVolume p (e p) = 1),
  let F := fun (p : S4) (i j : Fin 4) => K (chart p) p (ok p) (e p i) (e p j)
  ∀ (hSkew : (∀ p i j, (F p i j).conjTranspose = -F p i j)) (hASD : (∀ p, F p 2 3 = -F p 0 1 ∧ F p 1 3 = F p 0 2 ∧ F p 1 2 = -F p 0 3)) (hNonflat : (∃ p, F p 0 1 ≠ 0 ∨ F p 0 2 ≠ 0 ∨ F p 0 3 ≠ 0))
    (hCont : Continuous density) (hInt : Integrable density μ),
    type_of% (@KnotHolonomy.ProofExecution20261113.OriginalASDRoundBubblesBoundTheirActualProtectedExtraction.the_same_round_asd_sphere_has_its_actual_weak_energy_gap.{u}
      E A hA hC wedgeForm density hWedge hDensity chart ok e hVol hSkew hASD hNonflat hCont hInt)
)

def ExpectedActualType10 : Prop := (
  let S4 := S4StereographicMetric.S4
  let _X := S4StereographicMetric.E4
  letI : MeasurableSpace S4 := S4RoundVolume.borelMeasurableSpace
  letI : BorelSpace S4 := S4RoundVolume.borelSpace
  let μ := S4RoundVolume.roundVolume
  
  ∀ (up down : S4 → ℂ) (energy : S4 → ℝ), Integrable up μ → Integrable down μ →
    (∀ p, energy p = (up p).re / 2) →
    ∀ (ν : ℕ), 0 < ν →
    (1 / (8 * (Real.pi : ℂ)^2)) * (∫ p, up p ∂μ) =
      (ν : ℂ) * ((1 / (8 * (Real.pi : ℂ)^2)) * (∫ p, down p ∂μ)) →
    ∀ (axis : Bool),
      let orbit : ℕ := if axis then 1 else ν
      let κ := ((1 / (8 * (Real.pi : ℂ)^2)) * (∫ p, down p ∂μ)).re
      ((orbit : ℝ) / (ν : ℝ)) * (∫ p, energy p ∂μ) = (orbit : ℝ) * (4 * Real.pi ^ 2) * κ
)

def ExpectedActualType11 : Prop := (
  let S4 := S4StereographicMetric.S4
  let _X := S4StereographicMetric.E4
  letI : MeasurableSpace S4 := S4RoundVolume.borelMeasurableSpace
  letI : BorelSpace S4 := S4RoundVolume.borelSpace
  let μ := S4RoundVolume.roundVolume
  
  ∀ (upDensity : S4 → ℂ) (energy : S4 → ℝ), Integrable upDensity μ →
    (∀ p, energy p = (upDensity p).re / 2) →
    ∀ (ν : ℕ), 0 < ν →
      let κ := ((1 / (8 * (Real.pi : ℂ)^2)) * (∫ p, upDensity p ∂μ)).re / (ν : ℝ)
      (∫ p, energy p ∂μ) / (ν : ℝ) = (4 * Real.pi ^ 2) * κ
)


private theorem a185_charge_re (z : ℂ) :
    ((1 / (8 * (Real.pi : ℂ)^2)) * z).re = z.re / (8 * Real.pi^2) := by
  have hDen : (8 : ℂ) * (Real.pi : ℂ)^2 = ((8 * Real.pi^2 : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [div_mul_eq_mul_div, one_mul, hDen, Complex.div_ofReal_re]

private theorem a185_integral_energy {S : Type*} [MeasurableSpace S] {μ : Measure S}
    (up : S → ℂ) (energy : S → ℝ) (hUp : Integrable up μ)
    (hE : ∀ p, energy p = (up p).re / 2) :
    (∫ p, energy p ∂μ) = (∫ p, up p ∂μ).re / 2 := by
  have hF : energy = fun p => (2 : ℝ)⁻¹ * (up p).re := by
    funext p
    exact (hE p).trans (div_eq_inv_mul (up p).re 2)
  rw [hF, integral_const_mul]
  have hRe : (∫ p, (up p).re ∂μ) = (∫ p, up p ∂μ).re :=
    Complex.reCLM.integral_comp_comm hUp
  rw [hRe, div_eq_inv_mul]

theorem the_same_b911_cover_charge_transfers_to_the_actual_physical_orbit_energy :
    ExpectedActualType10 := by
  dsimp only [ExpectedActualType10]
  intro up down energy hUp _ hE ν hν hCover axis
  letI : MeasurableSpace S4StereographicMetric.S4 := S4RoundVolume.borelMeasurableSpace
  letI : BorelSpace S4StereographicMetric.S4 := S4RoundVolume.borelSpace
  have hνR : (ν : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hν)
  have hπ : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  have hCharge := congrArg Complex.re hCover
  rw [a185_charge_re, Complex.mul_re] at hCharge
  simp only [Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero, a185_charge_re] at hCharge
  rw [a185_integral_energy up energy hUp hE, a185_charge_re]
  have hNorm : (∫ p, up p ∂S4RoundVolume.roundVolume).re / 2 =
      (4 * Real.pi^2) * ((∫ p, up p ∂S4RoundVolume.roundVolume).re / (8 * Real.pi^2)) := by
    field_simp [hπ] <;> ring
  rw [hNorm, hCharge]
  field_simp [hνR] <;> ring

theorem the_same_b924_density_reads_the_actual_exterior_energy_in_the_original_normalization :
    ExpectedActualType11 := by
  dsimp only [ExpectedActualType11]
  intro upDensity energy hUp hE ν hν
  letI : MeasurableSpace S4StereographicMetric.S4 := S4RoundVolume.borelMeasurableSpace
  letI : BorelSpace S4StereographicMetric.S4 := S4RoundVolume.borelSpace
  have hνR : (ν : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hν)
  rw [a185_integral_energy upDensity energy hUp hE, a185_charge_re]
  field_simp [hνR, ne_of_gt Real.pi_pos] <;> ring



private abbrev a185Mat := Matrix (Fin 2) (Fin 2) ℂ
private abbrev a185SU2 := KnotHolonomy.Analysis.SU2BoundaryPlane.SU2

private theorem a185Sum4 {R : Type*} [AddCommMonoid R] (f : Fin 4 → R) :
    (∑ i : Fin 4, f i) = f 0 + f 1 + f 2 + f 3 := by
  have h1 : (0 : Fin 3).succ = (1 : Fin 4) := by decide
  have h2 : (0 : Fin 2).succ.succ = (2 : Fin 4) := by decide
  have h3 : (0 : Fin 1).succ.succ.succ = (3 : Fin 4) := by decide
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, add_assoc, h1, h2, h3]

private theorem a185SixRows (F : Fin 4 → Fin 4 → a185Mat) :
    S4StereographicMetric.physicalSixPair F =
      S4StereographicMetric.physicalFiberSquare (F 0 1) +
      S4StereographicMetric.physicalFiberSquare (F 0 2) +
      S4StereographicMetric.physicalFiberSquare (F 0 3) +
      S4StereographicMetric.physicalFiberSquare (F 1 2) +
      S4StereographicMetric.physicalFiberSquare (F 1 3) +
      S4StereographicMetric.physicalFiberSquare (F 2 3) := by
  have h00 : ¬ (0 : Fin 4) < 0 := by decide
  have h01 : (0 : Fin 4) < 1 := by decide
  have h02 : (0 : Fin 4) < 2 := by decide
  have h03 : (0 : Fin 4) < 3 := by decide
  have h10 : ¬ (1 : Fin 4) < 0 := by decide
  have h11 : ¬ (1 : Fin 4) < 1 := by decide
  have h12 : (1 : Fin 4) < 2 := by decide
  have h13 : (1 : Fin 4) < 3 := by decide
  have h20 : ¬ (2 : Fin 4) < 0 := by decide
  have h21 : ¬ (2 : Fin 4) < 1 := by decide
  have h22 : ¬ (2 : Fin 4) < 2 := by decide
  have h23 : (2 : Fin 4) < 3 := by decide
  have h30 : ¬ (3 : Fin 4) < 0 := by decide
  have h31 : ¬ (3 : Fin 4) < 1 := by decide
  have h32 : ¬ (3 : Fin 4) < 2 := by decide
  have h33 : ¬ (3 : Fin 4) < 3 := by decide
  simp only [S4StereographicMetric.physicalSixPair, a185Sum4,
    h00, h01, h02, h03, h10, h11, h12, h13,
    h20, h21, h22, h23, h30, h31, h32, h33,
    ite_true, ite_false, zero_add, add_zero, add_assoc]

theorem the_actual_adjoint_entry_read_has_the_same_normalized_physical_fiber_square :
    ExpectedActualType0 := by
  intro T
  let b := EuclideanSpace.basisFun (Fin 2) ℂ
  have hm : ASDAdjoint.modelMatrix T = LinearMap.toMatrix b.toBasis b.toBasis
      (ASDAdjoint.AdjointFiber.toEnd ASDSectors.SU2Model T).toLinearMap := by
    ext i j
    simp [ASDAdjoint.modelMatrix, LinearMap.toMatrix_apply, b]
  have hs : (ASDAdjoint.AdjointFiber.toEnd ASDSectors.SU2Model T).adjoint =
      -(ASDAdjoint.AdjointFiber.toEnd ASDSectors.SU2Model T) := by
    have h := T.property.1
    change star T.val = -T.val at h
    exact h
  have h := ASDAdjoint.AdjointFiber.norm_sq_trace ASDSectors.SU2Model T
  rw [LinearMap.trace_eq_matrix_trace ℂ b.toBasis] at h
  rw [ContinuousLinearMap.toLinearMap_comp, LinearMap.toMatrix_comp b.toBasis b.toBasis b.toBasis,
    hs] at h
  simp only [ContinuousLinearMap.toLinearMap_neg, map_neg, ← hm,
    Matrix.neg_mul, Matrix.trace_neg, Complex.neg_re] at h
  unfold S4StereographicMetric.physicalFiberSquare
  linarith

theorem the_same_physical_two_form_square_is_its_unordered_six_native_pairs :
    ExpectedActualType1 := by
  intro F hSkew
  have hdiag (i : Fin 4) : F i i = 0 := by
    have h : (2 : ℝ) • F i i = 0 := by
      rw [two_smul]
      calc
        _ = F i i + -F i i := congrArg (F i i + ·) (hSkew i i)
        _ = 0 := add_neg_cancel _
    exact (smul_eq_zero.mp h).resolve_left (by norm_num)
  have hback (i j : Fin 4) : ‖F j i‖ ^ 2 = ‖F i j‖ ^ 2 := by
    rw [hSkew i j, norm_neg]
  have hrow (i j : Fin 4) :
      S4StereographicMetric.physicalFiberSquare (ASDAdjoint.modelMatrix (F i j)) = ‖F i j‖ ^ 2 :=
    the_actual_adjoint_entry_read_has_the_same_normalized_physical_fiber_square (F i j)
  rw [a185SixRows]
  simp only [hrow, OriginalUnitBallDilationPreservesItsActualFormFiberNorms.coordinateTwoSquare]
  simp only [a185Sum4, hdiag, norm_zero, hback 0 1, hback 0 2, hback 0 3,
    hback 1 2, hback 1 3, hback 2 3]
  ring

private theorem a185ConjugateSq (g : a185SU2) (M : a185Mat) :
    S4StereographicMetric.physicalFiberSquare
      ((g : a185Mat) * M * ((g⁻¹ : a185SU2) : a185Mat)) =
      S4StereographicMetric.physicalFiberSquare M := by
  let U : a185Mat := g
  let D : a185Mat := (g⁻¹ : a185SU2)
  have hDU : D * U = 1 := by
    change ((g⁻¹ * g : a185SU2) : a185Mat) = 1
    simp
  have hm : (U * M * D) * (U * M * D) = U * (M * M) * D := by
    calc
      _ = U * M * (D * U) * M * D := by simp only [mul_assoc]
      _ = _ := by simp only [hDU, mul_one, mul_assoc]
  have ht : Matrix.trace (U * (M * M) * D) = Matrix.trace (M * M) := by
    rw [Matrix.trace_mul_comm (U * (M * M)) D, ← mul_assoc, hDU, one_mul]
  change S4StereographicMetric.physicalFiberSquare (U * M * D) = _
  unfold S4StereographicMetric.physicalFiberSquare
  rw [hm, ht]

theorem the_same_su2_chart_change_preserves_the_actual_physical_six_pair_square :
    ExpectedActualType2 := by
  intro g F
  simp only [S4StereographicMetric.physicalSixPair, a185ConjugateSq]

private theorem a185ScalarFiberSquare (r : ℝ) (M : a185Mat) :
    S4StereographicMetric.physicalFiberSquare (r • M) =
      r ^ 2 * S4StereographicMetric.physicalFiberSquare M := by
  have hm : (r • M) * (r • M) = (r * r) • (M * M) := by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  unfold S4StereographicMetric.physicalFiberSquare
  rw [hm, Matrix.trace_smul]
  change -(((↑(r * r) : ℂ) * Matrix.trace (M * M))).re / 2 =
    r ^ 2 * (-(Matrix.trace (M * M)).re / 2)
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  ring

private theorem a185ScalarSixSquare (r : ℝ) (F : Fin 4 → Fin 4 → a185Mat) :
    S4StereographicMetric.physicalSixPair (fun i j => r • F i j) =
      r ^ 2 * S4StereographicMetric.physicalSixPair F := by
  simp only [a185SixRows, a185ScalarFiberSquare]
  ring

theorem the_actual_native_bivector_curvature_scales_in_the_same_positive_stereographic_frame :
    ExpectedActualType5.{u} := by
  intro E A hA hC S4 V K _wedge X c x a hp F Fhat
  let p := S4StereographicMetric.sphereMap c x
  let r := (S4StereographicMetric.conformalFactor x)⁻¹
  let v (i : Fin 4) : V p :=
    S4StereographicMetric.nativeTangent c x (S4StereographicMetric.basis i)
  let L := S4NativeGaugeCurvatureBivector.fundamentalGaugeCurvatureOnBivectors E A hA hC a p hp
  have hscale (i j : Fin 4) : Fhat i j = r ^ 2 • F i j := by
    change L (exteriorPower.ιMulti ℝ 2 ![r • v i,r • v j]) =
      r ^ 2 • L (exteriorPower.ιMulti ℝ 2 ![v i,v j])
    have hv :
        (![r • v i,r • v j] : Fin 2 → V p) =
          (fun k : Fin 2 => r • (![v i,v j] : Fin 2 → V p) k) := by
      funext k
      fin_cases k <;> rfl
    rw [hv, (exteriorPower.ιMulti ℝ 2).map_smul_univ]
    simp only [Fin.prod_univ_two, map_smul, pow_two]
  refine ⟨hscale, ?_⟩
  have hfun : Fhat = fun i j => r ^ 2 • F i j := funext fun i => funext (hscale i)
  have hFactorNZ : S4StereographicMetric.conformalFactor x ≠ 0 :=
    ne_of_gt (S4StereographicMetric.conformalFactor_positive x)
  rw [hfun, a185ScalarSixSquare]
  unfold S4StereographicMetric.conformalDensity
  dsimp only [r]
  field_simp [hFactorNZ] <;> ring

theorem the_same_native_stereographic_asd_rows_transport_to_its_round_unit_frame :
    ExpectedActualType6.{u} := by
  intro E A hA hC S4 V K _wedge X c x a hp F Fhat hSkew hASD
  have hscale (i j : Fin 4) :
      Fhat i j = (S4StereographicMetric.conformalFactor x)⁻¹ ^ 2 • F i j :=
    (the_actual_native_bivector_curvature_scales_in_the_same_positive_stereographic_frame
      E A hA hC c x a hp).1 i j
  have hr : (S4StereographicMetric.conformalFactor x)⁻¹ ^ 2 ≠ 0 :=
    pow_ne_zero _ (inv_ne_zero (ne_of_gt (S4StereographicMetric.conformalFactor_positive x)))
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i j
    rw [hscale i j, Matrix.conjTranspose_smul, star_trivial, hSkew, smul_neg]
  · rw [hscale, hscale, hASD.1, smul_neg]
  · rw [hscale, hscale, hASD.2.1]
  · rw [hscale, hscale, hASD.2.2, smul_neg]
  · intro i j
    rw [hscale]
    exact ⟨fun h => (smul_eq_zero.mp h).resolve_left hr, fun h => by rw [h, smul_zero]⟩

private theorem a185SkewSquareNonneg (M : a185Mat) (hM : M.conjTranspose = -M) :
    0 ≤ S4StereographicMetric.physicalFiberSquare M := by
  have hterm (i j : Fin 2) :
      (M i j * M j i).re = -((M i j).re ^ 2 + (M i j).im ^ 2) := by
    have hji : M j i = -star (M i j) := by
      have h := congr_fun (congr_fun hM j) i
      simp only [Matrix.conjTranspose_apply, Matrix.neg_apply] at h
      exact neg_eq_iff_eq_neg.mp h.symm
    rw [hji]
    simp only [mul_neg, Complex.neg_re, Complex.mul_re, Complex.star_def,
      Complex.conj_re, Complex.conj_im]
    ring
  have hs : S4StereographicMetric.physicalFiberSquare M =
      (∑ i : Fin 2, ∑ j : Fin 2, ((M i j).re ^ 2 + (M i j).im ^ 2)) / 2 := by
    change -(∑ i : Fin 2, (M * M) i i).re / 2 = _
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Complex.add_re, hterm]
    ring
  rw [hs]
  simp only [Fin.sum_univ_two]
  positivity

private theorem a185ASDSixEqualsWedge (F : Fin 4 → Fin 4 → a185Mat)
    (h23 : F 2 3 = -F 0 1) (h13 : F 1 3 = F 0 2) (h12 : F 1 2 = -F 0 3) :
    S4StereographicMetric.physicalSixPair F =
      ((2 : ℂ) * Matrix.trace
        (F 0 1 * F 2 3 - F 0 2 * F 1 3 + F 0 3 * F 1 2)).re / 2 := by
  rw [a185SixRows, h23, h13, h12]
  simp only [S4StereographicMetric.physicalFiberSquare, mul_neg, neg_mul, neg_neg,
    Matrix.trace_add, Matrix.trace_sub, Matrix.trace_neg, Complex.mul_re, Complex.re_ofNat,
    Complex.im_ofNat, Complex.add_re, Complex.sub_re, Complex.neg_re]
  ring

theorem the_actual_native_asd_six_pair_density_reads_the_same_intrinsic_wedge :
    ExpectedActualType7.{u} := by
  intro E A hA hC S4 V K wedge wedgeForm density hWedge hDensity E4
  let : MeasurableSpace S4 := S4RoundVolume.borelMeasurableSpace
  let : BorelSpace S4 := S4RoundVolume.borelSpace
  intro _μ _S _σ _O _U _qIn _qOut _b Frame _Good chart ok e hVol F hSkew hASD p
  have hRead := hWedge (chart p) p (ok p) (e p)
  have hOut := hDensity p (e p)
  rw [hVol p, Complex.ofReal_one, one_mul] at hOut
  have hDens : density p =
      (2 : ℂ) * Matrix.trace
        (F p 0 1 * F p 2 3 - F p 0 2 * F p 1 3 + F p 0 3 * F p 1 2) :=
    hOut.symm.trans hRead
  constructor
  · rw [hDens]
    exact a185ASDSixEqualsWedge (F p) (hASD p).1 (hASD p).2.1 (hASD p).2.2
  · simp only [S4StereographicMetric.physicalSixPair]
    apply Finset.sum_nonneg
    intro i _hi
    apply Finset.sum_nonneg
    intro j _hj
    split_ifs with hlt
    · exact a185SkewSquareNonneg (F p i j) (hSkew p i j)
    · exact le_rfl


private abbrev D185S := S4StereographicMetric.S4
private abbrev D185X := S4StereographicMetric.E4

theorem the_same_two_stereographic_native_frames_read_the_positive_unit_round_volume :
    ExpectedActualType3 := by
  dsimp only [ExpectedActualType3]
  intro c x
  let p := S4StereographicMetric.sphereMap c x
  let factor := S4StereographicMetric.conformalFactor x
  have hfactor : 0 < factor := S4StereographicMetric.conformalFactor_positive x
  let scale : ℝ := factor⁻¹
  have hscale : 0 < scale := inv_pos.mpr hfactor
  let b₀ := S4OutwardNativeOrientation.chartTangentBasis c x
  let units : Fin 4 → ℝˣ := fun _ => Units.mk0 scale hscale.ne'
  let b := b₀.unitsSMul units
  have hb (i : Fin 4) : b i = scale • b₀ i :=
    Basis.unitsSMul_apply (v := b₀) (w := units) i
  have hor : b.orientation = b₀.orientation := by
    symm
    apply (b₀.orientation_eq_iff_det_pos b).2
    change 0 < b₀.det (b₀.unitsSMul units)
    rw [Basis.det_unitsSMul_self]
    change 0 < ∏ _i : Fin 4, scale
    exact Finset.prod_pos fun _ _ => hscale
  have hnat (i : Fin 4) : b i = S4StereographicMetric.nativeFrame c x i :=
    (hb i).trans (congrArg (fun v => scale • v) (S4OutwardNativeOrientation.chartTangentBasis_apply c x i))
  have hu (i j : Fin 4) : S4StereographicMetric.roundInner p (b i) (b j) =
      if i = j then 1 else 0 := by
    have h :=
      (S4StereographicMetric.physical_frame_energy c x (0 : S4StereographicMetric.TangentBilinear p)).1 i j
    rw [← hnat i, ← hnat j] at h
    exact h
  have hFrame : S4StereographicMetric.nativeFrame c x = (fun i => b i) :=
    funext fun i => (hnat i).symm
  rw [hFrame]
  refine ⟨?_,hu⟩
  change (S4OutwardRoundVolume.outwardRoundVolume p).toAlternatingMap b = 1
  rw [(S4OutwardRoundVolume.outwardRoundVolume_exact p).2 b
    (hor.trans (S4OutwardNativeOrientation.chart_orientation c x)) hu, b.det_self]

private theorem d185_chart_cover (p : D185S) :
    ∃ (c : Bool) (x : D185X), S4StereographicMetric.sphereMap c x = p := by
  let E5 := S4StereographicMetric.E5
  by_cases hp : (p : E5) ≠ -RoundS4CyclicGeometry.north
  · refine ⟨false, RoundS4CyclicGeometry.chartZeroOPH p, ?_⟩
    rw [← S4StereographicTransitionPositive.actual_chart_transition.1]
    exact RoundS4CyclicGeometry.chartZero_leftInverse p hp
  · have hn : (p : E5) ≠ RoundS4CyclicGeometry.north := by
      intro heq
      have hnorth : -RoundS4CyclicGeometry.north ≠ RoundS4CyclicGeometry.north := by
        intro he
        have hz := congrArg (fun v : E5 => v 0) he
        norm_num [RoundS4CyclicGeometry.north, PiLp.single_apply] at hz
      exact hnorth ((not_ne_iff.mp hp).symm.trans heq)
    refine ⟨true, RoundS4CyclicGeometry.chartInfinityOPH p, ?_⟩
    rw [← S4StereographicTransitionPositive.actual_chart_transition.2.1]
    exact RoundS4CyclicGeometry.chartInfinity_leftInverse p hn

private theorem d185_frame_cast (c : Bool) (x : D185X) {p : D185S}
    (h : S4StereographicMetric.sphereMap c x = p) :
    let V := fun q : D185S => TangentSpace (𝓡 4) q
    let e := fun i => Eq.mp (congrArg V h) (S4StereographicMetric.nativeFrame c x i)
    S4OutwardRoundVolume.outwardRoundVolume p e = 1 ∧
      ∀ i j, S4StereographicMetric.roundInner p (e i) (e j) = if i = j then 1 else 0 := by
  subst p
  exact the_same_two_stereographic_native_frames_read_the_positive_unit_round_volume c x

theorem the_actual_native_sphere_chooses_two_chart_frames_with_the_same_outward_orientation :
    ExpectedActualType4 := by
  classical
  dsimp only [ExpectedActualType4]
  choose c x h using d185_chart_cover
  let V := fun p : D185S => TangentSpace (𝓡 4) p
  let e : (p : D185S) → Fin 4 → V p := fun p i =>
    Eq.mp (congrArg V (h p)) (S4StereographicMetric.nativeFrame (c p) (x p) i)
  exact ⟨c,x,h,e,(fun _ _ => rfl),
    (fun p => (d185_frame_cast (c p) (x p) (h p)).1),
    (fun p => (d185_frame_cast (c p) (x p) (h p)).2)⟩

theorem the_same_outward_round_density_transports_its_actual_integral_in_both_charts : ExpectedActualType8 := by
  dsimp only [ExpectedActualType8]
  let S := S4StereographicMetric.S4
  let X := S4StereographicMetric.E4
  letI : MeasurableSpace S := S4RoundVolume.borelMeasurableSpace
  letI : BorelSpace S := S4RoundVolume.borelSpace
  let μ := S4RoundVolume.roundVolume
  intro energy hInt c
  let σ := S4StereographicMetric.sphereMap c
  let ρ := fun x : X => ENNReal.ofReal (S4StereographicMetric.conformalFactor x ^ 4)
  let μₓ := (volume : Measure X).withDensity ρ
  have hσ : Measurable σ := (S4StereographicMetric.sphereMap_smooth c 0).continuous.measurable
  have hρ : Measurable ρ := S4RoundVolume.density_measurable
  have hFinite : ∀ᵐ x ∂(volume : Measure X), ρ x < (∞ : ℝ≥0∞) :=
    Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have hMap : μ = Measure.map σ μₓ :=
    (S4OutwardRoundVolumeMeasure.roundVolume_stereographic_integral c).1
  have hOnMap : Integrable energy (Measure.map σ μₓ) := hMap ▸ hInt
  have hPull : Integrable (energy ∘ σ) μₓ :=
    (integrable_map_measure hOnMap.aestronglyMeasurable hσ.aemeasurable).mp hOnMap
  have hPoint (x : X) : (ρ x).toReal • (energy ∘ σ) x =
      energy (σ x) * S4StereographicMetric.conformalDensity x := by
    change (ENNReal.ofReal (S4StereographicMetric.conformalFactor x ^ 4)).toReal *
      energy (σ x) = energy (σ x) * S4StereographicMetric.conformalFactor x ^ 4
    rw [ENNReal.toReal_ofReal (pow_nonneg (S4StereographicMetric.conformalFactor_positive x).le 4),mul_comm]
  constructor
  · exact ((integrable_withDensity_iff_integrable_smul' (μ := (volume : Measure X))
      (g := energy ∘ σ) hρ hFinite).mp hPull).congr (Filter.Eventually.of_forall hPoint)
  · calc
      (∫ p, energy p ∂μ) = ∫ p, energy p ∂(Measure.map σ μₓ) := by rw [hMap]
      _ = ∫ x, (energy ∘ σ) x ∂μₓ :=
        integral_map hσ.aemeasurable hOnMap.aestronglyMeasurable
      _ = ∫ x, (ρ x).toReal • (energy ∘ σ) x :=
        integral_withDensity_eq_integral_toReal_smul hρ hFinite (energy ∘ σ)
      _ = _ := integral_congr_ae (Filter.Eventually.of_forall hPoint)

theorem the_same_native_asd_sphere_supplies_its_actual_complete_clutch_and_weak_energy_gap :
    ExpectedActualType9.{u} := by
  dsimp only [ExpectedActualType9]
  intro E A hA hC wedgeForm density hWedge hDensity chart ok e hVol hSkew hASD hNonflat hCont hInt
  exact OriginalASDRoundBubblesBoundTheirActualProtectedExtraction.the_same_round_asd_sphere_has_its_actual_weak_energy_gap.{u}
    E A hA hC wedgeForm density hWedge hDensity chart ok e hVol hSkew hASD hNonflat hCont hInt

end KnotHolonomy.ProofExecution20261113.OriginalNativeSphereCurvatureHasItsSamePhysicalEnergy
