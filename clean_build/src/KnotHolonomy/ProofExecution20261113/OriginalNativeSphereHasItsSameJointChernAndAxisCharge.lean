import KnotHolonomy.ProofExecution20261113.OriginalOrderedAxisConnectionHasItsSameIntrinsicCurvatureWinding
import KnotHolonomy.ProofExecution20261113.OriginalAngularDescentKeepsItsSameNativeChernDensity
import KnotHolonomy.ProofExecution20261113.OriginalNativeSphereDeckLiftKeepsItsSameOrderedAxisConnection
import KnotHolonomy.ProofExecution20261113.OriginalCyclicSphereQuotientKeepsItsSameAngularConnection
import KnotHolonomy.ProofExecution20261113.OriginalSphereChargeIsItsChernDegreeAndSignedAxisWinding
import KnotHolonomy.ProofExecution20261113.OriginalSphereChargeAndItsSameKernelExcludeSubthresholdEnergy

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 17000000
set_option debug.skipKernelTC false
set_option Elab.async false
open Set Filter Function MeasureTheory Matrix Bundle Manifold CategoryTheory DifferentialGeometry.Topology Module KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofExecution20261113 KnotHolonomy.Topology.CircleFundamentalGroup
open scoped _root_.Topology ContDiff Manifold ENNReal BigOperators InnerProductSpace Matrix Matrix.Norms.Elementwise Bundle MeasureTheory Interval

namespace KnotHolonomy.ProofExecution20261113.OriginalNativeSphereHasItsSameJointChernAndAxisCharge
universe u

def ExpectedActualType0 : Prop := (
  let S := S4StereographicMetric.S4;
  let _V := fun p : S => TangentSpace (𝓡 4) p;
  let _Axis := ↥RoundS4CyclicGeometry.axis;
  let E2 := EuclideanSpace ℝ (Fin 2);
  let E4 := S4StereographicMetric.E4;
  let _emb := fun y : E2 => (!₂[y 0,y 1,0,0] : E4);
  letI : MeasurableSpace S := S4RoundVolume.borelMeasurableSpace;
  letI : BorelSpace S := S4RoundVolume.borelSpace;
  let _μ := S4RoundVolume.roundVolume;
  let O : Set S := {p | ((p : S4StereographicMetric.E5) 3 : ℂ) +
    ((p : S4StereographicMetric.E5) 4 : ℂ) * Complex.I ≠ 0};
  ∀ (p : S), p ∈ RoundS4CyclicGeometry.axis ↔ p ∉ O
)

def ExpectedActualType1 : Prop := (
  let S := S4StereographicMetric.S4;
  let _V := fun p : S => TangentSpace (𝓡 4) p;
  let _Axis := ↥RoundS4CyclicGeometry.axis;
  let E2 := EuclideanSpace ℝ (Fin 2);
  let E4 := S4StereographicMetric.E4;
  let _emb := fun y : E2 => (!₂[y 0,y 1,0,0] : E4);
  letI : MeasurableSpace S := S4RoundVolume.borelMeasurableSpace;
  letI : BorelSpace S := S4RoundVolume.borelSpace;
  let _μ := S4RoundVolume.roundVolume;
  let _O : Set S := {p | ((p : S4StereographicMetric.E5) 3 : ℂ) +
    ((p : S4StereographicMetric.E5) 4 : ℂ) * Complex.I ≠ 0};
  ∀ (q q' : S → S),
    (∀ p (j : Fin 3), (q p).1 (Fin.castLE (by decide : 3 ≤ 5) j) =
      (q' p).1 (Fin.castLE (by decide : 3 ≤ 5) j)) →
    (∀ p, ((q p).1 3 : ℂ) + ((q p).1 4 : ℂ) * Complex.I =
      ((q' p).1 3 : ℂ) + ((q' p).1 4 : ℂ) * Complex.I) → q = q'
)

def ExpectedActualType2 : Prop := (
  let S := S4StereographicMetric.S4;
  let V := fun p : S => TangentSpace (𝓡 4) p;
  let _Axis := ↥RoundS4CyclicGeometry.axis;
  let E2 := EuclideanSpace ℝ (Fin 2);
  let E4 := S4StereographicMetric.E4;
  let _emb := fun y : E2 => (!₂[y 0,y 1,0,0] : E4);
  letI : MeasurableSpace S := S4RoundVolume.borelMeasurableSpace;
  letI : BorelSpace S := S4RoundVolume.borelSpace;
  let _μ := S4RoundVolume.roundVolume;
  let _O : Set S := {p | ((p : S4StereographicMetric.E5) 3 : ℂ) +
    ((p : S4StereographicMetric.E5) 4 : ℂ) * Complex.I ≠ 0};
  ∀ (w : (p : S) → AlternatingMap ℝ (V p) ℂ (Fin 4)) (d d' : S → ℂ),
    (∀ p, ∃ v : Fin 4 → V p, S4OutwardRoundVolume.outwardRoundVolume p v ≠ 0) →
    (∀ p v, w p v = (S4OutwardRoundVolume.outwardRoundVolume p v : ℂ) * d p) →
    (∀ p v, w p v = (S4OutwardRoundVolume.outwardRoundVolume p v : ℂ) * d' p) → d = d'
)

def ExpectedActualType3 : Prop := (
  let S := S4StereographicMetric.S4;
  let _V := fun p : S => TangentSpace (𝓡 4) p;
  let _Axis := ↥RoundS4CyclicGeometry.axis;
  let E2 := EuclideanSpace ℝ (Fin 2);
  let E4 := S4StereographicMetric.E4;
  let _emb := fun y : E2 => (!₂[y 0,y 1,0,0] : E4);
  letI : MeasurableSpace S := S4RoundVolume.borelMeasurableSpace;
  letI : BorelSpace S := S4RoundVolume.borelSpace;
  let _μ := S4RoundVolume.roundVolume;
  let O : Set S := {p | ((p : S4StereographicMetric.E5) 3 : ℂ) +
    ((p : S4StereographicMetric.E5) 4 : ℂ) * Complex.I ≠ 0};
  ∀ (ν : ℕ), 0 < ν →
    ∀ (q : S → S), (∀ y ∈ O, ∃ x ∈ O, q x = y) →
    ∀ (up down down' : S → ℂ),
      (∀ p ∈ O, up p = (ν : ℂ) * down (q p)) →
      (∀ p ∈ O, up p = (ν : ℂ) * down' (q p)) →
      ∀ p ∈ O, down p = down' p
)

def ExpectedActualType4 : Prop := (
  let S := S4StereographicMetric.S4;
  let _V := fun p : S => TangentSpace (𝓡 4) p;
  let _Axis := ↥RoundS4CyclicGeometry.axis;
  let E2 := EuclideanSpace ℝ (Fin 2);
  let E4 := S4StereographicMetric.E4;
  let _emb := fun y : E2 => (!₂[y 0,y 1,0,0] : E4);
  letI : MeasurableSpace S := S4RoundVolume.borelMeasurableSpace;
  letI : BorelSpace S := S4RoundVolume.borelSpace;
  let μ := S4RoundVolume.roundVolume;
  let O : Set S := {p | ((p : S4StereographicMetric.E5) 3 : ℂ) +
    ((p : S4StereographicMetric.E5) 4 : ℂ) * Complex.I ≠ 0};
  ∀ (down down' : S → ℂ), μ Oᶜ = 0 →
    (∀ p ∈ O, down p = down' p) → down =ᵐ[μ] down' ∧ (∫ p, down p ∂μ) = ∫ p, down' p ∂μ
)

def ExpectedActualType5 : Prop := (
  let S := S4StereographicMetric.S4;
  let _V := fun p : S => TangentSpace (𝓡 4) p;
  let Axis := ↥RoundS4CyclicGeometry.axis;
  let E2 := EuclideanSpace ℝ (Fin 2);
  let E4 := S4StereographicMetric.E4;
  let emb := fun y : E2 => (!₂[y 0,y 1,0,0] : E4);
  letI : MeasurableSpace S := S4RoundVolume.borelMeasurableSpace;
  letI : BorelSpace S := S4RoundVolume.borelSpace;
  let _μ := S4RoundVolume.roundVolume;
  let _O : Set S := {p | ((p : S4StereographicMetric.E5) 3 : ℂ) +
    ((p : S4StereographicMetric.E5) 4 : ℂ) * Complex.I ≠ 0};
  ∀ (ax ax' : E2 → Axis),
    (∀ x, (ax x : S) = S4StereographicMetric.sphereMap false (emb x)) →
    (∀ x, (ax' x : S) = S4StereographicMetric.sphereMap false (emb x)) →
    ax = ax' ∧
      Measure.map ax ((volume : Measure E2).withDensity
        (fun x => ENNReal.ofReal ((S4StereographicMetric.conformalFactor (emb x))^2))) =
      Measure.map ax' ((volume : Measure E2).withDensity
        (fun x => ENNReal.ofReal ((S4StereographicMetric.conformalFactor (emb x))^2)))
)

def ExpectedActualType6 : Prop := (
  ∀ (ν ell : ℕ), 0 < 2 * ell → 2 * ell < ν →
    ∀ (k m : ℤ) (cover desc reference : ℂ),
      cover = (ν : ℂ) * desc → reference = (k : ℂ) →
      desc - reference = (2 : ℂ) * ((ell : ℂ) / (ν : ℂ)) * (m : ℂ) →
      cover = (ν : ℂ) * (k : ℂ) + 2 * (ell : ℂ) * (m : ℂ) ∧ cover / (ν : ℂ) = desc
)

def ExpectedActualType7 : Prop := (
  let S := S4StereographicMetric.S4;
  let _V := fun p : S => TangentSpace (𝓡 4) p;
  let _Axis := ↥RoundS4CyclicGeometry.axis;
  let E2 := EuclideanSpace ℝ (Fin 2);
  let E4 := S4StereographicMetric.E4;
  let _emb := fun y : E2 => (!₂[y 0,y 1,0,0] : E4);
  letI : MeasurableSpace S := S4RoundVolume.borelMeasurableSpace;
  letI : BorelSpace S := S4RoundVolume.borelSpace;
  let μ := S4RoundVolume.roundVolume;
  let O : Set S := {p | ((p : S4StereographicMetric.E5) 3 : ℂ) +
    ((p : S4StereographicMetric.E5) 4 : ℂ) * Complex.I ≠ 0};
  ∀ (ν : ℕ), 0 < ν →
    ∀ (up d d' : S → ℂ), μ Oᶜ = 0 → (∀ p ∈ O, d p = d' p) →
      (∫ p, up p ∂μ) = (ν : ℂ) * (∫ p, d p ∂μ) →
      (∫ p, up p ∂μ) = (ν : ℂ) * (∫ p, d' p ∂μ)
)

def ExpectedActualType8 : Prop := (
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
let Axis := ↥RoundS4CyclicGeometry.axis;
let E5 := S4StereographicMetric.E5;
let V := fun p : Axis => TangentSpace (𝓡 4) (p : S4);
let Adapted := fun (p : Axis) (b : Basis (Fin 4) ℝ (V p)) =>
  b.orientation = S4OutwardNativeOrientation.nativeOutwardOrientation (p : S4) ∧
  (∀ i j, S4StereographicMetric.roundInner (p : S4) (b i) (b j) = if i = j then 1 else 0) ∧
  S4OutwardNativeOrientation.ambientColumn (p : S4) (b 2) = (EuclideanSpace.single 3 (1 : ℝ) : E5) ∧
  S4OutwardNativeOrientation.ambientColumn (p : S4) (b 3) = (EuclideanSpace.single 4 (1 : ℝ) : E5);
∀ (ν ell : ℕ) (_hPos : 0 < 2 * ell) (_hLt : 2 * ell < ν),
  let θ := 2 * Real.pi / (ν : ℝ);
  let eigFirst := Complex.exp (-Complex.I * (ell : ℂ) * (θ : ℂ));
  let eigOther := Complex.exp (Complex.I * (ell : ℂ) * (θ : ℂ));
  ∀ (lift : (p : S4) → E.Fiber p ≃ₗᵢ[ℂ] E.Fiber (RoundS4CyclicGeometry.sphereRotate θ p)),
    let d : (p : Axis) → E.Fiber (p : S4) ≃ₗᵢ[ℂ] E.Fiber (p : S4) :=
      fun p => Eq.mp
        (congrArg (fun y : S4 => E.Fiber (p : S4) ≃ₗᵢ[ℂ] E.Fiber y)
          (RoundS4CyclicGeometry.axis_fixed θ (p : S4) p.property))
        (lift (p : S4));
    ∀ (_hEigen : ∀ p : Axis, ∃ e : Basis (Fin 2) ℂ (E.Fiber (p : S4)),
      d p (e 0) = eigFirst • e 0 ∧ d p (e 1) = eigOther • e 1), 
    ∀ (_hAdapted : ∀ p : Axis, ∃ b : Basis (Fin 4) ℝ (V p), Adapted p b), 
    ∀ (_hLift : ContMDiff ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model))
      ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
      (fun w : Bundle.TotalSpace ASDSectors.SU2Model E.Fiber =>
        Bundle.TotalSpace.mk' ASDSectors.SU2Model
          (RoundS4CyclicGeometry.sphereRotate θ w.proj) (lift w.proj w.snd))), 
    let proj : (p : Axis) → E.Fiber (p : S4) →ₗ[ℂ] E.Fiber (p : S4) :=
      fun p : Axis =>
      (eigFirst - eigOther)⁻¹ • (d p).toLinearEquiv.toLinearMap -
        ((eigFirst - eigOther)⁻¹ * eigOther) • (LinearMap.id : E.Fiber (p : S4) →ₗ[ℂ] E.Fiber (p : S4));
        let rot := RoundS4CyclicGeometry.sphereRotate θ;
        ∀ (_hCov : ∀ (sectionIn : (x : S4) → E.Fiber x),
          ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
            (fun x => Bundle.TotalSpace.mk' ASDSectors.SU2Model x (sectionIn x)) →
          ∃ τ : (x : S4) → E.Fiber x,
            ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
              (fun x => Bundle.TotalSpace.mk' ASDSectors.SU2Model x (τ x)) ∧
            (∀ p : S4, τ (rot p) = lift p (sectionIn p)) ∧
            ∀ (p : S4) (v : TangentSpace (𝓡 4) p),
              A τ (rot p) (mfderiv (𝓡 4) (𝓡 4) rot p v) = lift p (A sectionIn p v)), 
        let _readProj := fun (a : S4) (p : Axis) =>
          let chart := S4LocalTwistedCharts.fundamentalChart E a;
          LinearMap.toMatrixAlgEquiv (EuclideanSpace.basisFun (Fin 2) ℂ).toBasis
            ((chart.continuousLinearMapAt ℂ (p : S4)).toLinearMap.comp
              ((proj p).comp (chart.symmL ℂ (p : S4)).toLinearMap));
        let Sect := (p : S4) → E.Fiber p;
        let Smooth := fun (s : Sect) =>
          ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
            (fun p => Bundle.TotalSpace.mk' ASDSectors.SU2Model p (s p));
        ∀ (_hHerm : ∀ s t : Sect, Smooth s → Smooth t →
            ∀ (p : S4) (v : TangentSpace (𝓡 4) p),
              mvfderiv (𝓡 4) (fun q => inner ℂ (s q) (t q)) p v =
                inner ℂ (A s p v) (t p) + inner ℂ (s p) (A t p v))
          (_hDet : ∀ s t : Sect, Smooth s → Smooth t →
            ∀ (p : S4) (v : TangentSpace (𝓡 4) p),
              mvfderiv (𝓡 4) (fun q => E.determinant q ![s q, t q]) p v =
                E.determinant p ![A s p v, t p] + E.determinant p ![s p, A t p v])
          (_hLiftDet : ∀ (p : S4) (v w : E.Fiber p),
            E.determinant (rot p) ![lift p v, lift p w] = E.determinant p ![v,w]),
let rot := RoundS4CyclicGeometry.sphereRotate θ;
  let Sector := fun (j : Fin ν) => RoundS4CyclicGeometry.sphereRotate ((j.val : ℝ) * θ);
  let one : Fin ν := ⟨1, by omega⟩;
  let next := fun (j : Fin ν) => (⟨(j.val + 1) % ν, Nat.mod_lt _ (by omega)⟩ : Fin ν);
  let liftTotal := fun w : Bundle.TotalSpace ASDSectors.SU2Model E.Fiber =>
    Bundle.TotalSpace.mk' ASDSectors.SU2Model (rot w.proj) (lift w.proj w.snd);
  (liftTotal^[ν]) = id →
  ∃ (L : (j : Fin ν) → (p : S4) → E.Fiber p ≃ₗᵢ[ℂ] E.Fiber (Sector j p))
    (_hLD : ∀ (j : Fin ν) (p : S4) (v w : E.Fiber p),
      E.determinant (Sector j p) ![L j p v, L j p w] = E.determinant p ![v,w])
    (_hLS : ∀ (j : Fin ν) (s : Sect), Smooth s →
      ∃ sj : Sect, Smooth sj ∧ ∀ p, sj (Sector j p) = L j p (s p))
    (_hOne : ∀ p (v : E.Fiber p), HEq (L one p v) (lift p v))
    (_hNext : ∀ (j : Fin ν) (p : S4) (v : E.Fiber p),
      HEq (L one (Sector j p) (L j p v)) (L (next j) p v)),
    ∀ (j : Fin ν) (p : S4) (v : E.Fiber p),
      (liftTotal^[j.val]) (Bundle.TotalSpace.mk' ASDSectors.SU2Model p v) =
        Bundle.TotalSpace.mk' ASDSectors.SU2Model (Sector j p) (L j p v)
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
let Axis := ↥RoundS4CyclicGeometry.axis;
let E5 := S4StereographicMetric.E5;
let V := fun p : Axis => TangentSpace (𝓡 4) (p : S4);
let Adapted := fun (p : Axis) (b : Basis (Fin 4) ℝ (V p)) =>
  b.orientation = S4OutwardNativeOrientation.nativeOutwardOrientation (p : S4) ∧
  (∀ i j, S4StereographicMetric.roundInner (p : S4) (b i) (b j) = if i = j then 1 else 0) ∧
  S4OutwardNativeOrientation.ambientColumn (p : S4) (b 2) = (EuclideanSpace.single 3 (1 : ℝ) : E5) ∧
  S4OutwardNativeOrientation.ambientColumn (p : S4) (b 3) = (EuclideanSpace.single 4 (1 : ℝ) : E5);
∀ (ν ell : ℕ) (hPos : 0 < 2 * ell) (hLt : 2 * ell < ν),
  let θ := 2 * Real.pi / (ν : ℝ);
  let eigFirst := Complex.exp (-Complex.I * (ell : ℂ) * (θ : ℂ));
  let eigOther := Complex.exp (Complex.I * (ell : ℂ) * (θ : ℂ));
  ∀ (lift : (p : S4) → E.Fiber p ≃ₗᵢ[ℂ] E.Fiber (RoundS4CyclicGeometry.sphereRotate θ p)),
    let d : (p : Axis) → E.Fiber (p : S4) ≃ₗᵢ[ℂ] E.Fiber (p : S4) :=
      fun p => Eq.mp
        (congrArg (fun y : S4 => E.Fiber (p : S4) ≃ₗᵢ[ℂ] E.Fiber y)
          (RoundS4CyclicGeometry.axis_fixed θ (p : S4) p.property))
        (lift (p : S4));
    ∀ (hEigen : ∀ p : Axis, ∃ e : Basis (Fin 2) ℂ (E.Fiber (p : S4)),
      d p (e 0) = eigFirst • e 0 ∧ d p (e 1) = eigOther • e 1), 
    ∀ (hAdapted : ∀ p : Axis, ∃ b : Basis (Fin 4) ℝ (V p), Adapted p b), 
    ∀ (hLift : ContMDiff ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model))
      ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
      (fun w : Bundle.TotalSpace ASDSectors.SU2Model E.Fiber =>
        Bundle.TotalSpace.mk' ASDSectors.SU2Model
          (RoundS4CyclicGeometry.sphereRotate θ w.proj) (lift w.proj w.snd))), 
    let proj : (p : Axis) → E.Fiber (p : S4) →ₗ[ℂ] E.Fiber (p : S4) :=
      fun p : Axis =>
      (eigFirst - eigOther)⁻¹ • (d p).toLinearEquiv.toLinearMap -
        ((eigFirst - eigOther)⁻¹ * eigOther) • (LinearMap.id : E.Fiber (p : S4) →ₗ[ℂ] E.Fiber (p : S4));
        let rot := RoundS4CyclicGeometry.sphereRotate θ;
        ∀ (hCov : ∀ (sectionIn : (x : S4) → E.Fiber x),
          ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
            (fun x => Bundle.TotalSpace.mk' ASDSectors.SU2Model x (sectionIn x)) →
          ∃ τ : (x : S4) → E.Fiber x,
            ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
              (fun x => Bundle.TotalSpace.mk' ASDSectors.SU2Model x (τ x)) ∧
            (∀ p : S4, τ (rot p) = lift p (sectionIn p)) ∧
            ∀ (p : S4) (v : TangentSpace (𝓡 4) p),
              A τ (rot p) (mfderiv (𝓡 4) (𝓡 4) rot p v) = lift p (A sectionIn p v)), 
        let readProj := fun (a : S4) (p : Axis) =>
          let chart := S4LocalTwistedCharts.fundamentalChart E a;
          LinearMap.toMatrixAlgEquiv (EuclideanSpace.basisFun (Fin 2) ℂ).toBasis
            ((chart.continuousLinearMapAt ℂ (p : S4)).toLinearMap.comp
              ((proj p).comp (chart.symmL ℂ (p : S4)).toLinearMap));
        let Sect := (p : S4) → E.Fiber p;
        let Smooth := fun (s : Sect) =>
          ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
            (fun p => Bundle.TotalSpace.mk' ASDSectors.SU2Model p (s p));
        ∀ (hHerm : ∀ s t : Sect, Smooth s → Smooth t →
            ∀ (p : S4) (v : TangentSpace (𝓡 4) p),
              mvfderiv (𝓡 4) (fun q => inner ℂ (s q) (t q)) p v =
                inner ℂ (A s p v) (t p) + inner ℂ (s p) (A t p v))
          (hDet : ∀ s t : Sect, Smooth s → Smooth t →
            ∀ (p : S4) (v : TangentSpace (𝓡 4) p),
              mvfderiv (𝓡 4) (fun q => E.determinant q ![s q, t q]) p v =
                E.determinant p ![A s p v, t p] + E.determinant p ![s p, A t p v])
          (hLiftDet : ∀ (p : S4) (v w : E.Fiber p),
            E.determinant (rot p) ![lift p v, lift p w] = E.determinant p ![v,w]),
let upCurv := fun (a p : S4) (hp : p ∈ (S4LocalTwistedCharts.fundamentalChart E a).baseSet)
    (v w : TangentSpace (𝓡 4) p) =>
      S4NativeGaugeCurvatureBivector.fundamentalGaugeCurvatureOnBivectors E A hA hC a p hp
        (exteriorPower.ιMulti ℝ 2 ![v,w]);
  ∀ (upWedge : (p : S4) → AlternatingMap ℝ (TangentSpace (𝓡 4) p) ℂ (Fin 4))
    (upDensity : S4 → ℂ)
    (hW : ∀ (a p : S4) (hp : p ∈ (S4LocalTwistedCharts.fundamentalChart E a).baseSet)
      (v : Fin 4 → TangentSpace (𝓡 4) p),
      upWedge p v = (2 : ℂ) * Matrix.trace
        (upCurv a p hp (v 0) (v 1) * upCurv a p hp (v 2) (v 3) -
         upCurv a p hp (v 0) (v 2) * upCurv a p hp (v 1) (v 3) +
         upCurv a p hp (v 0) (v 3) * upCurv a p hp (v 1) (v 2)))
    (hD : ∀ (p : S4) (v : Fin 4 → TangentSpace (𝓡 4) p),
      upWedge p v = (S4OutwardRoundVolume.outwardRoundVolume p v : ℂ) * upDensity p),
  let rot := RoundS4CyclicGeometry.sphereRotate θ;
  let Sector := fun (j : Fin ν) => RoundS4CyclicGeometry.sphereRotate ((j.val : ℝ) * θ);
  let one : Fin ν := ⟨1, by omega⟩;
  let next := fun (j : Fin ν) => (⟨(j.val + 1) % ν, Nat.mod_lt _ (by omega)⟩ : Fin ν);
  let liftTotal := fun w : Bundle.TotalSpace ASDSectors.SU2Model E.Fiber =>
    Bundle.TotalSpace.mk' ASDSectors.SU2Model (rot w.proj) (lift w.proj w.snd);
  (liftTotal^[ν]) = id →
  ∃ (B : (p : Axis) → ⋀[ℝ]^2 (V p)) (lineCurvature : Axis → ℂ),
    let readF := (fun (a : S4) (p : Axis)
    (hp : (p : S4) ∈ (S4LocalTwistedCharts.fundamentalChart E a).baseSet) =>
  Matrix.trace (readProj a p *
    S4NativeGaugeCurvatureBivector.fundamentalGaugeCurvatureOnBivectors
      E A hA hC a (p : S4) hp (B p)))
    ∃ (hBiv : (∀ (p : Axis) (b : Basis (Fin 4) ℝ (V p)), Adapted p b →
  B p = exteriorPower.ιMulti ℝ 2 ![b 0,b 1])) (hTrace : (∀ (a : S4) (p : Axis) (hp : (p : S4) ∈ (S4LocalTwistedCharts.fundamentalChart E a).baseSet),
  lineCurvature p = readF a p hp)) (hContinuous : Continuous lineCurvature),
∃ (L : (j : Fin ν) → (p : S4) → E.Fiber p ≃ₗᵢ[ℂ] E.Fiber (Sector j p))
    (hLD : ∀ (j : Fin ν) (p : S4) (v w : E.Fiber p),
      E.determinant (Sector j p) ![L j p v, L j p w] = E.determinant p ![v,w])
    (hLS : ∀ (j : Fin ν) (s : Sect), Smooth s →
      ∃ sj : Sect, Smooth sj ∧ ∀ p, sj (Sector j p) = L j p (s p))
    (hOne : ∀ p (v : E.Fiber p), HEq (L one p v) (lift p v))
    (hNext : ∀ (j : Fin ν) (p : S4) (v : E.Fiber p),
      HEq (L one (Sector j p) (L j p v)) (L (next j) p v)),
    ∀ (j : Fin ν) (p : S4) (v : E.Fiber p),
      (liftTotal^[j.val]) (Bundle.TotalSpace.mk' ASDSectors.SU2Model p v) =
        Bundle.TotalSpace.mk' ASDSectors.SU2Model (Sector j p) (L j p v) ∧ type_of% (@OriginalSphereChargeIsItsChernDegreeAndSignedAxisWinding.the_original_sphere_charge_is_its_chern_degree_and_signed_axis_winding.{u}
       E A hA hC hHerm hDet ν ell hPos hLt lift hLiftDet hCov hEigen hAdapted hLift
       B lineCurvature hBiv hTrace hContinuous upWedge upDensity hW hD L hLD hLS hOne hNext)
)

def ExpectedActualType10 : Prop := (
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
let Axis := ↥RoundS4CyclicGeometry.axis;
let E5 := S4StereographicMetric.E5;
let V := fun p : Axis => TangentSpace (𝓡 4) (p : S4);
let Adapted := fun (p : Axis) (b : Basis (Fin 4) ℝ (V p)) =>
  b.orientation = S4OutwardNativeOrientation.nativeOutwardOrientation (p : S4) ∧
  (∀ i j, S4StereographicMetric.roundInner (p : S4) (b i) (b j) = if i = j then 1 else 0) ∧
  S4OutwardNativeOrientation.ambientColumn (p : S4) (b 2) = (EuclideanSpace.single 3 (1 : ℝ) : E5) ∧
  S4OutwardNativeOrientation.ambientColumn (p : S4) (b 3) = (EuclideanSpace.single 4 (1 : ℝ) : E5);
∀ (ν ell : ℕ) (_hPos : 0 < 2 * ell) (_hLt : 2 * ell < ν),
  let θ := 2 * Real.pi / (ν : ℝ);
  let eigFirst := Complex.exp (-Complex.I * (ell : ℂ) * (θ : ℂ));
  let eigOther := Complex.exp (Complex.I * (ell : ℂ) * (θ : ℂ));
  ∀ (lift : (p : S4) → E.Fiber p ≃ₗᵢ[ℂ] E.Fiber (RoundS4CyclicGeometry.sphereRotate θ p)),
    let d : (p : Axis) → E.Fiber (p : S4) ≃ₗᵢ[ℂ] E.Fiber (p : S4) :=
      fun p => Eq.mp
        (congrArg (fun y : S4 => E.Fiber (p : S4) ≃ₗᵢ[ℂ] E.Fiber y)
          (RoundS4CyclicGeometry.axis_fixed θ (p : S4) p.property))
        (lift (p : S4));
    ∀ (_hEigen : ∀ p : Axis, ∃ e : Basis (Fin 2) ℂ (E.Fiber (p : S4)),
      d p (e 0) = eigFirst • e 0 ∧ d p (e 1) = eigOther • e 1), 
    ∀ (_hAdapted : ∀ p : Axis, ∃ b : Basis (Fin 4) ℝ (V p), Adapted p b), 
    ∀ (_hLift : ContMDiff ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model))
      ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
      (fun w : Bundle.TotalSpace ASDSectors.SU2Model E.Fiber =>
        Bundle.TotalSpace.mk' ASDSectors.SU2Model
          (RoundS4CyclicGeometry.sphereRotate θ w.proj) (lift w.proj w.snd))), 
    let proj : (p : Axis) → E.Fiber (p : S4) →ₗ[ℂ] E.Fiber (p : S4) :=
      fun p : Axis =>
      (eigFirst - eigOther)⁻¹ • (d p).toLinearEquiv.toLinearMap -
        ((eigFirst - eigOther)⁻¹ * eigOther) • (LinearMap.id : E.Fiber (p : S4) →ₗ[ℂ] E.Fiber (p : S4));
        let rot := RoundS4CyclicGeometry.sphereRotate θ;
        ∀ (_hCov : ∀ (sectionIn : (x : S4) → E.Fiber x),
          ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
            (fun x => Bundle.TotalSpace.mk' ASDSectors.SU2Model x (sectionIn x)) →
          ∃ τ : (x : S4) → E.Fiber x,
            ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
              (fun x => Bundle.TotalSpace.mk' ASDSectors.SU2Model x (τ x)) ∧
            (∀ p : S4, τ (rot p) = lift p (sectionIn p)) ∧
            ∀ (p : S4) (v : TangentSpace (𝓡 4) p),
              A τ (rot p) (mfderiv (𝓡 4) (𝓡 4) rot p v) = lift p (A sectionIn p v)), 
        let readProj := fun (a : S4) (p : Axis) =>
          let chart := S4LocalTwistedCharts.fundamentalChart E a;
          LinearMap.toMatrixAlgEquiv (EuclideanSpace.basisFun (Fin 2) ℂ).toBasis
            ((chart.continuousLinearMapAt ℂ (p : S4)).toLinearMap.comp
              ((proj p).comp (chart.symmL ℂ (p : S4)).toLinearMap));
        let Sect := (p : S4) → E.Fiber p;
        let Smooth := fun (s : Sect) =>
          ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
            (fun p => Bundle.TotalSpace.mk' ASDSectors.SU2Model p (s p));
        ∀ (_hHerm : ∀ s t : Sect, Smooth s → Smooth t →
            ∀ (p : S4) (v : TangentSpace (𝓡 4) p),
              mvfderiv (𝓡 4) (fun q => inner ℂ (s q) (t q)) p v =
                inner ℂ (A s p v) (t p) + inner ℂ (s p) (A t p v))
          (_hDet : ∀ s t : Sect, Smooth s → Smooth t →
            ∀ (p : S4) (v : TangentSpace (𝓡 4) p),
              mvfderiv (𝓡 4) (fun q => E.determinant q ![s q, t q]) p v =
                E.determinant p ![A s p v, t p] + E.determinant p ![s p, A t p v])
          (_hLiftDet : ∀ (p : S4) (v w : E.Fiber p),
            E.determinant (rot p) ![lift p v, lift p w] = E.determinant p ![v,w]),
let upCurv := fun (a p : S4) (hp : p ∈ (S4LocalTwistedCharts.fundamentalChart E a).baseSet)
    (v w : TangentSpace (𝓡 4) p) =>
      S4NativeGaugeCurvatureBivector.fundamentalGaugeCurvatureOnBivectors E A hA hC a p hp
        (exteriorPower.ιMulti ℝ 2 ![v,w]);
  ∀ (upWedge : (p : S4) → AlternatingMap ℝ (TangentSpace (𝓡 4) p) ℂ (Fin 4))
    (upDensity : S4 → ℂ)
    (_hW : ∀ (a p : S4) (hp : p ∈ (S4LocalTwistedCharts.fundamentalChart E a).baseSet)
      (v : Fin 4 → TangentSpace (𝓡 4) p),
      upWedge p v = (2 : ℂ) * Matrix.trace
        (upCurv a p hp (v 0) (v 1) * upCurv a p hp (v 2) (v 3) -
         upCurv a p hp (v 0) (v 2) * upCurv a p hp (v 1) (v 3) +
         upCurv a p hp (v 0) (v 3) * upCurv a p hp (v 1) (v 2)))
    (_hD : ∀ (p : S4) (v : Fin 4 → TangentSpace (𝓡 4) p),
      upWedge p v = (S4OutwardRoundVolume.outwardRoundVolume p v : ℂ) * upDensity p),
  let rot := RoundS4CyclicGeometry.sphereRotate θ;
  let _Sector := fun (j : Fin ν) => RoundS4CyclicGeometry.sphereRotate ((j.val : ℝ) * θ);
  let _one : Fin ν := ⟨1, by omega⟩;
  let _next := fun (j : Fin ν) => (⟨(j.val + 1) % ν, Nat.mod_lt _ (by omega)⟩ : Fin ν);
  let liftTotal := fun w : Bundle.TotalSpace ASDSectors.SU2Model E.Fiber =>
    Bundle.TotalSpace.mk' ASDSectors.SU2Model (rot w.proj) (lift w.proj w.snd);
  (liftTotal^[ν]) = id →
  ∃ (B : (p : Axis) → ⋀[ℝ]^2 (V p)) (lineCurvature : Axis → ℂ),
    let readF := (fun (a : S4) (p : Axis)
    (hp : (p : S4) ∈ (S4LocalTwistedCharts.fundamentalChart E a).baseSet) =>
  Matrix.trace (readProj a p *
    S4NativeGaugeCurvatureBivector.fundamentalGaugeCurvatureOnBivectors
      E A hA hC a (p : S4) hp (B p)))
    ∃ (_hBiv : (∀ (p : Axis) (b : Basis (Fin 4) ℝ (V p)), Adapted p b →
  B p = exteriorPower.ιMulti ℝ 2 ![b 0,b 1])) (_hTrace : (∀ (a : S4) (p : Axis) (hp : (p : S4) ∈ (S4LocalTwistedCharts.fundamentalChart E a).baseSet),
  lineCurvature p = readF a p hp)) (_hContinuous : Continuous lineCurvature),
letI : MeasurableSpace S4 := S4RoundVolume.borelMeasurableSpace;
    letI : BorelSpace S4 := S4RoundVolume.borelSpace;
    let μ := S4RoundVolume.roundVolume;
    let E2 := EuclideanSpace ℝ (Fin 2);
    let emb := fun y : E2 => (!₂[y 0,y 1,0,0] : S4StereographicMetric.E4);
    let normC : ℂ := 1 / (8 * (Real.pi : ℂ)^2);
    ∃ (ax : E2 → Axis), (∀ y, (ax y : S4) = S4StereographicMetric.sphereMap false (emb y)) ∧
      Measurable ax ∧ Integrable upDensity μ ∧
      let area := Measure.map ax ((volume : Measure E2).withDensity
        (fun y : E2 => ENNReal.ofReal ((S4StereographicMetric.conformalFactor (emb y))^2)));
      ∃ (k m : ℤ) (fB fM fRef : S4 → ℂ),
        Integrable fB μ ∧ Integrable fM μ ∧
        (∫ p, fB p ∂μ) = (∫ p, fM p ∂μ) ∧
        normC * (∫ p, upDensity p ∂μ) = (ν : ℂ) * (normC * (∫ p, fB p ∂μ)) ∧
        normC * (∫ p, fRef p ∂μ) = (k : ℂ) ∧
        (Complex.I / (2 * (Real.pi : ℂ))) * (∫ p : Axis, lineCurvature p ∂area) = (m : ℂ) ∧
        -(∫ p : Axis, (lineCurvature p).im ∂area) / (2 * Real.pi) = (m : ℝ) ∧
        normC * ((∫ p, fM p ∂μ) - (∫ p, fRef p ∂μ)) =
          ((2 * ((ell : ℝ) / (ν : ℝ)) * (m : ℝ) : ℝ) : ℂ) ∧
        normC * (∫ p, upDensity p ∂μ) = (ν : ℂ) * (k : ℂ) + 2 * (ell : ℂ) * (m : ℂ)
)

def ExpectedActualType11 : Prop := (
  let S := S4StereographicMetric.S4;
  let _V := fun p : S => TangentSpace (𝓡 4) p;
  let Axis := ↥RoundS4CyclicGeometry.axis;
  let E2 := EuclideanSpace ℝ (Fin 2);
  let E4 := S4StereographicMetric.E4;
  let emb := fun y : E2 => (!₂[y 0,y 1,0,0] : E4);
  letI : MeasurableSpace S := S4RoundVolume.borelMeasurableSpace;
  letI : BorelSpace S := S4RoundVolume.borelSpace;
  let μ := S4RoundVolume.roundVolume;
  let _O : Set S := {p | ((p : S4StereographicMetric.E5) 3 : ℂ) +
    ((p : S4StereographicMetric.E5) 4 : ℂ) * Complex.I ≠ 0};
  ∀ (ℓ ν : ℕ), 0 < 2 * ℓ → 2 * ℓ < ν →
    ∀ (up : S → ℂ) (line : Axis → ℂ) (ax : E2 → Axis) (k m : ℤ),
      let area := Measure.map ax ((volume : Measure E2).withDensity
        (fun y : E2 => ENNReal.ofReal ((S4StereographicMetric.conformalFactor (emb y))^2)));
      (Complex.I / (2 * (Real.pi : ℂ))) * (∫ p : Axis, line p ∂area) = (m : ℂ) →
      (1 / (8 * (Real.pi : ℂ)^2)) * (∫ p, up p ∂μ) = (ν : ℂ) * (k : ℂ) + 2 * (ℓ : ℂ) * (m : ℂ) →
      ((∫ p, up p ∂μ) / (8 * (Real.pi : ℂ)^2)).re =
        (ν : ℝ) * (k : ℝ) + 2 * (ℓ : ℝ) * (m : ℝ) ∧
      ∀ r : ℕ, 0 < r → r < ν →
        let θr := 2 * Real.pi * (r : ℝ) / (ν : ℝ);
        ((Complex.I / (2 * (Real.pi : ℂ))) * (∫ p : Axis, line p ∂area)) *
          ((Real.sin ((ℓ : ℝ) * θr) : ℂ) / (Real.sin (θr / 2) : ℂ)) =
        (m : ℂ) * ((Real.sin ((ℓ : ℝ) * θr) : ℂ) / (Real.sin (θr / 2) : ℂ))
)



theorem the_same_nonzero_normal_regular_locus_is_the_actual_axis_complement :
    ExpectedActualType0 := by
  dsimp only [ExpectedActualType0]
  intro p
  change (p.1 3 = 0 ∧ p.1 4 = 0) ↔
    ¬ ((p.1 3 : ℂ) + (p.1 4 : ℂ) * Complex.I ≠ 0)
  rw [not_not]
  constructor
  · rintro ⟨h3, h4⟩
    simp [h3, h4]
  · intro h
    exact ⟨by simpa [Complex.mul_re] using congrArg Complex.re h,
      by simpa [Complex.mul_im] using congrArg Complex.im h⟩

theorem the_same_sphere_quotient_is_determined_by_its_original_five_coordinates :
    ExpectedActualType1 := by
  dsimp only [ExpectedActualType1]
  intro q q' hFirst hNormal
  funext p
  apply Subtype.ext
  ext i
  fin_cases i
  · exact hFirst p 0
  · exact hFirst p 1
  · exact hFirst p 2
  · simpa [Complex.mul_re] using congrArg Complex.re (hNormal p)
  · simpa [Complex.mul_im] using congrArg Complex.im (hNormal p)

theorem the_same_native_wedge_determines_one_upstairs_density_in_the_round_orientation :
    ExpectedActualType2 := by
  dsimp only [ExpectedActualType2]
  intro w d d' hNonzero hd hd'
  funext p
  obtain ⟨v, hv⟩ := hNonzero p
  exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hv) ((hd p v).symm.trans (hd' p v))

theorem the_same_regular_quotient_read_determines_its_descended_density_on_every_regular_point :
    ExpectedActualType3 := by
  dsimp only [ExpectedActualType3]
  intro ν hν q hSurj up down down' hd hd' p hp
  obtain ⟨x, hx, hq⟩ := hSurj p hp
  have hνC : (ν : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt hν)
  have hEq := (hd x hx).symm.trans (hd' x hx)
  rw [hq] at hEq
  exact mul_left_cancel₀ hνC hEq

theorem the_same_regular_read_gives_the_same_round_integral_across_the_actual_null_axis :
    ExpectedActualType4 := by
  dsimp only [ExpectedActualType4]
  intro down down' hNull hEq
  have hO : ∀ᵐ p ∂S4RoundVolume.roundVolume,
      ((p.1 3 : ℂ) + (p.1 4 : ℂ) * Complex.I ≠ 0) :=
    ae_iff.mpr hNull
  have hAE : down =ᵐ[S4RoundVolume.roundVolume] down' := by
    filter_upwards [hO] with p hp
    exact hEq p hp
  exact ⟨hAE, integral_congr_ae hAE⟩

theorem the_same_literal_false_stereographic_axis_gives_the_same_pushed_area :
    ExpectedActualType5 := by
  dsimp only [ExpectedActualType5]
  intro ax ax' hAx hAx'
  have he : ax = ax' := funext fun x => Subtype.ext ((hAx x).trans (hAx' x).symm)
  exact ⟨he, by rw [he]⟩

theorem the_same_cover_and_tube_correction_give_the_original_signed_charge :
    ExpectedActualType6 := by
  dsimp only [ExpectedActualType6]
  intro ν ell hPos hLt k m cover desc reference hCover hReference hCorrection
  have hν : 0 < ν := hPos.trans hLt
  have hn : (ν : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt hν)
  have hd := sub_eq_iff_eq_add.mp hCorrection
  constructor
  · rw [hCover, hd, hReference]
    field_simp <;> ring
  · rw [hCover]
    field_simp

theorem the_same_cover_integral_survives_the_actual_descended_density_identification :
    ExpectedActualType7 := by
  dsimp only [ExpectedActualType7]
  intro ν _hν up d d' hNull hAgree hCover
  have hEq := (the_same_regular_read_gives_the_same_round_integral_across_the_actual_null_axis
    d d' hNull hAgree).2
  exact hCover.trans (congrArg (fun x : ℂ => (ν : ℂ) * x) hEq)


private abbrev d186S := S4StereographicMetric.S4

private abbrev d186Total (E : ASDSectors.NativeSU2Bundle.{u} d186S) :=
  Bundle.TotalSpace ASDSectors.SU2Model E.Fiber

private abbrev d186Mk (E : ASDSectors.NativeSU2Bundle.{u} d186S) (p : d186S)
    (v : E.Fiber p) : d186Total E := Bundle.TotalSpace.mk' ASDSectors.SU2Model p v

private def d186Cast (E : ASDSectors.NativeSU2Bundle.{u} d186S) {p q q' : d186S}
    (h : q = q') (f : E.Fiber p ≃ₗᵢ[ℂ] E.Fiber q) :
    E.Fiber p ≃ₗᵢ[ℂ] E.Fiber q' := h ▸ f

private theorem d186Cast_total (E : ASDSectors.NativeSU2Bundle.{u} d186S)
    {p q q' : d186S} (h : q = q') (f : E.Fiber p ≃ₗᵢ[ℂ] E.Fiber q)
    (v : E.Fiber p) : d186Mk E q' (d186Cast E h f v) = d186Mk E q (f v) := by
  cases h
  rfl

private theorem d186Cast_det (E : ASDSectors.NativeSU2Bundle.{u} d186S)
    {p q q' : d186S} (h : q = q') (f : E.Fiber p ≃ₗᵢ[ℂ] E.Fiber q)
    (v w : E.Fiber p) :
    E.determinant q' ![d186Cast E h f v, d186Cast E h f w] =
      E.determinant q ![f v,f w] := by
  cases h
  rfl

private theorem d186Mk_snd_heq (E : ASDSectors.NativeSU2Bundle.{u} d186S)
    {p q : d186S} {v : E.Fiber p} {w : E.Fiber q}
    (h : d186Mk E p v = d186Mk E q w) : HEq v w := by
  change (⟨p,v⟩ : d186Total E) = ⟨q,w⟩ at h
  injection h with hbase hfiber <;> first | exact hfiber | exact heq_of_eq hfiber

private abbrev d186Section (E : ASDSectors.NativeSU2Bundle.{u} d186S) :=
  (p : d186S) → E.Fiber p

private abbrev d186Smooth (E : ASDSectors.NativeSU2Bundle.{u} d186S)
    (s : d186Section E) :=
  ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
      (fun p => d186Mk E p (s p))

private theorem d186_finite_iterates
    (E : ASDSectors.NativeSU2Bundle.{u} d186S) (ν : ℕ) (hν : 1 < ν)
    (θ : ℝ) (lift : (p : d186S) → E.Fiber p ≃ₗᵢ[ℂ]
      E.Fiber (RoundS4CyclicGeometry.sphereRotate θ p))
    (hLD₁ : ∀ (p : d186S) (v w : E.Fiber p),
      E.determinant (RoundS4CyclicGeometry.sphereRotate θ p) ![lift p v,lift p w] =
        E.determinant p ![v,w])
    (hLS₁ : ∀ s : d186Section E, d186Smooth E s →
      ∃ t : d186Section E, d186Smooth E t ∧
        ∀ p, t (RoundS4CyclicGeometry.sphereRotate θ p) = lift p (s p)) :
    let rot := RoundS4CyclicGeometry.sphereRotate θ
    let Sector := fun (j : Fin ν) => RoundS4CyclicGeometry.sphereRotate ((j.val : ℝ) * θ)
    let one : Fin ν := ⟨1,hν⟩
    let next := fun (j : Fin ν) => (⟨(j.val + 1) % ν, Nat.mod_lt _ (by omega)⟩ : Fin ν)
    let liftTotal := fun w : d186Total E => d186Mk E (rot w.proj) (lift w.proj w.snd)
    (liftTotal^[ν]) = id →
    ∃ (L : (j : Fin ν) → (p : d186S) → E.Fiber p ≃ₗᵢ[ℂ] E.Fiber (Sector j p))
      (_ : ∀ (j : Fin ν) (p : d186S) (v w : E.Fiber p),
        E.determinant (Sector j p) ![L j p v,L j p w] = E.determinant p ![v,w])
      (_ : ∀ (j : Fin ν) (s : d186Section E), d186Smooth E s →
        ∃ t : d186Section E, d186Smooth E t ∧ ∀ p, t (Sector j p) = L j p (s p))
      (_ : ∀ p (v : E.Fiber p), HEq (L one p v) (lift p v))
      (_ : ∀ (j : Fin ν) (p : d186S) (v : E.Fiber p),
        HEq (L one (Sector j p) (L j p v)) (L (next j) p v)),
      ∀ (j : Fin ν) (p : d186S) (v : E.Fiber p),
        (liftTotal^[j.val]) (d186Mk E p v) = d186Mk E (Sector j p) (L j p v) := by
  intro rot Sector one next liftTotal hOrder
  classical
  have hsucc (n : ℕ) (p : d186S) :
      (rot^[n + 1]) p = rot ((rot^[n]) p) := by
    rw [Function.iterate_succ_apply']
  let P : (n : ℕ) → (p : d186S) → E.Fiber p ≃ₗᵢ[ℂ] E.Fiber ((rot^[n]) p) :=
    fun n =>
      Nat.rec (motive := fun n => (p : d186S) → E.Fiber p ≃ₗᵢ[ℂ] E.Fiber ((rot^[n]) p))
        (fun p => LinearIsometryEquiv.refl ℂ (E.Fiber p))
        (fun n f p => d186Cast E (hsucc n p).symm ((f p).trans (lift ((rot^[n]) p)))) n
  have hEvalNat (n : ℕ) (p : d186S) (v : E.Fiber p) :
      (liftTotal^[n]) (d186Mk E p v) = d186Mk E ((rot^[n]) p) (P n p v) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih]
      exact (d186Cast_total E (hsucc n p).symm
        ((P n p).trans (lift ((rot^[n]) p))) v).symm
  have hDetNat (n : ℕ) (p : d186S) (v w : E.Fiber p) :
      E.determinant ((rot^[n]) p) ![P n p v,P n p w] = E.determinant p ![v,w] := by
    induction n with
    | zero => rfl
    | succ n ih =>
      calc
        _ = E.determinant (rot ((rot^[n]) p))
          ![lift ((rot^[n]) p) (P n p v),lift ((rot^[n]) p) (P n p w)] :=
          d186Cast_det E (hsucc n p).symm ((P n p).trans (lift ((rot^[n]) p))) v w
        _ = E.determinant ((rot^[n]) p) ![P n p v,P n p w] :=
          hLD₁ _ _ _
        _ = _ := ih
  have hSectionNat (n : ℕ) (s : d186Section E) (hs : d186Smooth E s) :
      ∃ t : d186Section E, d186Smooth E t ∧
        ∀ p, (liftTotal^[n]) (d186Mk E p (s p)) =
          d186Mk E ((rot^[n]) p) (t ((rot^[n]) p)) := by
    induction n with
    | zero => exact ⟨s,hs,fun _ => rfl⟩
    | succ n ih =>
      obtain ⟨t,ht,hEval⟩ := ih
      obtain ⟨z,hz,hZ⟩ := hLS₁ t ht
      refine ⟨z,hz,fun p => ?_⟩
      rw [Function.iterate_succ_apply', hEval p]
      have hp := hsucc n p
      calc
        _ = d186Mk E (rot ((rot^[n]) p)) (z (rot ((rot^[n]) p))) :=
          congrArg (d186Mk E (rot ((rot^[n]) p))) (hZ ((rot^[n]) p)).symm
        _ = _ := congrArg (fun q : d186S => d186Mk E q (z q)) hp.symm
  have hSector (j : Fin ν) (p : d186S) : (rot^[j.val]) p = Sector j p :=
    RoundS4CyclicGeometry.sphereRotate_iterate θ j.val p
  let L := fun (j : Fin ν) (p : d186S) => d186Cast E (hSector j p) (P j.val p)
  have hEval (j : Fin ν) (p : d186S) (v : E.Fiber p) :
      (liftTotal^[j.val]) (d186Mk E p v) = d186Mk E (Sector j p) (L j p v) :=
    (hEvalNat j.val p v).trans (d186Cast_total E (hSector j p) (P j.val p) v).symm
  have hOneVal : one.val = 1 := rfl
  have hEvalOne (p : d186S) (v : E.Fiber p) :
      liftTotal (d186Mk E p v) = d186Mk E (Sector one p) (L one p v) := by
    simpa only [hOneVal,Function.iterate_one] using hEval one p v
  refine ⟨L, ?_, ?_, ?_, ?_, hEval⟩
  · intro j p v w
    exact (d186Cast_det E (hSector j p) (P j.val p) v w).trans
      (hDetNat j.val p v w)
  · intro j s hs
    obtain ⟨t,ht,hT⟩ := hSectionNat j.val s hs
    refine ⟨t,ht,fun p => ?_⟩
    apply eq_of_heq (d186Mk_snd_heq E
      ((congrArg (fun q : d186S => d186Mk E q (t q)) (hSector j p)).symm.trans
        ((hT p).symm.trans (hEval j p (s p)))))
  · intro p v
    exact d186Mk_snd_heq E (hEvalOne p v).symm
  · intro j p v
    apply d186Mk_snd_heq E
    calc
      _ = liftTotal (d186Mk E (Sector j p) (L j p v)) := (hEvalOne _ _).symm
      _ = (liftTotal^[j.val + 1]) (d186Mk E p v) := by
        rw [Function.iterate_succ_apply', hEval j p v]
      _ = (liftTotal^[(next j).val]) (d186Mk E p v) := by
        by_cases hj : j.val + 1 < ν
        · have hNextVal : (next j).val = j.val + 1 := Nat.mod_eq_of_lt hj
          rw [hNextVal]
        · have hEnd : j.val + 1 = ν := by have := j.isLt; omega
          have hNextVal : (next j).val = 0 := by
            change (j.val + 1) % ν = 0
            rw [hEnd,Nat.mod_self]
          rw [hNextVal,hEnd,hOrder]
          rfl
      _ = _ := hEval (next j) p v

theorem the_same_native_generator_builds_its_actual_finite_cyclic_lift_family :
    ExpectedActualType8.{u} := by
  dsimp only [ExpectedActualType8]
  intro E A hA hC ν ell hPos hLt lift hEigen hAdapted hLift hCov hHerm hDet hLiftDet hp
  exact d186_finite_iterates E ν (by omega) (2 * Real.pi / (ν : ℝ)) lift hLiftDet
    (fun s hs => by
      obtain ⟨t,ht,htRead,_⟩ := hCov s hs
      exact ⟨t,ht,htRead⟩) hp



theorem the_original_native_sphere_supplies_the_exact_full_charge_with_its_same_axis_and_cover :
    ExpectedActualType9.{u} := by
  dsimp only [ExpectedActualType9]
  intro E A hA hC ν ell hPos hLt lift hEigen hAdapted hLift hCov hHerm hDet hLiftDet
    upWedge upDensity hW hD hOrder
  obtain ⟨B,lineCurvature,hBiv,hTrace,hContinuous⟩ :=
    OriginalOrderedAxisConnectionHasItsSameIntrinsicCurvatureWinding.the_original_axis_supplies_its_same_adapted_bivector_and_continuous_trace_to_sphere_charge.{u}
      E A hA hC ν ell hPos hLt lift hEigen hAdapted hLift hCov
  obtain ⟨L,hLD,hLS,hOne,hNext,hEval⟩ :=
    the_same_native_generator_builds_its_actual_finite_cyclic_lift_family.{u}
      E A hA hC ν ell hPos hLt lift hEigen hAdapted hLift hCov hHerm hDet hLiftDet hOrder
  have hCharge :=
    OriginalSphereChargeIsItsChernDegreeAndSignedAxisWinding.the_original_sphere_charge_is_its_chern_degree_and_signed_axis_winding.{u}
      E A hA hC hHerm hDet ν ell hPos hLt lift hLiftDet hCov hEigen hAdapted hLift
      B lineCurvature hBiv hTrace hContinuous upWedge upDensity hW hD L hLD hLS hOne hNext
  exact ⟨B,lineCurvature,hBiv,hTrace,hContinuous,L,hLD,hLS,hOne,hNext,
    fun j p v => ⟨hEval j p v,hCharge⟩⟩

theorem the_same_charge_supplies_its_original_cover_axis_degree_and_tube_integrals :
    ExpectedActualType10.{u} := by
  dsimp only [ExpectedActualType10]
  intro E A hA hC ν ell hPos hLt lift hEigen hAdapted hLift hCov hHerm hDet hLiftDet
    upWedge upDensity hW hD hOrder
  obtain ⟨B,lineCurvature,hBiv,hTrace,hContinuous,L,hLD,hLS,hOne,hNext,hEval⟩ :=
    the_original_native_sphere_supplies_the_exact_full_charge_with_its_same_axis_and_cover.{u}
      E A hA hC ν ell hPos hLt lift hEigen hAdapted hLift hCov hHerm hDet hLiftDet
      upWedge upDensity hW hD hOrder
  let j₀ : Fin ν := ⟨0,by omega⟩
  let p₀ : d186S := S4StereographicMetric.sphereMap false 0
  have hCharge := (hEval j₀ p₀ 0).2
  obtain ⟨q,hT,axisProj,tube,axisChart,P,ε,U,s,hR1⟩ := hCharge
  obtain ⟨hε,hεHalf,hDom,hOpenQ,hSurj,hQVals,hQFix,hFiber,
    hProjSmooth,hProjVals,hProjQ,hTubeVals,hAxisChartVals,hCoordinates,hU,hAxisU,hOffAxis,
    hGSmooth,hGSU,hGId,hGMul,hGDeck,hPhase,hAxisUp,hR2⟩ := hR1
  obtain ⟨g0,E₀,e,hG0Smooth,hG0Formula,hG0Axis,hTriv,hUnitDet,hRead,hG0Id,hG0Mul,hG0SU,
    hAxisV,hAxisDown,hR3⟩ := hR2
  obtain ⟨G,hBSmooth,hBLie,hBPull,hBInverse,hBOverlap,hR4⟩ := hR3
  obtain ⟨W,B₀,a₀,hWOpen,hWAxis,hB₀Smooth,hB₀Read,hB₀Leibniz,hB₀Metric,hBetaSmooth,
    hBetaLie,hBetaOverlap,hBetaAxis,hLocalAxis,hR5⟩ := hR4
  obtain ⟨axisLabels,ε₀,χ,η,D₀,hI,hε₀,hε₀₁,hεLe,hCoverSmall,hχ,hχBound,hχOne,hχSupport,
    hη,hηZero,hPreferred,hFar,hMSmooth,hMLie,hMOverlap,hR6⟩ := hR5
  obtain ⟨Tg,fB,fM,hZeroT,hZeroDensity,hFSmoothB,hFSmoothM,hSignedSmooth,hBound,hTransition,
    hDivergence,hStereo,hPhysical,hR7⟩ := hR6
  obtain ⟨hA₀,hC₀,referenceWedge,fRef,aCut,cCut,cut,hReferenceWedge,hReferenceVolume,
    hReferenceSmooth,hReferenceInt,hMMeasurable,haCut,hCutOrder,hCutε,hCutSmooth,hCutOne,hCutZero,
    hCutInner,hOffTube,hTransfer,hR8⟩ := hR7
  obtain ⟨hAxisMeas,hUpInt,hBInt,hMInt,hLine,hDownIntegral,hCoverIntegral,hR9⟩ := hR8
  obtain ⟨k,m,hChernMass,hComplexM,hRealM,hCorrection,hFinal,_hFull⟩ := hR9
  exact ⟨B,lineCurvature,hBiv,hTrace,hContinuous,axisChart false,hAxisChartVals false,hAxisMeas,
    hUpInt,k,m,fB,fM,fRef,hBInt,hMInt,hDownIntegral,hCoverIntegral,hChernMass,hComplexM,
    hRealM,hCorrection,hFinal⟩

theorem the_same_integer_charge_and_axis_mass_are_ready_for_the_original_kernel_formulas :
    ExpectedActualType11 := by
  dsimp only [ExpectedActualType11]
  intro ell ν hPos hLt up line ax k m hMass hCharge
  constructor
  · rw [div_eq_mul_inv, mul_comm, ← one_mul ((8 * (Real.pi : ℂ)^2)⁻¹),
      ← div_eq_mul_inv, hCharge]
    push_cast
    simp
  · intro r hr hrν
    rw [hMass]

end KnotHolonomy.ProofExecution20261113.OriginalNativeSphereHasItsSameJointChernAndAxisCharge
