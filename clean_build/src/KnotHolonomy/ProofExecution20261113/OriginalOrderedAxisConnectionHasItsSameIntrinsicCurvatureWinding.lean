import KnotHolonomy.ProofExecution20261113.OriginalNativeSphereDeckLiftKeepsItsSameOrderedAxisConnection
import KnotHolonomy.ProofExecution20261113.OriginalRemovedSphereChartsBuildTheirSameNativeSU2Connection
import KnotHolonomy.ProofExecution20261113.OriginalIntrinsicLineCurvatureGivesTheActualSignedWindingMass
import KnotHolonomy.ProofExecution20261113.OriginalConstantDeckAtlasSuppliesItsAdaptedAxisFrames
import KnotHolonomy.ProofExecution20261113.OriginalClutchFrameChangesPreserveItsIntegralDegreeAndWinding
import KnotHolonomy.ProofExecution20261113.OriginalSphereChargeIsItsChernDegreeAndSignedAxisWinding

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 17000000
open Set Filter Function MeasureTheory Matrix Bundle Manifold CategoryTheory DifferentialGeometry.Topology Module KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofExecution20261113 KnotHolonomy.Topology.CircleFundamentalGroup
open scoped _root_.Topology ContDiff Manifold ENNReal BigOperators InnerProductSpace Matrix Matrix.Norms.Elementwise Bundle MeasureTheory Interval unitInterval
namespace KnotHolonomy.ProofExecution20261113.OriginalOrderedAxisConnectionHasItsSameIntrinsicCurvatureWinding

universe u

def ExpectedActualType0 : Prop := (
  let M := Matrix (Fin 2) (Fin 2) ℂ

  ∀ (g : KnotHolonomy.Analysis.SU2BoundaryPlane.SU2) (P F : M),
    let U := (g : M)
    let V := (↑(g⁻¹) : M)
    Matrix.trace ((U * P * V) * (U * F * V)) = Matrix.trace (P * F)
)

def ExpectedActualType1 : Prop := (
  let M := Matrix (Fin 2) (Fin 2) ℂ

  ∀ (P F : M), P.conjTranspose = P → F.conjTranspose = -F →
    (Matrix.trace (P * F)).re = 0
)

def ExpectedActualType2 : Prop := (
  let M := Matrix (Fin 2) (Fin 2) ℂ

  ∀ F : M, Matrix.trace (Matrix.diagonal ![(1 : ℂ),0] * F) = F 0 0
)

def ExpectedActualType3 : Prop := (
  let M := Matrix (Fin 2) (Fin 2) ℂ

  ∀ A B : M, A 0 1 = 0 → A 1 0 = 0 → B 0 1 = 0 → B 1 0 = 0 →
    (A * B - B * A) 0 0 = 0
)

def ExpectedActualType4 : Prop := (
  ∀ (E : ASDSectors.NativeSU2Bundle.{u} S4StereographicMetric.S4)
  (A : CovariantDerivative (𝓡 4) ASDSectors.SU2Model E.Fiber)
  (_hA : CovariantDerivative.ContMDiffCovariantDerivative A ∞)
  (_hC : ∀ (f : S4StereographicMetric.S4 → ℂ) (s : (q : S4StereographicMetric.S4) → E.Fiber q),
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
∀ (ν ell : ℕ), 0 < 2 * ell → 2 * ell < ν →
  let θ := 2 * Real.pi / (ν : ℝ);
  let eigFirst := Complex.exp (-Complex.I * (ell : ℂ) * (θ : ℂ));
  let eigOther := Complex.exp (Complex.I * (ell : ℂ) * (θ : ℂ));
  ∀ (lift : (p : S4) → E.Fiber p ≃ₗᵢ[ℂ] E.Fiber (RoundS4CyclicGeometry.sphereRotate θ p)),
    let d : (p : Axis) → E.Fiber (p : S4) ≃ₗᵢ[ℂ] E.Fiber (p : S4) :=
      fun p => Eq.mp
        (congrArg (fun y : S4 => E.Fiber (p : S4) ≃ₗᵢ[ℂ] E.Fiber y)
          (RoundS4CyclicGeometry.axis_fixed θ (p : S4) p.property))
        (lift (p : S4));
    (∀ p : Axis, ∃ e : Basis (Fin 2) ℂ (E.Fiber (p : S4)),
      d p (e 0) = eigFirst • e 0 ∧ d p (e 1) = eigOther • e 1) →
    (∀ p : Axis, ∃ b : Basis (Fin 4) ℝ (V p), Adapted p b) →
    ContMDiff ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model))
      ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
      (fun w : Bundle.TotalSpace ASDSectors.SU2Model E.Fiber =>
        Bundle.TotalSpace.mk' ASDSectors.SU2Model
          (RoundS4CyclicGeometry.sphereRotate θ w.proj) (lift w.proj w.snd)) →
    let proj : (p : Axis) → E.Fiber (p : S4) →ₗ[ℂ] E.Fiber (p : S4) :=
      fun p : Axis =>
      (eigFirst - eigOther)⁻¹ • (d p).toLinearEquiv.toLinearMap -
        ((eigFirst - eigOther)⁻¹ * eigOther) • (LinearMap.id : E.Fiber (p : S4) →ₗ[ℂ] E.Fiber (p : S4));
        let rot := RoundS4CyclicGeometry.sphereRotate θ;
        (∀ (sectionIn : (x : S4) → E.Fiber x),
          ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
            (fun x => Bundle.TotalSpace.mk' ASDSectors.SU2Model x (sectionIn x)) →
          ∃ τ : (x : S4) → E.Fiber x,
            ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
              (fun x => Bundle.TotalSpace.mk' ASDSectors.SU2Model x (τ x)) ∧
            (∀ p : S4, τ (rot p) = lift p (sectionIn p)) ∧
            ∀ (p : S4) (v : TangentSpace (𝓡 4) p),
              A τ (rot p) (mfderiv (𝓡 4) (𝓡 4) rot p v) = lift p (A sectionIn p v)) →
        let _readProj := fun (a : S4) (p : Axis) =>
          let chart := S4LocalTwistedCharts.fundamentalChart E a;
          LinearMap.toMatrixAlgEquiv (EuclideanSpace.basisFun (Fin 2) ℂ).toBasis
            ((chart.continuousLinearMapAt ℂ (p : S4)).toLinearMap.comp
              ((proj p).comp (chart.symmL ℂ (p : S4)).toLinearMap));
        ∃! (B : (p : Axis) → ⋀[ℝ]^2 (V p)), (∀ (p : Axis) (b : Basis (Fin 4) ℝ (V p)), Adapted p b →
  B p = exteriorPower.ιMulti ℝ 2 ![b 0,b 1])
)

def ExpectedActualType5 : Prop := (
  ∀ (E : ASDSectors.NativeSU2Bundle.{u} S4StereographicMetric.S4)
  (A : CovariantDerivative (𝓡 4) ASDSectors.SU2Model E.Fiber)
  (_hA : CovariantDerivative.ContMDiffCovariantDerivative A ∞)
  (_hC : ∀ (f : S4StereographicMetric.S4 → ℂ) (s : (q : S4StereographicMetric.S4) → E.Fiber q),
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
∀ (ν ell : ℕ), 0 < 2 * ell → 2 * ell < ν →
  let θ := 2 * Real.pi / (ν : ℝ);
  let eigFirst := Complex.exp (-Complex.I * (ell : ℂ) * (θ : ℂ));
  let eigOther := Complex.exp (Complex.I * (ell : ℂ) * (θ : ℂ));
  ∀ (lift : (p : S4) → E.Fiber p ≃ₗᵢ[ℂ] E.Fiber (RoundS4CyclicGeometry.sphereRotate θ p)),
    let d : (p : Axis) → E.Fiber (p : S4) ≃ₗᵢ[ℂ] E.Fiber (p : S4) :=
      fun p => Eq.mp
        (congrArg (fun y : S4 => E.Fiber (p : S4) ≃ₗᵢ[ℂ] E.Fiber y)
          (RoundS4CyclicGeometry.axis_fixed θ (p : S4) p.property))
        (lift (p : S4));
    (∀ p : Axis, ∃ e : Basis (Fin 2) ℂ (E.Fiber (p : S4)),
      d p (e 0) = eigFirst • e 0 ∧ d p (e 1) = eigOther • e 1) →
    (∀ p : Axis, ∃ b : Basis (Fin 4) ℝ (V p), Adapted p b) →
    ContMDiff ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model))
      ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
      (fun w : Bundle.TotalSpace ASDSectors.SU2Model E.Fiber =>
        Bundle.TotalSpace.mk' ASDSectors.SU2Model
          (RoundS4CyclicGeometry.sphereRotate θ w.proj) (lift w.proj w.snd)) →
    let proj : (p : Axis) → E.Fiber (p : S4) →ₗ[ℂ] E.Fiber (p : S4) :=
      fun p : Axis =>
      (eigFirst - eigOther)⁻¹ • (d p).toLinearEquiv.toLinearMap -
        ((eigFirst - eigOther)⁻¹ * eigOther) • (LinearMap.id : E.Fiber (p : S4) →ₗ[ℂ] E.Fiber (p : S4));
        let rot := RoundS4CyclicGeometry.sphereRotate θ;
        (∀ (sectionIn : (x : S4) → E.Fiber x),
          ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
            (fun x => Bundle.TotalSpace.mk' ASDSectors.SU2Model x (sectionIn x)) →
          ∃ τ : (x : S4) → E.Fiber x,
            ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
              (fun x => Bundle.TotalSpace.mk' ASDSectors.SU2Model x (τ x)) ∧
            (∀ p : S4, τ (rot p) = lift p (sectionIn p)) ∧
            ∀ (p : S4) (v : TangentSpace (𝓡 4) p),
              A τ (rot p) (mfderiv (𝓡 4) (𝓡 4) rot p v) = lift p (A sectionIn p v)) →
        let _readProj := fun (a : S4) (p : Axis) =>
          let chart := S4LocalTwistedCharts.fundamentalChart E a;
          LinearMap.toMatrixAlgEquiv (EuclideanSpace.basisFun (Fin 2) ℂ).toBasis
            ((chart.continuousLinearMapAt ℂ (p : S4)).toLinearMap.comp
              ((proj p).comp (chart.symmL ℂ (p : S4)).toLinearMap));
        
    ∀ p : Axis, (proj p).comp (proj p) = proj p ∧ ∃ e : Basis (Fin 2) ℂ (E.Fiber (p : S4)),
      d p (e 0) = eigFirst • e 0 ∧ d p (e 1) = eigOther • e 1 ∧
      proj p (e 0) = e 0 ∧ proj p (e 1) = 0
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
let Axis := ↥RoundS4CyclicGeometry.axis;
let E5 := S4StereographicMetric.E5;
let V := fun p : Axis => TangentSpace (𝓡 4) (p : S4);
let Adapted := fun (p : Axis) (b : Basis (Fin 4) ℝ (V p)) =>
  b.orientation = S4OutwardNativeOrientation.nativeOutwardOrientation (p : S4) ∧
  (∀ i j, S4StereographicMetric.roundInner (p : S4) (b i) (b j) = if i = j then 1 else 0) ∧
  S4OutwardNativeOrientation.ambientColumn (p : S4) (b 2) = (EuclideanSpace.single 3 (1 : ℝ) : E5) ∧
  S4OutwardNativeOrientation.ambientColumn (p : S4) (b 3) = (EuclideanSpace.single 4 (1 : ℝ) : E5);
∀ (ν ell : ℕ), 0 < 2 * ell → 2 * ell < ν →
  let θ := 2 * Real.pi / (ν : ℝ);
  let eigFirst := Complex.exp (-Complex.I * (ell : ℂ) * (θ : ℂ));
  let eigOther := Complex.exp (Complex.I * (ell : ℂ) * (θ : ℂ));
  ∀ (lift : (p : S4) → E.Fiber p ≃ₗᵢ[ℂ] E.Fiber (RoundS4CyclicGeometry.sphereRotate θ p)),
    let d : (p : Axis) → E.Fiber (p : S4) ≃ₗᵢ[ℂ] E.Fiber (p : S4) :=
      fun p => Eq.mp
        (congrArg (fun y : S4 => E.Fiber (p : S4) ≃ₗᵢ[ℂ] E.Fiber y)
          (RoundS4CyclicGeometry.axis_fixed θ (p : S4) p.property))
        (lift (p : S4));
    (∀ p : Axis, ∃ e : Basis (Fin 2) ℂ (E.Fiber (p : S4)),
      d p (e 0) = eigFirst • e 0 ∧ d p (e 1) = eigOther • e 1) →
    (∀ p : Axis, ∃ b : Basis (Fin 4) ℝ (V p), Adapted p b) →
    ContMDiff ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model))
      ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
      (fun w : Bundle.TotalSpace ASDSectors.SU2Model E.Fiber =>
        Bundle.TotalSpace.mk' ASDSectors.SU2Model
          (RoundS4CyclicGeometry.sphereRotate θ w.proj) (lift w.proj w.snd)) →
    let proj : (p : Axis) → E.Fiber (p : S4) →ₗ[ℂ] E.Fiber (p : S4) :=
      fun p : Axis =>
      (eigFirst - eigOther)⁻¹ • (d p).toLinearEquiv.toLinearMap -
        ((eigFirst - eigOther)⁻¹ * eigOther) • (LinearMap.id : E.Fiber (p : S4) →ₗ[ℂ] E.Fiber (p : S4));
        let rot := RoundS4CyclicGeometry.sphereRotate θ;
        (∀ (sectionIn : (x : S4) → E.Fiber x),
          ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
            (fun x => Bundle.TotalSpace.mk' ASDSectors.SU2Model x (sectionIn x)) →
          ∃ τ : (x : S4) → E.Fiber x,
            ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
              (fun x => Bundle.TotalSpace.mk' ASDSectors.SU2Model x (τ x)) ∧
            (∀ p : S4, τ (rot p) = lift p (sectionIn p)) ∧
            ∀ (p : S4) (v : TangentSpace (𝓡 4) p),
              A τ (rot p) (mfderiv (𝓡 4) (𝓡 4) rot p v) = lift p (A sectionIn p v)) →
        let readProj := fun (a : S4) (p : Axis) =>
          let chart := S4LocalTwistedCharts.fundamentalChart E a;
          LinearMap.toMatrixAlgEquiv (EuclideanSpace.basisFun (Fin 2) ℂ).toBasis
            ((chart.continuousLinearMapAt ℂ (p : S4)).toLinearMap.comp
              ((proj p).comp (chart.symmL ℂ (p : S4)).toLinearMap));
        ∀ (B : (p : Axis) → ⋀[ℝ]^2 (V p)), (∀ (p : Axis) (b : Basis (Fin 4) ℝ (V p)), Adapted p b →
  B p = exteriorPower.ιMulti ℝ 2 ![b 0,b 1]) →
    let readF := (fun (a : S4) (p : Axis)
    (hp : (p : S4) ∈ (S4LocalTwistedCharts.fundamentalChart E a).baseSet) =>
  Matrix.trace (readProj a p *
    S4NativeGaugeCurvatureBivector.fundamentalGaugeCurvatureOnBivectors
      E A hA hC a (p : S4) hp (B p)))
    ∀ (a a' : S4) (p : Axis)
      (ha : (p : S4) ∈ (S4LocalTwistedCharts.fundamentalChart E a).baseSet)
      (ha' : (p : S4) ∈ (S4LocalTwistedCharts.fundamentalChart E a').baseSet),
      readF a p ha = readF a' p ha'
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
let Axis := ↥RoundS4CyclicGeometry.axis;
let E5 := S4StereographicMetric.E5;
let V := fun p : Axis => TangentSpace (𝓡 4) (p : S4);
let Adapted := fun (p : Axis) (b : Basis (Fin 4) ℝ (V p)) =>
  b.orientation = S4OutwardNativeOrientation.nativeOutwardOrientation (p : S4) ∧
  (∀ i j, S4StereographicMetric.roundInner (p : S4) (b i) (b j) = if i = j then 1 else 0) ∧
  S4OutwardNativeOrientation.ambientColumn (p : S4) (b 2) = (EuclideanSpace.single 3 (1 : ℝ) : E5) ∧
  S4OutwardNativeOrientation.ambientColumn (p : S4) (b 3) = (EuclideanSpace.single 4 (1 : ℝ) : E5);
∀ (ν ell : ℕ), 0 < 2 * ell → 2 * ell < ν →
  let θ := 2 * Real.pi / (ν : ℝ);
  let eigFirst := Complex.exp (-Complex.I * (ell : ℂ) * (θ : ℂ));
  let eigOther := Complex.exp (Complex.I * (ell : ℂ) * (θ : ℂ));
  ∀ (lift : (p : S4) → E.Fiber p ≃ₗᵢ[ℂ] E.Fiber (RoundS4CyclicGeometry.sphereRotate θ p)),
    let d : (p : Axis) → E.Fiber (p : S4) ≃ₗᵢ[ℂ] E.Fiber (p : S4) :=
      fun p => Eq.mp
        (congrArg (fun y : S4 => E.Fiber (p : S4) ≃ₗᵢ[ℂ] E.Fiber y)
          (RoundS4CyclicGeometry.axis_fixed θ (p : S4) p.property))
        (lift (p : S4));
    (∀ p : Axis, ∃ e : Basis (Fin 2) ℂ (E.Fiber (p : S4)),
      d p (e 0) = eigFirst • e 0 ∧ d p (e 1) = eigOther • e 1) →
    (∀ p : Axis, ∃ b : Basis (Fin 4) ℝ (V p), Adapted p b) →
    ContMDiff ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model))
      ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
      (fun w : Bundle.TotalSpace ASDSectors.SU2Model E.Fiber =>
        Bundle.TotalSpace.mk' ASDSectors.SU2Model
          (RoundS4CyclicGeometry.sphereRotate θ w.proj) (lift w.proj w.snd)) →
    let proj : (p : Axis) → E.Fiber (p : S4) →ₗ[ℂ] E.Fiber (p : S4) :=
      fun p : Axis =>
      (eigFirst - eigOther)⁻¹ • (d p).toLinearEquiv.toLinearMap -
        ((eigFirst - eigOther)⁻¹ * eigOther) • (LinearMap.id : E.Fiber (p : S4) →ₗ[ℂ] E.Fiber (p : S4));
        let rot := RoundS4CyclicGeometry.sphereRotate θ;
        (∀ (sectionIn : (x : S4) → E.Fiber x),
          ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
            (fun x => Bundle.TotalSpace.mk' ASDSectors.SU2Model x (sectionIn x)) →
          ∃ τ : (x : S4) → E.Fiber x,
            ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
              (fun x => Bundle.TotalSpace.mk' ASDSectors.SU2Model x (τ x)) ∧
            (∀ p : S4, τ (rot p) = lift p (sectionIn p)) ∧
            ∀ (p : S4) (v : TangentSpace (𝓡 4) p),
              A τ (rot p) (mfderiv (𝓡 4) (𝓡 4) rot p v) = lift p (A sectionIn p v)) →
        let readProj := fun (a : S4) (p : Axis) =>
          let chart := S4LocalTwistedCharts.fundamentalChart E a;
          LinearMap.toMatrixAlgEquiv (EuclideanSpace.basisFun (Fin 2) ℂ).toBasis
            ((chart.continuousLinearMapAt ℂ (p : S4)).toLinearMap.comp
              ((proj p).comp (chart.symmL ℂ (p : S4)).toLinearMap));
        ∀ (B : (p : Axis) → ⋀[ℝ]^2 (V p)), (∀ (p : Axis) (b : Basis (Fin 4) ℝ (V p)), Adapted p b →
  B p = exteriorPower.ιMulti ℝ 2 ![b 0,b 1]) →
    let readF := (fun (a : S4) (p : Axis)
    (hp : (p : S4) ∈ (S4LocalTwistedCharts.fundamentalChart E a).baseSet) =>
  Matrix.trace (readProj a p *
    S4NativeGaugeCurvatureBivector.fundamentalGaugeCurvatureOnBivectors
      E A hA hC a (p : S4) hp (B p)))
    ∃! lineCurvature : Axis → ℂ, (∀ (a : S4) (p : Axis) (hp : (p : S4) ∈ (S4LocalTwistedCharts.fundamentalChart E a).baseSet),
  lineCurvature p = readF a p hp) ∧ Continuous lineCurvature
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
∀ (ν ell : ℕ), 0 < 2 * ell → 2 * ell < ν →
  let θ := 2 * Real.pi / (ν : ℝ);
  let eigFirst := Complex.exp (-Complex.I * (ell : ℂ) * (θ : ℂ));
  let eigOther := Complex.exp (Complex.I * (ell : ℂ) * (θ : ℂ));
  ∀ (lift : (p : S4) → E.Fiber p ≃ₗᵢ[ℂ] E.Fiber (RoundS4CyclicGeometry.sphereRotate θ p)),
    let d : (p : Axis) → E.Fiber (p : S4) ≃ₗᵢ[ℂ] E.Fiber (p : S4) :=
      fun p => Eq.mp
        (congrArg (fun y : S4 => E.Fiber (p : S4) ≃ₗᵢ[ℂ] E.Fiber y)
          (RoundS4CyclicGeometry.axis_fixed θ (p : S4) p.property))
        (lift (p : S4));
    (∀ p : Axis, ∃ e : Basis (Fin 2) ℂ (E.Fiber (p : S4)),
      d p (e 0) = eigFirst • e 0 ∧ d p (e 1) = eigOther • e 1) →
    (∀ p : Axis, ∃ b : Basis (Fin 4) ℝ (V p), Adapted p b) →
    ContMDiff ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model))
      ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
      (fun w : Bundle.TotalSpace ASDSectors.SU2Model E.Fiber =>
        Bundle.TotalSpace.mk' ASDSectors.SU2Model
          (RoundS4CyclicGeometry.sphereRotate θ w.proj) (lift w.proj w.snd)) →
    let proj : (p : Axis) → E.Fiber (p : S4) →ₗ[ℂ] E.Fiber (p : S4) :=
      fun p : Axis =>
      (eigFirst - eigOther)⁻¹ • (d p).toLinearEquiv.toLinearMap -
        ((eigFirst - eigOther)⁻¹ * eigOther) • (LinearMap.id : E.Fiber (p : S4) →ₗ[ℂ] E.Fiber (p : S4));
        let rot := RoundS4CyclicGeometry.sphereRotate θ;
        (∀ (sectionIn : (x : S4) → E.Fiber x),
          ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
            (fun x => Bundle.TotalSpace.mk' ASDSectors.SU2Model x (sectionIn x)) →
          ∃ τ : (x : S4) → E.Fiber x,
            ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
              (fun x => Bundle.TotalSpace.mk' ASDSectors.SU2Model x (τ x)) ∧
            (∀ p : S4, τ (rot p) = lift p (sectionIn p)) ∧
            ∀ (p : S4) (v : TangentSpace (𝓡 4) p),
              A τ (rot p) (mfderiv (𝓡 4) (𝓡 4) rot p v) = lift p (A sectionIn p v)) →
        let readProj := fun (a : S4) (p : Axis) =>
          let chart := S4LocalTwistedCharts.fundamentalChart E a;
          LinearMap.toMatrixAlgEquiv (EuclideanSpace.basisFun (Fin 2) ℂ).toBasis
            ((chart.continuousLinearMapAt ℂ (p : S4)).toLinearMap.comp
              ((proj p).comp (chart.symmL ℂ (p : S4)).toLinearMap));
        ∃ (B : (p : Axis) → ⋀[ℝ]^2 (V p)) (lineCurvature : Axis → ℂ),
    let readF := (fun (a : S4) (p : Axis)
    (hp : (p : S4) ∈ (S4LocalTwistedCharts.fundamentalChart E a).baseSet) =>
  Matrix.trace (readProj a p *
    S4NativeGaugeCurvatureBivector.fundamentalGaugeCurvatureOnBivectors
      E A hA hC a (p : S4) hp (B p)))
    (∀ (p : Axis) (b : Basis (Fin 4) ℝ (V p)), Adapted p b →
  B p = exteriorPower.ιMulti ℝ 2 ![b 0,b 1]) ∧ (∀ (a : S4) (p : Axis) (hp : (p : S4) ∈ (S4LocalTwistedCharts.fundamentalChart E a).baseSet),
  lineCurvature p = readF a p hp) ∧ Continuous lineCurvature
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
        ∃ (B : (p : Axis) → ⋀[ℝ]^2 (V p)) (lineCurvature : Axis → ℂ),
    let readF := (fun (a : S4) (p : Axis)
    (hp : (p : S4) ∈ (S4LocalTwistedCharts.fundamentalChart E a).baseSet) =>
  Matrix.trace (readProj a p *
    S4NativeGaugeCurvatureBivector.fundamentalGaugeCurvatureOnBivectors
      E A hA hC a (p : S4) hp (B p)))
    ∃ (hBiv : (∀ (p : Axis) (b : Basis (Fin 4) ℝ (V p)), Adapted p b →
  B p = exteriorPower.ιMulti ℝ 2 ![b 0,b 1])) (hTrace : (∀ (a : S4) (p : Axis) (hp : (p : S4) ∈ (S4LocalTwistedCharts.fundamentalChart E a).baseSet),
  lineCurvature p = readF a p hp)) (hContinuous : Continuous lineCurvature),
      type_of% (@KnotHolonomy.ProofExecution20261113.OriginalIntrinsicLineCurvatureGivesTheActualSignedWindingMass.the_original_intrinsic_line_curvature_gives_the_actual_signed_winding_mass.{u} E A hA hC ν ell hPos hLt lift hEigen hAdapted hLift hCov
        B lineCurvature hBiv hTrace hContinuous)
)

def ExpectedActualType10 : Prop := (
  ∀ (N : Type) [MeasurableSpace N] (μ : Measure N) (F : N → ℂ) (k : ℤ),
    Integrable F μ →
    (Complex.I / (2 * (Real.pi : ℂ))) * (∫ p, F p ∂μ) = -(k : ℂ) →
    Integrable (fun p => (F p).im) μ ∧ -(∫ p, (F p).im ∂μ) / (2 * Real.pi) = -(k : ℝ)
)

def ExpectedActualType11 : Prop := (
  let D := ↥(Metric.closedBall (0 : ℂ) 1)
  let j := fun x : Circle => (⟨(x : ℂ), by simp [Metric.mem_closedBall, dist_zero_right]⟩ : D)
  let b : Circle := -1
  let reflect := fun x : Circle => -x⁻¹
  let trace := fun (f : Circle → Circle) (t : unitInterval) =>
    f (b * Circle.exp ((2 * Real.pi) * (t : ℝ))) * (f b)⁻¹
  ∀ (z zNew : ContinuousMap Circle Circle) (inChange outChange : ContinuousMap D Circle),
    (∀ x : Circle, zNew x = (outChange (j (reflect x)))⁻¹ * z x * inChange (j x)) →
    ∀ (loop : Path (1 : Circle) 1) (k : ℤ) (mass : ℂ),
      (∀ t : unitInterval, loop t = trace z t) →
      circlePi1EquivInt (FundamentalGroup.fromPath ⟦loop⟧) = Multiplicative.ofAdd k →
      mass = -(k : ℂ) →
      ∃ (loopNew : Path (1 : Circle) 1),
        (∀ t : unitInterval, loopNew t = trace zNew t) ∧
        circlePi1EquivInt (FundamentalGroup.fromPath ⟦loopNew⟧) = Multiplicative.ofAdd k ∧ mass = -(k : ℂ)
)


private abbrev a184Mat := Matrix (Fin 2) (Fin 2) ℂ
private abbrev a184SU2 := KnotHolonomy.Analysis.SU2BoundaryPlane.SU2

private theorem a184InvLeft (g : a184SU2) : (((g⁻¹ : a184SU2) : a184Mat) * (g : a184Mat)) = 1 := by
  change ((g⁻¹ * g : a184SU2) : a184Mat) = 1
  simp

theorem the_same_ordered_line_trace_keeps_its_simultaneous_su2_chart_transport :
    ExpectedActualType0 := by
  dsimp only [ExpectedActualType0]
  intro g P F
  let U : a184Mat := g
  let V : a184Mat := ((g⁻¹ : a184SU2) : a184Mat)
  have hVU : V * U = 1 := a184InvLeft g
  change Matrix.trace ((U * P * V) * (U * F * V)) = Matrix.trace (P * F)
  have hm : (U * P * V) * (U * F * V) = U * (P * F) * V := by
    calc
      _ = U * P * ((V * U) * F) * V := by simp only [mul_assoc]
      _ = _ := by rw [hVU, one_mul, mul_assoc U P F]
  rw [hm, Matrix.trace_mul_comm (U * (P * F)), ← mul_assoc, hVU, one_mul]

theorem the_same_hermitian_line_trace_of_skew_curvature_is_imaginary :
    ExpectedActualType1 := by
  dsimp only [ExpectedActualType1]
  intro P F hP hF
  have hc : star (Matrix.trace (P * F)) = -(Matrix.trace (P * F)) := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hP, hF, neg_mul,
      Matrix.trace_neg, Matrix.trace_mul_comm F P]
  have hr := congrArg Complex.re hc
  simp only [Complex.star_def, Complex.conj_re, Complex.neg_re] at hr
  linarith

theorem the_same_ordered_first_projection_reads_the_first_curvature_coefficient :
    ExpectedActualType2 := by
  dsimp only [ExpectedActualType2]
  intro F
  simp [Matrix.trace, Matrix.diagonal_mul, Fin.sum_univ_two]

theorem the_same_actual_diagonal_tangent_rows_have_zero_first_commutator :
    ExpectedActualType3 := by
  dsimp only [ExpectedActualType3]
  intro A B hA01 hA10 hB01 hB10
  simp [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two, hA01, hA10, hB01, hB10, mul_comm]

private theorem a184PhasesDistinctRoot {ν ell : ℕ} {z : ℂ} (hpos : 0 < 2 * ell)
    (hlt : 2 * ell < ν) (hz : IsPrimitiveRoot z ν) : z ^ (-(ell : ℤ)) ≠ z ^ ell := by
  intro he
  have hz₀ : z ≠ 0 := norm_ne_zero_iff.mp ((hz.norm'_eq_one (by omega)).trans_ne one_ne_zero)
  have he' : (z ^ ell)⁻¹ = z ^ ell := by
    simpa [_root_.zpow_neg, zpow_natCast] using he
  have hp : z ^ (2 * ell) = 1 := calc
    _ = z ^ ell * z ^ ell := by rw [two_mul, pow_add]
    _ = (z ^ ell)⁻¹ * z ^ ell := congrArg (fun a : ℂ => a * z ^ ell) he'.symm
    _ = 1 := inv_mul_cancel₀ (pow_ne_zero ell hz₀)
  exact (not_le_of_gt hlt) (Nat.le_of_dvd hpos ((hz.pow_eq_one_iff_dvd _).mp hp))

private theorem a184PhasesDistinct (ν ell : ℕ) (hpos : 0 < 2 * ell) (hlt : 2 * ell < ν) :
    let θ := 2 * Real.pi / (ν : ℝ)
    Complex.exp (-Complex.I * (ell : ℂ) * (θ : ℂ)) ≠ Complex.exp (Complex.I * (ell : ℂ) * (θ : ℂ)) := by
  intro θ
  let ζ : ℂ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (ν : ℂ))
  have hζ : ζ = Complex.exp (Complex.I * (θ : ℂ)) := by
    change Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (ν : ℂ)) =
      Complex.exp (Complex.I * (θ : ℂ))
    congr 1
    dsimp only [θ]
    push_cast
    ring
  have hFirst : ζ ^ (-(ell : ℤ)) = Complex.exp (-Complex.I * (ell : ℂ) * (θ : ℂ)) := by
    rw [hζ, ← Complex.exp_int_mul]
    congr 1
    push_cast
    ring
  have hOther : ζ ^ ell = Complex.exp (Complex.I * (ell : ℂ) * (θ : ℂ)) := by
    rw [hζ, ← Complex.exp_nat_mul]
    congr 1
    ring
  have hNe : ζ ^ (-(ell : ℤ)) ≠ ζ ^ ell :=
    a184PhasesDistinctRoot hpos hlt (Complex.isPrimitiveRoot_exp ν (hpos.trans hlt).ne')
  rwa [hFirst, hOther] at hNe

theorem the_same_polynomial_ordered_line_projector_retains_its_actual_two_eigenvalues :
    ExpectedActualType5.{u} := by
  unfold ExpectedActualType5
  intro E A _hA _hC S4 Axis E5 V Adapted ν ell hPos hLt θ eigFirst eigOther lift d
    hEigen _hAdapted _hLift proj rot _hCov _readProj p
  obtain ⟨e, h₀, h₁⟩ := hEigen p
  have hEigNe : eigFirst ≠ eigOther := a184PhasesDistinct ν ell hPos hLt
  have hFix : proj p (e 0) = e 0 := by
    change (eigFirst - eigOther)⁻¹ • d p (e 0) -
        ((eigFirst - eigOther)⁻¹ * eigOther) • e 0 = e 0
    rw [h₀, smul_smul, ← sub_smul, ← mul_sub, inv_mul_cancel₀ (sub_ne_zero.mpr hEigNe), one_smul]
  have hKill : proj p (e 1) = 0 := by
    change (eigFirst - eigOther)⁻¹ • d p (e 1) -
        ((eigFirst - eigOther)⁻¹ * eigOther) • e 1 = 0
    rw [h₁, smul_smul, sub_self]
  refine ⟨?_, e, h₀, h₁, hFix, hKill⟩
  apply e.ext
  intro i
  fin_cases i
  · change proj p (proj p (e 0)) = proj p (e 0)
    simp only [hFix]
  · change proj p (proj p (e 1)) = proj p (e 1)
    simp only [hKill, map_zero]

private theorem a184RealPartMultiplier (z : ℂ) :
    ((Complex.I / (2 * (Real.pi : ℂ))) * z).re = -z.im / (2 * Real.pi) := by
  have hDen : (2 : ℂ) * (Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [div_mul_eq_mul_div, hDen, Complex.div_ofReal_re]
  simp [Complex.mul_re]

theorem the_same_line_curvature_mass_retains_the_imaginary_sign_under_the_actual_circle_integer :
    ExpectedActualType10 := by
  dsimp only [ExpectedActualType10]
  intro P _ μ F k hInt hMass
  have hIntegrable : Integrable (fun p => (F p).im) μ := Complex.imCLM.integrable_comp hInt
  have him : (∫ p, (F p).im ∂μ) = (∫ p, F p ∂μ).im :=
    Complex.imCLM.integral_comp_comm hInt
  refine ⟨hIntegrable, ?_⟩
  rw [him]
  simpa only [a184RealPartMultiplier, Complex.neg_re, Complex.intCast_re] using
    congrArg Complex.re hMass


theorem the_same_oriented_unit_axis_bivector_is_independent_of_the_adapted_frame :
    ExpectedActualType4.{u} := by
  unfold ExpectedActualType4
  intro E A hA hC S4 Axis E5 V Adapted ν ell _hPos _hLt θ eigFirst eigOther lift d
    _hEigen hAdapted _hLift proj rot _hCov _readProj
  classical
  let basisAt : (p : Axis) → Basis (Fin 4) ℝ (V p) := fun p => Classical.choose (hAdapted p)
  have hBasis (p : Axis) : Adapted p (basisAt p) := Classical.choose_spec (hAdapted p)
  let axisBivector : (p : Axis) → ⋀[ℝ]^2 (V p) := fun p =>
    exteriorPower.ιMulti ℝ 2 ![basisAt p 0, basisAt p 1]
  have href (p : Axis) :
      (p : S4) ∈ (S4LocalTwistedCharts.fundamentalChart E (p : S4)).baseSet :=
    by
      letI : FiberBundle ASDSectors.SU2Model E.Fiber := E.fiberBundle
      exact FiberBundle.mem_baseSet_trivializationAt ASDSectors.SU2Model E.Fiber (p : S4)
  refine ⟨axisBivector, ?_, ?_⟩
  · intro p b hb
    have h := S4OriginalFixedAxisBivectorAndOrderedLineDensity.the_original_fixed_axis_bivector_and_line_density_agree
      E A hA hC (p : S4) (p : S4) (p : S4) (href p) (href p) (d p) p.property
        (basisAt p) b (hBasis p) hb
    first | exact h.1 | exact h.1.symm
  · intro other hOther
    funext p
    exact hOther p (basisAt p) (hBasis p)

theorem the_same_intrinsic_first_line_curvature_read_agrees_across_actual_native_charts : ExpectedActualType6.{u} := by
  dsimp only [ExpectedActualType6]
  intro E A hA hC ν ell hPos hLt lift hEigen hAdapted hLift hCov B hB a a' p ha ha'
  obtain ⟨B₀, line, hB₀, hLine⟩ := (S4ActualDeckGeneratorHasItsIntrinsicFirstLineCurvature.the_actual_deck_generator_has_its_intrinsic_first_line_curvature.{u} E A hA hC ν ell hPos hLt lift hEigen hAdapted).2.2.2
  have hEq : B = B₀ := by
    funext q
    obtain ⟨b,hb⟩ := hAdapted q
    exact (hB q b hb).trans (hB₀ q b hb).symm
  subst B
  exact (hLine a p ha).symm.trans (hLine a' p ha')

theorem the_same_intrinsic_axis_mass_transfers_across_the_two_actual_disk_frame_changes : ExpectedActualType11 := by
  dsimp only [ExpectedActualType11]
  intro z zNew inChange outChange hChange loop k mass hTrace hK hMass
  obtain ⟨l,lNew,lRev,hRead,hSame,_⟩ := OriginalClutchFrameChangesPreserveItsIntegralDegreeAndWinding.the_original_axis_clutch_winding_is_invariant_under_its_two_disk_frame_changes z zNew inChange outChange hChange
  have hLoop : loop = l := by
    apply DFunLike.ext
    intro t
    exact (hTrace t).trans (hRead t).1.symm
  refine ⟨lNew,fun t => (hRead t).2.1,?_,hMass⟩
  rwa [← hSame, ← hLoop]



private abbrev D184S := S4StereographicMetric.S4
private abbrev D184Axis := ↥RoundS4CyclicGeometry.axis
private abbrev D184M := Matrix (Fin 2) (Fin 2) ℂ
private abbrev D184F := ASDSectors.SU2Model
private abbrev D184X4 := S4StereographicMetric.E4
private abbrev D184X2 := EuclideanSpace ℝ (Fin 2)
private abbrev d184σ := S4StereographicMetric.sphereMap
private abbrev d184ρ (c : Bool) : OpenPartialHomeomorph D184S D184X4 :=
  if c then RoundS4CyclicGeometry.chartInfinityOPH else RoundS4CyclicGeometry.chartZeroOPH

private def d184embed : D184X2 →ₗ[ℝ] D184X4 where
  toFun x := !₂[x 0, x 1, 0, 0]
  map_add' x y := by ext i; fin_cases i <;> simp
  map_smul' r x := by ext i; fin_cases i <;> simp

private def d184drop : D184X4 →ₗ[ℝ] D184X2 where
  toFun x := !₂[x 0,x 1]
  map_add' x y := by ext i; fin_cases i <;> rfl
  map_smul' r x := by ext i; fin_cases i <;> rfl

private theorem d184_σ_symm (c : Bool) (x : D184X4) : d184σ c x = (d184ρ c).symm x := by
  cases c
  · change S4StereographicMetric.sphereMap false x = RoundS4CyclicGeometry.chartZeroOPH.symm x
    rw [← S4StereographicTransitionPositive.actual_chart_transition.1,
      RoundS4CyclicGeometry.chartZeroOPH_inverse_literal]
  · change S4StereographicMetric.sphereMap true x = RoundS4CyclicGeometry.chartInfinityOPH.symm x
    rw [← S4StereographicTransitionPositive.actual_chart_transition.2.1,
      RoundS4CyclicGeometry.chartInfinityOPH_inverse_literal]

private theorem d184_chart_cover (p : D184S) : ∃ c, p ∈ (d184ρ c).source := by
  let E5 := S4StereographicMetric.E5
  obtain ⟨c,x,hx⟩ : ∃ (c : Bool) (x : D184X4), d184σ c x = p := by
    by_cases hp : (p : E5) ≠ -RoundS4CyclicGeometry.north
    · refine ⟨false, RoundS4CyclicGeometry.chartZeroOPH p, ?_⟩
      change S4StereographicMetric.sphereMap false (RoundS4CyclicGeometry.chartZeroOPH p) = p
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
      change S4StereographicMetric.sphereMap true (RoundS4CyclicGeometry.chartInfinityOPH p) = p
      rw [← S4StereographicTransitionPositive.actual_chart_transition.2.1]
      exact RoundS4CyclicGeometry.chartInfinity_leftInverse p hn
  refine ⟨c, ?_⟩
  rw [← hx,d184_σ_symm]
  apply (d184ρ c).map_target
  cases c <;> first | (change x ∈ (Set.univ : Set D184X4); exact mem_univ x) | simp [d184ρ, RoundS4CyclicGeometry.chartZeroOPH, RoundS4CyclicGeometry.chartInfinityOPH]

private theorem d184_chart_axis (c : Bool) (p : D184Axis) (hp : (p : D184S) ∈ (d184ρ c).source) :
    d184σ c (d184embed (d184drop (d184ρ c p))) = (p : D184S) := by
  have hLeft : d184σ c (d184ρ c p) = (p : D184S) := by
    rw [d184_σ_symm]
    exact (d184ρ c).left_inv hp
  have hNormal : (d184ρ c p) 2 = 0 ∧ (d184ρ c p) 3 = 0 := by
    have hs : d184σ c (d184ρ c p) ∈ RoundS4CyclicGeometry.axis := hLeft.symm ▸ p.property
    let x := d184ρ c p
    change x 2 = 0 ∧ x 3 = 0
    change d184σ c x ∈ RoundS4CyclicGeometry.axis at hs
    have hDen : (1 + ‖x‖ ^ 2 : ℝ) ≠ 0 := by positivity
    cases c
    · change S4StereographicMetric.sphereMap false x ∈ RoundS4CyclicGeometry.axis at hs
      rw [← S4StereographicTransitionPositive.actual_chart_transition.1] at hs
      simpa [RoundS4CyclicGeometry.axis, RoundS4CyclicGeometry.chartZero,
        RoundS4CyclicGeometry.chartZeroAmbient, hDen, div_eq_zero_iff] using hs
    · change S4StereographicMetric.sphereMap true x ∈ RoundS4CyclicGeometry.axis at hs
      rw [← S4StereographicTransitionPositive.actual_chart_transition.2.1] at hs
      simpa [RoundS4CyclicGeometry.axis, RoundS4CyclicGeometry.chartInfinity,
        RoundS4CyclicGeometry.chartInfinityAmbient, hDen, div_eq_zero_iff] using hs
  have he : d184embed (d184drop (d184ρ c p)) = d184ρ c p := by
    ext i
    fin_cases i <;> simp [d184embed,d184drop,hNormal.1,hNormal.2]
  rw [he,hLeft]

private abbrev d184D (E : ASDSectors.NativeSU2Bundle.{u} D184S) (θ : ℝ)
    (lift : (p : D184S) → E.Fiber p ≃ₗᵢ[ℂ] E.Fiber (RoundS4CyclicGeometry.sphereRotate θ p))
    (p : D184Axis) : E.Fiber (p : D184S) ≃ₗᵢ[ℂ] E.Fiber (p : D184S) :=
  Eq.mp (congrArg (fun y : D184S => E.Fiber (p : D184S) ≃ₗᵢ[ℂ] E.Fiber y)
    (RoundS4CyclicGeometry.axis_fixed θ (p : D184S) p.property)) (lift p)

private theorem d184_total_cast (E : ASDSectors.NativeSU2Bundle.{u} D184S) {p q : D184S} (h : q = p)
    (e : E.Fiber p ≃ₗᵢ[ℂ] E.Fiber q) (v : E.Fiber p) :
    Bundle.TotalSpace.mk' D184F q (e v) =
      Bundle.TotalSpace.mk' D184F p
        ((Eq.mp (congrArg (fun y : D184S => E.Fiber p ≃ₗᵢ[ℂ] E.Fiber y) h) e) v) := by
  subst q
  rfl

private abbrev d184Lift (E : ASDSectors.NativeSU2Bundle.{u} D184S) (θ : ℝ)
    (lift : (p : D184S) → E.Fiber p ≃ₗᵢ[ℂ] E.Fiber (RoundS4CyclicGeometry.sphereRotate θ p))
    (z : Bundle.TotalSpace D184F E.Fiber) : Bundle.TotalSpace D184F E.Fiber :=
  Bundle.TotalSpace.mk' D184F (RoundS4CyclicGeometry.sphereRotate θ z.proj) (lift z.proj z.snd)

private abbrev d184Read (E : ASDSectors.NativeSU2Bundle.{u} D184S)
    (D : (p : D184Axis) → E.Fiber (p : D184S) →ₗ[ℂ] E.Fiber (p : D184S))
    (a : D184S) (p : D184Axis) : D184M :=
  let e := S4LocalTwistedCharts.fundamentalChart E a
  LinearMap.toMatrixAlgEquiv (EuclideanSpace.basisFun (Fin 2) ℂ).toBasis
    ((e.continuousLinearMapAt ℂ (p : D184S)).toLinearMap.comp
      ((D p).comp (e.symmL ℂ (p : D184S)).toLinearMap))

private theorem d184_contDeck (E : ASDSectors.NativeSU2Bundle.{u} D184S) (θ : ℝ)
    (lift : (p : D184S) → E.Fiber p ≃ₗᵢ[ℂ] E.Fiber (RoundS4CyclicGeometry.sphereRotate θ p))
    (hLift : Continuous (d184Lift E θ lift)) (a : D184S) :
    ContinuousOn (d184Read E (fun p => (d184D E θ lift p).toLinearEquiv.toLinearMap) a)
      ((fun p : D184Axis => (p : D184S)) ⁻¹' (S4LocalTwistedCharts.fundamentalChart E a).baseSet) := by
  let e := S4LocalTwistedCharts.fundamentalChart E a
  let b := (EuclideanSpace.basisFun (Fin 2) ℂ).toBasis
  let U : Set D184Axis := (fun p : D184Axis => (p : D184S)) ⁻¹' e.baseSet
  change ContinuousOn _ U
  rw [continuousOn_iff_continuous_domRestrict]
  apply continuous_matrix
  intro i j
  let base : U → D184S := fun p => (p.1 : D184S)
  have hBase : Continuous base := continuous_subtype_val.comp continuous_subtype_val
  let s : U → Bundle.TotalSpace D184F E.Fiber := fun p =>
    Bundle.TotalSpace.mk' D184F (base p) (e.symm (base p) (b j))
  have hSec : Continuous s :=
    e.continuousOn_symm.comp_continuous (hBase.prodMk continuous_const)
      (fun p => ⟨p.2,mem_univ _⟩)
  have hSource (p : U) : d184Lift E θ lift (s p) ∈ e.source := by
    apply e.mem_source.mpr
    change RoundS4CyclicGeometry.sphereRotate θ (base p) ∈ e.baseSet
    rw [RoundS4CyclicGeometry.axis_fixed θ (base p) p.1.property]
    exact p.2
  have hCoord : Continuous (fun p : U => (e (d184Lift E θ lift (s p))).2) :=
    (e.continuousOn.comp_continuous (hLift.comp hSec) hSource).snd
  have hElem : Continuous fun p : U => ((e (d184Lift E θ lift (s p))).2) i :=
    (PiLp.proj (𝕜 := ℂ) 2 (fun _ : Fin 2 => ℂ) i).continuous.comp hCoord
  refine hElem.congr fun p => ?_
  change ((e (d184Lift E θ lift (s p))).2) i =
    d184Read E (fun p => (d184D E θ lift p).toLinearEquiv.toLinearMap) a p.1 i j
  have hCast : d184Lift E θ lift (s p) =
      Bundle.TotalSpace.mk' D184F (base p)
        (d184D E θ lift p.1 (e.symm (base p) (b j))) :=
    d184_total_cast E (RoundS4CyclicGeometry.axis_fixed θ (base p) p.1.property) _ _
  rw [hCast]
  unfold d184Read
  rw [LinearMap.toMatrixAlgEquiv_apply]
  change ((e _).2) i =
    (e.continuousLinearMapAt ℂ (base p)
      (d184D E θ lift p.1 (e.symmL ℂ (base p) (b j)))) i
  rw [e.symmL_apply p.2, Trivialization.continuousLinearMapAt_apply_of_mem ℂ e p.2]

private theorem d184_matrixMul_on {T : Type*} [TopologicalSpace T] {U : Set T} {f g : T → D184M}
    (hf : ContinuousOn f U) (hg : ContinuousOn g U) : ContinuousOn (fun t => f t * g t) U := by
  rw [continuousOn_iff_continuous_domRestrict] at hf hg ⊢
  exact hf.matrix_mul hg

private theorem d184_trace_cont : Continuous (Matrix.trace : D184M → ℂ) := by
  show Continuous (fun a : D184M => ∑ i : Fin 2, a i i)
  exact continuous_finsetSum _ (fun i _ => (continuous_apply i).comp (continuous_apply i))

theorem the_same_first_line_read_is_the_unique_continuous_intrinsic_curvature : ExpectedActualType7.{u} := by
  dsimp only [ExpectedActualType7]
  intro E A hA hC ν ell hPos hLt lift hEigen hAdapted hLift _hCov B hB
  let θ := 2 * Real.pi / (ν : ℝ)
  let e₀ := Complex.exp (-Complex.I * (ell : ℂ) * (θ : ℂ))
  let e₁ := Complex.exp (Complex.I * (ell : ℂ) * (θ : ℂ))
  let D := fun p : D184Axis => (d184D E θ lift p).toLinearEquiv.toLinearMap
  let P := fun p : D184Axis => (e₀-e₁)⁻¹ • D p - ((e₀-e₁)⁻¹ * e₁) •
    (LinearMap.id : E.Fiber (p : D184S) →ₗ[ℂ] E.Fiber (p : D184S))
  have hDeck :=
    S4ActualDeckGeneratorHasItsIntrinsicFirstLineCurvature.the_actual_deck_generator_has_its_intrinsic_first_line_curvature.{u}
      E A hA hC ν ell hPos hLt lift hEigen hAdapted
  obtain ⟨B₀,line,hB₀,hLine⟩ := hDeck.2.2.2
  have hEq : B = B₀ := by
    funext q
    obtain ⟨b,hb⟩ := hAdapted q
    exact (hB q b hb).trans (hB₀ q b hb).symm
  subst B
  letI : FiberBundle D184F E.Fiber := E.fiberBundle
  refine ⟨line,⟨hLine,?_⟩,?_⟩
  · apply continuous_iff_continuousAt.mpr
    intro p
    let a : D184S := (p : D184S)
    let e := S4LocalTwistedCharts.fundamentalChart E a
    obtain ⟨c,hp⟩ := d184_chart_cover (p : D184S)
    let U : Set D184Axis := (fun r : D184Axis => (r : D184S)) ⁻¹' e.baseSet ∩
      (fun r : D184Axis => (r : D184S)) ⁻¹' (d184ρ c).source
    have hU : IsOpen U := (e.open_baseSet.preimage continuous_subtype_val).inter
      ((d184ρ c).open_source.preimage continuous_subtype_val)
    have hpU : p ∈ U := ⟨FiberBundle.mem_baseSet_trivializationAt D184F E.Fiber a,hp⟩
    let x : D184Axis → D184X2 := fun r => d184drop (d184ρ c r)
    let q : D184X2 → D184S := fun y => d184σ c (d184embed y)
    have hReadQ (r : D184Axis) (hr : r ∈ U) : q (x r) = (r : D184S) :=
      d184_chart_axis c r hr.2
    have hx : ContinuousOn x U := by
      have hρ : ContinuousOn (fun r : D184Axis => d184ρ c r) U :=
        (d184ρ c).continuousOn.comp continuous_subtype_val.continuousOn (fun _ hr => hr.2)
      exact d184drop.continuous_of_finiteDimensional.comp_continuousOn hρ
    let W := q ⁻¹' e.baseSet
    have hxW : MapsTo x U W := by
      intro r hr
      change q (x r) ∈ e.baseSet
      rw [hReadQ r hr]
      exact hr.1
    let b := fun i : Fin 2 => (EuclideanSpace.single i (1 : ℝ) : D184X2)
    let Γ := fun (i : Fin 2) (y : D184X2) =>
      S4FundamentalConnectionCoordinates.fundamentalGamma E A a (q y)
        (mfderiv 𝓘(ℝ,D184X2) (𝓡 4) q y (b i))
    let dΓ := fun (i j : Fin 2) (y : D184X2) => fderiv ℝ (Γ j) y (b i)
    let Ω := fun y : D184X2 =>
      dΓ 0 1 y - dΓ 1 0 y + Γ 0 y * Γ 1 y - Γ 1 y * Γ 0 y
    let scale := fun y : D184X2 => S4StereographicMetric.conformalFactor (d184embed y)
    have hDisks :=
      S4OriginalFixedAxisCurvatureInItsOrientedDisks.the_original_fixed_axis_curvature_pulls_back_with_its_exact_area_factor.{u}
        E A hA hC a c
    have hW : IsOpen W := hDisks.1
    have hΓ (i : Fin 2) : ContDiffOn ℝ ∞ (Γ i) W := hDisks.2.1 i
    have hΓd (i j : Fin 2) : ContinuousOn (dΓ i j) W := by
      have hder : ContinuousOn (fderiv ℝ (Γ j)) W :=
        ((hΓ j).fderiv_of_isOpen hW (m := 0) (by simp)).continuousOn
      exact (ContinuousLinearMap.apply ℝ D184M (b i)).continuous.comp_continuousOn hder
    have hΩ : ContinuousOn Ω W := by
      change ContinuousOn (fun y : D184X2 =>
        dΓ 0 1 y - dΓ 1 0 y + Γ 0 y * Γ 1 y - Γ 1 y * Γ 0 y) W
      exact (((hΓd 0 1).sub (hΓd 1 0)).add
        (d184_matrixMul_on (hΓ 0).continuousOn (hΓ 1).continuousOn)).sub
        (d184_matrixMul_on (hΓ 1).continuousOn (hΓ 0).continuousOn)
    have hReadP : ContinuousOn (d184Read E P a) U := by
      have hd : ContinuousOn (d184Read E D a) U :=
        (d184_contDeck E θ lift hLift.continuous a).mono inter_subset_left
      have hcont : ContinuousOn (fun r => (e₀-e₁)⁻¹ • (d184Read E D a r - e₁ • (1 : D184M))) U := by
        rw [continuousOn_iff_continuous_domRestrict] at hd ⊢
        apply continuous_matrix
        intro i j
        change Continuous (fun r : U => (e₀-e₁)⁻¹ *
          (d184Read E D a r.1 i j - (e₁ • (1 : D184M)) i j))
        exact continuous_const.mul ((hd.matrix_elem i j).sub continuous_const)
      refine hcont.congr fun r hr => ?_
      exact hDeck.2.2.1 a r hr.1
    have hScale : Continuous scale := by
      have hb : Continuous (fun y : D184X2 => ‖d184embed y‖ ^ 2) :=
        d184embed.continuous_of_finiteDimensional.norm.pow 2
      change Continuous (fun y : D184X2 => (2 : ℝ) / (1 + ‖d184embed y‖ ^ 2))
      exact continuous_const.div (continuous_const.add hb) (fun _ => by positivity)
    have hScale' : ContinuousOn (fun r : D184Axis => (scale (x r) ^ 2)⁻¹) U :=
      ((hScale.comp_continuousOn hx).pow 2).inv₀
        (fun r _ => pow_ne_zero _ (S4StereographicMetric.conformalFactor_positive (d184embed (x r))).ne')
    have hNum : ContinuousOn
        (fun r : D184Axis => Matrix.trace (d184Read E P a r * Ω (x r))) U :=
      d184_trace_cont.comp_continuousOn (d184_matrixMul_on hReadP (hΩ.comp hx hxW))
    have hFun : ContinuousOn line U := by
      refine (hScale'.smul hNum).congr fun r hr => ?_
      have hqr := hReadQ r hr
      have hy : q (x r) ∈ e.baseSet := hxW hr
      obtain ⟨hAxis,_hCurv,b',hOrient,hOrtho,hN₂,hN₃,_hC0,_hC1,hTrace⟩ :=
        hDisks.2.2 (x r) hy
      let r₀ : D184Axis := ⟨q (x r), hAxis⟩
      have hB' := hB₀ r₀ b' ⟨hOrient,hOrtho,hN₂,hN₃⟩
      have hh₀ : Matrix.trace (d184Read E P a r₀ * Ω (x r)) = scale (x r) ^ 2 • line r₀ := by
        let F := S4NativeGaugeCurvatureBivector.fundamentalGaugeCurvatureOnBivectors
          E A hA hC a (q (x r)) hy
        have ht : Matrix.trace (d184Read E P a r₀ * Ω (x r)) =
            scale (x r) ^ 2 • Matrix.trace (d184Read E P a r₀ *
              F (exteriorPower.ιMulti ℝ 2 ![b' 0,b' 1])) := hTrace (d184Read E P a r₀)
        have hl : line r₀ = Matrix.trace (d184Read E P a r₀ * F (B₀ r₀)) := hLine a r₀ hy
        exact ht.trans ((congrArg (fun v => scale (x r) ^ 2 •
          Matrix.trace (d184Read E P a r₀ * F v)) hB'.symm).trans
          (congrArg (fun z : ℂ => scale (x r) ^ 2 • z) hl.symm))
      have hr₀ : r₀ = r := Subtype.ext hqr
      have hh : Matrix.trace (d184Read E P a r * Ω (x r)) = scale (x r) ^ 2 • line r := by
        simpa only [hr₀] using hh₀
      change line r = (scale (x r) ^ 2)⁻¹ • Matrix.trace (d184Read E P a r * Ω (x r))
      rw [hh,smul_smul,inv_mul_cancel₀
        (pow_ne_zero _ (S4StereographicMetric.conformalFactor_positive (d184embed (x r))).ne'),one_smul]
    exact hFun.continuousAt (hU.mem_nhds hpU)
  · intro line' hl
    funext p
    have hp : (p : D184S) ∈ (S4LocalTwistedCharts.fundamentalChart E (p : D184S)).baseSet :=
      FiberBundle.mem_baseSet_trivializationAt D184F E.Fiber (p : D184S)
    exact (hl.1 (p : D184S) p hp).trans (hLine (p : D184S) p hp).symm

theorem the_original_axis_supplies_its_same_adapted_bivector_and_continuous_trace_to_sphere_charge :
    ExpectedActualType8.{u} := by
  dsimp only [ExpectedActualType8]
  intro E A hA hC ν ell hPos hLt lift hEigen hAdapted hLift hCov
  obtain ⟨B,hB,_⟩ := the_same_oriented_unit_axis_bivector_is_independent_of_the_adapted_frame.{u}
    E A hA hC ν ell hPos hLt lift hEigen hAdapted hLift hCov
  obtain ⟨line,⟨hTrace,hCont⟩,_⟩ := the_same_first_line_read_is_the_unique_continuous_intrinsic_curvature.{u}
    E A hA hC ν ell hPos hLt lift hEigen hAdapted hLift hCov B hB
  exact ⟨B,line,hB,hTrace,hCont⟩

theorem the_original_axis_supplies_its_same_curvature_and_actual_signed_winding_package :
    ExpectedActualType9.{u} := by
  dsimp only [ExpectedActualType9]
  intro E A hA hC ν ell hPos hLt lift hEigen hAdapted hLift hCov
  obtain ⟨B,line,hB,hTrace,hCont⟩ :=
    the_original_axis_supplies_its_same_adapted_bivector_and_continuous_trace_to_sphere_charge.{u}
      E A hA hC ν ell hPos hLt lift hEigen hAdapted hLift hCov
  refine ⟨B,line,hB,hTrace,hCont,?_⟩
  exact OriginalIntrinsicLineCurvatureGivesTheActualSignedWindingMass.the_original_intrinsic_line_curvature_gives_the_actual_signed_winding_mass.{u}
    E A hA hC ν ell hPos hLt lift hEigen hAdapted hLift hCov B line hB hTrace hCont


end KnotHolonomy.ProofExecution20261113.OriginalOrderedAxisConnectionHasItsSameIntrinsicCurvatureWinding
