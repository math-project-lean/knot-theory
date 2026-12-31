import KnotHolonomy.ProofExecution20261113.SameNativeCyclicDiagonalSuppliesItsActualAxisAndIdentityCertificates
import KnotHolonomy.ProofExecution20261113.OriginalSphereChargeAndItsSameKernelExcludeSubthresholdEnergy

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 17000000
set_option linter.ambiguousOpen false
set_option linter.style.haveILetI false

attribute [local instance]
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeH4InnerProductSpace
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafePlusNormedSpaceReal
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeMinusNormedSpaceReal
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafePlusIsScalarTowerRealComplex
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeMinusIsScalarTowerRealComplex
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafePlusSMulCommClassComplexReal
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeMinusSMulCommClassComplexReal

namespace KnotHolonomy.ProofExecution20261113.OriginalNativeSphereUsesItsSameActualHeatInTheOriginalCharge

universe u v

open Set
open Bundle
open Manifold
open scoped Interval Pointwise Matrix Matrix.Norms.Elementwise ComplexConjugate
open Module
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.S4StereographicMetric
open KnotHolonomy.ProofExecution20261113.S4LocalTwistedCharts
open KnotHolonomy.ProofExecution20261113.S4TwistedTensorPrebundleFactory
open Function
open MeasureTheory
open Filter
open KnotHolonomy.ProofExecution20261113.S4NativeRoundL2Quotient
open KnotHolonomy.ProofExecution20261113.S4NativeMeasuredJetQuotient
open _root_.KnotHolonomy.ProofExecution20261113.S4NativeSpinBundles (NativePlus NativeMinus)
open scoped BigOperators
open scoped Manifold
open scoped ContDiff
open scoped TensorProduct
open scoped InnerProductSpace
open scoped MeasureTheory
open scoped ENNReal
open scoped Topology
open scoped Bundle
open scoped KnotHolonomy.ProofExecution20261113.S4RoundVolume
open scoped NNReal

set_option linter.unusedVariables false in
def ExpectedWholeB2526 : Prop :=
  ∀ (E : ASDSectors.NativeSU2Bundle.{u} S4)
    (A : CovariantDerivative (𝓡 4) ASDSectors.SU2Model E.Fiber),
  letI := (plusRealPrebundle E).totalSpaceTopology;
  letI := (minusRealPrebundle E).totalSpaceTopology;
  letI := (plusRealPrebundle E).toFiberBundle;
  letI := (minusRealPrebundle E).toFiberBundle;
  letI := (plusRealPrebundle E).toVectorBundle;
  letI := (minusRealPrebundle E).toVectorBundle;
  letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E;
  letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E;
  ∀ (hA : CovariantDerivative.ContMDiffCovariantDerivative A ∞)
    (hC : ∀ (f : S4 → ℂ) (t : (q : S4) → E.Fiber q),
    ContMDiff (𝓡 4) 𝓘(ℝ, ℂ) ∞ f →
    ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
      (fun q => Bundle.TotalSpace.mk' ASDSectors.SU2Model q (t q)) →
    ∀ (q : S4) (v : TangentSpace (𝓡 4) q),
      A (fun q => f q • t q) q v = f q • A t q v + (mvfderiv (𝓡 4) f q v) • t q),
  ∀ (hMetric : ∀ (s t : (q : S4) → E.Fiber q),
    ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
      (fun q => Bundle.TotalSpace.mk' ASDSectors.SU2Model q (s q)) →
    ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
      (fun q => Bundle.TotalSpace.mk' ASDSectors.SU2Model q (t q)) →
    ∀ (q : S4) (v : TangentSpace (𝓡 4) q),
      mvfderiv (𝓡 4) (fun x : S4 => inner ℂ (s x) (t x)) q v =
        inner ℂ (A s q v) (t q) + inner ℂ (s q) (A t q v)),
  (∀ (a p : S4) (hp : p ∈ (S4LocalTwistedCharts.fundamentalChart E a).baseSet),
    S4PositiveDiracSquareRoundASD.nativeRoundGaugeSelfDualAt E A hA hC a p hp = 0) →
  ∀ (order : ℕ), 0 < order →
  let θ : ℝ := 2 * Real.pi / (order : ℝ);
  let Rotate := RoundS4CyclicGeometry.sphereRotate θ;
  let RotateInv := RoundS4CyclicGeometry.sphereRotate (-θ);
  let SmoothFund := fun t : (p : S4) → E.Fiber p =>
    ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
      (fun p : S4 => Bundle.TotalSpace.mk' ASDSectors.SU2Model p (t p));
  ∀ (d : (p : S4) → E.Fiber p ≃ₗᵢ[ℂ] E.Fiber (Rotate p))
    (liftPlus : (p : S4) → TwistedPlus E p ≃ₗᵢ[ℂ] TwistedPlus E (Rotate p))
    (liftMinus : (p : S4) → TwistedMinus E p ≃ₗᵢ[ℂ] TwistedMinus E (Rotate p)),
    let F0 := ASDSectors.SU2Model;
    let TPᵣ := fun z : Bundle.TotalSpace TensorModel (TwistedPlus E) =>
      Bundle.TotalSpace.mk' TensorModel (Rotate z.proj) (liftPlus z.proj z.snd);
    let TMᵣ := fun z : Bundle.TotalSpace TensorModel (TwistedMinus E) =>
      Bundle.TotalSpace.mk' TensorModel (Rotate z.proj) (liftMinus z.proj z.snd);
    ∀ (hTotal : ContMDiff ((𝓡 4).prod 𝓘(ℝ,F0)) ((𝓡 4).prod 𝓘(ℝ,F0)) ∞
      (fun z : Bundle.TotalSpace F0 E.Fiber => Bundle.TotalSpace.mk' F0 (Rotate z.proj) (d z.proj z.snd)))
      (hCovariance : ∀ s : (p : S4) → E.Fiber p, SmoothFund s →
      ∃ t : (p : S4) → E.Fiber p, SmoothFund t ∧
        (∀ p, t (Rotate p) = d p (s p)) ∧
        ∀ (p : S4) (v : TangentSpace (𝓡 4) p),
          A t (Rotate p) (mfderiv (𝓡 4) (𝓡 4) Rotate p v) = d p (A s p v)),
    (∀ (p : S4) (z : NativePlus p) (x : E.Fiber p),
      liftPlus p (z ⊗ₜ[ℂ] x) = S4NativeSpinLift.liftPlus θ p z ⊗ₜ[ℂ] d p x) →
    (∀ (p : S4) (z : NativeMinus p) (x : E.Fiber p),
      liftMinus p (z ⊗ₜ[ℂ] x) = S4NativeSpinLift.liftMinus θ p z ⊗ₜ[ℂ] d p x) →
    (∀ z, TPᵣ^[order] z = Bundle.TotalSpace.mk' TensorModel z.proj (-z.snd)) →
    (∀ z, TMᵣ^[order] z = Bundle.TotalSpace.mk' TensorModel z.proj (-z.snd)) →
    TPᵣ^[2 * order] = id → TMᵣ^[2 * order] = id →
  ∀ (ell : ℕ) (hEll : 0 < 2 * ell) (hEllOrder : 2 * ell < order),
        let AxisGeom := ↥RoundS4CyclicGeometry.axis;
        let fixedDeck : (p : AxisGeom) → E.Fiber (p : S4) ≃ₗᵢ[ℂ] E.Fiber (p : S4) :=
          fun p => Eq.mp
            (congrArg (fun y : S4 => E.Fiber (p : S4) ≃ₗᵢ[ℂ] E.Fiber y)
              (RoundS4CyclicGeometry.axis_fixed θ (p : S4) p.property))
            (d (p : S4));
        let eigFirst := Complex.exp (-Complex.I * (ell : ℂ) * (θ : ℂ));
        let eigOther := Complex.exp (Complex.I * (ell : ℂ) * (θ : ℂ));
        ∀ (hEigen : ∀ p : AxisGeom, ∃ e : Basis (Fin 2) ℂ (E.Fiber (p : S4)),
          fixedDeck p (e 0) = eigFirst • e 0 ∧ fixedDeck p (e 1) = eigOther • e 1),
        (∀ a : S4,
          let chart := S4LocalTwistedCharts.fundamentalChart E a;
          ∀ p ∈ chart.baseSet, ∀ v w : ASDSectors.SU2Model,
            E.determinant p ![chart.symmL ℂ p v, chart.symmL ℂ p w] =
              v 0 * w 1 - v 1 * w 0) →
        ∀ (hDetLeibniz : ∀ (σ τ : (p : S4) → E.Fiber p),
          ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
            (fun p => Bundle.TotalSpace.mk' ASDSectors.SU2Model p (σ p)) →
          ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
            (fun p => Bundle.TotalSpace.mk' ASDSectors.SU2Model p (τ p)) →
          ∀ (p : S4) (v : TangentSpace (𝓡 4) p),
            mvfderiv (𝓡 4) (fun x => E.determinant x ![σ x, τ x]) p v =
              E.determinant p ![A σ p v, τ p] + E.determinant p ![σ p, A τ p v]),
  (∀ p : S4, Nonempty (E4 ≃ₗᵢ[ℝ] (ℝ ∙ (p : E5))ᗮ)) →
  let S := S4;
  let Vec := fun p : S => TangentSpace (𝓡 4) p;
  let Sect := (p : S) → E.Fiber p;
  let Adapted := fun (p : AxisGeom) (b : Basis (Fin 4) ℝ (Vec (p : S))) =>
    b.orientation = S4OutwardNativeOrientation.nativeOutwardOrientation (p : S) ∧
    (∀ i j, S4StereographicMetric.roundInner (p : S) (b i) (b j) = if i = j then 1 else 0) ∧
    S4OutwardNativeOrientation.ambientColumn (p : S) (b 2) = (EuclideanSpace.single 3 (1 : ℝ) : E5) ∧
    S4OutwardNativeOrientation.ambientColumn (p : S) (b 3) = (EuclideanSpace.single 4 (1 : ℝ) : E5);
  let Sector := fun (j : Fin order) =>
    RoundS4CyclicGeometry.sphereRotate ((j.val : ℝ) * θ);
  let one : Fin order := ⟨1, by omega⟩;
  let next := fun (j : Fin order) =>
    (⟨(j.val + 1) % order, Nat.mod_lt _ (by omega)⟩ : Fin order);
  ∀ (hLiftDet : ∀ (p : S) (x y : E.Fiber p),
      E.determinant (Rotate p) ![d p x, d p y] = E.determinant p ![x,y])
    (hAdapted : ∀ p : AxisGeom, ∃ b : Basis (Fin 4) ℝ (Vec (p : S)), Adapted p b)
    (L : (j : Fin order) → (p : S) → E.Fiber p ≃ₗᵢ[ℂ] E.Fiber (Sector j p))
    (hLDet : ∀ j p (x y : E.Fiber p),
      E.determinant (Sector j p) ![L j p x, L j p y] = E.determinant p ![x,y])
    (hLSmooth : ∀ j (sigmaNative : Sect), SmoothFund sigmaNative →
      ∃ σj : Sect, SmoothFund σj ∧ ∀ p, σj (Sector j p) = L j p (sigmaNative p))
    (hLOne : ∀ p (x : E.Fiber p), HEq (L one p x) (d p x))
    (hLStep : ∀ j p (x : E.Fiber p), HEq (L one (Sector j p) (L j p x)) (L (next j) p x)),
  let proj : (p : AxisGeom) → E.Fiber (p : S) →ₗ[ℂ] E.Fiber (p : S) :=
    fun p => (eigFirst - eigOther)⁻¹ • (fixedDeck p).toLinearEquiv.toLinearMap -
      ((eigFirst - eigOther)⁻¹ * eigOther) • (LinearMap.id : E.Fiber (p : S) →ₗ[ℂ] E.Fiber (p : S));
  let readProj := fun (a : S) (p : AxisGeom) =>
    let chart := S4LocalTwistedCharts.fundamentalChart E a;
    LinearMap.toMatrixAlgEquiv (EuclideanSpace.basisFun (Fin 2) ℂ).toBasis
      ((chart.continuousLinearMapAt ℂ (p : S)).toLinearMap.comp
        ((proj p).comp (chart.symmL ℂ (p : S)).toLinearMap));
  let upCurv := fun (a p : S) (hp : p ∈ (S4LocalTwistedCharts.fundamentalChart E a).baseSet)
      (x y : Vec p) =>
    S4NativeGaugeCurvatureBivector.fundamentalGaugeCurvatureOnBivectors E A hA hC a p hp
      (exteriorPower.ιMulti ℝ 2 ![x,y]);
  let E2 := EuclideanSpace ℝ (Fin 2);
  let emb := fun y : E2 => (!₂[y 0,y 1,0,0] : E4);
  letI : MeasurableSpace S := S4RoundVolume.borelMeasurableSpace;
  letI : BorelSpace S := S4RoundVolume.borelSpace;
  let heatMeasure := S4RoundVolume.roundVolume;
  let n := 2 * order;
  let SP := Quotient (roundL2SectionSetoid (TwistedPlus E));
  let SM := Quotient (roundL2SectionSetoid (TwistedMinus E));
  ∃ (gSP : NormedAddCommGroup SP) (gSM : NormedAddCommGroup SM),
    letI : NormedAddCommGroup SP := gSP;
    letI : NormedAddCommGroup SM := gSM;
    letI : TopologicalSpace SP := gSP.toMetricSpace.toUniformSpace.toTopologicalSpace;
    letI : TopologicalSpace SM := gSM.toMetricSpace.toUniformSpace.toTopologicalSpace;
    ∃ (iSP : InnerProductSpace ℂ SP) (iSM : InnerProductSpace ℂ SM),
      letI : InnerProductSpace ℂ SP := iSP;
      letI : InnerProductSpace ℂ SM := iSM;
      let H := WithLp 2 (SP × SM);
      ∃ (D : H →ₗ.[ℂ] H) (Γ U : H ≃ₗᵢ[ℂ] H) (HT : ℝ≥0 → H →L[ℂ] H)
        (Vminus : Submodule ℂ H) (finiteMinus : FiniteDimensional ℂ Vminus),
        let VK := ↥Vminus;
        letI : AddCommGroup VK := inferInstance;
        letI : Module ℂ VK := inferInstance;
        letI : FiniteDimensional ℂ VK := finiteMinus;
        ∃ (axisBivector : (p : AxisGeom) → ⋀[ℝ]^2 (Vec (p : S))) (lineCurvature : AxisGeom → ℂ)
          (hBiv : ∀ (p : AxisGeom) (b : Basis (Fin 4) ℝ (Vec (p : S))), Adapted p b →
            axisBivector p = exteriorPower.ιMulti ℝ 2 ![b 0,b 1])
          (hCurv : ∀ (a : S) (p : AxisGeom) (hp : (p : S) ∈ (S4LocalTwistedCharts.fundamentalChart E a).baseSet),
            let c := S4NativeGaugeCurvatureBivector.fundamentalGaugeCurvatureOnBivectors
              E A hA hC a (p : S) hp (axisBivector p)
            lineCurvature p = Matrix.trace (readProj a p * c))
          (hContinuous : Continuous lineCurvature)
          (wedgeForm : (p : S) → AlternatingMap ℝ (Vec p) ℂ (Fin 4)) (density : S → ℂ)
          (hWedge : ∀ (a p : S) (hp : p ∈ (S4LocalTwistedCharts.fundamentalChart E a).baseSet)
              (x : Fin 4 → Vec p),
            wedgeForm p x = (2 : ℂ) * Matrix.trace
              (upCurv a p hp (x 0) (x 1) * upCurv a p hp (x 2) (x 3) -
                upCurv a p hp (x 0) (x 2) * upCurv a p hp (x 1) (x 3) +
                upCurv a p hp (x 0) (x 3) * upCurv a p hp (x 1) (x 2)))
          (hVolume : ∀ (p : S) (x : Fin 4 → Vec p),
            wedgeForm p x = (S4OutwardRoundVolume.outwardRoundVolume p x : ℂ) * density p)
          (ρ : Representation ℂ (Multiplicative (ZMod n)) VK)
          (axChart : E2 → AxisGeom)
          (hAxValue : ∀ x : E2, (axChart x : S) = S4StereographicMetric.sphereMap false (emb x))
          (hAxMeasurable : Measurable axChart),
          let heatArea := Measure.map axChart ((volume : Measure E2).withDensity
            (fun x => ENNReal.ofReal ((S4StereographicMetric.conformalFactor (emb x))^2)));
          let heatLineMass := (Complex.I / (2 * (Real.pi : ℂ))) *
            (∫ p : AxisGeom, lineCurvature p ∂heatArea);
          ∃ (hFinrank : (Module.finrank ℂ VK : ℂ) =
                (∫ p : S, density p ∂heatMeasure) / (8 * (Real.pi : ℂ)^2))
            (hGenerator : ρ (Multiplicative.ofAdd (order : ZMod n)) = -(LinearMap.id : VK →ₗ[ℂ] VK))
            (hHeatTrace : ∀ r : ℕ, 0 < r → r < order →
              let θr := 2 * Real.pi * (r : ℝ) / (order : ℝ)
              LinearMap.trace ℂ VK (ρ (Multiplicative.ofAdd (r : ZMod n))) =
                heatLineMass * ((Real.sin ((ell : ℝ) * θr) : ℂ) / (Real.sin (θr / 2) : ℂ))),
            (∀ x : H, x ∈ Vminus ↔ (x,0) ∈ D.graph ∧ Γ x = -x) ∧
            (∀ x : H, WithLp.ofLp (Γ x) = ((WithLp.ofLp x).1, -(WithLp.ofLp x).2)) ∧
            (∀ (r : ℕ) (x : Vminus),
              (ρ (Multiplicative.ofAdd (r : ZMod n)) x : H) = ((fun z : H => U z)^[r]) (x : H)) ∧
            (∀ (J : Type v) (f : HilbertBasis J ℂ H) (r : ℕ) (t : ℝ≥0), 0 < t →
              Summable (fun k : J => ‖inner ℂ (f k) (Γ (((fun z : H => U z)^[r]) (HT t (f k))))‖) ∧
              (∑' k : J, inner ℂ (f k) (Γ (((fun z : H => U z)^[r]) (HT t (f k))))) =
                -LinearMap.trace ℂ VK (ρ (Multiplicative.ofAdd (r : ZMod n)))) ∧
            type_of% (@OriginalSphereChargeAndItsSameKernelExcludeSubthresholdEnergy.the_original_sphere_charge_and_its_same_kernel_exclude_subthreshold_energy.{u,u}
              E A hA hC hMetric hDetLeibniz order ell hEll hEllOrder d hLiftDet hCovariance hEigen
              hAdapted hTotal axisBivector lineCurvature hBiv hCurv hContinuous wedgeForm density
              hWedge hVolume VK inferInstance inferInstance finiteMinus ρ axChart
              hAxValue hAxMeasurable hFinrank hGenerator hHeatTrace L hLDet hLSmooth hLOne hLStep)

private def liftNativeHilbertBasis
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {I : Type} (b : HilbertBasis I ℂ H) : HilbertBasis (ULift.{v} I) ℂ H := by
  let index : ULift.{v} I ≃ I := Equiv.ulift
  have hRange : Set.range (fun j : ULift.{v} I => b (index j)) = Set.range (fun j : I => b j) := by
    ext x
    constructor
    · rintro ⟨j, rfl⟩
      exact ⟨index j, rfl⟩
    · rintro ⟨j, rfl⟩
      exact ⟨index.symm j, congrArg (fun i : I => b i) (index.apply_symm_apply j)⟩
  have hDense : ⊤ ≤
      (Submodule.span ℂ (Set.range (fun j : ULift.{v} I => b (index j)))).topologicalClosure := by
    rw [hRange, b.dense_span]
  exact HilbertBasis.mk (b.orthonormal.comp index index.injective) hDense

theorem the_same_native_sphere_uses_its_actual_heat_in_the_original_charge :
    ExpectedWholeB2526.{u,v} := by
  delta ExpectedWholeB2526
  intro E A
  letI := (plusRealPrebundle E).totalSpaceTopology
  letI := (minusRealPrebundle E).totalSpaceTopology
  letI := (plusRealPrebundle E).toFiberBundle
  letI := (minusRealPrebundle E).toFiberBundle
  letI := (plusRealPrebundle E).toVectorBundle
  letI := (minusRealPrebundle E).toVectorBundle
  letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
  letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
  intro hA hC hMetric hASD order hOrder θ Rotate RotateInv SmoothFund d liftPlus liftMinus
    F₀ TPᵣ TMᵣ hTotal hCovariance hPurePlus hPureMinus hHalfPlus hHalfMinus hFullPlus hFullMinus
    ell hEll hEllOrder Axis fixedDeck eigFirst eigOther hEigen hDet hDetLeibniz hTangent
    S Vec Sect Adapted Sector one next hLiftDet hAdapted L hLDet hLSmooth hLOne hLStep
    proj readProj upCurv E2 emb
  letI : MeasurableSpace S := S4RoundVolume.borelMeasurableSpace
  letI : BorelSpace S := S4RoundVolume.borelSpace
  intro μ n SP SM
  suffices hActual :
    ∃ (gSP : NormedAddCommGroup SP) (gSM : NormedAddCommGroup SM),
      letI : NormedAddCommGroup SP := gSP;
      letI : NormedAddCommGroup SM := gSM;
      letI : TopologicalSpace SP := gSP.toMetricSpace.toUniformSpace.toTopologicalSpace;
      letI : TopologicalSpace SM := gSM.toMetricSpace.toUniformSpace.toTopologicalSpace;
      ∃ (iSP : InnerProductSpace ℂ SP) (iSM : InnerProductSpace ℂ SM),
        letI : InnerProductSpace ℂ SP := iSP;
        letI : InnerProductSpace ℂ SM := iSM;
        let H := WithLp 2 (SP × SM);
        ∃ (D : H →ₗ.[ℂ] H) (Γ U : H ≃ₗᵢ[ℂ] H) (HT : ℝ≥0 → H →L[ℂ] H)
          (Vminus : Submodule ℂ H) (finiteMinus : FiniteDimensional ℂ Vminus),
          let VK := ↥Vminus;
          letI : AddCommGroup VK := inferInstance;
          letI : Module ℂ VK := inferInstance;
          letI : FiniteDimensional ℂ VK := finiteMinus;
          ∃ (axisBivector : (p : Axis) → ⋀[ℝ]^2 (Vec (p : S))) (lineCurvature : Axis → ℂ)
            (hBiv : ∀ (p : Axis) (b : Basis (Fin 4) ℝ (Vec (p : S))), Adapted p b →
              axisBivector p = exteriorPower.ιMulti ℝ 2 ![b 0,b 1])
            (hCurv : ∀ (a : S) (p : Axis) (hp : (p : S) ∈ (S4LocalTwistedCharts.fundamentalChart E a).baseSet),
              let c := S4NativeGaugeCurvatureBivector.fundamentalGaugeCurvatureOnBivectors
                E A hA hC a (p : S) hp (axisBivector p)
              lineCurvature p = Matrix.trace (readProj a p * c))
            (hContinuous : Continuous lineCurvature)
            (wedgeForm : (p : S) → AlternatingMap ℝ (Vec p) ℂ (Fin 4)) (density : S → ℂ)
            (hWedge : ∀ (a p : S) (hp : p ∈ (S4LocalTwistedCharts.fundamentalChart E a).baseSet)
                (x : Fin 4 → Vec p),
              wedgeForm p x = (2 : ℂ) * Matrix.trace
                (upCurv a p hp (x 0) (x 1) * upCurv a p hp (x 2) (x 3) -
                  upCurv a p hp (x 0) (x 2) * upCurv a p hp (x 1) (x 3) +
                  upCurv a p hp (x 0) (x 3) * upCurv a p hp (x 1) (x 2)))
            (hVolume : ∀ (p : S) (x : Fin 4 → Vec p),
              wedgeForm p x = (S4OutwardRoundVolume.outwardRoundVolume p x : ℂ) * density p)
            (ρ : Representation ℂ (Multiplicative (ZMod n)) VK)
            (axChart : E2 → Axis)
            (hAxValue : ∀ x : E2, (axChart x : S) = S4StereographicMetric.sphereMap false (emb x))
            (hAxMeasurable : Measurable axChart),
            let heatArea := Measure.map axChart ((volume : Measure E2).withDensity
              (fun x => ENNReal.ofReal ((S4StereographicMetric.conformalFactor (emb x))^2)));
            let heatLineMass := (Complex.I / (2 * (Real.pi : ℂ))) *
              (∫ p : Axis, lineCurvature p ∂heatArea);
            ∃ (hFinrank : (Module.finrank ℂ VK : ℂ) =
                  (∫ p : S, density p ∂μ) / (8 * (Real.pi : ℂ)^2))
              (hGenerator : ρ (Multiplicative.ofAdd (order : ZMod n)) = -(LinearMap.id : VK →ₗ[ℂ] VK))
              (hHeatTrace : ∀ r : ℕ, 0 < r → r < order →
                let θr := 2 * Real.pi * (r : ℝ) / (order : ℝ)
                LinearMap.trace ℂ VK (ρ (Multiplicative.ofAdd (r : ZMod n))) =
                  heatLineMass * ((Real.sin ((ell : ℝ) * θr) : ℂ) / (Real.sin (θr / 2) : ℂ))),
              (∀ x : H, x ∈ Vminus ↔ (x,0) ∈ D.graph ∧ Γ x = -x) ∧
              (∀ x : H, WithLp.ofLp (Γ x) = ((WithLp.ofLp x).1, -(WithLp.ofLp x).2)) ∧
              (∀ (r : ℕ) (x : Vminus),
                (ρ (Multiplicative.ofAdd (r : ZMod n)) x : H) = ((fun z : H => U z)^[r]) (x : H)) ∧
              (∀ (J : Type v) (f : HilbertBasis J ℂ H) (r : ℕ) (t : ℝ≥0), 0 < t →
                Summable (fun k : J => ‖inner ℂ (f k) (Γ (((fun z : H => U z)^[r]) (HT t (f k))))‖) ∧
                (∑' k : J, inner ℂ (f k) (Γ (((fun z : H => U z)^[r]) (HT t (f k))))) =
                  -LinearMap.trace ℂ VK (ρ (Multiplicative.ofAdd (r : ZMod n))))
  by
    obtain ⟨gSP, gSM, iSP, iSM, D, Γ, U, HT, Vminus, finiteMinus, axisBivector,
      lineCurvature, hBiv, hCurv, hContinuous, wedgeForm, density, hWedge, hVolume, ρ, axChart,
      hAxValue, hAxMeasurable, hFinrank, hGenerator, hHeatTrace, hMinus, hΓBlock, hRho,
      hGradedHeat⟩ := hActual
    letI : NormedAddCommGroup SP := gSP
    letI : NormedAddCommGroup SM := gSM
    letI : TopologicalSpace SP := gSP.toMetricSpace.toUniformSpace.toTopologicalSpace
    letI : TopologicalSpace SM := gSM.toMetricSpace.toUniformSpace.toTopologicalSpace
    letI : InnerProductSpace ℂ SP := iSP
    letI : InnerProductSpace ℂ SM := iSM
    letI : FiniteDimensional ℂ Vminus := finiteMinus
    have hCharge :=
      @OriginalSphereChargeAndItsSameKernelExcludeSubthresholdEnergy.the_original_sphere_charge_and_its_same_kernel_exclude_subthreshold_energy.{u,u}
        E A hA hC hMetric hDetLeibniz order ell hEll hEllOrder d hLiftDet hCovariance hEigen
        hAdapted hTotal axisBivector lineCurvature hBiv hCurv hContinuous wedgeForm density
        hWedge hVolume Vminus inferInstance inferInstance finiteMinus ρ axChart
        hAxValue hAxMeasurable hFinrank hGenerator hHeatTrace L hLDet hLSmooth hLOne hLStep
    exact ⟨gSP, gSM, iSP, iSM, D, Γ, U, HT, Vminus, finiteMinus, axisBivector, lineCurvature,
      hBiv, hCurv, hContinuous, wedgeForm, density, hWedge, hVolume, ρ, axChart, hAxValue,
      hAxMeasurable, hFinrank, hGenerator, hHeatTrace, hMinus, hΓBlock, hRho, hGradedHeat, hCharge⟩
  have hPacket :=
    @SameNativeCyclicDiagonalSuppliesItsActualAxisAndIdentityCertificates.the_same_native_cyclic_diagonal_supplies_its_actual_axis_and_identity_certificates.{u,v}
      E A hA hC hMetric hASD order hOrder d liftPlus liftMinus hTotal hCovariance
      hPurePlus hPureMinus hHalfPlus hHalfMinus hFullPlus hFullMinus
      ell hEll hEllOrder hEigen hDet hDetLeibniz hTangent
  obtain ⟨nC, gSP, gSM, gJP, gJM, iSP, iSM, iJP, iJM, hMeasured⟩ := hPacket
  letI : NormedAddCommGroup SP := gSP
  letI : NormedAddCommGroup SM := gSM
  letI : TopologicalSpace SP := gSP.toMetricSpace.toUniformSpace.toTopologicalSpace
  letI : TopologicalSpace SM := gSM.toMetricSpace.toUniformSpace.toTopologicalSpace
  letI : InnerProductSpace ℂ SP := iSP
  letI : InnerProductSpace ℂ SM := iSM
  have hMeasuredCoordinates := hMeasured.2.2.2.2
  obtain ⟨IP₀, IM₀, encP₀, encM₀, evP, evM, hMeasurements⟩ := hMeasuredCoordinates
  have hJetContraction := hMeasurements.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  obtain ⟨CP, CM, hContraction⟩ := hJetContraction
  have hPartialOperators := hContraction.2.2.2.2
  obtain ⟨FP, FM, TP, TM, hOperators⟩ := hPartialOperators
  have hGraphInclusion := hOperators.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  obtain ⟨iP, iM, hInclusion⟩ := hGraphInclusion
  have hHilbertCompletion := hInclusion.2.2.2.2.2.2.2.2.2.2
  obtain ⟨completeP, completeM, hAdjointFredholm⟩ := hHilbertCompletion
  letI : CompleteSpace SP := completeP
  letI : CompleteSpace SM := completeM
  have hBlockOperator := hAdjointFredholm.2.2.2
  obtain ⟨D, i, AF, hBlock⟩ := hBlockOperator
  have hGraphEquiv := hBlock.2.2.2.2.2.2.2.2.2
  obtain ⟨e, hGraphAndResolvents⟩ := hGraphEquiv
  have hShiftedResolvents := hGraphAndResolvents.2.2.2.2
  obtain ⟨SPlus, SMinus, RPlus, RMinus, hSpectral⟩ := hShiftedResolvents
  have hEigenbasis := hSpectral.2.2.2.2.2.2.2.2.2.2.2.2.2
  obtain ⟨b, ev, hCount⟩ := hEigenbasis
  have hCountingData := hCount.2
  obtain ⟨nAtlas, C₀, Ccount, approx, hCount⟩ := hCountingData
  have hHeatOperators := hCount.2.2.2.2.2.2.2.2.2
  obtain ⟨D₂, HT, hHeat⟩ := hHeatOperators
  have hProjectionTrace := hHeat.2.2.2.2.2.2.2.2.2.2.2.2.2
  obtain ⟨Pker, hTrace⟩ := hProjectionTrace
  have hGrading := hTrace.2.2.2.2
  obtain ⟨Γ, hΓBlock, _, _, _, _, hPaired⟩ := hGrading
  obtain ⟨Vplus, Vminus, finitePlus, finiteMinus, hPaired⟩ := hPaired
  letI : FiniteDimensional ℂ Vminus := finiteMinus
  have hMinus := hPaired.2.1
  have hAmbientCoordinates := hPaired.2.2.2.2.2.2.2.2
  obtain ⟨nCoord, IP, IM, JPc, JMc, PP, PM, hContinuousPP, hBoundPP, hContinuousPM,
    hBoundPM, eP, eM, LP, LM, Xi, J, P, hGeometry⟩ := hAmbientCoordinates
  have hCyclicAction := hGeometry.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  obtain ⟨UP, UM, U, Tdeck, hAction⟩ := hCyclicAction
  have hKernelCharacter := hAction.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  obtain ⟨ρ, hRho, _, hHalf, _, hCharacterAndHeat⟩ := hKernelCharacter
  let lifted := liftNativeHilbertBasis.{u,v} b
  have hHeatGeometry := (hCharacterAndHeat _ lifted 0 1 zero_lt_one).2.2
  obtain ⟨σP, σM, Aeval, porder, hHeatGeometry⟩ := hHeatGeometry
  have hHeatGrading := hHeatGeometry.2.2.2.2.2.2.2.2.2.2.2.2
  obtain ⟨G, hGrade⟩ := hHeatGrading
  have hTwistPowers := hGrade.2.2.2.2
  obtain ⟨Tpow, hPowers⟩ := hTwistPowers
  have hCoefficientPackets := hPowers.2.2.2.2.2.2.2
  obtain ⟨hAxis, hDensity⟩ := hCoefficientPackets
  obtain ⟨axisBivector, lineCurvature, hBivector, hCurv, hContinuous,
    axChart, hAxValue, hAxMeasurable, _, _, hNonidentity⟩ := hAxis
  obtain ⟨wedgeForm, density, hWedge, hVolume, _, _, _, hFinrank, _⟩ := hDensity
  have hBiv (p : Axis) (b : Basis (Fin 4) ℝ (Vec (p : S))) (hb : Adapted p b) :
      axisBivector p = exteriorPower.ιMulti ℝ 2 ![b 0,b 1] :=
    hBivector p b hb.1 hb.2.1 hb.2.2.1 hb.2.2.2
  have hGenerator : ρ (Multiplicative.ofAdd (order : ZMod n)) =
      -(LinearMap.id : Vminus →ₗ[ℂ] Vminus) := by
    apply LinearMap.ext
    intro x
    simpa only [LinearMap.neg_apply, LinearMap.id_apply] using hHalf x
  have hHeatTrace := fun r hr hrOrder => (hNonidentity r hr hrOrder).2.2
  exact ⟨gSP, gSM, iSP, iSM, D, Γ, U, HT, Vminus, finiteMinus, axisBivector, lineCurvature,
    hBiv, hCurv, hContinuous, wedgeForm, density, hWedge, hVolume, ρ, axChart, hAxValue,
    hAxMeasurable, hFinrank, hGenerator, hHeatTrace, hMinus, hΓBlock, hRho,
    (fun I f r t ht => ⟨(hCharacterAndHeat I f r t ht).1, (hCharacterAndHeat I f r t ht).2.1⟩)⟩

end KnotHolonomy.ProofExecution20261113.OriginalNativeSphereUsesItsSameActualHeatInTheOriginalCharge
