import KnotHolonomy.ProofExecution20261113.S4SameNativeGeometricCyclicActionHasItsActualHeatCharacter
import KnotHolonomy.ProofExecution20261113.S4CyclicSpectralDiagonalHasItsActualIdentityAndDeckBranches

noncomputable section

set_option linter.ambiguousOpen false
set_option linter.style.haveILetI false
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedTactic false
set_option maxHeartbeats 4700000
set_option synthInstance.maxHeartbeats 250000
set_option maxRecDepth 8192

open scoped _root_.Topology

/-- Real scalar multiplication on the original complex block endomorphisms is
continuous by restriction of the complex scalar action. -/
local instance b2495ContinuousRealSMulComplexBlockEndomorphisms
    {X Y : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y]
    [InnerProductSpace ℂ X] [InnerProductSpace ℂ Y] :
    ContinuousSMul ℝ (WithLp 2 (X × Y) →L[ℂ] WithLp 2 (X × Y)) := by
  constructor
  change Continuous (fun z : ℝ × (WithLp 2 (X × Y) →L[ℂ] WithLp 2 (X × Y)) =>
    (z.1 : ℂ) • z.2)
  exact continuous_smul.comp ((Complex.continuous_ofReal.comp continuous_fst).prodMk continuous_snd)

attribute [local instance]
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeH4InnerProductSpace
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafePlusNormedSpaceReal
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeMinusNormedSpaceReal
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafePlusIsScalarTowerRealComplex
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeMinusIsScalarTowerRealComplex
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafePlusSMulCommClassComplexReal
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeMinusSMulCommClassComplexReal

namespace KnotHolonomy.ProofExecution20261113.S4SameNativeCyclicCharacterSuppliesItsActualSpectralDiagonal

universe u v w

open Set
open Bundle
open Manifold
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
open _root_.KnotHolonomy.ProofExecution20261113.S4RoundL2Projection (roundL2FieldOperator)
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
set_option linter.checkUnivs false in
private abbrev DiagonalAppliedTelescope :=
  ∀ (E : ASDSectors.NativeSU2Bundle.{u} S4) (order : ℕ),
    letI := (plusRealPrebundle E).totalSpaceTopology
    letI := (minusRealPrebundle E).totalSpaceTopology
    letI := (plusRealPrebundle E).toFiberBundle
    letI := (minusRealPrebundle E).toFiberBundle
    letI := (plusRealPrebundle E).toVectorBundle
    letI := (minusRealPrebundle E).toVectorBundle
    letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
    letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
    let θ : ℝ := 2 * Real.pi / (order : ℝ)
    let Rotate := RoundS4CyclicGeometry.sphereRotate θ
    let VP := TwistedPlus E
    let VM := TwistedMinus E
    let SP := Quotient (roundL2SectionSetoid VP)
    let SM := Quotient (roundL2SectionSetoid VM)
    ∀ (liftPlus : (p : S4) → VP p ≃ₗᵢ[ℂ] VP (Rotate p))
      (liftMinus : (p : S4) → VM p ≃ₗᵢ[ℂ] VM (Rotate p))
      (gSP : NormedAddCommGroup SP) (gSM : NormedAddCommGroup SM),
      letI : NormedAddCommGroup SP := gSP
      letI : NormedAddCommGroup SM := gSM
      letI : TopologicalSpace SP := gSP.toMetricSpace.toUniformSpace.toTopologicalSpace
      letI : TopologicalSpace SM := gSM.toMetricSpace.toUniformSpace.toTopologicalSpace
      ∀ (iSP : InnerProductSpace ℂ SP) (iSM : InnerProductSpace ℂ SM),
        letI : InnerProductSpace ℂ SP := iSP
        letI : InnerProductSpace ℂ SM := iSM
        let H := WithLp 2 (SP × SM)
        ∀ (D : H →ₗ.[ℂ] H) (core : Set (H × H)) (I : Type w)
          (b : HilbertBasis I ℂ H) (ev : I → ℝ) (HT : ℝ≥0 → H →L[ℂ] H)
          (Γ : H ≃ₗᵢ[ℂ] H) (Pker : H →L[ℂ] H), Prop

set_option linter.unusedVariables false in
set_option linter.checkUnivs false in
private def DiagonalAppliedPacket : DiagonalAppliedTelescope.{u,w} := fun E order =>
  letI := (plusRealPrebundle E).totalSpaceTopology
  letI := (minusRealPrebundle E).totalSpaceTopology
  letI := (plusRealPrebundle E).toFiberBundle
  letI := (minusRealPrebundle E).toFiberBundle
  letI := (plusRealPrebundle E).toVectorBundle
  letI := (minusRealPrebundle E).toVectorBundle
  letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
  letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
  fun liftPlus liftMinus gSP gSM =>
    let θ : ℝ := 2 * Real.pi / (order : ℝ)
    let Rotate := RoundS4CyclicGeometry.sphereRotate θ
    let RotateInv := RoundS4CyclicGeometry.sphereRotate (-θ)
    let VP := TwistedPlus E
    let VM := TwistedMinus E
    let SP := Quotient (roundL2SectionSetoid VP)
    let SM := Quotient (roundL2SectionSetoid VM)
    letI : NormedAddCommGroup SP := gSP
    letI : NormedAddCommGroup SM := gSM
    letI : TopologicalSpace SP := gSP.toMetricSpace.toUniformSpace.toTopologicalSpace
    letI : TopologicalSpace SM := gSM.toMetricSpace.toUniformSpace.toTopologicalSpace
    fun iSP iSM =>
      letI : InnerProductSpace ℂ SP := iSP
      letI : InnerProductSpace ℂ SM := iSM
      fun D core I b ev HT Γ Pker =>
        let H := WithLp 2 (SP × SM)
        let μ := S4RoundVolume.roundVolume
        let qsP := Quotient.mk (roundL2SectionSetoid VP)
        let qsM := Quotient.mk (roundL2SectionSetoid VM)
        show Prop from
(∃ (Vplus Vminus : Submodule ℂ H)
                (finitePlus : FiniteDimensional ℂ Vplus) (finiteMinus : FiniteDimensional ℂ Vminus),
                letI : FiniteDimensional ℂ Vplus := finitePlus
                letI : FiniteDimensional ℂ Vminus := finiteMinus
                (∀ x : H, x ∈ Vplus ↔ (x,0) ∈ D.graph ∧ Γ x = x) ∧
                (∀ x : H, x ∈ Vminus ↔ (x,0) ∈ D.graph ∧ Γ x = -x) ∧
                (∀ (x : H) (i : I), b.repr (Pker x) i = if ev i = 0 then b.repr x i else 0) ∧
                (∀ x : H, (Pker x,0) ∈ D.graph) ∧
                (∀ x : H, (x,0) ∈ D.graph → Pker x = x) ∧
                (∀ L : H →L[ℂ] H,
                  (∀ x y : H, (x,y) ∈ D.graph → (L x,L y) ∈ D.graph) →
                  (∀ x : H, L (Γ x) = Γ (L x)) →
                  ∃ (Lp : Vplus →ₗ[ℂ] Vplus) (Lm : Vminus →ₗ[ℂ] Vminus),
                    (∀ x : Vplus, (Lp x : H) = L (x : H)) ∧
                    (∀ x : Vminus, (Lm x : H) = L (x : H)) ∧
                    ∀ (J : Type v) (f : HilbertBasis J ℂ H),
                      (∀ t : ℝ≥0, 0 < t →
                        Summable (fun k : J => ‖inner ℂ (f k) (Γ (L (HT t (f k))))‖) ∧
                        (∑' k : J, inner ℂ (f k) (Γ (L (HT t (f k))))) =
                          LinearMap.trace ℂ Vplus Lp - LinearMap.trace ℂ Vminus Lm) ∧
                      Summable (fun k : J => ‖inner ℂ (f k) (Γ (L (Pker (f k))))‖) ∧
                      (∑' k : J, inner ℂ (f k) (Γ (L (Pker (f k))))) =
                        LinearMap.trace ℂ Vplus Lp - LinearMap.trace ℂ Vminus Lm) ∧
                (∀ x : Vplus, (x : H) = 0) ∧
                (∀ (ν : ℕ), 0 < ν → ∀ (U : H ≃ₗᵢ[ℂ] H) (core : Set (H × H)),
                  closure core = (D.graph : Set (H × H)) →
                  (∀ x y : H, (x,y) ∈ core → (U x,U y) ∈ core) →
                  (∀ x : H, U (Γ x) = Γ (U x)) →
                  (∀ x : H, ((fun z : H => U z)^[ν]) x = -x) →
                  ∃ ρ : Representation ℂ (Multiplicative (ZMod (2 * ν))) Vminus,
                    (∀ (r : ℕ) (x : Vminus),
                      (ρ (Multiplicative.ofAdd (r : ZMod (2 * ν))) x : H) =
                        ((fun z : H => U z)^[r]) (x : H)) ∧
                    (∀ (g : Multiplicative (ZMod (2 * ν))) (x y : Vminus),
                      inner ℂ (ρ g x) (ρ g y) = inner ℂ x y) ∧
                    (∀ x : Vminus, ρ (Multiplicative.ofAdd (ν : ZMod (2 * ν))) x = -x) ∧
                    LinearMap.trace ℂ Vminus (ρ (Multiplicative.ofAdd (ν : ZMod (2 * ν)))) =
                      -(Module.finrank ℂ Vminus : ℂ) ∧
                    ∀ (J : Type v) (f : HilbertBasis J ℂ H) (r : ℕ) (t : ℝ≥0), 0 < t →
                      Summable (fun k : J => ‖inner ℂ (f k)
                        (Γ (((fun z : H => U z)^[r]) (HT t (f k))))‖) ∧
                      (∑' k : J, inner ℂ (f k) (Γ (((fun z : H => U z)^[r]) (HT t (f k))))) =
                        -LinearMap.trace ℂ Vminus (ρ (Multiplicative.ofAdd (r : ZMod (2 * ν))))) ∧
              (let ν := μ;
                let RP := RoundL2Raw VP;
                let RM := RoundL2Raw VM;
                let qp := qsP;
                let qm := qsM;
                let ι := I;
            ∃ n : ℕ,
              let C := EuclideanSpace ℂ (Fin n);
              let F := EuclideanSpace ℂ (Fin (n+n));
              ∃ (IP : (p : S4) → VP p →ₗᵢ[ℂ] C) (IM : (p : S4) → VM p →ₗᵢ[ℂ] C)
                (JP : (p : S4) → C →ₗ[ℂ] VP p) (JM : (p : S4) → C →ₗ[ℂ] VM p)
                (PP PM : S4 → C →L[ℂ] C) (cP : Continuous PP)
                (bP : ∀ p y, ‖PP p y‖ ≤ ‖y‖) (cM : Continuous PM)
                (bM : ∀ p y, ‖PM p y‖ ≤ ‖y‖),
                let QP := roundL2FieldOperator n PP cP bP;
                let QM := roundL2FieldOperator n PM cM bM;
                let UP := LinearMap.range QP.toLinearMap;
                let UM := LinearMap.range QM.toLinearMap;
                ∃ (eP : SP ≃ UP) (eM : SM ≃ UM),
                  let encP : SP → Lp C 2 ν := fun s => (eP s).1;
                  let encM : SM → Lp C 2 ν := fun s => (eM s).1;
                  ∃ (LP : SP →ₗᵢ[ℂ] Lp C 2 ν) (LM : SM →ₗᵢ[ℂ] Lp C 2 ν)
                    (Xi : WithLp 2 (C × C) ≃ₗᵢ[ℂ] F) (J : H →ₗᵢ[ℂ] Lp F 2 ν)
                    (P : S4 → F →L[ℂ] F),
                    (∀ p (z : VP p), JP p (IP p z) = z) ∧
                    (∀ p (z : VM p), JM p (IM p z) = z) ∧
                    (∀ p y, PP p y = IP p (JP p y)) ∧
                    (∀ p y, PM p y = IM p (JM p y)) ∧
                    ContMDiff ((𝓡 4).prod 𝓘(ℝ, TensorModel)) 𝓘(ℝ, C) ∞
                      (fun q : Bundle.TotalSpace TensorModel VP => IP q.proj q.snd) ∧
                    ContMDiff ((𝓡 4).prod 𝓘(ℝ, TensorModel)) 𝓘(ℝ, C) ∞
                      (fun q : Bundle.TotalSpace TensorModel VM => IM q.proj q.snd) ∧
                    ContMDiff ((𝓡 4).prod 𝓘(ℝ, C)) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
                      (fun y : S4 × C => Bundle.TotalSpace.mk' TensorModel y.1 (JP y.1 y.2)) ∧
                    ContMDiff ((𝓡 4).prod 𝓘(ℝ, C)) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
                      (fun y : S4 × C => Bundle.TotalSpace.mk' TensorModel y.1 (JM y.1 y.2)) ∧
                    (∀ s : RP, (fun p : S4 => encP (qp s) p) =ᵐ[ν] fun p : S4 => IP p (s.1 p)) ∧
                    (∀ s : RM, (fun p : S4 => encM (qm s) p) =ᵐ[ν] fun p : S4 => IM p (s.1 p)) ∧
                    (∀ p (y z : C), P p (Xi (WithLp.toLp 2 (y,z))) = Xi (WithLp.toLp 2 (PP p y,PM p z))) ∧
                    (∀ p (y z : F), inner ℂ (P p y) z = inner ℂ y (P p z)) ∧
                    (∀ p (y : F), P p (P p y) = P p y) ∧
                    (∀ p (s : VP p) (t : VM p),
                      P p (Xi (WithLp.toLp 2 (IP p s,IM p t))) = Xi (WithLp.toLp 2 (IP p s,IM p t))) ∧
                    (∀ x, LP x = encP x) ∧ (∀ x, LM x = encM x) ∧
                    (∀ (x y : C) (i : Fin n), Xi (WithLp.toLp 2 (x,y)) (Fin.castAdd n i) = x i) ∧
                    (∀ (x y : C) (i : Fin n), Xi (WithLp.toLp 2 (x,y)) (Fin.natAdd n i) = y i) ∧
                    (∀ x : H, (fun p : S4 => J x p) =ᵐ[ν]
                      fun p : S4 => Xi (WithLp.toLp 2 (LP (WithLp.ofLp x).1 p, LM (WithLp.ofLp x).2 p))) ∧
                    (∀ (s : RP) (t : RM), (fun p : S4 => J (WithLp.toLp 2 (qp s, qm t) : H) p) =ᵐ[ν]
                      fun p : S4 => Xi (WithLp.toLp 2 (IP p (s.1 p), IM p (t.1 p)))) ∧
                    (∀ s t : RP, ∃ r : RP, qp r = qp s + qp t ∧ ∀ᵐ p ∂ν, r.1 p = s.1 p + t.1 p) ∧
                    (∀ (a : ℂ) (s : RP), ∃ r : RP, qp r = a • qp s ∧ ∀ᵐ p ∂ν, r.1 p = a • s.1 p) ∧
                    (∀ s t : RM, ∃ r : RM, qm r = qm s + qm t ∧ ∀ᵐ p ∂ν, r.1 p = s.1 p + t.1 p) ∧
                    (∀ (a : ℂ) (s : RM), ∃ r : RM, qm r = a • qm s ∧ ∀ᵐ p ∂ν, r.1 p = a • s.1 p) ∧
                    (∃ (UP : SP ≃ₗᵢ[ℂ] SP) (UM : SM ≃ₗᵢ[ℂ] SM)
                      (U : H ≃ₗᵢ[ℂ] H) (T : S4 → F →L[ℂ] F),
                      (∀ s : RP, ∃ t : RP, UP (qp s) = qp t ∧ ∀ p, t.1 (Rotate p) = liftPlus p (s.1 p)) ∧
                      (∀ s : RP, ∃ t : RP, UP.symm (qp s) = qp t ∧ ∀ p, t.1 p = (liftPlus p).symm (s.1 (Rotate p))) ∧
                      (∀ s : RM, ∃ t : RM, UM (qm s) = qm t ∧ ∀ p, t.1 (Rotate p) = liftMinus p (s.1 p)) ∧
                      (∀ s : RM, ∃ t : RM, UM.symm (qm s) = qm t ∧ ∀ p, t.1 p = (liftMinus p).symm (s.1 (Rotate p))) ∧
                      (∀ x : H, WithLp.ofLp (U x) = (UP (WithLp.ofLp x).1, UM (WithLp.ofLp x).2)) ∧
                      (∀ x : H, U (Γ x) = Γ (U x)) ∧
                      (∀ x : H, (fun z : H => U z)^[order] x = -x) ∧
                      (fun z : H => U z)^[2 * order] = id ∧
                      (∀ x y : H, (x,y) ∈ core → (U x,U y) ∈ core) ∧
                      (∀ x y : H, (x,y) ∈ D.graph ↔ (U x,U y) ∈ D.graph) ∧
                      Continuous Rotate ∧ Continuous RotateInv ∧
                      (∀ p, RotateInv (Rotate p) = p) ∧ MeasurePreserving Rotate ν ν ∧ Continuous T ∧
                      (∀ (p : S4) (y z : C),
                        T (Rotate p) (Xi (WithLp.toLp 2 (y,z))) =
                          Xi (WithLp.toLp 2
                            (IP (Rotate p) (liftPlus p (JP p y)), IM (Rotate p) (liftMinus p (JM p z))))) ∧
                      (∀ f : H, (fun p : S4 => J (U f) p) =ᵐ[ν]
                        fun p : S4 => T p (J f (RotateInv p))) ∧
                      ∃ ρ : Representation ℂ (Multiplicative (ZMod (2 * order))) Vminus,
                        (∀ (r : ℕ) (x : Vminus),
                          (ρ (Multiplicative.ofAdd (r : ZMod (2 * order))) x : H) =
                            ((fun z : H => U z)^[r]) (x : H)) ∧
                        (∀ (g : Multiplicative (ZMod (2 * order))) (x y : Vminus),
                          inner ℂ (ρ g x) (ρ g y) = inner ℂ x y) ∧
                        (∀ x : Vminus, ρ (Multiplicative.ofAdd (order : ZMod (2 * order))) x = -x) ∧
                        LinearMap.trace ℂ Vminus (ρ (Multiplicative.ofAdd (order : ZMod (2 * order)))) =
                          -(Module.finrank ℂ Vminus : ℂ) ∧
                        ∀ (Ibasis : Type v) (f : HilbertBasis Ibasis ℂ H) (r : ℕ) (t : ℝ≥0), 0 < t →
                          Summable (fun k : Ibasis => ‖inner ℂ (f k)
                            (Γ (((fun z : H => U z)^[r]) (HT t (f k))))‖) ∧
                          (∑' k : Ibasis, inner ℂ (f k) (Γ (((fun z : H => U z)^[r]) (HT t (f k))))) =
                            -LinearMap.trace ℂ Vminus (ρ (Multiplicative.ofAdd (r : ZMod (2 * order)))) ∧
                    ∃ (σP : ι → (y : S4) → VP y) (σM : ι → (y : S4) → VM y)
                      (C₀ : ℝ) (m : ℕ),
                      let e : ι → S4 → F := fun j y =>
                        Xi (WithLp.toLp 2 (IP y (σP j y),IM y (σM j y)));
                      let w := fun (t : ℝ) (j : ι) => Real.exp (-t * (ev j) ^ 2);
                      let k := fun (t : ℝ) (x y : S4) (j : ι) =>
                        ((w t j : ℂ)) • (innerSL ℂ (e j y)).smulRight (e j x);
                      let K := fun (t : ℝ) (x y : S4) => ∑' j, k t x y j;
                      letI : BorelSpace S4 := S4RoundVolume.borelSpace;
                      letI : IsFiniteMeasure ν := S4OutwardRoundVolumeMeasure.roundVolume_finite_open_positive.1;
                      0 ≤ C₀ ∧
                      (∀ j, ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
                        (fun y : S4 => Bundle.TotalSpace.mk' TensorModel (E := VP) y (σP j y))) ∧
                      (∀ j, ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
                        (fun y : S4 => Bundle.TotalSpace.mk' TensorModel (E := VM) y (σM j y))) ∧
                      (∀ j, ContMDiff (𝓡 4) 𝓘(ℝ, F) ∞ (e j)) ∧
                      (∀ j, Continuous (e j)) ∧
                      (∀ j, (fun y : S4 => J (b j) y) =ᵐ[ν] e j) ∧
                      (∀ j y, ‖e j y‖ ≤ C₀ * (1 + |ev j|) ^ m) ∧
                      (∀ j y, P y (e j y) = e j y) ∧
                      (∀ τ : ℝ, 0 < τ →
                        Summable (fun j : ι => C₀ ^ 2 * (1 + |ev j|) ^ (2 * m) * w τ j) ∧
                        ∀ (t : ℝ) (x y : S4), τ ≤ t →
                          (∀ j, ‖k t x y j‖ ≤ C₀ ^ 2 * (1 + |ev j|) ^ (2 * m) * w τ j) ∧
                          Summable (k t x y) ∧
                          ‖K t x y‖ ≤ ∑' j, C₀ ^ 2 * (1 + |ev j|) ^ (2 * m) * w τ j) ∧
                      ContinuousOn (fun z : ℝ × (S4 × S4) => K z.1 z.2.1 z.2.2)
                        {z : ℝ × (S4 × S4) | 0 < z.1} ∧
                      (∀ (t : ℝ), 0 < t → ∀ (x y : S4),
                        (P x).comp ((K t x y).comp (P y)) = K t x y) ∧
                      (∀ (t : ℝ), 0 < t → ∀ f : H,
                        ∃ U : ContinuousMap S4 F,
                          (∀ x : S4,
                            Integrable (fun y : S4 => K t x y (J f y)) ν ∧
                            U x = (∫ y : S4, K t x y (J f y) ∂ν) ∧
                            U x = ∑' j, (((w t j : ℂ)) * inner ℂ (b j) f) • e j x) ∧
                          ContinuousMap.toLp 2 ν ℂ U = J (HT t.toNNReal f)) ∧
                      ∃ G : F ≃ₗᵢ[ℂ] F,
                        (∀ (a b : C), G (Xi (WithLp.toLp 2 (a,b))) = Xi (WithLp.toLp 2 (a,-b))) ∧
                        (∀ z : F, G (G z) = z) ∧
                        (∀ (p : S4) (z : F), G (P p z) = P p (G z)) ∧
                        (∀ z : H, (fun p : S4 => J (Γ z) p) =ᵐ[ν] fun p : S4 => G (J z p)) ∧
                        ∃ Tpow : ℕ → S4 → F →L[ℂ] F,
                          (∀ p : S4, Tpow 0 p = ContinuousLinearMap.id ℂ F) ∧
                          (∀ (r : ℕ) (p : S4), Tpow (r + 1) p = (T p).comp (Tpow r (RotateInv p))) ∧
                          (∀ r : ℕ, Continuous (Tpow r)) ∧
                          (∀ (r s : ℕ) (p : S4), Tpow (r + s) p =
                            (Tpow r p).comp (Tpow s ((RotateInv^[r]) p))) ∧
                          (∀ (r : ℕ) (x : H),
                            (fun p : S4 => J (Γ (((fun z : H => U z)^[r]) x)) p) =ᵐ[ν]
                              fun p : S4 => G (Tpow r p (J x ((RotateInv^[r]) p)))) ∧
                          (∀ (r : ℕ) (t : ℝ≥0), 0 < t →
                            let tr := fun L : F →L[ℂ] F => LinearMap.trace ℂ F L.toLinearMap
                            let twist := fun p : S4 => G.toLinearIsometry.toContinuousLinearMap.comp (Tpow r p)
                            Integrable (fun p : S4 =>
                              tr ((twist p).comp (K (t : ℝ) ((RotateInv^[r]) p) p))) ν ∧
                            (∫ p : S4, tr ((twist p).comp (K (t : ℝ) ((RotateInv^[r]) p) p)) ∂ν) =
                              -LinearMap.trace ℂ Vminus (ρ (Multiplicative.ofAdd (r : ZMod (2 * order)))) ∧
                            (∫ p : S4, tr ((K (t : ℝ) p ((Rotate^[r]) p)).comp (twist ((Rotate^[r]) p))) ∂ν) =
                              -LinearMap.trace ℂ Vminus (ρ (Multiplicative.ofAdd (r : ZMod (2 * order))))) ∧
                          (∀ (t : ℝ≥0), 0 < t →
                            let tr := fun L : F →L[ℂ] F => LinearMap.trace ℂ F L.toLinearMap
                            let G' := G.toLinearIsometry.toContinuousLinearMap
                            (∫ p : S4, tr (G'.comp (K (t : ℝ) p p)) ∂ν) =
                              -(Module.finrank ℂ Vminus : ℂ) ∧
                            (∫ p : S4, tr ((G'.comp (Tpow (2 * order) p)).comp
                              (K (t : ℝ) ((RotateInv^[2 * order]) p) p)) ∂ν) =
                              -(Module.finrank ℂ Vminus : ℂ) ∧
                            (∫ p : S4, tr ((G'.comp (Tpow order p)).comp
                              (K (t : ℝ) ((RotateInv^[order]) p) p)) ∂ν) =
                              (Module.finrank ℂ Vminus : ℂ)))))

set_option linter.unusedVariables false in
private def WithDiagonalAppliedPacket (packet : DiagonalAppliedTelescope.{u,0}) : Prop :=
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
  (∀ (s t : (q : S4) → E.Fiber q),
    ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
      (fun q => Bundle.TotalSpace.mk' ASDSectors.SU2Model q (s q)) →
    ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
      (fun q => Bundle.TotalSpace.mk' ASDSectors.SU2Model q (t q)) →
    ∀ (q : S4) (v : TangentSpace (𝓡 4) q),
      mvfderiv (𝓡 4) (fun x : S4 => inner ℂ (s x) (t x)) q v =
        inner ℂ (A s q v) (t q) + inner ℂ (s q) (A t q v)) →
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
    ContMDiff ((𝓡 4).prod 𝓘(ℝ,F0)) ((𝓡 4).prod 𝓘(ℝ,F0)) ∞
      (fun z : Bundle.TotalSpace F0 E.Fiber => Bundle.TotalSpace.mk' F0 (Rotate z.proj) (d z.proj z.snd)) →
    (∀ s : (p : S4) → E.Fiber p, SmoothFund s →
      ∃ t : (p : S4) → E.Fiber p, SmoothFund t ∧
        (∀ p, t (Rotate p) = d p (s p)) ∧
        ∀ (p : S4) (v : TangentSpace (𝓡 4) p),
          A t (Rotate p) (mfderiv (𝓡 4) (𝓡 4) Rotate p v) = d p (A s p v)) →
    (∀ (p : S4) (z : NativePlus p) (x : E.Fiber p),
      liftPlus p (z ⊗ₜ[ℂ] x) = S4NativeSpinLift.liftPlus θ p z ⊗ₜ[ℂ] d p x) →
    (∀ (p : S4) (z : NativeMinus p) (x : E.Fiber p),
      liftMinus p (z ⊗ₜ[ℂ] x) = S4NativeSpinLift.liftMinus θ p z ⊗ₜ[ℂ] d p x) →
    (∀ z, TPᵣ^[order] z = Bundle.TotalSpace.mk' TensorModel z.proj (-z.snd)) →
    (∀ z, TMᵣ^[order] z = Bundle.TotalSpace.mk' TensorModel z.proj (-z.snd)) →
    TPᵣ^[2 * order] = id → TMᵣ^[2 * order] = id →
  let VP := TwistedPlus E;
  let VM := TwistedMinus E;
  let SP := Quotient (roundL2SectionSetoid VP);
  let SM := Quotient (roundL2SectionSetoid VM);
  let JP := Quotient (roundJetSetoid VP TensorModel);
  let JM := Quotient (roundJetSetoid VM TensorModel);
  let DP := S4TwistedCovariantDerivative.tensorConnectionPlus E A;
  let DM := S4TwistedCovariantDerivative.tensorConnectionMinus E A;
  let μ := S4RoundVolume.roundVolume;
  let X := fun (p : S4) (i : Fin 5) =>
    S4NativeProjectedConnection.tangentProjection p (EuclideanSpace.single i (1 : ℝ));
  ∃ n : ℕ,
    let C := EuclideanSpace ℂ (Fin n);
    ∃ (gSP : NormedAddCommGroup SP) (gSM : NormedAddCommGroup SM)
      (gJP : NormedAddCommGroup JP) (gJM : NormedAddCommGroup JM),
    letI : NormedAddCommGroup SP := gSP;
    letI : NormedAddCommGroup SM := gSM;
    letI : NormedAddCommGroup JP := gJP;
    letI : NormedAddCommGroup JM := gJM;
    letI : TopologicalSpace SP := gSP.toMetricSpace.toUniformSpace.toTopologicalSpace;
    letI : TopologicalSpace SM := gSM.toMetricSpace.toUniformSpace.toTopologicalSpace;
    letI : TopologicalSpace JP := gJP.toMetricSpace.toUniformSpace.toTopologicalSpace;
    letI : TopologicalSpace JM := gJM.toMetricSpace.toUniformSpace.toTopologicalSpace;
    ∃ (iSP : InnerProductSpace ℂ SP) (iSM : InnerProductSpace ℂ SM)
      (iJP : InnerProductSpace ℂ JP) (iJM : InnerProductSpace ℂ JM),
    letI : InnerProductSpace ℂ SP := iSP;
    letI : InnerProductSpace ℂ SM := iSM;
    letI : InnerProductSpace ℂ JP := iJP;
    letI : InnerProductSpace ℂ JM := iJM;
    CompleteSpace SP ∧ CompleteSpace SM ∧ CompleteSpace JP ∧ CompleteSpace JM ∧
    ∃ (IP : (p : S4) → VP p →ₗᵢ[ℂ] C) (IM : (p : S4) → VM p →ₗᵢ[ℂ] C)
      (encP : SP → Lp C 2 μ) (encM : SM → Lp C 2 μ)
      (evP : Fin 5 → JP →L[ℂ] SP) (evM : Fin 5 → JM →L[ℂ] SM),
      let GP := S4NativeWeakCovariantGraph.roundWeakCovariantGraph VP DP evP;
      let GM := S4NativeWeakCovariantGraph.roundWeakCovariantGraph VM DM evM;
      let HP := S4NativeSobolevGraphHilbert.roundWeakCovariantHilbertGraph VP DP evP;
      let HM := S4NativeSobolevGraphHilbert.roundWeakCovariantHilbertGraph VM DM evM;
      let qsP := Quotient.mk (roundL2SectionSetoid VP);
      let qsM := Quotient.mk (roundL2SectionSetoid VM);
      let qjP := Quotient.mk (roundJetSetoid VP TensorModel);
      let qjM := Quotient.mk (roundJetSetoid VM TensorModel);
      (∀ s : RoundL2Raw VP,
        (fun p : S4 => encP (qsP s) p) =ᵐ[μ] fun p : S4 => IP p (s.1 p)) ∧
      (∀ s t : RoundL2Raw VP, inner ℂ (qsP s) (qsP t) =
        ∫ p : S4, inner ℂ (s.1 p) (t.1 p) ∂μ) ∧
      (∀ s : RoundL2Raw VP, ‖qsP s‖ ^ 2 = ∫ p : S4, ‖s.1 p‖ ^ 2 ∂μ) ∧
      (∀ j k : RoundJetRaw VP TensorModel, inner ℂ (qjP j) (qjP k) =
        ∫ p : S4, ∑ i : Fin 5, inner ℂ (j.1 p (X p i)) (k.1 p (X p i)) ∂μ) ∧
      (∀ j : RoundJetRaw VP TensorModel, ‖qjP j‖ ^ 2 =
        ∫ p : S4, ∑ i : Fin 5, ‖j.1 p (X p i)‖ ^ 2 ∂μ) ∧
      (∀ (i : Fin 5) (j : RoundJetRaw VP TensorModel), ∃ r : RoundL2Raw VP,
        evP i (qjP j) = qsP r ∧ ∀ᵐ p ∂μ, r.1 p = j.1 p (X p i)) ∧
      IsClosed (GP : Set (SP × JP)) ∧ CompleteSpace HP ∧
      (∀ x : HP, ‖x‖ ^ 2 = ‖(WithLp.ofLp x.1).1‖ ^ 2 + ‖(WithLp.ofLp x.1).2‖ ^ 2) ∧
      (∀ s : RoundL2Raw VM,
        (fun p : S4 => encM (qsM s) p) =ᵐ[μ] fun p : S4 => IM p (s.1 p)) ∧
      (∀ s t : RoundL2Raw VM, inner ℂ (qsM s) (qsM t) =
        ∫ p : S4, inner ℂ (s.1 p) (t.1 p) ∂μ) ∧
      (∀ s : RoundL2Raw VM, ‖qsM s‖ ^ 2 = ∫ p : S4, ‖s.1 p‖ ^ 2 ∂μ) ∧
      (∀ j k : RoundJetRaw VM TensorModel, inner ℂ (qjM j) (qjM k) =
        ∫ p : S4, ∑ i : Fin 5, inner ℂ (j.1 p (X p i)) (k.1 p (X p i)) ∂μ) ∧
      (∀ j : RoundJetRaw VM TensorModel, ‖qjM j‖ ^ 2 =
        ∫ p : S4, ∑ i : Fin 5, ‖j.1 p (X p i)‖ ^ 2 ∂μ) ∧
      (∀ (i : Fin 5) (j : RoundJetRaw VM TensorModel), ∃ r : RoundL2Raw VM,
        evM i (qjM j) = qsM r ∧ ∀ᵐ p ∂μ, r.1 p = j.1 p (X p i)) ∧
      IsClosed (GM : Set (SM × JM)) ∧ CompleteSpace HM ∧
      (∀ x : HM, ‖x‖ ^ 2 = ‖(WithLp.ofLp x.1).1‖ ^ 2 + ‖(WithLp.ofLp x.1).2‖ ^ 2) ∧
      ∃ (CP : JP →L[ℂ] SM) (CM : JM →L[ℂ] SP),
        (∀ j : JP, ‖CP j‖ ≤ 2 * ‖j‖) ∧
        (∀ j : RoundJetRaw VP TensorModel, ∃ r : RoundL2Raw VM,
          CP (qjP j) = qsM r ∧
          ∀ᵐ p ∂μ, r.1 p = S4TwistedDiracContraction.cliffordContractPlus E p (j.1 p)) ∧
        (∀ j : JM, ‖CM j‖ ≤ 2 * ‖j‖) ∧
        (∀ j : RoundJetRaw VM TensorModel, ∃ r : RoundL2Raw VP,
          CM (qjM j) = qsP r ∧
          ∀ᵐ p ∂μ, r.1 p = S4TwistedDiracContraction.cliffordContractMinus E p (j.1 p)) ∧
        ∃ (FP : HP →L[ℂ] SM) (FM : HM →L[ℂ] SP) (TP : SP →ₗ.[ℂ] SM) (TM : SM →ₗ.[ℂ] SP),
          (∀ x : HP, FP x = CP (WithLp.ofLp x.1).2) ∧
          (∀ x : HP, ‖FP x‖ ≤ 2 * ‖x‖) ∧
          TP.domain = GP.map (LinearMap.fst ℂ SP JP) ∧ Dense (TP.domain : Set SP) ∧
          (∀ (s : SP) (t : SM), (s, t) ∈ TP.graph ↔
            ∃ j : JP, (s, j) ∈ GP ∧ CP j = t) ∧
          (∀ (σ : (p : S4) → VP p),
            ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
              (fun p : S4 => Bundle.TotalSpace.mk' TensorModel p (σ p)) →
            ∃ (r : RoundL2Raw VP) (t : RoundL2Raw VM),
              (∀ p : S4, r.1 p = σ p) ∧
              (qsP r, qsM t) ∈ TP.graph ∧
              ∀ᵐ p ∂μ, t.1 p = S4TwistedDirac.diracPlus E A σ p) ∧
          (∀ x : HM, FM x = CM (WithLp.ofLp x.1).2) ∧
          (∀ x : HM, ‖FM x‖ ≤ 2 * ‖x‖) ∧
          TM.domain = GM.map (LinearMap.fst ℂ SM JM) ∧ Dense (TM.domain : Set SM) ∧
          (∀ (s : SM) (t : SP), (s, t) ∈ TM.graph ↔
            ∃ j : JM, (s, j) ∈ GM ∧ CM j = t) ∧
          (∀ (σ : (p : S4) → VM p),
            ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
              (fun p : S4 => Bundle.TotalSpace.mk' TensorModel p (σ p)) →
            ∃ (r : RoundL2Raw VM) (t : RoundL2Raw VP),
              (∀ p : S4, r.1 p = σ p) ∧
              (qsM r, qsP t) ∈ TM.graph ∧
              ∀ᵐ p ∂μ, t.1 p = S4TwistedDirac.diracMinus E A σ p) ∧
          (
      let smoothDiracP : Set (SP × SM) := {x | ∃ (s : RoundL2Raw VP) (t : RoundL2Raw VM),
        ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
          (fun p : S4 => Bundle.TotalSpace.mk' TensorModel p (s.1 p)) ∧ (∀ᵐ p ∂μ, t.1 p = S4TwistedDirac.diracPlus E A s.1 p) ∧ x = (qsP s, qsM t)};
      let maximalDiracP : Set (SP × SM) := {x | ∃ (s : RoundL2Raw VP) (t : RoundL2Raw VM),
        x = (qsP s, qsM t) ∧
        ∀ η : (p : S4) → VM p,
          ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
            (fun p : S4 => Bundle.TotalSpace.mk' TensorModel p (η p)) →
          Integrable (fun p : S4 => inner ℂ (η p) (t.1 p)) μ ∧
          Integrable (fun p : S4 => inner ℂ (S4TwistedDirac.diracMinus E A η p) (s.1 p)) μ ∧
          (∫ p : S4, inner ℂ (η p) (t.1 p) ∂μ) =
            ∫ p : S4, inner ℂ (S4TwistedDirac.diracMinus E A η p) (s.1 p) ∂μ};
      IsClosed (TP.graph : Set (SP × SM)) ∧
      closure smoothDiracP = (TP.graph : Set (SP × SM)) ∧
      maximalDiracP = (TP.graph : Set (SP × SM))
          ) ∧
          (
      let smoothDiracM : Set (SM × SP) := {x | ∃ (s : RoundL2Raw VM) (t : RoundL2Raw VP),
        ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
          (fun p : S4 => Bundle.TotalSpace.mk' TensorModel p (s.1 p)) ∧ (∀ᵐ p ∂μ, t.1 p = S4TwistedDirac.diracMinus E A s.1 p) ∧ x = (qsM s, qsP t)};
      let maximalDiracM : Set (SM × SP) := {x | ∃ (s : RoundL2Raw VM) (t : RoundL2Raw VP),
        x = (qsM s, qsP t) ∧
        ∀ η : (p : S4) → VP p,
          ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
            (fun p : S4 => Bundle.TotalSpace.mk' TensorModel p (η p)) →
          Integrable (fun p : S4 => inner ℂ (η p) (t.1 p)) μ ∧
          Integrable (fun p : S4 => inner ℂ (S4TwistedDirac.diracPlus E A η p) (s.1 p)) μ ∧
          (∫ p : S4, inner ℂ (η p) (t.1 p) ∂μ) =
            ∫ p : S4, inner ℂ (S4TwistedDirac.diracPlus E A η p) (s.1 p) ∂μ};
      IsClosed (TM.graph : Set (SM × SP)) ∧
      closure smoothDiracM = (TM.graph : Set (SM × SP)) ∧
      maximalDiracM = (TM.graph : Set (SM × SP))
          ) ∧
          ∃ (iP : HP →L[ℂ] SP) (iM : HM →L[ℂ] SM),
            (∀ x : HP, iP x = (WithLp.ofLp x.1).1) ∧
            (∀ x : HM, iM x = (WithLp.ofLp x.1).1) ∧
            Function.Injective iP ∧ Function.Injective iM ∧
            DenseRange iP ∧ DenseRange iM ∧
            (∀ s t, (s, t) ∈ TP.graph ↔ ∃ x : HP, iP x = s ∧ FP x = t) ∧
            (∀ s t, (s, t) ∈ TM.graph ↔ ∃ x : HM, iM x = s ∧ FM x = t) ∧
            (∀ x : ℕ → HP, (∀ n, ‖x n‖ ≤ 1) →
              ∃ (y : SP) (φ : ℕ → ℕ), StrictMono φ ∧
                Tendsto (fun n => iP (x (φ n))) atTop (𝓝 y)) ∧
            (∀ x : ℕ → HM, (∀ n, ‖x n‖ ≤ 1) →
              ∃ (y : SM) (φ : ℕ → ℕ), StrictMono φ ∧
                Tendsto (fun n => iM (x (φ n))) atTop (𝓝 y)) ∧
            ∃ (completeP : CompleteSpace SP) (completeM : CompleteSpace SM),
              letI : CompleteSpace SP := completeP;
              letI : CompleteSpace SM := completeM;
              TP.adjoint = TM ∧ TM.adjoint = TP ∧
              (
    let WP := FP.ker.map iP.toLinearMap;
    let WM := FM.ker.map iM.toLinearMap;
    let NP := WPᗮ.comap iP.toLinearMap;
    let NM := WMᗮ.comap iM.toLinearMap;
    FiniteDimensional ℂ FP.ker ∧ FiniteDimensional ℂ FM.ker ∧
    FiniteDimensional ℂ WP ∧ FiniteDimensional ℂ WM ∧
    IsClosed (WP : Set SP) ∧ IsClosed (WM : Set SM) ∧
    IsClosed (NP : Set HP) ∧ IsClosed (NM : Set HM) ∧
    IsClosed (FP.range : Set SM) ∧ IsClosed (FM.range : Set SP) ∧
    FP.rangeᗮ = WM ∧ FM.rangeᗮ = WP ∧
    FP.range = WMᗮ ∧ FM.range = WPᗮ ∧
    (∃ e : FP.ker ≃L[ℂ] WP, ∀ x : FP.ker, (e x : SP) = iP x) ∧
    (∃ e : FM.ker ≃L[ℂ] WM, ∀ x : FM.ker, (e x : SM) = iM x) ∧
    (∃ (P : HP →L[ℂ] HP) (R : FP.range →L[ℂ] HP) (B : ℝ), 0 < B ∧
      (∀ x : HP, P x ∈ FP.ker ∧ x - P x ∈ NP) ∧
      (∀ x : HP, x ∈ FP.ker → P x = x) ∧
      (∀ x : HP, P x = 0 ↔ x ∈ NP) ∧
      (∀ x : HP, x ∈ NP → ‖x‖ ≤ B * ‖FP x‖) ∧
      (∀ y : FP.range, R y ∈ NP ∧ FP (R y) = y ∧ ‖R y‖ ≤ B * ‖y‖) ∧
      (∀ x : HP, ∀ h : FP x ∈ FP.range, R ⟨FP x, h⟩ = x - P x)) ∧
    (∃ (P : HM →L[ℂ] HM) (R : FM.range →L[ℂ] HM) (B : ℝ), 0 < B ∧
      (∀ x : HM, P x ∈ FM.ker ∧ x - P x ∈ NM) ∧
      (∀ x : HM, x ∈ FM.ker → P x = x) ∧
      (∀ x : HM, P x = 0 ↔ x ∈ NM) ∧
      (∀ x : HM, x ∈ NM → ‖x‖ ≤ B * ‖FM x‖) ∧
      (∀ y : FM.range, R y ∈ NM ∧ FM (R y) = y ∧ ‖R y‖ ≤ B * ‖y‖) ∧
      (∀ x : HM, ∀ h : FM x ∈ FM.range, R ⟨FM x, h⟩ = x - P x))
              ) ∧
              (
      let smoothDiracP : Set (SP × SM) := {x | ∃ (s : RoundL2Raw VP) (t : RoundL2Raw VM),
        ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
          (fun p : S4 => Bundle.TotalSpace.mk' TensorModel p (s.1 p)) ∧ (∀ᵐ p ∂μ, t.1 p = S4TwistedDirac.diracPlus E A s.1 p) ∧ x = (qsP s, qsM t)};
      let smoothDiracM : Set (SM × SP) := {x | ∃ (s : RoundL2Raw VM) (t : RoundL2Raw VP),
        ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
          (fun p : S4 => Bundle.TotalSpace.mk' TensorModel p (s.1 p)) ∧ (∀ᵐ p ∂μ, t.1 p = S4TwistedDirac.diracMinus E A s.1 p) ∧ x = (qsM s, qsP t)};
      let H := WithLp 2 (SP × SM);
      let core : Set (H × H) := {z |
        ((WithLp.ofLp z.1).1,(WithLp.ofLp z.2).2) ∈ smoothDiracP ∧
        ((WithLp.ofLp z.1).2,(WithLp.ofLp z.2).1) ∈ smoothDiracM};
      let V := WithLp 2 (HP × HM);
      ∃ (D : H →ₗ.[ℂ] H) (i AF : V →L[ℂ] H),
        (∀ x : H, x ∈ D.domain ↔ (WithLp.ofLp x).1 ∈ TP.domain ∧ (WithLp.ofLp x).2 ∈ TM.domain) ∧
        (∀ x y : H, (x,y) ∈ D.graph ↔
          ((WithLp.ofLp x).1,(WithLp.ofLp y).2) ∈ TP.graph ∧
          ((WithLp.ofLp x).2,(WithLp.ofLp y).1) ∈ TM.graph) ∧
        Dense (D.domain : Set H) ∧ IsClosed (D.graph : Set (H × H)) ∧ D.adjoint = D ∧
        (∀ (coreP : Set (SP × SM)) (coreM : Set (SM × SP)),
          closure coreP = (TP.graph : Set (SP × SM)) → closure coreM = (TM.graph : Set (SM × SP)) →
          closure { z : H × H |
            ((WithLp.ofLp z.1).1,(WithLp.ofLp z.2).2) ∈ coreP ∧
            ((WithLp.ofLp z.1).2,(WithLp.ofLp z.2).1) ∈ coreM } = (D.graph : Set (H × H))) ∧
        closure { z : H × H |
          ((WithLp.ofLp z.1).1,(WithLp.ofLp z.2).2) ∈ smoothDiracP ∧
          ((WithLp.ofLp z.1).2,(WithLp.ofLp z.2).1) ∈ smoothDiracM } = (D.graph : Set (H × H)) ∧
        (∀ z : V, WithLp.ofLp (i z) = (iP (WithLp.ofLp z).1,iM (WithLp.ofLp z).2) ∧
          WithLp.ofLp (AF z) = (FM (WithLp.ofLp z).2,FP (WithLp.ofLp z).1)) ∧
        IsCompactOperator i ∧
        let G := D.graph;
        let j : G →L[ℂ] H := (ContinuousLinearMap.fst ℂ H H).comp G.subtypeL;
        let F : G →L[ℂ] H := (ContinuousLinearMap.snd ℂ H H).comp G.subtypeL;
        ∃ e : V ≃L[ℂ] G,
          (∀ z : V, (e z : H × H) = (i z,AF z)) ∧
          j = i.comp e.symm.toContinuousLinearMap ∧ IsCompactOperator j ∧
          (∀ a : ℂ, a = Complex.I ∨ a = -Complex.I →
        ∃ (S : H →L[ℂ] G) (R : H →L[ℂ] H),
          (∀ x : H, F (S x) + a • j (S x) = x) ∧
          (∀ w : G, S (F w + a • j w) = w) ∧
          (∀ x : H, ‖S x‖ ≤ ‖x‖) ∧
          R = j.comp S ∧ IsCompactOperator R ∧
          (∀ x : H, (R x, x - a • R x) ∈ D.graph) ∧
          (∀ x : H, ‖R x‖ ≤ ‖x‖)) ∧
          (let Shift := fun (a : ℂ) (S : H →L[ℂ] G) (R : H →L[ℂ] H) =>
      (∀ x : H, F (S x) + a • j (S x) = x) ∧
      (∀ w : G, S (F w + a • j w) = w) ∧
      (∀ x : H, ‖S x‖ ≤ ‖x‖) ∧
      R = j.comp S ∧ IsCompactOperator R ∧
      (∀ x : H, (R x, x - a • R x) ∈ D.graph) ∧
      (∀ x : H, ‖R x‖ ≤ ‖x‖);
            ∃ (SPlus SMinus : H →L[ℂ] G) (RPlus RMinus : H →L[ℂ] H),
      Shift Complex.I SPlus RPlus ∧ Shift (-Complex.I) SMinus RMinus ∧
      let K := RMinus.comp RPlus;
    RPlus.adjoint = RMinus ∧
    RPlus.comp RMinus = K ∧
    K.IsPositive ∧ IsSelfAdjoint K ∧ IsCompactOperator K ∧ Function.Injective K ∧
    (∀ x : H, inner ℂ x (K x) = inner ℂ (RPlus x) (RPlus x)) ∧
    (∀ x : H, ‖K x‖ ≤ ‖x‖) ∧
    (∀ x y : H, K x = y ↔
      ∃ z : H, (y, z) ∈ D.graph ∧ (z, x - y) ∈ D.graph) ∧
    (let eigenspaceK := fun t : ℝ => Module.End.eigenspace K.toLinearMap (t : ℂ);
    let T := {t : ℝ // 0 < t ∧ t ≤ 1 ∧ Module.End.HasEigenvalue K.toLinearMap (t : ℂ)};
    let I := Σ t : T, Fin (Module.finrank ℂ (eigenspaceK t.1));
    Countable I ∧
    (∀ ε : ℝ, 0 < ε → Set.Finite {t : ℝ | ε ≤ t ∧ Module.End.HasEigenvalue K.toLinearMap (t : ℂ)}) ∧
    ∃ (b : HilbertBasis I ℂ H) (ev : I → ℝ),
      (∀ j : I,
        K (b j) = (j.1.1 : ℂ) • b j ∧
        (b j, (ev j : ℂ) • b j) ∈ D.graph ∧
        (ev j) ^ 2 = (j.1.1)⁻¹ - 1) ∧
      ∃ (n : ℕ) (C₀ Ccount : ℝ) (approx : ℕ → G →L[ℂ] H),
        0 ≤ C₀ ∧ 0 ≤ Ccount ∧
        (∀ R : ℕ, FiniteDimensional ℂ (approx R).range) ∧
        (∀ R : ℕ, 1 ≤ R → Module.finrank ℂ (approx R).range ≤ (8 * n) * (2 * R + 1) ^ 4) ∧
        (∀ R : ℕ, 1 ≤ R → ∀ z : G, ‖j z - approx R z‖ ≤ (C₀ / (R : ℝ)) * ‖z‖) ∧
        (∀ Λ : ℝ, 0 ≤ Λ →
          let band : Set I := {i | |ev i| ≤ Λ};
          band.Finite ∧ (band.ncard : ℝ) ≤ Ccount * (1 + Λ) ^ 4) ∧
        (∀ (t : ℝ), 0 < t → ∀ r : ℕ,
          Summable (fun i : I => (1 + |ev i|) ^ r * Real.exp (-t * (ev i) ^ 2))) ∧
        (∀ x y : H, (x,y) ∈ D.graph ↔
          ∀ j : I, b.repr y j = (ev j : ℂ) * b.repr x j) ∧
        (∀ x : H, x ∈ D.domain ↔
          Summable (fun j : I => ‖(ev j : ℂ) * b.repr x j‖ ^ 2)) ∧
        ∃ (P : H →ₗ.[ℂ] H) (HT : ℝ≥0 → H →L[ℂ] H),
          (∀ x y : H, (x,y) ∈ P.graph ↔ ∃ z : H, (x,z) ∈ D.graph ∧ (z,y) ∈ D.graph) ∧
          IsClosed (P.graph : Set (H × H)) ∧
          (∀ x y : H, (x,y) ∈ P.graph ↔
            ∀ j : I, b.repr y j = (ev j : ℂ) ^ 2 * b.repr x j) ∧
          (∀ x : H, x ∈ P.domain ↔
            Summable (fun j : I => ‖(ev j : ℂ) ^ 2 * b.repr x j‖ ^ 2)) ∧
          (∀ t : ℝ≥0, ‖HT t‖ ≤ 1 ∧ (HT t).IsPositive ∧ (HT t).adjoint = HT t) ∧
          (∀ (t : ℝ≥0) (x : H) (j : I), b.repr (HT t x) j =
            (Real.exp (-(t : ℝ) * (ev j) ^ 2) : ℂ) * b.repr x j) ∧
          (∀ (t : ℝ≥0) (j : I), HT t (b j) =
            (Real.exp (-(t : ℝ) * (ev j) ^ 2) : ℂ) • b j) ∧
          HT 0 = ContinuousLinearMap.id ℂ H ∧
          (∀ s t : ℝ≥0, HT (s + t) = (HT s).comp (HT t)) ∧
          (∀ x : H, Continuous (fun t : ℝ≥0 => HT t x)) ∧
          (∀ t : ℝ≥0, 0 < t →
            ∃ U : H →L[ℂ] H,
              ‖U‖ ≤ ((t : ℝ)⁻¹) ∧
              (∀ x : H, (HT t x,U x) ∈ P.graph) ∧
              (∀ (x : H) (j : I), b.repr (U x) j =
                ((ev j : ℂ) ^ 2 * (Real.exp (-(t : ℝ) * (ev j) ^ 2) : ℂ)) * b.repr x j)) ∧
          (∃ W : ℕ → ℝ≥0 → H →L[ℂ] H,
      W 0 = HT ∧
      ∀ (n : ℕ) (t : ℝ≥0), 0 < t →
        ‖W n t‖ ≤ (n.factorial : ℝ) * ((t : ℝ)⁻¹) ^ n ∧
        (∀ (x : H) (j : I), b.repr (W n t x) j =
          (((ev j : ℂ) ^ 2) ^ n * (Real.exp (-(t : ℝ) * (ev j) ^ 2) : ℂ)) * b.repr x j) ∧
        (∀ x : H, (W n t x, W (n + 1) t x) ∈ P.graph) ∧
        HasDerivAt (fun s : ℝ => W n s.toNNReal) (-(W (n + 1) t)) (t : ℝ)) ∧
          (∀ (x : H) (f : ℝ → H),
      ContinuousOn f (Set.Ici (0 : ℝ)) →
      f 0 = x →
      (∀ t : ℝ, 0 < t → ∃ y : H, (f t,y) ∈ P.graph ∧ HasDerivAt f (-y) t) →
      ∀ t : ℝ, 0 ≤ t → f t = HT t.toNNReal x) ∧
          (∃ Pker : H →L[ℂ] H,
            (∀ (x : H) (i : I), b.repr (Pker x) i =
              if ev i = 0 then b.repr x i else 0) ∧
            (∀ x : H, (Pker x, 0) ∈ P.graph) ∧
            (∀ x : H, (x, 0) ∈ P.graph → Pker x = x) ∧
            (∀ (A : H →L[ℂ] H) (J : Type v) (f : HilbertBasis J ℂ H),
              (∀ t : ℝ≥0, 0 < t →
                Summable (fun k : J => ‖inner ℂ (f k) (A (HT t (f k)))‖) ∧
                (∑' k : J, inner ℂ (f k) (A (HT t (f k)))) =
                  ∑' i : I, (Real.exp (-(t : ℝ) * (ev i) ^ 2) : ℂ) * inner ℂ (b i) (A (b i))) ∧
              Summable (fun k : J => ‖inner ℂ (f k) (A (Pker (f k)))‖) ∧
              (∑' k : J, inner ℂ (f k) (A (Pker (f k)))) =
                ∑' i : I, (if ev i = 0 then inner ℂ (b i) (A (b i)) else 0) ∧
              Tendsto (fun t : ℝ => ∑' k : J, inner ℂ (f k) (A (HT t.toNNReal (f k))))
                atTop (𝓝 (∑' k : J, inner ℂ (f k) (A (Pker (f k)))))) ∧
            (∃ Γ : H ≃ₗᵢ[ℂ] H,
              (∀ x : H, WithLp.ofLp (Γ x) = ((WithLp.ofLp x).1, -(WithLp.ofLp x).2)) ∧
              (∀ x : H, Γ (Γ x) = x) ∧
              (∀ x y : H, inner ℂ (Γ x) y = inner ℂ x (Γ y)) ∧
              (∀ x y : H, (x,y) ∈ D.graph ↔ (Γ x,-Γ y) ∈ D.graph) ∧
              (∀ x y : H, (x,y) ∈ P.graph ↔ (Γ x,Γ y) ∈ P.graph) ∧
              packet E order liftPlus liftMinus gSP gSM iSP iSM D core I b ev HT Γ Pker))))
              )


def ExpectedWholeB2495 : Prop :=
  WithDiagonalAppliedPacket.{u,v} DiagonalAppliedPacket.{u,v,0}

/-- The inherited character applies to the original vectors after reindexing by a
universe lift. The reindexing leaves the diagonal series unchanged. -/
private theorem characterAtNativeIndex
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {I : Type}
    (b : HilbertBasis I ℂ H) (U Γ : H ≃ₗᵢ[ℂ] H) (HT : ℝ≥0 → H →L[ℂ] H)
    (c : ℕ → ℂ)
    (hCharacter : ∀ (J : Type v) (f : HilbertBasis J ℂ H) (r : ℕ) (t : ℝ≥0), 0 < t →
      (∑' j, inner ℂ (f j) (Γ (((fun z : H => U z)^[r]) (HT t (f j))))) = c r) :
    ∀ (r : ℕ) (t : ℝ≥0), 0 < t →
      (∑' i, inner ℂ (b i) (Γ (((fun z : H => U z)^[r]) (HT t (b i))))) = c r := by
  let index : ULift.{v} I ≃ I := Equiv.ulift
  have hRange : Set.range (fun j : ULift.{v} I => b (index j)) =
      Set.range (fun j : I => b j) := by
    ext x
    constructor
    · rintro ⟨j, rfl⟩
      exact ⟨index j, rfl⟩
    · rintro ⟨j, rfl⟩
      exact ⟨index.symm j, congrArg (fun i : I => b i) (index.apply_symm_apply j)⟩
  have hDense : ⊤ ≤
      (Submodule.span ℂ (Set.range (fun j : ULift.{v} I => b (index j)))).topologicalClosure := by
    rw [hRange, b.dense_span]
  have hOrthonormal : Orthonormal ℂ (fun j : ULift.{v} I => b (index j)) :=
    b.orthonormal.comp index index.injective
  let lifted := HilbertBasis.mk hOrthonormal hDense
  have hLifted (j : ULift.{v} I) : lifted j = b (index j) :=
    congrFun (HilbertBasis.coe_mk hOrthonormal hDense) j
  intro r t ht
  have hSum := hCharacter (ULift.{v} I) lifted r t ht
  simp only [hLifted] at hSum
  rw [index.tsum_eq
    (fun i : I => inner ℂ (b i) (Γ (((fun z : H => U z)^[r]) (HT t (b i)))))] at hSum
  exact hSum

set_option linter.unusedVariables false in
/-- Apply the spectral diagonal theorem to the coordinate data of the returned
geometric action. The inherited half-period trace evaluates its deck branch. -/
private theorem diagonalOfReturnedAction
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {I : Type} [Countable I] (n : ℕ) (order : ℕ) (hOrder : 0 < order)
    (b : HilbertBasis I ℂ H) (ev : I → ℝ) (Ccount : ℝ) (hCcount : 0 ≤ Ccount)
    (hBand : ∀ Λ : ℝ, 0 ≤ Λ →
      let band : Set I := {i | |ev i| ≤ Λ};
      band.Finite ∧ (band.ncard : ℝ) ≤ Ccount * (1 + Λ) ^ 4)
    (HT : ℝ≥0 → H →L[ℂ] H)
    (hHT : ∀ (t : ℝ≥0) (i : I), HT t (b i) =
      (Real.exp (-(t : ℝ) * (ev i) ^ 2) : ℂ) • b i)
    (U Γ : H ≃ₗᵢ[ℂ] H) (Vminus : Submodule ℂ H) [FiniteDimensional ℂ Vminus]
    (ρ : Representation ℂ (Multiplicative (ZMod (2 * order))) Vminus)
    (hHalf : LinearMap.trace ℂ Vminus (ρ (Multiplicative.ofAdd (order : ZMod (2 * order)))) =
      -(Module.finrank ℂ Vminus : ℂ))
    (hCharacter : ∀ (Ibasis : Type v) (f : HilbertBasis Ibasis ℂ H) (r : ℕ) (t : ℝ≥0), 0 < t →
      Summable (fun j : Ibasis => ‖inner ℂ (f j)
        (Γ (((fun z : H => U z)^[r]) (HT t (f j))))‖) ∧
      (∑' j : Ibasis, inner ℂ (f j) (Γ (((fun z : H => U z)^[r]) (HT t (f j))))) =
        -LinearMap.trace ℂ Vminus (ρ (Multiplicative.ofAdd (r : ZMod (2 * order))))) :
    let θ : ℝ := 2 * Real.pi / (order : ℝ)
    let Rotate := RoundS4CyclicGeometry.sphereRotate θ
    let RotateInv := RoundS4CyclicGeometry.sphereRotate (-θ)
    let F := EuclideanSpace ℂ (Fin n)
    let ν := S4RoundVolume.roundVolume
    ∀ (e : I → S4 → F) (C₀ : ℝ) (m : ℕ), 0 ≤ C₀ →
      (∀ j, Continuous (e j)) →
      (∀ j y, ‖e j y‖ ≤ C₀ * (1 + |ev j|) ^ m) →
      ∀ (J : H →ₗᵢ[ℂ] Lp F 2 ν), (∀ j, (fun y : S4 => J (b j) y) =ᵐ[ν] e j) →
      ∀ (T : S4 → F →L[ℂ] F), Continuous T →
        (∀ f : H, (fun p : S4 => J (U f) p) =ᵐ[ν] fun p : S4 => T p (J f (RotateInv p))) →
      ∀ (G : F ≃ₗᵢ[ℂ] F),
        (∀ z : H, (fun p : S4 => J (Γ z) p) =ᵐ[ν] fun p : S4 => G (J z p)) →
      let w := fun (t : ℝ) (j : I) => Real.exp (-t * (ev j) ^ 2)
      let k := fun (t : ℝ) (x y : S4) (j : I) =>
        ((w t j : ℂ)) • (innerSL ℂ (e j y)).smulRight (e j x)
      let K := fun (t : ℝ) (x y : S4) => ∑' j, k t x y j
      ∃ Tpow : ℕ → S4 → F →L[ℂ] F,
        (∀ p : S4, Tpow 0 p = ContinuousLinearMap.id ℂ F) ∧
        (∀ (r : ℕ) (p : S4), Tpow (r + 1) p = (T p).comp (Tpow r (RotateInv p))) ∧
        (∀ r : ℕ, Continuous (Tpow r)) ∧
        (∀ (r s : ℕ) (p : S4), Tpow (r + s) p =
          (Tpow r p).comp (Tpow s ((RotateInv^[r]) p))) ∧
        (∀ (r : ℕ) (x : H),
          (fun p : S4 => J (Γ (((fun z : H => U z)^[r]) x)) p) =ᵐ[ν]
            fun p : S4 => G (Tpow r p (J x ((RotateInv^[r]) p)))) ∧
        (∀ (r : ℕ) (t : ℝ≥0), 0 < t →
          let tr := fun L : F →L[ℂ] F => LinearMap.trace ℂ F L.toLinearMap
          let twist := fun p : S4 => G.toLinearIsometry.toContinuousLinearMap.comp (Tpow r p)
          Integrable (fun p : S4 =>
            tr ((twist p).comp (K (t : ℝ) ((RotateInv^[r]) p) p))) ν ∧
          (∫ p : S4, tr ((twist p).comp (K (t : ℝ) ((RotateInv^[r]) p) p)) ∂ν) =
            -LinearMap.trace ℂ Vminus (ρ (Multiplicative.ofAdd (r : ZMod (2 * order)))) ∧
          (∫ p : S4, tr ((K (t : ℝ) p ((Rotate^[r]) p)).comp (twist ((Rotate^[r]) p))) ∂ν) =
            -LinearMap.trace ℂ Vminus (ρ (Multiplicative.ofAdd (r : ZMod (2 * order))))) ∧
        (∀ (t : ℝ≥0), 0 < t →
          let tr := fun L : F →L[ℂ] F => LinearMap.trace ℂ F L.toLinearMap
          let G' := G.toLinearIsometry.toContinuousLinearMap
          (∫ p : S4, tr (G'.comp (K (t : ℝ) p p)) ∂ν) =
            -(Module.finrank ℂ Vminus : ℂ) ∧
          (∫ p : S4, tr ((G'.comp (Tpow (2 * order) p)).comp
            (K (t : ℝ) ((RotateInv^[2 * order]) p) p)) ∂ν) =
            -(Module.finrank ℂ Vminus : ℂ) ∧
          (∫ p : S4, tr ((G'.comp (Tpow order p)).comp
            (K (t : ℝ) ((RotateInv^[order]) p) p)) ∂ν) =
            (Module.finrank ℂ Vminus : ℂ)) := by
  intro θ Rotate RotateInv F ν e C₀ m hC₀ hContinuousE hBound J hRead T hContinuousT hPhysicalU G hPhysicalGrade w k K
  have hCount : ∀ N : ℕ, Set.Finite {i : I | |ev i| ≤ (N : ℝ)} ∧
      ((Set.ncard {i : I | |ev i| ≤ (N : ℝ)} : ℕ) : ℝ) ≤ Ccount * ((N : ℝ) + 1) ^ 4 := by
    intro N
    simpa only [add_comm (1 : ℝ) (N : ℝ)] using hBand (N : ℝ) (Nat.cast_nonneg N)
  have hNativeCharacter := characterAtNativeIndex.{u,v} b U Γ HT
    (fun r => -LinearMap.trace ℂ Vminus (ρ (Multiplicative.ofAdd (r : ZMod (2 * order)))))
    (fun J f r t ht => (hCharacter J f r t ht).2)
  obtain ⟨Tpow, hZero, hSucc, hCont, hGrade, hTrace, hCocycle, hBranches⟩ :=
    S4CyclicSpectralDiagonalHasItsActualIdentityAndDeckBranches.the_same_cyclic_spectral_diagonal_has_its_actual_identity_and_deck_branches.{0,u}
      n I ev Ccount hCcount hCount e C₀ m hC₀ hContinuousE hBound H J b hRead
      order hOrder U Γ T G.toLinearIsometry.toContinuousLinearMap hContinuousT hPhysicalU
      hPhysicalGrade HT Vminus ρ (fun t _ i => hHT t i) hNativeCharacter
  refine ⟨Tpow, hZero, hSucc, hCont, hCocycle, hGrade, hTrace, ?_⟩
  intro t ht
  obtain ⟨hIdentity, hFull, hDeck⟩ := hBranches t ht
  exact ⟨hIdentity, hFull, hDeck hHalf⟩


set_option linter.unusedVariables false in
set_option linter.checkUnivs false in
private def CharacterAppliedPacket : DiagonalAppliedTelescope.{u,w} := fun E order =>
  letI := (plusRealPrebundle E).totalSpaceTopology
  letI := (minusRealPrebundle E).totalSpaceTopology
  letI := (plusRealPrebundle E).toFiberBundle
  letI := (minusRealPrebundle E).toFiberBundle
  letI := (plusRealPrebundle E).toVectorBundle
  letI := (minusRealPrebundle E).toVectorBundle
  letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
  letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
  fun liftPlus liftMinus gSP gSM =>
    let θ : ℝ := 2 * Real.pi / (order : ℝ)
    let Rotate := RoundS4CyclicGeometry.sphereRotate θ
    let RotateInv := RoundS4CyclicGeometry.sphereRotate (-θ)
    let VP := TwistedPlus E
    let VM := TwistedMinus E
    let SP := Quotient (roundL2SectionSetoid VP)
    let SM := Quotient (roundL2SectionSetoid VM)
    letI : NormedAddCommGroup SP := gSP
    letI : NormedAddCommGroup SM := gSM
    letI : TopologicalSpace SP := gSP.toMetricSpace.toUniformSpace.toTopologicalSpace
    letI : TopologicalSpace SM := gSM.toMetricSpace.toUniformSpace.toTopologicalSpace
    fun iSP iSM =>
      letI : InnerProductSpace ℂ SP := iSP
      letI : InnerProductSpace ℂ SM := iSM
      fun D core I b ev HT Γ Pker =>
        let H := WithLp 2 (SP × SM)
        let μ := S4RoundVolume.roundVolume
        let qsP := Quotient.mk (roundL2SectionSetoid VP)
        let qsM := Quotient.mk (roundL2SectionSetoid VM)
        show Prop from
(∃ (Vplus Vminus : Submodule ℂ H)
                (finitePlus : FiniteDimensional ℂ Vplus) (finiteMinus : FiniteDimensional ℂ Vminus),
                letI : FiniteDimensional ℂ Vplus := finitePlus
                letI : FiniteDimensional ℂ Vminus := finiteMinus
                (∀ x : H, x ∈ Vplus ↔ (x,0) ∈ D.graph ∧ Γ x = x) ∧
                (∀ x : H, x ∈ Vminus ↔ (x,0) ∈ D.graph ∧ Γ x = -x) ∧
                (∀ (x : H) (i : I), b.repr (Pker x) i = if ev i = 0 then b.repr x i else 0) ∧
                (∀ x : H, (Pker x,0) ∈ D.graph) ∧
                (∀ x : H, (x,0) ∈ D.graph → Pker x = x) ∧
                (∀ L : H →L[ℂ] H,
                  (∀ x y : H, (x,y) ∈ D.graph → (L x,L y) ∈ D.graph) →
                  (∀ x : H, L (Γ x) = Γ (L x)) →
                  ∃ (Lp : Vplus →ₗ[ℂ] Vplus) (Lm : Vminus →ₗ[ℂ] Vminus),
                    (∀ x : Vplus, (Lp x : H) = L (x : H)) ∧
                    (∀ x : Vminus, (Lm x : H) = L (x : H)) ∧
                    ∀ (J : Type v) (f : HilbertBasis J ℂ H),
                      (∀ t : ℝ≥0, 0 < t →
                        Summable (fun k : J => ‖inner ℂ (f k) (Γ (L (HT t (f k))))‖) ∧
                        (∑' k : J, inner ℂ (f k) (Γ (L (HT t (f k))))) =
                          LinearMap.trace ℂ Vplus Lp - LinearMap.trace ℂ Vminus Lm) ∧
                      Summable (fun k : J => ‖inner ℂ (f k) (Γ (L (Pker (f k))))‖) ∧
                      (∑' k : J, inner ℂ (f k) (Γ (L (Pker (f k))))) =
                        LinearMap.trace ℂ Vplus Lp - LinearMap.trace ℂ Vminus Lm) ∧
                (∀ x : Vplus, (x : H) = 0) ∧
                (∀ (ν : ℕ), 0 < ν → ∀ (U : H ≃ₗᵢ[ℂ] H) (core : Set (H × H)),
                  closure core = (D.graph : Set (H × H)) →
                  (∀ x y : H, (x,y) ∈ core → (U x,U y) ∈ core) →
                  (∀ x : H, U (Γ x) = Γ (U x)) →
                  (∀ x : H, ((fun z : H => U z)^[ν]) x = -x) →
                  ∃ ρ : Representation ℂ (Multiplicative (ZMod (2 * ν))) Vminus,
                    (∀ (r : ℕ) (x : Vminus),
                      (ρ (Multiplicative.ofAdd (r : ZMod (2 * ν))) x : H) =
                        ((fun z : H => U z)^[r]) (x : H)) ∧
                    (∀ (g : Multiplicative (ZMod (2 * ν))) (x y : Vminus),
                      inner ℂ (ρ g x) (ρ g y) = inner ℂ x y) ∧
                    (∀ x : Vminus, ρ (Multiplicative.ofAdd (ν : ZMod (2 * ν))) x = -x) ∧
                    LinearMap.trace ℂ Vminus (ρ (Multiplicative.ofAdd (ν : ZMod (2 * ν)))) =
                      -(Module.finrank ℂ Vminus : ℂ) ∧
                    ∀ (J : Type v) (f : HilbertBasis J ℂ H) (r : ℕ) (t : ℝ≥0), 0 < t →
                      Summable (fun k : J => ‖inner ℂ (f k)
                        (Γ (((fun z : H => U z)^[r]) (HT t (f k))))‖) ∧
                      (∑' k : J, inner ℂ (f k) (Γ (((fun z : H => U z)^[r]) (HT t (f k))))) =
                        -LinearMap.trace ℂ Vminus (ρ (Multiplicative.ofAdd (r : ZMod (2 * ν))))) ∧
              (let ν := μ;
                let RP := RoundL2Raw VP;
                let RM := RoundL2Raw VM;
                let qp := qsP;
                let qm := qsM;
                let ι := I;
            ∃ n : ℕ,
              let C := EuclideanSpace ℂ (Fin n);
              let F := EuclideanSpace ℂ (Fin (n+n));
              ∃ (IP : (p : S4) → VP p →ₗᵢ[ℂ] C) (IM : (p : S4) → VM p →ₗᵢ[ℂ] C)
                (JP : (p : S4) → C →ₗ[ℂ] VP p) (JM : (p : S4) → C →ₗ[ℂ] VM p)
                (PP PM : S4 → C →L[ℂ] C) (cP : Continuous PP)
                (bP : ∀ p y, ‖PP p y‖ ≤ ‖y‖) (cM : Continuous PM)
                (bM : ∀ p y, ‖PM p y‖ ≤ ‖y‖),
                let QP := roundL2FieldOperator n PP cP bP;
                let QM := roundL2FieldOperator n PM cM bM;
                let UP := LinearMap.range QP.toLinearMap;
                let UM := LinearMap.range QM.toLinearMap;
                ∃ (eP : SP ≃ UP) (eM : SM ≃ UM),
                  let encP : SP → Lp C 2 ν := fun s => (eP s).1;
                  let encM : SM → Lp C 2 ν := fun s => (eM s).1;
                  ∃ (LP : SP →ₗᵢ[ℂ] Lp C 2 ν) (LM : SM →ₗᵢ[ℂ] Lp C 2 ν)
                    (Xi : WithLp 2 (C × C) ≃ₗᵢ[ℂ] F) (J : H →ₗᵢ[ℂ] Lp F 2 ν)
                    (P : S4 → F →L[ℂ] F),
                    (∀ p (z : VP p), JP p (IP p z) = z) ∧
                    (∀ p (z : VM p), JM p (IM p z) = z) ∧
                    (∀ p y, PP p y = IP p (JP p y)) ∧
                    (∀ p y, PM p y = IM p (JM p y)) ∧
                    ContMDiff ((𝓡 4).prod 𝓘(ℝ, TensorModel)) 𝓘(ℝ, C) ∞
                      (fun q : Bundle.TotalSpace TensorModel VP => IP q.proj q.snd) ∧
                    ContMDiff ((𝓡 4).prod 𝓘(ℝ, TensorModel)) 𝓘(ℝ, C) ∞
                      (fun q : Bundle.TotalSpace TensorModel VM => IM q.proj q.snd) ∧
                    ContMDiff ((𝓡 4).prod 𝓘(ℝ, C)) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
                      (fun y : S4 × C => Bundle.TotalSpace.mk' TensorModel y.1 (JP y.1 y.2)) ∧
                    ContMDiff ((𝓡 4).prod 𝓘(ℝ, C)) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
                      (fun y : S4 × C => Bundle.TotalSpace.mk' TensorModel y.1 (JM y.1 y.2)) ∧
                    (∀ s : RP, (fun p : S4 => encP (qp s) p) =ᵐ[ν] fun p : S4 => IP p (s.1 p)) ∧
                    (∀ s : RM, (fun p : S4 => encM (qm s) p) =ᵐ[ν] fun p : S4 => IM p (s.1 p)) ∧
                    (∀ p (y z : C), P p (Xi (WithLp.toLp 2 (y,z))) = Xi (WithLp.toLp 2 (PP p y,PM p z))) ∧
                    (∀ p (y z : F), inner ℂ (P p y) z = inner ℂ y (P p z)) ∧
                    (∀ p (y : F), P p (P p y) = P p y) ∧
                    (∀ p (s : VP p) (t : VM p),
                      P p (Xi (WithLp.toLp 2 (IP p s,IM p t))) = Xi (WithLp.toLp 2 (IP p s,IM p t))) ∧
                    (∀ x, LP x = encP x) ∧ (∀ x, LM x = encM x) ∧
                    (∀ (x y : C) (i : Fin n), Xi (WithLp.toLp 2 (x,y)) (Fin.castAdd n i) = x i) ∧
                    (∀ (x y : C) (i : Fin n), Xi (WithLp.toLp 2 (x,y)) (Fin.natAdd n i) = y i) ∧
                    (∀ x : H, (fun p : S4 => J x p) =ᵐ[ν]
                      fun p : S4 => Xi (WithLp.toLp 2 (LP (WithLp.ofLp x).1 p, LM (WithLp.ofLp x).2 p))) ∧
                    (∀ (s : RP) (t : RM), (fun p : S4 => J (WithLp.toLp 2 (qp s, qm t) : H) p) =ᵐ[ν]
                      fun p : S4 => Xi (WithLp.toLp 2 (IP p (s.1 p), IM p (t.1 p)))) ∧
                    (∀ s t : RP, ∃ r : RP, qp r = qp s + qp t ∧ ∀ᵐ p ∂ν, r.1 p = s.1 p + t.1 p) ∧
                    (∀ (a : ℂ) (s : RP), ∃ r : RP, qp r = a • qp s ∧ ∀ᵐ p ∂ν, r.1 p = a • s.1 p) ∧
                    (∀ s t : RM, ∃ r : RM, qm r = qm s + qm t ∧ ∀ᵐ p ∂ν, r.1 p = s.1 p + t.1 p) ∧
                    (∀ (a : ℂ) (s : RM), ∃ r : RM, qm r = a • qm s ∧ ∀ᵐ p ∂ν, r.1 p = a • s.1 p) ∧
                    (∃ (UP : SP ≃ₗᵢ[ℂ] SP) (UM : SM ≃ₗᵢ[ℂ] SM)
                      (U : H ≃ₗᵢ[ℂ] H) (T : S4 → F →L[ℂ] F),
                      (∀ s : RP, ∃ t : RP, UP (qp s) = qp t ∧ ∀ p, t.1 (Rotate p) = liftPlus p (s.1 p)) ∧
                      (∀ s : RP, ∃ t : RP, UP.symm (qp s) = qp t ∧ ∀ p, t.1 p = (liftPlus p).symm (s.1 (Rotate p))) ∧
                      (∀ s : RM, ∃ t : RM, UM (qm s) = qm t ∧ ∀ p, t.1 (Rotate p) = liftMinus p (s.1 p)) ∧
                      (∀ s : RM, ∃ t : RM, UM.symm (qm s) = qm t ∧ ∀ p, t.1 p = (liftMinus p).symm (s.1 (Rotate p))) ∧
                      (∀ x : H, WithLp.ofLp (U x) = (UP (WithLp.ofLp x).1, UM (WithLp.ofLp x).2)) ∧
                      (∀ x : H, U (Γ x) = Γ (U x)) ∧
                      (∀ x : H, (fun z : H => U z)^[order] x = -x) ∧
                      (fun z : H => U z)^[2 * order] = id ∧
                      (∀ x y : H, (x,y) ∈ core → (U x,U y) ∈ core) ∧
                      (∀ x y : H, (x,y) ∈ D.graph ↔ (U x,U y) ∈ D.graph) ∧
                      Continuous Rotate ∧ Continuous RotateInv ∧
                      (∀ p, RotateInv (Rotate p) = p) ∧ MeasurePreserving Rotate ν ν ∧ Continuous T ∧
                      (∀ (p : S4) (y z : C),
                        T (Rotate p) (Xi (WithLp.toLp 2 (y,z))) =
                          Xi (WithLp.toLp 2
                            (IP (Rotate p) (liftPlus p (JP p y)), IM (Rotate p) (liftMinus p (JM p z))))) ∧
                      (∀ f : H, (fun p : S4 => J (U f) p) =ᵐ[ν]
                        fun p : S4 => T p (J f (RotateInv p))) ∧
                      ∃ ρ : Representation ℂ (Multiplicative (ZMod (2 * order))) Vminus,
                        (∀ (r : ℕ) (x : Vminus),
                          (ρ (Multiplicative.ofAdd (r : ZMod (2 * order))) x : H) =
                            ((fun z : H => U z)^[r]) (x : H)) ∧
                        (∀ (g : Multiplicative (ZMod (2 * order))) (x y : Vminus),
                          inner ℂ (ρ g x) (ρ g y) = inner ℂ x y) ∧
                        (∀ x : Vminus, ρ (Multiplicative.ofAdd (order : ZMod (2 * order))) x = -x) ∧
                        LinearMap.trace ℂ Vminus (ρ (Multiplicative.ofAdd (order : ZMod (2 * order)))) =
                          -(Module.finrank ℂ Vminus : ℂ) ∧
                        ∀ (Ibasis : Type v) (f : HilbertBasis Ibasis ℂ H) (r : ℕ) (t : ℝ≥0), 0 < t →
                          Summable (fun k : Ibasis => ‖inner ℂ (f k)
                            (Γ (((fun z : H => U z)^[r]) (HT t (f k))))‖) ∧
                          (∑' k : Ibasis, inner ℂ (f k) (Γ (((fun z : H => U z)^[r]) (HT t (f k))))) =
                            -LinearMap.trace ℂ Vminus (ρ (Multiplicative.ofAdd (r : ZMod (2 * order))))) ∧
                    ∃ (σP : ι → (y : S4) → VP y) (σM : ι → (y : S4) → VM y)
                      (C₀ : ℝ) (m : ℕ),
                      let e : ι → S4 → F := fun j y =>
                        Xi (WithLp.toLp 2 (IP y (σP j y),IM y (σM j y)));
                      let w := fun (t : ℝ) (j : ι) => Real.exp (-t * (ev j) ^ 2);
                      let k := fun (t : ℝ) (x y : S4) (j : ι) =>
                        ((w t j : ℂ)) • (innerSL ℂ (e j y)).smulRight (e j x);
                      let K := fun (t : ℝ) (x y : S4) => ∑' j, k t x y j;
                      letI : BorelSpace S4 := S4RoundVolume.borelSpace;
                      letI : IsFiniteMeasure ν := S4OutwardRoundVolumeMeasure.roundVolume_finite_open_positive.1;
                      0 ≤ C₀ ∧
                      (∀ j, ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
                        (fun y : S4 => Bundle.TotalSpace.mk' TensorModel (E := VP) y (σP j y))) ∧
                      (∀ j, ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
                        (fun y : S4 => Bundle.TotalSpace.mk' TensorModel (E := VM) y (σM j y))) ∧
                      (∀ j, ContMDiff (𝓡 4) 𝓘(ℝ, F) ∞ (e j)) ∧
                      (∀ j, Continuous (e j)) ∧
                      (∀ j, (fun y : S4 => J (b j) y) =ᵐ[ν] e j) ∧
                      (∀ j y, ‖e j y‖ ≤ C₀ * (1 + |ev j|) ^ m) ∧
                      (∀ j y, P y (e j y) = e j y) ∧
                      (∀ τ : ℝ, 0 < τ →
                        Summable (fun j : ι => C₀ ^ 2 * (1 + |ev j|) ^ (2 * m) * w τ j) ∧
                        ∀ (t : ℝ) (x y : S4), τ ≤ t →
                          (∀ j, ‖k t x y j‖ ≤ C₀ ^ 2 * (1 + |ev j|) ^ (2 * m) * w τ j) ∧
                          Summable (k t x y) ∧
                          ‖K t x y‖ ≤ ∑' j, C₀ ^ 2 * (1 + |ev j|) ^ (2 * m) * w τ j) ∧
                      ContinuousOn (fun z : ℝ × (S4 × S4) => K z.1 z.2.1 z.2.2)
                        {z : ℝ × (S4 × S4) | 0 < z.1} ∧
                      (∀ (t : ℝ), 0 < t → ∀ (x y : S4),
                        (P x).comp ((K t x y).comp (P y)) = K t x y) ∧
                      (∀ (t : ℝ), 0 < t → ∀ f : H,
                        ∃ U : ContinuousMap S4 F,
                          (∀ x : S4,
                            Integrable (fun y : S4 => K t x y (J f y)) ν ∧
                            U x = (∫ y : S4, K t x y (J f y) ∂ν) ∧
                            U x = ∑' j, (((w t j : ℂ)) * inner ℂ (b j) f) • e j x) ∧
                          ContinuousMap.toLp 2 ν ℂ U = J (HT t.toNNReal f)) ∧
                      ∃ G : F ≃ₗᵢ[ℂ] F,
                        (∀ (a b : C), G (Xi (WithLp.toLp 2 (a,b))) = Xi (WithLp.toLp 2 (a,-b))) ∧
                        (∀ z : F, G (G z) = z) ∧
                        (∀ (p : S4) (z : F), G (P p z) = P p (G z)) ∧
                        (∀ z : H, (fun p : S4 => J (Γ z) p) =ᵐ[ν] fun p : S4 => G (J z p))))

set_option maxHeartbeats 15000000 in
private theorem extendCharacterPacket :
  ∀ (E : ASDSectors.NativeSU2Bundle.{u} S4) (order : ℕ), 0 < order →
    letI := (plusRealPrebundle E).totalSpaceTopology
    letI := (minusRealPrebundle E).totalSpaceTopology
    letI := (plusRealPrebundle E).toFiberBundle
    letI := (minusRealPrebundle E).toFiberBundle
    letI := (plusRealPrebundle E).toVectorBundle
    letI := (minusRealPrebundle E).toVectorBundle
    letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
    letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
    let θ : ℝ := 2 * Real.pi / (order : ℝ)
    let Rotate := RoundS4CyclicGeometry.sphereRotate θ
    let VP := TwistedPlus E
    let VM := TwistedMinus E
    let SP := Quotient (roundL2SectionSetoid VP)
    let SM := Quotient (roundL2SectionSetoid VM)
    ∀ (liftPlus : (p : S4) → VP p ≃ₗᵢ[ℂ] VP (Rotate p))
      (liftMinus : (p : S4) → VM p ≃ₗᵢ[ℂ] VM (Rotate p))
      (gSP : NormedAddCommGroup SP) (gSM : NormedAddCommGroup SM),
      letI : NormedAddCommGroup SP := gSP
      letI : NormedAddCommGroup SM := gSM
      letI : TopologicalSpace SP := gSP.toMetricSpace.toUniformSpace.toTopologicalSpace
      letI : TopologicalSpace SM := gSM.toMetricSpace.toUniformSpace.toTopologicalSpace
      ∀ (iSP : InnerProductSpace ℂ SP) (iSM : InnerProductSpace ℂ SM),
        letI : InnerProductSpace ℂ SP := iSP
        letI : InnerProductSpace ℂ SM := iSM
        let H := WithLp 2 (SP × SM)
        ∀ (D : H →ₗ.[ℂ] H) (core : Set (H × H)) (I : Type)
          (b : HilbertBasis I ℂ H) (ev : I → ℝ) (HT : ℝ≥0 → H →L[ℂ] H)
          (Γ : H ≃ₗᵢ[ℂ] H) (Pker : H →L[ℂ] H)
          (_ : CompleteSpace SP) (_ : CompleteSpace SM)
          (_ : Countable I) (Ccount : ℝ), 0 ≤ Ccount →
          (∀ Λ : ℝ, 0 ≤ Λ →
            let band : Set I := {i | |ev i| ≤ Λ};
            band.Finite ∧ (band.ncard : ℝ) ≤ Ccount * (1 + Λ) ^ 4) →
          (∀ (t : ℝ≥0) (i : I), HT t (b i) =
            (Real.exp (-(t : ℝ) * (ev i) ^ 2) : ℂ) • b i) →
          CharacterAppliedPacket.{u,v,0} E order liftPlus liftMinus gSP gSM iSP iSM
            D core I b ev HT Γ Pker →
          DiagonalAppliedPacket.{u,v,0} E order liftPlus liftMinus gSP gSM iSP iSM
            D core I b ev HT Γ Pker := by
  intro E order hOrder
  letI := (plusRealPrebundle E).totalSpaceTopology
  letI := (minusRealPrebundle E).totalSpaceTopology
  letI := (plusRealPrebundle E).toFiberBundle
  letI := (minusRealPrebundle E).toFiberBundle
  letI := (plusRealPrebundle E).toVectorBundle
  letI := (minusRealPrebundle E).toVectorBundle
  letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
  letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
  intro θ Rotate VP VM SP SM liftPlus liftMinus gSP gSM
  letI : NormedAddCommGroup SP := gSP
  letI : NormedAddCommGroup SM := gSM
  letI : TopologicalSpace SP := gSP.toMetricSpace.toUniformSpace.toTopologicalSpace
  letI : TopologicalSpace SM := gSM.toMetricSpace.toUniformSpace.toTopologicalSpace
  intro iSP iSM
  letI : InnerProductSpace ℂ SP := iSP
  letI : InnerProductSpace ℂ SM := iSM
  intro H D core I b ev HT Γ Pker completeP completeM countableI Ccount hCcount hBand hHT hPacket
  letI : CompleteSpace SP := completeP
  letI : CompleteSpace SM := completeM
  letI : Countable I := countableI
  obtain ⟨Vplus, Vminus, finitePlus, finiteMinus, hPlus, hMinus, hKernelCoeff, hKernelGraph,
    hKernelFixed, hSupertrace, hPlusZero, hCallback, hGeometry⟩ := hPacket
  letI : FiniteDimensional ℂ Vminus := finiteMinus
  refine ⟨Vplus, Vminus, finitePlus, finiteMinus, hPlus, hMinus, hKernelCoeff, hKernelGraph,
    hKernelFixed, hSupertrace, hPlusZero, hCallback, ?_⟩
  obtain ⟨nCoord, IP, IM, JP, JM, PP, PM, hContinuousPP, hBoundPP, hContinuousPM, hBoundPM,
    eP, eM, LP, LM, Xi, J, P, hIPInverse, hIMInverse, hPPValue, hPMValue,
    hSmoothIP, hSmoothIM, hSmoothJP, hSmoothJM, hEncodeP, hEncodeM,
    hPValue, hPAdjoint, hPIdem, hPImage, hLP, hLM, hXiP, hXiM, hJ, hJSections,
    hAddP, hSmulP, hAddM, hSmulM, hActualAction, hCoordinateHeat⟩ := hGeometry
  refine ⟨nCoord, IP, IM, JP, JM, PP, PM, hContinuousPP, hBoundPP, hContinuousPM, hBoundPM,
    eP, eM, LP, LM, Xi, J, P, hIPInverse, hIMInverse, hPPValue, hPMValue,
    hSmoothIP, hSmoothIM, hSmoothJP, hSmoothJM, hEncodeP, hEncodeM,
    hPValue, hPAdjoint, hPIdem, hPImage, hLP, hLM, hXiP, hXiM, hJ, hJSections,
    hAddP, hSmulP, hAddM, hSmulM, ?_⟩
  obtain ⟨UP, UM, U, T, hUP, hUPInv, hUM, hUMInv, hUBlock, hUGrade, hUHalfPower,
    hUFullPower, hUCore, hUGraph, hRotate, hRotateInv, hInverse, hMeasure, hTContinuous,
    hTValue, hUCovariance, ρ, hRepresentation, hUnitary, hDeckAction, hHalfTrace,
    hCharacter⟩ := hActualAction
  refine ⟨UP, UM, U, T, hUP, hUPInv, hUM, hUMInv, hUBlock, hUGrade, hUHalfPower,
    hUFullPower, hUCore, hUGraph, hRotate, hRotateInv, hInverse, hMeasure, hTContinuous,
    hTValue, hUCovariance, ρ, hRepresentation, hUnitary, hDeckAction, hHalfTrace, ?_⟩
  intro Ibasis f r t ht
  obtain ⟨hSummable, hTrace⟩ := hCharacter Ibasis f r t ht
  refine ⟨hSummable, hTrace, ?_⟩
  obtain ⟨σP, σM, C₀, m, hC₀, hSmoothP, hSmoothM, hSmoothE, hContinuousE, hRead, hBound,
    hImage, hMajorant, hContinuousK, hProjectK, hHeat, G, hGBlock, hGInv, hGProject,
    hGrade⟩ := hCoordinateHeat
  refine ⟨σP, σM, C₀, m, hC₀, hSmoothP, hSmoothM, hSmoothE, hContinuousE, hRead, hBound,
    hImage, hMajorant, hContinuousK, hProjectK, hHeat, G, hGBlock, hGInv, hGProject,
    hGrade, ?_⟩
  exact diagonalOfReturnedAction.{u,v} (nCoord + nCoord) order hOrder b ev Ccount hCcount
    hBand HT hHT U Γ Vminus ρ hHalfTrace hCharacter
    (fun j p => Xi (WithLp.toLp 2 (IP p (σP j p), IM p (σM j p)))) C₀ m hC₀
    hContinuousE hBound J hRead T hTContinuous hUCovariance G hGrade


private theorem mapAnd2 {P1 P2 A B : Prop} (f : A → B) :
    (P1 ∧ P2 ∧ A) → (P1 ∧ P2 ∧ B) :=
  And.imp_right (And.imp_right f)

private theorem mapAnd3 {P1 P2 P3 A B : Prop} (f : A → B) :
    (P1 ∧ P2 ∧ P3 ∧ A) → (P1 ∧ P2 ∧ P3 ∧ B) :=
  And.imp_right (And.imp_right (And.imp_right f))

private theorem mapAnd4 {P1 P2 P3 P4 A B : Prop} (f : A → B) :
    (P1 ∧ P2 ∧ P3 ∧ P4 ∧ A) → (P1 ∧ P2 ∧ P3 ∧ P4 ∧ B) :=
  And.imp_right (And.imp_right (And.imp_right (And.imp_right f)))

private theorem mapAnd5 {P1 P2 P3 P4 P5 A B : Prop} (f : A → B) :
    (P1 ∧ P2 ∧ P3 ∧ P4 ∧ P5 ∧ A) → (P1 ∧ P2 ∧ P3 ∧ P4 ∧ P5 ∧ B) :=
  And.imp_right (And.imp_right (And.imp_right (And.imp_right (And.imp_right f))))

private theorem mapAnd6 {P1 P2 P3 P4 P5 P6 A B : Prop} (f : A → B) :
    (P1 ∧ P2 ∧ P3 ∧ P4 ∧ P5 ∧ P6 ∧ A) → (P1 ∧ P2 ∧ P3 ∧ P4 ∧ P5 ∧ P6 ∧ B) :=
  And.imp_right (And.imp_right (And.imp_right (And.imp_right (And.imp_right (And.imp_right f)))))

private theorem mapAnd10 {P1 P2 P3 P4 P5 P6 P7 P8 P9 P10 A B : Prop} (f : A → B) :
    (P1 ∧ P2 ∧ P3 ∧ P4 ∧ P5 ∧ P6 ∧ P7 ∧ P8 ∧ P9 ∧ P10 ∧ A) → (P1 ∧ P2 ∧ P3 ∧ P4 ∧ P5 ∧ P6 ∧ P7 ∧ P8 ∧ P9 ∧ P10 ∧ B) :=
  And.imp_right (And.imp_right (And.imp_right (And.imp_right (And.imp_right (And.imp_right (And.imp_right (And.imp_right (And.imp_right (And.imp_right f)))))))))

private theorem mapAnd11 {P1 P2 P3 P4 P5 P6 P7 P8 P9 P10 P11 A B : Prop} (f : A → B) :
    (P1 ∧ P2 ∧ P3 ∧ P4 ∧ P5 ∧ P6 ∧ P7 ∧ P8 ∧ P9 ∧ P10 ∧ P11 ∧ A) → (P1 ∧ P2 ∧ P3 ∧ P4 ∧ P5 ∧ P6 ∧ P7 ∧ P8 ∧ P9 ∧ P10 ∧ P11 ∧ B) :=
  And.imp_right (And.imp_right (And.imp_right (And.imp_right (And.imp_right (And.imp_right (And.imp_right (And.imp_right (And.imp_right (And.imp_right (And.imp_right f))))))))))

private theorem mapAnd14 {P1 P2 P3 P4 P5 P6 P7 P8 P9 P10 P11 P12 P13 P14 A B : Prop} (f : A → B) :
    (P1 ∧ P2 ∧ P3 ∧ P4 ∧ P5 ∧ P6 ∧ P7 ∧ P8 ∧ P9 ∧ P10 ∧ P11 ∧ P12 ∧ P13 ∧ P14 ∧ A) → (P1 ∧ P2 ∧ P3 ∧ P4 ∧ P5 ∧ P6 ∧ P7 ∧ P8 ∧ P9 ∧ P10 ∧ P11 ∧ P12 ∧ P13 ∧ P14 ∧ B) :=
  And.imp_right (And.imp_right (And.imp_right (And.imp_right (And.imp_right (And.imp_right (And.imp_right (And.imp_right (And.imp_right (And.imp_right (And.imp_right (And.imp_right (And.imp_right (And.imp_right f)))))))))))))

private theorem mapAnd18 {P1 P2 P3 P4 P5 P6 P7 P8 P9 P10 P11 P12 P13 P14 P15 P16 P17 P18 A B : Prop} (f : A → B) :
    (P1 ∧ P2 ∧ P3 ∧ P4 ∧ P5 ∧ P6 ∧ P7 ∧ P8 ∧ P9 ∧ P10 ∧ P11 ∧ P12 ∧ P13 ∧ P14 ∧ P15 ∧ P16 ∧ P17 ∧ P18 ∧ A) → (P1 ∧ P2 ∧ P3 ∧ P4 ∧ P5 ∧ P6 ∧ P7 ∧ P8 ∧ P9 ∧ P10 ∧ P11 ∧ P12 ∧ P13 ∧ P14 ∧ P15 ∧ P16 ∧ P17 ∧ P18 ∧ B) :=
  And.imp_right (And.imp_right (And.imp_right (And.imp_right (And.imp_right (And.imp_right (And.imp_right (And.imp_right (And.imp_right (And.imp_right (And.imp_right (And.imp_right (And.imp_right (And.imp_right (And.imp_right (And.imp_right (And.imp_right (And.imp_right f)))))))))))))))))

private theorem mapExists2
    {X1 : Sort*}
    {X2 : ∀ (_x1 : X1), Sort*}
    {A B : ∀ (x1 : X1) (_x2 : X2 x1), Prop}
    (f : ∀ (x1 : X1) (x2 : X2 x1), A x1 x2 → B x1 x2) :
    (∃ x1 x2, A x1 x2) → (∃ x1 x2, B x1 x2) :=
  Exists.imp (fun x1 => Exists.imp (f x1))

private theorem mapExists3
    {X1 : Sort*}
    {X2 : ∀ (_x1 : X1), Sort*}
    {X3 : ∀ (x1 : X1) (_x2 : X2 x1), Sort*}
    {A B : ∀ (x1 : X1) (x2 : X2 x1) (_x3 : X3 x1 x2), Prop}
    (f : ∀ (x1 : X1) (x2 : X2 x1) (x3 : X3 x1 x2), A x1 x2 x3 → B x1 x2 x3) :
    (∃ x1 x2 x3, A x1 x2 x3) → (∃ x1 x2 x3, B x1 x2 x3) :=
  Exists.imp (fun x1 => Exists.imp (fun x2 => Exists.imp (f x1 x2)))

private theorem mapExists4
    {X1 : Sort*}
    {X2 : ∀ (_x1 : X1), Sort*}
    {X3 : ∀ (x1 : X1) (_x2 : X2 x1), Sort*}
    {X4 : ∀ (x1 : X1) (x2 : X2 x1) (_x3 : X3 x1 x2), Sort*}
    {A B : ∀ (x1 : X1) (x2 : X2 x1) (x3 : X3 x1 x2) (_x4 : X4 x1 x2 x3), Prop}
    (f : ∀ (x1 : X1) (x2 : X2 x1) (x3 : X3 x1 x2) (x4 : X4 x1 x2 x3), A x1 x2 x3 x4 → B x1 x2 x3 x4) :
    (∃ x1 x2 x3 x4, A x1 x2 x3 x4) → (∃ x1 x2 x3 x4, B x1 x2 x3 x4) :=
  Exists.imp (fun x1 => Exists.imp (fun x2 => Exists.imp (fun x3 => Exists.imp (f x1 x2 x3))))

private theorem mapExists6
    {X1 : Sort*}
    {X2 : ∀ (_x1 : X1), Sort*}
    {X3 : ∀ (x1 : X1) (_x2 : X2 x1), Sort*}
    {X4 : ∀ (x1 : X1) (x2 : X2 x1) (_x3 : X3 x1 x2), Sort*}
    {X5 : ∀ (x1 : X1) (x2 : X2 x1) (x3 : X3 x1 x2) (_x4 : X4 x1 x2 x3), Sort*}
    {X6 : ∀ (x1 : X1) (x2 : X2 x1) (x3 : X3 x1 x2) (x4 : X4 x1 x2 x3) (_x5 : X5 x1 x2 x3 x4), Sort*}
    {A B : ∀ (x1 : X1) (x2 : X2 x1) (x3 : X3 x1 x2) (x4 : X4 x1 x2 x3) (x5 : X5 x1 x2 x3 x4) (_x6 : X6 x1 x2 x3 x4 x5), Prop}
    (f : ∀ (x1 : X1) (x2 : X2 x1) (x3 : X3 x1 x2) (x4 : X4 x1 x2 x3) (x5 : X5 x1 x2 x3 x4) (x6 : X6 x1 x2 x3 x4 x5), A x1 x2 x3 x4 x5 x6 → B x1 x2 x3 x4 x5 x6) :
    (∃ x1 x2 x3 x4 x5 x6, A x1 x2 x3 x4 x5 x6) → (∃ x1 x2 x3 x4 x5 x6, B x1 x2 x3 x4 x5 x6) :=
  Exists.imp (fun x1 => Exists.imp (fun x2 => Exists.imp (fun x3 => Exists.imp (fun x4 => Exists.imp (fun x5 => Exists.imp (f x1 x2 x3 x4 x5))))))

private theorem mapExists9
    {X1 : Sort*}
    {X2 : ∀ (_x1 : X1), Sort*}
    {X3 : ∀ (x1 : X1) (_x2 : X2 x1), Sort*}
    {X4 : ∀ (x1 : X1) (x2 : X2 x1) (_x3 : X3 x1 x2), Sort*}
    {X5 : ∀ (x1 : X1) (x2 : X2 x1) (x3 : X3 x1 x2) (_x4 : X4 x1 x2 x3), Sort*}
    {X6 : ∀ (x1 : X1) (x2 : X2 x1) (x3 : X3 x1 x2) (x4 : X4 x1 x2 x3) (_x5 : X5 x1 x2 x3 x4), Sort*}
    {X7 : ∀ (x1 : X1) (x2 : X2 x1) (x3 : X3 x1 x2) (x4 : X4 x1 x2 x3) (x5 : X5 x1 x2 x3 x4) (_x6 : X6 x1 x2 x3 x4 x5), Sort*}
    {X8 : ∀ (x1 : X1) (x2 : X2 x1) (x3 : X3 x1 x2) (x4 : X4 x1 x2 x3) (x5 : X5 x1 x2 x3 x4) (x6 : X6 x1 x2 x3 x4 x5) (_x7 : X7 x1 x2 x3 x4 x5 x6), Sort*}
    {X9 : ∀ (x1 : X1) (x2 : X2 x1) (x3 : X3 x1 x2) (x4 : X4 x1 x2 x3) (x5 : X5 x1 x2 x3 x4) (x6 : X6 x1 x2 x3 x4 x5) (x7 : X7 x1 x2 x3 x4 x5 x6) (_x8 : X8 x1 x2 x3 x4 x5 x6 x7), Sort*}
    {A B : ∀ (x1 : X1) (x2 : X2 x1) (x3 : X3 x1 x2) (x4 : X4 x1 x2 x3) (x5 : X5 x1 x2 x3 x4) (x6 : X6 x1 x2 x3 x4 x5) (x7 : X7 x1 x2 x3 x4 x5 x6) (x8 : X8 x1 x2 x3 x4 x5 x6 x7) (_x9 : X9 x1 x2 x3 x4 x5 x6 x7 x8), Prop}
    (f : ∀ (x1 : X1) (x2 : X2 x1) (x3 : X3 x1 x2) (x4 : X4 x1 x2 x3) (x5 : X5 x1 x2 x3 x4) (x6 : X6 x1 x2 x3 x4 x5) (x7 : X7 x1 x2 x3 x4 x5 x6) (x8 : X8 x1 x2 x3 x4 x5 x6 x7) (x9 : X9 x1 x2 x3 x4 x5 x6 x7 x8), A x1 x2 x3 x4 x5 x6 x7 x8 x9 → B x1 x2 x3 x4 x5 x6 x7 x8 x9) :
    (∃ x1 x2 x3 x4 x5 x6 x7 x8 x9, A x1 x2 x3 x4 x5 x6 x7 x8 x9) → (∃ x1 x2 x3 x4 x5 x6 x7 x8 x9, B x1 x2 x3 x4 x5 x6 x7 x8 x9) :=
  Exists.imp (fun x1 => Exists.imp (fun x2 => Exists.imp (fun x3 => Exists.imp (fun x4 => Exists.imp (fun x5 => Exists.imp (fun x6 => Exists.imp (fun x7 => Exists.imp (fun x8 => Exists.imp (f x1 x2 x3 x4 x5 x6 x7 x8)))))))))

private theorem mapAndUsingLeft {P A B : Prop} (f : P → A → B) : P ∧ A → P ∧ B :=
  fun h => ⟨h.1, f h.1 h.2⟩



set_option maxHeartbeats 15000000 in
theorem the_same_native_cyclic_character_supplies_its_actual_spectral_diagonal :
    ExpectedWholeB2495.{u,v} := by
  intro E A
  letI := (plusRealPrebundle E).totalSpaceTopology
  letI := (minusRealPrebundle E).totalSpaceTopology
  letI := (plusRealPrebundle E).toFiberBundle
  letI := (minusRealPrebundle E).toFiberBundle
  letI := (plusRealPrebundle E).toVectorBundle
  letI := (minusRealPrebundle E).toVectorBundle
  letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
  letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
  intro hA hComplex hMetric hASD order hOrder θ Rotate RotateInv SmoothFund d liftPlus liftMinus
    F₀ TPᵣ TMᵣ hTotal hCovariance hPurePlus hPureMinus hHalfPlus hHalfMinus hFullPlus hFullMinus
  have hCombined :=
    @S4SameNativeGeometricCyclicActionHasItsActualHeatCharacter.the_same_native_geometric_cyclic_action_has_its_actual_heat_character.{u,v}
      E A hA hComplex hMetric hASD order hOrder d liftPlus liftMinus hTotal hCovariance
      hPurePlus hPureMinus hHalfPlus hHalfMinus hFullPlus hFullMinus
  intro VP VM SP SM JP JM DP DM μ X
  refine mapExists9 ?_ hCombined
  intro n gSP gSM gJP gJM iSP iSM iJP iJM hMeasured
  letI : NormedAddCommGroup SP := gSP
  letI : NormedAddCommGroup SM := gSM
  letI : NormedAddCommGroup JP := gJP
  letI : NormedAddCommGroup JM := gJM
  letI : TopologicalSpace SP := gSP.toMetricSpace.toUniformSpace.toTopologicalSpace
  letI : TopologicalSpace SM := gSM.toMetricSpace.toUniformSpace.toTopologicalSpace
  letI : TopologicalSpace JP := gJP.toMetricSpace.toUniformSpace.toTopologicalSpace
  letI : TopologicalSpace JM := gJM.toMetricSpace.toUniformSpace.toTopologicalSpace
  letI : InnerProductSpace ℂ SP := iSP
  letI : InnerProductSpace ℂ SM := iSM
  letI : InnerProductSpace ℂ JP := iJP
  letI : InnerProductSpace ℂ JM := iJM
  refine mapAnd4 ?_ hMeasured
  intro hMeasurements
  refine mapExists6 ?_ hMeasurements
  intro IP IM encP encM evP evM hMeasurements
  refine mapAnd18 ?_ hMeasurements
  intro hContraction
  refine mapExists2 ?_ hContraction
  intro CP CM hContraction
  refine mapAnd4 ?_ hContraction
  intro hOperators
  refine mapExists4 ?_ hOperators
  intro FP FM TP TM hOperators
  refine mapAnd14 ?_ hOperators
  intro hInclusion
  refine mapExists2 ?_ hInclusion
  intro iP iM hInclusion
  refine mapAnd10 ?_ hInclusion
  intro hAdjointFredholm
  refine mapExists2 ?_ hAdjointFredholm
  intro completeP completeM hAdjointFredholm
  letI : CompleteSpace SP := completeP
  letI : CompleteSpace SM := completeM
  refine mapAnd3 ?_ hAdjointFredholm
  intro hBlock
  refine mapExists3 ?_ hBlock
  intro D i AF hBlock
  refine mapAnd6 ?_ hBlock
  intro hRemainder
  refine mapAndUsingLeft ?_ hRemainder
  intro hSmoothCore hRemainder
  refine mapAnd2 ?_ hRemainder
  intro hGraphAndResolvents
  refine Exists.imp ?_ hGraphAndResolvents
  intro e hGraphAndResolvents
  refine mapAnd4 ?_ hGraphAndResolvents
  intro hSpectral
  refine mapExists4 ?_ hSpectral
  intro SPlus SMinus RPlus RMinus hSpectral
  refine mapAnd11 ?_ hSpectral
  intro hSpectral
  refine mapAndUsingLeft ?_ hSpectral
  intro hCountable hSpectral
  refine And.imp_right ?_ hSpectral
  intro hSpectral
  refine mapExists2 ?_ hSpectral
  intro b ev hCount
  refine And.imp_right ?_ hCount
  intro hCount
  refine mapExists4 ?_ hCount
  intro nAtlas C₀ Ccount approx hCount
  refine mapAndUsingLeft ?_ hCount
  intro _ hCount
  refine mapAndUsingLeft ?_ hCount
  intro hCcount hCount
  refine mapAnd3 ?_ hCount
  intro hCount
  refine mapAndUsingLeft ?_ hCount
  intro hBand hCount
  refine mapAnd3 ?_ hCount
  intro hHeat
  refine mapExists2 ?_ hHeat
  intro P HT hHeat
  refine mapAnd6 ?_ hHeat
  intro hHeat
  refine mapAndUsingLeft ?_ hHeat
  intro hHT hHeat
  refine mapAnd6 ?_ hHeat
  intro hTrace
  refine Exists.imp ?_ hTrace
  intro Pker hTrace
  refine mapAnd4 ?_ hTrace
  intro hPaired
  refine Exists.imp ?_ hPaired
  intro Γ hPaired
  refine mapAnd5 ?_ hPaired
  intro hPaired
  exact @extendCharacterPacket.{u,v} E order hOrder liftPlus liftMinus gSP gSM iSP iSM
    D _ _ b ev HT Γ Pker completeP completeM hCountable Ccount hCcount hBand hHT hPaired

end KnotHolonomy.ProofExecution20261113.S4SameNativeCyclicCharacterSuppliesItsActualSpectralDiagonal
