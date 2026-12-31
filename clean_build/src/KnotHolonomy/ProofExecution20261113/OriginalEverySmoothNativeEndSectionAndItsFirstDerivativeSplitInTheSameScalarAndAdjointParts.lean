import KnotHolonomy.ProofExecution20261113.OriginalASDEndCoverHasItsActualNativeFrobeniusConnection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.ProofExecution20261113 KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SingularAnalysis
open scoped _root_.Topology ContDiff Manifold Bundle ENNReal NNReal BigOperators InnerProductSpace Classical
set_option maxHeartbeats 890000000
set_option maxRecDepth 85000
set_option synthInstance.maxHeartbeats 3500000
set_option synthInstance.maxSize 6800
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open private native_frobenius_section_split native_end_complex_leibniz native_end_one_parallel fiberOne from
  KnotHolonomy.ProofExecution20261113.OriginalASDEndCoverHasItsActualNativeFrobeniusConnection
open private originalNativeEndCovariantDerivative_adjointValue from
  KnotHolonomy.ProofExecution20261113.OriginalASDNativeEndProductAndBorelJets

namespace KnotHolonomy.ProofExecution20261113.OriginalEverySmoothNativeEndSectionAndItsFirstDerivativeSplitInTheSameScalarAndAdjointParts

universe u

theorem one_actual_complex_scalar_and_two_adjoint_sections_resolve_both_the_native_end_and_its_covariant_derivative :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    let E := S.bundle
    let J := S.adjoint
    let H := S.endGeometry
    letI := G.ambientCharts
    letI := G.ambientManifold
    let P := ASDGeometry.Complement G
    let D := S.nativeAdjoint
    let DE := S.nativeEnd
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    letI := H.fiberBundle
    letI := H.vectorBundle
    letI := H.smoothBundle
    ∀ T : ASDWeightedGauge.EndSection E, ASDWeightedGauge.SmoothEndSection E H T →
      ∃ (c : P → ℂ) (σ τ : ASDAdjoint.Section E),
        ContMDiff (𝓡 4) 𝓘(ℝ,ℂ) ∞ c ∧
        ASDAdjoint.SmoothSection E J σ ∧ ASDAdjoint.SmoothSection E J τ ∧
        ∀ p : P, ∀ x : E.Fiber p,
          ASDAdjoint.FrobeniusEnd.toEnd _ (T p) x =
            c p • x + ASDAdjoint.AdjointFiber.toEnd _ (σ p) x +
              Complex.I • ASDAdjoint.AdjointFiber.toEnd _ (τ p) x ∧
          ∀ v : TangentSpace (𝓡 4) p,
            ASDAdjoint.FrobeniusEnd.toEnd _ (DE.val T p v) x =
              mvfderiv (𝓡 4) c p v • x + ASDAdjoint.AdjointFiber.toEnd _ (D.val σ p v) x +
                Complex.I • ASDAdjoint.AdjointFiber.toEnd _ (D.val τ p v) x := by
  intro Knot disk ν omega S G E J H M D DE
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := J.fiberBundle
  let _ := J.vectorBundle
  let _ := J.smoothBundle
  let _ := H.fiberBundle
  let _ := H.vectorBundle
  let _ := H.smoothBundle
  let _ : ∀ q : M, NormedAddCommGroup (E.Fiber q) := ASDSectors.FramedSU2Bundle.normedFiber E
  let _ : ∀ q : M, InnerProductSpace ℂ (E.Fiber q) := ASDSectors.FramedSU2Bundle.hermitianFiber E
  let _ : ∀ q : M, NormedSpace ℝ (E.Fiber q) := ASDSectors.FramedSU2Bundle.realNormedFiber E
  let _ : ∀ q : M, IsScalarTower ℝ ℂ (E.Fiber q) := ASDSectors.FramedSU2Bundle.scalarTower E
  let _ : ∀ q : M, FiniteDimensional ℂ (E.Fiber q) := ASDAdjoint.fiberFiniteDimensional E
  let _ : ∀ q : M, CompleteSpace (E.Fiber q) := ASDAdjoint.fiberCompleteSpace E
  intro T hT
  obtain ⟨c,σ,τ,hc,hσ,hτ,hI₀,hT₀,hE₁,hE₂,hE₂I,hTsplit⟩ := native_frobenius_section_split S T hT
  let I₀ : ASDWeightedGauge.EndSection E := fun _ => fiberOne
  let T₀ : ASDWeightedGauge.EndSection E := fun q => c q • I₀ q
  let E₁ : ASDWeightedGauge.EndSection E := fun q => (σ q).val
  let E₂ : ASDWeightedGauge.EndSection E := fun q => (τ q).val
  let E₂I : ASDWeightedGauge.EndSection E := fun q => Complex.I • E₂ q
  have hTsum : ASDWeightedGauge.SmoothEndSection E H (T₀ + E₁) := hT₀.add_section hE₁
  refine ⟨c, σ, τ, hc, hσ, hτ, ?_⟩
  intro q x
  constructor
  · exact congrArg (fun U : ASDWeightedGauge.EndSection E => ASDAdjoint.FrobeniusEnd.toEnd _ (U q) x) hTsplit
  intro w
  have hD₀ : DE.val T₀ q w = mvfderiv (𝓡 4) c q w • I₀ q := by
    have h0 := native_end_one_parallel S I₀ (fun q =>
      (ASDAdjoint.FrobeniusEnd.operatorEquiv (E.Fiber q)).apply_symm_apply _) hI₀ q w
    simpa only [T₀,h0,smul_zero,zero_add] using native_end_complex_leibniz S c I₀ hc hI₀ hT₀ q w
  have hD₁ : DE.val E₁ q w = (D.val σ q w).val :=
    (ASDAdjoint.FrobeniusEnd.operatorEquiv (E.Fiber q)).injective
      (originalNativeEndCovariantDerivative_adjointValue S σ hσ hE₁ q w)
  have hD₂ : DE.val E₂I q w = Complex.I • (D.val τ q w).val := by
    have hD := native_end_complex_leibniz S (fun _ => Complex.I) E₂ contMDiff_const hE₂ hE₂I q w
    have he : DE.val E₂ q w = (D.val τ q w).val :=
      (ASDAdjoint.FrobeniusEnd.operatorEquiv (E.Fiber q)).injective
        (originalNativeEndCovariantDerivative_adjointValue S τ hτ hE₂ q w)
    have hD' : DE.val E₂I q w = Complex.I • DE.val E₂ q w +
        mvfderiv (𝓡 4) (fun _ : M => Complex.I) q w • E₂ q := hD
    rw [mvfderiv_const,zero_apply,zero_smul,add_zero,he] at hD'
    exact hD'
  have hD : DE.val T q w = DE.val T₀ q w + DE.val E₁ q w + DE.val E₂I q w := by
    have h1 := DE.val.isCovariantDerivativeOnUniv.add
      (x := q) (hT₀ q |>.mdifferentiableAt (by simp)) (hE₁ q |>.mdifferentiableAt (by simp))
    have h2 := DE.val.isCovariantDerivativeOnUniv.add
      (x := q) (hTsum q |>.mdifferentiableAt (by simp)) (hE₂I q |>.mdifferentiableAt (by simp))
    rw [hTsplit,h2,h1,add_apply,add_apply]
  rw [hD₀, hD₁, hD₂] at hD
  exact congrArg (fun U : ASDAdjoint.FrobeniusEnd (E.Fiber q) => ASDAdjoint.FrobeniusEnd.toEnd _ U x) hD

end KnotHolonomy.ProofExecution20261113.OriginalEverySmoothNativeEndSectionAndItsFirstDerivativeSplitInTheSameScalarAndAdjointParts
