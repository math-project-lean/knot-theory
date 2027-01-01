import P030OriginalGG37
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Analytic.I03Exterior

/-! W04's actual normalization of the full native I01 target core.  The
pointwise GG37 value is read on the same genuine SD core, and the resulting
core operation is transported through every actual covariant jet. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 500000
set_option synthInstance.maxSize 2048
open scoped ContDiff Topology BigOperators

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
namespace Analytic.W04
open NativeFiniteJets NativeTargetJets NativeExteriorJets NativeSobolevCompletion
open KnotHolonomy.ContractRevision20261114.NormalizedTarget058
universe u v

/-- Algebraic inverse on the original core; no pointwise section is promoted
to a global core by assumption. -/
def normalizeCoreEquiv {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] : (E × F) ≃ₗ[ℝ] (E × F) where
  toLinearMap := normalizeCore
  invFun p := (-p.1, (Real.sqrt 2)⁻¹ • p.2)
  left_inv := by
    intro p
    change (-(-p.1), (Real.sqrt 2)⁻¹ • (Real.sqrt 2 • p.2)) = p
    have h : Real.sqrt 2 ≠ 0 := by positivity
    simp [smul_smul, h]
  right_inv := by
    intro p
    change (-(-p.1), Real.sqrt 2 • ((Real.sqrt 2)⁻¹ • p.2)) = p
    have h : Real.sqrt 2 ≠ 0 := by positivity
    simp [smul_smul, h]

variable {M : Type u} [TopologicalSpace M] [T2Space M] (A : NativeAtlasData M)
  (V : A.Chart → Type v)
  [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace ℝ (V i)]
  (B : NativeAdjointData A V)
  (R0 : NativeOrderedTensorData A V B 0)
  (Ra : NativeAlternatingTensorData A V B 2)
  (R2 : NativeOrderedTensorData A V B 2)
  (H : NativeHodgeTwoData A V) (g : NativeMetricData A)

abbrev Core := ActualNativeCores.Target A V B Ra H R0

/-- Negation and scalar multiplication preserve the actual I01 full-native
smoothness, all deck/overlap laws, zero extension and compact support. -/
def coreU : Core A V B R0 Ra H ≃ₗ[ℝ] Core A V B R0 Ra H :=
  normalizeCoreEquiv (E := ActualNativeCores.Scalar A V B R0)
    (F := ActualNativeCores.SelfDual A V B Ra H)

def orderedRead (s : Core A V B R0 Ra H)
    (i : A.Chart) (z : A.Model) (hz : z ∈ A.domain i) :
    P030PointwiseTarget.Ordered A V H g B i z hz :=
  WithLp.toLp 2 (s.1.val i z (fun j : Fin 0 => Fin.elim0 j),
    (⟨s.2.val.val i z, s.2.property i z hz⟩ :
      P030PointwiseTarget.SD A V H g B i z hz))

def exteriorRead (s : Core A V B R0 Ra H)
    (i : A.Chart) (z : A.Model) (hz : z ∈ A.domain i) :
    P030PointwiseTarget.Exterior A V H g B i z hz :=
  (s.1.val i z (fun j : Fin 0 => Fin.elim0 j),
    (⟨s.2.val.val i z, s.2.property i z hz⟩ :
      P030PointwiseTarget.SD A V H g B i z hz))

/-- This is a literal invocation of the supplied original GG37 producer,
on the values of the actual full-native compact core. -/
def gg37Value (D37 : P030PointwiseTarget.Data A V H g B)
    (s : Core A V B R0 Ra H) (i : A.Chart) (z : A.Model)
    (hz : z ∈ A.domain i) : P030PointwiseTarget.Exterior A V H g B i z hz :=
  D37.U i z hz (orderedRead A V B R0 Ra H g s i z hz)

/-- The material core normalization realizes the actual GG37 value at every
native point, including every orbifold axis. -/
theorem coreU_gg37_readback (D37 : P030PointwiseTarget.Data A V H g B)
    (s : Core A V B R0 Ra H) (i : A.Chart) (z : A.Model)
    (hz : z ∈ A.domain i) :
    exteriorRead A V B R0 Ra H g (coreU A V B R0 Ra H s) i z hz =
      gg37Value A V B R0 Ra H g D37 s i z hz := by
  exact (D37.apply_formula i z hz (orderedRead A V B R0 Ra H g s i z hz)).symm

def twoCoreInclusion : ActualNativeCores.SelfDual A V B Ra H →ₗ[ℝ]
    NativeCompactCore.Core A (fun i => NativeOrdered A.dimension 2 (V i))
      R2.toNativeLinearTransport :=
  (alternatingCoreToOrdered Ra R2).comp (ActualNativeCores.selfDualSubmodule A V B Ra H).subtype

variable (C : LocalConnectionCoefficients A V)
  (hA : ∀ i, ContDiffOn ℝ ∞ (C.coefficient i) (A.domain i))
  (hΓ : ∀ i, ContDiffOn ℝ ∞ (C.christoffel i) (A.domain i))

/-- Every scalar jet has the same minus sign.  This is the constructed
covariant jet of I02, rather than an independently chosen derivative map. -/
theorem scalar_every_jet (s : Core A V B R0 Ra H)
    (k : ℕ) (i : A.Chart) (z : A.Model) (hz : z ∈ A.domain i) :
    nativeJetAtLinear (Rq := R0) C hA hΓ k i z hz (coreU A V B R0 Ra H s).1 =
      -nativeJetAtLinear (Rq := R0) C hA hΓ k i z hz s.1 :=
  (nativeJetAtLinear (Rq := R0) C hA hΓ k i z hz).map_neg s.1

/-- Every rank-two jet is obtained from the same genuine SD input by the
actual alternating inclusion, with sqrt(2) on every derivative order. -/
theorem two_every_jet (s : Core A V B R0 Ra H)
    (k : ℕ) (i : A.Chart) (z : A.Model) (hz : z ∈ A.domain i) :
    nativeJetAtLinear (Rq := R2) C hA hΓ k i z hz
        (twoCoreInclusion A V B Ra R2 H (coreU A V B R0 Ra H s).2) =
      Real.sqrt 2 • nativeJetAtLinear (Rq := R2) C hA hΓ k i z hz
        (twoCoreInclusion A V B Ra R2 H s.2) := by
  exact ((nativeJetAtLinear (Rq := R2) C hA hΓ k i z hz).comp
    (twoCoreInclusion A V B Ra R2 H)).map_smul (Real.sqrt 2) s.2

variable (m : ℕ) {ι : Type*} [Fintype ι] (chart : ι → A.Chart)
  (cutoff density : ι → A.Model → ℝ)
  (μ : ι → MeasureTheory.Measure A.Model)
  [∀ a, MeasureTheory.IsFiniteMeasureOnCompacts (μ a)]
  (hc : ∀ a, Continuous (cutoff a)) (hcompact : ∀ a, HasCompactSupport (cutoff a))
  (hsub : ∀ a, tsupport (cutoff a) ⊆ A.domain (chart a))
  (hd : ∀ a, ContinuousOn (density a) (A.domain (chart a)))
  (hcut : ∀ a z, 0 ≤ cutoff a z)
  (hden : ∀ a, ∀ z ∈ A.domain (chart a), 0 ≤ density a z)

/-- The real I02 integrals of ALL jets through m, with exactly the same
chart cutoffs, physical density and measures on both sides. -/
theorem finite_jet_integral_energy (s : Core A V B R0 Ra H) :
    (finiteNativeExteriorPreInner R0 Ra R2 H C g m chart cutoff density μ
      hA hΓ hc hcompact hsub hd hcut hden).inner
      (coreU A V B R0 Ra H s) (coreU A V B R0 Ra H s) =
    (finiteNativeTargetPreInner R0 Ra R2 H C g m chart cutoff density μ
      hA hΓ hc hcompact hsub hd hcut hden).inner s s :=
  normalizeCore_energy _ _ s

/-- The actual analytic completion receives the normalized core.  The
equation is for the same I02 jet integrals, not a new norm assumption. -/
theorem finite_jet_completion_energy (s : Core A V B R0 Ra H) :
    ‖coreInsertion (finiteNativeExteriorPreInner R0 Ra R2 H C g m chart cutoff density μ
      hA hΓ hc hcompact hsub hd hcut hden) (coreU A V B R0 Ra H s)‖^2 =
    ‖coreInsertion (finiteNativeTargetPreInner R0 Ra R2 H C g m chart cutoff density μ
      hA hΓ hc hcompact hsub hd hcut hden) s‖^2 := by
  rw [coreInsertion_norm_sq, coreInsertion_norm_sq]
  exact finite_jet_integral_energy A V B R0 Ra R2 H g C hA hΓ m
    chart cutoff density μ hc hcompact hsub hd hcut hden s

end Analytic.W04
#print axioms Analytic.W04.coreU
#print axioms Analytic.W04.coreU_gg37_readback
#print axioms Analytic.W04.scalar_every_jet
#print axioms Analytic.W04.two_every_jet
#print axioms Analytic.W04.finite_jet_integral_energy
#print axioms Analytic.W04.finite_jet_completion_energy
end KnotHolonomy.ContractRevision20261117.SourceForward0306
