import KnotHolonomy.Dots.Development.SingularAnalysis.EuclideanDerivatives
import Mathlib.Topology.Algebra.Module.ClosedSubmodule

/-!
# A closed, complete graph of actual distributional first derivatives

The graph is an intersection of kernels of genuine distribution-valued
continuous linear maps. Its norm is the explicit product/max graph norm.
The Bessel H¹ domain maps into it by the constructed derivative blocks;
no converse norm equivalence or weighted-manifold identification is asserted.
-/
noncomputable section
open MeasureTheory
open scoped SchwartzMap LineDeriv

namespace KnotHolonomy.Dots.Development.SingularAnalysis
namespace EuclideanWeakGraph
open EuclideanDerivatives

variable {E F ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F] [Fintype ι]

/-- The actual weak derivative equation as a continuous linear constraint. -/
def derivativeConstraint (directions : ι → E) (i : ι) :
    (L2 E F × (ι → L2 E F)) →L[ℂ] 𝓢'(E, F) :=
  (Lp.toTemperedDistributionCLM F volume 2).comp
      ((ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ℂ (L2 E F) (ι → L2 E F))) -
    (LineDeriv.lineDerivOpCLM ℂ 𝓢'(E, F) (directions i)).comp
      ((Lp.toTemperedDistributionCLM F volume 2).comp
        (ContinuousLinearMap.fst ℂ (L2 E F) (ι → L2 E F)))

omit [Fintype ι] in
@[simp] theorem derivativeConstraint_apply (directions : ι → E) (i : ι)
    (p : L2 E F × (ι → L2 E F)) :
    derivativeConstraint directions i p = (p.2 i : 𝓢'(E, F)) - ∂_{directions i} (p.1 : 𝓢'(E, F)) := rfl

/-- A graph defined by actual distributional derivative equations, not analytic certificate fields. -/
def weakGraph (directions : ι → E) : ClosedSubmodule ℂ (L2 E F × (ι → L2 E F)) :=
  ⨅ i : ι, (⊥ : ClosedSubmodule ℂ 𝓢'(E, F)).comap (derivativeConstraint directions i)

omit [Fintype ι] in
theorem mem_weakGraph_iff (directions : ι → E) (p : L2 E F × (ι → L2 E F)) :
    p ∈ weakGraph directions ↔ ∀ i, (p.2 i : 𝓢'(E, F)) = ∂_{directions i} (p.1 : 𝓢'(E, F)) := by
  simp [weakGraph, sub_eq_zero]

omit [Fintype ι] in
theorem weakGraph_isClosed (directions : ι → E) :
    IsClosed (weakGraph (F := F) directions : Set (L2 E F × (ι → L2 E F))) :=
  (weakGraph directions).isClosed

abbrev WeakH1 (directions : ι → E) := weakGraph (F := F) directions

omit [Fintype ι] in
theorem weakH1_complete (directions : ι → E) : CompleteSpace (WeakH1 (F := F) directions) := inferInstance

def value (directions : ι → E) : WeakH1 (F := F) directions →L[ℂ] L2 E F :=
  (ContinuousLinearMap.fst ℂ (L2 E F) (ι → L2 E F)).comp (weakGraph directions).toSubmodule.subtypeL

def derivative (directions : ι → E) (i : ι) : WeakH1 (F := F) directions →L[ℂ] L2 E F :=
  (ContinuousLinearMap.proj i).comp
    ((ContinuousLinearMap.snd ℂ (L2 E F) (ι → L2 E F)).comp (weakGraph directions).toSubmodule.subtypeL)

@[simp] theorem norm_weakH1 (directions : ι → E) (u : WeakH1 (F := F) directions) :
    ‖u‖ = max ‖value directions u‖ ‖fun i => derivative directions i u‖ := rfl

theorem derivative_toDistribution (directions : ι → E) (i : ι) (u : WeakH1 (F := F) directions) :
    (derivative directions i u : 𝓢'(E, F)) = ∂_{directions i} (value directions u : 𝓢'(E, F)) :=
  (mem_weakGraph_iff directions u.val).mp u.property i

theorem norm_value_apply_le (directions : ι → E) (u : WeakH1 (F := F) directions) :
    ‖value directions u‖ ≤ ‖u‖ := le_max_left _ _

theorem norm_derivative_apply_le (directions : ι → E) (i : ι) (u : WeakH1 (F := F) directions) :
    ‖derivative directions i u‖ ≤ ‖u‖ :=
  (norm_le_pi_norm (fun j => derivative directions j u) i).trans (le_max_right _ _)

theorem norm_value_le (directions : ι → E) : ‖value (F := F) directions‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun u => by simpa only [one_mul] using norm_value_apply_le directions u)

theorem norm_derivative_le (directions : ι → E) (i : ι) : ‖derivative (F := F) directions i‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun u => by simpa only [one_mul] using norm_derivative_apply_le directions i u)

/-- Weak derivatives are unique because actual L²-to-distribution embedding is injective. -/
theorem value_injective (directions : ι → E) : Function.Injective (value (F := F) directions) := by
  intro u v huv
  apply Subtype.ext
  apply Prod.ext huv
  funext i
  apply LinearMap.ker_eq_bot.mp (Lp.ker_toTemperedDistributionCLM_eq_bot (F := F) (μ := (volume : Measure E)) (p := 2))
  change (derivative directions i u : 𝓢'(E, F)) = (derivative directions i v : 𝓢'(E, F))
  rw [derivative_toDistribution, derivative_toDistribution, huv]

/-- Actual Schwartz functions give graph elements by their actual smooth directional derivatives. -/
def fromSchwartz (directions : ι → E) (f : 𝓢(E, F)) : WeakH1 (F := F) directions :=
  ⟨(f.toLp 2 volume, fun i => (∂_{directions i} f).toLp 2 volume), by
    apply (mem_weakGraph_iff directions _).mpr
    intro i
    rw [Lp.toTemperedDistribution_toLp_eq, Lp.toTemperedDistribution_toLp_eq]
    exact (TemperedDistribution.lineDerivOp_toTemperedDistributionCLM_eq f (directions i)).symm⟩

@[simp] theorem value_fromSchwartz (directions : ι → E) (f : 𝓢(E, F)) :
    value directions (fromSchwartz directions f) = f.toLp 2 volume := rfl

@[simp] theorem derivative_fromSchwartz (directions : ι → E) (i : ι) (f : 𝓢(E, F)) :
    derivative directions i (fromSchwartz directions f) = (∂_{directions i} f).toLp 2 volume := rfl

/-- On the actual smooth core the weak block is the ordinary Fréchet derivative in that direction. -/
theorem derivative_fromSchwartz_ae (directions : ι → E) (i : ι) (f : 𝓢(E, F)) :
    derivative directions i (fromSchwartz directions f) =ᵐ[volume]
      (fun x => fderiv ℝ (fun y => f y) x (directions i)) := by
  rw [derivative_fromSchwartz]
  filter_upwards [(∂_{directions i} f).coeFn_toLp 2 volume] with x hx
  rw [hx, SchwartzMap.lineDerivOp_apply_eq_fderiv]

/-- The actual weak-derivative domain is dense in L², via the genuine Schwartz core. -/
theorem value_denseRange (directions : ι → E) : DenseRange (value (F := F) directions) := by
  apply Dense.mono ?_ (SchwartzMap.denseRange_toLpCLM (F := F) (E := E)
    (μ := (volume : Measure E)) (p := 2) ENNReal.ofNat_ne_top)
  rintro _ ⟨f, rfl⟩
  exact ⟨fromSchwartz directions f, rfl⟩

/-- The ambient directions are the actual standard orthonormal basis of shared ℝ⁴. -/
def ambientDirections : Fin 4 → KnotHolonomy.Dots.SharedGeometry.E4 := EuclideanSpace.basisFun (Fin 4) ℝ

abbrev AmbientWeakH1 := WeakH1 (F := ℂ) ambientDirections

theorem ambientWeakH1_complete : CompleteSpace AmbientWeakH1 := inferInstance

/-- Every constructed Euclidean Bessel H¹ function satisfies all four actual weak equations. -/
def fromAmbientBessel (u : AmbientH1) : AmbientWeakH1 :=
  ⟨(EuclideanDerivatives.value u, fun i => EuclideanDerivatives.derivative (ambientDirections i) u), by
    apply (mem_weakGraph_iff ambientDirections _).mpr
    intro i
    exact EuclideanDerivatives.derivative_is_weakDerivative (ambientDirections i) u⟩

@[simp] theorem value_fromAmbientBessel (u : AmbientH1) :
    value ambientDirections (fromAmbientBessel u) = EuclideanDerivatives.value u := rfl

@[simp] theorem derivative_fromAmbientBessel (i : Fin 4) (u : AmbientH1) :
    derivative ambientDirections i (fromAmbientBessel u) = EuclideanDerivatives.derivative (ambientDirections i) u := rfl

theorem norm_fromAmbientBessel_le (u : AmbientH1) :
    ‖fromAmbientBessel u‖ ≤ max 1 (2 * Real.pi) * ‖u‖ := by
  rw [norm_weakH1]
  apply max_le
  · exact (EuclideanDerivatives.norm_value_apply_le u).trans
      (by nlinarith [le_max_left (1 : ℝ) (2 * Real.pi), norm_nonneg u])
  · apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro i
    have h := EuclideanDerivatives.norm_derivative_apply_le (ambientDirections i) u
    have hn : ‖ambientDirections i‖ = 1 := (EuclideanSpace.basisFun (Fin 4) ℝ).norm_eq_one i
    rw [hn, mul_one] at h
    exact h.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg u))

/-- Actual bounded inclusion into the complete product/max weak-derivative graph. -/
def ambientBesselToWeak : AmbientH1 →L[ℂ] AmbientWeakH1 :=
  ({ toFun := fromAmbientBessel
     map_add' := by
       intro u v
       apply value_injective ambientDirections
       simp only [value_fromAmbientBessel, map_add]
     map_smul' := by
       intro c u
       apply value_injective ambientDirections
       simp only [value_fromAmbientBessel, map_smul, RingHom.id_apply] } : AmbientH1 →ₗ[ℂ] AmbientWeakH1).mkContinuous
    (max 1 (2 * Real.pi)) norm_fromAmbientBessel_le

theorem ambientBesselToWeak_injective : Function.Injective ambientBesselToWeak := by
  intro u v h
  apply EuclideanDerivatives.value_injective
  exact congrArg (value ambientDirections) h

end EuclideanWeakGraph
end KnotHolonomy.Dots.Development.SingularAnalysis
