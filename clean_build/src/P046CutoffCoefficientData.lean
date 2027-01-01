import P046CutoffFormalTranspose
import P046CutoffApplication

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
open MeasureTheory Set Function Filter
open scoped Topology ContDiff BigOperators InnerProductSpace SchwartzMap Matrix.Norms.Elementwise
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open NativeEuclideanL2 NativeFiniteFourier P038.Cutoffs

namespace P046.LocalTranspose

/-- The original finite real matrix action, in the identical physical fibre. -/
def realMatrixAction (r : ℕ) : Composition.RealMat r →L[ℝ] (NativeE r →L[ℝ] NativeE r) :=
  ((Matrix.toEuclideanCLM (n := Fin r) (𝕜 := ℝ)).toAlgEquiv.toLinearEquiv.toContinuousLinearEquiv).toContinuousLinearMap

@[simp] theorem realMatrixAction_apply (r : ℕ) (A : Composition.RealMat r) (v : NativeE r) :
    realMatrixAction r A v = Matrix.toEuclideanLin A v := rfl

universe u
variable {M : Type u} [TopologicalSpace M] [T2Space M]
  {A : NativeAtlasData M} {i : A.Chart} {K : Set A.Model} {r : ℕ}

/-- Exact native coefficient extension through the produced E16 cutoff. -/
def cutoffCoefficient (c : NativeCutoff A i K)
    (C : A.Model → NativeE r →L[ℝ] NativeE r)
    (hC : ContDiffOn ℝ ∞ C (A.domain i)) : CompactCoefficient A.dimension r where
  value := coefficientExtension (A.domain i) c.value C
  carrier := c.carrier
  compact := c.compact_carrier
  smooth := (c.coefficientExtension C hC).1
  support := (c.coefficientExtension C hC).2.1

theorem cutoffCoefficient_on_plateau (c : NativeCutoff A i K)
    (C : A.Model → NativeE r →L[ℝ] NativeE r)
    (hC : ContDiffOn ℝ ∞ C (A.domain i)) (z : A.Model) (hz : z ∈ c.plateau) :
    (cutoffCoefficient c C hC).value z = C z :=
  (c.coefficientExtension C hC).2.2 z hz

def cutoffMatrixCoefficient (c : NativeCutoff A i K)
    (C : A.Model → Composition.RealMat r)
    (hC : ContDiffOn ℝ ∞ C (A.domain i)) : CompactCoefficient A.dimension r :=
  cutoffCoefficient c (fun z => realMatrixAction r (C z))
    ((realMatrixAction r).contDiff.comp_contDiffOn hC)

theorem cutoffMatrixCoefficient_on_middle (c : NestedCutoffs A i K)
    (C : A.Model → Composition.RealMat r)
    (hC : ContDiffOn ℝ ∞ C (A.domain i)) (z : A.Model) (hz : z ∈ c.middle.carrier) :
    (cutoffMatrixCoefficient c.outer C hC).value z = realMatrixAction r (C z) :=
  cutoffCoefficient_on_plateau c.outer _ _ z (c.outer.contains hz)

end P046.LocalTranspose

namespace P046.CutoffGeometry
open I07FourierCore
variable {d r : ℕ}

theorem original_Op_zero_outside (a : Point d → Point d → Mat r)
    (u : SchwartzMap (Point d) (Fibre r)) (x : Point d) (ha : ∀ ξ, a x ξ = 0) :
    Op a u x = 0 := by
  unfold Op
  simp [ha, matrixAction]

theorem original_Op_support (a : Point d → Point d → Mat r)
    (u : SchwartzMap (Point d) (Fibre r)) {K : Set (Point d)} (hK : IsClosed K)
    (ha : ∀ ξ, tsupport (fun x => a x ξ) ⊆ K) : tsupport (Op a u) ⊆ K := by
  apply closure_minimal _ hK
  intro x hx
  by_contra hxK
  exact hx (original_Op_zero_outside a u x (fun ξ =>
    image_eq_zero_of_notMem_tsupport (f := fun y => a y ξ) (fun h => hxK (ha ξ h))))

theorem original_OpQ_support (C : Fin d → Point d → Mat r) (χ ρ : Point d → ℝ)
    (u : SchwartzMap (Point d) (Fibre r)) : tsupport (OpQ C χ ρ u) ⊆ tsupport χ :=
  original_Op_support _ u (isClosed_tsupport _) (q_support C χ ρ)

theorem original_OpB_support (C : Fin d → Point d → Mat r) (C₀ : Point d → Mat r)
    (χ ρ : Point d → ℝ) (u : SchwartzMap (Point d) (Fibre r)) :
    tsupport (OpB C C₀ χ ρ u) ⊆ tsupport χ :=
  original_Op_support _ u (isClosed_tsupport _) (b_support C C₀ χ ρ)

end P046.CutoffGeometry


namespace P046.LocalTranspose

theorem real_inner_realPart (r : ℕ) (u : ComplexCoefficient r) (g : NativeE r) :
    inner ℝ (coefficientRealPart r u) g = (inner ℂ u (coefficientComplexify r g)).re := by
  simp [PiLp.inner_apply, coefficientRealPart,coefficientRealPartLinear,
    coefficientComplexify,coefficientComplexifyLinear,RCLike.inner_apply]

theorem real_integral_pairing {d r : ℕ} (u : NativeE d → ComplexCoefficient r)
    (hu : Continuous u) (hc : HasCompactSupport u) (g : Test d r) :
    (∫ x, inner ℂ (u x) (coefficientComplexify r (g x))).re =
      ∫ x, inner ℝ (coefficientRealPart r (u x)) (g x) := by
  have hint : Integrable (fun x => inner ℂ (u x) (coefficientComplexify r (g x))) := by
    apply (hu.inner ((coefficientComplexify r).continuous.comp g.continuous)).integrable_of_hasCompactSupport
    apply HasCompactSupport.intro hc
    intro x hx
    rw [image_eq_zero_of_notMem_tsupport hx,inner_zero_left]
  change Complex.reCLM (∫ x, inner ℂ (u x) (coefficientComplexify r (g x))) = _
  rw [← Complex.reCLM.integral_comp_comm hint]
  apply integral_congr_ae
  exact Eventually.of_forall fun x => (real_inner_realPart r (u x) (g x)).symm

end P046.LocalTranspose
