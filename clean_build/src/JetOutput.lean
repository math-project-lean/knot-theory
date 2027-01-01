import FirstProduct
import LocalDifferential
noncomputable section
namespace Knot036.Cutoff
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open NativeFiniteJets NativeInvariantSmoothing NativePositiveWeights
open I13OriginalNormalizedConjugation KnotHolonomy.P007I13.GaugeTrace
open Filter
open scoped Topology ContDiff
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxHeartbeats 1550000
set_option maxRecDepth 9800
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

variable {M : Type*} [TopologicalSpace M] [T2Space M] {A : NativeAtlasData M}
  {V : A.Chart → Type*} [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace ℝ (V i)]
  (C : LocalConnectionCoefficients A V)
  (g : NativeMetricData A) (H : NativeHodgeTwoData A V) (i : A.Chart)
  (x : A.Model)

def project : NativeOrdered A.dimension 2 (V i) →ₗ[ℝ]
    (V i × NativeAlternating A.dimension 2 (V i)) where
  toFun t := (-metricTrace g i x t, Real.sqrt 2 • nativeSelfDualProjection A V H i x
    (realAlternationLinear A.dimension 2 (V i) t))
  map_add' t s := by
    apply Prod.ext
    · change -metricTrace g i x (t+s) = -metricTrace g i x t + -metricTrace g i x s
      simp only [metricTrace,frameTrace,ContinuousMultilinearMap.add_apply,
        Finset.sum_add_distrib,neg_add]
    · simp only [Prod.snd_add,nativeSelfDualProjection,map_add,smul_add]
      abel
  map_smul' c t := by
    apply Prod.ext
    · change -metricTrace g i x (c • t) = c • -metricTrace g i x t
      simp only [metricTrace,frameTrace,ContinuousMultilinearMap.smul_apply,Finset.smul_sum,smul_neg]
    · let L₀ := realAlternationLinear A.dimension 2 (V i)
      change Real.sqrt 2 • nativeSelfDualProjection A V H i x (L₀ (c • t)) =
        c • (Real.sqrt 2 • nativeSelfDualProjection A V H i x (L₀ t))
      rw [map_smul,smul_comm c (Real.sqrt 2)]
      unfold nativeSelfDualProjection
      rw [map_smul,← smul_add,smul_comm (1/2 : ℝ) c]

def sym (ξ : A.Model →L[ℝ] ℝ) (a : NativeOrdered A.dimension 1 (V i)) :=
  project g H i x (firstProduct ξ a)

variable (L : NativeAtlasLaws A) {B : NativeAdjointData A V}
  (BL : NativeAdjointLaws A L V B)
  (hA : ∀ i, ContDiffOn ℝ ∞ (C.coefficient i) (A.domain i))
  (hΓ : ∀ i, ContDiffOn ℝ ∞ (C.christoffel i) (A.domain i))
  (hCov : ActualFirstCovariantArrowLaw B C)
  (R0 : NativeOrderedTensorData A V B 0)
  (R1 : NativeOrderedTensorData A V B 1)
  (R2 : NativeOrderedTensorData A V B 2)
  (Ra : NativeAlternatingTensorData A V B 2)
  (HL : NativeHodgeTwoLaws A V B Ra H)
  (w : BaseWeight A)
local notation "op" => conjugatedNormalizedCore L BL C g hA hΓ hCov R0 R1 R2 Ra H HL w
local notation "W" => NativePositiveWeights.coreEquiv R1.toNativeLinearTransport w
local notation "Src" => ActualNativeCores.Source A V B R1

theorem projected (s : Src) (hx : x ∈ A.domain i) :
    (((op) s).1.val i x Fin.elim0, ((op) s).2.val.val i x) =
      (project g H i x) ((w.val (A.projection i x))⁻¹ •
        orderedCovariantTensor C i (((W) s).val i) x) := by
  rw [map_smul]
  apply Prod.ext
  · exact conjugatedNormalizedCore_scalar L BL C g hA hΓ hCov R0 R1 R2 Ra H HL w s i x hx
  · exact conjugatedNormalizedCore_sd L BL C g hA hΓ hCov R0 R1 R2 Ra H HL w s i x hx

theorem cut_projected (s : Src) (hx : x ∈ A.domain i)
    (f : A.Model → ℝ) (hf : DifferentiableAt ℝ f x)
    (T : A.Model → NativeOrdered A.dimension 1 (V i)) (ht : DifferentiableAt ℝ T x)
    (u : NativeOrdered A.dimension 1 (V i))
    (hu : T x = w.val (A.projection i x) • u)
    (he : ((W) s).val i =ᶠ[𝓝 x] fun y => f y • T y) :
    (((op) s).1.val i x Fin.elim0, ((op) s).2.val.val i x) -
      f x • (project g H i x)
        ((w.val (A.projection i x))⁻¹ • orderedCovariantTensor C i T x) =
    sym g H i x (fderiv ℝ f x) u := by
  rw [projected C g H i x L BL hA hΓ hCov R0 R1 R2 Ra HL w s hx, ← map_smul, ← map_sub]
  exact congrArg (project g H i x)
    (weighted_covariant_gap C i hf ht (((W) s).val i) he _ (w.pos _) u hu)

#print axioms project
#print axioms sym
#print axioms projected
#print axioms cut_projected
end Knot036.Cutoff
end
