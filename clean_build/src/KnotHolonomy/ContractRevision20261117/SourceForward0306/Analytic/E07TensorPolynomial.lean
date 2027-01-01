import KnotHolonomy.ContractRevision20261117.SourceForward0306.Analytic.E07TensorSmooth
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open scoped Topology ENNReal BigOperators ContDiff
open MeasureTheory Filter
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
namespace NativeInvariantSmoothing
universe u v

def orderedBasisCoefficientsLinear (d q : ℕ) (W : Type v)
    [NormedAddCommGroup W] [NormedSpace ℝ W] :
    NativeOrdered d q W →ₗ[ℝ] ((Fin q → Fin d) → W) where
  toFun T index := T (fun j => EuclideanSpace.basisFun (Fin d) ℝ (index j))
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

theorem orderedBasisCoefficientsLinear_injective (d q : ℕ) (W : Type v)
    [NormedAddCommGroup W] [NormedSpace ℝ W] :
    Function.Injective (orderedBasisCoefficientsLinear d q W) := by
  intro T U h
  apply KnotHolonomy.ContractRevision20261020.NativeModelTensorCoefficients.actualModelTensor_ext_basis T U
  intro index
  exact congrFun h index

def nativeOrderedFiniteDimensional (d q : ℕ) (W : Type v)
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] :
    FiniteDimensional ℝ (NativeOrdered d q W) :=
  FiniteDimensional.of_injective (orderedBasisCoefficientsLinear d q W)
    (orderedBasisCoefficientsLinear_injective d q W)

def realAlternationLinear (d q : ℕ) (W : Type v)
    [NormedAddCommGroup W] [NormedSpace ℝ W] :
    NativeOrdered d q W →ₗ[ℝ] NativeAlternating d q W where
  toFun := ContinuousMultilinearMap.alternatization
  map_add' T U := map_add _ T U
  map_smul' c T := by
    ext w
    simp only [ContinuousMultilinearMap.alternatization_apply_apply,
      ContinuousMultilinearMap.smul_apply,ContinuousAlternatingMap.smul_apply,RingHom.id_apply,
      Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro σ _
    exact smul_comm _ _ _

theorem realAlternationLinear_alternating (d q : ℕ) (W : Type v)
    [NormedAddCommGroup W] [NormedSpace ℝ W] (T : NativeAlternating d q W) :
    realAlternationLinear d q W T.toContinuousMultilinearMap = q.factorial • T := by
  ext w
  change (ContinuousMultilinearMap.alternatization T.toContinuousMultilinearMap).toAlternatingMap w =
    (q.factorial • T.toAlternatingMap) w
  rw [ContinuousMultilinearMap.alternatization_apply_toAlternatingMap]
  have hh := congrArg (fun F : AlternatingMap ℝ (NativeE d) W (Fin q) => F w)
    (AlternatingMap.coe_alternatization T.toAlternatingMap)
  simpa only [Fintype.card_fin] using hh

/-- Algebraic antisymmetrization retracts onto the SAME alternating tensor
space. This is not a new physical target norm or a Hodge-star replacement. -/
def orderedAlternatingRetraction (d q : ℕ) (W : Type v)
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] :
    NativeOrdered d q W →L[ℝ] NativeAlternating d q W := by
  letI := nativeOrderedFiniteDimensional d q W
  exact (q.factorial : ℝ)⁻¹ • (LinearMap.toContinuousLinearMap (realAlternationLinear d q W))

theorem orderedAlternatingRetraction_apply (d q : ℕ) (W : Type v)
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] (T : NativeAlternating d q W) :
    orderedAlternatingRetraction d q W T.toContinuousMultilinearMap = T := by
  change (q.factorial : ℝ)⁻¹ • realAlternationLinear d q W T.toContinuousMultilinearMap = T
  rw [realAlternationLinear_alternating,← Nat.cast_smul_eq_nsmul ℝ,smul_smul]
  have hn : (q.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero q)
  rw [inv_mul_cancel₀ hn,one_smul]

theorem orderedPullback_smooth (d q : ℕ) (W : Type v)
    [NormedAddCommGroup W] [NormedSpace ℝ W] (U : Set (NativeE d))
    (T : NativeE d → NativeOrdered d q W) (L : NativeE d → NativeE d →L[ℝ] NativeE d)
    (hT : ContDiffOn ℝ ∞ T U) (hL : ContDiffOn ℝ ∞ L U) :
    ContDiffOn ℝ ∞ (fun x => (T x).compContinuousLinearMap (fun _ : Fin q => L x)) U := by
  let Q := ContinuousMultilinearMap.compContinuousLinearMapContinuousMultilinear ℝ
    (fun _ : Fin q => NativeE d) (fun _ : Fin q => NativeE d) W
  have hp : ContDiffOn ℝ ∞ (fun x => fun _ : Fin q => L x) U := contDiffOn_pi.mpr (fun _ => hL)
  change ContDiffOn ℝ ∞ (fun x => (Q (fun _ => L x)) (T x)) U
  exact (Q.contDiff.comp_contDiffOn hp).clm_apply hT

variable {M : Type u} [TopologicalSpace M] (A : NativeAtlasData M)
  (V : A.Chart → Type v) [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace ℝ (V i)]
  (B : NativeAdjointData A V) (q : ℕ) (R : NativeAlternatingTensorData A V B q)

theorem nativeTensorDeckField_smooth (i : A.Chart) (g : ZMod (A.order i))
    (T : A.Model → NativeAlternating A.dimension q (V i)) (hT : ContDiffOn ℝ ∞ T (A.domain i)) :
    ContDiffOn ℝ ∞ (fun x => R.toNativeLinearTransport.deck i g x (T x)) (A.domain i) := by
  letI : FiniteDimensional ℝ (V i) := B.finiteDimensional i
  let O : A.Model → NativeOrdered A.dimension q (V i) := fun x => (T x).toContinuousMultilinearMap
  have hO : ContDiffOn ℝ ∞ O (A.domain i) :=
    (NativeTargetJets.alternatingToOrdered (d := A.dimension) (q := q) (V := V i)).contDiff.comp_contDiffOn hT
  let K : A.Model → A.Model →L[ℝ] A.Model := fun x => (A.deckDerivative i g x).symm.toContinuousLinearMap
  have hK : ContDiffOn ℝ ∞ K (A.domain i) := nativeDeckInverseDerivative_smooth A i g
  let C := ContinuousLinearMap.compContinuousMultilinearMapL ℝ
    (fun _ : Fin q => A.Model) (V i) (V i) (B.deck i g).toContinuousLinearMap
  let F : A.Model → NativeOrdered A.dimension q (V i) :=
    fun x => C ((O x).compContinuousLinearMap (fun _ : Fin q => K x))
  have hF : ContDiffOn ℝ ∞ F (A.domain i) := C.contDiff.comp_contDiffOn
    (orderedPullback_smooth A.dimension q (V i) (A.domain i) O K hO hK)
  have hh := (orderedAlternatingRetraction A.dimension q (V i)).contDiff.comp_contDiffOn hF
  apply hh.congr
  intro x hx
  have he : F x = (R.toNativeLinearTransport.deck i g x (T x)).toContinuousMultilinearMap := by
    ext w
    change B.deck i g ((T x) (fun j => (A.deckDerivative i g x).symm (w j))) =
      (R.toNativeLinearTransport.deck i g x (T x)) w
    exact (R.deck_apply i g x hx (T x) w).symm
  change R.toNativeLinearTransport.deck i g x (T x) = orderedAlternatingRetraction A.dimension q (V i) (F x)
  rw [he,orderedAlternatingRetraction_apply]

#print axioms orderedAlternatingRetraction_apply
#print axioms orderedPullback_smooth
#print axioms nativeTensorDeckField_smooth
end NativeInvariantSmoothing
end KnotHolonomy.ContractRevision20261117.SourceForward0306
