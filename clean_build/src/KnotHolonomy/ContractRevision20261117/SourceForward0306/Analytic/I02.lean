import KnotHolonomy.ContractRevision20261117.SourceForward0306.Analytic.I01
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG37
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! C0306-048: actual finite-jet construction, initial zero-jet stage.
This is production I02, not an alternative core or an import-only smoke test.
Higher covariant iterates, actual metric integrals, integrability and the
seminorm quotient remain to be constructed. No such conclusion is assumed.
-/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open scoped ContDiff Topology BigOperators

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
namespace NativeFiniteJets
universe u v
variable {M : Type u} [TopologicalSpace M]
variable {A : NativeAtlasData M} {F : A.Chart → Type v}
  [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)]
variable {R : NativeLinearTransport A F}

/-- The order-zero covariant jet is the SAME actual full-chart field. -/
def zeroJet : NativeCompactCore.Core A F R →ₗ[ℝ] NativeCompactCore.RawFamily A F :=
  (NativeCompactCore.submodule A F R).subtype

@[simp] theorem zeroJet_apply (s : NativeCompactCore.Core A F R)
    (i : A.Chart) (x : A.Model) : zeroJet s i x = s.val i x := rfl

theorem zeroJet_smooth (s : NativeCompactCore.Core A F R) :
    NativeCompactCore.Smooth A F (zeroJet s) :=
  NativeCompactCore.core_smooth s

theorem zeroJet_compatible (s : NativeCompactCore.Core A F R) :
    NativeCompactCore.Compatible A F R (zeroJet s) :=
  NativeCompactCore.core_compatible s

theorem zeroJet_compactSupport (s : NativeCompactCore.Core A F R) :
    NativeCompactCore.CompactlySupported A F (zeroJet s) :=
  NativeCompactCore.core_compactlySupported s

theorem zeroJet_faithful {s t : NativeCompactCore.Core A F R}
    (h : ∀ i x, x ∈ A.domain i → zeroJet s i x = zeroJet t i x) : s = t :=
  NativeCompactCore.ext_on h

variable [T2Space M] (P : NativeRegularCoordinateData A)
variable {W : Type v} [NormedAddCommGroup W] [NormedSpace ℝ W]
variable (L : NativeRegularFrameData A P F R W)

/-- Actual I01 bump constructor feeds the production zero-jet map. -/
def regularBumpJet (f : A.Model → ℝ) (w : W)
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (hsub : tsupport f ⊆ P.model) : NativeCompactCore.RawFamily A F :=
  zeroJet (NativeCompactCore.ofRegularBump P L f w hf hc hsub)

theorem regularBumpJet_value (f : A.Model → ℝ) (w : W)
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (hsub : tsupport f ⊆ P.model) (i : A.Chart) (x : A.Model)
    (hx : x ∈ A.domain i) (hp : A.projection i x ∈ P.base) :
    regularBumpJet P L f w hf hc hsub i x =
      f (P.fromBase (A.projection i x)) • L.frame i x w :=
  NativeCompactCore.ofRegularBump_value P L f w hf hc hsub i x hx hp


/-- Ordered coefficient energy on the supplied tangent frame. The caller must
supply the actual metric-orthonormal frame from geometry to interpret this as
the metric norm. It is NEVER the multilinear operator norm. -/
def orderedCoefficientEnergy {d q : ℕ} {V : Type v}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (e : Fin d → NativeE d) (T : NativeOrdered d q V) : ℝ :=
  ∑ a : Fin q → Fin d, ‖T (fun j => e (a j))‖ ^ 2

theorem orderedCoefficientEnergy_nonneg {d q : ℕ} {V : Type v}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (e : Fin d → NativeE d) (T : NativeOrdered d q V) :
    0 ≤ orderedCoefficientEnergy e T := by
  apply Finset.sum_nonneg
  intro a ha
  exact sq_nonneg _

@[simp] theorem orderedCoefficientEnergy_zero {d q : ℕ} {V : Type v}
    [NormedAddCommGroup V] [NormedSpace ℝ V] (e : Fin d → NativeE d) :
    orderedCoefficientEnergy (q := q) e (0 : NativeOrdered d q V) = 0 := by
  simp [orderedCoefficientEnergy]

/-- A compactly supported full native core gives compact support control for
its actual coefficient-energy integrand, with the SAME support witness. -/
theorem orderedZeroJet_energy_support
    {V : A.Chart → Type v} [∀ i, NormedAddCommGroup (V i)]
    [∀ i, InnerProductSpace ℝ (V i)] {B : NativeAdjointData A V}
    {q : ℕ} {Rq : NativeOrderedTensorData A V B q}
    (s : NativeCompactCore.Core A (fun i => NativeOrdered A.dimension q (V i))
      Rq.toNativeLinearTransport)
    (e : ∀ i, A.Model → Fin A.dimension → A.Model) :
    ∃ K : Set M, IsCompact K ∧ ∀ i x, x ∈ A.domain i →
      A.projection i x ∉ K → orderedCoefficientEnergy (e i x) (zeroJet s i x) = 0 := by
  obtain ⟨K,hK,hs⟩ := NativeCompactCore.core_compactlySupported s
  refine ⟨K,hK,?_⟩
  intro i x hx hKx
  rw [zeroJet_apply, hs i x hx hKx, orderedCoefficientEnergy_zero]


/-- Local readouts of the supplied reference coefficient connection and
Levi-Civita connection. These are geometric coefficients, not a presumed jet
operator, estimate, metric norm or completed-domain equality. Actual native
geometry must construct this data and its smooth/overlap readbacks. -/
structure LocalConnectionCoefficients
    (A : NativeAtlasData M) (V : A.Chart → Type v)
    [∀ i, NormedAddCommGroup (V i)] [∀ i, NormedSpace ℝ (V i)] where
  coefficient : ∀ (i : A.Chart), A.Model → A.Model →L[ℝ] V i →L[ℝ] V i
  christoffel : ∀ (i : A.Chart), A.Model → A.Model →L[ℝ] A.Model →L[ℝ] A.Model

/-- Bounded evaluation of a genuine ordered tensor at ALL prescribed slots.
The bound is proved from stock le_opNorm, not inserted as a new assumption. -/
def orderedEvaluation {d q : ℕ} {V : Type v}
    [NormedAddCommGroup V] [NormedSpace ℝ V] (w : Fin q → NativeE d) :
    NativeOrdered d q V →L[ℝ] V :=
  ({ toFun := fun T => T w
     map_add' := by intro T U; rfl
     map_smul' := by intro c T; rfl } : NativeOrdered d q V →ₗ[ℝ] V).mkContinuous
    (∏ j, ‖w j‖) (by
      intro T
      change ‖T w‖ ≤ (∏ j, ‖w j‖) * ‖T‖
      rw [mul_comm]
      exact T.le_opNorm w)

@[simp] theorem orderedEvaluation_apply {d q : ℕ} {V : Type v}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (w : Fin q → NativeE d) (T : NativeOrdered d q V) :
    orderedEvaluation w T = T w := rfl

/-- Evaluating the whole tensor derivative equals differentiating each
literal fixed-slot coefficient. Differentiability is the ordinary local
hypothesis, later supplied by the actual native smooth core. -/
theorem fderiv_orderedEvaluation {d q : ℕ} {V : Type v}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (T : NativeE d → NativeOrdered d q V) (x : NativeE d)
    (w : Fin q → NativeE d) (hT : DifferentiableAt ℝ T x) :
    fderiv ℝ (fun y => T y w) x =
      (orderedEvaluation w).comp (fderiv ℝ T x) :=
  by
    change fderiv ℝ ((orderedEvaluation (V := V) w) ∘ T) x = _
    exact ((orderedEvaluation (V := V) w).hasFDerivAt.comp x hT.hasFDerivAt).fderiv

/-- Package the principal derivative term into a genuine ordered tensor,
with derivative direction first. This is only the principal term; the colour
and EACH tangent-slot correction of covariantStepReadout are not discarded. -/
def orderedDerivativeTensor {d q : ℕ} {V : Type v}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (T : NativeE d → NativeOrdered d q V) (x : NativeE d) :
    NativeOrdered d (q+1) V :=
  (fderiv ℝ T x).uncurryLeft

@[simp] theorem orderedDerivativeTensor_apply {d q : ℕ} {V : Type v}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (T : NativeE d → NativeOrdered d q V) (x : NativeE d)
    (v : Fin (q+1) → NativeE d) :
    orderedDerivativeTensor T x v = (fderiv ℝ T x (v 0)) (Fin.tail v) :=
  ContinuousLinearMap.uncurryLeft_apply _ _

/-- The tensor packaging retains the ENTIRE first derivative, not merely
its diagonal or its restriction to a basis. -/
@[simp] theorem orderedDerivativeTensor_curry {d q : ℕ} {V : Type v}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (T : NativeE d → NativeOrdered d q V) (x : NativeE d) :
    (orderedDerivativeTensor T x).curryLeft = fderiv ℝ T x :=
  ContinuousLinearMap.curry_uncurryLeft _

/-- This is an operator-norm fact about the packaging only, NOT an assertion
that the physical Hilbert coefficient norm equals a multilinear operator norm. -/
theorem orderedDerivativeTensor_operatorNorm {d q : ℕ} {V : Type v}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (T : NativeE d → NativeOrdered d q V) (x : NativeE d) :
    ‖orderedDerivativeTensor T x‖ = ‖fderiv ℝ T x‖ :=
  ContinuousLinearMap.uncurryLeft_norm _

/-- Smoothness of the genuine principal derivative tensor on the original
open chart domain. Infinite smoothness absorbs the derivative loss. -/
theorem orderedDerivativeTensor_smooth {d q : ℕ} {V : Type v}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (T : NativeE d → NativeOrdered d q V) (U : Set (NativeE d))
    (hU : IsOpen U) (hT : ContDiffOn ℝ ∞ T U) :
    ContDiffOn ℝ ∞ (orderedDerivativeTensor T) U := by
  let uncurry : (NativeE d →L[ℝ] NativeOrdered d q V) →L[ℝ]
      NativeOrdered d (q+1) V :=
    (continuousMultilinearCurryLeftEquiv ℝ
      (fun _ : Fin (q+1) => NativeE d) V).symm.toContinuousLinearEquiv.toContinuousLinearMap
  change ContDiffOn ℝ ∞ (fun x => uncurry (fderiv ℝ T x)) U
  exact (uncurry.contDiff (n := ∞)).comp_contDiffOn
    (hT.fderiv_of_isOpen (m := ∞) hU (by simp))

/-- Fixed bounded bilinear composition, used only on actual coefficient
maps. This is a calculus adapter, not an extra connection assumption. -/
theorem clmComp_smooth {E F G X : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {U : Set X} {f : X → F →L[ℝ] G} {g : X → E →L[ℝ] F}
    (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g U) :
    ContDiffOn ℝ ∞ (fun x => (f x).comp (g x)) U := by
  change ContDiffOn ℝ ∞ (fun x => (ContinuousLinearMap.compL ℝ E F G (f x)) (g x)) U
  exact (((ContinuousLinearMap.compL ℝ E F G).contDiff (n := ∞)).comp_contDiffOn hf).clm_apply hg

/-- Fixed first derivative of the all-slot composition polynomial. This is
bounded and linear in the slot perturbation, and its values are bounded
linear maps in the original tensor. -/
def slotLinearization {d q : ℕ} {V : Type v}
    [NormedAddCommGroup V] [NormedSpace ℝ V] :
    (Fin q → NativeE d →L[ℝ] NativeE d) →L[ℝ]
      NativeOrdered d q V →L[ℝ] NativeOrdered d q V :=
  (ContinuousMultilinearMap.compContinuousLinearMapContinuousMultilinear ℝ
    (fun _ : Fin q => NativeE d) (fun _ : Fin q => NativeE d) V).linearDeriv
      (fun _ => ContinuousLinearMap.id ℝ (NativeE d))

section CovariantReadout
variable {V : A.Chart → Type v}
  [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace ℝ (V i)]
variable (C : LocalConnectionCoefficients A V)

/-- The colour connection acts on the tensor VALUE, through actual
continuous postcomposition. This constructs a tensor; no connection operator
or completed norm bound is supplied as a hypothesis. -/
def colourConnectionTensor {q : ℕ} (i : A.Chart) (x : A.Model)
    (T : NativeOrdered A.dimension q (V i)) :
    NativeOrdered A.dimension (q+1) (V i) :=
  (((ContinuousLinearMap.compContinuousMultilinearMapL ℝ
    (fun _ : Fin q => A.Model) (V i) (V i)).flip T).comp
      (C.coefficient i x)).uncurryLeft

@[simp] theorem colourConnectionTensor_apply {q : ℕ} (i : A.Chart)
    (x : A.Model) (T : NativeOrdered A.dimension q (V i))
    (v : Fin (q+1) → A.Model) :
    colourConnectionTensor C i x T v =
      C.coefficient i x (v 0) (T (Fin.tail v)) := rfl

/-- Stock explicit derivative of actual simultaneous slot precomposition
at identity. Its formula contains EVERY slot insertion; the literal finite
sum is proved below rather than supplied as a Data field. -/
def tangentSlotDifferential {q : ℕ} (i : A.Chart)
    (T : NativeOrdered A.dimension q (V i)) :
    (Fin q → A.Model →L[ℝ] A.Model) →L[ℝ] NativeOrdered A.dimension q (V i) :=
  T.fderivCompContinuousLinearMap (fun _ => ContinuousLinearMap.id ℝ A.Model)

theorem tangentSlotDifferential_apply {q : ℕ} (i : A.Chart)
    (T : NativeOrdered A.dimension q (V i))
    (G : Fin q → A.Model →L[ℝ] A.Model) (v : Fin q → A.Model) :
    tangentSlotDifferential i T G v =
      ∑ j : Fin q, T (Function.update v j (G j (v j))) := by
  rw [tangentSlotDifferential, ContinuousMultilinearMap.fderivCompContinuousLinearMap_apply]
  apply Finset.sum_congr rfl
  intro j hj
  congr 1
  funext k
  by_cases h : k = j
  · subst k
    simp
  · simp [Function.update, h]

/-- The stock slot derivative is bilinear in the actual tensor and slot
perturbation. This exposes its smoothness without assuming jet smoothness. -/
theorem tangentSlotDifferential_bilinear {q : ℕ} (i : A.Chart)
    (T : NativeOrdered A.dimension q (V i)) :
    tangentSlotDifferential i T = (slotLinearization (d := A.dimension) (q := q)).flip T := by
  ext G v
  simp [tangentSlotDifferential, slotLinearization,
    ContinuousMultilinearMap.fderivCompContinuousLinearMap,
    ContinuousMultilinearMap.linearDeriv]

/-- Insert the same actual Levi-Civita coefficient in all covariant slots,
then uncurry the derivative direction. -/
def tangentConnectionTensor {q : ℕ} (i : A.Chart) (x : A.Model)
    (T : NativeOrdered A.dimension q (V i)) :
    NativeOrdered A.dimension (q+1) (V i) :=
  ((tangentSlotDifferential i T).comp
    (ContinuousLinearMap.pi (fun _ : Fin q => C.christoffel i x))).uncurryLeft

@[simp] theorem tangentConnectionTensor_apply {q : ℕ} (i : A.Chart)
    (x : A.Model) (T : NativeOrdered A.dimension q (V i))
    (v : Fin (q+1) → A.Model) :
    tangentConnectionTensor C i x T v =
      tangentSlotDifferential i T (fun _ => C.christoffel i x (v 0))
        (Fin.tail v) := rfl

/-- The packaged tangent correction is exactly the original ordered-slot
finite sum, with no missing slot or dimension factor. -/
theorem tangentConnectionTensor_slotSum {q : ℕ} (i : A.Chart)
    (x : A.Model) (T : NativeOrdered A.dimension q (V i))
    (v : Fin (q+1) → A.Model) :
    tangentConnectionTensor C i x T v =
      ∑ j : Fin q, T (Function.update (Fin.tail v) j
        (C.christoffel i x (v 0) (v j.succ))) := by
  rw [tangentConnectionTensor_apply, tangentSlotDifferential_apply]
  rfl

/-- Genuine tensor candidate with all three actual terms, with the original
minus sign for tangent corrections. Equality to covariantStepReadout still
requires the finite-slot derivative and evaluation/derivative readbacks. -/
def orderedCovariantTensor {q : ℕ} (i : A.Chart)
    (T : A.Model → NativeOrdered A.dimension q (V i)) (x : A.Model) :
    NativeOrdered A.dimension (q+1) (V i) :=
  orderedDerivativeTensor T x + colourConnectionTensor C i x (T x) -
    tangentConnectionTensor C i x (T x)

theorem orderedCovariantTensor_apply {q : ℕ} (i : A.Chart)
    (T : A.Model → NativeOrdered A.dimension q (V i)) (x : A.Model)
    (v : Fin (q+1) → A.Model) :
    orderedCovariantTensor C i T x v =
      (fderiv ℝ T x (v 0)) (Fin.tail v) +
      C.coefficient i x (v 0) (T x (Fin.tail v)) -
      tangentSlotDifferential i (T x) (fun _ => C.christoffel i x (v 0))
        (Fin.tail v) := rfl

/-- Actual colour correction preserves chart smoothness by its bounded
bilinear construction. Only primitive coefficient smoothness is required. -/
theorem colourConnectionTensor_smooth {q : ℕ} (i : A.Chart)
    (T : A.Model → NativeOrdered A.dimension q (V i)) (U : Set A.Model)
    (hT : ContDiffOn ℝ ∞ T U)
    (hA : ContDiffOn ℝ ∞ (C.coefficient i) U) :
    ContDiffOn ℝ ∞ (fun x => colourConnectionTensor C i x (T x)) U := by
  let Q := (ContinuousLinearMap.compContinuousMultilinearMapL ℝ
    (fun _ : Fin q => A.Model) (V i) (V i)).flip
  let uncurry := (continuousMultilinearCurryLeftEquiv ℝ
    (fun _ : Fin (q+1) => A.Model) (V i)).symm.toContinuousLinearEquiv.toContinuousLinearMap
  change ContDiffOn ℝ ∞ (fun x => uncurry ((Q (T x)).comp (C.coefficient i x))) U
  exact (uncurry.contDiff (n := ∞)).comp_contDiffOn
    (clmComp_smooth ((Q.contDiff (n := ∞)).comp_contDiffOn hT) hA)

/-- Smoothness of EVERY tangent correction is derived from the fixed slot
bilinear map, not assumed for the covariant jet. -/
theorem tangentConnectionTensor_smooth {q : ℕ} (i : A.Chart)
    (T : A.Model → NativeOrdered A.dimension q (V i)) (U : Set A.Model)
    (hT : ContDiffOn ℝ ∞ T U)
    (hΓ : ContDiffOn ℝ ∞ (C.christoffel i) U) :
    ContDiffOn ℝ ∞ (fun x => tangentConnectionTensor C i x (T x)) U := by
  let Q := (slotLinearization (d := A.dimension) (q := q) (V := V i)).flip
  let diagonal : (A.Model →L[ℝ] A.Model) →L[ℝ]
      (Fin q → A.Model →L[ℝ] A.Model) :=
    ContinuousLinearMap.pi (fun _ => ContinuousLinearMap.id ℝ (A.Model →L[ℝ] A.Model))
  let uncurry := (continuousMultilinearCurryLeftEquiv ℝ
    (fun _ : Fin (q+1) => A.Model) (V i)).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hdiag : ContDiffOn ℝ ∞
      (fun x => ContinuousLinearMap.pi (fun _ : Fin q => C.christoffel i x)) U := by
    change ContDiffOn ℝ ∞ (fun x => diagonal.comp (C.christoffel i x)) U
    exact clmComp_smooth contDiffOn_const hΓ
  simp only [tangentConnectionTensor, tangentSlotDifferential_bilinear]
  change ContDiffOn ℝ ∞ (fun x => uncurry ((Q (T x)).comp
    (ContinuousLinearMap.pi (fun _ : Fin q => C.christoffel i x)))) U
  exact (uncurry.contDiff (n := ∞)).comp_contDiffOn
    (clmComp_smooth ((Q.contDiff (n := ∞)).comp_contDiffOn hT) hdiag)

/-- Actual covariant tensor differentiation preserves infinite smoothness on
open full chart domains, from the two primitive connection coefficients. -/
theorem orderedCovariantTensor_smooth {q : ℕ} (i : A.Chart)
    (T : A.Model → NativeOrdered A.dimension q (V i)) (U : Set A.Model)
    (hU : IsOpen U) (hT : ContDiffOn ℝ ∞ T U)
    (hA : ContDiffOn ℝ ∞ (C.coefficient i) U)
    (hΓ : ContDiffOn ℝ ∞ (C.christoffel i) U) :
    ContDiffOn ℝ ∞ (orderedCovariantTensor C i T) U :=
  ((orderedDerivativeTensor_smooth T U hU hT).add
    (colourConnectionTensor_smooth C i T U hT hA)).sub
      (tangentConnectionTensor_smooth C i T U hT hΓ)

/-- Literal covariant derivative in ordered slots: derivative slot first,
coefficient connection on the colour value, and one tangent-connection
correction for EACH existing covariant slot. No scalar derivative is
substituted for this expression. Packaging as a continuous multilinear tensor
and proving full-native covariance are separate outstanding I02 obligations. -/
def covariantStepReadout {q : ℕ} (i : A.Chart)
    (T : A.Model → (Fin q → A.Model) → V i)
    (x : A.Model) (v : Fin (q+1) → A.Model) : V i :=
  fderiv ℝ (fun y => T y (Fin.tail v)) x (v 0) +
    C.coefficient i x (v 0) (T x (Fin.tail v)) -
    ∑ j : Fin q, T x (Function.update (Fin.tail v) j
      (C.christoffel i x (v 0) (v j.succ)))

/-- Exact raw-versus-packaged covariant derivative identity. The principal
coefficient derivative and EVERY signed tangent correction are matched,
with no extra factor and no change of coefficient connection. -/
theorem orderedCovariantTensor_eq_readout {q : ℕ} (i : A.Chart)
    (T : A.Model → NativeOrdered A.dimension q (V i)) (x : A.Model)
    (hT : DifferentiableAt ℝ T x) (v : Fin (q+1) → A.Model) :
    orderedCovariantTensor C i T x v =
      covariantStepReadout C i (fun y w => T y w) x v := by
  rw [orderedCovariantTensor_apply, tangentSlotDifferential_apply]
  unfold covariantStepReadout
  rw [fderiv_orderedEvaluation T x (Fin.tail v) hT]
  rfl

@[simp] theorem covariantStepReadout_zero {q : ℕ} (i : A.Chart)
    (x : A.Model) (v : Fin (q+1) → A.Model) :
    covariantStepReadout C i (fun _ _ => 0) x v = 0 := by
  simp [covariantStepReadout]

variable {B : NativeAdjointData A V} {q : ℕ}
variable {Rq : NativeOrderedTensorData A V B q}

/-- On the actual smooth full-native core, the derivative/readout bridge
needs NO extra differentiability premise from the caller. Smoothness is
read directly from I01 on the open full uniformizer, including axis points. -/
theorem core_covariantTensor_eq_readout
    (s : NativeCompactCore.Core A (fun i => NativeOrdered A.dimension q (V i))
      Rq.toNativeLinearTransport) (i : A.Chart) (x : A.Model)
    (hx : x ∈ A.domain i) (v : Fin (q+1) → A.Model) :
    orderedCovariantTensor C i (s.val i) x v =
      covariantStepReadout C i (fun y w => s.val i y w) x v := by
  apply orderedCovariantTensor_eq_readout C i (s.val i) x
  exact ((NativeCompactCore.core_smooth s i).contDiffAt
    ((A.domain_open i).mem_nhds hx)).differentiableAt (by simp)

/-- Genuine ordered tensor at EVERY finite covariant order, on the literal
chart fibre. There is no abstract jet-existence field. Smoothness and equality
to the separately defined raw readout are proved from the actual coefficients. -/
def orderedCovariantTensorJet
    (s : NativeCompactCore.Core A (fun i => NativeOrdered A.dimension q (V i))
      Rq.toNativeLinearTransport) :
    (n : ℕ) → (i : A.Chart) → A.Model → NativeOrdered A.dimension (q+n) (V i)
  | 0, i, x => s.val i x
  | n+1, i, x => orderedCovariantTensor C i (orderedCovariantTensorJet s n i) x

@[simp] theorem orderedCovariantTensorJet_zero
    (s : NativeCompactCore.Core A (fun i => NativeOrdered A.dimension q (V i))
      Rq.toNativeLinearTransport) (i : A.Chart) (x : A.Model) :
    orderedCovariantTensorJet C s 0 i x = s.val i x := rfl

@[simp] theorem orderedCovariantTensorJet_succ
    (s : NativeCompactCore.Core A (fun i => NativeOrdered A.dimension q (V i))
      Rq.toNativeLinearTransport) (n : ℕ) (i : A.Chart) (x : A.Model) :
    orderedCovariantTensorJet C s (n+1) i x =
      orderedCovariantTensor C i (orderedCovariantTensorJet C s n i) x := rfl

/-- All higher packaged jets are smooth by induction from the I01 core and
primitive local connection smoothness. No higher-jet regularity field is
accepted. The geometry supplier must prove the two primitive readouts. -/
theorem orderedCovariantTensorJet_smooth
    (s : NativeCompactCore.Core A (fun i => NativeOrdered A.dimension q (V i))
      Rq.toNativeLinearTransport)
    (hA : ∀ i, ContDiffOn ℝ ∞ (C.coefficient i) (A.domain i))
    (hΓ : ∀ i, ContDiffOn ℝ ∞ (C.christoffel i) (A.domain i))
    (n : ℕ) (i : A.Chart) :
    ContDiffOn ℝ ∞ (orderedCovariantTensorJet C s n i) (A.domain i) := by
  induction n with
  | zero => exact NativeCompactCore.core_smooth s i
  | succ n ih =>
    exact orderedCovariantTensor_smooth C i (orderedCovariantTensorJet C s n i)
      (A.domain i) (A.domain_open i) ih (hA i) (hΓ i)

/-- All finite covariant orders, seeded by the SAME I01 core field. This
readout has q+n genuine ordered tangent slots at order n. No smoothness or
linear-map packaging is silently inferred from this recursive definition. -/
def orderedCovariantJetReadout
    (s : NativeCompactCore.Core A (fun i => NativeOrdered A.dimension q (V i))
      Rq.toNativeLinearTransport) :
    (n : ℕ) → (i : A.Chart) → A.Model → (Fin (q+n) → A.Model) → V i
  | 0, i, x, v => zeroJet s i x v
  | n+1, i, x, v => covariantStepReadout C i
      (orderedCovariantJetReadout s n i) x v

@[simp] theorem orderedCovariantJetReadout_zeroOrder
    (s : NativeCompactCore.Core A (fun i => NativeOrdered A.dimension q (V i))
      Rq.toNativeLinearTransport) (i : A.Chart) (x : A.Model)
    (v : Fin q → A.Model) :
    orderedCovariantJetReadout C s 0 i x v = s.val i x v := rfl

@[simp] theorem orderedCovariantJetReadout_succ
    (s : NativeCompactCore.Core A (fun i => NativeOrdered A.dimension q (V i))
      Rq.toNativeLinearTransport) (n : ℕ) (i : A.Chart) (x : A.Model)
    (v : Fin (q+(n+1)) → A.Model) :
    orderedCovariantJetReadout C s (n+1) i x v =
      covariantStepReadout C i (orderedCovariantJetReadout C s n i) x v := rfl


/-- Locality of the full covariant expression: a zero germ is killed by
both the derivative and all connection terms, with no regularity assumption
on the coefficient maps needed for this particular support statement. -/
theorem covariantStepReadout_zero_of_germ {q : ℕ} (i : A.Chart)
    (T : A.Model → (Fin q → A.Model) → V i) (x : A.Model)
    (hpoint : ∀ w, T x w = 0)
    (hgerm : ∀ᶠ y in 𝓝 x, ∀ w, T y w = 0)
    (v : Fin (q+1) → A.Model) : covariantStepReadout C i T x v = 0 := by
  have heq : (fun y => T y (Fin.tail v)) =ᶠ[𝓝 x] (fun _ : A.Model => (0 : V i)) := by
    filter_upwards [hgerm] with y hy
    exact hy _
  have hd : fderiv ℝ (fun y => T y (Fin.tail v)) x = 0 := by
    rw [heq.fderiv_eq]
    simp
  simp [covariantStepReadout, hd, hpoint]

/-- Every finite covariant order has the SAME compact support on the SAME
native carrier. This is an actual locality proof, not an added compact-jet
field. It holds for all full chart lifts and every ordered slot tuple. -/
theorem orderedCovariantJetReadout_preserves_support
    (s : NativeCompactCore.Core A (fun i => NativeOrdered A.dimension q (V i))
      Rq.toNativeLinearTransport) (K : Set M) (hK : IsCompact K)
    (hs : ∀ i x, x ∈ A.domain i → A.projection i x ∉ K → s.val i x = 0)
    (n : ℕ) : ∀ i x, x ∈ A.domain i → A.projection i x ∉ K →
      ∀ v, orderedCovariantJetReadout C s n i x v = 0 := by
  induction n with
  | zero =>
    intro i x hx hnot v
    change s.val i x v = 0
    rw [hs i x hx hnot]
    rfl
  | succ n ih =>
    intro i x hx hnot v
    change covariantStepReadout C i (orderedCovariantJetReadout C s n i) x v = 0
    apply covariantStepReadout_zero_of_germ C i _ x (ih i x hx hnot)
    have hproj : ContinuousAt (A.projection i) x :=
      (A.projection_continuous i).continuousAt ((A.domain_open i).mem_nhds hx)
    have hn : {y | A.projection i y ∉ K} ∈ 𝓝 x :=
      hproj.preimage_mem_nhds (hK.isClosed.isOpen_compl.mem_nhds hnot)
    filter_upwards [(A.domain_open i).mem_nhds hx, hn] with y hy hny
    exact ih i y hy hny

/-- One compact witness works simultaneously for ALL orders, not a new
compact set depending on the requested derivative degree. -/
theorem orderedCovariantJetReadout_common_compactSupport
    (s : NativeCompactCore.Core A (fun i => NativeOrdered A.dimension q (V i))
      Rq.toNativeLinearTransport) :
    ∃ K : Set M, IsCompact K ∧ ∀ n i x, x ∈ A.domain i →
      A.projection i x ∉ K → ∀ v, orderedCovariantJetReadout C s n i x v = 0 := by
  obtain ⟨K,hK,hs⟩ := NativeCompactCore.core_compactlySupported s
  exact ⟨K,hK,fun n => orderedCovariantJetReadout_preserves_support C s K hK hs n⟩

/-- Local equality of raw fields gives equality of the full covariant
expression. All direction-slot perturbations use the SAME pointwise equality. -/
theorem covariantStepReadout_congr_germ {q : ℕ} (i : A.Chart)
    (T U : A.Model → (Fin q → A.Model) → V i) (x : A.Model)
    (hpoint : ∀ w, T x w = U x w)
    (hgerm : ∀ᶠ y in 𝓝 x, ∀ w, T y w = U y w)
    (v : Fin (q+1) → A.Model) :
    covariantStepReadout C i T x v = covariantStepReadout C i U x v := by
  have heq : (fun y => T y (Fin.tail v)) =ᶠ[𝓝 x] (fun y => U y (Fin.tail v)) := by
    filter_upwards [hgerm] with y hy
    exact hy _
  simp only [covariantStepReadout, heq.fderiv_eq, hpoint]

/-- Every packaged higher tensor equals the originally defined raw
covariant expression on full chart domains, from primitive A/Gamma
smoothness and the actual core. No higher-jet equality is an input. -/
theorem orderedCovariantTensorJet_eq_raw
    (s : NativeCompactCore.Core A (fun i => NativeOrdered A.dimension q (V i))
      Rq.toNativeLinearTransport)
    (hA : ∀ i, ContDiffOn ℝ ∞ (C.coefficient i) (A.domain i))
    (hΓ : ∀ i, ContDiffOn ℝ ∞ (C.christoffel i) (A.domain i))
    (n : ℕ) : ∀ i x, x ∈ A.domain i → ∀ v,
      orderedCovariantTensorJet C s n i x v =
        orderedCovariantJetReadout C s n i x v := by
  induction n with
  | zero => intro i x hx v; rfl
  | succ n ih =>
    intro i x hx v
    change orderedCovariantTensor C i (orderedCovariantTensorJet C s n i) x v =
      covariantStepReadout C i (orderedCovariantJetReadout C s n i) x v
    have hd : DifferentiableAt ℝ (orderedCovariantTensorJet C s n i) x :=
      ((orderedCovariantTensorJet_smooth C s hA hΓ n i).contDiffAt
        ((A.domain_open i).mem_nhds hx)).differentiableAt (by simp)
    rw [orderedCovariantTensor_eq_readout C i _ x hd]
    apply covariantStepReadout_congr_germ C i _ _ x (ih i x hx)
    filter_upwards [(A.domain_open i).mem_nhds hx] with y hy
    exact ih i y hy

/-- The genuine packaged tensors, not just scalar readouts, share one
original compact support simultaneously across all derivative orders. -/
theorem orderedCovariantTensorJet_common_compactSupport
    (s : NativeCompactCore.Core A (fun i => NativeOrdered A.dimension q (V i))
      Rq.toNativeLinearTransport)
    (hA : ∀ i, ContDiffOn ℝ ∞ (C.coefficient i) (A.domain i))
    (hΓ : ∀ i, ContDiffOn ℝ ∞ (C.christoffel i) (A.domain i)) :
    ∃ K : Set M, IsCompact K ∧ ∀ n i x, x ∈ A.domain i →
      A.projection i x ∉ K → orderedCovariantTensorJet C s n i x = 0 := by
  obtain ⟨K,hK,hs⟩ := orderedCovariantJetReadout_common_compactSupport C s
  refine ⟨K,hK,?_⟩
  intro n i x hx hnot
  apply ContinuousMultilinearMap.ext
  intro v
  rw [orderedCovariantTensorJet_eq_raw C s hA hΓ n i x hx v]
  exact hs n i x hx hnot v

/-- Locality of the packaged covariant tensor itself. -/
theorem orderedCovariantTensor_congr_germ {q : ℕ} (i : A.Chart)
    (T U : A.Model → NativeOrdered A.dimension q (V i)) (x : A.Model)
    (hpoint : T x = U x) (hgerm : T =ᶠ[𝓝 x] U) :
    orderedCovariantTensor C i T x = orderedCovariantTensor C i U x := by
  simp only [orderedCovariantTensor, orderedDerivativeTensor, hgerm.fderiv_eq, hpoint]

/-- Linearity of the complete covariant expression, with every connection
term present. Differentiability is only the local ordinary input here. -/
theorem orderedCovariantTensor_add {q : ℕ} (i : A.Chart)
    (T U : A.Model → NativeOrdered A.dimension q (V i)) (x : A.Model)
    (hT : DifferentiableAt ℝ T x) (hU : DifferentiableAt ℝ U x) :
    orderedCovariantTensor C i (fun y => T y + U y) x =
      orderedCovariantTensor C i T x + orderedCovariantTensor C i U x := by
  have hd : fderiv ℝ (fun y => T y + U y) x = fderiv ℝ T x + fderiv ℝ U x :=
    (hT.hasFDerivAt.add hU.hasFDerivAt).fderiv
  ext v
  simp only [orderedCovariantTensor_apply, hd, ContinuousMultilinearMap.add_apply,
    ContinuousLinearMap.add_apply, tangentSlotDifferential_bilinear, map_add]
  abel

theorem orderedCovariantTensor_smul {q : ℕ} (i : A.Chart)
    (T : A.Model → NativeOrdered A.dimension q (V i)) (x : A.Model)
    (hT : DifferentiableAt ℝ T x) (c : ℝ) :
    orderedCovariantTensor C i (fun y => c • T y) x =
      c • orderedCovariantTensor C i T x := by
  have hd : fderiv ℝ (fun y => c • T y) x = c • fderiv ℝ T x :=
    (hT.hasFDerivAt.const_smul c).fderiv
  ext v
  simp only [orderedCovariantTensor_apply, hd, ContinuousMultilinearMap.smul_apply,
    ContinuousLinearMap.smul_apply, tangentSlotDifferential_bilinear, map_smul,
    smul_add, smul_sub]

/-- Additivity of every actual packaged jet on the full native domain. -/
theorem orderedCovariantTensorJet_add
    (s t : NativeCompactCore.Core A (fun i => NativeOrdered A.dimension q (V i))
      Rq.toNativeLinearTransport)
    (hA : ∀ i, ContDiffOn ℝ ∞ (C.coefficient i) (A.domain i))
    (hΓ : ∀ i, ContDiffOn ℝ ∞ (C.christoffel i) (A.domain i))
    (n : ℕ) : ∀ i x, x ∈ A.domain i →
      orderedCovariantTensorJet C (s+t) n i x =
        orderedCovariantTensorJet C s n i x + orderedCovariantTensorJet C t n i x := by
  induction n with
  | zero => intro i x hx; rfl
  | succ n ih =>
    intro i x hx
    have hgerm : orderedCovariantTensorJet C (s+t) n i =ᶠ[𝓝 x]
        (fun y => orderedCovariantTensorJet C s n i y + orderedCovariantTensorJet C t n i y) := by
      filter_upwards [(A.domain_open i).mem_nhds hx] with y hy
      exact ih i y hy
    rw [orderedCovariantTensorJet_succ, orderedCovariantTensorJet_succ,
      orderedCovariantTensorJet_succ]
    rw [orderedCovariantTensor_congr_germ C i _ _ x (ih i x hx) hgerm]
    apply orderedCovariantTensor_add
    · exact ((orderedCovariantTensorJet_smooth C s hA hΓ n i).contDiffAt
        ((A.domain_open i).mem_nhds hx)).differentiableAt (by simp)
    · exact ((orderedCovariantTensorJet_smooth C t hA hΓ n i).contDiffAt
        ((A.domain_open i).mem_nhds hx)).differentiableAt (by simp)

/-- Real scalar linearity of every actual packaged jet on the full domain. -/
theorem orderedCovariantTensorJet_smul
    (s : NativeCompactCore.Core A (fun i => NativeOrdered A.dimension q (V i))
      Rq.toNativeLinearTransport)
    (hA : ∀ i, ContDiffOn ℝ ∞ (C.coefficient i) (A.domain i))
    (hΓ : ∀ i, ContDiffOn ℝ ∞ (C.christoffel i) (A.domain i))
    (c : ℝ) (n : ℕ) : ∀ i x, x ∈ A.domain i →
      orderedCovariantTensorJet C (c • s) n i x = c • orderedCovariantTensorJet C s n i x := by
  induction n with
  | zero => intro i x hx; rfl
  | succ n ih =>
    intro i x hx
    have hgerm : orderedCovariantTensorJet C (c • s) n i =ᶠ[𝓝 x]
        (fun y => c • orderedCovariantTensorJet C s n i y) := by
      filter_upwards [(A.domain_open i).mem_nhds hx] with y hy
      exact ih i y hy
    rw [orderedCovariantTensorJet_succ, orderedCovariantTensorJet_succ]
    rw [orderedCovariantTensor_congr_germ C i _ _ x (ih i x hx) hgerm]
    apply orderedCovariantTensor_smul
    exact ((orderedCovariantTensorJet_smooth C s hA hΓ n i).contDiffAt
      ((A.domain_open i).mem_nhds hx)).differentiableAt (by simp)

/-- Actual jet evaluation is a linear map from the ORIGINAL I01 core.
This is the concrete input for the norm quotient, not an assumed jet map. -/
def nativeJetAtLinear
    (hA : ∀ i, ContDiffOn ℝ ∞ (C.coefficient i) (A.domain i))
    (hΓ : ∀ i, ContDiffOn ℝ ∞ (C.christoffel i) (A.domain i))
    (n : ℕ) (i : A.Chart) (x : A.Model) (hx : x ∈ A.domain i) :
    NativeCompactCore.Core A (fun i => NativeOrdered A.dimension q (V i))
      Rq.toNativeLinearTransport →ₗ[ℝ] NativeOrdered A.dimension (q+n) (V i) where
  toFun s := orderedCovariantTensorJet C s n i x
  map_add' s t := orderedCovariantTensorJet_add C s t hA hΓ n i x hx
  map_smul' c s := orderedCovariantTensorJet_smul C s hA hΓ c n i x hx

end CovariantReadout


/-- Literal consumer of GG37: the I02 coefficient integrand is exactly the
constructed genuine SD Hilbert norm, on the SAME star-fixed values. The
actual metric-orthonormal frame remains the geometry constructor's output. -/
theorem selfDual_energy_calibration
    {V : A.Chart → Type v} [∀ i, NormedAddCommGroup (V i)]
    [∀ i, InnerProductSpace ℝ (V i)] (H : NativeHodgeTwoData A V)
    (i : A.Chart) (x : A.Model) (e : A.Model ≃L[ℝ] A.Model)
    (colour : V i ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))
    (T : Geometry.GG37.GenuineSDMetric A V H i x e colour) :
    orderedCoefficientEnergy
      (fun a => e (EuclideanSpace.basisFun (Fin A.dimension) ℝ a))
      T.val.toContinuousMultilinearMap = ‖T‖^2 := by
  change (∑ index : Fin 2 → Fin A.dimension,
    ‖T.val (fun j => e (EuclideanSpace.basisFun (Fin A.dimension) ℝ (index j)))‖^2) = ‖T‖^2
  exact (Geometry.GG37.genuineMetric_norm_sq A V H i x e colour T).symm

/-- Specialize the norm calibration to the frame CONSTRUCTED from the
SAME native metric, removing the independently supplied tangent frame from
this consumer. This does not assert smooth dependence of that frame. -/
theorem nativeSelfDual_energy_calibration
    {V : A.Chart → Type v} [∀ i, NormedAddCommGroup (V i)]
    [∀ i, InnerProductSpace ℝ (V i)] (H : NativeHodgeTwoData A V)
    (g : NativeMetricData A) (i : A.Chart) (x : A.Model) (hx : x ∈ A.domain i)
    (colour : V i ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))
    (T : Geometry.GG37.GenuineSDMetric A V H i x
      (Geometry.GG37.nativeMetricFrameCLE A g i x hx) colour) :
    orderedCoefficientEnergy (Geometry.GG37.nativeMetricFrame A g i x)
      T.val.toContinuousMultilinearMap = ‖T‖^2 := by
  change (∑ index : Fin 2 → Fin A.dimension,
    ‖T.val (fun j => Geometry.GG37.nativeMetricFrame A g i x (index j))‖^2) = ‖T‖^2
  exact (Geometry.GG37.nativeGenuineMetric_norm_sq A V H g i x hx colour T).symm

/-- Actual target integrand: scalar plus genuine SD coefficient energy. -/
def targetCoefficientEnergy
    {V : A.Chart → Type v} [∀ i, NormedAddCommGroup (V i)]
    [∀ i, InnerProductSpace ℝ (V i)] (H : NativeHodgeTwoData A V)
    (i : A.Chart) (x : A.Model) (e : A.Model ≃L[ℝ] A.Model)
    (colour : V i ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))
    (f : V i) (T : Geometry.GG37.GenuineSDMetric A V H i x e colour) : ℝ :=
  ‖f‖^2 + orderedCoefficientEnergy
    (fun a => e (EuclideanSpace.basisFun (Fin A.dimension) ℝ a))
    T.val.toContinuousMultilinearMap

theorem targetCoefficientEnergy_calibration
    {V : A.Chart → Type v} [∀ i, NormedAddCommGroup (V i)]
    [∀ i, InnerProductSpace ℝ (V i)] (H : NativeHodgeTwoData A V)
    (i : A.Chart) (x : A.Model) (e : A.Model ≃L[ℝ] A.Model)
    (colour : V i ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))
    (f : V i) (T : Geometry.GG37.GenuineSDMetric A V H i x e colour) :
    targetCoefficientEnergy H i x e colour f T = ‖f‖^2 + ‖T‖^2 := by
  unfold targetCoefficientEnergy
  rw [selfDual_energy_calibration]


/-- The literal finite coefficient integrand used after chart localization.
The index may enumerate all orders and all ordered frame slots together. -/
def finiteCoefficientEnergy {ι : Type*} [Fintype ι] {d : ℕ} {W : Type*}
    [NormedAddCommGroup W] (f : ι → NativeE d → W) (x : NativeE d) : ℝ :=
  ∑ a : ι, ‖f a x‖^2

/-- Finite integrability is derived from actual continuous localized
coefficients and their common compact support. It is not an assumption in
the jet Data. Native frame/density localization must provide these concrete
coefficients; that construction is still distinct from this integration law. -/
theorem finiteCoefficientEnergy_integrable
    {ι : Type*} [Fintype ι] {d : ℕ} {W : Type*} [NormedAddCommGroup W]
    (f : ι → NativeE d → W) (hf : ∀ a, Continuous (f a))
    (K : Set (NativeE d)) (hK : IsCompact K)
    (hs : ∀ a x, x ∉ K → f a x = 0)
    (μ : MeasureTheory.Measure (NativeE d))
    [MeasureTheory.IsFiniteMeasureOnCompacts μ] :
    MeasureTheory.Integrable (finiteCoefficientEnergy f) μ := by
  have hc : Continuous (finiteCoefficientEnergy f) := by
    unfold finiteCoefficientEnergy
    exact continuous_finset_sum _ (fun a ha => (hf a).norm.pow 2)
  have hsupport : HasCompactSupport (finiteCoefficientEnergy f) := by
    apply HasCompactSupport.intro hK
    intro x hx
    unfold finiteCoefficientEnergy
    apply Finset.sum_eq_zero
    intro a ha
    rw [hs a x hx]
    simp
  exact hc.integrable_of_hasCompactSupport hsupport

/-- Actual integral definition, not a substituted ambient operator norm.
The preceding theorem prevents the nonintegrable-default-zero branch once
its native localized coefficient inputs are constructed. -/
def finiteCoefficientEnergyIntegral
    {ι : Type*} [Fintype ι] {d : ℕ} {W : Type*} [NormedAddCommGroup W]
    (f : ι → NativeE d → W) (μ : MeasureTheory.Measure (NativeE d)) : ℝ :=
  ∫ x, finiteCoefficientEnergy f x ∂μ


/-- Include the actual smooth local density and cutoff/weight factor. Compact
support is inherited from the coefficient family, not imposed on the density.
This permits noncompact charts and the original weighted settings. -/
theorem weightedFiniteCoefficientEnergy_integrable
    {ι : Type*} [Fintype ι] {d : ℕ} {W : Type*} [NormedAddCommGroup W]
    (f : ι → NativeE d → W) (hf : ∀ a, Continuous (f a))
    (K : Set (NativeE d)) (hK : IsCompact K)
    (hs : ∀ a x, x ∉ K → f a x = 0)
    (density : NativeE d → ℝ) (hDensity : Continuous density)
    (μ : MeasureTheory.Measure (NativeE d))
    [MeasureTheory.IsFiniteMeasureOnCompacts μ] :
    MeasureTheory.Integrable (fun x => density x * finiteCoefficientEnergy f x) μ := by
  have hc : Continuous (fun x => density x * finiteCoefficientEnergy f x) := by
    apply hDensity.mul
    unfold finiteCoefficientEnergy
    exact continuous_finset_sum _ (fun a ha => (hf a).norm.pow 2)
  have hsupport : HasCompactSupport (fun x => density x * finiteCoefficientEnergy f x) := by
    apply HasCompactSupport.intro hK
    intro x hx
    have hz : finiteCoefficientEnergy f x = 0 := by
      unfold finiteCoefficientEnergy
      apply Finset.sum_eq_zero
      intro a ha
      rw [hs a x hx]
      simp
    rw [hz, mul_zero]
  exact hc.integrable_of_hasCompactSupport hsupport

/-- The chart contribution retains the literal cyclic uniformizer divisor.
Density is the actual metric density times partition/weight factor once the
geometry readout has been constructed. This definition alone does NOT claim
partition independence or identify an arbitrary density with that readout. -/
def nativeChartEnergy
    {ι : Type*} [Fintype ι] {d : ℕ} {W : Type*} [NormedAddCommGroup W]
    (order : ℕ) (density : NativeE d → ℝ) (f : ι → NativeE d → W)
    (μ : MeasureTheory.Measure (NativeE d)) : ℝ :=
  (order : ℝ)⁻¹ * ∫ x, density x * finiteCoefficientEnergy f x ∂μ

theorem nativeChartEnergy_nonneg
    {ι : Type*} [Fintype ι] {d : ℕ} {W : Type*} [NormedAddCommGroup W]
    (order : ℕ) (density : NativeE d → ℝ) (f : ι → NativeE d → W)
    (μ : MeasureTheory.Measure (NativeE d)) (hDensity : ∀ x, 0 ≤ density x) :
    0 ≤ nativeChartEnergy order density f μ := by
  unfold nativeChartEnergy
  apply mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg order))
  apply MeasureTheory.integral_nonneg
  intro x
  apply mul_nonneg (hDensity x)
  apply Finset.sum_nonneg
  intro a ha
  exact sq_nonneg _

/-- Finite native chart assembly; the index family can combine derivative
order with all tensor slots in each chart without flattening actual fibres. -/
def finiteNativeEnergy
    {I : Type*} [Fintype I] {J : I → Type*} [∀ i, Fintype (J i)]
    {d : ℕ} {W : I → Type*} [∀ i, NormedAddCommGroup (W i)]
    (order : I → ℕ) (density : I → NativeE d → ℝ)
    (f : ∀ i, J i → NativeE d → W i)
    (μ : I → MeasureTheory.Measure (NativeE d)) : ℝ :=
  ∑ i, nativeChartEnergy (order i) (density i) (f i) (μ i)

theorem finiteNativeEnergy_nonneg
    {I : Type*} [Fintype I] {J : I → Type*} [∀ i, Fintype (J i)]
    {d : ℕ} {W : I → Type*} [∀ i, NormedAddCommGroup (W i)]
    (order : I → ℕ) (density : I → NativeE d → ℝ)
    (f : ∀ i, J i → NativeE d → W i)
    (μ : I → MeasureTheory.Measure (NativeE d))
    (hDensity : ∀ i x, 0 ≤ density i x) :
    0 ≤ finiteNativeEnergy order density f μ := by
  apply Finset.sum_nonneg
  intro i hi
  exact nativeChartEnergy_nonneg (order i) (density i) (f i) (μ i) (hDensity i)

/-- Actual standard-coordinate coefficients of the supplied frame. -/
def orderedFrameCoordinates {d : ℕ} (e : Fin d → NativeE d) (j s : Fin d) : ℝ :=
  (EuclideanSpace.basisFun (Fin d) ℝ).toBasis.repr (e s) j

/-- Expand ALL ordered slots in the literal standard native basis. -/
theorem ordered_frame_expansion {d q : ℕ} {V : Type v}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (e : Fin d → NativeE d) (T : NativeOrdered d q V) (a : Fin q → Fin d) :
    T (fun j => e (a j)) =
      ∑ b : Fin q → Fin d, (∏ j, orderedFrameCoordinates e (b j) (a j)) •
        T (fun j => EuclideanSpace.basisFun (Fin d) ℝ (b j)) := by
  classical
  have he (j : Fin q) : e (a j) = ∑ k : Fin d,
      orderedFrameCoordinates e k (a j) • EuclideanSpace.basisFun (Fin d) ℝ k :=
    ((EuclideanSpace.basisFun (Fin d) ℝ).toBasis.sum_repr (e (a j))).symm
  calc
    _ = T (fun j => ∑ k : Fin d,
        orderedFrameCoordinates e k (a j) • EuclideanSpace.basisFun (Fin d) ℝ k) := by
      congr 1
      funext j
      exact he j
    _ = _ := by
      rw [T.map_sum]
      apply Finset.sum_congr rfl
      intro b hb
      exact T.map_smul_univ _ _

/-- Finite product-of-sums identity for all slots, including zero slots. -/
theorem ordered_frame_monomial_contraction {d q : ℕ}
    (e : Fin d → NativeE d) (b c : Fin q → Fin d) :
    (∑ a : Fin q → Fin d,
      (∏ j, orderedFrameCoordinates e (b j) (a j)) *
        (∏ j, orderedFrameCoordinates e (c j) (a j))) =
    ∏ j, ∑ s : Fin d, orderedFrameCoordinates e (b j) s *
      orderedFrameCoordinates e (c j) s := by
  classical
  simp_rw [← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun j s =>
    orderedFrameCoordinates e (b j) s * orderedFrameCoordinates e (c j) s)).symm

/-- Mixed all-order frame contraction. No smooth frame selection is needed:
only the coordinate Gram contraction remains on the right side. -/
theorem ordered_frame_inner_contraction {d q : ℕ} {V : Type v}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (e : Fin d → NativeE d) (T U : NativeOrdered d q V) :
    (∑ a : Fin q → Fin d, inner ℝ (T (fun j => e (a j))) (U (fun j => e (a j)))) =
    ∑ b : Fin q → Fin d, ∑ c : Fin q → Fin d,
      (∏ j, ∑ s : Fin d, orderedFrameCoordinates e (b j) s *
        orderedFrameCoordinates e (c j) s) *
      inner ℝ (T (fun j => EuclideanSpace.basisFun (Fin d) ℝ (b j)))
        (U (fun j => EuclideanSpace.basisFun (Fin d) ℝ (c j))) := by
  classical
  calc
    _ = ∑ a : Fin q → Fin d, ∑ b : Fin q → Fin d, ∑ c : Fin q → Fin d,
        ((∏ j, orderedFrameCoordinates e (b j) (a j)) *
          (∏ j, orderedFrameCoordinates e (c j) (a j))) *
        inner ℝ (T (fun j => EuclideanSpace.basisFun (Fin d) ℝ (b j)))
          (U (fun j => EuclideanSpace.basisFun (Fin d) ℝ (c j))) := by
      apply Finset.sum_congr rfl
      intro a ha
      rw [ordered_frame_expansion e T a, ordered_frame_expansion e U a]
      simp only [sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro b hb
      apply Finset.sum_congr rfl
      intro c hc
      ring
    _ = ∑ b : Fin q → Fin d, ∑ c : Fin q → Fin d,
        (∑ a : Fin q → Fin d, (∏ j, orderedFrameCoordinates e (b j) (a j)) *
          (∏ j, orderedFrameCoordinates e (c j) (a j))) *
        inner ℝ (T (fun j => EuclideanSpace.basisFun (Fin d) ℝ (b j)))
          (U (fun j => EuclideanSpace.basisFun (Fin d) ℝ (c j))) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro b hb
      rw [Finset.sum_comm]
      simp only [Finset.sum_mul]
    _ = _ := by simp only [ordered_frame_monomial_contraction]

open KnotHolonomy.ContractRevision20261109.SourcePositiveMetricGram

/-- Literal all-order intrinsic contraction in the fixed native basis.
The coefficient matrix is the inverse of the SAME actual metric Gram. -/
def nativeOrderedPairing
    {V : A.Chart → Type v} [∀ i, NormedAddCommGroup (V i)]
    [∀ i, InnerProductSpace ℝ (V i)] {q : ℕ}
    (g : NativeMetricData A) (i : A.Chart) (x : A.Model)
    (T U : NativeOrdered A.dimension q (V i)) : ℝ :=
  ∑ b : Fin q → Fin A.dimension, ∑ c : Fin q → Fin A.dimension,
    (∏ j, (metricGram (EuclideanSpace.basisFun (Fin A.dimension) ℝ).toBasis
      (g.tensor i x))⁻¹ (b j) (c j)) *
    inner ℝ (T (fun j => EuclideanSpace.basisFun (Fin A.dimension) ℝ (b j)))
      (U (fun j => EuclideanSpace.basisFun (Fin A.dimension) ℝ (c j)))

/-- All-q frame/inverse-Gram equality, using the actual metric's proved
coordinate Gram law, with no assumed norm identity or smooth frame. -/
theorem nativeOrderedPairing_eq_frame
    {V : A.Chart → Type v} [∀ i, NormedAddCommGroup (V i)]
    [∀ i, InnerProductSpace ℝ (V i)] {q : ℕ}
    (g : NativeMetricData A) (i : A.Chart) (x : A.Model) (hx : x ∈ A.domain i)
    (T U : NativeOrdered A.dimension q (V i)) :
    (∑ a : Fin q → Fin A.dimension,
      inner ℝ (T (fun j => Geometry.GG37.nativeMetricFrame A g i x (a j)))
        (U (fun j => Geometry.GG37.nativeMetricFrame A g i x (a j)))) =
      nativeOrderedPairing g i x T U := by
  classical
  have hP (j k : Fin A.dimension) :
      (∑ s : Fin A.dimension,
        orderedFrameCoordinates (Geometry.GG37.nativeMetricFrame A g i x) j s *
        orderedFrameCoordinates (Geometry.GG37.nativeMetricFrame A g i x) k s) =
      (metricGram (EuclideanSpace.basisFun (Fin A.dimension) ℝ).toBasis
        (g.tensor i x))⁻¹ j k := by
    rw [Geometry.GG37.nativeMetricFrame_inverseGram A g i x hx]
    rfl
  rw [ordered_frame_inner_contraction]
  simp only [hP, nativeOrderedPairing]

/-- The actual all-order norm integrand has an intrinsic fixed-basis formula,
including q=0 and every higher covariant degree; no operator norm is used. -/
theorem nativeOrderedEnergy_eq_intrinsic
    {V : A.Chart → Type v} [∀ i, NormedAddCommGroup (V i)]
    [∀ i, InnerProductSpace ℝ (V i)] {q : ℕ}
    (g : NativeMetricData A) (i : A.Chart) (x : A.Model) (hx : x ∈ A.domain i)
    (T : NativeOrdered A.dimension q (V i)) :
    orderedCoefficientEnergy (Geometry.GG37.nativeMetricFrame A g i x) T =
      nativeOrderedPairing g i x T T := by
  simpa only [real_inner_self_eq_norm_sq, orderedCoefficientEnergy] using
    nativeOrderedPairing_eq_frame g i x hx T T

/-- Fixed-coordinate evaluation of a smooth actual tensor field is smooth. -/
theorem orderedEvaluation_smooth {d q : ℕ} {V : Type v}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (T : NativeE d → NativeOrdered d q V) (S : Set (NativeE d))
    (hT : ContDiffOn ℝ ∞ T S) (w : Fin q → NativeE d) :
    ContDiffOn ℝ ∞ (fun x => T x w) S := by
  change ContDiffOn ℝ ∞ (orderedEvaluation (V := V) w ∘ T) S
  exact ((orderedEvaluation (V := V) w).contDiff (n := ∞)).comp_contDiffOn hT

/-- Intrinsic all-order pairing is smooth in the actual chart metric and
actual tensor fields. Preferred-frame smoothness is NOT a premise. -/
theorem nativeOrderedPairing_smooth
    {V : A.Chart → Type v} [∀ i, NormedAddCommGroup (V i)]
    [∀ i, InnerProductSpace ℝ (V i)] {q : ℕ}
    (g : NativeMetricData A) (i : A.Chart)
    (T U : A.Model → NativeOrdered A.dimension q (V i))
    (hT : ContDiffOn ℝ ∞ T (A.domain i)) (hU : ContDiffOn ℝ ∞ U (A.domain i)) :
    ContDiffOn ℝ ∞ (fun x => nativeOrderedPairing g i x (T x) (U x)) (A.domain i) := by
  classical
  unfold nativeOrderedPairing
  apply ContDiffOn.sum
  intro b hb
  apply ContDiffOn.sum
  intro c hc
  apply ContDiffOn.mul
  · apply contDiffOn_prod
    intro j hj
    exact Geometry.GG37.nativeInverseGramEntry_smooth A g i (b j) (c j)
  · exact ContDiffOn.inner ℝ (orderedEvaluation_smooth T (A.domain i) hT _)
      (orderedEvaluation_smooth U (A.domain i) hU _)

/-- The actual SAME-metric energy of a packaged native covariant jet. -/
def nativeJetEnergy
    {V : A.Chart → Type v} [∀ i, NormedAddCommGroup (V i)]
    [∀ i, InnerProductSpace ℝ (V i)] {B : NativeAdjointData A V}
    {q : ℕ} {Rq : NativeOrderedTensorData A V B q}
    (C : LocalConnectionCoefficients A V) (g : NativeMetricData A)
    (s : NativeCompactCore.Core A (fun i => NativeOrdered A.dimension q (V i))
      Rq.toNativeLinearTransport) (m : ℕ) (i : A.Chart) (x : A.Model) : ℝ :=
  ∑ n ∈ Finset.range (m+1), orderedCoefficientEnergy
    (Geometry.GG37.nativeMetricFrame A g i x) (orderedCovariantTensorJet C s n i x)

/-- Finite actual jet energies are smooth on every full chart, without a
smooth preferred-frame premise or assumed higher-jet estimate. -/
theorem nativeJetEnergy_smooth
    {V : A.Chart → Type v} [∀ i, NormedAddCommGroup (V i)]
    [∀ i, InnerProductSpace ℝ (V i)] {B : NativeAdjointData A V}
    {q : ℕ} {Rq : NativeOrderedTensorData A V B q}
    (C : LocalConnectionCoefficients A V) (g : NativeMetricData A)
    (s : NativeCompactCore.Core A (fun i => NativeOrdered A.dimension q (V i))
      Rq.toNativeLinearTransport)
    (hA : ∀ i, ContDiffOn ℝ ∞ (C.coefficient i) (A.domain i))
    (hΓ : ∀ i, ContDiffOn ℝ ∞ (C.christoffel i) (A.domain i))
    (m : ℕ) (i : A.Chart) : ContDiffOn ℝ ∞ (nativeJetEnergy C g s m i) (A.domain i) := by
  classical
  unfold nativeJetEnergy
  apply ContDiffOn.sum
  intro n hn
  have hjet := orderedCovariantTensorJet_smooth C s hA hΓ n i
  apply (nativeOrderedPairing_smooth g i _ _ hjet hjet).congr
  intro x hx
  exact (nativeOrderedEnergy_eq_intrinsic (V := V) (q := q+n) g i x hx
    (orderedCovariantTensorJet C s n i x))

/-- Simultaneous compact support of every finite-order actual norm integrand
is derived from genuine tensor support, not assumed as an integration input. -/
theorem nativeJetEnergy_common_support
    {V : A.Chart → Type v} [∀ i, NormedAddCommGroup (V i)]
    [∀ i, InnerProductSpace ℝ (V i)] {B : NativeAdjointData A V}
    {q : ℕ} {Rq : NativeOrderedTensorData A V B q}
    (C : LocalConnectionCoefficients A V) (g : NativeMetricData A)
    (s : NativeCompactCore.Core A (fun i => NativeOrdered A.dimension q (V i))
      Rq.toNativeLinearTransport)
    (hA : ∀ i, ContDiffOn ℝ ∞ (C.coefficient i) (A.domain i))
    (hΓ : ∀ i, ContDiffOn ℝ ∞ (C.christoffel i) (A.domain i)) :
    ∃ K : Set M, IsCompact K ∧ ∀ m i x, x ∈ A.domain i →
      A.projection i x ∉ K → nativeJetEnergy C g s m i x = 0 := by
  obtain ⟨K,hK,hs⟩ := orderedCovariantTensorJet_common_compactSupport C s hA hΓ
  refine ⟨K,hK,?_⟩
  intro m i x hx hnot
  unfold nativeJetEnergy
  apply Finset.sum_eq_zero
  intro n hn
  rw [hs n i x hx hnot, orderedCoefficientEnergy_zero]

/-- Literal chart cutoff times density/weight times actual energy, extended
by zero outside the native domain. The cutoff support stays strictly inside. -/
def localizedChartEnergy {d : ℕ} (U : Set (NativeE d))
    (cutoff density energy : NativeE d → ℝ) (x : NativeE d) : ℝ :=
  U.indicator (fun y => cutoff y * (density y * energy y)) x

/-- Chart-local continuity suffices: the compact cutoff controls the zero
extension, so neither the metric nor the energy must be smooth outside U. -/
theorem localizedChartEnergy_continuous {d : ℕ}
    (U : Set (NativeE d)) (hU : IsOpen U)
    (cutoff density energy : NativeE d → ℝ)
    (hc : Continuous cutoff) (hd : ContinuousOn density U) (he : ContinuousOn energy U)
    (hsub : tsupport cutoff ⊆ U) :
    Continuous (localizedChartEnergy U cutoff density energy) := by
  classical
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases hx : x ∈ U
  · have hcalc : ContinuousAt (fun y => cutoff y * (density y * energy y)) x :=
      hc.continuousAt.mul ((hd.continuousAt (hU.mem_nhds hx)).mul
        (he.continuousAt (hU.mem_nhds hx)))
    have heq : localizedChartEnergy U cutoff density energy =ᶠ[𝓝 x]
        (fun y => cutoff y * (density y * energy y)) := by
      filter_upwards [hU.mem_nhds hx] with y hy
      simp only [localizedChartEnergy, Set.indicator_of_mem hy]
    exact hcalc.congr_of_eventuallyEq heq
  · have hn : x ∉ tsupport cutoff := fun h => hx (hsub h)
    have hclosed : IsClosed (tsupport cutoff) := isClosed_closure
    have heq : localizedChartEnergy U cutoff density energy =ᶠ[𝓝 x]
        (fun _ : NativeE d => (0 : ℝ)) := by
      filter_upwards [hclosed.isOpen_compl.mem_nhds hn] with y hy
      have hz : cutoff y = 0 := by
        by_contra h
        exact hy (subset_tsupport cutoff h)
      by_cases hyU : y ∈ U <;> simp [localizedChartEnergy, hyU, hz]
    exact continuousAt_const.congr_of_eventuallyEq heq

/-- The zero-extended local integrand has support within the actual cutoff
support, independently of the noncompact weight or chart domain. -/
theorem localizedChartEnergy_hasCompactSupport {d : ℕ}
    (U : Set (NativeE d)) (cutoff density energy : NativeE d → ℝ)
    (hc : HasCompactSupport cutoff) :
    HasCompactSupport (localizedChartEnergy U cutoff density energy) := by
  classical
  apply HasCompactSupport.intro hc
  intro x hx
  have hz : cutoff x = 0 := by
    by_contra h
    exact hx (subset_tsupport cutoff h)
  by_cases hxU : x ∈ U <;> simp [localizedChartEnergy, hxU, hz]

/-- Honest finite integrability of the actual localized chart expression,
proved rather than accepted as a data field. -/
theorem localizedChartEnergy_integrable {d : ℕ}
    (U : Set (NativeE d)) (hU : IsOpen U)
    (cutoff density energy : NativeE d → ℝ)
    (hc : Continuous cutoff) (hcompact : HasCompactSupport cutoff)
    (hd : ContinuousOn density U) (he : ContinuousOn energy U)
    (hsub : tsupport cutoff ⊆ U) (μ : MeasureTheory.Measure (NativeE d))
    [MeasureTheory.IsFiniteMeasureOnCompacts μ] :
    MeasureTheory.Integrable (localizedChartEnergy U cutoff density energy) μ :=
  (localizedChartEnergy_continuous U hU cutoff density energy hc hd he hsub).integrable_of_hasCompactSupport
      (localizedChartEnergy_hasCompactSupport U cutoff density energy hcompact)

/-- Specialization to the actual finite-order native jet energy. Primitive
connection smoothness, actual chart density continuity and an actual compact
cutoff supply the proof; no preferred-frame smoothness or integrability
hypothesis is introduced. -/
theorem nativeJetEnergy_localized_integrable
    {V : A.Chart → Type v} [∀ i, NormedAddCommGroup (V i)]
    [∀ i, InnerProductSpace ℝ (V i)] {B : NativeAdjointData A V}
    {q : ℕ} {Rq : NativeOrderedTensorData A V B q}
    (C : LocalConnectionCoefficients A V) (g : NativeMetricData A)
    (s : NativeCompactCore.Core A (fun i => NativeOrdered A.dimension q (V i))
      Rq.toNativeLinearTransport)
    (hA : ∀ i, ContDiffOn ℝ ∞ (C.coefficient i) (A.domain i))
    (hΓ : ∀ i, ContDiffOn ℝ ∞ (C.christoffel i) (A.domain i))
    (m : ℕ) (i : A.Chart) (cutoff density : A.Model → ℝ)
    (hc : Continuous cutoff) (hcompact : HasCompactSupport cutoff)
    (hsub : tsupport cutoff ⊆ A.domain i)
    (hd : ContinuousOn density (A.domain i))
    (μ : MeasureTheory.Measure A.Model) [MeasureTheory.IsFiniteMeasureOnCompacts μ] :
    MeasureTheory.Integrable
      (localizedChartEnergy (A.domain i) cutoff density (nativeJetEnergy C g s m i)) μ :=
  localizedChartEnergy_integrable (A.domain i) (A.domain_open i) cutoff density
    (nativeJetEnergy C g s m i) hc hcompact hd
    (nativeJetEnergy_smooth C g s hA hΓ m i).continuousOn hsub μ

end NativeFiniteJets
end KnotHolonomy.ContractRevision20261117.SourceForward0306

#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.NativeFiniteJets.colourConnectionTensor_apply
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.NativeFiniteJets.tangentConnectionTensor_apply
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.NativeFiniteJets.orderedCovariantTensor_apply

#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.NativeFiniteJets.selfDual_energy_calibration
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.NativeFiniteJets.targetCoefficientEnergy
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.NativeFiniteJets.targetCoefficientEnergy_calibration

#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.NativeFiniteJets.orderedEvaluation
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.NativeFiniteJets.fderiv_orderedEvaluation
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.NativeFiniteJets.orderedCovariantTensor_eq_readout

#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.NativeFiniteJets.core_covariantTensor_eq_readout
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.NativeFiniteJets.nativeSelfDual_energy_calibration

#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.NativeFiniteJets.orderedDerivativeTensor_smooth
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.NativeFiniteJets.tangentSlotDifferential_bilinear

#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.NativeFiniteJets.orderedCovariantTensor_smooth
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.NativeFiniteJets.orderedCovariantTensorJet_smooth

#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.NativeFiniteJets.orderedCovariantTensorJet_eq_raw
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.NativeFiniteJets.orderedCovariantTensorJet_common_compactSupport

#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.NativeFiniteJets.ordered_frame_inner_contraction

#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.NativeFiniteJets.nativeOrderedEnergy_eq_intrinsic
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.NativeFiniteJets.nativeOrderedPairing_smooth

#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.NativeFiniteJets.nativeJetEnergy_smooth
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.NativeFiniteJets.nativeJetEnergy_common_support

#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.NativeFiniteJets.nativeJetEnergy_localized_integrable

#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.NativeFiniteJets.nativeJetAtLinear
