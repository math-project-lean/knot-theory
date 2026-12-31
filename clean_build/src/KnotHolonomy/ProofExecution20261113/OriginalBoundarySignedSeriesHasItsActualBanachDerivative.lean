import KnotHolonomy.ProofExecution20261113.OriginalBoundarySignedHolonomyAtomHasItsActualBanachDerivative
import KnotHolonomy.ProofExecution20261113.OriginalBoundaryGlobalSobolevPerturbationExtension
import KnotHolonomy.ProofExecution20261113.OriginalBoundarySobolevHasItsActualBanachModel
import KnotHolonomy.ProofExecution20261113.OriginalBoundaryHolonomyFamilyHasItsActualFirstTameDivisor
import KnotHolonomy.ProofExecution20261113.B2801ActualUniformEndWorkKernel
import KnotHolonomy.FullContracts20261013.FloerGeometricContracts
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Normed

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 9000000
set_option maxRecDepth 8192

open Set Function Filter MeasureTheory
open scoped Topology Manifold ContDiff Matrix Matrix.Norms.Elementwise unitInterval
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.BoundaryTransport
open KnotHolonomy.Dots.Development.FlatCorrespondence
open KnotHolonomy.Dots.Development.HolonomyPerturbation
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.FullContracts20261013.FloerPerturbations
open KnotHolonomy.FullContracts20261013.FloerGeometricContracts
open KnotHolonomy.ProofExecution20261113.OriginalBoundarySignedHolonomyAtomHasItsActualBanachDerivative
open KnotHolonomy.ProofExecution20261113.OriginalBoundaryGlobalSobolevPerturbationExtension
open KnotHolonomy.ProofExecution20261113.OriginalBoundarySobolevHasItsActualBanachModel
open KnotHolonomy.ProofExecution20261113.OriginalBoundaryHolonomyFamilyHasItsActualFirstTameDivisor
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology LieRing.ofAssociativeRing

namespace KnotHolonomy.ProofExecution20261113.OriginalBoundarySignedSeriesHasItsActualBanachDerivative

/-- A uniform quadratic remainder controls the full bounded linear
linearization, not just its values on a prescribed catalogue of directions. -/
theorem actualUniformScalarRemainderControlsItsLinearization
    {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    (f : U → ℝ) (D : U → U →L[ℝ] ℝ) (B M : ℝ)
    (hB : 0 ≤ B) (hM : 0 ≤ M)
    (hVal : ∀ x, ‖f x‖ ≤ B)
    (hRem : ∀ x h, ‖f (x+h)-f x-D x h‖ ≤ M*‖h‖^2) :
    (∀ x, ‖D x‖ ≤ 2*B+M) ∧
      ∀ x y, ‖D y-D x‖ ≤ (6*M)*‖y-x‖ := by
  constructor
  · intro x
    apply ContinuousLinearMap.opNorm_le_of_unit_norm (by linarith : 0 ≤ 2*B+M)
    intro e he
    have hEq : D x e = (f (x+e)-f x)-(f (x+e)-f x-D x e) := by ring
    have h0 := hRem x e
    rw [he,one_pow,mul_one] at h0
    calc
      _ = ‖(f (x+e)-f x)-(f (x+e)-f x-D x e)‖ := congrArg norm hEq
      _ ≤ (‖f (x+e)‖+‖f x‖)+‖f (x+e)-f x-D x e‖ :=
        (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
      _ ≤ (B+B)+M := add_le_add (add_le_add (hVal _) (hVal _)) h0
      _ = _ := by ring
  · intro x y
    by_cases hxy : x = y
    · subst y
      simp
    let a := y-x
    let d := ‖a‖
    have hd : 0 < d := norm_pos_iff.mpr (sub_ne_zero.mpr (fun hyx : y = x => hxy hyx.symm))
    apply ContinuousLinearMap.opNorm_le_of_unit_norm
      (mul_nonneg (mul_nonneg (by norm_num : 0 ≤ (6 : ℝ)) hM) (norm_nonneg (y-x)))
    intro e he
    let h := d • e
    have hh : ‖h‖ = d := by
      simp [h,norm_smul,Real.norm_eq_abs,abs_of_nonneg hd.le,he]
    have ha : ‖a‖ = d := rfl
    have hs : x+a = y := by
      dsimp only [a]
      abel
    have hsa : x+(a+h) = y+h := by rw [← add_assoc,hs]
    let R (u v : U) := f (u+v)-f u-D u v
    have hhLin : (D y-D x) h = R x (a+h)-R x a-R y h := by
      simp only [R,hsa,hs,map_add,ContinuousLinearMap.sub_apply]
      ring
    have hwide : ‖a+h‖ ≤ 2*d := by
      calc
        _ ≤ ‖a‖+‖h‖ := norm_add_le _ _
        _ = _ := by rw [ha,hh]; ring
    have hsq : ‖a+h‖^2 ≤ (2*d)^2 :=
      pow_le_pow_left₀ (norm_nonneg _) hwide 2
    have hR : ‖(D y-D x) h‖ ≤ d*((6*M)*d) := by
      calc
        _ = ‖R x (a+h)-R x a-R y h‖ := congrArg norm hhLin
        _ ≤ (‖R x (a+h)‖+‖R x a‖)+‖R y h‖ :=
          (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
        _ ≤ (M*‖a+h‖^2+M*‖a‖^2)+M*‖h‖^2 :=
          add_le_add (add_le_add (hRem x (a+h)) (hRem x a)) (hRem y h)
        _ = (M*‖a+h‖^2+M*d^2)+M*d^2 := by rw [ha,hh]
        _ ≤ (M*(2*d)^2+M*d^2)+M*d^2 :=
          add_le_add (add_le_add (mul_le_mul_of_nonneg_left hsq hM) le_rfl) le_rfl
        _ = _ := by ring
    have hdist : ‖(D y-D x) h‖ = d*‖(D y-D x) e‖ := by
      rw [show h = d • e from rfl,map_smul,norm_smul,Real.norm_eq_abs,abs_of_nonneg hd.le]
    rw [hdist] at hR
    exact le_of_not_gt fun hBad => (not_lt_of_ge hR) (mul_lt_mul_of_pos_left hBad hd)

#print axioms actualUniformScalarRemainderControlsItsLinearization

example {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ∀ (F : E → ℝ) (T : E → E →L[ℝ] ℝ) (q m : ℝ),
      0 ≤ q → 0 ≤ m → (∀ u, ‖F u‖ ≤ q) →
      (∀ u v, ‖F (u+v)-F u-T u v‖ ≤ m*‖v‖^2) →
      (∀ u, ‖T u‖ ≤ 2*q+m) ∧
        ∀ u v, ‖T v-T u‖ ≤ (6*m)*‖v-u‖ :=
  actualUniformScalarRemainderControlsItsLinearization


private theorem actualUniformQuadraticAt_gives_derivative
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : E → ℝ) (D : E →L[ℝ] ℝ) (x : E) (M : ℝ) (hM : 0 ≤ M)
    (h : ∀ v, ‖F (x+v)-F x-D v‖ ≤ M*‖v‖^2) :
    HasFDerivAt F D x := by
  apply hasFDerivAt_iff_isLittleO_nhds_zero.mpr
  refine Asymptotics.isLittleO_iff.mpr fun ε hε => ?_
  have hc : 0 < ε/(M+1) := div_pos hε (by linarith)
  have hs : ∀ᶠ v : E in 𝓝 0, ‖v‖ < ε/(M+1) :=
    (isOpen_lt continuous_norm continuous_const).mem_nhds (by simpa using hc)
  filter_upwards [hs] with v hv
  have hh : (M+1)*‖v‖ < ε := by
    have hh' := (lt_div_iff₀ (show 0 < M+1 by linarith)).mp hv
    simpa only [mul_comm] using hh'
  have hh' : M*‖v‖ ≤ ε :=
    ((mul_le_mul_of_nonneg_right (show M ≤ M+1 by linarith) (norm_nonneg _))).trans hh.le
  calc
    _ ≤ M*‖v‖^2 := h v
    _ = (M*‖v‖)*‖v‖ := by ring
    _ ≤ ε*‖v‖ := mul_le_mul_of_nonneg_right hh' (norm_nonneg _)

/-- The untruncated signed series has a true CLM derivative. The hypotheses
of this summation step will be proved for the original completed disk atoms. -/
theorem actualSummableSignedRows_haveTheirFullLinearization
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : ℕ → E → ℝ) (D : ℕ → E → E →L[ℝ] ℝ)
    (a : ℕ → ℝ) (M : ℝ) (hM : 0 ≤ M) (ha : HasSum a M)
    (hF : ∀ i x, ‖F i x‖ ≤ a i)
    (hD : ∀ i x, ‖D i x‖ ≤ a i)
    (hLip : ∀ i x y, ‖D i y-D i x‖ ≤ a i*‖y-x‖)
    (hRem : ∀ i x h, ‖F i (x+h)-F i x-D i x h‖ ≤ a i*‖h‖^2) :
    let f := fun x => ∑' i : ℕ, F i x
    let L := fun x => ∑' i : ℕ, D i x
    (∀ x, HasSum (fun i => F i x) (f x) ∧ HasSum (fun i => D i x) (L x)) ∧
    (∀ x, Summable (fun i => ‖F i x‖) ∧ Summable (fun i => ‖D i x‖)) ∧
    (∀ x h, HasSum (fun i => D i x h) (L x h)) ∧
    (∀ x, ‖f x‖ ≤ M ∧ ‖L x‖ ≤ M) ∧
    (∀ x y, ‖L y-L x‖ ≤ M*‖y-x‖) ∧
    (∀ x, HasFDerivAt f (L x) x) ∧
    (∀ x h, ‖f (x+h)-f x-L x h‖ ≤ M*‖h‖^2) := by
  intro f L
  have hsF (x : E) : HasSum (fun i => F i x) (f x) :=
    (ha.summable.of_norm_bounded (fun i => hF i x)).hasSum
  have hsD (x : E) : HasSum (fun i => D i x) (L x) :=
    (ha.summable.of_norm_bounded (fun i => hD i x)).hasSum
  have hsNormF (x : E) : Summable (fun i => ‖F i x‖) := by
    apply ha.summable.of_norm_bounded
    intro i
    rw [Real.norm_eq_abs ‖F i x‖,abs_of_nonneg (norm_nonneg (F i x))]
    exact hF i x
  have hsNormD (x : E) : Summable (fun i => ‖D i x‖) := by
    apply ha.summable.of_norm_bounded
    intro i
    rw [Real.norm_eq_abs ‖D i x‖,abs_of_nonneg (norm_nonneg (D i x))]
    exact hD i x
  have hdApp (x h : E) : HasSum (fun i => D i x h) (L x h) := by
    simpa only [ContinuousLinearMap.apply_apply] using
      (ContinuousLinearMap.apply ℝ ℝ h).hasSum (hsD x)
  have hDiff (x y : E) : ‖L y-L x‖ ≤ M*‖y-x‖ := by
    exact ((hsD y).sub (hsD x)).norm_le_of_bounded (ha.mul_right ‖y-x‖)
      (fun i => hLip i x y)
  have hTotal (x h : E) : ‖f (x+h)-f x-L x h‖ ≤ M*‖h‖^2 := by
    exact (((hsF (x+h)).sub (hsF x)).sub (hdApp x h)).norm_le_of_bounded
      (ha.mul_right (‖h‖^2)) (fun i => hRem i x h)
  exact ⟨fun x => ⟨hsF x,hsD x⟩,fun x => ⟨hsNormF x,hsNormD x⟩,hdApp,
    fun x => ⟨tsum_of_norm_bounded ha (fun i => hF i x),
      tsum_of_norm_bounded ha (fun i => hD i x)⟩,hDiff,
    fun x => actualUniformQuadraticAt_gives_derivative f (L x) x M hM (hTotal x),hTotal⟩

#print axioms actualSummableSignedRows_haveTheirFullLinearization

example {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
  ∀ (V : ℕ → E → ℝ) (R : ℕ → E → E →L[ℝ] ℝ)
    (b : ℕ → ℝ) (B : ℝ),
  0 ≤ B → HasSum b B →
  (∀ i u, ‖V i u‖ ≤ b i) →
  (∀ i u, ‖R i u‖ ≤ b i) →
  (∀ i u v, ‖R i v-R i u‖ ≤ b i*‖v-u‖) →
  (∀ i u v, ‖V i (u+v)-V i u-R i u v‖ ≤ b i*‖v‖^2) →
  let Vsum : E → ℝ := fun u => ∑' i, V i u
  let Rsum : E → E →L[ℝ] ℝ := fun u => ∑' i, R i u
  (∀ u, HasSum (fun i => V i u) (Vsum u) ∧ HasSum (fun i => R i u) (Rsum u)) ∧
  (∀ u, Summable (fun i => ‖V i u‖) ∧ Summable (fun i => ‖R i u‖)) ∧
  (∀ u h, HasSum (fun i => R i u h) (Rsum u h)) ∧
  (∀ u, ‖Vsum u‖ ≤ B ∧ ‖Rsum u‖ ≤ B) ∧
  (∀ u v, ‖Rsum v-Rsum u‖ ≤ B*‖v-u‖) ∧
  (∀ u, HasFDerivAt Vsum (Rsum u) u) ∧
  ∀ u h, ‖Vsum (u+h)-Vsum u-Rsum u h‖ ≤ B*‖h‖^2 :=
  actualSummableSignedRows_haveTheirFullLinearization

end KnotHolonomy.ProofExecution20261113.OriginalBoundarySignedSeriesHasItsActualBanachDerivative

namespace KnotHolonomy.ProofExecution20261113.OriginalBoundarySignedSeriesHasItsActualBanachDerivative

open KnotHolonomy.ProofExecution20261113.B2801ActualUniformEndWorkKernel
open KnotHolonomy.ProofExecution20261113.OriginalBoundaryCompactAtomsHaveTheirNativeSobolevCoefficientTrace
open KnotHolonomy.ProofExecution20261113.OriginalBoundaryIntrinsicGeneratorHasItsActualIntegratedSecondVariation

abbrev OriginalSeriesBoundarySpace
    (K : Representative) (n ell : ℕ) (hn : 0 < (n : ℝ))
    (R : SmoothConnection K) (k : ℕ) :=
  BanachConfiguration K n ell hn.ne' R k

/-- The same chosen closed-disk coefficient paths, scalar and CLM derivative
on the whole original Banach configuration. The core and all signed
fiber reads remain linked to the one atom, including boundary points. -/
structure ActualOriginalCompletedSignedAtom
    (K : Representative) (n ell : ℕ) (hn : 0 < (n : ℝ))
    (R : SmoothConnection K) (k : ℕ) (g : IntrinsicGenerator K) where
  L : Fin g.arity → OriginalSeriesBoundarySpace K n ell hn R k →L[ℝ] C(ClosedAtomDisk × I, Matrix2)
  suPath : ∀ (u : OriginalSeriesBoundarySpace K n ell hn R k) j z t,
    actualCompletedDiskCoefficient n ell hn R k g L u j z t ∈ su2
  ambient : AmbientClassFunction g.arity
  derivative : OriginalSeriesBoundarySpace K n ell hn R k →
    OriginalSeriesBoundarySpace K n ell hn R k →L[ℝ] ℝ
  budget : ℝ
  budget_nonneg : 0 ≤ budget
  coef_core : ∀ (a : Core K n ell hn.ne' R k) j z,
    actualCompletedDiskCoefficient n ell hn R k g L (coreToBanach K n ell hn.ne' R k a) j z =
      actualOriginalDiskCurve K g (coreConnection R a.val) j z
  tangent_su2 : ∀ (v : OriginalSeriesBoundarySpace K n ell hn R k) j z t,
    actualAtomDiskSlice z (L j v) t ∈ su2
  ambient_agree : ∀ X : Fin g.arity → SU2,
    ambient.scalar (fun j => (X j : Matrix2)) = g.class_function.scalar X
  value_core : ∀ a : Core K n ell hn.ne' R k,
    actualCompletedIntrinsicValue K n ell hn R k g L suPath ambient
      (coreToBanach K n ell hn.ne' R k a) =
      intrinsicValue g (coreConnection R a.val)
  actual_derivative : ∀ u,
    HasFDerivAt (actualCompletedIntrinsicValue K n ell hn R k g L suPath ambient) (derivative u) u
  signed_direction : ∀ u v, derivative u v =
    ∫ z : ℂ, actualSignedDiskRow (fun a => g.disk_density.density a.val)
      (fun a => actualCompletedIntrinsicDerivativeRow K n ell hn R k g L suPath ambient u a v) z
  quadratic : ∀ u v,
    ‖actualCompletedIntrinsicValue K n ell hn R k g L suPath ambient (u+v) -
      actualCompletedIntrinsicValue K n ell hn R k g L suPath ambient u - derivative u v‖ ≤
        budget * ‖v‖^2

namespace ActualOriginalCompletedSignedAtom

variable {K : Representative} {n ell : ℕ} {hn : 0 < (n : ℝ)}
  {R : SmoothConnection K} {k : ℕ} {g : IntrinsicGenerator K}

def scalar (H : ActualOriginalCompletedSignedAtom K n ell hn R k g) :
    OriginalSeriesBoundarySpace K n ell hn R k → ℝ :=
  actualCompletedIntrinsicValue K n ell hn R k g H.L H.suPath H.ambient

def signedPhysicalInsertion (H : ActualOriginalCompletedSignedAtom K n ell hn R k g)
    (u v : OriginalSeriesBoundarySpace K n ell hn R k) : ℝ :=
  ∫ z : ℂ, actualSignedDiskRow (fun a => g.disk_density.density a.val)
    (fun a => actualCompletedIntrinsicDerivativeRow K n ell hn R k g H.L H.suPath H.ambient u a v) z

theorem derivative_eq_signedPhysicalInsertion (H : ActualOriginalCompletedSignedAtom K n ell hn R k g)
    (u v : OriginalSeriesBoundarySpace K n ell hn R k) :
    H.derivative u v = H.signedPhysicalInsertion u v :=
  H.signed_direction u v

end ActualOriginalCompletedSignedAtom

/-- Supplies each completed atom's value and operator seminorms on the
entire native model from the actual signed core value and its existing native proof. -/
theorem the_actual_original_completed_atom_supplies_its_series_seminorms
    (K : Representative) (n ell : ℕ) (hn : 0 < (n : ℝ))
    (R : SmoothConnection K) (k : ℕ) (hk : 3 ≤ k)
    (g : IntrinsicGenerator K) (hg : IntrinsicGeneratorBasicGoal g) :
    ∃ (H : ActualOriginalCompletedSignedAtom K n ell hn R k g) (B : ℝ),
      0 ≤ B ∧ (∀ A : SmoothConnection K, |intrinsicValue g A| ≤ B) ∧
      (∀ u, ‖H.scalar u‖ ≤ B) ∧
      (∀ u, ‖H.derivative u‖ ≤ 2*B+H.budget) ∧
      ∀ x y, ‖H.derivative y-H.derivative x‖ ≤ (6*H.budget)*‖y-x‖ := by
  classical
  obtain ⟨L,hSu,F,D,M,hM,hCoef,hTan,hAmb,hCore,hF,hD,hRem⟩ :=
    the_original_completed_signed_disk_atom_has_its_actual_unweighted_derivative K n ell hn R k hk g
  let H : ActualOriginalCompletedSignedAtom K n ell hn R k g :=
    ⟨L,hSu,F,D,M,hM,hCoef,hTan,hAmb,hCore,hF,hD,hRem⟩
  obtain ⟨B,hB,hBorig⟩ := the_actual_signed_disk_generator_has_one_value_bound_for_all_connections g hg
  have hModel := the_original_boundary_sobolev_completion_is_its_actual_banach_model K n ell hn.ne' R k
  have hContinuous : Continuous H.scalar :=
    continuous_iff_continuousAt.2 fun u => (H.actual_derivative u).continuousAt
  have hBound (u : OriginalSeriesBoundarySpace K n ell hn R k) : ‖H.scalar u‖ ≤ B := by
    obtain ⟨a,rfl⟩ := hModel.2.2.1 u
    refine UniformSpace.Completion.induction_on
      (p := fun z : Configuration K n ell hn.ne' R k =>
        ‖H.scalar (completionToBanach K n ell hn.ne' R k z)‖ ≤ B) a ?_ ?_
    · exact isClosed_le
        (hContinuous.comp (completionToBanach_isometry K n ell hn.ne' R k).continuous).norm
        continuous_const
    · intro b
      rw [completionToBanach_core]
      change ‖actualCompletedIntrinsicValue K n ell hn R k g H.L H.suPath H.ambient
        (coreToBanach K n ell hn.ne' R k b)‖ ≤ B
      rw [H.value_core b,Real.norm_eq_abs]
      exact hBorig (coreConnection R b.val)
  obtain ⟨ha,hb⟩ := actualUniformScalarRemainderControlsItsLinearization
    H.scalar H.derivative B H.budget hB H.budget_nonneg hBound H.quadratic
  exact ⟨H,B,hB,hBorig,hBound,ha,hb⟩

#print axioms the_actual_original_completed_atom_supplies_its_series_seminorms

example : ∀ (K : Representative) (ν ℓ : ℕ) (hν : 0 < (ν : ℝ))
    (A : SmoothConnection K) (m : ℕ), 3 ≤ m →
  ∀ (a : IntrinsicGenerator K), IntrinsicGeneratorBasicGoal a →
    ∃ (X : ActualOriginalCompletedSignedAtom K ν ℓ hν A m a) (b : ℝ),
      0 ≤ b ∧ (∀ C : SmoothConnection K, |intrinsicValue a C| ≤ b) ∧
      (∀ x, ‖X.scalar x‖ ≤ b) ∧
      (∀ x, ‖X.derivative x‖ ≤ 2*b+X.budget) ∧
      ∀ x y, ‖X.derivative y-X.derivative x‖ ≤ (6*X.budget)*‖y-x‖ :=
  the_actual_original_completed_atom_supplies_its_series_seminorms

end KnotHolonomy.ProofExecution20261113.OriginalBoundarySignedSeriesHasItsActualBanachDerivative

namespace KnotHolonomy.ProofExecution20261113.OriginalBoundarySignedSeriesHasItsActualBanachDerivative

/-- Same original generator catalogue and raw completion. The single divisor
is fixed before the parameter is supplied and controls actual native atoms. -/
structure ActualOriginalSignedSeriesFrame
    (K : Representative) (n ell : ℕ) (hn : 0 < (n : ℝ))
    (R : SmoothConnection K) (k : ℕ) (generator : ℕ → IntrinsicGenerator K) where
  Q : WeightedFamily K
  same_catalogue : Q.generator = generator
  analytic_series : SeriesAnalyticGoal Q
  cylinder_density : CylinderDensityGoal Q
  sobolev : SobolevExtensionGoal K n ell hn.ne' R k Q
  banach : BanachPerturbationExtensionGoal K n ell hn.ne' R k Q
  exact_banach_read : ∀ p a,
    banachPerturbationValue K n ell hn.ne' R k Q banach p
      (completionToBanach K n ell hn.ne' R k a) =
        realizedValue K n ell hn.ne' R k Q sobolev p a
  atom : ∀ i, ActualOriginalCompletedSignedAtom K n ell hn R k (generator i)
  atom_value_dominated : ∀ i u, ‖(atom i).scalar u‖ ≤ Q.weight i
  atom_derivative_dominated : ∀ i u, ‖(atom i).derivative u‖ ≤ Q.weight i
  atom_quadratic_dominated : ∀ i, (atom i).budget ≤ Q.weight i
  atom_derivative_difference_dominated : ∀ i x y,
    ‖(atom i).derivative y-(atom i).derivative x‖ ≤ Q.weight i * ‖y-x‖

theorem the_same_original_catalogue_has_one_admissible_first_order_divisor
    (K : Representative) (n ell : ℕ) (hn : 0 < (n : ℝ))
    (R : SmoothConnection K) (k : ℕ) (hk : 3 ≤ k)
    (generator : ℕ → IntrinsicGenerator K) (tame : ℕ → ℕ → ℝ)
    (hTame : ∀ j i, 0 ≤ tame j i)
    (hBasic : ∀ i, IntrinsicGeneratorBasicGoal (generator i))
    (hDeriv : ∀ (m : ℕ) (A : SmoothConnection K) (V : Fin m → SmoothConnection K) (j : ℕ),
      ∃ q : ℕ, ∀ (i : ℕ) (c : Fin m → ℝ),
        ‖iteratedFDeriv ℝ j (fun y =>
          intrinsicValue (generator i) (affineConnection A V y)) c‖ ≤ tame q i)
    (hDense : WholeOriginalGeneratorDensity K generator) :
    Nonempty (ActualOriginalSignedSeriesFrame K n ell hn R k generator) := by
  classical
  choose H B hB hOriginal hVal hD hDiff using fun i =>
    the_actual_original_completed_atom_supplies_its_series_seminorms K n ell hn R k hk
      (generator i) (hBasic i)
  let C (i : ℕ) := max (B i) (max (2*B i+(H i).budget) (max ((H i).budget) (6*(H i).budget)))
  let T : ℕ → ℕ → ℝ := fun j i => match j with
    | 0 => C i
    | q+1 => tame q i
  have h₀ (i : ℕ) : B i ≤ C i := le_max_left _ _
  have h₁ (i : ℕ) : 2*B i+(H i).budget ≤ C i :=
    (le_max_left _ _).trans (le_max_right _ _)
  have h₂ (i : ℕ) : (H i).budget ≤ C i :=
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have h₃ (i : ℕ) : 6*(H i).budget ≤ C i :=
    (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hT (j i : ℕ) : 0 ≤ T j i := by
    cases j with
    | zero => exact (hB i).trans (h₀ i)
    | succ q => exact hTame q i
  have hTV (A : SmoothConnection K) : ∃ q : ℕ, ∀ i, |intrinsicValue (generator i) A| ≤ T q i :=
    ⟨0,fun i => (hOriginal i A).trans (h₀ i)⟩
  have hTD (m : ℕ) (A : SmoothConnection K) (V : Fin m → SmoothConnection K) (j : ℕ) :
      ∃ q : ℕ, ∀ (i : ℕ) (c : Fin m → ℝ),
        ‖iteratedFDeriv ℝ j (fun y =>
          intrinsicValue (generator i) (affineConnection A V y)) c‖ ≤ T q i := by
    obtain ⟨q,hq⟩ := hDeriv m A V j
    exact ⟨q+1,hq⟩
  obtain ⟨Q,hCat,hSeries,hRatio,_,_,_,hCylinder⟩ :=
    the_original_boundary_holonomy_family_has_its_actual_first_tame_divisor
      K generator T hT hBasic hTV hTD
  have hw (i : ℕ) : C i ≤ Q.weight i := by
    have hSmall : (1/2 : ℝ)^i ≤ 1 := by
      induction i with
      | zero => simp
      | succ i ih =>
        rw [pow_succ]
        exact (mul_le_mul_of_nonneg_right ih (by norm_num : 0 ≤ (1/2 : ℝ))).trans (by norm_num)
    have r : C i / Q.weight i ≤ (1 : ℝ) := (hRatio 0 i (Nat.zero_le i)).trans hSmall
    simpa only [one_mul] using (div_le_iff₀ (Q.weight_pos i)).mp r
  have hQBasic (i : ℕ) : IntrinsicGeneratorBasicGoal (Q.generator i) := by
    rw [hCat]
    exact hBasic i
  have hQValue (i : ℕ) (A : SmoothConnection K) : |intrinsicValue (Q.generator i) A| ≤ Q.weight i := by
    rw [hCat]
    exact (hOriginal i A).trans ((h₀ i).trans (hw i))
  have hModel := the_original_boundary_sobolev_completion_is_its_actual_banach_model K n ell hn.ne' R k
  obtain ⟨hS,hBreal,hSame⟩ :=
    the_same_fixed_actual_weighted_family_has_both_native_continuous_realizations
      K n ell hn R k hk hModel Q hQBasic hQValue
  refine ⟨⟨Q,hCat,hSeries,hCylinder hDense,hS,hBreal,hSame,H,?_,?_,?_,?_⟩⟩
  · exact fun i u => (hVal i u).trans ((h₀ i).trans (hw i))
  · exact fun i u => (hD i u).trans ((h₁ i).trans (hw i))
  · exact fun i => (h₂ i).trans (hw i)
  · exact fun i x y => (hDiff i x y).trans
      (mul_le_mul_of_nonneg_right ((h₃ i).trans (hw i)) (norm_nonneg _))

#print axioms the_same_original_catalogue_has_one_admissible_first_order_divisor

example :
  ∀ (K : Representative) (ν ℓ : ℕ) (hν : 0 < (ν : ℝ))
    (A₀ : SmoothConnection K) (k : ℕ), 3 ≤ k →
    ∀ (s : ℕ → IntrinsicGenerator K) (R : ℕ → ℕ → ℝ),
      (∀ j i, 0 ≤ R j i) → (∀ i, IntrinsicGeneratorBasicGoal (s i)) →
      (∀ (m : ℕ) (A : SmoothConnection K) (V : Fin m → SmoothConnection K) (d : ℕ),
        ∃ j : ℕ, ∀ (i : ℕ) (x : Fin m → ℝ),
          ‖iteratedFDeriv ℝ d (fun y =>
            intrinsicValue (s i) (affineConnection A V y)) x‖ ≤ R j i) →
      WholeOriginalGeneratorDensity K s →
      Nonempty (ActualOriginalSignedSeriesFrame K ν ℓ hν A₀ k s) :=
  the_same_original_catalogue_has_one_admissible_first_order_divisor

end KnotHolonomy.ProofExecution20261113.OriginalBoundarySignedSeriesHasItsActualBanachDerivative

namespace KnotHolonomy.ProofExecution20261113.OriginalBoundarySignedSeriesHasItsActualBanachDerivative

namespace ActualOriginalSignedSeriesFrame

variable {K : Representative} {n ell : ℕ} {hn : 0 < (n : ℝ)}
  {R : SmoothConnection K} {k : ℕ} {generator : ℕ → IntrinsicGenerator K}

abbrev weightedScalar (X : ActualOriginalSignedSeriesFrame K n ell hn R k generator)
    (p : Perturbation) (i : ℕ) (u : OriginalSeriesBoundarySpace K n ell hn R k) :=
  coefficient X.Q p i * (X.atom i).scalar u

abbrev weightedOperator (X : ActualOriginalSignedSeriesFrame K n ell hn R k generator)
    (p : Perturbation) (i : ℕ) (u : OriginalSeriesBoundarySpace K n ell hn R k) :
    OriginalSeriesBoundarySpace K n ell hn R k →L[ℝ] ℝ :=
  coefficient X.Q p i • (X.atom i).derivative u

def fullDerivative (X : ActualOriginalSignedSeriesFrame K n ell hn R k generator)
    (p : Perturbation) (u : OriginalSeriesBoundarySpace K n ell hn R k) :
    OriginalSeriesBoundarySpace K n ell hn R k →L[ℝ] ℝ :=
  ∑' i, X.weightedOperator p i u

abbrev nativeValue (X : ActualOriginalSignedSeriesFrame K n ell hn R k generator)
    (p : Perturbation) :=
  banachPerturbationValue K n ell hn.ne' R k X.Q X.banach p

/-- These are statements about the actual existing native scalar value and
the operator-norm sum of the completed original signed disk insertions. -/
def HasItsNativeFirstVariation
    (X : ActualOriginalSignedSeriesFrame K n ell hn R k generator) : Prop :=
  ∀ p : Perturbation,
    (∀ u, HasSum (fun i => X.weightedScalar p i u) (X.nativeValue p u) ∧
      HasSum (fun i => X.weightedOperator p i u) (X.fullDerivative p u)) ∧
    (∀ u, Summable (fun i => ‖X.weightedScalar p i u‖) ∧
      Summable (fun i => ‖X.weightedOperator p i u‖)) ∧
    (∀ u, ‖X.nativeValue p u‖ ≤ ‖p‖ ∧ ‖X.fullDerivative p u‖ ≤ ‖p‖) ∧
    LipschitzWith ⟨‖p‖,norm_nonneg p⟩ (X.fullDerivative p) ∧
    (∀ u, HasFDerivAt (X.nativeValue p) (X.fullDerivative p u) u) ∧
    (∀ u h, ‖X.nativeValue p (u+h) - X.nativeValue p u - X.fullDerivative p u h‖ ≤
      ‖p‖*‖h‖^2) ∧
    ∀ a v : Core K n ell hn.ne' R k,
      let x := coreToBanach K n ell hn.ne' R k a
      let w := coreToBanach K n ell hn.ne' R k v
      HasSum (fun i => coefficient X.Q p i * (X.atom i).signedPhysicalInsertion x w)
        (X.fullDerivative p x w)

private theorem normalized_norm_mul_le {w c d : ℝ} (hw : 0 < w) (hd : d ≤ w) :
    ‖c / w‖ * d ≤ ‖c‖ := by
  rw [norm_div,Real.norm_eq_abs w,abs_of_pos hw]
  exact (mul_le_mul_of_nonneg_left hd (div_nonneg (norm_nonneg c) hw.le)).trans_eq
    (div_mul_cancel₀ _ hw.ne')

set_option synthInstance.maxHeartbeats 400000 in
theorem hasItsNativeFirstVariation
    (X : ActualOriginalSignedSeriesFrame K n ell hn R k generator) :
    X.HasItsNativeFirstVariation := by
  intro p
  let U := OriginalSeriesBoundarySpace K n ell hn R k
  let F := X.weightedScalar p
  let D := X.weightedOperator p
  let Fsum : U → ℝ := fun u => ∑' i, F i u
  let Lsum : U → U →L[ℝ] ℝ := X.fullDerivative p
  have hp : HasSum (fun i : ℕ => ‖p i‖) ‖p‖ := by
    simpa only [ENNReal.toReal_one,Real.rpow_one] using lp.hasSum_norm (p := (1 : ENNReal)) (by simp) p
  have hNorm (i : ℕ) {a : ℝ} (ha : a ≤ X.Q.weight i) :
      ‖coefficient X.Q p i‖ * a ≤ ‖p i‖ := by
    exact normalized_norm_mul_le (X.Q.weight_pos i) ha
  have hf (i : ℕ) (u : U) : ‖F i u‖ ≤ ‖p i‖ := by
    change ‖coefficient X.Q p i * (X.atom i).scalar u‖ ≤ _
    rw [norm_mul]
    exact hNorm i (X.atom_value_dominated i u)
  have hd (i : ℕ) (u : U) : ‖D i u‖ ≤ ‖p i‖ := by
    calc
      ‖D i u‖ ≤ ‖coefficient X.Q p i‖ * ‖(X.atom i).derivative u‖ :=
        ContinuousLinearMap.opNorm_smul_le (coefficient X.Q p i) ((X.atom i).derivative u)
      _ ≤ _ := hNorm i (X.atom_derivative_dominated i u)
  have hLip (i : ℕ) (u v : U) : ‖D i v - D i u‖ ≤ ‖p i‖*‖v-u‖ := by
    let c := coefficient X.Q p i
    let A := (X.atom i).derivative v
    let B := (X.atom i).derivative u
    have hEq : D i v - D i u = c • (A - B) := (smul_sub c A B).symm
    calc
      ‖D i v-D i u‖ ≤ ‖c‖ * ‖A-B‖ :=
        (congrArg norm hEq).trans_le (ContinuousLinearMap.opNorm_smul_le c (A-B))
      _ ≤ ‖coefficient X.Q p i‖ * (X.Q.weight i * ‖v-u‖) :=
        mul_le_mul_of_nonneg_left (X.atom_derivative_difference_dominated i u v) (norm_nonneg _)
      _ = (‖coefficient X.Q p i‖ * X.Q.weight i)*‖v-u‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (hNorm i le_rfl) (norm_nonneg _)
  have hErr (i : ℕ) (u h : U) : ‖F i (u+h) - F i u - D i u h‖ ≤ ‖p i‖*‖h‖^2 := by
    let H := X.atom i
    let c := coefficient X.Q p i
    have he : F i (u+h)-F i u-D i u h = c*(H.scalar (u+h)-H.scalar u-H.derivative u h) := by
      change c*H.scalar (u+h)-c*H.scalar u-c*H.derivative u h = _
      ring
    rw [he,norm_mul]
    calc
      _ ≤ ‖c‖ * (H.budget*‖h‖^2) :=
        mul_le_mul_of_nonneg_left (H.quadratic u h) (norm_nonneg _)
      _ = (‖c‖*H.budget)*‖h‖^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (hNorm i (X.atom_quadratic_dominated i)) (sq_nonneg _)
  obtain ⟨hSum,hSummable,hApp,hGlobal,hDerivativeLip,hDer,hApprox⟩ :=
    actualSummableSignedRows_haveTheirFullLinearization F D
      (fun i : ℕ => ‖p i‖) ‖p‖ (norm_nonneg _) hp hf hd hLip hErr
  have hContinuous : Continuous Fsum :=
    continuous_iff_continuousAt.2 fun u => (hDer u).continuousAt
  have hCore (a : Core K n ell hn.ne' R k) :
      Fsum (coreToBanach K n ell hn.ne' R k a) = coreValue K n ell hn.ne' R k X.Q p a := by
    change (∑' i, coefficient X.Q p i * (X.atom i).scalar (coreToBanach K n ell hn.ne' R k a)) =
      ∑' i, seriesTerm X.Q p (coreConnection R a.val) i
    refine tsum_congr fun i => ?_
    have hi : (X.atom i).scalar (coreToBanach K n ell hn.ne' R k a) =
        intrinsicValue (generator i) (coreConnection R a.val) :=
      (X.atom i).value_core a
    rw [hi,seriesTerm,X.same_catalogue]
  have hActualCore : Continuous (X.nativeValue p) ∧
      (∀ a : Core K n ell hn.ne' R k,
        X.nativeValue p (coreToBanach K n ell hn.ne' R k a) = coreValue K n ell hn.ne' R k X.Q p a) :=
    ⟨(Classical.choose_spec (X.banach p).exists).1,
      fun a => banachPerturbationValue_core K n ell hn.ne' R k X.Q X.banach p a⟩
  have hExact : Fsum = X.nativeValue p :=
    (X.banach p).unique ⟨hContinuous,hCore⟩ hActualCore
  refine ⟨?_,hSummable,?_,?_,?_,?_,?_⟩
  · intro u
    rw [← hExact]
    exact hSum u
  · intro u
    rw [← hExact]
    exact hGlobal u
  · apply LipschitzWith.of_dist_le_mul
    intro u v
    change dist (X.fullDerivative p u) (X.fullDerivative p v) ≤ ‖p‖ * dist u v
    have hLsum (y : U) : (∑' i : ℕ, D i y) = X.fullDerivative p y := rfl
    have hUV := hDerivativeLip v u
    change ‖(∑' i : ℕ, D i u)-(∑' i : ℕ, D i v)‖ ≤ ‖p‖*‖u-v‖ at hUV
    rw [hLsum u,hLsum v] at hUV
    calc
      _ = ‖X.fullDerivative p u-X.fullDerivative p v‖ := by
        first
        | exact dist_eq_norm (X.fullDerivative p u) (X.fullDerivative p v)
        | exact @dist_eq_norm (U →L[ℝ] ℝ)
            (ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ))
            (X.fullDerivative p u) (X.fullDerivative p v)
        | change ‖-(X.fullDerivative p u) + X.fullDerivative p v‖ =
            ‖X.fullDerivative p u-X.fullDerivative p v‖
          calc
            _ = ‖X.fullDerivative p v-X.fullDerivative p u‖ := by
              rw [sub_eq_add_neg, add_comm (X.fullDerivative p v)]
            _ = _ := norm_sub_rev _ _
      _ ≤ ‖p‖*‖u-v‖ := hUV
      _ = ‖p‖*dist u v :=
        congrArg (fun r : ℝ => ‖p‖*r) (dist_eq_norm u v).symm
  · rw [← hExact]
    exact hDer
  · rw [← hExact]
    exact hApprox
  · intro a v x w
    have he (i : ℕ) : D i x w =
        coefficient X.Q p i*(X.atom i).signedPhysicalInsertion x w := by
      change coefficient X.Q p i*(X.atom i).derivative x w = _
      rw [(X.atom i).derivative_eq_signedPhysicalInsertion x w]
    change HasSum (fun i => coefficient X.Q p i * (X.atom i).signedPhysicalInsertion x w)
      ((∑' i : ℕ, D i x) w)
    simpa only [he] using hApp x w

end ActualOriginalSignedSeriesFrame

/-- Existence of one admissible same-catalogue family before any original
signed ℓ¹ parameter, and the genuine derivative of its exact original value. -/
theorem the_original_countable_boundary_family_has_its_actual_signed_banach_frechet_derivative
    (K : Representative) (n ell : ℕ) (hn : 0 < (n : ℝ))
    (R : SmoothConnection K) (k : ℕ) (hk : 3 ≤ k)
    (generator : ℕ → IntrinsicGenerator K) (tame : ℕ → ℕ → ℝ)
    (hTame : ∀ j i, 0 ≤ tame j i)
    (hBasic : ∀ i, IntrinsicGeneratorBasicGoal (generator i))
    (hDeriv : ∀ (m : ℕ) (A : SmoothConnection K) (V : Fin m → SmoothConnection K) (j : ℕ),
      ∃ q : ℕ, ∀ (i : ℕ) (c : Fin m → ℝ),
        ‖iteratedFDeriv ℝ j (fun y =>
          intrinsicValue (generator i) (affineConnection A V y)) c‖ ≤ tame q i)
    (hDense : WholeOriginalGeneratorDensity K generator) :
    ∃ X : ActualOriginalSignedSeriesFrame K n ell hn R k generator,
      X.Q.generator = generator ∧ SeriesAnalyticGoal X.Q ∧ CylinderDensityGoal X.Q ∧
      X.HasItsNativeFirstVariation := by
  obtain ⟨X⟩ := the_same_original_catalogue_has_one_admissible_first_order_divisor K n ell hn R k hk
    generator tame hTame hBasic hDeriv hDense
  exact ⟨X,X.same_catalogue,X.analytic_series,X.cylinder_density,X.hasItsNativeFirstVariation⟩

#print axioms ActualOriginalSignedSeriesFrame.hasItsNativeFirstVariation
#print axioms the_original_countable_boundary_family_has_its_actual_signed_banach_frechet_derivative

example :
  ∀ (K : Representative) (ν ℓ : ℕ) (hν : 0 < (ν : ℝ))
  (A₀ : SmoothConnection K) (s : ℕ), 3 ≤ s →
  ∀ (catalogue : ℕ → IntrinsicGenerator K) (bounds : ℕ → ℕ → ℝ),
    (∀ q i, 0 ≤ bounds q i) →
    (∀ i, IntrinsicGeneratorBasicGoal (catalogue i)) →
    (∀ (m : ℕ) (A : SmoothConnection K) (V : Fin m → SmoothConnection K) (j : ℕ),
      ∃ q : ℕ, ∀ (i : ℕ) (c : Fin m → ℝ),
        ‖iteratedFDeriv ℝ j (fun x =>
          intrinsicValue (catalogue i) (affineConnection A V x)) c‖ ≤ bounds q i) →
    WholeOriginalGeneratorDensity K catalogue →
    ∃ Y : ActualOriginalSignedSeriesFrame K ν ℓ hν A₀ s catalogue,
      Y.Q.generator = catalogue ∧ SeriesAnalyticGoal Y.Q ∧ CylinderDensityGoal Y.Q ∧
      ∀ π : Perturbation,
        (∀ y, HasSum (fun i => coefficient Y.Q π i * (Y.atom i).scalar y)
          (banachPerturbationValue K ν ℓ hν.ne' A₀ s Y.Q Y.banach π y) ∧
          HasSum (fun i => coefficient Y.Q π i • (Y.atom i).derivative y) (Y.fullDerivative π y)) ∧
        (∀ y, Summable (fun i => ‖coefficient Y.Q π i * (Y.atom i).scalar y‖) ∧
          Summable (fun i => ‖coefficient Y.Q π i • (Y.atom i).derivative y‖)) ∧
        (∀ y, ‖banachPerturbationValue K ν ℓ hν.ne' A₀ s Y.Q Y.banach π y‖ ≤ ‖π‖ ∧
          ‖Y.fullDerivative π y‖ ≤ ‖π‖) ∧
        LipschitzWith ⟨‖π‖,norm_nonneg π⟩ (Y.fullDerivative π) ∧
        (∀ y, HasFDerivAt (banachPerturbationValue K ν ℓ hν.ne' A₀ s Y.Q Y.banach π)
          (Y.fullDerivative π y) y) ∧
        (∀ y h, ‖banachPerturbationValue K ν ℓ hν.ne' A₀ s Y.Q Y.banach π (y+h) -
          banachPerturbationValue K ν ℓ hν.ne' A₀ s Y.Q Y.banach π y -
          Y.fullDerivative π y h‖ ≤ ‖π‖*‖h‖^2) ∧
        ∀ b v : Core K ν ℓ hν.ne' A₀ s,
          let xb := coreToBanach K ν ℓ hν.ne' A₀ s b
          let wv := coreToBanach K ν ℓ hν.ne' A₀ s v
          HasSum (fun i => coefficient Y.Q π i * (Y.atom i).signedPhysicalInsertion xb wv)
            (Y.fullDerivative π xb wv) :=
  the_original_countable_boundary_family_has_its_actual_signed_banach_frechet_derivative

end KnotHolonomy.ProofExecution20261113.OriginalBoundarySignedSeriesHasItsActualBanachDerivative
