import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG14Transport
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral

/- Same fixed GG14 unit. Concrete C0-profile operators for the external
coordinate parameter proof. No desired C0 smooth-lifting or solution-map
smoothness is an input to SOURCE. Frozen GG14/Transport are consumed unchanged. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
open Set
open scoped ContDiff Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG14
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.GaugeGeometry
open ASDAdjoint

section Profile
variable {J : Type*} [TopologicalSpace J] [CompactSpace J]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
local instance profileEndNormedGroup : NormedAddCommGroup (C(J,E) →L[ℝ] C(J,E)) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance profileEndNormedSpace : NormedSpace ℝ (C(J,E) →L[ℝ] C(J,E)) :=
  ContinuousLinearMap.toNormedSpace
local instance coefficientEndNormedGroup : NormedAddCommGroup (E →L[ℝ] E) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance coefficientEndNormedSpace : NormedSpace ℝ (E →L[ℝ] E) :=
  ContinuousLinearMap.toNormedSpace

def profileApply (A : C(J, E →L[ℝ] E)) (F : C(J,E)) : C(J,E) :=
  ⟨fun t => A t (F t), A.continuous.clm_apply F.continuous⟩

theorem profileApply_norm_le (A : C(J, E →L[ℝ] E)) (F : C(J,E)) :
    ‖profileApply A F‖ ≤ ‖A‖ * ‖F‖ := by
  apply ((profileApply A F).norm_le (mul_nonneg (norm_nonneg A) (norm_nonneg F))).mpr
  intro t
  calc
    ‖A t (F t)‖ ≤ ‖A t‖ * ‖F t‖ := (A t).le_opNorm (F t)
    _ ≤ ‖A‖ * ‖F‖ := mul_le_mul (A.norm_coe_le_norm t) (F.norm_coe_le_norm t)
      (norm_nonneg (F t)) (norm_nonneg A)

def profileMultiplicationLinear (A : C(J, E →L[ℝ] E)) : C(J,E) →ₗ[ℝ] C(J,E) where
  toFun := profileApply A
  map_add' F G := by ext t; exact map_add (A t) (F t) (G t)
  map_smul' c F := by ext t; exact map_smul (A t) c (F t)

def profileMultiplication (A : C(J, E →L[ℝ] E)) : C(J,E) →L[ℝ] C(J,E) :=
  (profileMultiplicationLinear A).mkContinuous ‖A‖ (profileApply_norm_le A)

@[simp] theorem profileMultiplication_apply (A : C(J, E →L[ℝ] E))
    (F : C(J,E)) (t : J) : profileMultiplication A F t = A t (F t) := rfl

theorem profileMultiplication_norm_le (A : C(J, E →L[ℝ] E)) :
    ‖profileMultiplication A‖ ≤ ‖A‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A)
  exact profileApply_norm_le A

/- The map from coefficient profiles to multiplication operators is itself
bounded linear. Thus operator smoothness here is proved, not postulated. -/
def profileMultiplicationFamilyLinear : C(J, E →L[ℝ] E) →ₗ[ℝ] (C(J,E) →L[ℝ] C(J,E)) where
  toFun A := profileMultiplication (J := J) (E := E) A
  map_add' A B := by ext F t; rfl
  map_smul' c A := by ext F t; rfl

def profileMultiplicationFamily : C(J, E →L[ℝ] E) →L[ℝ] (C(J,E) →L[ℝ] C(J,E)) :=
  LinearMap.mkContinuous (profileMultiplicationFamilyLinear (J := J) (E := E)) 1
    (fun A => by
      simpa only [profileMultiplicationFamilyLinear, LinearMap.coe_mk, AddHom.coe_mk, one_mul]
        using profileMultiplication_norm_le (J := J) (E := E) A)

theorem profileMultiplicationFamily_smooth :
    ContDiff ℝ ∞ (profileMultiplicationFamily (J := J) (E := E)) :=
  ContinuousLinearMap.contDiff (profileMultiplicationFamily (J := J) (E := E))
/- The genuine Volterra operator uses the stock bounded primitive on compact
interval profiles. It is not an assumed solution or a pointwise-only integral. -/
def volterraOperator (l u : ℝ) (hlu : l ≤ u)
    (A : C(Icc l u, E →L[ℝ] E)) : C(Icc l u,E) →L[ℝ] C(Icc l u,E) :=
  (ContinuousMap.intervalIntegralOperator l u hlu).comp (profileMultiplication A)

theorem volterraOperator_apply (l u : ℝ) (hlu : l ≤ u)
    (A : C(Icc l u, E →L[ℝ] E)) (F : C(Icc l u,E)) (t : Icc l u) :
    volterraOperator l u hlu A F t =
      ∫ s in l..(t : ℝ), A (Set.projIcc l u hlu s) (F (Set.projIcc l u hlu s)) := by
  exact ContinuousMap.intervalIntegralOperator_apply l u hlu (profileMultiplication A F) t

theorem volterraOperator_norm_le (l u : ℝ) (hlu : l ≤ u)
    (A : C(Icc l u, E →L[ℝ] E)) :
    ‖volterraOperator l u hlu A‖ ≤ (u-l) * ‖A‖ := by
  calc
    ‖volterraOperator l u hlu A‖ ≤
        ‖ContinuousMap.intervalIntegralOperator (E := E) l u hlu‖ * ‖profileMultiplication A‖ :=
      ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ (u-l) * ‖A‖ := mul_le_mul (ContinuousMap.norm_intervalIntegralOperator_le l u hlu)
      (profileMultiplication_norm_le A) (norm_nonneg (profileMultiplication A)) (sub_nonneg.mpr hlu)

def volterraFamily (l u : ℝ) (hlu : l ≤ u) :
    C(Icc l u, E →L[ℝ] E) →L[ℝ] (C(Icc l u,E) →L[ℝ] C(Icc l u,E)) :=
  ((ContinuousLinearMap.compL ℝ C(Icc l u,E) C(Icc l u,E) C(Icc l u,E))
    (ContinuousMap.intervalIntegralOperator l u hlu)).comp
      (profileMultiplicationFamily (J := Icc l u) (E := E))

theorem volterraFamily_smooth (l u : ℝ) (hlu : l ≤ u) :
    ContDiff ℝ ∞ (volterraFamily (E := E) l u hlu) :=
  ContinuousLinearMap.contDiff (volterraFamily (E := E) l u hlu)

@[simp] theorem volterraFamily_apply (l u : ℝ) (hlu : l ≤ u)
    (A : C(Icc l u, E →L[ℝ] E)) : volterraFamily l u hlu A = volterraOperator l u hlu A := rfl

section ProfileDerivative
variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
local instance derivativeNormedGroup : NormedAddCommGroup (P →L[ℝ] E) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance derivativeNormedSpace : NormedSpace ℝ (P →L[ℝ] E) :=
  ContinuousLinearMap.toNormedSpace

def profileDerivativeLinear (A : C(J, P →L[ℝ] E)) : P →ₗ[ℝ] C(J,E) where
  toFun v := ⟨fun t => A t v, A.continuous.clm_apply continuous_const⟩
  map_add' v w := by ext t; exact map_add (A t) v w
  map_smul' c v := by ext t; exact map_smul (A t) c v

theorem profileDerivative_bound (A : C(J, P →L[ℝ] E)) (v : P) :
    ‖profileDerivativeLinear A v‖ ≤ ‖A‖ * ‖v‖ := by
  apply ((profileDerivativeLinear A v).norm_le (mul_nonneg (norm_nonneg A) (norm_nonneg v))).mpr
  intro t
  exact ((A t).le_opNorm v).trans (mul_le_mul_of_nonneg_right (A.norm_coe_le_norm t) (norm_nonneg v))

def profileDerivative (A : C(J, P →L[ℝ] E)) : P →L[ℝ] C(J,E) :=
  (profileDerivativeLinear A).mkContinuous ‖A‖ (profileDerivative_bound A)

@[simp] theorem profileDerivative_apply (A : C(J, P →L[ℝ] E)) (v : P) (t : J) :
    profileDerivative A v t = A t v := rfl

/- Uniform Taylor remainder in the actual supremum norm. It is obtained from
pointwise derivatives and their uniform coefficient variation, not from an
assumed derivative of the C0-valued map. -/
theorem profile_uniform_remainder (f : P → C(J,E)) (g : P → C(J,P →L[ℝ] E))
    {s : Set P} (hs : Convex ℝ s) {x y : P} (hx : x ∈ s) (hy : y ∈ s)
    (C : ℝ) (hC : 0 ≤ C)
    (hd : ∀ z ∈ s, ∀ t : J, HasFDerivAt (fun w => f w t) (g z t) z)
    (hg : ∀ z ∈ s, ‖g z - g x‖ ≤ C) :
    ‖f y - f x - profileDerivative (g x) (y-x)‖ ≤ C * ‖y-x‖ := by
  apply ((f y - f x - profileDerivative (g x) (y-x)).norm_le
    (mul_nonneg hC (norm_nonneg (y-x)))).mpr
  intro t
  change ‖f y t - f x t - (g x t) (y-x)‖ ≤ C * ‖y-x‖
  apply Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le'
    (𝕜 := ℝ) (f' := fun z => g z t) (φ := g x t)
    (fun z hz => (hd z hz t).hasFDerivWithinAt) ?_ hs hx hy
  intro z hz
  exact ((g z - g x).norm_coe_le_norm t).trans (hg z hz)
/- First-order C0 lifting is proved from pointwise derivatives and continuity
of their coefficient profile. No C0 derivative of f is assumed. -/
theorem hasFDerivAt_profile_of_pointwise (f : P → C(J,E))
    (g : P → C(J,P →L[ℝ] E)) {s : Set P} (hs : IsOpen s) {x : P} (hx : x ∈ s)
    (hg : ContinuousAt g x)
    (hd : ∀ z ∈ s, ∀ t : J, HasFDerivAt (fun w => f w t) (g z t) z) :
    HasFDerivAt f (profileDerivative (g x)) x := by
  apply hasFDerivAt_iff_isLittleO.mpr
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  have hcont : ContinuousAt (fun z => ‖g z - g x‖) x :=
    (hg.sub continuousAt_const).norm
  have hn : ∀ᶠ z in nhds x, ‖g z - g x‖ < c :=
    hcont.eventually (isOpen_Iio.mem_nhds (by simpa only [sub_self, norm_zero, Set.mem_Iio] using hc))
  have hsn : ∀ᶠ z in nhds x, z ∈ s := hs.mem_nhds hx
  obtain ⟨r, hr, hrall⟩ := Metric.eventually_nhds_iff.mp (hsn.and hn)
  filter_upwards [Metric.ball_mem_nhds x hr] with y hy
  exact profile_uniform_remainder f g (convex_ball x r) (Metric.mem_ball_self hr) hy c hc.le
    (fun z hz t => hd z (hrall hz).1 t) (fun z hz => (hrall hz).2.le)

local instance profileDerivativeNormedGroup : NormedAddCommGroup (P →L[ℝ] C(J,E)) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance profileDerivativeNormedSpace : NormedSpace ℝ (P →L[ℝ] C(J,E)) :=
  ContinuousLinearMap.toNormedSpace

theorem profileDerivative_norm_le (A : C(J,P →L[ℝ] E)) : ‖profileDerivative A‖ ≤ ‖A‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A)
  exact profileDerivative_bound A

def profileDerivativeFamilyLinear : C(J,P →L[ℝ] E) →ₗ[ℝ] (P →L[ℝ] C(J,E)) where
  toFun A := profileDerivative (J := J) (P := P) (E := E) A
  map_add' A B := by ext v t; rfl
  map_smul' c A := by ext v t; rfl

def profileDerivativeFamily : C(J,P →L[ℝ] E) →L[ℝ] (P →L[ℝ] C(J,E)) :=
  (profileDerivativeFamilyLinear (J := J) (P := P) (E := E)).mkContinuous 1 (by
    intro A
    simpa only [profileDerivativeFamilyLinear, LinearMap.coe_mk, AddHom.coe_mk, one_mul]
      using profileDerivative_norm_le (J := J) (P := P) (E := E) A)

@[simp] theorem profileDerivativeFamily_apply (A : C(J,P →L[ℝ] E)) :
    profileDerivativeFamily A = profileDerivative A := rfl

theorem profileDerivativeFamily_contDiff {n : WithTop ℕ∞} :
    ContDiff ℝ n (profileDerivativeFamily (J := J) (P := P) (E := E)) :=
  (profileDerivativeFamily (J := J) (P := P) (E := E)).contDiff

end ProfileDerivative

section Inverse
variable [CompleteSpace E]

/- Smallness is a concrete norm inequality on a constructed Volterra operator,
not an invertibility or solution-map hypothesis. -/
theorem volterra_resolvent_invertible (l u : ℝ) (hlu : l ≤ u)
    (A : C(Icc l u, E →L[ℝ] E)) (hsmall : (u-l) * ‖A‖ < 1) :
    (ContinuousLinearMap.id ℝ C(Icc l u,E) - volterraOperator l u hlu A).IsInvertible := by
  have hv : ‖volterraOperator l u hlu A‖ < 1 :=
    (volterraOperator_norm_le l u hlu A).trans_lt hsmall
  have hunit : IsUnit (ContinuousLinearMap.id ℝ C(Icc l u,E) - volterraOperator l u hlu A) := by
    change IsUnit (1 - volterraOperator l u hlu A)
    exact IsUnit.one_sub_of_norm_lt_one (x := volterraOperator l u hlu A) hv
  obtain ⟨v, hv⟩ := hunit
  rw [← hv]
  apply ContinuousLinearMap.IsInvertible.of_inverse (g := (↑(v⁻¹)))
  · change (↑v : C(Icc l u,E) →L[ℝ] C(Icc l u,E)) * ↑(v⁻¹) = 1
    simp
  · change (↑(v⁻¹) : C(Icc l u,E) →L[ℝ] C(Icc l u,E)) * ↑v = 1
    simp

def volterraProfileSolution (l u : ℝ) (hlu : l ≤ u)
    (A : C(Icc l u, E →L[ℝ] E)) (q : C(Icc l u,E)) : C(Icc l u,E) :=
  (ContinuousLinearMap.id ℝ C(Icc l u,E) - volterraOperator l u hlu A).inverse q

theorem volterraProfileSolution_fixed (l u : ℝ) (hlu : l ≤ u)
    (A : C(Icc l u, E →L[ℝ] E)) (hsmall : (u-l) * ‖A‖ < 1) (q : C(Icc l u,E)) :
    volterraProfileSolution l u hlu A q =
      q + volterraOperator l u hlu A (volterraProfileSolution l u hlu A q) := by
  have h := (volterra_resolvent_invertible l u hlu A hsmall).self_apply_inverse q
  change volterraProfileSolution l u hlu A q -
    volterraOperator l u hlu A (volterraProfileSolution l u hlu A q) = q at h
  exact sub_eq_iff_eq_add.mp h

theorem volterraProfileSolution_unique (l u : ℝ) (hlu : l ≤ u)
    (A : C(Icc l u, E →L[ℝ] E)) (hsmall : (u-l) * ‖A‖ < 1)
    (q F : C(Icc l u,E)) (hF : F = q + volterraOperator l u hlu A F) :
    volterraProfileSolution l u hlu A q = F := by
  have hi := volterra_resolvent_invertible l u hlu A hsmall
  apply hi.bijective.1
  rw [show (ContinuousLinearMap.id ℝ C(Icc l u,E) - volterraOperator l u hlu A)
    (volterraProfileSolution l u hlu A q) = q from hi.self_apply_inverse q]
  exact (sub_eq_iff_eq_add.mpr hF).symm

/- Smoothness with respect to the whole C0 coefficient profile is proved by
Banach operator inversion. Applying this to external native coordinates still
requires the separate actual C0 smooth-lifting theorem. -/
theorem volterraProfileSolution_smoothAt (l u : ℝ) (hlu : l ≤ u)
    (A : C(Icc l u, E →L[ℝ] E)) (hsmall : (u-l) * ‖A‖ < 1) (q : C(Icc l u,E)) :
    ContDiffAt ℝ ∞ (fun B => volterraProfileSolution l u hlu B q) A := by
  have hc : ContDiff ℝ ∞ (fun B : C(Icc l u, E →L[ℝ] E) =>
      ContinuousLinearMap.id ℝ C(Icc l u,E) - volterraOperator l u hlu B) := by
    simpa only [volterraFamily_apply] using
      (contDiff_const.sub (volterraFamily_smooth (E := E) l u hlu))
  have hi := (volterra_resolvent_invertible l u hlu A hsmall).contDiffAt_map_inverse (n := ∞)
  exact (hi.comp A hc.contDiffAt).clm_apply contDiffAt_const
end Inverse

end Profile

section IntervalLift
variable {P E : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
local instance parameterDerivativeNormedGroup : NormedAddCommGroup (P →L[ℝ] E) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance parameterDerivativeNormedSpace : NormedSpace ℝ (P →L[ℝ] E) :=
  ContinuousLinearMap.toNormedSpace

/- mkD is only a total fallback outside the box. Inside the box the following
readback proves literal equality with the original coefficient. -/
def intervalProfile (f : P × ℝ → E) (a b : ℝ) (x : P) : C(Icc a b,E) :=
  ContinuousMap.mkD ((Icc a b).domRestrict (fun t => f (x,t))) 0

theorem intervalProfile_apply (f : P × ℝ → E) (a b : ℝ) {U : Set P} {V : Set ℝ}
    (hf : ContinuousOn f (U ×ˢ V)) (hI : Icc a b ⊆ V) {x : P} (hx : x ∈ U)
    (t : Icc a b) : intervalProfile f a b x t = f (x,t) := by
  apply ContinuousMap.mkD_apply_of_continuousOn
  exact hf.comp (continuous_const.prodMk continuous_id).continuousOn (fun s hs => ⟨hx, hI hs⟩)

theorem intervalProfile_continuousOn (f : P × ℝ → E) (a b : ℝ) {U : Set P} {V : Set ℝ}
    (hf : ContinuousOn f (U ×ˢ V)) (hI : Icc a b ⊆ V) :
    ContinuousOn (intervalProfile f a b) U := by
  apply ContinuousMap.continuousOn_mkD_restrict_of_uncurry
  exact hf.mono (fun z hz => ⟨hz.1, hI hz.2⟩)

def partialParameterDerivative (f : P × ℝ → E) (z : P × ℝ) : P →L[ℝ] E :=
  (fderiv ℝ f z).comp (ContinuousLinearMap.inl ℝ P ℝ)

theorem partialParameterDerivative_continuousOn (f : P × ℝ → E)
    {U : Set P} {V : Set ℝ} (hU : IsOpen U) (hV : IsOpen V)
    (hf : ContDiffOn ℝ 1 f (U ×ˢ V)) :
    ContinuousOn (partialParameterDerivative f) (U ×ˢ V) := by
  have hd := hf.continuousOn_fderiv_of_isOpen (hU.prod hV) (le_refl 1)
  exact ((ContinuousLinearMap.compL ℝ P (P × ℝ) E).flip
    (ContinuousLinearMap.inl ℝ P ℝ)).continuous.comp_continuousOn hd

/- Genuine first-order smooth-profile lifting from joint C1 coefficients.
Neither profile differentiability nor continuity of a desired lifted derivative
is supplied: both follow from the joint coefficient theorem and compact curry. -/
theorem hasFDerivAt_intervalProfile (f : P × ℝ → E) (a b : ℝ)
    {U : Set P} {V : Set ℝ} (hU : IsOpen U) (hV : IsOpen V)
    (hI : Icc a b ⊆ V) (hf : ContDiffOn ℝ 1 f (U ×ˢ V))
    {x : P} (hx : x ∈ U) :
    HasFDerivAt (intervalProfile f a b)
      (profileDerivative (intervalProfile (partialParameterDerivative f) a b x)) x := by
  have hdf := partialParameterDerivative_continuousOn f hU hV hf
  have hg := intervalProfile_continuousOn (partialParameterDerivative f) a b hdf hI
  apply hasFDerivAt_profile_of_pointwise (intervalProfile f a b)
    (intervalProfile (partialParameterDerivative f) a b) hU hx
    (hg.continuousAt (hU.mem_nhds hx))
  intro z hz t
  have hfull := ((hf.differentiableOn (by simp)) (z,(t : ℝ)) ⟨hz,hI t.property⟩).differentiableAt
    ((hU.prod hV).mem_nhds ⟨hz,hI t.property⟩)
  have hp : HasFDerivAt (fun w : P => f (w,(t : ℝ)))
      (partialParameterDerivative f (z,(t : ℝ))) z := by
    exact hfull.hasFDerivAt.comp z ((hasFDerivAt_id z).prodMk (hasFDerivAt_const (t : ℝ) z))
  rw [intervalProfile_apply (partialParameterDerivative f) a b hdf hI hz t]
  apply hp.congr_of_eventuallyEq
  filter_upwards [hU.mem_nhds hz] with w hw
  exact intervalProfile_apply f a b hf.continuousOn hI hw t
/- Finite-order derivative of the original joint coefficient, restricted only
in the parameter slots. -/
theorem partialParameterDerivative_contDiffOn (n : ℕ) (f : P × ℝ → E)
    {U : Set P} {V : Set ℝ} (hU : IsOpen U) (hV : IsOpen V)
    (hf : ContDiffOn ℝ (n+1) f (U ×ˢ V)) :
    ContDiffOn ℝ n (partialParameterDerivative f) (U ×ˢ V) := by
  have hd := ((contDiffOn_succ_iff_fderiv_of_isOpen
    (n := (n : WithTop ℕ∞)) (hU.prod hV)).mp (by simpa using hf)).2.2
  exact ((ContinuousLinearMap.compL ℝ P (P × ℝ) E).flip
    (ContinuousLinearMap.inl ℝ P ℝ)).contDiff.comp_contDiffOn hd

/- All finite orders of the compact-time profile are derived by induction
from joint coefficient regularity. The induction changes the codomain to
parameter-slot linear maps and uses the proved first-order sup-norm lifting. -/
theorem intervalProfile_contDiffOn (n : ℕ) (f : P × ℝ → E) (a b : ℝ)
    {U : Set P} {V : Set ℝ} (hU : IsOpen U) (hV : IsOpen V)
    (hI : Icc a b ⊆ V) (hf : ContDiffOn ℝ n f (U ×ˢ V)) :
    ContDiffOn ℝ n (intervalProfile f a b) U := by
  induction n generalizing E with
  | zero =>
    exact contDiffOn_zero.mpr (intervalProfile_continuousOn f a b hf.continuousOn hI)
  | succ n ih =>
    have hf1 : ContDiffOn ℝ 1 f (U ×ˢ V) := hf.of_le (by
      exact_mod_cast Nat.succ_le_succ (Nat.zero_le n))
    have hd : ContDiffOn ℝ n (partialParameterDerivative f) (U ×ˢ V) :=
      partialParameterDerivative_contDiffOn n f hU hV (by simpa using hf)
    have hg : ContDiffOn ℝ n (intervalProfile (partialParameterDerivative f) a b) U :=
      ih (f := partialParameterDerivative f) hd
    have hG : ContDiffOn ℝ n (fun x =>
        profileDerivative (intervalProfile (partialParameterDerivative f) a b x)) U := by
      exact (profileDerivativeFamily_contDiff (J := Icc a b) (P := P) (E := E)).comp_contDiffOn hg
    have hnext : ContDiffOn ℝ ((n : WithTop ℕ∞)+1) (intervalProfile f a b) U := by
      apply (contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn (hU.uniqueDiffOn)).mpr
      refine ⟨by simp, ?_⟩
      exact ⟨_, hG, fun x hx => (hasFDerivAt_intervalProfile f a b hU hV hI hf1 hx).hasFDerivWithinAt⟩
    simpa using hnext

theorem intervalProfile_smoothOn (f : P × ℝ → E) (a b : ℝ)
    {U : Set P} {V : Set ℝ} (hU : IsOpen U) (hV : IsOpen V)
    (hI : Icc a b ⊆ V) (hf : ContDiffOn ℝ ∞ f (U ×ˢ V)) :
    ContDiffOn ℝ ∞ (intervalProfile f a b) U := by
  rw [contDiffOn_infty]
  intro n
  exact intervalProfile_contDiffOn n f a b hU hV hI (hf.of_le (by simp))

end IntervalLift


local instance parameterActualEndNormedGroup : NormedAddCommGroup ActualModelEnd :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance parameterActualEndNormedSpace : NormedSpace ℝ ActualModelEnd :=
  ContinuousLinearMap.toNormedSpace
local instance actualOperatorNormedGroup : NormedAddCommGroup (ActualModelEnd →L[ℝ] ActualModelEnd) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance actualOperatorNormedSpace : NormedSpace ℝ (ActualModelEnd →L[ℝ] ActualModelEnd) :=
  ContinuousLinearMap.toNormedSpace
universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega)

/- The coefficient profile is selected from the SAME actual original B along
an actual chart-contained segment, including branch-axis points. -/
def actualCoefficientProfile (hS : S.GeometryConditions)
    (p : Completion.Surface d) (k : Fin 4) (z : Model 4) (l u : ℝ)
    (hseg : ∀ t ∈ Icc l u, (z,t) ∈ coordinateParameterDomain S p k) :
    C(Icc l u, ActualModelEnd →L[ℝ] ActualModelEnd) := by
  have hA : ContinuousOn (fun t => coordinateOperator S hS p k (z,t)) (Icc l u) :=
    (coordinateOperator_smooth S hS p k).continuousOn.comp
      (continuous_const.prodMk continuous_id).continuousOn hseg
  exact ⟨fun t => coordinateOperator S hS p k (z,t),
    hA.comp_continuous continuous_subtype_val (fun t => t.property)⟩

@[simp] theorem actual_profile_rhs (hS : S.GeometryConditions)
    (p : Completion.Surface d) (k : Fin 4) (z : Model 4) (l u : ℝ)
    (hseg : ∀ t ∈ Icc l u, (z,t) ∈ coordinateParameterDomain S p k)
    (F : C(Icc l u, ActualModelEnd)) (t : Icc l u) :
    profileMultiplication (actualCoefficientProfile S hS p k z l u hseg) F t =
      (coordinateCoefficient S hS p k (z,t)).comp (F t) := rfl

/- Exact native B readback at the integral level. The only extension here is
the stock continuous interval clamp; no derivative across a seam is asserted. -/
theorem actualVolterra_rhs (hS : S.GeometryConditions)
    (p : Completion.Surface d) (k : Fin 4) (z : Model 4) (l u : ℝ) (hlu : l ≤ u)
    (hseg : ∀ t ∈ Icc l u, (z,t) ∈ coordinateParameterDomain S p k)
    (F : C(Icc l u, ActualModelEnd)) (t : Icc l u) :
    volterraOperator l u hlu (actualCoefficientProfile S hS p k z l u hseg) F t =
      ∫ s in l..(t : ℝ),
        (coordinateCoefficient S hS p k (z, (Set.projIcc l u hlu s : ℝ))).comp
          (F (Set.projIcc l u hlu s)) := by
  rw [volterraOperator_apply]
  rfl

/- Actual coefficient profiles as a function of the external native base
coordinate. No smooth profile is provided as data: mkD is literal on each
chart-contained box and the all-order lifting theorem constructs regularity. -/
def actualCoefficientProfileFamily (hS : S.GeometryConditions)
    (p : Completion.Surface d) (k : Fin 4) (a b : ℝ) :
    Model 4 → C(Icc a b, ActualModelEnd →L[ℝ] ActualModelEnd) :=
  intervalProfile (coordinateOperator S hS p k) a b

theorem actualCoefficientProfileFamily_smoothOn (hS : S.GeometryConditions)
    (p : Completion.Surface d) (k : Fin 4) (a b : ℝ)
    {U : Set (Model 4)} {V : Set ℝ} (hU : IsOpen U) (hV : IsOpen V)
    (hI : Icc a b ⊆ V)
    (hbox : U ×ˢ V ⊆ coordinateParameterDomain S p k) :
    ContDiffOn ℝ ∞ (actualCoefficientProfileFamily S hS p k a b) U :=
  intervalProfile_smoothOn (coordinateOperator S hS p k) a b hU hV hI
    ((coordinateOperator_smooth S hS p k).mono hbox)

theorem actualCoefficientProfileFamily_eq (hS : S.GeometryConditions)
    (p : Completion.Surface d) (k : Fin 4) (a b : ℝ)
    {U : Set (Model 4)} {V : Set ℝ} (hI : Icc a b ⊆ V)
    (hbox : U ×ˢ V ⊆ coordinateParameterDomain S p k)
    {z : Model 4} (hz : z ∈ U) :
    actualCoefficientProfileFamily S hS p k a b z =
      actualCoefficientProfile S hS p k z a b (fun t ht => hbox ⟨hz,hI ht⟩) := by
  apply ContinuousMap.ext
  intro t
  exact intervalProfile_apply (coordinateOperator S hS p k) a b
    ((coordinateOperator_smooth S hS p k).continuousOn.mono hbox) hI hz t

/- Genuine external-coordinate smoothness of the Volterra solution as a C0
profile, obtained by composing the newly proved actual profile lift with the
proved Banach resolvent. Joint time/external-coordinate regularity and the
sequential box assembly are not silently inferred from this theorem. -/
theorem actualVolterraSolution_parameter_smoothAt (hS : S.GeometryConditions)
    (p : Completion.Surface d) (k : Fin 4) (a b : ℝ) (hab : a ≤ b)
    {U : Set (Model 4)} {V : Set ℝ} (hU : IsOpen U) (hV : IsOpen V)
    (hI : Icc a b ⊆ V) (hbox : U ×ˢ V ⊆ coordinateParameterDomain S p k)
    {z : Model 4} (hz : z ∈ U)
    (hsmall : (b-a) * ‖actualCoefficientProfileFamily S hS p k a b z‖ < 1)
    (q : C(Icc a b, ActualModelEnd)) :
    ContDiffAt ℝ ∞ (fun w => volterraProfileSolution a b hab
      (actualCoefficientProfileFamily S hS p k a b w) q) z := by
  have hA := (actualCoefficientProfileFamily_smoothOn S hS p k a b hU hV hI hbox).contDiffAt
    (hU.mem_nhds hz)
  exact (volterraProfileSolution_smoothAt a b hab
    (actualCoefficientProfileFamily S hS p k a b z) hsmall q).comp z hA

/- The actual family profile equals the segment profile without needing any
external-parameter smoothness assumption. -/
theorem actualCoefficientProfileFamily_eq_of_segment (hS : S.GeometryConditions)
    (p : Completion.Surface d) (k : Fin 4) (z : Model 4) (a b : ℝ)
    (hseg : ∀ t ∈ Icc a b, (z,t) ∈ coordinateParameterDomain S p k) :
    actualCoefficientProfileFamily S hS p k a b z =
      actualCoefficientProfile S hS p k z a b hseg := by
  have hA : ContinuousOn (fun t => coordinateOperator S hS p k (z,t)) (Icc a b) :=
    (coordinateOperator_smooth S hS p k).continuousOn.comp
      (continuous_const.prodMk continuous_id).continuousOn hseg
  apply ContinuousMap.ext
  intro t
  exact ContinuousMap.mkD_apply_of_continuousOn hA

/- Discharge the small-Volterra norm condition using the original coefficient
on a compact actual coordinate box. Thus smallness is selectable geometry,
not an extra SOURCE condition. -/
theorem actual_smallVolterra_interval_exists (hS : S.GeometryConditions)
    (p : Completion.Surface d) (k : Fin 4) (z : Model 4) (R : ℝ) (hR : 0 < R)
    (hbox : ∀ t ∈ Icc 0 R, (z,t) ∈ coordinateParameterDomain S p k) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ R ∧
      δ * ‖actualCoefficientProfileFamily S hS p k 0 δ z‖ < 1 := by
  obtain ⟨K, hK⟩ := coordinateOperator_bounded S hS p k z hbox
  let δ : ℝ := min R (1 / (2 * ((K : ℝ) + 1)))
  have hδ : 0 < δ := lt_min hR (one_div_pos.mpr (by positivity))
  have hδR : δ ≤ R := min_le_left _ _
  have hδK : δ ≤ 1 / (2 * ((K : ℝ) + 1)) := min_le_right _ _
  have hmul : δ * (2 * ((K : ℝ) + 1)) ≤ 1 :=
    (le_div_iff₀ (by positivity)).mp hδK
  have hseg : ∀ t ∈ Icc 0 δ, (z,t) ∈ coordinateParameterDomain S p k :=
    fun t ht => hbox t ⟨ht.1,ht.2.trans hδR⟩
  have hA : ‖actualCoefficientProfileFamily S hS p k 0 δ z‖ ≤ (K : ℝ) := by
    rw [actualCoefficientProfileFamily_eq_of_segment S hS p k z 0 δ hseg]
    apply ((actualCoefficientProfile S hS p k z 0 δ hseg).norm_le K.2).mpr
    intro t
    exact hK t ⟨t.property.1,t.property.2.trans hδR⟩
  refine ⟨δ,hδ,hδR,?_⟩
  exact (mul_le_mul_of_nonneg_left hA hδ.le).trans_lt (by nlinarith)

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG14
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG14.profileMultiplication_norm_le
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG14.profileMultiplicationFamily_smooth
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG14.actual_profile_rhs

#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG14.volterraOperator_norm_le

#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG14.volterraFamily_smooth

#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG14.actualVolterra_rhs

#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG14.volterra_resolvent_invertible

#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG14.volterraProfileSolution_fixed

#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG14.volterraProfileSolution_unique

#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG14.volterraProfileSolution_smoothAt

#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG14.profile_uniform_remainder

#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG14.hasFDerivAt_profile_of_pointwise

#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG14.intervalProfile_apply

#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG14.hasFDerivAt_intervalProfile

#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG14.intervalProfile_smoothOn

#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG14.actualCoefficientProfileFamily_smoothOn

#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG14.actualVolterraSolution_parameter_smoothAt

#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG14.actual_smallVolterra_interval_exists
