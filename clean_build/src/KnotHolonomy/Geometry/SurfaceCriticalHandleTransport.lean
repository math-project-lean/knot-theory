import KnotHolonomy.Geometry.SurfaceCriticalHandleModification
import KnotHolonomy.Geometry.SurfaceParameterLevelTransport
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.ODE.Gronwall

/-!
# Actual critical-relative whole sublevel surgery transport

This production module keeps the SAME selected chart and relative field.
The first analytic atoms below do not assert the unfinished whole principal.
-/
noncomputable section
open Set Function Filter Topology Manifold MeasureTheory
open scoped Manifold ContDiff Interval
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
universe u v w z
namespace KnotHolonomy.Geometry.SurfaceCriticalHandleTransport
open SurfaceLocalGeometry SurfaceRelativeMorse
open SurfaceCriticalHandleModification SurfaceParameterLevelTransport SurfaceRegularSublevelAtlas

/-- Actual continuous coefficient primitive on ordinary real time. -/
def linearPrimitive (A : ℝ → ℝ) (t : ℝ) : ℝ := ∫ s in (0:ℝ)..t, A s

def integratingFactor (A : ℝ → ℝ) (t : ℝ) : ℝ := Real.exp (-linearPrimitive A t)

/-- Genuine FTC-1; continuity of the actual coefficient is explicit. -/
theorem linearPrimitive_hasDerivAt {A : ℝ → ℝ} (hA : Continuous A) (t : ℝ) :
    HasDerivAt (linearPrimitive A) (A t) t := by
  exact intervalIntegral.integral_hasDerivAt_right (hA.intervalIntegrable 0 t)
    hA.aestronglyMeasurable.stronglyMeasurableAtFilter hA.continuousAt

/-- The integrating factor is positive at EVERY actual time. -/
theorem integratingFactor_pos (A : ℝ → ℝ) (t : ℝ) : 0 < integratingFactor A t :=
  Real.exp_pos _

/-- The actual linear equation, not the derivative0 equation, differentiates
into a zero derivative after multiplying by its generated integrating factor. -/
theorem linear_equation_integratingFactor_hasDerivAt
    {A F : ℝ → ℝ} (hA : Continuous A) {t : ℝ}
    (hF : HasDerivAt F (A t * F t) t) :
    HasDerivAt (fun s => integratingFactor A s * F s) 0 t := by
  have he := ((linearPrimitive_hasDerivAt hA t).neg.exp).mul hF
  convert! he using 1
  ring

/-- Ordinary FTC-2 proves zero on both signed CLOSED intervals, including
both endpoints; no derivative0 assumption is made on the original F. -/
theorem scalar_linear_zero_closed_segment
    {A F : ℝ → ℝ} (hA : Continuous A) {t : ℝ} (h0 : F 0 = 0)
    (hEq : ∀ s ∈ uIcc (0:ℝ) t, HasDerivAt F (A s * F s) s) : F t = 0 := by
  have hE : ∀ s ∈ uIcc (0:ℝ) t,
      HasDerivAt (fun r => integratingFactor A r * F r) 0 s :=
    fun s hs => linear_equation_integratingFactor_hasDerivAt hA (hEq s hs)
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hE
    (intervalIntegrable_const (a := (0:ℝ)) (b := t) (c := (0:ℝ)))
  have hProduct : integratingFactor A t * F t = 0 := by
    simpa only [intervalIntegral.integral_zero,h0,mul_zero,sub_zero] using hFTC.symm
  exact (mul_eq_zero.mp hProduct).resolve_left (ne_of_gt (integratingFactor_pos A t))

/-- Actual compact signed time segments provide a generated finite bound
on the continuous coefficient. Full trajectories are not asserted compact. -/
theorem continuous_coefficient_bounded_closed_segment
    {A : ℝ → ℝ} (hA : Continuous A) (t : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ uIcc (0:ℝ) t, |A s| ≤ C := by
  obtain ⟨s,hs,hMax⟩ := isCompact_uIcc.exists_isMaxOn
    ⟨0,left_mem_uIcc⟩ hA.abs.continuousOn
  exact ⟨|A s|,abs_nonneg _,fun r hr => hMax hr⟩

/-- A true scalar-strip barrier for ρ'=Aρ on signed closed segments.
The compact closed segment lies strictly inside the real clock buffer;
closure exits are checked by the actual scalar value, not by arbitrary N. -/
theorem scalar_linear_zero_barrier_closed_interval
    {F A : ℝ → ℝ} (hF : Continuous F) (hA : Continuous A) {a b η t : ℝ}
    (hη : 0 < η) (ha : a < min 0 t) (hb : max 0 t < b) (h0 : F 0 = 0)
    (hEq : ∀ s ∈ Ioo a b, F s ∈ Ioo (-η) η → HasDerivAt F (A s * F s) s) :
    F t = 0 := by
  let P := Ioo a b ∩ F ⁻¹' Ioo (-η) η
  let Q := connectedComponentIn P 0
  have hP : IsOpen P := isOpen_Ioo.inter (isOpen_Ioo.preimage hF)
  have h0P : (0:ℝ) ∈ P := by
    refine ⟨⟨ha.trans_le (min_le_left _ _),(le_max_left _ _).trans_lt hb⟩,?_⟩
    change F 0 ∈ Ioo (-η) η
    rw [h0]
    constructor <;> linarith
  have h0Q : (0:ℝ) ∈ Q := mem_connectedComponentIn h0P
  have hQOpen : IsOpen Q := hP.connectedComponentIn
  have hQPre : IsPreconnected Q := isPreconnected_connectedComponentIn
  have hQP : Q ⊆ P := connectedComponentIn_subset P 0
  have hZeroQ : EqOn F (fun _ => 0) Q := by
    intro s hs
    have hSegment : uIcc (0:ℝ) s ⊆ Q := hQPre.ordConnected.uIcc_subset h0Q hs
    exact scalar_linear_zero_closed_segment hA h0 (fun r hr =>
      hEq r (hQP (hSegment hr)).1 (hQP (hSegment hr)).2)
  have hZeroClosure : closure Q ⊆ {s : ℝ | F s = 0} :=
    closure_minimal hZeroQ (isClosed_eq hF continuous_const)
  let D := Icc (min 0 t) (max 0 t)
  have h0D : (0:ℝ) ∈ D := ⟨min_le_left _ _,le_max_left _ _⟩
  have htD : t ∈ D := ⟨min_le_right _ _,le_max_right _ _⟩
  have hClosureGuard : closure Q ∩ D ⊆ Q := by
    intro s hs
    have hsP : s ∈ P := by
      refine ⟨⟨ha.trans_le hs.2.1,hs.2.2.trans_lt hb⟩,?_⟩
      change F s ∈ Ioo (-η) η
      rw [hZeroClosure hs.1]
      constructor <;> linarith
    have hInsert : insert s Q ⊆ closure Q := by
      intro r hr
      rcases mem_insert_iff.mp hr with hr | hr
      · simpa only [hr] using hs.1
      · exact subset_closure hr
    have hInsertPre : IsPreconnected (insert s Q) :=
      hQPre.subset_closure (subset_insert s Q) hInsert
    have hInsertP : insert s Q ⊆ P := by
      intro r hr
      rcases mem_insert_iff.mp hr with hr | hr
      · simpa only [hr] using hsP
      · exact hQP hr
    exact hInsertPre.subset_connectedComponentIn (mem_insert_of_mem s h0Q)
      hInsertP (mem_insert s Q)
  have hDQ : D ⊆ Q := isPreconnected_Icc.subset_of_closure_inter_subset hQOpen
    ⟨0,h0D,h0Q⟩ hClosureGuard
  exact hZeroQ (hDQ htD)

/-- The original-value deeper-core cutoff. -/
def valueCutoff (a δ s : ℝ) : ℝ := Real.smoothTransition (2*(s-(a-δ))/δ)

theorem valueCutoff_contDiff (a δ : ℝ) : ContDiff ℝ ∞ (valueCutoff a δ) :=
  Real.smoothTransition.contDiff.comp
    ((contDiff_const.mul (contDiff_id.sub contDiff_const)).div_const δ)

theorem valueCutoff_bounds (a δ s : ℝ) : 0 ≤ valueCutoff a δ s ∧ valueCutoff a δ s ≤ 1 :=
  ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩

theorem valueCutoff_zero {a δ s : ℝ} (hδ : 0 < δ) (hs : s ≤ a-δ) : valueCutoff a δ s = 0 := by
  exact Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le)

theorem valueCutoff_one {a δ s : ℝ} (hδ : 0 < δ) (hs : a-δ/2 ≤ s) : valueCutoff a δ s = 1 := by
  apply Real.smoothTransition.one_of_one_le
  rw [le_div_iff₀ hδ]
  linarith

variable {S : Type u} [TopologicalSpace S] [ChartedSpace HalfPlane S]
  [IsManifold boundaryModel ∞ S] [T2Space S]
abbrev I := SurfaceInterior S
abbrev Scalar := C^∞⟮boundaryModel,S;𝓘(ℝ),ℝ⟯

/-- The desired inner guards are expanded analytic OUTPUT, generated from
ε and the actual produced M bounds, never a principal raw certificate. -/
def InnerBufferControl (f : Scalar (S := S)) (p : I (S := S)) (ε δ σ : ℝ)
    (M : Scalar (S := S)) : Prop :=
  0 < δ ∧ δ < ε/4 ∧ 0 < σ ∧ σ < 1/8 ∧ σ < δ/(8*ε) ∧
  (∀ t q, t ∈ Ioo (-σ) (1+σ) →
    f q-t*M q=f (p:S)+ε-2*ε*t → f (p:S)-ε-δ/4 ≤ f q) ∧
  (∀ t q, t ∈ Icc (0:ℝ) 1 →
    f q-t*M q=f (p:S)+ε-2*ε*t → f (p:S)-ε ≤ f q)

omit [IsManifold boundaryModel ∞ S] [T2Space S] in
/-- Fixed δ=ε/8 and σ=1/128 are generated. The stronger lower f≥a is
proved ONLY at actual[0,1], separately from the inner-buffer inequality. -/
theorem innerBufferControl_generated
    (f : Scalar (S := S)) (p : I (S := S)) {ε : ℝ} (hε : 0 < ε)
    (M : Scalar (S := S)) (hM : ∀ q : S, 0 ≤ M q ∧ M q ≤ 3*ε) :
    InnerBufferControl f p ε (ε/8) (1/128) M := by
  refine ⟨by positivity,by linarith,by norm_num,by norm_num,?_,?_,?_⟩
  · rw [lt_div_iff₀ (by positivity : 0 < 8*ε)]
    linarith
  · intro t q ht he
    by_cases ht₀ : 0 ≤ t
    · have hmul := mul_nonneg ht₀ (hM q).1
      nlinarith [ht.2]
    · have hmul := mul_le_mul_of_nonpos_left (hM q).2 (le_of_not_ge ht₀)
      nlinarith [ht.1]
  · intro t q ht he
    have hmul := mul_nonneg ht.1 (hM q).1
    nlinarith [ht.2]

/-- Actual time cutoff with plateau [-σ/2,1+σ/2] and strict support
buffer [-3σ/4,1+3σ/4] as specified by the corrected relative contract. -/
def relativeTimeCutoff (σ t : ℝ) : ℝ :=
  Real.smoothTransition ((t+3*σ/4)/(σ/4)) *
    Real.smoothTransition ((1+3*σ/4-t)/(σ/4))

omit [IsManifold boundaryModel ∞ S] [T2Space S] in
theorem relativeTimeCutoff_contDiff (σ : ℝ) : ContDiff ℝ ∞ (relativeTimeCutoff σ) :=
  (Real.smoothTransition.contDiff.comp ((contDiff_id.add contDiff_const).div_const (σ/4))).mul
    (Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const (σ/4)))

omit [IsManifold boundaryModel ∞ S] [T2Space S] in
theorem relativeTimeCutoff_one {σ t : ℝ} (hσ : 0 < σ)
    (ht : t ∈ Icc (-σ/2) (1+σ/2)) : relativeTimeCutoff σ t = 1 := by
  have hl : Real.smoothTransition ((t+3*σ/4)/(σ/4)) = 1 := by
    apply Real.smoothTransition.one_of_one_le
    rw [le_div_iff₀ (by positivity : 0 < σ/4)]
    linarith [ht.1]
  have hr : Real.smoothTransition ((1+3*σ/4-t)/(σ/4)) = 1 := by
    apply Real.smoothTransition.one_of_one_le
    rw [le_div_iff₀ (by positivity : 0 < σ/4)]
    linarith [ht.2]
  simp only [relativeTimeCutoff,hl,hr,mul_one]

omit [IsManifold boundaryModel ∞ S] [T2Space S] in
theorem relativeTimeCutoff_tsupport_subset {σ : ℝ} (hσ : 0 < σ) :
    tsupport (relativeTimeCutoff σ) ⊆ Icc (-3*σ/4) (1+3*σ/4) := by
  apply closure_minimal _ isClosed_Icc
  intro t ht
  constructor
  · by_contra hlo
    have hz : Real.smoothTransition ((t+3*σ/4)/(σ/4)) = 0 :=
      Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))
    apply ht
    simp only [relativeTimeCutoff,hz,zero_mul]
  · by_contra hhi
    have hz : Real.smoothTransition ((1+3*σ/4-t)/(σ/4)) = 0 :=
      Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))
    apply ht
    simp only [relativeTimeCutoff,hz,mul_zero]

omit [IsManifold boundaryModel ∞ S] [T2Space S] in
theorem relativeTimeCutoff_hasCompactSupport {σ : ℝ} (hσ : 0 < σ) :
    HasCompactSupport (relativeTimeCutoff σ) :=
  isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) (relativeTimeCutoff_tsupport_subset hσ)

omit [IsManifold boundaryModel ∞ S] [T2Space S] in
/-- An actual real clock in the inner buffer defines a point of the frozen
OPEN Time domain; no clamp/closed-time extension or extrapolation occurs. -/
def unitTime (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : Time :=
  ⟨t,by constructor <;> linarith [ht.1,ht.2]⟩

def closedRoundedStrips (ε : ℝ) : Set Plane :=
  {z | 7*ε/4 ≤ z 0^2 ∧ z 0^2 ≤ 9*ε/4 ∧
    max (z 0^2-ε) ε ≤ z 1^2 ∧ z 1^2 ≤ B ε (z 0)}

def endpointCellCoordinates (idx : Fin 3) (ε : ℝ) : Set Plane :=
  if idx.val = 0 then Metric.closedBall 0 (Real.sqrt (2*ε))
  else if idx.val = 1 then range (rawCoord ε) ∪ closedRoundedStrips ε
  else Metric.closedBall 0 (Real.sqrt ε)

def cellPreimages (idx : Fin 3) (ψ : OpenPartialHomeomorph (I (S := S)) Plane)
    (ε : ℝ) : Set (I (S := S)) :=
  ψ.symm '' ((Linv idx ε ⟨1,by norm_num [timeOpen]⟩) '' endpointCellCoordinates idx ε)
/-- SAME augmented-flow zero preservation for an ACTUAL linear coefficient.
The coefficient is composed with the actual all-time curve and its signed
closed compact segment is bounded by the preceding generated-bound theorem. -/
theorem step_zero_preserved_of_linear_scalar_strip
    (ρ : ParamScalar (S := S)) (W : SpatialSection (S := S))
    (hW : ContMDiff augModel augModel.tangent ∞
      (fun p => (⟨p,clockField W p⟩ : TangentBundle augModel (ℝ × I (S := S)))))
    (K : Set (I (S := S))) (hK : IsCompact K)
    (hZero : ∀ t : ℝ, ∀ q ∉ K, W (t,q) = 0)
    (A : ℝ × I (S := S) → ℝ) (hA : Continuous A)
    {σ η : ℝ} (hσ : 0 < σ) (hη : 0 < η)
    (hEq : ∀ p : ℝ × I (S := S), p.1 ∈ Ioo (-σ) (1+σ) →
      |ρ (paramInclusion p)| < η →
      mvfderiv augModel (fun z => ρ (paramInclusion z)) p (clockField W p) =
        A p * ρ (paramInclusion p))
    {a b : ℝ} (ha : a ∈ Icc (0:ℝ) 1) (hb : b ∈ Icc (0:ℝ) 1)
    (q : I (S := S)) (hq : ρ (a,(q:S)) = 0) :
    ρ (b,(step W a b q:S)) = 0 := by
  rcases compact_spatial_support_augmented_flow W hW K hK hZero with
    ⟨hDom,hCurve,hSmooth,hClock,hConf,hId,hAdd,hStep,hStepId⟩
  let γ : ℝ → ℝ × I (S := S) := fun s => augFlow W ((a,q),s)
  let F : ℝ → ℝ := fun s => ρ (paramInclusion (γ s))
  let coeff : ℝ → ℝ := fun s => A (γ s)
  have hγ : Continuous γ := hSmooth.continuous.comp (continuous_const.prodMk continuous_id)
  have hF : Continuous F := ρ.contMDiff.continuous.comp
    (paramInclusion_contMDiff.continuous.comp hγ)
  have hCoeff : Continuous coeff := hA.comp hγ
  have hBound : ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ uIcc (0:ℝ) (b-a), |coeff s| ≤ C :=
    continuous_coefficient_bounded_closed_segment hCoeff (b-a)
  have hF0 : F 0 = 0 := by
    dsimp [F,γ]
    rw [hId]
    exact hq
  have hDeriv : ∀ s ∈ Ioo (-σ-a) (1+σ-a), F s ∈ Ioo (-η) η →
      HasDerivAt F (coeff s * F s) s := by
    intro s hs hFs
    have hct : (γ s).1 ∈ Ioo (-σ) (1+σ) := by
      rw [show (γ s).1 = a+s from hClock (a,q) s]
      constructor <;> linarith [hs.1,hs.2]
    have habs : |ρ (paramInclusion (γ s))| < η := abs_lt.mpr hFs
    have hd := augmented_error_hasDerivAt ρ W γ (hCurve (a,q)) s
    rw [hEq (γ s) hct habs] at hd
    exact hd
  have hLeft : -σ-a < min 0 (b-a) := lt_min (by linarith [ha.1]) (by linarith [hb.1])
  have hRight : max 0 (b-a) < 1+σ-a := max_lt (by linarith [ha.2]) (by linarith [hb.2])
  have hResult := scalar_linear_zero_barrier_closed_interval hF hCoeff hη hLeft hRight hF0 hDeriv
  have hct : (γ (b-a)).1 = b := by
    dsimp [γ]
    rw [hClock]
    ring
  change ρ (paramInclusion (γ (b-a))) = 0 at hResult
  change ρ ((γ (b-a)).1,((γ (b-a)).2:S)) = 0 at hResult
  rw [hct] at hResult
  exact hResult

/-- A spatial zero for EVERY clock gives actual ALL-clock deep identity
through the SAME field and actual global native uniqueness. -/
theorem step_fixed_of_spatial_zero
    (W : SpatialSection (S := S))
    (hW : ContMDiff augModel augModel.tangent ∞
      (fun p => (⟨p,clockField W p⟩ : TangentBundle augModel (ℝ × I (S := S)))))
    (K : Set (I (S := S))) (hK : IsCompact K)
    (hZero : ∀ t : ℝ, ∀ q ∉ K, W (t,q) = 0)
    (q : I (S := S)) (hq : ∀ t : ℝ, W (t,q) = 0) (a b : ℝ) : step W a b q = q := by
  let _ : IsManifold augModel 1 (ℝ × I (S := S)) := IsManifold.of_le (n := ∞) (by norm_num)
  have hW1 := hW.of_le (by norm_num : (1:ℕ∞ω) ≤ ∞)
  rcases compact_spatial_support_augmented_flow W hW K hK hZero with
    ⟨hDom,hCurve,hSmooth,hClock,hConf,hId,hAdd,hStep,hStepId⟩
  have hs := stationary_spatial_integralCurve W q hq a
  have heq : (fun s => augFlow W ((a,q),s)) = (fun s : ℝ => (a+s,q)) :=
    isMIntegralCurve_eq_of_contMDiff (fun _ => BoundarylessManifold.isInteriorPoint)
      hW1 (hCurve (a,q)) hs (t₀ := 0) (by simp only [hId,add_zero])
  exact congrArg (fun f : ℝ → ℝ × I (S := S) => (f (b-a)).2) heq

omit [IsManifold boundaryModel ∞ S] [T2Space S] in
/-- Bounded actual β produces the analytic real scalar field. It is not
compactly supported above a and no whole-image compactness is inferred. -/
def realScalarField (ε a δ : ℝ) (s : ℝ) : TangentSpace (𝓘(ℝ)) s :=
  (NormedSpace.fromTangentSpace (𝕜 := ℝ) s).symm (-2*ε*valueCutoff a δ s)

omit [IsManifold boundaryModel ∞ S] [T2Space S] in
def scalarFlow (ε a δ t s : ℝ) : ℝ := maximalIntegralCurve (realScalarField ε a δ) s t

omit [IsManifold boundaryModel ∞ S] [T2Space S] in
theorem realScalarField_contMDiff (ε a δ : ℝ) :
    ContMDiff (𝓘(ℝ)) (𝓘(ℝ)).tangent ∞
      (fun s => (⟨s,realScalarField ε a δ s⟩ : TangentBundle (𝓘(ℝ)) ℝ)) := by
  intro s
  rw [Bundle.contMDiffAt_section s]
  simp only [trivializationAt_model_space_apply]
  change ContMDiffAt (𝓘(ℝ)) (𝓘(ℝ)) ∞ (fun x => -2*ε*valueCutoff a δ x) s
  exact (contMDiff_const.mul (valueCutoff_contDiff a δ).contMDiff).contMDiffAt

omit [IsManifold boundaryModel ∞ S] [T2Space S] in
theorem realScalarField_norm_bound {ε : ℝ} (hε : 0 < ε) (a δ s : ℝ) :
    ‖(NormedSpace.fromTangentSpace (𝕜 := ℝ) s) (realScalarField ε a δ s)‖ ≤ 2*ε := by
  change |-2*ε*valueCutoff a δ s| ≤ 2*ε
  have hb := valueCutoff_bounds a δ s
  rw [abs_of_nonpos (by nlinarith [hb.1])]
  nlinarith [hb.2]
omit [IsManifold boundaryModel ∞ S] [T2Space S] in
/-- Actual finite original critical values generate a coarse isolation
window BEFORE selecting ε. The point is compared in the SAME original S. -/
theorem exists_coarse_critical_value_gap
    (f : Scalar (S := S)) (p : I (S := S)) (hpC : IsCritical f (p:S))
    (hc : f (p:S) < 1) (hFinite : (criticalLocus f).Finite)
    (hValues : InjOn f (criticalLocus f)) :
    ∃ η : ℝ, 0 < η ∧ f (p:S)+2*η < 1 ∧
      ∀ q ∈ criticalLocus f, f q ∈ Icc (f (p:S)-2*η) (f (p:S)+2*η) → q = (p:S) := by
  let D := f '' (criticalLocus f \ {(p:S)})
  have hOther : (criticalLocus f \ {(p:S)}).Finite := hFinite.sdiff
  have hD : D.Finite := hOther.image f
  have hcD : f (p:S) ∉ D := by
    rintro ⟨q,hq,hfq⟩
    have heq : q = (p:S) := hValues hq.1 hpC hfq
    exact hq.2 (mem_singleton_iff.mpr heq)
  obtain ⟨r,hr,hBall⟩ := Metric.mem_nhds_iff.mp (hD.isClosed.isOpen_compl.mem_nhds hcD)
  let η := min r (1-f (p:S))/8
  have hη : 0 < η := by dsimp [η]; positivity
  have hηr : 2*η < r := by
    dsimp [η]
    linarith [min_le_left r (1-f (p:S))]
  have hηc : f (p:S)+2*η < 1 := by
    dsimp [η]
    linarith [min_le_right r (1-f (p:S))]
  refine ⟨η,hη,hηc,?_⟩
  intro q hq hqf
  by_contra hqp
  have hqD : f q ∈ D := ⟨q,⟨hq,by simpa only [mem_singleton_iff] using hqp⟩,rfl⟩
  have hqBall : f q ∈ Metric.ball (f (p:S)) r := by
    rw [Metric.mem_ball,Real.dist_eq,abs_lt]
    constructor <;> linarith [hqf.1,hqf.2]
  exact hBall hqBall hqD
omit [IsManifold boundaryModel ∞ S] [T2Space S] in
/-- Before completeness, the actual native real curve has the genuine
ordinary derivative only at points of its TRUE maximal interval. -/
theorem scalarFlow_hasDerivAt_of_mem (ε a δ x : ℝ) {t : ℝ}
    (ht : t ∈ maximalIntegralCurveInterval (realScalarField ε a δ) x) :
    HasDerivAt (fun s => scalarFlow ε a δ s x)
      (-2*ε*valueCutoff a δ (scalarFlow ε a δ t x)) t := by
  have hV1 := (realScalarField_contMDiff ε a δ).of_le (by norm_num : (1:ℕ∞ω) ≤ ∞)
  have hc := (isMIntegralCurveOn_maximalIntegralCurve hV1 t ht).hasMFDerivAt
    (isOpen_maximalIntegralCurveInterval.mem_nhds ht)
  have hd := hc.hasFDerivAt.hasDerivAt
  convert! hd using 1
  change -2*ε*valueCutoff a δ (scalarFlow ε a δ t x) =
    (NormedSpace.fromTangentSpace (𝕜 := ℝ) (scalarFlow ε a δ t x))
      ((1:ℝ) • realScalarField ε a δ (scalarFlow ε a δ t x))
  rw [one_smul]
  exact ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (scalarFlow ε a δ t x)).apply_symm_apply _).symm

omit [IsManifold boundaryModel ∞ S] [T2Space S] in
/-- Bounded derivative gives displacement on every ACTUAL signed segment
before completeness; this is not an assumption of compact whole image. -/
theorem scalarFlow_displacement_of_mem {ε : ℝ} (hε : 0 < ε) (a δ x : ℝ) {t : ℝ}
    (ht : t ∈ maximalIntegralCurveInterval (realScalarField ε a δ) x) :
    |scalarFlow ε a δ t x-x| ≤ 2*ε*|t| := by
  let D := maximalIntegralCurveInterval (realScalarField ε a δ) x
  let γ : ℝ → ℝ := fun s => scalarFlow ε a δ s x
  have hV1 := (realScalarField_contMDiff ε a δ).of_le (by norm_num : (1:ℕ∞ω) ≤ ∞)
  have h0 : (0:ℝ) ∈ D := zero_mem_maximalIntegralCurveInterval hV1.contMDiffAt
  have hDeriv : ∀ s ∈ D, HasDerivAt γ (-2*ε*valueCutoff a δ (γ s)) s :=
    fun s hs => scalarFlow_hasDerivAt_of_mem ε a δ x hs
  have hNorm : ∀ s ∈ D, ‖deriv γ s‖ ≤ 2*ε := by
    intro s hs
    rw [(hDeriv s hs).deriv]
    simpa only [realScalarField,ContinuousLinearEquiv.apply_symm_apply] using
      realScalarField_norm_bound hε a δ (γ s)
  have hConvex : Convex ℝ D := ordConnected_maximalIntegralCurveInterval.convex
  have hBound := hConvex.norm_image_sub_le_of_norm_deriv_le
    (fun s hs => (hDeriv s hs).differentiableAt) hNorm h0 ht
  have hStart : γ 0 = x := maximalIntegralCurve_zero h0
  simpa only [γ,hStart,sub_zero,Real.norm_eq_abs] using hBound
omit [IsManifold boundaryModel ∞ S] [T2Space S] in
/-- Bounded REAL-coordinate velocity confines the curve near each finite
endpoint to a DIFFERENT compact interval. Tau escape then proves the true
all-time domain; no compact full-image/completeness certificate is input. -/
theorem scalarFlow_complete {ε : ℝ} (hε : 0 < ε) (a δ : ℝ) :
    (∀ x : ℝ, maximalIntegralCurveInterval (realScalarField ε a δ) x = univ) ∧
    (∀ x : ℝ, IsMIntegralCurve (fun t => scalarFlow ε a δ t x) (realScalarField ε a δ)) ∧
    ContMDiff ((𝓘(ℝ)).prod (𝓘(ℝ))) (𝓘(ℝ)) ∞ (fun z : ℝ × ℝ => scalarFlow ε a δ z.2 z.1) ∧
    (∀ x : ℝ, scalarFlow ε a δ 0 x = x) ∧
    (∀ x t s : ℝ, scalarFlow ε a δ (t+s) x = scalarFlow ε a δ s (scalarFlow ε a δ t x)) := by
  let V := realScalarField ε a δ
  have hV := realScalarField_contMDiff ε a δ
  have hV1 := hV.of_le (by norm_num : (1:ℕ∞ω) ≤ ∞)
  have hComplete : ∀ x : ℝ, maximalIntegralCurveInterval V x = univ := by
    intro x
    let D := maximalIntegralCurveInterval V x
    have h0 : (0:ℝ) ∈ D := zero_mem_maximalIntegralCurveInterval hV1.contMDiffAt
    have hup : ¬BddAbove D := by
      intro hbd
      have hb := isLUB_csSup ⟨0,h0⟩ hbd
      obtain ⟨lo,hlo,hb0,hSub⟩ := exists_Ioo_subset_maximalIntegralCurveInterval_of_isLUB h0 hb
      let C := Icc (x-2*ε*(|sSup D|+1)) (x+2*ε*(|sSup D|+1))
      have hC : IsCompact C := isCompact_Icc
      have hDom : ∀ᶠ s in 𝓝[<] (sSup D), s ∈ D :=
        mem_of_superset (Ioo_mem_nhdsLT (hlo.trans hb0)) hSub
      have hNear : ∀ᶠ s in 𝓝[<] (sSup D), s ∈ Ioo (sSup D-1) (sSup D+1) :=
        Filter.Eventually.filter_mono nhdsWithin_le_nhds (Ioo_mem_nhds (by linarith) (by linarith))
      have hEscape := eventually_notMem_nhdsLT_maximalIntegralCurve hV1 h0 hb hC
      obtain ⟨s,⟨hsD,hsNear⟩,hsOut⟩ := ((hDom.and hNear).and hEscape).exists
      apply hsOut
      change scalarFlow ε a δ s x ∈ C
      have hsAbs : |s| ≤ |sSup D|+1 := by
        rw [abs_le]
        constructor <;> linarith [hsNear.1,hsNear.2,neg_abs_le (sSup D),le_abs_self (sSup D)]
      have hDisp : |scalarFlow ε a δ s x-x| ≤ 2*ε*(|sSup D|+1) :=
        (scalarFlow_displacement_of_mem hε a δ x hsD).trans
          (mul_le_mul_of_nonneg_left hsAbs (by linarith))
      exact ⟨by linarith [(abs_le.mp hDisp).1],by linarith [(abs_le.mp hDisp).2]⟩
    have hlow : ¬BddBelow D := by
      intro hbd
      have ha := isGLB_csInf ⟨0,h0⟩ hbd
      obtain ⟨hi,hhi,ha0,hSub⟩ := exists_Ioo_subset_maximalIntegralCurveInterval_of_isGLB h0 ha
      let C := Icc (x-2*ε*(|sInf D|+1)) (x+2*ε*(|sInf D|+1))
      have hC : IsCompact C := isCompact_Icc
      have hDom : ∀ᶠ s in 𝓝[>] (sInf D), s ∈ D :=
        mem_of_superset (Ioo_mem_nhdsGT (ha0.trans hhi)) hSub
      have hNear : ∀ᶠ s in 𝓝[>] (sInf D), s ∈ Ioo (sInf D-1) (sInf D+1) :=
        Filter.Eventually.filter_mono nhdsWithin_le_nhds (Ioo_mem_nhds (by linarith) (by linarith))
      have hEscape := eventually_notMem_nhdsGT_maximalIntegralCurve hV1 h0 ha hC
      obtain ⟨s,⟨hsD,hsNear⟩,hsOut⟩ := ((hDom.and hNear).and hEscape).exists
      apply hsOut
      change scalarFlow ε a δ s x ∈ C
      have hsAbs : |s| ≤ |sInf D|+1 := by
        rw [abs_le]
        constructor <;> linarith [hsNear.1,hsNear.2,neg_abs_le (sInf D),le_abs_self (sInf D)]
      have hDisp : |scalarFlow ε a δ s x-x| ≤ 2*ε*(|sInf D|+1) :=
        (scalarFlow_displacement_of_mem hε a δ x hsD).trans
          (mul_le_mul_of_nonneg_left hsAbs (by linarith))
      exact ⟨by linarith [(abs_le.mp hDisp).1],by linarith [(abs_le.mp hDisp).2]⟩
    exact maximalIntegralCurveInterval_eq_univ_of_not_bddAbove_not_bddBelow h0 hup hlow
  have hIntegral : ∀ x : ℝ, IsMIntegralCurve (fun t => scalarFlow ε a δ t x) V := by
    intro x
    change IsMIntegralCurve (maximalIntegralCurve V x) V
    rw [isMIntegralCurve_iff_isMIntegralCurveOn,←hComplete x]
    exact isMIntegralCurveOn_maximalIntegralCurve hV1
  have hDomain : TauCeti.maximalIntegralCurveFlowDomain V = univ := by
    ext z
    change (z.2 ∈ maximalIntegralCurveInterval V z.1) ↔ True
    simp only [hComplete z.1,mem_univ]
  have hSmooth : ContMDiff ((𝓘(ℝ)).prod (𝓘(ℝ))) (𝓘(ℝ)) ∞
      (fun z : ℝ × ℝ => scalarFlow ε a δ z.2 z.1) := by
    change ContMDiff ((𝓘(ℝ)).prod (𝓘(ℝ))) (𝓘(ℝ)) ∞
      (fun z : ℝ × ℝ => maximalIntegralCurve V z.1 z.2)
    rw [←contMDiffOn_univ,←hDomain]
    exact TauCeti.contMDiffOn_maximalIntegralCurve (v := V) (n := (⊤:ℕ∞)) (by simp) hV
  refine ⟨hComplete,hIntegral,hSmooth,?_,?_⟩
  · intro x
    exact maximalIntegralCurve_zero ((hComplete x).symm ▸ mem_univ 0)
  · intro x t s
    exact TauCeti.maximalIntegralCurve_add hV1
      ((hComplete x).symm ▸ mem_univ t) ((hComplete x).symm ▸ mem_univ (t+s))

omit [IsManifold boundaryModel ∞ S] [T2Space S] in
/-- The all-time displacement bound is derived only AFTER actual
completeness; it permits unbounded full trajectories. -/
theorem scalarFlow_displacement {ε : ℝ} (hε : 0 < ε) (a δ t x : ℝ) :
    |scalarFlow ε a δ t x-x| ≤ 2*ε*|t| :=
  scalarFlow_displacement_of_mem hε a δ x ((scalarFlow_complete hε a δ).1 x ▸ mem_univ t)
omit [IsManifold boundaryModel ∞ S] [T2Space S] in
/-- The actual scalar inverse is the SAME generated maximal flow at -t. -/
def scalarDiffeomorph {ε : ℝ} (hε : 0 < ε) (a δ t : ℝ) :
    Diffeomorph (𝓘(ℝ)) (𝓘(ℝ)) ℝ ℝ ∞ := by
  rcases scalarFlow_complete hε a δ with ⟨hDom,hCurve,hSmooth,hZero,hAdd⟩
  exact {
    toFun := scalarFlow ε a δ t
    invFun := scalarFlow ε a δ (-t)
    left_inv := fun x => by simpa only [add_neg_cancel,hZero] using (hAdd x t (-t)).symm
    right_inv := fun x => by simpa only [neg_add_cancel,hZero] using (hAdd x (-t) t).symm
    contMDiff_toFun := hSmooth.comp (contMDiff_id.prodMk contMDiff_const)
    contMDiff_invFun := hSmooth.comp (contMDiff_id.prodMk contMDiff_const) }

omit [IsManifold boundaryModel ∞ S] [T2Space S] in
theorem scalarDiffeomorph_apply {ε : ℝ} (hε : 0 < ε) (a δ t x : ℝ) :
    scalarDiffeomorph hε a δ t x = scalarFlow ε a δ t x := rfl

omit [IsManifold boundaryModel ∞ S] [T2Space S] in
theorem scalarDiffeomorph_symm_apply {ε : ℝ} (hε : 0 < ε) (a δ t x : ℝ) :
    (scalarDiffeomorph hε a δ t).symm x = scalarFlow ε a δ (-t) x := rfl

omit [IsManifold boundaryModel ∞ S] [T2Space S] in
/-- Global scalar order follows from the actual joint continuous flow,
SAME inverse/injectivity and an actual IVT hit, not a desired order field. -/
theorem scalarFlow_strictMono {ε : ℝ} (hε : 0 < ε) (a δ t : ℝ) :
    StrictMono (scalarFlow ε a δ t) := by
  rcases scalarFlow_complete hε a δ with ⟨hDom,hCurve,hSmooth,hZero,hAdd⟩
  intro x y hxy
  let G : ℝ → ℝ := fun s => scalarFlow ε a δ s y - scalarFlow ε a δ s x
  have hG : Continuous G :=
    (hSmooth.continuous.comp (continuous_const.prodMk continuous_id)).sub
      (hSmooth.continuous.comp (continuous_const.prodMk continuous_id))
  have hG0 : 0 < G 0 := by simpa only [G,hZero] using sub_pos.mpr hxy
  by_contra hnot
  have hGt : G t ≤ 0 := sub_nonpos.mpr (le_of_not_gt hnot)
  have hHit : (0:ℝ) ∈ uIcc (G 0) (G t) := mem_uIcc_of_ge hGt hG0.le
  obtain ⟨s,hs,hgs⟩ := intermediate_value_uIcc hG.continuousOn hHit
  have heq : scalarFlow ε a δ s y = scalarFlow ε a δ s x := sub_eq_zero.mp hgs
  exact (ne_of_gt hxy) ((scalarDiffeomorph hε a δ s).injective heq)

omit [IsManifold boundaryModel ∞ S] [T2Space S] in
/-- Only the original deeper threshold, not the entire lower level set,
is stationary under the SAME scalar flow for EVERY real time. -/
theorem scalarFlow_deep_fixed {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (a x : ℝ) (hx : x ≤ a-δ) (t : ℝ) : scalarFlow ε a δ t x = x := by
  have hVx : realScalarField ε a δ x = 0 := by
    simp only [realScalarField,valueCutoff_zero hδ hx,mul_zero,map_zero]
  have hConst : IsMIntegralCurve (fun _ : ℝ => x) (realScalarField ε a δ) := by
    intro s
    convert! hasMFDerivAt_const (I := 𝓘(ℝ)) (I' := 𝓘(ℝ)) x s using 1
    apply ContinuousLinearMap.ext
    intro v
    simp only [hVx,ContinuousLinearMap.smulRight_apply,smul_zero,zero_apply]
  have hV1 := (realScalarField_contMDiff ε a δ).of_le (by norm_num : (1:ℕ∞ω) ≤ ∞)
  have h := scalarFlow_complete hε a δ
  have heq : (fun s : ℝ => scalarFlow ε a δ s x) = (fun _ : ℝ => x) :=
    isMIntegralCurve_eq_of_contMDiff (fun _ => BoundarylessManifold.isInteriorPoint)
      hV1 (h.2.1 x) hConst (t₀ := 0) (h.2.2.2.1 x)
  exact congrFun heq t
omit [IsManifold boundaryModel ∞ S] [T2Space S] in
/-- The exact straight trace is proved on an ACTUAL open interval where
β=1 along the explicit curve, by SAME-field native uniqueness. -/
theorem scalarFlow_translate_on_open_interval {ε δ : ℝ} (hε : 0 < ε)
    (a x lo hi : ℝ) (h0 : (0:ℝ) ∈ Ioo lo hi)
    (hPlateau : ∀ s ∈ Ioo lo hi, valueCutoff a δ (x-2*ε*s) = 1) :
    EqOn (fun t => scalarFlow ε a δ t x) (fun t => x-2*ε*t) (Ioo lo hi) := by
  let γ : ℝ → ℝ := fun t => x-2*ε*t
  have hγ : IsMIntegralCurveOn γ (realScalarField ε a δ) (Ioo lo hi) := by
    intro s hs
    have hd : HasDerivAt γ (-2*ε) s := by
      convert! ((hasDerivAt_id s).const_mul (2*ε)).const_sub x using 1; ring
    have hm := hd.hasFDerivAt.hasMFDerivAt.hasMFDerivWithinAt (s := Ioo lo hi)
    convert! hm using 1
    apply ContinuousLinearMap.ext
    intro v
    simp only [realScalarField,γ,hPlateau s hs,mul_one,
      ContinuousLinearMap.smulRight_apply]
    rfl
  have hC := scalarFlow_complete hε a δ
  have hV1 := (realScalarField_contMDiff ε a δ).of_le (by norm_num : (1:ℕ∞ω) ≤ ∞)
  exact isMIntegralCurveOn_Ioo_eqOn_of_contMDiff_boundaryless h0 hV1
    ((hC.2.1 x).isMIntegralCurveOn (Ioo lo hi)) hγ (by simpa only [γ,mul_zero,sub_zero] using hC.2.2.2.1 x)

omit [IsManifold boundaryModel ∞ S] [T2Space S] in
/-- Generated upper collar has the exact affine trace for actual CLOSED
unit time only. All-real time retains the general increasing scalar flow. -/
theorem scalarFlow_upper_collar_unit_time {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (a x t : ℝ) (hx : a+2*ε-δ/8 < x) (ht : t ∈ Icc (0:ℝ) 1) :
    scalarFlow ε a δ t x = x-2*ε*t := by
  let ζ := δ/(8*ε)
  have hζ : 0 < ζ := by dsimp [ζ]; positivity
  have hPlateau : ∀ s ∈ Ioo (-ζ) (1+ζ), valueCutoff a δ (x-2*ε*s) = 1 := by
    intro s hs
    apply valueCutoff_one hδ
    have hζmul : 2*ε*ζ = δ/4 := by dsimp [ζ]; field_simp [ne_of_gt hε]; ring
    nlinarith [hs.2]
  have hEq := scalarFlow_translate_on_open_interval hε a x (-ζ) (1+ζ)
    ⟨by linarith,by linarith⟩ hPlateau
  exact hEq ⟨by linarith [ht.1],by linarith [ht.2]⟩

omit [IsManifold boundaryModel ∞ S] [T2Space S] in
/-- Actual moving upper boundary κ(t)=b-2εt stays in β=1 for [0,1]. -/
theorem scalarFlow_upper_boundary_unit_time {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (a t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    scalarFlow ε a δ t (a+2*ε) = a+2*ε-2*ε*t :=
  scalarFlow_upper_collar_unit_time hε hδ a (a+2*ε) t (by linarith) ht

variable [CompactSpace S]

/-- Actual finite parameter supports generate an original smooth spatial
cutoff, with a genuine OPEN plateau and support inside the requested open
set. No noncompact parameter-manifold Fintype assumption is introduced. -/
theorem exists_original_compact_cutoff (C U : Set S) (hC : IsCompact C)
    (hU : IsOpen U) (hCU : C ⊆ U) :
    ∃ (χ : Scalar (S := S)) (O : Set S), IsOpen O ∧ C ⊆ O ∧
      (∀ q ∈ O, χ q = 1) ∧ (∀ q, 0 ≤ χ q ∧ χ q ≤ 1) ∧
      IsCompact (tsupport (χ:S→ℝ)) ∧ tsupport (χ:S→ℝ) ⊆ U := by
  classical
  let Cparam : Set (ℝ × S) := ({0}:Set ℝ) ×ˢ C
  let Uparam : Set (ℝ × S) := univ ×ˢ U
  have hCp : IsCompact Cparam := isCompact_singleton.prod hC
  have hUp : IsOpen Uparam := isOpen_univ.prod hU
  have hCUp : Cparam ⊆ Uparam := by
    intro z hz
    exact ⟨mem_univ _,hCU hz.2⟩
  obtain ⟨n,b,hb⟩ := exists_finite_parameter_bump_covering Cparam hCp
    (fun _ => Uparam) (fun z hz => hUp.mem_nhds (hCUp hz))
  let w := b.toSmoothPartitionOfUnity
  let χ : S → ℝ := fun q => ∑ i : Fin n, w i (0,q)
  have hSlice : ContMDiff boundaryModel originalParamModel ∞ (fun q:S => ((0:ℝ),q)) :=
    contMDiff_const.prodMk contMDiff_id
  have hχ : ContMDiff boundaryModel (𝓘(ℝ)) ∞ χ := by
    simpa only [χ,finsum_eq_sum_of_fintype,Function.comp_def] using w.contMDiff_sum.comp hSlice
  let O := (fun q:S => ((0:ℝ),q)) ⁻¹'
    (⋃ i : Fin n, interior {z:ℝ×S | b i z = 1})
  have hO : IsOpen O := (isOpen_iUnion (fun _ => isOpen_interior)).preimage hSlice.continuous
  have hCO : C ⊆ O := by
    intro q hq
    exact finite_parameter_plateau_contains b ⟨mem_singleton 0,hq⟩
  have hOne : ∀ q ∈ O, χ q = 1 := fun q hq => finite_parameter_plateau_sum b (0,q) hq
  have hBound : ∀ q, 0 ≤ χ q ∧ χ q ≤ 1 := by
    intro q
    have hn : 0 ≤ χ q := by simpa only [χ,finsum_eq_sum_of_fintype] using w.sum_nonneg (0,q)
    have hl : χ q ≤ 1 := by simpa only [χ,finsum_eq_sum_of_fintype] using w.sum_le_one (0,q)
    exact ⟨hn,hl⟩
  let Kparam := ⋃ i : Fin n, tsupport (b i)
  have hKp : IsCompact Kparam := finite_parameter_support_isCompact b
  have hKUp : Kparam ⊆ Uparam := by
    intro z hz
    obtain ⟨i,hi⟩ := mem_iUnion.mp hz
    exact hb i hi
  have hSupp : support χ ⊆ (fun q:S => ((0:ℝ),q)) ⁻¹' Kparam := by
    intro q hq
    by_contra hnot
    apply hq
    apply Finset.sum_eq_zero
    intro i _
    have hi : (0,q) ∉ tsupport (b i) := fun hz => hnot (mem_iUnion.mpr ⟨i,hz⟩)
    exact b.toSmoothPartitionOfUnity_zero_of_zero (image_eq_zero_of_notMem_tsupport hi)
  have hTsupp : tsupport χ ⊆ (fun q:S => ((0:ℝ),q)) ⁻¹' Kparam :=
    closure_minimal hSupp (hKp.isClosed.preimage hSlice.continuous)
  refine ⟨⟨χ,hχ⟩,O,hO,hCO,hOne,hBound,(isClosed_tsupport χ).isCompact,?_⟩
  intro q hq
  exact (hKUp (hTsupp hq)).2

omit [T2Space S] [CompactSpace S] in
/-- Chart-image compactness always keeps the true target intersection. -/
theorem signed_chart_image_isCompact (f : Scalar (S := S)) (p : I (S := S))
    (idx : Fin 3) (ψ : OpenPartialHomeomorph (I (S := S)) Plane) (r : ℝ)
    (hCore : SignedChartCore f p idx ψ r) (C : Set Plane) (hC : IsCompact C)
    (hCT : C ⊆ ψ.target) : IsCompact (imageψ ψ C) := by
  rcases hCore with ⟨_,_,_,_,_,hLift,_,_,_⟩
  rw [imageψ,inter_eq_right.mpr hCT]
  exact hC.image_of_continuousOn (hLift.continuousOn.mono hCT)

omit [T2Space S] [CompactSpace S] in
/-- Actual original chart images of open sets are open via the ORIGINAL
interior open embedding; no transported topology is introduced. -/
theorem signed_chart_image_isOpen (ψ : OpenPartialHomeomorph (I (S := S)) Plane)
    (A : Set Plane) (hA : IsOpen A) : IsOpen (imageψ ψ A) := by
  have hNative : IsOpen (ψ.symm '' (ψ.target ∩ A)) :=
    ψ.symm.isOpen_image_of_subset_source (ψ.open_target.inter hA) inter_subset_left
  have hOld := (interior_inclusion_isOpenEmbedding (S := S)).isOpenMap _ hNative
  simpa only [imageψ,image_image,Function.comp_def] using hOld

omit [CompactSpace S] in
/-- A compact initial set and a genuine open SAME-flow neighborhood give
one finite uniform symmetric time, including BOTH closed endpoints. Empty
initial sets are handled by the same compact tube lemma. -/
theorem exists_uniform_compact_flow_tube
    (V : (q:I (S := S)) → TangentSpace ordinaryModel q)
    (hV : ContMDiff ordinaryModel ordinaryModel.tangent ∞
      (fun q => (⟨q,V q⟩ : TangentBundle ordinaryModel (I (S := S)))))
    (Ksupport C U : Set (I (S := S))) (hKsupport : IsCompact Ksupport)
    (hZero : ∀ q ∉ Ksupport, V q = 0) (hC : IsCompact C)
    (hU : IsOpen U) (hCU : C ⊆ U) :
    ∃ τ : ℝ, 0 < τ ∧
      (∀ q ∈ C, ∀ t ∈ Icc (-2*τ) (2*τ), SurfaceRegularLevelFlow.flow V (q,t) ∈ U) ∧
      IsCompact ((fun z : I (S := S) × ℝ => (SurfaceRegularLevelFlow.flow V z : S)) ''
        (C ×ˢ Icc (-τ) τ)) := by
  obtain ⟨_,_,hSmooth,h0,_⟩ := SurfaceRegularLevelFlow.compact_support_flow V hV
    Ksupport hKsupport hZero
  let N := (SurfaceRegularLevelFlow.flow V) ⁻¹' U
  have hN : IsOpen N := hU.preimage hSmooth.continuous
  have hCN : C ×ˢ ({0}:Set ℝ) ⊆ N := by
    rintro ⟨q,t⟩ ⟨hq,ht⟩
    have ht0 : t = 0 := mem_singleton_iff.mp ht
    change SurfaceRegularLevelFlow.flow V (q,t) ∈ U
    rw [ht0,h0]
    exact hCU hq
  obtain ⟨u,v,hu,hv,hCu,h0v,hTube⟩ := generalized_tube_lemma hC isCompact_singleton hN hCN
  have hz : (0:ℝ) ∈ v := h0v (mem_singleton 0)
  obtain ⟨R,hR,hRv⟩ := Metric.mem_nhds_iff.mp (hv.mem_nhds hz)
  let τ := R/4
  have hτ : 0 < τ := by dsimp [τ]; linarith
  have hStay : ∀ q ∈ C, ∀ t ∈ Icc (-2*τ) (2*τ), SurfaceRegularLevelFlow.flow V (q,t) ∈ U := by
    intro q hq t ht
    apply hTube ⟨hCu hq,hRv ?_⟩
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_lt]
    dsimp [τ] at ht
    constructor <;> linarith [ht.1,ht.2]
  refine ⟨τ,hτ,hStay,?_⟩
  exact (hC.prod isCompact_Icc).image
    (continuous_subtype_val.comp hSmooth.continuous)
/-- The original CLOSED exterior band, outside the larger OPEN chart ball. -/
def coarseExteriorBase (f : Scalar (S := S)) (p : I (S := S))
    (ψ : OpenPartialHomeomorph (I (S := S)) Plane) (r η : ℝ) : Set S :=
  f ⁻¹' Icc (f (p:S)-η) (f (p:S)+η) \ imageψ ψ (Metric.ball 0 (3*r))

/-- A larger original CLOSED regular band and smaller excluded open ball.
This set and its normalized field are generated BEFORE ε. -/
def coarseExteriorRegularSet (f : Scalar (S := S)) (p : I (S := S))
    (ψ : OpenPartialHomeomorph (I (S := S)) Plane) (r η : ℝ) : Set S :=
  f ⁻¹' Icc (f (p:S)-2*η) (f (p:S)+2*η) \ imageψ ψ (Metric.ball 0 (5*r/2))

/-- Explicit generated coarse data. This is an OUTPUT proposition; the raw
principal does not accept this field, flow, cutoff or matching as inputs. -/
def CoarseExteriorData (f : Scalar (S := S)) (p : I (S := S))
    (ψ : OpenPartialHomeomorph (I (S := S)) Plane) (r η : ℝ)
    (N K : Set (I (S := S))) (V : (q:I (S := S)) → TangentSpace ordinaryModel q)
    (τ : ℝ) (χ : Scalar (S := S)) (O : Set S) : Prop :=
  0 < η ∧ f (p:S)+2*η < 1 ∧
  (∀ q ∈ criticalLocus f, f q ∈ Icc (f (p:S)-2*η) (f (p:S)+2*η) → q = (p:S)) ∧
  IsOpen N ∧ IsCompact K ∧ (∀ q ∉ K, V q = 0) ∧
  ContMDiff ordinaryModel ordinaryModel.tangent ∞
    (fun q => (⟨q,V q⟩ : TangentBundle ordinaryModel (I (S := S)))) ∧
  (Subtype.val ⁻¹' coarseExteriorRegularSet f p ψ r η ⊆ N) ∧
  (∀ q ∈ N, mvfderiv ordinaryModel (fun q:I (S := S) => f (q:S)) q (V q) = 1) ∧
  0 < τ ∧
  (∀ q : I (S := S), (q:S) ∈ coarseExteriorBase f p ψ r η →
    ∀ t ∈ Icc (-2*τ) (2*τ), SurfaceRegularLevelFlow.flow V (q,t) ∈ N ∧
      (SurfaceRegularLevelFlow.flow V (q,t):S) ∉ imageψ ψ (Metric.closedBall 0 (2*r))) ∧
  IsOpen O ∧
  (∀ q : I (S := S), (q:S) ∈ coarseExteriorBase f p ψ r η →
    ∀ t ∈ Icc (-τ) τ, (SurfaceRegularLevelFlow.flow V (q,t):S) ∈ O) ∧
  (∀ q ∈ O, χ q = 1) ∧ (∀ q, 0 ≤ χ q ∧ χ q ≤ 1) ∧
  IsCompact (tsupport (χ:S→ℝ)) ∧
  tsupport (χ:S→ℝ) ⊆ (Subtype.val : I (S := S) → S) ''
    (N ∩ (Subtype.val ⁻¹' (imageψ ψ (Metric.closedBall 0 (2*r)))ᶜ))

/-- Raw finite critical values and the SAME selected chart generate the
actual df=+1 exterior field, compact support, complete symmetric tube and
original open cutoff plateau BEFORE any choice of ε. -/
theorem exists_actual_coarse_exterior (f : Scalar (S := S))
    (hBoundary : ∀ q:S, boundaryModel.IsBoundaryPoint q → f q = 1)
    (p : I (S := S)) (hpC : IsCritical f (p:S)) (hc : f (p:S) < 1)
    (hFinite : (criticalLocus f).Finite) (hValues : InjOn f (criticalLocus f))
    (idx : Fin 3) (ψ : OpenPartialHomeomorph (I (S := S)) Plane) (r : ℝ)
    (hCore : SignedChartCore f p idx ψ r) :
    ∃ (η : ℝ) (N K : Set (I (S := S)))
      (V : (q:I (S := S)) → TangentSpace ordinaryModel q)
      (τ : ℝ) (χ : Scalar (S := S)) (O : Set S),
      CoarseExteriorData f p ψ r η N K V τ χ O := by
  obtain ⟨η,hη,hηc,hGap⟩ := exists_coarse_critical_value_gap f p hpC hc hFinite hValues
  rcases hCore with ⟨hpψ,hp0,hUψ,hψ,hψInv,hψOld,hFormula,hr,hTarget⟩
  have hCore : SignedChartCore f p idx ψ r :=
    ⟨hpψ,hp0,hUψ,hψ,hψInv,hψOld,hFormula,hr,hTarget⟩
  have hOpen3 := signed_chart_image_isOpen ψ (Metric.ball 0 (3*r)) Metric.isOpen_ball
  have hOpenFive := signed_chart_image_isOpen ψ (Metric.ball 0 (5*r/2)) Metric.isOpen_ball
  have hKreg : IsCompact (coarseExteriorRegularSet f p ψ r η) :=
    ((isClosed_Icc.preimage f.contMDiff.continuous).inter hOpenFive.isClosed_compl).isCompact
  have hKbase : IsCompact (coarseExteriorBase f p ψ r η) :=
    ((isClosed_Icc.preimage f.contMDiff.continuous).inter hOpen3.isClosed_compl).isCompact
  have hpRemoved : (p:S) ∈ imageψ ψ (Metric.ball 0 (5*r/2)) := by
    refine ⟨0,⟨hTarget ?_,?_⟩,?_⟩
    · simp only [Metric.mem_closedBall,dist_self]
      linarith
    · simp only [Metric.mem_ball,dist_self]
      linarith
    · change (ψ.symm 0:S) = (p:S)
      rw [←hp0,ψ.left_inv hpψ]
  have hReg : ∀ q ∈ coarseExteriorRegularSet f p ψ r η, ¬IsCritical f q := by
    intro q hq hCrit
    have heq : q = (p:S) := hGap q hCrit hq.1
    exact hq.2 (heq.symm ▸ hpRemoved)
  have hInside : coarseExteriorRegularSet f p ψ r η ⊆ boundaryModel.interior S := by
    intro q hq
    change boundaryModel.IsInteriorPoint q
    rw [boundaryModel.isInteriorPoint_iff_not_isBoundaryPoint]
    intro hb
    have hB := hBoundary q hb
    linarith [hq.1.2]
  have hBaseReg : coarseExteriorBase f p ψ r η ⊆ coarseExteriorRegularSet f p ψ r η := by
    intro q hq
    refine ⟨⟨by linarith [hq.1.1],by linarith [hq.1.2]⟩,?_⟩
    intro hSmall
    apply hq.2
    apply image_mono (inter_subset_inter_right ψ.target ?_) hSmall
    intro z hz
    rw [Metric.mem_ball] at hz ⊢
    linarith
  have hBaseInside : coarseExteriorBase f p ψ r η ⊆ boundaryModel.interior S :=
    hBaseReg.trans hInside
  obtain ⟨N,K,V,hN,hRegN,hK,hVzero,hV,hNormalize⟩ :=
    SurfaceRegularLevelFlow.exists_compactly_supported_normalized_field f
      (coarseExteriorRegularSet f p ψ r η) hKreg hInside hReg
  have hClosedTwo : IsCompact (imageψ ψ (Metric.closedBall 0 (2*r))) := by
    apply signed_chart_image_isCompact f p idx ψ r hCore _ (isCompact_closedBall _ _) ?_
    intro z hz
    apply hTarget
    rw [Metric.mem_closedBall] at hz ⊢
    linarith
  let U := N ∩ (Subtype.val ⁻¹' (imageψ ψ (Metric.closedBall 0 (2*r)))ᶜ)
  have hU : IsOpen U := hN.inter (hClosedTwo.isClosed.isOpen_compl.preimage continuous_subtype_val)
  let C : Set (I (S := S)) := Subtype.val ⁻¹' coarseExteriorBase f p ψ r η
  have hRange : coarseExteriorBase f p ψ r η ⊆ range (Subtype.val : I (S := S) → S) := by
    intro q hq
    exact ⟨⟨q,hBaseInside hq⟩,rfl⟩
  have hC : IsCompact C :=
    (interior_inclusion_isOpenEmbedding (S := S)).isEmbedding.isInducing.isCompact_preimage' hKbase hRange
  have hCU : C ⊆ U := by
    intro q hq
    refine ⟨hRegN (hBaseReg hq),?_⟩
    intro hTwo
    apply hq.2
    apply image_mono (inter_subset_inter_right ψ.target ?_) hTwo
    intro z hz
    rw [Metric.mem_closedBall] at hz
    rw [Metric.mem_ball]
    linarith
  obtain ⟨τ,hτ,hTube,hTubeCompact⟩ := exists_uniform_compact_flow_tube V hV K C U
    hK hVzero hC hU hCU
  let Tube : Set S := (fun z:I (S := S) × ℝ => (SurfaceRegularLevelFlow.flow V z:S)) ''
    (C ×ˢ Icc (-τ) τ)
  let Uold : Set S := (Subtype.val : I (S := S) → S) '' U
  have hUold : IsOpen Uold := (interior_inclusion_isOpenEmbedding (S := S)).isOpenMap _ hU
  have hTubeU : Tube ⊆ Uold := by
    rintro q ⟨⟨x,t⟩,⟨hx,ht⟩,rfl⟩
    refine ⟨SurfaceRegularLevelFlow.flow V (x,t),hTube x hx t ?_,rfl⟩
    exact ⟨by linarith [ht.1],by linarith [ht.2]⟩
  obtain ⟨χ,O,hO,hTubeO,hχOne,hχBounds,hχCompact,hχSupp⟩ :=
    exists_original_compact_cutoff Tube Uold hTubeCompact hUold hTubeU
  refine ⟨η,N,K,V,τ,χ,O,hη,hηc,hGap,hN,hK,hVzero,hV,hRegN,hNormalize,hτ,?_,hO,?_,
    hχOne,hχBounds,hχCompact,hχSupp⟩
  · intro q hq t ht
    exact hTube q hq t ht
  · intro q hq t ht
    exact hTubeO ⟨(q,t),⟨hq,ht⟩,rfl⟩
/-- The actual original smooth scalar difference. The pinned SmoothMap
notation is a subtype with no subtraction instance, so this constructor
makes the pointwise difference and its ORIGINAL smoothness explicit. -/
def modifiedScalar (f M : Scalar (S := S)) : Scalar (S := S) :=
  ⟨fun q => f q-M q,f.contMDiff.sub M.contMDiff⟩

omit [IsManifold boundaryModel ∞ S] [T2Space S] [CompactSpace S] in
@[simp] theorem modifiedScalar_apply (f M : Scalar (S := S)) (q : S) :
    modifiedScalar f M q = f q-M q := rfl
omit [T2Space S] [CompactSpace S] in
/-- Lower and upper ORIGINAL endpoints and the actual modified endpoint
are regular consequences of the SAME SignedChart/Modification, not desired
regularity inputs to the raw surgery bridge. -/
theorem actual_endpoint_regular_data (f : Scalar (S := S))
    (hBoundary : ∀ q:S, boundaryModel.IsBoundaryPoint q → f q = 1)
    (p : I (S := S)) (idx : Fin 3)
    (ψ : OpenPartialHomeomorph (I (S := S)) Plane) (ε r : ℝ)
    (hSigned : SignedChart f p idx ψ ε r) (M : Scalar (S := S))
    (Φ : Time → OpenPartialHomeomorph (I (S := S)) (I (S := S)))
    (hMod : Modification f p idx ψ ε r M Φ) :
    f (p:S)-ε < 1 ∧ (∀ q:S, f q = f (p:S)-ε → ¬IsCritical f q) ∧
    f (p:S)+ε < 1 ∧ (∀ q:S, f q = f (p:S)+ε → ¬IsCritical f q) ∧
    (∀ q:S, boundaryModel.IsBoundaryPoint q → (modifiedScalar f M) q = 1) ∧
    (∀ q:S, (modifiedScalar f M) q = f (p:S)-ε → ¬IsCritical (modifiedScalar f M) q) := by
  obtain ⟨ha,hRA⟩ := signed_chart_lower_regular f p idx ψ ε r hSigned
  have hε := hSigned.2.1
  have hBelow := hSigned.2.2.2.1
  have hWindow := hSigned.2.2.2.2.1
  rcases hMod with ⟨hCompact,hSupp,hBounds,hEq,hOutside,hMB,hJoint,hMoving,hPhi,
    hCoords,hTimeZero,hForward,hOpen,hInverse⟩
  refine ⟨ha,hRA,by linarith,?_,?_,?_⟩
  · intro q hq hCrit
    have hIn : f q ∈ Icc (f (p:S)-4*ε) (f (p:S)+4*ε) := by
      constructor <;> linarith
    have hqp := hWindow q hCrit hIn
    rw [hqp] at hq
    linarith
  · intro q hq
    have hMq : M q = 0 := (hMB q hq).self_of_nhds
    change f q-M q = 1
    rw [hMq,hBoundary q hq,sub_zero]
  · intro q hq
    change f q-M q = f (p:S)-ε at hq
    have hLevel : f q-(unitTime 1 (by norm_num):ℝ)*M q =
        f (p:S)+ε-2*ε*(unitTime 1 (by norm_num):ℝ) := by
      change f q-1*M q = f (p:S)+ε-2*ε*1
      linarith
    change ¬IsCritical (fun x:S => f x-M x) q
    simpa only [unitTime,Subtype.coe_mk,one_mul] using
      hMoving (unitTime 1 (by norm_num)) q hLevel

omit [CompactSpace S] in
/-- Only AFTER the actual coarse η and uniform τ were generated, choose a
small ε on the SAME original ψ/r, and generate M/Φ/coverage/native cells.
This helper does not assert the still-unfinished global relative transport. -/
theorem exists_small_same_chart_modification_after_coarse (f : Scalar (S := S))
    (hBoundary : ∀ q:S, boundaryModel.IsBoundaryPoint q → f q = 1)
    (p : I (S := S)) (hp : IsNondegenerateInteriorCriticalPoint f p)
    (hc : f (p:S) < 1) (hFinite : (criticalLocus f).Finite)
    (hValues : InjOn f (criticalLocus f)) (idx : Fin 3)
    (ψ : OpenPartialHomeomorph (I (S := S)) Plane) (r : ℝ)
    (hCore : SignedChartCore f p idx ψ r) {η τ : ℝ} (hη : 0 < η) (hτ : 0 < τ)
    (εUpper : ℝ) (hUpper : 0 < εUpper) :
    ∃ (ε : ℝ) (M : Scalar (S := S))
      (Φ : Time → OpenPartialHomeomorph (I (S := S)) (I (S := S)))
      (ha : f (p:S)-ε < 1) (hRA : ∀ q:S, f q = f (p:S)-ε → ¬IsCritical f q)
      (_hb : f (p:S)+ε < 1) (_hRB : ∀ q:S, f q = f (p:S)+ε → ¬IsCritical f q)
      (_hBG : ∀ q:S, boundaryModel.IsBoundaryPoint q → (modifiedScalar f M) q = 1)
      (_hGA : ∀ q:S, (modifiedScalar f M) q = f (p:S)-ε → ¬IsCritical (modifiedScalar f M) q),
      ε < εUpper ∧ ε < η/4 ∧ ε < τ/4 ∧ SignedChart f p idx ψ ε r ∧
      Modification f p idx ψ ε r M Φ ∧ EndpointCoverage f p idx ψ ε M ∧
      EndpointMaps f hBoundary p idx ψ ε ha hRA ∧
      InnerBufferControl f p ε (ε/8) (1/128) M := by
  let E := min εUpper (min (η/4) (τ/4))
  have hE : 0 < E := by dsimp [E]; positivity
  obtain ⟨ε,hεE,hSigned⟩ := exists_signed_chart_scale f p hp hc hFinite hValues idx ψ r hCore E hE
  obtain ⟨M,Φ,hMod⟩ := exists_modification_on_signed_chart f p idx ψ ε r hSigned
  obtain ⟨ha,hRA,hb,hRB,hBG,hGA⟩ := actual_endpoint_regular_data f hBoundary p idx ψ ε r hSigned M Φ hMod
  have hεUpper : ε < εUpper := hεE.trans_le (min_le_left _ _)
  have hεMin : ε < min (η/4) (τ/4) := hεE.trans_le (min_le_right _ _)
  refine ⟨ε,M,Φ,ha,hRA,hb,hRB,hBG,hGA,hεUpper,
    hεMin.trans_le (min_le_left _ _),hεMin.trans_le (min_le_right _ _),hSigned,hMod,
    modification_endpoint_coverage f p idx ψ ε r hSigned M Φ hMod,
    signed_chart_endpoint_maps f hBoundary p idx ψ ε r hSigned ha hRA,?_⟩
  exact innerBufferControl_generated f p hSigned.2.1 M hMod.2.2.1
omit [IsManifold boundaryModel ∞ S] [T2Space S] [CompactSpace S] in
private theorem actual_pairPlane_zero (z : ℝ × ℝ) :
    SurfaceRegularLevelAtlas.pairPlaneEquiv z 0 = z.1 := by
  have h := SurfaceRegularLevelAtlas.pairPlaneEquiv.symm_apply_apply z
  change (SurfaceRegularLevelAtlas.pairPlaneEquiv z 0,
    SurfaceRegularLevelAtlas.pairPlaneEquiv z 1) = z at h
  exact congrArg Prod.fst h

omit [IsManifold boundaryModel ∞ S] [T2Space S] [CompactSpace S] in
private theorem actual_pairPlane_one (z : ℝ × ℝ) :
    SurfaceRegularLevelAtlas.pairPlaneEquiv z 1 = z.2 := by
  have h := SurfaceRegularLevelAtlas.pairPlaneEquiv.symm_apply_apply z
  change (SurfaceRegularLevelAtlas.pairPlaneEquiv z 0,
    SurfaceRegularLevelAtlas.pairPlaneEquiv z 1) = z at h
  exact congrArg Prod.snd h

omit [IsManifold boundaryModel ∞ S] [T2Space S] [CompactSpace S] in
/-- The actual Plane norm, never an unrelated product Euclidean norm. -/
theorem actual_plane_norm_sq (z : Plane) : ‖z‖^2 = z 0^2 + z 1^2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp only [Fin.sum_univ_two]

omit [IsManifold boundaryModel ∞ S] [T2Space S] [CompactSpace S] in
/-- The whole actual warped rectangle gives the saddle lower inequality.
A larger Cartesian bounding rectangle would not imply this guard. -/
theorem actual_raw_rectangle_coordinate_bounds {ε : ℝ} (hε : 0 < ε) (z : Rect) :
    (rawCoord ε z) 0^2 ≤ ε+(rawCoord ε z) 1^2 ∧
    (rawCoord ε z) 1^2 ≤ ε ∧ (rawCoord ε z) 0^2 ≤ 2*ε := by
  have hx : (z.1:ℝ)^2 ≤ 1 := by
    nlinarith [z.1.property.1,z.1.property.2,
      mul_nonneg (show 0 ≤ 1-(z.1:ℝ) by linarith [z.1.property.2])
        (show 0 ≤ 1+(z.1:ℝ) by linarith [z.1.property.1])]
  have hy : (z.2:ℝ)^2 ≤ 1 := by
    nlinarith [z.2.property.1,z.2.property.2,
      mul_nonneg (show 0 ≤ 1-(z.2:ℝ) by linarith [z.2.property.2])
        (show 0 ≤ 1+(z.2:ℝ) by linarith [z.2.property.1])]
  have hprod := mul_le_mul_of_nonneg_right hx (show 0 ≤ ε+ε*(z.2:ℝ)^2 by positivity)
  simp only [rawCoord,actual_pairPlane_zero,actual_pairPlane_one,mul_pow,
    Real.sq_sqrt (show 0 ≤ ε+ε*(z.2:ℝ)^2 by positivity),Real.sq_sqrt hε.le]
  constructor
  · nlinarith
  · constructor <;> nlinarith

omit [IsManifold boundaryModel ∞ S] [T2Space S] [CompactSpace S] in
/-- BOTH raw rectangle and complete closed rounded seams have the SAME
endpoint inequalities needed by the whole saddle trace. -/
theorem actual_saddle_endpoint_coordinate_bounds {ε : ℝ} (hε : 0 < ε)
    {y : Plane} (hy : y ∈ endpointCellCoordinates 1 ε) :
    y 0^2 ≤ 9*ε/4 ∧ y 0^2-ε ≤ y 1^2 ∧ y 1^2 ≤ B ε (y 0) := by
  simp only [endpointCellCoordinates,Fin.val_one,one_ne_zero,ite_false,ite_true] at hy
  rcases hy with hy|hy
  · obtain ⟨z,rfl⟩ := hy
    have h := actual_raw_rectangle_coordinate_bounds hε z
    refine ⟨by linarith [h.2.2],by linarith [h.1],?_⟩
    exact h.2.1.trans (B_bounds ε hε _).1
  · exact ⟨hy.2.1,(le_max_left _ _).trans hy.2.2.1,hy.2.2.2⟩

omit [IsManifold boundaryModel ∞ S] [T2Space S] [CompactSpace S] in
/-- True signed-model saddle heights decrease only on ACTUAL unit time. -/
theorem actual_Bt_unit_bounds {ε : ℝ} (hε : 0 < ε) (u t : ℝ)
    (ht : t ∈ Icc (0:ℝ) 1) : B ε u ≤ Bt ε t u ∧ Bt ε t u ≤ u^2+ε := by
  have hb := B_bounds ε hε u
  have hleft := mul_nonneg (show 0 ≤ 1-t by linarith [ht.2])
    (show 0 ≤ u^2+ε-B ε u by linarith [hb.2.2])
  have hright := mul_nonneg ht.1 (show 0 ≤ u^2+ε-B ε u by linarith [hb.2.2])
  dsimp only [Bt]
  constructor <;> nlinarith

omit [IsManifold boundaryModel ∞ S] [T2Space S] [CompactSpace S] in
/-- Exact whole saddle trace coordinates use the SAME frozen L/Linv.
The target point y is arbitrary, not only a seam point. -/
theorem actual_saddle_trace_coordinate_formula {ε : ℝ} (hε : 0 < ε)
    (y : Plane) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    (L 1 ε (unitTime t ht) (Linv 1 ε (unitTime 1 (by norm_num)) y)) 0 = y 0 ∧
    (L 1 ε (unitTime t ht) (Linv 1 ε (unitTime 1 (by norm_num)) y)) 1^2 =
      y 1^2 * Bt ε t (y 0) / B ε (y 0) := by
  have hX : 0 < y 0^2+ε := by positivity
  have hB : 0 < B ε (y 0) := hε.trans_le (B_bounds ε hε _).1
  have hBt : 0 < Bt ε t (y 0) := hB.trans_le (actual_Bt_unit_bounds hε (y 0) t ht).1
  have hBt1 : Bt ε (1:ℝ) (y 0) = B ε (y 0) := by simp [Bt]
  simp only [L,Linv,Fin.val_one,one_ne_zero,ite_false,ite_true,
    actual_pairPlane_zero,actual_pairPlane_one,unitTime,Subtype.coe_mk,hBt1]
  refine ⟨True.intro,?_⟩
  rw [mul_pow,mul_pow,Real.sq_sqrt (div_nonneg hX.le hB.le),
    Real.sq_sqrt (div_nonneg hBt.le hX.le)]
  field_simp [ne_of_gt hX,ne_of_gt hB]

omit [IsManifold boundaryModel ∞ S] [T2Space S] [CompactSpace S] in
/-- Complete saddle cells AND closed rounded seams stay inside the original
quarter-radius patch, χ=1 and a≤f≤b over actual CLOSED unit time. The
13ε/4 and 11ε/2 constants are never extended to the wide Time buffer. -/
theorem actual_saddle_complete_model_trace {ε r : ℝ} (hε : 0 < ε)
    (hr : 0 < r) (hSmall : 128*ε < r^2) {y : Plane}
    (hy : y ∈ endpointCellCoordinates 1 ε) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    let z := L 1 ε (unitTime t ht) (Linv 1 ε (unitTime 1 (by norm_num)) y)
    z 1^2 ≤ 13*ε/4 ∧ ‖z‖^2 ≤ 11*ε/2 ∧ ‖z‖ < r/4 ∧
      χ (z 1^2/(9*ε)) = 1 ∧ -ε ≤ Q 1 z ∧ Q 1 z ≤ ε := by
  let z := L 1 ε (unitTime t ht) (Linv 1 ε (unitTime 1 (by norm_num)) y)
  obtain ⟨hu,hLower,hUpper⟩ := actual_saddle_endpoint_coordinate_bounds hε hy
  obtain ⟨hz0,hz1⟩ := actual_saddle_trace_coordinate_formula hε y t ht
  have hB : 0 < B ε (y 0) := hε.trans_le (B_bounds ε hε _).1
  have hBt := actual_Bt_unit_bounds hε (y 0) t ht
  have hvLow : y 1^2 ≤ z 1^2 := by
    rw [hz1]
    apply (le_div_iff₀ hB).mpr
    exact mul_le_mul_of_nonneg_left hBt.1 (sq_nonneg _)
  have hvHigh : z 1^2 ≤ y 0^2+ε := by
    rw [hz1]
    apply (div_le_iff₀ hB).mpr
    have hprod := mul_le_mul hUpper hBt.2 (hB.le.trans hBt.1) hB.le
    simpa only [mul_comm] using hprod
  have hV : z 1^2 ≤ 13*ε/4 := by linarith
  have hNorm : ‖z‖^2 ≤ 11*ε/2 := by
    rw [actual_plane_norm_sq,hz0]
    linarith
  have hRadius : ‖z‖ < r/4 := by nlinarith [norm_nonneg z]
  have hCut : χ (z 1^2/(9*ε)) = 1 := χ_one ((div_le_iff₀ (by positivity)).mpr (by linarith))
  refine ⟨hV,hNorm,hRadius,hCut,?_,?_⟩
  · simp only [Q,Fin.val_one,one_ne_zero,ite_false,ite_true,hz0]
    linarith
  · simp only [Q,Fin.val_one,one_ne_zero,ite_false,ite_true,hz0]
    linarith
omit [IsManifold boundaryModel ∞ S] [T2Space S] [CompactSpace S] in
private theorem actual_closedBall_norm_sq {y : Plane} {d : ℝ} (hd : 0 ≤ d)
    (hy : y ∈ Metric.closedBall 0 (Real.sqrt d)) : ‖y‖^2 ≤ d := by
  have hyN : ‖y‖ ≤ Real.sqrt d := by simpa only [Metric.mem_closedBall,dist_zero_right] using hy
  nlinarith [Real.sq_sqrt hd,Real.sqrt_nonneg d,norm_nonneg y]

omit [IsManifold boundaryModel ∞ S] [T2Space S] [CompactSpace S] in
private theorem actual_birth_L_norm_sq (ε : ℝ) (z : Plane) (t : Time) :
    ‖L 0 ε t z‖^2 = (1+(t:ℝ))*‖z‖^2 := by
  have ht := time_bounds t
  simp only [L,Fin.val_zero,ite_true,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,
    Real.sq_sqrt (show 0 ≤ 1+(t:ℝ) by linarith)]

omit [IsManifold boundaryModel ∞ S] [T2Space S] [CompactSpace S] in
/-- Birth initial preimages satisfy norm²≤ε; the complete CLOSED unit-time
trace satisfies norm²≤2ε. The initial and moving f-ranges are distinct. -/
theorem actual_birth_complete_model_trace {ε r : ℝ} (hε : 0 < ε)
    (hr : 0 < r) (hSmall : 128*ε < r^2) {y : Plane}
    (hy : y ∈ endpointCellCoordinates 0 ε) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    let z0 := Linv 0 ε (unitTime 1 (by norm_num)) y
    let zt := L 0 ε (unitTime t ht) z0
    ‖z0‖^2 ≤ ε ∧ 0 ≤ Q 0 z0 ∧ Q 0 z0 ≤ ε ∧
      ‖zt‖^2 ≤ 2*ε ∧ ‖zt‖ < r/4 ∧ 0 ≤ Q 0 zt ∧ Q 0 zt ≤ 2*ε := by
  let z0 := Linv 0 ε (unitTime 1 (by norm_num)) y
  let zt := L 0 ε (unitTime t ht) z0
  have hyN : ‖y‖^2 ≤ 2*ε := actual_closedBall_norm_sq (by positivity) (by simpa [endpointCellCoordinates] using hy)
  have hInv := (model_match_contract 0 ε hε).2.2.1 (unitTime 1 (by norm_num))
  have hRight : L 0 ε (unitTime 1 (by norm_num)) z0 = y := hInv.2 y
  have hN1 := actual_birth_L_norm_sq ε z0 (unitTime 1 (by norm_num))
  rw [hRight] at hN1
  have hz0 : ‖z0‖^2 ≤ ε := by
    simp only [unitTime,Subtype.coe_mk] at hN1
    linarith
  have hNt := actual_birth_L_norm_sq ε z0 (unitTime t ht)
  have hzt : ‖zt‖^2 ≤ 2*ε := by
    change ‖zt‖^2 = (1+t)*‖z0‖^2 at hNt
    have hmul := mul_le_mul_of_nonneg_left hz0 (show 0 ≤ 1+t by linarith [ht.1])
    nlinarith [ht.2]
  have hQ0 : Q 0 z0 = ‖z0‖^2 := by rw [actual_plane_norm_sq]; simp [Q]
  have hQt : Q 0 zt = ‖zt‖^2 := by rw [actual_plane_norm_sq]; simp [Q]
  refine ⟨hz0,by rw [hQ0]; positivity,by change Q 0 z0 ≤ ε; rw [hQ0]; exact hz0,
    hzt,by nlinarith [norm_nonneg zt],by rw [hQt]; positivity,by change Q 0 zt ≤ 2*ε; rw [hQt]; exact hzt⟩

omit [IsManifold boundaryModel ∞ S] [T2Space S] [CompactSpace S] in
/-- Cap trajectories are the actual identity on their WHOLE closed disk;
its original f-range is a≤f≤c. -/
theorem actual_cap_complete_model_trace {ε r : ℝ} (hε : 0 < ε)
    (hr : 0 < r) (hSmall : 128*ε < r^2) {y : Plane}
    (hy : y ∈ endpointCellCoordinates 2 ε) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    Linv 2 ε (unitTime 1 (by norm_num)) y = y ∧
    L 2 ε (unitTime t ht) y = y ∧ ‖y‖^2 ≤ ε ∧ ‖y‖ < r/4 ∧ -ε ≤ Q 2 y ∧ Q 2 y ≤ 0 := by
  have hyN : ‖y‖^2 ≤ ε := actual_closedBall_norm_sq hε.le (by simpa [endpointCellCoordinates] using hy)
  have hQ : Q 2 y = -‖y‖^2 := by rw [actual_plane_norm_sq]; simp [Q]; ring
  refine ⟨by simp [Linv],by simp [L],hyN,by nlinarith [norm_nonneg y],?_,?_⟩
  · rw [hQ]; linarith
  · rw [hQ]; exact neg_nonpos.mpr (sq_nonneg _)

omit [IsManifold boundaryModel ∞ S] [T2Space S] [CompactSpace S] in
/-- The literal raw-coordinate map is continuous on the unchanged closed
rectangle topology. This proof does not consume a private frozen helper. -/
theorem actual_rawCoord_continuous (ε : ℝ) : Continuous (rawCoord ε) := by
  have hx : Continuous (fun z:Rect => (z.1:ℝ)) := continuous_subtype_val.comp continuous_fst
  have hy : Continuous (fun z:Rect => (z.2:ℝ)) := continuous_subtype_val.comp continuous_snd
  exact SurfaceRegularLevelAtlas.pairPlaneEquiv.continuous.comp
    ((hx.mul (Real.continuous_sqrt.comp (continuous_const.add (continuous_const.mul (hy.pow 2))))).prodMk
      (continuous_const.mul hy))

omit [IsManifold boundaryModel ∞ S] [T2Space S] [CompactSpace S] in
/-- Complete CLOSED seam strips are genuinely compact in actual Plane. -/
theorem actual_closedRoundedStrips_isCompact {ε : ℝ} (hε : 0 < ε) :
    IsCompact (closedRoundedStrips ε) := by
  have hu : Continuous (fun z:Plane => z 0^2) :=
    (SurfaceRegularLevelAtlas.coordinateCovector 0).continuous.pow 2
  have hv : Continuous (fun z:Plane => z 1^2) :=
    (SurfaceRegularLevelAtlas.coordinateCovector 1).continuous.pow 2
  have hB : Continuous (fun z:Plane => B ε (z 0)) :=
    (smoothMax_contract (ε/4) (by positivity)).1.continuous.comp
      ((hu.sub continuous_const).prodMk continuous_const)
  have hClosed : IsClosed (closedRoundedStrips ε) :=
    (isClosed_le continuous_const hu).inter ((isClosed_le hu continuous_const).inter
      ((isClosed_le ((hu.sub continuous_const).max continuous_const) hv).inter (isClosed_le hv hB)))
  have hBound : closedRoundedStrips ε ⊆ Metric.closedBall 0 (Real.sqrt (11*ε/2)) := by
    intro y hy
    have hBN := (B_bounds ε hε (y 0)).2.2
    have hNorm : ‖y‖^2 ≤ 11*ε/2 := by rw [actual_plane_norm_sq]; linarith [hy.2.1,hy.2.2.2]
    have hRoot := Real.sq_sqrt (show 0 ≤ 11*ε/2 by positivity)
    have hRadius : ‖y‖ ≤ Real.sqrt (11*ε/2) := by
      nlinarith [Real.sqrt_nonneg (11*ε/2),norm_nonneg y]
    simpa only [Metric.mem_closedBall,dist_zero_right] using hRadius
  exact (isCompact_closedBall 0 (Real.sqrt (11*ε/2))).of_isClosed_subset hClosed hBound

omit [IsManifold boundaryModel ∞ S] [T2Space S] [CompactSpace S] in
/-- Complete endpoint cell coordinates include BOTH the raw rectangle and
closed rounded strips and are genuinely compact for all three indices. -/
theorem actual_endpointCellCoordinates_isCompact {ε : ℝ} (hε : 0 < ε) (idx : Fin 3) :
    IsCompact (endpointCellCoordinates idx ε) := by
  fin_cases idx
  · simpa only [endpointCellCoordinates,Fin.val_zero,ite_true] using isCompact_closedBall (0:Plane) (Real.sqrt (2*ε))
  · have hRaw : IsCompact (range (rawCoord ε)) := by
      simpa only [image_univ] using (isCompact_univ : IsCompact (univ:Set Rect)).image (actual_rawCoord_continuous ε)
    simpa only [endpointCellCoordinates,Fin.val_one,one_ne_zero,ite_false,ite_true] using
      hRaw.union (actual_closedRoundedStrips_isCompact hε)
  · simpa [endpointCellCoordinates] using isCompact_closedBall (0:Plane) (Real.sqrt ε)
omit [CompactSpace S] in
/-- The SAME generated coarse exterior tube proves the ORIGINAL value
identity on BOTH signed closed flow times. The entire intervening curve is
in the ACTUAL normalization neighborhood by the generated tube, so an exit
from an arbitrary open set is never replaced by an f-level exit. -/
theorem coarseExterior_flow_original_value (f : Scalar (S := S))
    (p : I (S := S)) (ψ : OpenPartialHomeomorph (I (S := S)) Plane) (r η : ℝ)
    (N K : Set (I (S := S))) (V : (q:I (S := S)) → TangentSpace ordinaryModel q)
    (τ : ℝ) (χe : Scalar (S := S)) (O : Set S)
    (hCoarse : CoarseExteriorData f p ψ r η N K V τ χe O)
    (q : I (S := S)) (hq : (q:S) ∈ coarseExteriorBase f p ψ r η)
    (t : ℝ) (ht : t ∈ Icc (-2*τ) (2*τ)) :
    f (SurfaceRegularLevelFlow.flow V (q,t):S) = f (q:S)+t := by
  rcases hCoarse with ⟨hη,hBelow,hGap,hN,hK,hZero,hV,hCover,hNorm,hτ,hTube,
    hO,hTubeO,hOne,hBounds,hSuppCompact,hSupp⟩
  obtain ⟨hDom,hCurve,hSmooth,h0,hAdd⟩ := SurfaceRegularLevelFlow.compact_support_flow V hV K hK hZero
  let F : ℝ → ℝ := fun s => f (SurfaceRegularLevelFlow.flow V (q,s):S)
  have hI : ContMDiff ordinaryModel (𝓘(ℝ)) ∞ (fun x:I (S := S) => f (x:S)) :=
    contMDiff_restrict_interior f.contMDiff
  have hDeriv : ∀ s ∈ uIcc (0:ℝ) t, HasDerivAt F 1 s := by
    intro s hs
    have hsTube : s ∈ Icc (-2*τ) (2*τ) :=
      uIcc_subset_Icc ⟨by linarith,by linarith⟩ ht hs
    have hNormalize := hNorm (SurfaceRegularLevelFlow.flow V (q,s)) (hTube q hq s hsTube).1
    have hd := (hI.contMDiffAt (x := SurfaceRegularLevelFlow.flow V (q,s))).mdifferentiableAt
      (by norm_num : (∞:ℕ∞ω) ≠ 0)
    have hm := hd.hasMFDerivAt.comp s (hCurve q s)
    have hReal := hm.hasFDerivAt.hasDerivAt
    have hActual : HasDerivAt F
        (mvfderiv ordinaryModel (fun x:I (S := S) => f (x:S))
          (SurfaceRegularLevelFlow.flow V (q,s)) (V (SurfaceRegularLevelFlow.flow V (q,s)))) s := by
      convert! hReal using 1
      change (mfderiv ordinaryModel (𝓘(ℝ)) (fun x:I (S := S) => f (x:S))
        (SurfaceRegularLevelFlow.flow V (q,s))) (V (SurfaceRegularLevelFlow.flow V (q,s))) =
        (mfderiv ordinaryModel (𝓘(ℝ)) (fun x:I (S := S) => f (x:S))
        (SurfaceRegularLevelFlow.flow V (q,s))) ((1:ℝ) • V (SurfaceRegularLevelFlow.flow V (q,s)))
      rw [one_smul]
    rw [hNormalize] at hActual
    exact hActual
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hDeriv
    intervalIntegrable_const
  have hF0 : F 0 = f (q:S) := by dsimp [F]; rw [h0]
  have hIntegral : (∫ _ in (0:ℝ)..t, (1:ℝ)) = t := by simp
  rw [hIntegral,hF0] at hFTC
  dsimp [F] at hFTC
  linarith

omit [CompactSpace S] in
/-- In particular every lowering displacement from the smaller original
band stays strictly inside the larger coarse band. This closes the actual
signed scalar-band first-exit guard after genuine source/tube retention. -/
theorem coarseExterior_flow_stays_strict_coarse_band (f : Scalar (S := S))
    (p : I (S := S)) (ψ : OpenPartialHomeomorph (I (S := S)) Plane) (r η : ℝ)
    (N K : Set (I (S := S))) (V : (q:I (S := S)) → TangentSpace ordinaryModel q)
    (τ : ℝ) (χe : Scalar (S := S)) (O : Set S)
    (hCoarse : CoarseExteriorData f p ψ r η N K V τ χe O)
    (q : I (S := S)) (hq : (q:S) ∈ coarseExteriorBase f p ψ r η)
    (t : ℝ) (ht : t ∈ Icc (-2*τ) (2*τ)) (htBand : |t| < η) :
    f (SurfaceRegularLevelFlow.flow V (q,t):S) ∈ Ioo (f (p:S)-2*η) (f (p:S)+2*η) := by
  rw [coarseExterior_flow_original_value f p ψ r η N K V τ χe O hCoarse q hq t ht]
  have hAbs := abs_lt.mp htBand
  exact ⟨by linarith [hq.1.1],by linarith [hq.1.2]⟩
/-- A genuine finite parameter covering generates compactly supported joint
original smooth cutoff with an actual OPEN plateau around a compact trace.
The ambient ℝ×S is noncompact; no b.fintype is used. -/
theorem exists_original_parameter_compact_cutoff
    (C U : Set (ℝ × S)) (hC : IsCompact C) (hU : IsOpen U) (hCU : C ⊆ U) :
    ∃ (α : ParamScalar (S := S)) (O : Set (ℝ × S)),
      IsOpen O ∧ C ⊆ O ∧ (∀ z ∈ O, α z = 1) ∧
      (∀ z, 0 ≤ α z ∧ α z ≤ 1) ∧
      IsCompact (tsupport (α:ℝ×S→ℝ)) ∧ tsupport (α:ℝ×S→ℝ) ⊆ U := by
  classical
  obtain ⟨n,b,hb⟩ := exists_finite_parameter_bump_covering C hC (fun _ => U)
    (fun z hz => hU.mem_nhds (hCU hz))
  let w := b.toSmoothPartitionOfUnity
  let α : ℝ × S → ℝ := fun z => ∑ i : Fin n, w i z
  have hα : ContMDiff originalParamModel (𝓘(ℝ)) ∞ α := by
    simpa only [α,finsum_eq_sum_of_fintype] using w.contMDiff_sum
  let O := ⋃ i : Fin n, interior {z:ℝ×S | b i z = 1}
  have hO : IsOpen O := isOpen_iUnion (fun _ => isOpen_interior)
  have hCO : C ⊆ O := finite_parameter_plateau_contains b
  have hOne : ∀ z ∈ O, α z = 1 := fun z hz => finite_parameter_plateau_sum b z hz
  have hBound : ∀ z, 0 ≤ α z ∧ α z ≤ 1 := by
    intro z
    have hn : 0 ≤ α z := by simpa only [α,finsum_eq_sum_of_fintype] using w.sum_nonneg z
    have hl : α z ≤ 1 := by simpa only [α,finsum_eq_sum_of_fintype] using w.sum_le_one z
    exact ⟨hn,hl⟩
  let K := ⋃ i : Fin n, tsupport (b i)
  have hK : IsCompact K := finite_parameter_support_isCompact b
  have hKU : K ⊆ U := by
    intro z hz
    obtain ⟨i,hi⟩ := mem_iUnion.mp hz
    exact hb i hi
  have hSupp : support α ⊆ K := by
    intro z hz
    by_contra hzK
    apply hz
    apply Finset.sum_eq_zero
    intro i _
    have hi : z ∉ tsupport (b i) := fun hzi => hzK (mem_iUnion.mpr ⟨i,hzi⟩)
    exact b.toSmoothPartitionOfUnity_zero_of_zero (image_eq_zero_of_notMem_tsupport hi)
  have hTsupp : tsupport α ⊆ K := closure_minimal hSupp hK.isClosed
  exact ⟨⟨α,hα⟩,O,hO,hCO,hOne,hBound,
    hK.of_isClosed_subset (isClosed_tsupport α) hTsupp,hTsupp.trans hKU⟩

omit [T2Space S] [CompactSpace S] in
/-- A local coefficient is multiplied by its ACTUAL smooth weight BEFORE
extension across the source boundary. Only points of tsupport weight need
the true local joint∞ coefficient; junk values have a genuine zero germ. -/
theorem weighted_native_coefficient_contMDiff
    (α A : ℝ × I (S := S) → ℝ)
    (hα : ContMDiff augModel (𝓘(ℝ)) ∞ α)
    (U : Set (ℝ × I (S := S))) (hU : IsOpen U)
    (hSupp : tsupport α ⊆ U) (hA : ContMDiffOn augModel (𝓘(ℝ)) ∞ A U) :
    ContMDiff augModel (𝓘(ℝ)) ∞ (fun z => α z*A z) := by
  intro z
  by_cases hz : z ∈ tsupport α
  · exact (hα z).mul (hA.contMDiffAt (hU.mem_nhds (hSupp hz)))
  · have hZero : (fun z => α z*A z) =ᶠ[𝓝 z] (fun _ => (0:ℝ)) := by
      filter_upwards [(isClosed_tsupport α).isOpen_compl.mem_nhds hz] with x hx
      rw [image_eq_zero_of_notMem_tsupport hx,zero_mul]
    exact (contMDiffAt_const : ContMDiffAt augModel (𝓘(ℝ)) ∞ (fun _ => (0:ℝ)) z).congr_of_eventuallyEq hZero
/-- Actual ORIGINAL globally joint moving family; both f and M retain their
native original smooth structures. This is generated from the scalar maps. -/
def criticalMovingFamily (f M : Scalar (S := S)) : ParamScalar (S := S) :=
  ⟨fun z => f z.2-z.1*M z.2,
    (f.contMDiff.comp contMDiff_snd).sub
      (contMDiff_fst.mul (M.contMDiff.comp contMDiff_snd))⟩

def criticalMovingLevel (c ε : ℝ) : C^∞⟮𝓘(ℝ),ℝ;𝓘(ℝ),ℝ⟯ :=
  ⟨fun t => c+ε-2*ε*t,contMDiff_const.sub (contMDiff_const.mul contMDiff_id)⟩

def criticalLevelError (f : Scalar (S := S)) (p : I (S := S))
    (ε : ℝ) (M : Scalar (S := S)) : ParamScalar (S := S) :=
  levelErrorSmoothMap (criticalMovingFamily f M) (criticalMovingLevel (f (p:S)) ε)

omit [IsManifold boundaryModel ∞ S] [T2Space S] [CompactSpace S] in
@[simp] theorem criticalLevelError_apply (f : Scalar (S := S)) (p : I (S := S))
    (ε : ℝ) (M : Scalar (S := S)) (z : ℝ × S) :
    criticalLevelError f p ε M z = f z.2-z.1*M z.2-(f (p:S)+ε-2*ε*z.1) := rfl

omit [IsManifold boundaryModel ∞ S] [T2Space S] [CompactSpace S] in
/-- The clock derivative is actually 2ε-M, leaving normalization to the
SPATIAL derivative only. There is no joint derivative right inverse input. -/
theorem criticalLevelError_timeD (f : Scalar (S := S)) (p : I (S := S))
    (ε : ℝ) (M : Scalar (S := S)) (z : ℝ × I (S := S)) :
    timeD (criticalLevelError f p ε M) z = 2*ε-M (z.2:S) := by
  have hG := ((hasDerivAt_id z.1).mul_const (M (z.2:S))).const_sub (f (z.2:S))
  have hκ := ((hasDerivAt_id z.1).const_mul (2*ε)).const_sub (f (p:S)+ε)
  have hρ : HasDerivAt (fun t => criticalLevelError f p ε M (t,(z.2:S)))
      (2*ε-M (z.2:S)) z.1 := by
    convert! hG.sub hκ using 1
    ring
  exact hρ.deriv

omit [T2Space S] [CompactSpace S] in
/-- Actual boundary M-zero germ gives whole-real-time ORIGINAL boundary one.
This boundary statement alone does not assert whole-real-time sign transport. -/
theorem criticalMovingFamily_boundary_one (f : Scalar (S := S))
    (hBoundary : ∀ q:S, boundaryModel.IsBoundaryPoint q → f q = 1)
    (p : I (S := S)) (idx : Fin 3)
    (ψ : OpenPartialHomeomorph (I (S := S)) Plane) (ε r : ℝ)
    (M : Scalar (S := S)) (Φ : Time → OpenPartialHomeomorph (I (S := S)) (I (S := S)))
    (hMod : Modification f p idx ψ ε r M Φ) :
    ∀ t : ℝ, ∀ q:S, boundaryModel.IsBoundaryPoint q → criticalMovingFamily f M (t,q) = 1 := by
  have hBoundaryM := hMod.2.2.2.2.2.1
  intro t q hq
  have hMq : M q = 0 := (hBoundaryM q hq).self_of_nhds
  change f q-t*M q = 1
  rw [hMq,mul_zero,sub_zero,hBoundary q hq]

/-- SAME selected modification generates the whole compact parameter-zero
set's spatial right inverse via actual finite supports and joint reciprocal
atoms. No desired R, field, flow, or transport certificate is supplied. -/
theorem exists_actual_critical_parameter_right_inverse (f : Scalar (S := S))
    (hBoundary : ∀ q:S, boundaryModel.IsBoundaryPoint q → f q = 1)
    (p : I (S := S)) (idx : Fin 3)
    (ψ : OpenPartialHomeomorph (I (S := S)) Plane) (ε r : ℝ)
    (hSigned : SignedChart f p idx ψ ε r) (M : Scalar (S := S))
    (Φ : Time → OpenPartialHomeomorph (I (S := S)) (I (S := S)))
    (hMod : Modification f p idx ψ ε r M Φ) {σ : ℝ} (hσ : 0 < σ) (hσSmall : σ < 1/8) :
    let ρ := criticalLevelError f p ε M
    let lo := -3*σ/4
    let hi := 1+3*σ/4
    ∃ (N K : Set (ℝ × I (S := S))) (R : ParamSection (S := S)),
      IsOpen N ∧ paramInclusion ⁻¹' zeroSet ρ lo hi ⊆ N ∧ IsCompact K ∧
      (∀ z ∉ K, R z = 0) ∧
      ContMDiff augModel augModel.tangent ∞
        (fun z => (⟨z,R z⟩ : TangentBundle augModel (ℝ × I (S := S)))) ∧
      (∀ z, (R z).1 = 0) ∧ (∀ z ∈ N, spatialD ρ z (R z).2 = 1) := by
  let H := criticalMovingFamily f M
  let κ := criticalMovingLevel (f (p:S)) ε
  let lo := -3*σ/4
  let hi := 1+3*σ/4
  have hTimes : ∀ t ∈ Icc lo hi, t ∈ Ioo (-1/4:ℝ) (5/4) := by
    intro t ht
    dsimp [lo,hi] at ht
    constructor <;> linarith [ht.1,ht.2]
  have hB : ∀ t ∈ Icc lo hi, ∀ q:S, boundaryModel.IsBoundaryPoint q → H (t,q) = 1 := by
    intro t ht
    exact criticalMovingFamily_boundary_one f hBoundary p idx ψ ε r M Φ hMod t
  have hBelow : ∀ t ∈ Icc lo hi, κ t < 1 := by
    intro t ht
    have hT := hTimes t ht
    have hε := hSigned.2.1
    have hC := hSigned.2.2.2.1
    change f (p:S)+ε-2*ε*t < 1
    nlinarith [hT.1]
  have hRegular : ∀ t ∈ Icc lo hi, ∀ q:S, H (t,q) = κ t →
      ¬IsCritical (fun x:S => H (t,x)) q := by
    intro t ht q hq
    let T : Time := ⟨t,hTimes t ht⟩
    have hR := hMod.2.2.2.2.2.2.2.1
    exact hR T q hq
  have hInside := levelError_zeroSet_inside H κ lo hi hB hBelow
  have hSpatial := levelError_spatial_nonzero H κ lo hi hRegular
  exact exists_parameter_spatial_right_inverse (levelErrorSmoothMap H κ) lo hi hInside hSpatial
omit [IsManifold boundaryModel ∞ S] [T2Space S] [CompactSpace S] in
/-- The literal L has actual zero-clock identity at every plane point. -/
theorem actual_model_L_zero (idx : Fin 3) {ε : ℝ} (hε : 0 < ε) (z : Plane) :
    L idx ε (unitTime 0 (by norm_num)) z = z := by
  fin_cases idx
  · simp [L,unitTime]
  · have hX : z 0^2+ε ≠ 0 := ne_of_gt (by positivity : 0 < z 0^2+ε)
    simp only [L,one_ne_zero,ite_false,ite_true,unitTime,Subtype.coe_mk,
      Bt,sub_zero,one_mul,zero_mul,add_zero,div_self hX,Real.sqrt_one,mul_one]
    change SurfaceRegularLevelAtlas.pairPlaneEquiv
      (SurfaceRegularLevelAtlas.pairPlaneEquiv.symm z) = z
    exact SurfaceRegularLevelAtlas.pairPlaneEquiv.apply_symm_apply z
  · simp [L]

omit [IsManifold boundaryModel ∞ S] [T2Space S] [CompactSpace S] in
/-- Every complete cell's ACTUAL time-one inverse preimage lies in the true
quarter-radius source and ORIGINAL initial sublevel, for all three indices. -/
theorem actual_cell_coordinate_preimage_bounds (idx : Fin 3) {ε r : ℝ}
    (hε : 0 < ε) (hr : 0 < r) (hSmall : 128*ε < r^2) {y : Plane}
    (hy : y ∈ endpointCellCoordinates idx ε) :
    let z0 := Linv idx ε (unitTime 1 (by norm_num)) y
    ‖z0‖ < r/4 ∧ -ε ≤ Q idx z0 ∧ Q idx z0 ≤ ε := by
  fin_cases idx
  · change ‖Linv 0 ε (unitTime 1 (by norm_num)) y‖ < r/4 ∧
      -ε ≤ Q 0 (Linv 0 ε (unitTime 1 (by norm_num)) y) ∧
      Q 0 (Linv 0 ε (unitTime 1 (by norm_num)) y) ≤ ε
    have h := actual_birth_complete_model_trace hε hr hSmall hy 0 (by norm_num)
    dsimp only at h
    rw [actual_model_L_zero 0 hε] at h
    refine ⟨h.2.2.2.2.1,?_,h.2.2.1⟩
    linarith [h.2.1]
  · change ‖Linv 1 ε (unitTime 1 (by norm_num)) y‖ < r/4 ∧
      -ε ≤ Q 1 (Linv 1 ε (unitTime 1 (by norm_num)) y) ∧
      Q 1 (Linv 1 ε (unitTime 1 (by norm_num)) y) ≤ ε
    have h := actual_saddle_complete_model_trace hε hr hSmall hy 0 (by norm_num)
    dsimp only at h
    rw [actual_model_L_zero 1 hε] at h
    exact ⟨h.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2⟩
  · change ‖Linv 2 ε (unitTime 1 (by norm_num)) y‖ < r/4 ∧
      -ε ≤ Q 2 (Linv 2 ε (unitTime 1 (by norm_num)) y) ∧
      Q 2 (Linv 2 ε (unitTime 1 (by norm_num)) y) ≤ ε
    have h := actual_cap_complete_model_trace hε hr hSmall hy 0 (by norm_num)
    rw [h.1]
    refine ⟨h.2.2.2.1,h.2.2.2.2.1,?_⟩
    linarith [h.2.2.2.2.2]
omit [T2Space S] [CompactSpace S] in
/-- Complete cell preimages are genuine compact native sets, with all TRUE
ψ.target/source/port guards and membership in the whole original cut f≤b.
No compactness of the ambient interior is declared. -/
theorem actual_cellPreimages_compact_and_port (f : Scalar (S := S))
    (p : I (S := S)) (idx : Fin 3) (ψ : OpenPartialHomeomorph (I (S := S)) Plane)
    (ε r : ℝ) (hSigned : SignedChart f p idx ψ ε r) :
    IsCompact (cellPreimages idx ψ ε) ∧ cellPreimages idx ψ ε ⊆ port ψ r ∧
    (∀ q ∈ cellPreimages idx ψ ε, f (q:S) ≤ f (p:S)+ε) := by
  have hε := hSigned.2.1
  have hSmall := hSigned.2.2.1
  rcases hSigned.1 with ⟨hpψ,hp0,hU,hψ,hψInv,hOld,hFormula,hr,hTarget⟩
  let C := Linv idx ε (unitTime 1 (by norm_num)) '' endpointCellCoordinates idx ε
  have hInvSmooth : ContMDiff ordinaryModel ordinaryModel ∞ (Linv idx ε (unitTime 1 (by norm_num))) :=
    (model_match_contract idx ε hε).2.1.comp (contMDiff_const.prodMk contMDiff_id)
  have hC : IsCompact C := (actual_endpointCellCoordinates_isCompact hε idx).image hInvSmooth.continuous
  have hCT : C ⊆ ψ.target := by
    rintro z ⟨y,hy,rfl⟩
    have hBound := (actual_cell_coordinate_preimage_bounds idx hε hr hSmall hy).1
    apply hTarget
    simpa only [Metric.mem_closedBall,dist_zero_right] using (show ‖Linv idx ε (unitTime 1 (by norm_num)) y‖ ≤ 4*r by linarith)
  have hCompact : IsCompact (cellPreimages idx ψ ε) :=
    hC.image_of_continuousOn (hψInv.continuousOn.mono hCT)
  have hPort : cellPreimages idx ψ ε ⊆ port ψ r := by
    rintro q ⟨z,⟨y,hy,rfl⟩,rfl⟩
    have hzT := hCT ⟨y,hy,rfl⟩
    refine ⟨ψ.map_target hzT,?_⟩
    change ψ (ψ.symm (Linv idx ε (unitTime 1 (by norm_num)) y)) ∈ Metric.ball 0 (r/4)
    rw [ψ.right_inv hzT]
    simpa only [Metric.mem_ball,dist_zero_right] using
      (actual_cell_coordinate_preimage_bounds idx hε hr hSmall hy).1
  refine ⟨hCompact,hPort,?_⟩
  rintro q ⟨z,⟨y,hy,rfl⟩,rfl⟩
  have hzT := hCT ⟨y,hy,rfl⟩
  change f (ψ.symm (Linv idx ε (unitTime 1 (by norm_num)) y):S) ≤ f (p:S)+ε
  rw [hFormula _ (ψ.map_target hzT),ψ.right_inv hzT]
  linarith [(actual_cell_coordinate_preimage_bounds idx hε hr hSmall hy).2.2]
omit [T2Space S] [CompactSpace S] in
/-- The SAME actual signed chart is registered in the existing maximal atlas
using both actual native smooth directions; no private transported atlas. -/
theorem signed_chart_mem_actual_maximalAtlas
    (ψ : OpenPartialHomeomorph (I (S := S)) Plane)
    (hψ : ContMDiffOn ordinaryModel ordinaryModel ∞ ψ ψ.source)
    (hInv : ContMDiffOn ordinaryModel ordinaryModel ∞ ψ.symm ψ.target) :
    ψ ∈ IsManifold.maximalAtlas ordinaryModel ∞ (I (S := S)) :=
  ψ.mem_maximalAtlas_of_contMDiffOn hψ hInv

/-- Actual time-identity/spatial SAME-ψ chart. -/
def criticalParameterChart (ψ : OpenPartialHomeomorph (I (S := S)) Plane)
    (z : ℝ × I (S := S)) : ℝ × Plane := (z.1,ψ z.2)

omit [T2Space S] [CompactSpace S] in
/-- Joint smoothness is on the true original spatial source. -/
theorem criticalParameterChart_contMDiffAt
    (ψ : OpenPartialHomeomorph (I (S := S)) Plane)
    (hψ : ContMDiffOn ordinaryModel ordinaryModel ∞ ψ ψ.source)
    (z : ℝ × I (S := S)) (hz : z.2 ∈ ψ.source) :
    ContMDiffAt augModel coordModel ∞ (criticalParameterChart ψ) z :=
  contMDiffAt_fst.prodMk_space
    ((hψ.contMDiffAt (ψ.open_source.mem_nhds hz)).comp z contMDiffAt_snd)

omit [T2Space S] [CompactSpace S] in
/-- The same chart product has genuinely invertible native differential on
its true source, through its actual maximal-atlas membership. -/
theorem criticalParameterChart_mfderiv_isInvertible
    (ψ : OpenPartialHomeomorph (I (S := S)) Plane)
    (hψ : ContMDiffOn ordinaryModel ordinaryModel ∞ ψ ψ.source)
    (hInv : ContMDiffOn ordinaryModel ordinaryModel ∞ ψ.symm ψ.target)
    (z : ℝ × I (S := S)) (hz : z.2 ∈ ψ.source) :
    (mfderiv augModel coordModel (criticalParameterChart ψ) z).IsInvertible := by
  let _ : IsManifold augModel 1 (ℝ × I (S := S)) := IsManifold.of_le (n := ∞) (by norm_num)
  let e0 := OpenPartialHomeomorph.refl ℝ
  have he0 : e0 ∈ IsManifold.maximalAtlas (𝓘(ℝ)) 1 ℝ :=
    e0.mem_maximalAtlas_of_contMDiffOn contMDiff_id.contMDiffOn contMDiff_id.contMDiffOn
  have heψ : ψ ∈ IsManifold.maximalAtlas ordinaryModel 1 (I (S := S)) :=
    ψ.mem_maximalAtlas_of_contMDiffOn (hψ.of_le (by norm_num)) (hInv.of_le (by norm_num))
  have he := IsManifold.mem_maximalAtlas_prod he0 heψ
  have hi := isInvertible_mfderiv_extend he (show z ∈ (e0.prod ψ).source from ⟨mem_univ _,hz⟩)
  have hFun : ((e0.prod ψ).extend augModel : ℝ × I (S := S) → ℝ × Plane) =
      criticalParameterChart ψ := by
    funext x
    rfl
  rw [hFun] at hi
  exact hi

/-- Local model velocity is derived from the literal L formula, not supplied
as a desired matching field. Junk outside the true source has no claim. -/
def modelLocalVelocity (idx : Fin 3) (ε : ℝ) (τ : ℝ) (z : Plane) : Plane :=
  if idx.val = 0 then (2*(1+τ))⁻¹ • z
  else if idx.val = 1 then SurfaceRegularLevelAtlas.pairPlaneEquiv
    (0, -(2*ε-μ ε (z 0^2))*z 1/(2*Bt ε τ (z 0)))
  else 0

def modelLevelError (idx : Fin 3) (ε r : ℝ) (z : ℝ × Plane) : ℝ :=
  Q idx z.2-z.1*modelBump idx ε r z.2-(ε-2*ε*z.1)

def modelLocalCoefficient (idx : Fin 3) (ε r : ℝ) (z : ℝ × Plane) : ℝ :=
  if idx.val = 0 then (1+z.1)⁻¹
  else if idx.val = 1 then -(2*ε-μ ε (z.2 0^2))/Bt ε z.1 (z.2 0)
  else (2*ε-modelBump idx ε r z.2)/modelLevelError idx ε r z

def modelLocalVerticalField (idx : Fin 3) (ε : ℝ)
    (z : ℝ × Plane) : TangentSpace coordModel z :=
  (NormedSpace.fromTangentSpace (𝕜:=ℝ) z).symm (0,modelLocalVelocity idx ε z.1 z.2)

/-- Actual augmented native pullback uses the SAME chart and its derivative
inverse; it never chooses a different generic transported W. -/
def localParameterVelocity (idx : Fin 3)
    (ψ : OpenPartialHomeomorph (I (S := S)) Plane) (ε : ℝ) : ParamSection (S := S) :=
  VectorField.mpullback augModel coordModel (criticalParameterChart ψ)
    (modelLocalVerticalField idx ε)
omit [T2Space S] [CompactSpace S] in
/-- The actual frozen Φ on its true port has genuine ψ.source and inverse
coordinate guards on the wide OPEN Time domain. No complete-cell numerical
bound or f≥a estimate is extrapolated from unit time here. -/
theorem actual_Phi_true_source_and_formula (f : Scalar (S := S))
    (p : I (S := S)) (idx : Fin 3) (ψ : OpenPartialHomeomorph (I (S := S)) Plane)
    (ε r : ℝ) (hSigned : SignedChart f p idx ψ ε r) (M : Scalar (S := S))
    (Φ : Time → OpenPartialHomeomorph (I (S := S)) (I (S := S)))
    (hMod : Modification f p idx ψ ε r M Φ) (t : Time)
    (q : I (S := S)) (hq : q ∈ port ψ r) :
    Φ t q ∈ ψ.source ∧ Φ t q = ψ.symm (L idx ε t (ψ q)) := by
  have hε := hSigned.2.1
  have hr := hSigned.1.2.2.2.2.2.2.2.1
  have hBall := hSigned.1.2.2.2.2.2.2.2.2
  have hPhi := hMod.2.2.2.2.2.2.2.2.1
  have hCoord := hMod.2.2.2.2.2.2.2.2.2.1
  have hTarget : Φ t q ∈ (Φ t).target := (Φ t).map_source (by rw [(hPhi t).1]; exact hq)
  rw [(hPhi t).2.1] at hTarget
  obtain ⟨_,⟨z,hz,rfl⟩,he⟩ := hTarget
  have hzN : ‖z‖ < r/4 := by simpa only [Metric.mem_ball,dist_zero_right] using hz
  have hLN := ((model_match_contract idx ε hε).2.2.2 t z).1
  have hLT : L idx ε t z ∈ ψ.target := by
    apply hBall
    simpa only [Metric.mem_closedBall,dist_zero_right] using (show ‖L idx ε t z‖ ≤ 4*r by linarith)
  have hSource : Φ t q ∈ ψ.source := by
    rw [←he]
    exact ψ.map_target hLT
  refine ⟨hSource,?_⟩
  calc
    Φ t q = ψ.symm (ψ (Φ t q)) := (ψ.left_inv hSource).symm
    _ = ψ.symm (L idx ε t (ψ q)) := congrArg ψ.symm (hCoord t q hq).1

abbrev ClosedClock := Icc (0:ℝ) 1

def closedClockToTime (t : ClosedClock) : Time := unitTime (t:ℝ) t.property

theorem closedClockToTime_continuous : Continuous closedClockToTime :=
  continuous_subtype_val.subtype_mk (fun t => (unitTime (t:ℝ) t.property).property)

/-- Literal whole native unit-time trace of the produced Φ. -/
def actualCellTrace (idx : Fin 3) (ψ : OpenPartialHomeomorph (I (S := S)) Plane)
    (ε : ℝ) (Φ : Time → OpenPartialHomeomorph (I (S := S)) (I (S := S))) :
    Set (ℝ × I (S := S)) :=
  (fun z:ClosedClock × I (S := S) => ((z.1:ℝ),Φ (closedClockToTime z.1) z.2)) ''
    ((univ:Set ClosedClock) ×ˢ cellPreimages idx ψ ε)

omit [T2Space S] [CompactSpace S] in
/-- ACTUAL joint Φ smoothness and actual whole compact cell preimages give
compact full closed-time trace in the NONCOMPACT augmented interior. -/
theorem actualCellTrace_isCompact (f : Scalar (S := S)) (p : I (S := S))
    (idx : Fin 3) (ψ : OpenPartialHomeomorph (I (S := S)) Plane) (ε r : ℝ)
    (hSigned : SignedChart f p idx ψ ε r) (M : Scalar (S := S))
    (Φ : Time → OpenPartialHomeomorph (I (S := S)) (I (S := S)))
    (hMod : Modification f p idx ψ ε r M Φ) : IsCompact (actualCellTrace idx ψ ε Φ) := by
  obtain ⟨hC,hCport,_⟩ := actual_cellPreimages_compact_and_port f p idx ψ ε r hSigned
  have hForward := hMod.2.2.2.2.2.2.2.2.2.2.2.1
  let j : ClosedClock × I (S := S) → Time × I (S := S) :=
    fun z => (closedClockToTime z.1,z.2)
  have hj : Continuous j := (closedClockToTime_continuous.comp continuous_fst).prodMk continuous_snd
  have hPhi : ContinuousOn (fun z:ClosedClock × I (S := S) => Φ (closedClockToTime z.1) z.2)
      ((univ:Set ClosedClock) ×ˢ cellPreimages idx ψ ε) :=
    hForward.continuousOn.comp hj.continuousOn (fun z hz => ⟨mem_univ _,hCport hz.2⟩)
  have hTrace : ContinuousOn (fun z:ClosedClock × I (S := S) =>
      ((z.1:ℝ),Φ (closedClockToTime z.1) z.2))
      ((univ:Set ClosedClock) ×ˢ cellPreimages idx ψ ε) :=
    (continuous_subtype_val.comp continuous_fst).continuousOn.prodMk hPhi
  exact (isCompact_univ.prod hC).image_of_continuousOn hTrace
omit [IsManifold boundaryModel ∞ S] [T2Space S] [CompactSpace S] in
/-- Weak open-plateau guards common to all ACTUAL complete unit-time cells.
The sharper birth/saddle/cap bounds remain the separate proved formulas. -/
theorem actual_complete_cell_model_plateau_guards (idx : Fin 3) {ε r : ℝ}
    (hε : 0 < ε) (hr : 0 < r) (hSmall : 128*ε < r^2) {y : Plane}
    (hy : y ∈ endpointCellCoordinates idx ε) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    let z := L idx ε (unitTime t ht) (Linv idx ε (unitTime 1 (by norm_num)) y)
    ‖z‖ < r/4 ∧ -ε ≤ Q idx z ∧ (idx.val = 1 → z 1^2 < 9*ε) := by
  fin_cases idx
  · change ‖L 0 ε (unitTime t ht) (Linv 0 ε (unitTime 1 (by norm_num)) y)‖ < r/4 ∧
      -ε ≤ Q 0 (L 0 ε (unitTime t ht) (Linv 0 ε (unitTime 1 (by norm_num)) y)) ∧
      ((0:Fin 3).val = 1 → (L 0 ε (unitTime t ht) (Linv 0 ε (unitTime 1 (by norm_num)) y)) 1^2 < 9*ε)
    have h := actual_birth_complete_model_trace hε hr hSmall hy t ht
    refine ⟨h.2.2.2.2.1,?_,?_⟩
    · linarith [h.2.2.2.2.2.1]
    · intro hTag; norm_num at hTag
  · change ‖L 1 ε (unitTime t ht) (Linv 1 ε (unitTime 1 (by norm_num)) y)‖ < r/4 ∧
      -ε ≤ Q 1 (L 1 ε (unitTime t ht) (Linv 1 ε (unitTime 1 (by norm_num)) y)) ∧
      ((1:Fin 3).val = 1 → (L 1 ε (unitTime t ht) (Linv 1 ε (unitTime 1 (by norm_num)) y)) 1^2 < 9*ε)
    have h := actual_saddle_complete_model_trace hε hr hSmall hy t ht
    refine ⟨h.2.2.1,h.2.2.2.2.1,?_⟩
    intro hTag
    linarith [h.1]
  · change ‖L 2 ε (unitTime t ht) (Linv 2 ε (unitTime 1 (by norm_num)) y)‖ < r/4 ∧
      -ε ≤ Q 2 (L 2 ε (unitTime t ht) (Linv 2 ε (unitTime 1 (by norm_num)) y)) ∧
      ((2:Fin 3).val = 1 → (L 2 ε (unitTime t ht) (Linv 2 ε (unitTime 1 (by norm_num)) y)) 1^2 < 9*ε)
    have h := actual_cap_complete_model_trace hε hr hSmall hy t ht
    rw [h.1,h.2.1]
    exact ⟨h.2.2.2.1,h.2.2.2.2.1,fun hTag => by norm_num at hTag⟩

omit [T2Space S] [CompactSpace S] in
/-- COMPLETE native Φ trajectories carry true original source, quarter patch,
original f≥a and saddle cutoff plateau guards for actual CLOSED unit time. -/
theorem actual_complete_cell_Phi_trace_guards (f : Scalar (S := S)) (p : I (S := S))
    (idx : Fin 3) (ψ : OpenPartialHomeomorph (I (S := S)) Plane) (ε r : ℝ)
    (hSigned : SignedChart f p idx ψ ε r) (M : Scalar (S := S))
    (Φ : Time → OpenPartialHomeomorph (I (S := S)) (I (S := S)))
    (hMod : Modification f p idx ψ ε r M Φ) :
    ∀ q ∈ cellPreimages idx ψ ε, ∀ t : ℝ, ∀ ht : t ∈ Icc (0:ℝ) 1,
      Φ (unitTime t ht) q ∈ ψ.source ∧ ‖ψ (Φ (unitTime t ht) q)‖ < r/4 ∧
      f (p:S)-ε ≤ f (Φ (unitTime t ht) q:S) ∧
      (idx.val = 1 → (ψ (Φ (unitTime t ht) q)) 1^2 < 9*ε) := by
  have hε := hSigned.2.1
  have hSmall := hSigned.2.2.1
  have hr := hSigned.1.2.2.2.2.2.2.2.1
  have hBall := hSigned.1.2.2.2.2.2.2.2.2
  have hFormula := hSigned.1.2.2.2.2.2.2.1
  have hCport := (actual_cellPreimages_compact_and_port f p idx ψ ε r hSigned).2.1
  have hCoord := hMod.2.2.2.2.2.2.2.2.2.1
  intro q hq t ht
  have hqPort := hCport hq
  have hSource := (actual_Phi_true_source_and_formula f p idx ψ ε r hSigned M Φ hMod
    (unitTime t ht) q hqPort).1
  obtain ⟨z,⟨y,hy,rfl⟩,he⟩ := hq
  have hZBound := (actual_cell_coordinate_preimage_bounds idx hε hr hSmall hy).1
  have hzT : Linv idx ε (unitTime 1 (by norm_num)) y ∈ ψ.target := by
    apply hBall
    simpa only [Metric.mem_closedBall,dist_zero_right] using
      (show ‖Linv idx ε (unitTime 1 (by norm_num)) y‖ ≤ 4*r by linarith)
  have hqEq : q = ψ.symm (Linv idx ε (unitTime 1 (by norm_num)) y) := he.symm
  have hψq : ψ q = Linv idx ε (unitTime 1 (by norm_num)) y := by
    rw [hqEq,ψ.right_inv hzT]
  have hψPhi : ψ (Φ (unitTime t ht) q) =
      L idx ε (unitTime t ht) (Linv idx ε (unitTime 1 (by norm_num)) y) := by
    rw [(hCoord (unitTime t ht) q hqPort).1,hψq]
  obtain ⟨hRadius,hQLower,hV⟩ := actual_complete_cell_model_plateau_guards idx hε hr hSmall hy t ht
  refine ⟨hSource,?_,?_,?_⟩
  · rw [hψPhi]; exact hRadius
  · rw [hFormula _ hSource,hψPhi]; linarith
  · rw [hψPhi]; exact hV
/-- Actual local source/plateau domain in the unchanged augmented interior. -/
def relativeLocalPatch (f : Scalar (S := S)) (p : I (S := S)) (idx : Fin 3)
    (ψ : OpenPartialHomeomorph (I (S := S)) Plane) (ε r δ σ : ℝ) : Set (ℝ × I (S := S)) :=
  (Ioo (-σ/2) (1+σ/2) ×ˢ port ψ r) ∩
    {z | f (p:S)-ε-δ/2 < f (z.2:S)} ∩
    (if idx.val = 1 then (univ:Set ℝ) ×ˢ (ψ.source ∩ ψ ⁻¹' {y:Plane | y 1^2 < 9*ε}) else univ)

omit [IsManifold boundaryModel ∞ S] [T2Space S] [CompactSpace S] in
/-- The source patch is genuinely OPEN; ψ is used only on its actual source. -/
theorem relativeLocalPatch_isOpen (f : Scalar (S := S)) (p : I (S := S)) (idx : Fin 3)
    (ψ : OpenPartialHomeomorph (I (S := S)) Plane) (ε r δ σ : ℝ) :
    IsOpen (relativeLocalPatch f p idx ψ ε r δ σ) := by
  have hPort : IsOpen (port ψ r) := ψ.isOpen_inter_preimage Metric.isOpen_ball
  have hf : Continuous (fun z:ℝ × I (S := S) => f (z.2:S)) :=
    f.contMDiff.continuous.comp (continuous_subtype_val.comp continuous_snd)
  have hLower : IsOpen {z:ℝ×I (S := S) | f (p:S)-ε-δ/2 < f (z.2:S)} :=
    isOpen_lt continuous_const hf
  have hSaddle : IsOpen
      (if idx.val = 1 then (univ:Set ℝ) ×ˢ (ψ.source ∩ ψ ⁻¹' {y:Plane | y 1^2 < 9*ε}) else univ) := by
    by_cases hidx : idx.val = 1
    · rw [ite_eq_left hidx]
      exact isOpen_univ.prod (ψ.isOpen_inter_preimage
        (isOpen_lt ((SurfaceRegularLevelAtlas.coordinateCovector 1).continuous.pow 2) continuous_const))
    · rw [ite_eq_right hidx]; exact isOpen_univ
  exact ((isOpen_Ioo.prod hPort).inter hLower).inter hSaddle

omit [T2Space S] [CompactSpace S] in
/-- Complete unit-time native trace lies STRICTLY in the actual local patch.
Only these weak open guards will be extended to the extra matching buffer. -/
theorem actualCellTrace_subset_relativeLocalPatch (f : Scalar (S := S)) (p : I (S := S))
    (idx : Fin 3) (ψ : OpenPartialHomeomorph (I (S := S)) Plane) (ε r : ℝ)
    (hSigned : SignedChart f p idx ψ ε r) (M : Scalar (S := S))
    (Φ : Time → OpenPartialHomeomorph (I (S := S)) (I (S := S)))
    (hMod : Modification f p idx ψ ε r M Φ) {δ σ : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) :
    actualCellTrace idx ψ ε Φ ⊆ relativeLocalPatch f p idx ψ ε r δ σ := by
  rintro z ⟨⟨t,q⟩,⟨ht,hq⟩,rfl⟩
  have hGuards := actual_complete_cell_Phi_trace_guards f p idx ψ ε r hSigned M Φ hMod
    q hq (t:ℝ) t.property
  change ((t:ℝ),Φ (unitTime (t:ℝ) t.property) q) ∈ relativeLocalPatch f p idx ψ ε r δ σ
  refine ⟨⟨⟨⟨by linarith [t.property.1],by linarith [t.property.2]⟩,
    hGuards.1,?_⟩,?_⟩,?_⟩
  · change ψ (Φ (unitTime (t:ℝ) t.property) q) ∈ Metric.ball 0 (r/4)
    simpa only [Metric.mem_ball,dist_zero_right] using hGuards.2.1
  · change f (p:S)-ε-δ/2 < f (Φ (unitTime (t:ℝ) t.property) q:S)
    linarith [hGuards.2.2.1]
  · by_cases hidx : idx.val = 1
    · rw [ite_eq_left hidx]
      exact ⟨mem_univ _,hGuards.1,hGuards.2.2.2 hidx⟩
    · rw [ite_eq_right hidx]; exact mem_univ _

/-- The actual COMPLETE original trace generates α with compact parameter
support, joint original∞, and a genuine ORIGINAL-open plateau. The support
stays inside true local/source/β/time/saddle guards; no desired α is input. -/
theorem exists_actual_relative_alpha (f : Scalar (S := S)) (p : I (S := S))
    (idx : Fin 3) (ψ : OpenPartialHomeomorph (I (S := S)) Plane) (ε r : ℝ)
    (hSigned : SignedChart f p idx ψ ε r) (M : Scalar (S := S))
    (Φ : Time → OpenPartialHomeomorph (I (S := S)) (I (S := S)))
    (hMod : Modification f p idx ψ ε r M Φ) {δ σ : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) :
    ∃ (α : ParamScalar (S := S)) (O : Set (ℝ × S)),
      IsOpen O ∧ paramInclusion '' actualCellTrace idx ψ ε Φ ⊆ O ∧
      (∀ z ∈ O, α z = 1) ∧ (∀ z, 0 ≤ α z ∧ α z ≤ 1) ∧
      IsCompact (tsupport (α:ℝ×S→ℝ)) ∧
      tsupport (α:ℝ×S→ℝ) ⊆ paramInclusion '' relativeLocalPatch f p idx ψ ε r δ σ := by
  let C := paramInclusion '' actualCellTrace idx ψ ε Φ
  let U := paramInclusion '' relativeLocalPatch f p idx ψ ε r δ σ
  have hC : IsCompact C := (actualCellTrace_isCompact f p idx ψ ε r hSigned M Φ hMod).image
    paramInclusion_contMDiff.continuous
  have hU : IsOpen U := paramInclusion_isOpenEmbedding.isOpenMap _
    (relativeLocalPatch_isOpen f p idx ψ ε r δ σ)
  have hCU : C ⊆ U := image_mono
    (actualCellTrace_subset_relativeLocalPatch f p idx ψ ε r hSigned M Φ hMod hδ hσ)
  exact exists_original_parameter_compact_cutoff C U hC hU hCU
omit [IsManifold boundaryModel ∞ S] [T2Space S] [CompactSpace S] in
/-- The literal model velocity is JOINTLY smooth at every actual wide-time
point. The real denominators are positive there, not outside its domain. -/
theorem modelLocalVelocity_contDiffAt (idx : Fin 3) {ε : ℝ} (hε : 0 < ε)
    (z : ℝ × Plane) (hz : z.1 ∈ Ioo (-1/4:ℝ) (5/4)) :
    ContDiffAt ℝ ∞ (fun w:ℝ×Plane => modelLocalVelocity idx ε w.1 w.2) z := by
  have hU : ContDiff ℝ ∞ (fun w:ℝ×Plane => w.2 0) :=
    (SurfaceRegularLevelAtlas.coordinateCovector 0).contDiff.comp contDiff_snd
  have hV : ContDiff ℝ ∞ (fun w:ℝ×Plane => w.2 1) :=
    (SurfaceRegularLevelAtlas.coordinateCovector 1).contDiff.comp contDiff_snd
  have hB : ContDiff ℝ ∞ (fun w:ℝ×Plane => B ε (w.2 0)) :=
    (smoothMax_contract (ε/4) (by positivity)).1.comp
      ((hU.pow 2 |>.sub contDiff_const).prodMk contDiff_const)
  have hμ : ContDiff ℝ ∞ (fun w:ℝ×Plane => μ ε (w.2 0^2)) :=
    hB.sub (hU.pow 2 |>.sub contDiff_const)
  have hBt : ContDiff ℝ ∞ (fun w:ℝ×Plane => Bt ε w.1 (w.2 0)) :=
    ((contDiff_const.sub contDiff_fst).mul (hU.pow 2 |>.add contDiff_const)).add
      (contDiff_fst.mul hB)
  fin_cases idx
  · change ContDiffAt ℝ ∞ (fun w:ℝ×Plane => (2*(1+w.1))⁻¹ • w.2) z
    exact ((contDiffAt_const.mul (contDiffAt_const.add contDiffAt_fst)).inv
      (by dsimp; nlinarith [hz.1])).smul contDiffAt_snd
  · change ContDiffAt ℝ ∞ (fun w:ℝ×Plane => SurfaceRegularLevelAtlas.pairPlaneEquiv
      (0,-(2*ε-μ ε (w.2 0^2))*w.2 1/(2*Bt ε w.1 (w.2 0)))) z
    have hBtPos : 0 < Bt ε z.1 (z.2 0) := by
      have hBound := (Bt_bounds ε hε (⟨z.1,hz⟩:Time) (z.2 0)).1
      linarith
    exact SurfaceRegularLevelAtlas.pairPlaneEquiv.contDiff.contDiffAt.comp z
      (contDiffAt_const.prodMk
        (((contDiffAt_const.sub hμ.contDiffAt).neg.mul hV.contDiffAt).div
          (contDiffAt_const.mul hBt.contDiffAt) (by positivity)))
  · change ContDiffAt ℝ ∞ (fun _ : ℝ×Plane => (0:Plane)) z
    exact contDiffAt_const

omit [IsManifold boundaryModel ∞ S] [T2Space S] [CompactSpace S] in
/-- Actual model trivialization turns the generated vertical vector into
(0,U), proving joint native∞ without a global spatial frame. -/
theorem modelLocalVerticalField_contMDiffAt (idx : Fin 3) {ε : ℝ} (hε : 0 < ε)
    (z : ℝ × Plane) (hz : z.1 ∈ Ioo (-1/4:ℝ) (5/4)) :
    ContMDiffAt coordModel coordModel.tangent ∞
      (fun w => (⟨w,modelLocalVerticalField idx ε w⟩ : TangentBundle coordModel (ℝ×Plane))) z := by
  rw [Bundle.contMDiffAt_section z]
  simp only [trivializationAt_model_space_apply]
  change ContMDiffAt coordModel coordModel ∞
    (fun w:ℝ×Plane => ((0:ℝ),modelLocalVelocity idx ε w.1 w.2)) z
  exact (contDiffAt_const.prodMk (modelLocalVelocity_contDiffAt idx hε z hz)).contMDiffAt

omit [T2Space S] [CompactSpace S] in
/-- True-source joint native pullback of the literal local velocity uses the
SAME ψ and its actual derivative inverse. -/
theorem localParameterVelocity_contMDiffAt (idx : Fin 3)
    (ψ : OpenPartialHomeomorph (I (S := S)) Plane)
    (hψ : ContMDiffOn ordinaryModel ordinaryModel ∞ ψ ψ.source)
    (hInv : ContMDiffOn ordinaryModel ordinaryModel ∞ ψ.symm ψ.target)
    {ε : ℝ} (hε : 0 < ε) (z : ℝ × I (S := S))
    (hz : z.2 ∈ ψ.source) (ht : z.1 ∈ Ioo (-1/4:ℝ) (5/4)) :
    ContMDiffAt augModel augModel.tangent ∞
      (fun w => (⟨w,localParameterVelocity idx ψ ε w⟩ :
        TangentBundle augModel (ℝ × I (S := S)))) z :=
  (modelLocalVerticalField_contMDiffAt idx hε (criticalParameterChart ψ z) ht).mpullback_vectorField_preimage
    (criticalParameterChart_contMDiffAt ψ hψ z hz)
    (criticalParameterChart_mfderiv_isInvertible ψ hψ hInv z hz)
    (by simp : (∞:ℕ∞ω)+1 ≤ ∞)

omit [T2Space S] [CompactSpace S] in
/-- The SAME true chart preserves the literal native clock derivative. -/
theorem criticalParameterChart_clock_mfderiv
    (ψ : OpenPartialHomeomorph (I (S := S)) Plane)
    (hψ : ContMDiffOn ordinaryModel ordinaryModel ∞ ψ ψ.source)
    (z : ℝ × I (S := S)) (hz : z.2 ∈ ψ.source) (v : TangentSpace augModel z) :
    (mfderiv augModel coordModel (criticalParameterChart ψ) z v).1 = v.1 := by
  have he := (criticalParameterChart_contMDiffAt ψ hψ z hz).mdifferentiableAt
    (by norm_num : (∞:ℕ∞ω) ≠ 0)
  have hf : HasMFDerivAt coordModel (𝓘(ℝ)) (Prod.fst : ℝ×Plane → ℝ)
      (criticalParameterChart ψ z) (ContinuousLinearMap.fst ℝ ℝ Plane) :=
    hasFDerivAt_fst.hasMFDerivAt
  have hc := mfderiv_comp z hf.mdifferentiableAt he
  have hFun : (Prod.fst ∘ criticalParameterChart ψ) = (Prod.fst : ℝ×I (S := S) → ℝ) := rfl
  rw [hFun,mfderiv_fst,hf.mfderiv] at hc
  have hv := congrArg (fun L => L v) hc
  change v.1 = (mfderiv augModel coordModel (criticalParameterChart ψ) z v).1 at hv
  exact hv.symm

omit [T2Space S] [CompactSpace S] in
/-- The literal pulled-back local velocity is genuinely vertical on source. -/
theorem localParameterVelocity_clock_zero (idx : Fin 3)
    (ψ : OpenPartialHomeomorph (I (S := S)) Plane)
    (hψ : ContMDiffOn ordinaryModel ordinaryModel ∞ ψ ψ.source)
    (hInv : ContMDiffOn ordinaryModel ordinaryModel ∞ ψ.symm ψ.target)
    (ε : ℝ) (z : ℝ × I (S := S)) (hz : z.2 ∈ ψ.source) :
    (localParameterVelocity idx ψ ε z).1 = 0 := by
  have hInvert := criticalParameterChart_mfderiv_isInvertible ψ hψ hInv z hz
  have hPush := hInvert.self_apply_inverse (modelLocalVerticalField idx ε (criticalParameterChart ψ z))
  change mfderiv augModel coordModel (criticalParameterChart ψ) z
    (localParameterVelocity idx ψ ε z) = modelLocalVerticalField idx ε (criticalParameterChart ψ z) at hPush
  have hClock := congrArg Prod.fst hPush
  rw [criticalParameterChart_clock_mfderiv ψ hψ z hz] at hClock
  exact hClock
/-- The literal vertical lift uses the actual native PRODUCT tangent fibre. -/
def liftSpatialField (V : (q:I (S := S)) → TangentSpace ordinaryModel q) : ParamSection (S := S) :=
  fun z => (0,V z.2)

omit [T2Space S] [CompactSpace S] in
/-- Canonical product-tangent smoothness lifts V without any global spatial
frame or Euclidean3 replacement of the native tangent bundle. -/
theorem liftSpatialField_contMDiff
    (V : (q:I (S := S)) → TangentSpace ordinaryModel q)
    (hV : ContMDiff ordinaryModel ordinaryModel.tangent ∞
      (fun q => (⟨q,V q⟩ : TangentBundle ordinaryModel (I (S := S))))) :
    ContMDiff augModel augModel.tangent ∞
      (fun z => (⟨z,liftSpatialField V z⟩ : TangentBundle augModel (ℝ × I (S := S)))) := by
  have ht : ContMDiff (𝓘(ℝ)) (𝓘(ℝ)).tangent ∞
      (fun t:ℝ => (⟨t,(0:TangentSpace (𝓘(ℝ)) t)⟩ : TangentBundle (𝓘(ℝ)) ℝ)) := by
    intro t
    rw [Bundle.contMDiffAt_section t]
    simp only [trivializationAt_model_space_apply]
    exact contMDiffAt_const
  have hPair := (ht.comp contMDiff_fst).prodMk (hV.comp contMDiff_snd)
  have hProd := (contMDiff_equivTangentBundleProd_symm
    (I := 𝓘(ℝ)) (I' := ordinaryModel) (M := ℝ) (M' := I (S := S)) (n := ∞)).comp hPair
  exact hProd

omit [T2Space S] [CompactSpace S] in
@[simp] theorem liftSpatialField_clock (V : (q:I (S := S)) → TangentSpace ordinaryModel q)
    (z : ℝ × I (S := S)) : (liftSpatialField V z).1 = 0 := rfl

/-- SAME relative field formula. Every R/α/V below is actually GENERATED by
raw analytic factories in this module; none becomes a raw principal input. -/
def relativeVerticalField (M : Scalar (S := S)) (idx : Fin 3)
    (ψ : OpenPartialHomeomorph (I (S := S)) Plane) (ε : ℝ)
    (α : ParamScalar (S := S)) (χe : Scalar (S := S))
    (R : ParamSection (S := S)) (V : (q:I (S := S)) → TangentSpace ordinaryModel q) :
    ParamSection (S := S) := fun z =>
  α (paramInclusion z) • localParameterVelocity idx ψ ε z +
    (1-α (paramInclusion z)) •
      (χe (z.2:S) • ((-2*ε) • liftSpatialField V z) +
        (1-χe (z.2:S)) • ((M (z.2:S)-2*ε) • R z))

def actualRelativeSpatialField (f M : Scalar (S := S)) (p : I (S := S)) (idx : Fin 3)
    (ψ : OpenPartialHomeomorph (I (S := S)) Plane) (ε δ σ : ℝ)
    (α : ParamScalar (S := S)) (χe : Scalar (S := S))
    (R : ParamSection (S := S)) (V : (q:I (S := S)) → TangentSpace ordinaryModel q) :
    SpatialSection (S := S) := fun z =>
  (relativeTimeCutoff σ z.1*valueCutoff (f (p:S)-ε) δ (f (z.2:S))) •
    (relativeVerticalField M idx ψ ε α χe R V z).2

omit [T2Space S] [CompactSpace S] in
/-- Actual source/time restriction of the selected α makes its weighted
local section genuinely global joint native∞ by the true zero germ. -/
theorem actual_alpha_weighted_local_section_contMDiff (f : Scalar (S := S)) (p : I (S := S))
    (idx : Fin 3) (ψ : OpenPartialHomeomorph (I (S := S)) Plane) (ε r δ σ : ℝ)
    (hSigned : SignedChart f p idx ψ ε r) (hσ : 0 < σ) (hσSmall : σ < 1/8)
    (α : ParamScalar (S := S))
    (hSupp : tsupport (α:ℝ×S→ℝ) ⊆ paramInclusion '' relativeLocalPatch f p idx ψ ε r δ σ) :
    ContMDiff augModel augModel.tangent ∞
      (fun z => (⟨z,α (paramInclusion z) • localParameterVelocity idx ψ ε z⟩ :
        TangentBundle augModel (ℝ × I (S := S)))) := by
  let U := relativeLocalPatch f p idx ψ ε r δ σ
  let a : ℝ × I (S := S) → ℝ := fun z => α (paramInclusion z)
  have hU : IsOpen U := relativeLocalPatch_isOpen f p idx ψ ε r δ σ
  have ha : ContMDiff augModel (𝓘(ℝ)) ∞ a := α.contMDiff.comp paramInclusion_contMDiff
  have hSuppA : tsupport a ⊆ paramInclusion ⁻¹' tsupport (α:ℝ×S→ℝ) := by
    apply closure_minimal
    · intro z hz
      exact subset_closure hz
    · exact (isClosed_tsupport _).preimage paramInclusion_contMDiff.continuous
  have hAU : tsupport a ⊆ U := by
    intro z hz
    obtain ⟨w,hw,he⟩ := hSupp (hSuppA hz)
    have hwz : w = z := paramInclusion_isOpenEmbedding.isEmbedding.injective he
    exact hwz ▸ hw
  have hLocal : ContMDiffOn augModel augModel.tangent ∞
      (fun z => (⟨z,localParameterVelocity idx ψ ε z⟩ :
        TangentBundle augModel (ℝ × I (S := S)))) U := by
    intro z hz
    have hTime : z.1 ∈ Ioo (-1/4:ℝ) (5/4) := by
      constructor <;> linarith [hz.1.1.1.1,hz.1.1.1.2]
    exact (localParameterVelocity_contMDiffAt idx ψ hSigned.1.2.2.2.1 hSigned.1.2.2.2.2.1
      hSigned.2.1 z hz.1.1.2.1 hTime).contMDiffWithinAt
  exact ContMDiffOn.smul_section_of_tsupport ha.contMDiffOn hU hAU hLocal
omit [T2Space S] [CompactSpace S] in
/-- The literal generated relative vertical blend is globally JOINT native∞
and clock0. Local junk is killed by the TRUE α zero germ, and the exterior
lift is the canonical product tangent lift of the SAME actual Vext. -/
theorem relativeVerticalField_contMDiff_and_clock_zero
    (M : Scalar (S := S)) (f : Scalar (S := S)) (p : I (S := S)) (idx : Fin 3)
    (ψ : OpenPartialHomeomorph (I (S := S)) Plane) (ε r δ σ : ℝ)
    (hSigned : SignedChart f p idx ψ ε r) (hσ : 0 < σ) (hσSmall : σ < 1/8)
    (α : ParamScalar (S := S)) (χe : Scalar (S := S))
    (hSupp : tsupport (α:ℝ×S→ℝ) ⊆ paramInclusion '' relativeLocalPatch f p idx ψ ε r δ σ)
    (R : ParamSection (S := S))
    (hR : ContMDiff augModel augModel.tangent ∞
      (fun z => (⟨z,R z⟩ : TangentBundle augModel (ℝ × I (S := S)))))
    (hR0 : ∀ z, (R z).1 = 0)
    (V : (q:I (S := S)) → TangentSpace ordinaryModel q)
    (hV : ContMDiff ordinaryModel ordinaryModel.tangent ∞
      (fun q => (⟨q,V q⟩ : TangentBundle ordinaryModel (I (S := S))))) :
    ContMDiff augModel augModel.tangent ∞
      (fun z => (⟨z,relativeVerticalField M idx ψ ε α χe R V z⟩ :
        TangentBundle augModel (ℝ × I (S := S)))) ∧
      (∀ z, (relativeVerticalField M idx ψ ε α χe R V z).1 = 0) := by
  let a : ℝ × I (S := S) → ℝ := fun z => α (paramInclusion z)
  let χ : ℝ × I (S := S) → ℝ := fun z => χe (z.2:S)
  let B : ℝ × I (S := S) → ℝ := fun z => M (z.2:S)-2*ε
  have ha : ContMDiff augModel (𝓘(ℝ)) ∞ a := α.contMDiff.comp paramInclusion_contMDiff
  have hχ : ContMDiff augModel (𝓘(ℝ)) ∞ χ :=
    χe.contMDiff.comp (interior_inclusion_contMDiff.comp contMDiff_snd)
  have hB : ContMDiff augModel (𝓘(ℝ)) ∞ B :=
    (M.contMDiff.comp (interior_inclusion_contMDiff.comp contMDiff_snd)).sub contMDiff_const
  have hLocal := actual_alpha_weighted_local_section_contMDiff f p idx ψ ε r δ σ
    hSigned hσ hσSmall α hSupp
  have hScale : ContMDiff augModel (𝓘(ℝ)) ∞ (fun _ : ℝ × I (S := S) => -2*ε) := contMDiff_const
  have hOne : ContMDiff augModel (𝓘(ℝ)) ∞ (fun _ : ℝ × I (S := S) => (1:ℝ)) := contMDiff_const
  have hExt := hχ.smul_section (hScale.smul_section (liftSpatialField_contMDiff V hV))
  have hReg := (hOne.sub hχ).smul_section (hB.smul_section hR)
  have hOther := (hOne.sub ha).smul_section (hExt.add_section hReg)
  have hAll := hLocal.add_section hOther
  refine ⟨hAll,?_⟩
  intro z
  have hAL0 : a z • (localParameterVelocity idx ψ ε z).1 = 0 := by
    by_cases h0 : a z = 0
    · rw [h0,zero_smul]
    · have hSuppPoint : paramInclusion z ∈ tsupport (α:ℝ×S→ℝ) := subset_closure h0
      obtain ⟨w,hw,he⟩ := hSupp hSuppPoint
      have hwz : w = z := paramInclusion_isOpenEmbedding.isEmbedding.injective he
      have hzSource : z.2 ∈ ψ.source := by simpa only [hwz] using hw.1.1.2.1
      rw [localParameterVelocity_clock_zero idx ψ hSigned.1.2.2.2.1
        hSigned.1.2.2.2.2.1 ε z hzSource,smul_zero]
  change a z • (localParameterVelocity idx ψ ε z).1 +
    (1-a z) • (χ z • ((-2*ε) • (liftSpatialField V z).1) +
      (1-χ z) • (B z • (R z).1)) = 0
  rw [hAL0,liftSpatialField_clock,hR0]
  simp only [smul_zero,add_zero]

omit [T2Space S] [CompactSpace S] in
/-- β and ω are the ACTUAL generated cutoffs. Clock1 is added only AFTER
proving the SAME weighted vertical field joint∞/clock0. -/
theorem actualRelativeSpatialField_clockField_contMDiff
    (f M : Scalar (S := S)) (p : I (S := S)) (idx : Fin 3)
    (ψ : OpenPartialHomeomorph (I (S := S)) Plane) (ε r δ σ : ℝ)
    (hSigned : SignedChart f p idx ψ ε r) (hσ : 0 < σ) (hσSmall : σ < 1/8)
    (α : ParamScalar (S := S)) (χe : Scalar (S := S))
    (hSupp : tsupport (α:ℝ×S→ℝ) ⊆ paramInclusion '' relativeLocalPatch f p idx ψ ε r δ σ)
    (R : ParamSection (S := S))
    (hR : ContMDiff augModel augModel.tangent ∞
      (fun z => (⟨z,R z⟩ : TangentBundle augModel (ℝ × I (S := S)))))
    (hR0 : ∀ z, (R z).1 = 0)
    (V : (q:I (S := S)) → TangentSpace ordinaryModel q)
    (hV : ContMDiff ordinaryModel ordinaryModel.tangent ∞
      (fun q => (⟨q,V q⟩ : TangentBundle ordinaryModel (I (S := S))))) :
    ContMDiff augModel augModel.tangent ∞
      (fun z => (⟨z,clockField (actualRelativeSpatialField f M p idx ψ ε δ σ α χe R V) z⟩ :
        TangentBundle augModel (ℝ × I (S := S)))) := by
  obtain ⟨hAll,h0⟩ := relativeVerticalField_contMDiff_and_clock_zero M f p idx ψ ε r δ σ
    hSigned hσ hσSmall α χe hSupp R hR hR0 V hV
  let b : ℝ × I (S := S) → ℝ := fun z =>
    relativeTimeCutoff σ z.1*valueCutoff (f (p:S)-ε) δ (f (z.2:S))
  have hb : ContMDiff augModel (𝓘(ℝ)) ∞ b :=
    ((relativeTimeCutoff_contDiff σ).contMDiff.comp contMDiff_fst).mul
      ((valueCutoff_contDiff (f (p:S)-ε) δ).contMDiff.comp
        (f.contMDiff.comp (interior_inclusion_contMDiff.comp contMDiff_snd)))
  have hWeighted := hb.smul_section hAll
  have hAdd := baseClockField_contMDiff.add_section hWeighted
  have hEq : baseClockField + b • relativeVerticalField M idx ψ ε α χe R V =
      clockField (actualRelativeSpatialField f M p idx ψ ε δ σ α χe R V) := by
    funext z
    apply Prod.ext
    · change (1:ℝ)+b z • (relativeVerticalField M idx ψ ε α χe R V z).1 = (1:ℝ)
      rw [h0 z,smul_zero,add_zero]
    · change 0+b z • (relativeVerticalField M idx ψ ε α χe R V z).2 = _
      rw [zero_add]
      rfl
  rw [hEq] at hAdd
  exact hAdd
omit [T2Space S] [CompactSpace S] in
/-- Compact parameter supports are pulled back through the ACTUAL open
embedding, and their actual native spatial projections give uniform Kspace.
No compactness of ℝ×I or of the augmented full trajectory is assumed. -/
theorem actualRelativeSpatialField_compact_spatial_support
    (f M : Scalar (S := S)) (p : I (S := S)) (idx : Fin 3)
    (ψ : OpenPartialHomeomorph (I (S := S)) Plane) (ε r δ σ : ℝ)
    (α : ParamScalar (S := S)) (χe : Scalar (S := S))
    (hαK : IsCompact (tsupport (α:ℝ×S→ℝ)))
    (hSupp : tsupport (α:ℝ×S→ℝ) ⊆ paramInclusion '' relativeLocalPatch f p idx ψ ε r δ σ)
    (R : ParamSection (S := S)) (Kparam : Set (ℝ × I (S := S))) (hKparam : IsCompact Kparam)
    (hRZero : ∀ z ∉ Kparam, R z = 0)
    (V : (q:I (S := S)) → TangentSpace ordinaryModel q)
    (Kext : Set (I (S := S))) (hKext : IsCompact Kext) (hVZero : ∀ q ∉ Kext, V q = 0) :
    ∃ Kspace : Set (I (S := S)), IsCompact Kspace ∧
      ∀ t : ℝ, ∀ q ∉ Kspace, actualRelativeSpatialField f M p idx ψ ε δ σ α χe R V (t,q) = 0 := by
  let Kα : Set (ℝ × I (S := S)) := paramInclusion ⁻¹' tsupport (α:ℝ×S→ℝ)
  have hRange : tsupport (α:ℝ×S→ℝ) ⊆ range (paramInclusion (S := S)) := by
    intro z hz
    obtain ⟨w,hw,he⟩ := hSupp hz
    exact ⟨w,he⟩
  have hKα : IsCompact Kα :=
    paramInclusion_isOpenEmbedding.isEmbedding.isInducing.isCompact_preimage' hαK hRange
  let Kspace := (Prod.snd '' Kα) ∪ (Prod.snd '' Kparam) ∪ Kext
  have hKspace : IsCompact Kspace :=
    ((hKα.image continuous_snd).union (hKparam.image continuous_snd)).union hKext
  refine ⟨Kspace,hKspace,?_⟩
  intro t q hq
  have hqα : q ∉ Prod.snd '' Kα := fun h => hq (Or.inl (Or.inl h))
  have hqR : q ∉ Prod.snd '' Kparam := fun h => hq (Or.inl (Or.inr h))
  have hqV : q ∉ Kext := fun h => hq (Or.inr h)
  have hα0 : α (paramInclusion (t,q)) = 0 := by
    apply image_eq_zero_of_notMem_tsupport
    intro hz
    exact hqα ⟨(t,q),hz,rfl⟩
  have hR0 : R (t,q) = 0 := hRZero (t,q) (fun hz => hqR ⟨(t,q),hz,rfl⟩)
  have hV0 : V q = 0 := hVZero q hqV
  have hLift0 : liftSpatialField V (t,q) = 0 := by
    apply Prod.ext <;> simp only [liftSpatialField,hV0,Prod.fst_zero,Prod.snd_zero]
  simp only [actualRelativeSpatialField,relativeVerticalField,hα0,hR0,hLift0,
    sub_zero,zero_smul,smul_zero,add_zero,Prod.snd_zero]

omit [T2Space S] [CompactSpace S] in
/-- The SAME actual W is pointwise zero on the ORIGINAL deeper threshold at
EVERY real clock. The entire lower level set is not asserted stationary. -/
theorem actualRelativeSpatialField_deep_zero (f M : Scalar (S := S)) (p : I (S := S))
    (idx : Fin 3) (ψ : OpenPartialHomeomorph (I (S := S)) Plane) (ε δ σ : ℝ)
    (hδ : 0 < δ) (α : ParamScalar (S := S)) (χe : Scalar (S := S))
    (R : ParamSection (S := S)) (V : (q:I (S := S)) → TangentSpace ordinaryModel q)
    (q : I (S := S)) (hq : f (q:S) ≤ f (p:S)-ε-δ) (t : ℝ) :
    actualRelativeSpatialField f M p idx ψ ε δ σ α χe R V (t,q) = 0 := by
  simp only [actualRelativeSpatialField,valueCutoff_zero hδ hq,mul_zero,zero_smul]

omit [CompactSpace S] in
/-- Generated W's genuine all-time native flow fixes exactly every supplied
original deeper point for BOTH clocks, using SAME-field uniqueness. -/
theorem actualRelativeSpatialField_deep_step_identity
    (f M : Scalar (S := S)) (p : I (S := S)) (idx : Fin 3)
    (ψ : OpenPartialHomeomorph (I (S := S)) Plane) (ε δ σ : ℝ) (hδ : 0 < δ)
    (α : ParamScalar (S := S)) (χe : Scalar (S := S))
    (R : ParamSection (S := S)) (V : (q:I (S := S)) → TangentSpace ordinaryModel q)
    (K : Set (I (S := S))) (hK : IsCompact K)
    (hZero : ∀ t : ℝ, ∀ q ∉ K, actualRelativeSpatialField f M p idx ψ ε δ σ α χe R V (t,q) = 0)
    (hW : ContMDiff augModel augModel.tangent ∞
      (fun z => (⟨z,clockField (actualRelativeSpatialField f M p idx ψ ε δ σ α χe R V) z⟩ :
        TangentBundle augModel (ℝ × I (S := S)))))
    (q : I (S := S)) (hq : f (q:S) ≤ f (p:S)-ε-δ) (a b : ℝ) :
    step (actualRelativeSpatialField f M p idx ψ ε δ σ α χe R V) a b q = q :=
  step_fixed_of_spatial_zero _ hW K hK hZero q
    (actualRelativeSpatialField_deep_zero f M p idx ψ ε δ σ hδ α χe R V q hq) a b
omit [IsManifold boundaryModel ∞ S] [T2Space S] [CompactSpace S] in
/-- The literal χ profile is globally smooth; this gives genuine zero/one
GERMS inside its strict plateau patches. -/
theorem actual_chi_contDiff : ContDiff ℝ ∞ χ :=
  contDiff_const.sub (Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const))

omit [IsManifold boundaryModel ∞ S] [T2Space S] [CompactSpace S] in
/-- The literal model error is joint smooth on the real normed product.
This scalar smoothness alone never normalizes the full joint derivative. -/
theorem modelLevelError_contDiff (idx : Fin 3) {ε : ℝ} (hε : 0 < ε) (r : ℝ) :
    ContDiff ℝ ∞ (modelLevelError idx ε r) := by
  have hU : ContDiff ℝ ∞ (fun w:ℝ×Plane => w.2 0) :=
    (SurfaceRegularLevelAtlas.coordinateCovector 0).contDiff.comp contDiff_snd
  have hV : ContDiff ℝ ∞ (fun w:ℝ×Plane => w.2 1) :=
    (SurfaceRegularLevelAtlas.coordinateCovector 1).contDiff.comp contDiff_snd
  have hN : ContDiff ℝ ∞ (fun w:ℝ×Plane => ‖w.2‖^2) := (contDiff_norm_sq ℝ).comp contDiff_snd
  have hB : ContDiff ℝ ∞ (fun w:ℝ×Plane => B ε (w.2 0)) :=
    (smoothMax_contract (ε/4) (by positivity)).1.comp ((hU.pow 2 |>.sub contDiff_const).prodMk contDiff_const)
  have hμ : ContDiff ℝ ∞ (fun w:ℝ×Plane => μ ε (w.2 0^2)) :=
    hB.sub (hU.pow 2 |>.sub contDiff_const)
  have hQ : ContDiff ℝ ∞ (fun w:ℝ×Plane => Q idx w.2) := by
    fin_cases idx
    · exact (hU.pow 2).add (hV.pow 2)
    · exact (hU.pow 2).neg.add (hV.pow 2)
    · exact (hU.pow 2).neg.sub (hV.pow 2)
  have hM : ContDiff ℝ ∞ (fun w:ℝ×Plane => modelBump idx ε r w.2) := by
    by_cases hidx : idx.val = 1
    · simp only [modelBump,hidx,ite_true]
      exact hμ.mul (actual_chi_contDiff.comp ((hV.pow 2).div_const (9*ε)))
    · simp only [modelBump,hidx,ite_false]
      exact contDiff_const.mul (actual_chi_contDiff.comp (hN.div_const (r^2)))
  exact (hQ.sub (contDiff_fst.mul hM)).sub
    (contDiff_const.sub (contDiff_const.mul contDiff_fst))

omit [IsManifold boundaryModel ∞ S] [T2Space S] [CompactSpace S] in
/-- Local coefficient smoothness is asserted ONLY on the true quarter patch
and actual wide time. The cap denominator is actually nonzero there. -/
theorem modelLocalCoefficient_contDiffAt (idx : Fin 3) {ε r : ℝ}
    (hε : 0 < ε) (hr : 0 < r) (z : ℝ × Plane)
    (ht : z.1 ∈ Ioo (-1/4:ℝ) (5/4)) (hz : ‖z.2‖ < r/4) :
    ContDiffAt ℝ ∞ (modelLocalCoefficient idx ε r) z := by
  have hU : ContDiff ℝ ∞ (fun w:ℝ×Plane => w.2 0) :=
    (SurfaceRegularLevelAtlas.coordinateCovector 0).contDiff.comp contDiff_snd
  have hB : ContDiff ℝ ∞ (fun w:ℝ×Plane => B ε (w.2 0)) :=
    (smoothMax_contract (ε/4) (by positivity)).1.comp ((hU.pow 2 |>.sub contDiff_const).prodMk contDiff_const)
  have hμ : ContDiff ℝ ∞ (fun w:ℝ×Plane => μ ε (w.2 0^2)) :=
    hB.sub (hU.pow 2 |>.sub contDiff_const)
  have hBt : ContDiff ℝ ∞ (fun w:ℝ×Plane => Bt ε w.1 (w.2 0)) :=
    ((contDiff_const.sub contDiff_fst).mul (hU.pow 2 |>.add contDiff_const)).add (contDiff_fst.mul hB)
  fin_cases idx
  · change ContDiffAt ℝ ∞ (fun w:ℝ×Plane => (1+w.1)⁻¹) z
    exact (contDiffAt_const.add contDiffAt_fst).inv (by dsimp; linarith [ht.1])
  · change ContDiffAt ℝ ∞ (fun w:ℝ×Plane => -(2*ε-μ ε (w.2 0^2))/Bt ε w.1 (w.2 0)) z
    have hBtPos : 0 < Bt ε z.1 (z.2 0) := by
      have hBound := (Bt_bounds ε hε (⟨z.1,ht⟩:Time) (z.2 0)).1
      linarith
    exact (contDiffAt_const.sub hμ.contDiffAt).neg.div hBt.contDiffAt (ne_of_gt hBtPos)
  · change ContDiffAt ℝ ∞ (fun w:ℝ×Plane =>
      (2*ε-modelBump 2 ε r w.2)/modelLevelError 2 ε r w) z
    have hχ : χ (‖z.2‖^2/r^2) = 1 := χ_one ((div_le_iff₀ (sq_pos_of_pos hr)).mpr
      (by nlinarith [norm_nonneg z.2]))
    have hQ : Q 2 z.2 = -‖z.2‖^2 := by rw [actual_plane_norm_sq]; simp [Q]; ring
    have hρ : modelLevelError 2 ε r z = -‖z.2‖^2-ε*(1+z.1) := by
      have hM : modelBump 2 ε r z.2 = 3*ε := by simp [modelBump,hχ]
      simp only [modelLevelError,hM,hQ]
      ring
    have hρ0 : modelLevelError 2 ε r z ≠ 0 := by rw [hρ]; nlinarith [sq_nonneg ‖z.2‖,ht.1]
    have hM : ContDiff ℝ ∞ (fun w:ℝ×Plane => modelBump 2 ε r w.2) := by
      have hN : ContDiff ℝ ∞ (fun w:ℝ×Plane => ‖w.2‖^2) := (contDiff_norm_sq ℝ).comp contDiff_snd
      exact contDiff_const.mul (actual_chi_contDiff.comp (hN.div_const (r^2)))
    exact (contDiffAt_const.sub hM.contDiffAt).div (modelLevelError_contDiff 2 hε r).contDiffAt hρ0
/-- Actual local coefficient in the SAME ψ, with junk only off its source. -/
def relativeLocalCoefficient (idx : Fin 3)
    (ψ : OpenPartialHomeomorph (I (S := S)) Plane) (ε r : ℝ) (z : ℝ × I (S := S)) : ℝ :=
  modelLocalCoefficient idx ε r (criticalParameterChart ψ z)

def actualRelativeCoefficient (α : ParamScalar (S := S)) (idx : Fin 3)
    (ψ : OpenPartialHomeomorph (I (S := S)) Plane) (ε r : ℝ) (z : ℝ × I (S := S)) : ℝ :=
  α (paramInclusion z)*relativeLocalCoefficient idx ψ ε r z

omit [T2Space S] [CompactSpace S] in
/-- The unweighted coefficient is joint∞ ONLY on the true local patch;
in particular the cap inverse is not extended across a zero denominator. -/
theorem relativeLocalCoefficient_contMDiffOn (f : Scalar (S := S)) (p : I (S := S))
    (idx : Fin 3) (ψ : OpenPartialHomeomorph (I (S := S)) Plane) (ε r δ σ : ℝ)
    (hSigned : SignedChart f p idx ψ ε r) (hσSmall : σ < 1/8) :
    ContMDiffOn augModel (𝓘(ℝ)) ∞ (relativeLocalCoefficient idx ψ ε r)
      (relativeLocalPatch f p idx ψ ε r δ σ) := by
  intro z hz
  have hTime : z.1 ∈ Ioo (-1/4:ℝ) (5/4) := by
    constructor <;> linarith [hz.1.1.1.1,hz.1.1.1.2]
  have hNorm : ‖ψ z.2‖ < r/4 := by
    have hBall : ψ z.2 ∈ Metric.ball 0 (r/4) := hz.1.1.2.2
    simpa only [Metric.mem_ball,dist_zero_right] using hBall
  have hModel := modelLocalCoefficient_contDiffAt idx hSigned.2.1 hSigned.1.2.2.2.2.2.2.2.1
    (criticalParameterChart ψ z) hTime hNorm
  exact (hModel.contMDiffAt.comp z
    (criticalParameterChart_contMDiffAt ψ hSigned.1.2.2.2.1 z hz.1.1.2.1)).contMDiffWithinAt

omit [T2Space S] [CompactSpace S] in
/-- The EFFECTIVE coefficient αA is actually zero-extended before use in
closed-time linear ODE uniqueness. It is globally joint native∞/continuous. -/
theorem actualRelativeCoefficient_contMDiff (f : Scalar (S := S)) (p : I (S := S))
    (idx : Fin 3) (ψ : OpenPartialHomeomorph (I (S := S)) Plane) (ε r δ σ : ℝ)
    (hSigned : SignedChart f p idx ψ ε r) (hσSmall : σ < 1/8)
    (α : ParamScalar (S := S))
    (hSupp : tsupport (α:ℝ×S→ℝ) ⊆ paramInclusion '' relativeLocalPatch f p idx ψ ε r δ σ) :
    ContMDiff augModel (𝓘(ℝ)) ∞ (actualRelativeCoefficient α idx ψ ε r) := by
  let a : ℝ × I (S := S) → ℝ := fun z => α (paramInclusion z)
  have ha : ContMDiff augModel (𝓘(ℝ)) ∞ a := α.contMDiff.comp paramInclusion_contMDiff
  have hTsupp : tsupport a ⊆ paramInclusion ⁻¹' tsupport (α:ℝ×S→ℝ) := by
    apply closure_minimal
    · intro z hz; exact subset_closure hz
    · exact (isClosed_tsupport _).preimage paramInclusion_contMDiff.continuous
  have hU : tsupport a ⊆ relativeLocalPatch f p idx ψ ε r δ σ := by
    intro z hz
    obtain ⟨w,hw,he⟩ := hSupp (hTsupp hz)
    have hwz : w = z := paramInclusion_isOpenEmbedding.isEmbedding.injective he
    exact hwz ▸ hw
  exact weighted_native_coefficient_contMDiff a (relativeLocalCoefficient idx ψ ε r) ha
    _ (relativeLocalPatch_isOpen f p idx ψ ε r δ σ) hU
    (relativeLocalCoefficient_contMDiffOn f p idx ψ ε r δ σ hSigned hσSmall)
/-- Factories internally generate α and R and the LITERAL relative W, its
uniform compact Kspace and whole native all-time flow. This is the field
and completeness gate, not yet the unfinished zero/sign/matching principal. -/
theorem exists_actual_relative_field_whole_flow (f : Scalar (S := S))
    (hBoundary : ∀ q:S, boundaryModel.IsBoundaryPoint q → f q = 1)
    (p : I (S := S)) (idx : Fin 3) (ψ : OpenPartialHomeomorph (I (S := S)) Plane)
    (ε r : ℝ) (hSigned : SignedChart f p idx ψ ε r) (M : Scalar (S := S))
    (Φ : Time → OpenPartialHomeomorph (I (S := S)) (I (S := S)))
    (hMod : Modification f p idx ψ ε r M Φ) (η : ℝ) (Next Kext : Set (I (S := S)))
    (Vext : (q:I (S := S)) → TangentSpace ordinaryModel q) (τext : ℝ)
    (χext : Scalar (S := S)) (Oext : Set S)
    (hCoarse : CoarseExteriorData f p ψ r η Next Kext Vext τext χext Oext)
    {δ σ : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hσSmall : σ < 1/8) :
    ∃ (α : ParamScalar (S := S)) (Oα : Set (ℝ × S))
      (N Kparam : Set (ℝ × I (S := S))) (R : ParamSection (S := S)) (Kspace : Set (I (S := S))),
      IsOpen Oα ∧ paramInclusion '' actualCellTrace idx ψ ε Φ ⊆ Oα ∧
      (∀ z ∈ Oα, α z = 1) ∧ (∀ z, 0 ≤ α z ∧ α z ≤ 1) ∧
      IsCompact (tsupport (α:ℝ×S→ℝ)) ∧
      tsupport (α:ℝ×S→ℝ) ⊆ paramInclusion '' relativeLocalPatch f p idx ψ ε r δ σ ∧
      IsOpen N ∧ paramInclusion ⁻¹' zeroSet (criticalLevelError f p ε M) (-3*σ/4) (1+3*σ/4) ⊆ N ∧
      IsCompact Kparam ∧ (∀ z ∉ Kparam, R z = 0) ∧
      ContMDiff augModel augModel.tangent ∞
        (fun z => (⟨z,R z⟩ : TangentBundle augModel (ℝ × I (S := S)))) ∧
      (∀ z, (R z).1 = 0) ∧ (∀ z ∈ N, spatialD (criticalLevelError f p ε M) z (R z).2 = 1) ∧
      let W := actualRelativeSpatialField f M p idx ψ ε δ σ α χext R Vext
      IsCompact Kspace ∧ (∀ t : ℝ, ∀ q ∉ Kspace, W (t,q) = 0) ∧
      ContMDiff augModel augModel.tangent ∞
        (fun z => (⟨z,clockField W z⟩ : TangentBundle augModel (ℝ × I (S := S)))) ∧
      (∀ z : ℝ × I (S := S), maximalIntegralCurveInterval (clockField W) z = univ) ∧
      ContMDiff (augModel.prod (𝓘(ℝ))) augModel ∞ (augFlow W) ∧
      (∀ a b : ℝ, ∃ e : Diffeomorph ordinaryModel ordinaryModel (I (S := S)) (I (S := S)) ∞,
        (e:I (S := S)→I (S := S)) = step W a b ∧ (e.symm:I (S := S)→I (S := S)) = step W b a) ∧
      (∀ q:I (S := S), f (q:S) ≤ f (p:S)-ε-δ → ∀ a b : ℝ, step W a b q = q) := by
  obtain ⟨α,Oα,hOα,hTrace,hα1,hBounds,hαCompact,hαSupp⟩ :=
    exists_actual_relative_alpha f p idx ψ ε r hSigned M Φ hMod hδ hσ
  obtain ⟨N,Kparam,R,hN,hCover,hKparam,hRZero,hR,hR0,hNormalize⟩ :=
    exists_actual_critical_parameter_right_inverse f hBoundary p idx ψ ε r hSigned M Φ hMod hσ hσSmall
  rcases hCoarse with ⟨hη,hBelow,hGap,hNext,hKext,hVzero,hV,hRegCover,hVnorm,hτ,hTube,
    hOext,hExtTrace,hχ1,hχBounds,hχCompact,hχSupp⟩
  obtain ⟨Kspace,hKspace,hWzero⟩ := actualRelativeSpatialField_compact_spatial_support
    f M p idx ψ ε r δ σ α χext hαCompact hαSupp R Kparam hKparam hRZero Vext Kext hKext hVzero
  let W := actualRelativeSpatialField f M p idx ψ ε δ σ α χext R Vext
  have hW := actualRelativeSpatialField_clockField_contMDiff f M p idx ψ ε r δ σ
    hSigned hσ hσSmall α χext hαSupp R hR hR0 Vext hV
  have hAll := compact_spatial_support_augmented_flow W hW Kspace hKspace hWzero
  refine ⟨α,Oα,N,Kparam,R,Kspace,hOα,hTrace,hα1,hBounds,hαCompact,hαSupp,
    hN,hCover,hKparam,hRZero,hR,hR0,hNormalize,hKspace,hWzero,hW,hAll.1,hAll.2.2.1,?_,?_⟩
  · intro a b
    exact ⟨stepDiffeomorph W hW Kspace hKspace hWzero a b,rfl,rfl⟩
  · intro q hq a b
    exact actualRelativeSpatialField_deep_step_identity f M p idx ψ ε δ σ hδ α χext R Vext
      Kspace hKspace hWzero hW q hq a b
omit [T2Space S] [CompactSpace S] in
/-- A genuine original-open α plateau around the ACTUAL compact trace gives
an open whole-cell matching source and a real extra time buffer. Only weak
open source/β/ω/χ guards, never unit-time numerical bounds, are extended. -/
theorem exists_actual_matching_source_buffer (f : Scalar (S := S)) (p : I (S := S))
    (idx : Fin 3) (ψ : OpenPartialHomeomorph (I (S := S)) Plane) (ε r δ σ : ℝ)
    (hSigned : SignedChart f p idx ψ ε r) (M : Scalar (S := S))
    (Φ : Time → OpenPartialHomeomorph (I (S := S)) (I (S := S)))
    (hMod : Modification f p idx ψ ε r M Φ) (hσ : 0 < σ) (_hσSmall : σ < 1/8)
    (α : ParamScalar (S := S)) (O : Set (ℝ × S)) (hO : IsOpen O)
    (hTrace : paramInclusion '' actualCellTrace idx ψ ε Φ ⊆ O)
    (hOne : ∀ z ∈ O, α z = 1)
    (hSupp : tsupport (α:ℝ×S→ℝ) ⊆ paramInclusion '' relativeLocalPatch f p idx ψ ε r δ σ) :
    ∃ (P0 : Set (I (S := S))) (ζ : ℝ), IsOpen P0 ∧ cellPreimages idx ψ ε ⊆ P0 ∧
      P0 ⊆ port ψ r ∧ 0 < ζ ∧ ζ < σ/2 ∧
      ∀ q ∈ P0, ∀ t : ℝ, ∀ _ht : t ∈ Ioo (-ζ) (1+ζ),
        ∃ T : Time, (T:ℝ) = t ∧ α (t,(Φ T q:S)) = 1 ∧
          (t,Φ T q) ∈ relativeLocalPatch f p idx ψ ε r δ σ := by
  obtain ⟨hC,hCport,_⟩ := actual_cellPreimages_compact_and_port f p idx ψ ε r hSigned
  have hForward := hMod.2.2.2.2.2.2.2.2.2.2.2.1
  let F : Time × I (S := S) → ℝ × S := fun z => ((z.1:ℝ),(Φ z.1 z.2:S))
  let D : Set (Time × I (S := S)) := univ ×ˢ port ψ r
  have hD : IsOpen D := isOpen_univ.prod (ψ.isOpen_inter_preimage Metric.isOpen_ball)
  have hF : ContinuousOn F D :=
    (continuous_subtype_val.comp continuous_fst).continuousOn.prodMk
      (continuous_subtype_val.comp_continuousOn hForward.continuousOn)
  let N := D ∩ F ⁻¹' O
  have hN : IsOpen N := hF.isOpen_inter_preimage hD hO
  let Ctime := range closedClockToTime
  have hCtime : IsCompact Ctime := by
    simpa only [image_univ] using
      (isCompact_univ : IsCompact (univ:Set ClosedClock)).image closedClockToTime_continuous
  have hCover : Ctime ×ˢ cellPreimages idx ψ ε ⊆ N := by
    rintro ⟨T,q⟩ ⟨⟨t,rfl⟩,hq⟩
    refine ⟨⟨mem_univ _,hCport hq⟩,?_⟩
    apply hTrace
    refine ⟨((t:ℝ),Φ (closedClockToTime t) q),?_,rfl⟩
    exact ⟨(t,q),⟨mem_univ _,hq⟩,rfl⟩
  obtain ⟨u,P0,hu,hP0,hCtu,hCP0,hTube⟩ := generalized_tube_lemma hCtime hC hN hCover
  have hZeroTime : closedClockToTime ⟨0,by norm_num⟩ ∈ Ctime := ⟨⟨0,by norm_num⟩,rfl⟩
  have hPport : P0 ⊆ port ψ r := by
    intro q hq
    have hAt : (closedClockToTime ⟨0,by norm_num⟩,q) ∈ N :=
      hTube ⟨hCtu hZeroTime,hq⟩
    exact hAt.1.2
  let Uold := (Subtype.val : Time → ℝ) '' u
  have hUold : IsOpen Uold := timeOpen.isOpen.isOpenEmbedding_subtypeVal.isOpenMap _ hu
  have h01 : Icc (0:ℝ) 1 ⊆ Uold := by
    intro t ht
    exact ⟨closedClockToTime ⟨t,ht⟩,hCtu ⟨⟨t,ht⟩,rfl⟩,rfl⟩
  obtain ⟨r0,hr0,hBall0⟩ := Metric.mem_nhds_iff.mp (hUold.mem_nhds (h01 (by norm_num : (0:ℝ) ∈ Icc 0 1)))
  obtain ⟨r1,hr1,hBall1⟩ := Metric.mem_nhds_iff.mp (hUold.mem_nhds (h01 (by norm_num : (1:ℝ) ∈ Icc 0 1)))
  let ζ := min r0 (min r1 (σ/2))/4
  have hζ : 0 < ζ := by dsimp [ζ]; positivity
  have hζr0 : ζ < r0 := by dsimp [ζ]; linarith [min_le_left r0 (min r1 (σ/2))]
  have hζr1 : ζ < r1 := by
    have h := (min_le_right r0 (min r1 (σ/2))).trans (min_le_left r1 (σ/2))
    dsimp [ζ]; linarith
  have hζσ : ζ < σ/2 := by
    have h := (min_le_right r0 (min r1 (σ/2))).trans (min_le_right r1 (σ/2))
    dsimp [ζ]; linarith
  have hExtU : Ioo (-ζ) (1+ζ) ⊆ Uold := by
    intro t ht
    by_cases h0 : t < 0
    · apply hBall0
      rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_lt]
      exact ⟨by linarith [ht.1],by linarith⟩
    · by_cases h1 : 1 < t
      · apply hBall1
        rw [Metric.mem_ball,Real.dist_eq,abs_lt]
        exact ⟨by linarith,by linarith [ht.2]⟩
      · exact h01 ⟨le_of_not_gt h0,le_of_not_gt h1⟩
  refine ⟨P0,ζ,hP0,hCP0,hPport,hζ,hζσ,?_⟩
  intro q hq t ht
  obtain ⟨T,hTu,hT⟩ := hExtU ht
  have hTo : F (T,q) ∈ O := (hTube ⟨hTu,hq⟩).2
  have hA : α (t,(Φ T q:S)) = 1 := by
    have h := hOne (F (T,q)) hTo
    simpa only [F,hT] using h
  have hAne : α (t,(Φ T q:S)) ≠ 0 := by rw [hA]; norm_num
  obtain ⟨z,hz,he⟩ := hSupp (subset_closure hAne)
  have hzEq : z = (t,Φ T q) := paramInclusion_isOpenEmbedding.isEmbedding.injective he
  exact ⟨T,hT,hA,hzEq ▸ hz⟩
/-- Polynomial level error on the actual open cutoff plateaux. -/
def plateauLevelError (idx : Fin 3) (ε : ℝ) (z : ℝ × Plane) : ℝ :=
  if idx.val = 0 then ‖z.2‖^2-ε*(1+z.1)
  else if idx.val = 1 then z.2 1^2-Bt ε z.1 (z.2 0)
  else -‖z.2‖^2-ε*(1+z.1)

omit [IsManifold boundaryModel ∞ S] [T2Space S] [CompactSpace S] in
/-- This equality needs the actual radial or saddle plateau; it is not a
claim on arbitrary points of the plane or on arbitrary cutoffs. -/
theorem actual_model_error_on_plateau (idx : Fin 3) {ε r : ℝ}
    (hε : 0 < ε) (hr : 0 < r) (z : ℝ×Plane) (hz : ‖z.2‖ < r/4)
    (hv : idx.val = 1 → z.2 1^2 < 9*ε) :
    modelLevelError idx ε r z = plateauLevelError idx ε z := by
  have hχr : χ (‖z.2‖^2/r^2) = 1 := χ_one
    ((div_le_iff₀ (sq_pos_of_pos hr)).mpr (by nlinarith [norm_nonneg z.2]))
  fin_cases idx
  · change modelLevelError 0 ε r z = plateauLevelError 0 ε z
    have hQ : Q 0 z.2 = ‖z.2‖^2 := by rw [actual_plane_norm_sq]; simp [Q]
    simp only [modelLevelError,plateauLevelError,Fin.val_zero,ite_true,hQ]
    have hM : modelBump 0 ε r z.2 = 3*ε := by simp [modelBump,hχr]
    rw [hM]; ring
  · change modelLevelError 1 ε r z = plateauLevelError 1 ε z
    have hχv : χ (z.2 1^2/(9*ε)) = 1 :=
      χ_one ((div_le_iff₀ (by positivity : 0 < 9*ε)).mpr (by simpa only [one_mul] using (hv rfl).le))
    have hM : modelBump 1 ε r z.2 = μ ε (z.2 0^2) := by simp [modelBump,hχv]
    simp only [modelLevelError,hM,plateauLevelError]
    change -z.2 0^2+z.2 1^2-z.1*μ ε (z.2 0^2)-(ε-2*ε*z.1) =
      z.2 1^2-Bt ε z.1 (z.2 0)
    rw [Bt,B_eq_add]; ring
  · change modelLevelError 2 ε r z = plateauLevelError 2 ε z
    have hQ : Q 2 z.2 = -‖z.2‖^2 := by rw [actual_plane_norm_sq]; simp [Q]; ring
    have hM : modelBump 2 ε r z.2 = 3*ε := by simp [modelBump,hχr]
    simp only [modelLevelError,hM,hQ,plateauLevelError]
    change -‖z.2‖^2-z.1*(3*ε)-(ε-2*ε*z.1) = -‖z.2‖^2-ε*(1+z.1)
    ring

omit [IsManifold boundaryModel ∞ S] [T2Space S] [CompactSpace S] in
/-- Actual directional calculation for the generated local velocity.
The cap uses its genuinely nonzero signed level error. -/
theorem plateauLevelError_local_velocity_hasDerivAt (idx : Fin 3) {ε r : ℝ}
    (hε : 0 < ε) (hr : 0 < r) (z : ℝ×Plane)
    (ht : z.1 ∈ Ioo (-1/4:ℝ) (5/4)) (hz : ‖z.2‖ < r/4) :
    HasDerivAt (fun s:ℝ => plateauLevelError idx ε
      (z.1+s,z.2+s • modelLocalVelocity idx ε z.1 z.2))
      (modelLocalCoefficient idx ε r z * plateauLevelError idx ε z) 0 := by
  have hT : HasDerivAt (fun s:ℝ => z.1+s) 1 0 := by
    convert! (hasDerivAt_id (0:ℝ)).const_add z.1 using 1
  have hY : HasDerivAt (fun s:ℝ => z.2+s • modelLocalVelocity idx ε z.1 z.2)
      (modelLocalVelocity idx ε z.1 z.2) 0 := by
    convert! (hasDerivAt_const (0:ℝ) z.2).add
      ((hasDerivAt_id (0:ℝ)).smul_const (modelLocalVelocity idx ε z.1 z.2)) using 1
    simp
  have hE : HasDerivAt (fun s:ℝ => ε*(1+(z.1+s))) ε 0 := by
    simpa only [mul_one] using (hT.const_add 1).const_mul ε
  fin_cases idx
  · have hn := hY.norm_sq
    have hs := hn.sub hE
    change HasDerivAt (fun s:ℝ => ‖z.2+s • modelLocalVelocity 0 ε z.1 z.2‖^2-ε*(1+(z.1+s)))
      ((1+z.1)⁻¹*(‖z.2‖^2-ε*(1+z.1))) 0
    convert! hs using 1
    simp only [zero_smul,add_zero,modelLocalVelocity,ite_true,
      real_inner_smul_right,real_inner_self_eq_norm_sq]
    have hD : 1+z.1 ≠ 0 := by linarith [ht.1]
    field_simp [hD]
  · have hU : modelLocalVelocity 1 ε z.1 z.2 0 = 0 := by
      simp [modelLocalVelocity]
    have hV : modelLocalVelocity 1 ε z.1 z.2 1 =
        -(2*ε-μ ε (z.2 0^2))*z.2 1/(2*Bt ε z.1 (z.2 0)) := by
      simp [modelLocalVelocity,actual_pairPlane_one]
    have hLineU : ∀ s:ℝ, (z.2+s • modelLocalVelocity 1 ε z.1 z.2) 0 = z.2 0 := by
      intro s; simp [hU]
    have hLineV : ∀ s:ℝ, (z.2+s • modelLocalVelocity 1 ε z.1 z.2) 1 =
        z.2 1+s*(-(2*ε-μ ε (z.2 0^2))*z.2 1/(2*Bt ε z.1 (z.2 0))) := by
      intro s; simp [hV]
    have hvd := (hasDerivAt_const (0:ℝ) (z.2 1)).add
      ((hasDerivAt_id (0:ℝ)).mul_const (-(2*ε-μ ε (z.2 0^2))*z.2 1/(2*Bt ε z.1 (z.2 0))))
    have hBd := (((hasDerivAt_const (0:ℝ) 1).sub hT).mul_const (z.2 0^2+ε)).add
      (hT.mul_const (B ε (z.2 0)))
    have hs := (hvd.pow 2).sub hBd
    change HasDerivAt (fun s:ℝ => (z.2+s • modelLocalVelocity 1 ε z.1 z.2) 1^2-
      Bt ε (z.1+s) ((z.2+s • modelLocalVelocity 1 ε z.1 z.2) 0))
      (-(2*ε-μ ε (z.2 0^2))/Bt ε z.1 (z.2 0)*(z.2 1^2-Bt ε z.1 (z.2 0))) 0
    simp only [hLineU,hLineV,Bt] at ⊢
    convert! hs using 1
    simp only [Pi.add_apply,id_eq,zero_mul,add_zero,zero_sub]
    have hBt : Bt ε z.1 (z.2 0) ≠ 0 := by
      have h := (Bt_bounds ε hε (⟨z.1,ht⟩:Time) (z.2 0)).1
      exact ne_of_gt (by linarith)
    simp only [Bt,B_eq_add] at hBt ⊢
    field_simp [hBt]
    ring
  · have hM : modelBump 2 ε r z.2 = 3*ε := by
      have hχ : χ (‖z.2‖^2/r^2) = 1 := χ_one
        ((div_le_iff₀ (sq_pos_of_pos hr)).mpr (by nlinarith [norm_nonneg z.2]))
      simp [modelBump,hχ]
    have hQ : Q 2 z.2 = -‖z.2‖^2 := by rw [actual_plane_norm_sq]; simp [Q]; ring
    have hρ : modelLevelError 2 ε r z = -‖z.2‖^2-ε*(1+z.1) := by
      simp only [modelLevelError,hM,hQ]; ring
    have hρ0 : -‖z.2‖^2-ε*(1+z.1) ≠ 0 := by
      nlinarith [sq_nonneg ‖z.2‖,ht.1]
    change HasDerivAt (fun s:ℝ => -‖z.2+s • (0:Plane)‖^2-ε*(1+(z.1+s)))
      ((2*ε-modelBump 2 ε r z.2)/modelLevelError 2 ε r z*(-‖z.2‖^2-ε*(1+z.1))) 0
    simp only [smul_zero,add_zero,hM,hρ]
    have hs := (hasDerivAt_const (0:ℝ) (-‖z.2‖^2)).sub hE
    convert! hs using 1
    field_simp [hρ0]
    ring

omit [IsManifold boundaryModel ∞ S] [T2Space S] [CompactSpace S] in
/-- The full JOINT derivative is evaluated on the literal clock+generated
local velocity ONLY within its actual open plateau. -/
theorem model_error_local_velocity_derivative (idx : Fin 3) {ε r : ℝ}
    (hε : 0 < ε) (hr : 0 < r) (z : ℝ×Plane)
    (ht : z.1 ∈ Ioo (-1/4:ℝ) (5/4)) (hz : ‖z.2‖ < r/4)
    (hv : idx.val = 1 → z.2 1^2 < 9*ε) :
    fderiv ℝ (modelLevelError idx ε r) z (1,modelLocalVelocity idx ε z.1 z.2) =
      modelLocalCoefficient idx ε r z * modelLevelError idx ε r z := by
  let Y : ℝ → Plane := fun s => z.2+s • modelLocalVelocity idx ε z.1 z.2
  let γ : ℝ → ℝ×Plane := fun s => (z.1+s,Y s)
  have hY : HasDerivAt Y (modelLocalVelocity idx ε z.1 z.2) 0 := by
    convert! (hasDerivAt_const (0:ℝ) z.2).add
      ((hasDerivAt_id (0:ℝ)).smul_const (modelLocalVelocity idx ε z.1 z.2)) using 1
    simp
  have hT : HasDerivAt (fun s:ℝ => z.1+s) 1 0 := by
    convert! (hasDerivAt_id (0:ℝ)).const_add z.1 using 1
  have hγ := hT.prodMk hY
  have hRadius : ∀ᶠ s in 𝓝 (0:ℝ), ‖Y s‖ < r/4 := by
    exact hY.continuousAt.norm.eventually_lt continuousAt_const (by simpa [Y] using hz)
  have hSaddle : ∀ᶠ s in 𝓝 (0:ℝ), idx.val = 1 → Y s 1^2 < 9*ε := by
    by_cases hi : idx.val = 1
    · have hc : ContinuousAt (fun s:ℝ => Y s 1^2) 0 :=
        ((SurfaceRegularLevelAtlas.coordinateCovector 1).continuous.continuousAt.comp hY.continuousAt).pow 2
      filter_upwards [hc.eventually_lt continuousAt_const (by simpa [Y] using hv hi)] with s hs _
      exact hs
    · exact Filter.Eventually.of_forall (fun _ h => False.elim (hi h))
  have hEq : (fun s => modelLevelError idx ε r (γ s)) =ᶠ[𝓝 (0:ℝ)]
      (fun s => plateauLevelError idx ε (γ s)) := by
    filter_upwards [hRadius,hSaddle] with s hs hv
    exact actual_model_error_on_plateau idx hε hr (γ s) hs hv
  have hSimple := (plateauLevelError_local_velocity_hasDerivAt idx hε hr z ht hz).congr_of_eventuallyEq hEq
  have hρ : HasFDerivAt (modelLevelError idx ε r)
      (fderiv ℝ (modelLevelError idx ε r) z) (γ 0) := by
    simpa [γ,Y] using (modelLevelError_contDiff idx hε r).differentiable (by norm_num) z |>.hasFDerivAt
  have hNative := hρ.comp_hasDerivAt (0:ℝ) hγ
  have hActual := actual_model_error_on_plateau idx hε hr z hz hv
  exact hNative.unique hSimple |>.trans (by rw [hActual])
omit [T2Space S] [CompactSpace S] in
/-- The SAME fixed ψ sends the native base clock to the coordinate clock. -/
theorem criticalParameterChart_baseClock_push
    (ψ : OpenPartialHomeomorph (I (S := S)) Plane)
    (hψ : ContMDiffOn ordinaryModel ordinaryModel ∞ ψ ψ.source)
    (z : ℝ × I (S := S)) (hz : z.2 ∈ ψ.source) :
    mfderiv augModel coordModel (criticalParameterChart ψ) z (baseClockField z) =
      coordinateClock (criticalParameterChart ψ z) := by
  have hd := (criticalParameterChart_contMDiffAt ψ hψ z hz).mdifferentiableAt
    (by norm_num : (∞:ℕ∞ω) ≠ 0)
  have hs := mfderiv_prod_eq_add_apply (I := 𝓘(ℝ)) (I' := ordinaryModel)
    (v := baseClockField z) hd
  have hl : mfderiv (𝓘(ℝ)) coordModel
      (fun t:ℝ => criticalParameterChart ψ (t,z.2)) z.1 = ContinuousLinearMap.inl ℝ ℝ Plane := by
    exact (hasFDerivAt_prodMk_left z.1 (ψ z.2)).hasMFDerivAt.mfderiv
  simp only [baseClockField,clockField,map_zero,add_zero] at hs
  rw [hl] at hs
  exact hs

omit [T2Space S] [CompactSpace S] in
/-- Native local error is the SAME model error germ on ψ's TRUE source. -/
theorem criticalLevelError_actual_model_germ (f : Scalar (S := S)) (p : I (S := S))
    (idx : Fin 3) (ψ : OpenPartialHomeomorph (I (S := S)) Plane) (ε r : ℝ)
    (hSigned : SignedChart f p idx ψ ε r) (M : Scalar (S := S))
    (Φ : Time → OpenPartialHomeomorph (I (S := S)) (I (S := S)))
    (hMod : Modification f p idx ψ ε r M Φ) (z : ℝ×I (S := S)) (hz : z.2 ∈ ψ.source) :
    (fun w => criticalLevelError f p ε M (paramInclusion w)) =ᶠ[𝓝 z]
      (modelLevelError idx ε r ∘ criticalParameterChart ψ) := by
  have hQ := hSigned.1.2.2.2.2.2.2.1
  have hM := hMod.2.2.2.1
  filter_upwards [(isOpen_univ.prod ψ.open_source).mem_nhds ⟨mem_univ _,hz⟩] with w hw
  change f (w.2:S)-w.1*M (w.2:S)-(f (p:S)+ε-2*ε*w.1) =
    Q idx (ψ w.2)-w.1*modelBump idx ε r (ψ w.2)-(ε-2*ε*w.1)
  rw [hQ w.2 hw.2,hM w.2 hw.2]
  ring

omit [T2Space S] [CompactSpace S] in
/-- Actual native local linear-coefficient equation uses the SAME chart
inverse derivative and full model plateau guards. -/
theorem criticalLevelError_local_linear_equation (f : Scalar (S := S)) (p : I (S := S))
    (idx : Fin 3) (ψ : OpenPartialHomeomorph (I (S := S)) Plane) (ε r : ℝ)
    (hSigned : SignedChart f p idx ψ ε r) (M : Scalar (S := S))
    (Φ : Time → OpenPartialHomeomorph (I (S := S)) (I (S := S)))
    (hMod : Modification f p idx ψ ε r M Φ) (z : ℝ×I (S := S))
    (hz : z.2 ∈ ψ.source) (ht : z.1 ∈ Ioo (-1/4:ℝ) (5/4))
    (hRadius : ‖ψ z.2‖ < r/4) (hSaddle : idx.val = 1 → ψ z.2 1^2 < 9*ε) :
    timeD (criticalLevelError f p ε M) z +
      spatialD (criticalLevelError f p ε M) z (localParameterVelocity idx ψ ε z).2 =
      relativeLocalCoefficient idx ψ ε r z * criticalLevelError f p ε M (paramInclusion z) := by
  let e := criticalParameterChart ψ
  let L := localParameterVelocity idx ψ ε
  have hψ := hSigned.1.2.2.2.1
  have hInv := hSigned.1.2.2.2.2.1
  have hd := (criticalParameterChart_contMDiffAt ψ hψ z hz).mdifferentiableAt
    (by norm_num : (∞:ℕ∞ω) ≠ 0)
  have hmodel := (modelLevelError_contDiff idx hSigned.2.1 r).differentiable (by norm_num) (e z)
  have hm := hmodel.hasFDerivAt.hasMFDerivAt.comp z hd.hasMFDerivAt
  have hGerm := criticalLevelError_actual_model_germ f p idx ψ ε r hSigned M Φ hMod z hz
  have hn := hm.congr_of_eventuallyEq_abuse hGerm
  have hPull := (criticalParameterChart_mfderiv_isInvertible ψ hψ hInv z hz).self_apply_inverse
    (modelLocalVerticalField idx ε (e z))
  change mfderiv augModel coordModel e z (L z) = modelLocalVerticalField idx ε (e z) at hPull
  have hPush : mfderiv augModel coordModel e z (baseClockField z+L z) =
      coordinateClock (e z)+modelLocalVerticalField idx ε (e z) := by
    rw [map_add,criticalParameterChart_baseClock_push ψ hψ z hz,hPull]
  have hEval := congrArg (fun D => (NormedSpace.fromTangentSpace (𝕜:=ℝ)
    (criticalLevelError f p ε M (paramInclusion z))) (D (baseClockField z+L z))) hn.mfderiv
  change mvfderiv augModel (fun w => criticalLevelError f p ε M (paramInclusion w)) z
      (baseClockField z+L z) =
    fderiv ℝ (modelLevelError idx ε r) (e z)
      ((NormedSpace.fromTangentSpace (𝕜:=ℝ) (e z))
        (mfderiv augModel coordModel e z (baseClockField z+L z))) at hEval
  rw [hPush] at hEval
  have hCoordinates : (NormedSpace.fromTangentSpace (𝕜:=ℝ) (e z))
      (coordinateClock (e z)+modelLocalVerticalField idx ε (e z)) =
      (1,modelLocalVelocity idx ε z.1 (ψ z.2)) := by
    rw [map_add]
    simp only [coordinateClock,modelLocalVerticalField,ContinuousLinearEquiv.apply_symm_apply]
    apply Prod.ext <;> simp [e,criticalParameterChart]
  rw [hCoordinates] at hEval
  change mvfderiv augModel (fun w => criticalLevelError f p ε M (paramInclusion w)) z
      (baseClockField z+L z) =
    fderiv ℝ (modelLevelError idx ε r) (e z) (1,modelLocalVelocity idx ε z.1 (ψ z.2)) at hEval
  have hModelEquation := model_error_local_velocity_derivative idx hSigned.2.1
    hSigned.1.2.2.2.2.2.2.2.1 (e z) ht hRadius hSaddle
  change fderiv ℝ (modelLevelError idx ε r) (e z) (1,modelLocalVelocity idx ε z.1 (ψ z.2)) =
    modelLocalCoefficient idx ε r (e z)*modelLevelError idx ε r (e z) at hModelEquation
  rw [hModelEquation] at hEval
  let U : SpatialSection (S := S) := fun w => (L w).2
  have hClock : clockField U z = baseClockField z+L z := by
    have hZero := localParameterVelocity_clock_zero idx ψ hψ hInv ε z hz
    apply Prod.ext
    · change (NormedSpace.fromTangentSpace (𝕜:=ℝ) z.1).symm 1 =
        (NormedSpace.fromTangentSpace (𝕜:=ℝ) z.1).symm 1+(show TangentSpace (𝓘(ℝ)) z.1 from (L z).1)
      have hNativeZero : (show TangentSpace (𝓘(ℝ)) z.1 from (L z).1)=0 := hZero
      rw [hNativeZero,add_zero]
    · change (show TangentSpace ordinaryModel z.2 from (L z).2) =
        0+(show TangentSpace ordinaryModel z.2 from (L z).2)
      rw [zero_add]
  have hSum := augmented_clockField_error_derivative (criticalLevelError f p ε M) U z
  rw [hClock] at hSum
  have hGermPoint : criticalLevelError f p ε M (paramInclusion z) =
      modelLevelError idx ε r (e z) := hGerm.self_of_nhds
  exact (hSum.symm.trans hEval).trans
    (congrArg (fun v:ℝ => modelLocalCoefficient idx ε r (e z)*v) hGermPoint.symm)
omit [T2Space S] [CompactSpace S] in
/-- Outside the ACTUAL closed modification support image, M has a genuine
original zero germ, so the spatial moving differential is exactly df. -/
theorem criticalLevelError_spatialD_of_outside (f : Scalar (S := S)) (p : I (S := S))
    (idx : Fin 3) (ψ : OpenPartialHomeomorph (I (S := S)) Plane) (ε r : ℝ)
    (M : Scalar (S := S))
    (Φ : Time → OpenPartialHomeomorph (I (S := S)) (I (S := S)))
    (hMod : Modification f p idx ψ ε r M Φ) (z : ℝ×I (S := S))
    (hz : (z.2:S) ∉ imageψ ψ (Metric.closedBall 0 (2*r))) :
    M (z.2:S) = 0 ∧ spatialD (criticalLevelError f p ε M) z =
      mvfderiv ordinaryModel (fun q:I (S := S) => f (q:S)) z.2 := by
  have hSupp := hMod.2.1
  have hNot : (z.2:S) ∉ tsupport (M:S→ℝ) := fun h => hz (hSupp h)
  have hZero := image_eq_zero_of_notMem_tsupport hNot
  have hGerm : (fun q:I (S := S) => criticalLevelError f p ε M (z.1,(q:S))) =ᶠ[𝓝 z.2]
      (fun q:I (S := S) => f (q:S)-(f (p:S)+ε-2*ε*z.1)) := by
    filter_upwards [(continuous_subtype_val.tendsto z.2).eventually
      ((isClosed_tsupport (M:S→ℝ)).isOpen_compl.mem_nhds hNot)] with q hq
    rw [criticalLevelError_apply,image_eq_zero_of_notMem_tsupport hq,mul_zero,sub_zero]
  have hf := (contMDiff_restrict_interior f.contMDiff).contMDiffAt (x:=z.2)
  have hm := (hf.mdifferentiableAt (by norm_num : (∞:ℕ∞ω) ≠ 0)).hasMFDerivAt
  have hc := hasMFDerivAt_const (I:=ordinaryModel) (I':=𝓘(ℝ))
    (f (p:S)+ε-2*ε*z.1) z.2
  have hn := (hm.sub hc).congr_of_eventuallyEq_abuse hGerm
  have hMap : mfderiv ordinaryModel (𝓘(ℝ))
      (fun q:I (S := S) => criticalLevelError f p ε M (z.1,(q:S))) z.2 =
      mfderiv ordinaryModel (𝓘(ℝ)) (fun q:I (S := S) => f (q:S)) z.2 := by
    simpa only [sub_zero] using hn.mfderiv
  refine ⟨hZero,?_⟩
  unfold spatialD mvfderiv
  rw [hMap]
  rfl

omit [T2Space S] [CompactSpace S] in
/-- The literal α/local + χ/exterior + regular reciprocal blend obeys
ρ'=αAρ on the actual normalization neighbourhood. No weight derivative is
inserted into the pointwise application of dρ to a tangent vector. -/
theorem actualRelativeSpatialField_linear_equation_on_normalized_patch
    (f M : Scalar (S := S)) (p : I (S := S)) (idx : Fin 3)
    (ψ : OpenPartialHomeomorph (I (S := S)) Plane) (ε r δ σ : ℝ)
    (hSigned : SignedChart f p idx ψ ε r)
    (Φ : Time → OpenPartialHomeomorph (I (S := S)) (I (S := S)))
    (hMod : Modification f p idx ψ ε r M Φ) (hδ : 0 < δ) (hσ : 0 < σ) (hσSmall : σ < 1/8)
    (α : ParamScalar (S := S)) (χe : Scalar (S := S))
    (hαSupp : tsupport (α:ℝ×S→ℝ) ⊆ paramInclusion '' relativeLocalPatch f p idx ψ ε r δ σ)
    (Next : Set (I (S := S))) (V : (q:I (S := S)) → TangentSpace ordinaryModel q)
    (hVnorm : ∀ q ∈ Next, mvfderiv ordinaryModel (fun q:I (S := S) => f (q:S)) q (V q) = 1)
    (hχSupp : tsupport (χe:S→ℝ) ⊆ (Subtype.val:I (S := S)→S) ''
      (Next ∩ (Subtype.val ⁻¹' (imageψ ψ (Metric.closedBall 0 (2*r)))ᶜ)))
    (R : ParamSection (S := S)) (z : ℝ×I (S := S))
    (hR : spatialD (criticalLevelError f p ε M) z (R z).2 = 1)
    (ht : z.1 ∈ Icc (-σ/2) (1+σ/2)) (hf : f (p:S)-ε-δ/2 ≤ f (z.2:S)) :
    timeD (criticalLevelError f p ε M) z +
      spatialD (criticalLevelError f p ε M) z
        (actualRelativeSpatialField f M p idx ψ ε δ σ α χe R V z) =
      actualRelativeCoefficient α idx ψ ε r z * criticalLevelError f p ε M (paramInclusion z) := by
  let ρ := criticalLevelError f p ε M
  let a := α (paramInclusion z)
  let χ := χe (z.2:S)
  let A := relativeLocalCoefficient idx ψ ε r z
  have hLocal : a*spatialD ρ z (localParameterVelocity idx ψ ε z).2 =
      a*(A*ρ (paramInclusion z)-(2*ε-M (z.2:S))) := by
    by_cases h : a = 0
    · simp only [h,zero_mul]
    · obtain ⟨w,hw,he⟩ := hαSupp (subset_closure h)
      have hEq : w = z := paramInclusion_isOpenEmbedding.isEmbedding.injective he
      have hPatch : z ∈ relativeLocalPatch f p idx ψ ε r δ σ := hEq ▸ hw
      have hTime : z.1 ∈ Ioo (-1/4:ℝ) (5/4) := by
        constructor <;> linarith [hPatch.1.1.1.1,hPatch.1.1.1.2]
      have hSource : z.2 ∈ ψ.source := hPatch.1.1.2.1
      have hRadius : ‖ψ z.2‖ < r/4 := by
        simpa only [mem_preimage,Metric.mem_ball,dist_zero_right] using hPatch.1.1.2.2
      have hSaddle : idx.val = 1 → ψ z.2 1^2 < 9*ε := by
        intro hi
        have h := hPatch.2
        rw [ite_eq_left hi] at h
        exact h.2.2
      have h := criticalLevelError_local_linear_equation f p idx ψ ε r hSigned M Φ hMod
        z hSource hTime hRadius hSaddle
      rw [criticalLevelError_timeD] at h
      change a*spatialD ρ z (localParameterVelocity idx ψ ε z).2 =
        a*(A*ρ (paramInclusion z)-(2*ε-M (z.2:S)))
      congr 1
      linarith
  have hExt : χ*(-2*ε*spatialD ρ z (V z.2)) = χ*(M (z.2:S)-2*ε) := by
    by_cases h : χ = 0
    · simp only [h,zero_mul]
    · obtain ⟨q,⟨hqN,hqOut⟩,he⟩ := hχSupp (subset_closure h)
      have hqEq : q = z.2 := Subtype.val_injective he
      subst q
      obtain ⟨hMzero,hD⟩ := criticalLevelError_spatialD_of_outside f p idx ψ ε r M Φ hMod z hqOut
      rw [hD,hVnorm z.2 hqN,hMzero]
      ring
  have hWeight : relativeTimeCutoff σ z.1 * valueCutoff (f (p:S)-ε) δ (f (z.2:S)) = 1 := by
    rw [relativeTimeCutoff_one hσ ht,valueCutoff_one hδ hf,mul_one]
  have hD : spatialD ρ z (actualRelativeSpatialField f M p idx ψ ε δ σ α χe R V z) =
      a*spatialD ρ z (localParameterVelocity idx ψ ε z).2+
        (1-a)*(χ*(-2*ε*spatialD ρ z (V z.2))+(1-χ)*(M (z.2:S)-2*ε)) := by
    unfold actualRelativeSpatialField
    rw [hWeight,one_smul]
    change spatialD ρ z (a • (show TangentSpace ordinaryModel z.2 from (localParameterVelocity idx ψ ε z).2)+
      (1-a) • (χ • ((-2*ε) • V z.2)+(1-χ) • ((M (z.2:S)-2*ε) • (show TangentSpace ordinaryModel z.2 from (R z).2)))) = _
    have hRp : spatialD ρ z (show TangentSpace ordinaryModel z.2 from (R z).2)=1 := hR
    simp only [map_add,map_smul,smul_eq_mul,hRp,mul_one]
  rw [hD,hLocal,hExt,criticalLevelError_timeD]
  dsimp only [actualRelativeCoefficient,a,A,ρ,χ]
  ring

omit [T2Space S] in
/-- Raw boundary one and the true inner clock buffer generate the ACTUAL
near-zero αAρ strip using compactness of the original far set. -/
theorem actualRelativeSpatialField_near_zero_linear_strip
    (f M : Scalar (S := S)) (hBoundary : ∀ q:S, boundaryModel.IsBoundaryPoint q → f q=1)
    (p : I (S := S)) (idx : Fin 3) (ψ : OpenPartialHomeomorph (I (S := S)) Plane)
    (ε r δ σ : ℝ) (hSigned : SignedChart f p idx ψ ε r)
    (Φ : Time → OpenPartialHomeomorph (I (S := S)) (I (S := S)))
    (hMod : Modification f p idx ψ ε r M Φ) (hInner : InnerBufferControl f p ε δ σ M)
    (α : ParamScalar (S := S)) (χe : Scalar (S := S))
    (hαSupp : tsupport (α:ℝ×S→ℝ) ⊆ paramInclusion '' relativeLocalPatch f p idx ψ ε r δ σ)
    (Next : Set (I (S := S))) (V : (q:I (S := S)) → TangentSpace ordinaryModel q)
    (hVnorm : ∀ q ∈ Next, mvfderiv ordinaryModel (fun q:I (S := S) => f (q:S)) q (V q) = 1)
    (hχSupp : tsupport (χe:S→ℝ) ⊆ (Subtype.val:I (S := S)→S) ''
      (Next ∩ (Subtype.val ⁻¹' (imageψ ψ (Metric.closedBall 0 (2*r)))ᶜ)))
    (R : ParamSection (S := S)) (N : Set (ℝ×I (S := S))) (hN : IsOpen N)
    (hCover : paramInclusion ⁻¹' zeroSet (criticalLevelError f p ε M) (-3*σ/4) (1+3*σ/4) ⊆ N)
    (hNormalize : ∀ z ∈ N, spatialD (criticalLevelError f p ε M) z (R z).2=1) :
    ∃ η : ℝ, 0 < η ∧ ∀ z : ℝ×I (S := S), z.1 ∈ Ioo (-σ/8) (1+σ/8) →
      |criticalLevelError f p ε M (paramInclusion z)| < η →
      mvfderiv augModel (fun w => criticalLevelError f p ε M (paramInclusion w)) z
        (clockField (actualRelativeSpatialField f M p idx ψ ε δ σ α χe R V) z) =
      actualRelativeCoefficient α idx ψ ε r z * criticalLevelError f p ε M (paramInclusion z) := by
  rcases hInner with ⟨hδ,hδε,hσ,hσSmall,hσδ,hBuffer,hClosed⟩
  let ρ := criticalLevelError f p ε M
  let N0 : Set (ℝ×I (S := S)) :=
    (N ∩ {z | z.1 ∈ Ioo (-σ/2) (1+σ/2)}) ∩ {z | f (p:S)-ε-δ/2 < f (z.2:S)}
  have hF : Continuous (fun z:ℝ×I (S := S) => f (z.2:S)) :=
    f.contMDiff.continuous.comp (continuous_subtype_val.comp continuous_snd)
  have hN0 : IsOpen N0 :=
    (hN.inter (isOpen_Ioo.preimage continuous_fst)).inter (isOpen_lt continuous_const hF)
  have hZeroInside : ∀ z ∈ zeroSet ρ (-σ/4) (1+σ/4), boundaryModel.IsInteriorPoint z.2 := by
    apply levelError_zeroSet_inside (criticalMovingFamily f M) (criticalMovingLevel (f (p:S)) ε)
      (-σ/4) (1+σ/4)
    · intro t ht q hq
      exact criticalMovingFamily_boundary_one f hBoundary p idx ψ ε r M Φ hMod t q hq
    · intro t ht
      change f (p:S)+ε-2*ε*t < 1
      have hε := hSigned.2.1
      have hBelow := hSigned.2.2.2.1
      nlinarith [ht.1]
  have hZeroCover : paramInclusion ⁻¹' zeroSet ρ (-σ/4) (1+σ/4) ⊆ N0 := by
    intro z hz
    change z.1 ∈ Icc (-σ/4) (1+σ/4) ∧ ρ (paramInclusion z)=0 at hz
    have hEq : f (z.2:S)-z.1*M (z.2:S) = f (p:S)+ε-2*ε*z.1 := by
      have he := hz.2
      change f (z.2:S)-z.1*M (z.2:S)-(f (p:S)+ε-2*ε*z.1)=0 at he
      linarith
    have hLow := hBuffer z.1 (z.2:S) ⟨by linarith [hz.1.1],by linarith [hz.1.2]⟩ hEq
    change (z∈N ∧ z.1∈Ioo (-σ/2) (1+σ/2)) ∧ f (p:S)-ε-δ/2 < f (z.2:S)
    refine ⟨⟨hCover ?_,⟨by linarith [hz.1.1],by linarith [hz.1.2]⟩⟩,by linarith [hLow]⟩
    change z.1∈Icc (-3*σ/4) (1+3*σ/4) ∧ ρ (paramInclusion z)=0
    exact ⟨⟨by linarith [hz.1.1],by linarith [hz.1.2]⟩,hz.2⟩
  obtain ⟨η,hη,hGap⟩ := exists_parameter_zero_neighbourhood_gap ρ (-σ/4) (1+σ/4)
    N0 hN0 hZeroInside hZeroCover
  refine ⟨η,hη,?_⟩
  intro z ht hz
  have hN0z : z ∈ N0 := hGap z ⟨by linarith [ht.1],by linarith [ht.2]⟩ (by linarith)
  rw [augmented_clockField_error_derivative]
  exact actualRelativeSpatialField_linear_equation_on_normalized_patch f M p idx ψ ε r δ σ
    hSigned Φ hMod hδ hσ hσSmall α χe hαSupp Next V hVnorm hχSupp R z
    (hNormalize z hN0z.1.1) ⟨hN0z.1.2.1.le,hN0z.1.2.2.le⟩ hN0z.2.le

/-- CLOSED actual two-clock zero, weak sign and strict sign transport are
proved for the literal relative W by its continuous αA linear barrier. -/
theorem actualRelativeSpatialField_closed_zero_and_sign_iff
    (f M : Scalar (S := S)) (hBoundary : ∀ q:S, boundaryModel.IsBoundaryPoint q → f q=1)
    (p : I (S := S)) (idx : Fin 3) (ψ : OpenPartialHomeomorph (I (S := S)) Plane)
    (ε r δ σ : ℝ) (hSigned : SignedChart f p idx ψ ε r)
    (Φ : Time → OpenPartialHomeomorph (I (S := S)) (I (S := S)))
    (hMod : Modification f p idx ψ ε r M Φ) (hInner : InnerBufferControl f p ε δ σ M)
    (α : ParamScalar (S := S)) (χe : Scalar (S := S))
    (hαSupp : tsupport (α:ℝ×S→ℝ) ⊆ paramInclusion '' relativeLocalPatch f p idx ψ ε r δ σ)
    (Next : Set (I (S := S))) (V : (q:I (S := S)) → TangentSpace ordinaryModel q)
    (hVnorm : ∀ q ∈ Next, mvfderiv ordinaryModel (fun q:I (S := S) => f (q:S)) q (V q) = 1)
    (hχSupp : tsupport (χe:S→ℝ) ⊆ (Subtype.val:I (S := S)→S) ''
      (Next ∩ (Subtype.val ⁻¹' (imageψ ψ (Metric.closedBall 0 (2*r)))ᶜ)))
    (R : ParamSection (S := S)) (N : Set (ℝ×I (S := S))) (hN : IsOpen N)
    (hCover : paramInclusion ⁻¹' zeroSet (criticalLevelError f p ε M) (-3*σ/4) (1+3*σ/4) ⊆ N)
    (hNormalize : ∀ z ∈ N, spatialD (criticalLevelError f p ε M) z (R z).2=1)
    (K : Set (I (S := S))) (hK : IsCompact K)
    (hZero : ∀ t:ℝ, ∀ q ∉ K, actualRelativeSpatialField f M p idx ψ ε δ σ α χe R V (t,q)=0)
    (hW : ContMDiff augModel augModel.tangent ∞
      (fun z => (⟨z,clockField (actualRelativeSpatialField f M p idx ψ ε δ σ α χe R V) z⟩ :
        TangentBundle augModel (ℝ×I (S := S))))) :
    let W := actualRelativeSpatialField f M p idx ψ ε δ σ α χe R V
    let ρ := criticalLevelError f p ε M
    ∀ a ∈ Icc (0:ℝ) 1, ∀ b ∈ Icc (0:ℝ) 1, ∀ q:I (S := S),
      (ρ (b,(step W a b q:S))=0 ↔ ρ (a,(q:S))=0) ∧
      (ρ (b,(step W a b q:S))≤0 ↔ ρ (a,(q:S))≤0) ∧
      (ρ (b,(step W a b q:S))<0 ↔ ρ (a,(q:S))<0) := by
  let W := actualRelativeSpatialField f M p idx ψ ε δ σ α χe R V
  let ρ := criticalLevelError f p ε M
  obtain ⟨η,hη,hEquation⟩ := actualRelativeSpatialField_near_zero_linear_strip f M hBoundary p idx ψ
    ε r δ σ hSigned Φ hMod hInner α χe hαSupp Next V hVnorm hχSupp R N hN hCover hNormalize
  have hA := (actualRelativeCoefficient_contMDiff f p idx ψ ε r δ σ hSigned
    hInner.2.2.2.1 α hαSupp).continuous
  have hZ : ∀ a ∈ Icc (0:ℝ) 1, ∀ b ∈ Icc (0:ℝ) 1, ∀ q:I (S := S),
      ρ (a,(q:S))=0 → ρ (b,(step W a b q:S))=0 := by
    intro a ha b hb q hq
    exact step_zero_preserved_of_linear_scalar_strip ρ W hW K hK hZero
      (actualRelativeCoefficient α idx ψ ε r) hA (σ:=σ/8) (η:=η) (by linarith [hInner.2.2.1]) hη
      (fun z hz hρ => hEquation z ⟨by linarith [hz.1],hz.2⟩ hρ) ha hb q hq
  exact step_error_zero_and_sign_iff ρ W hW K hK hZero hZ

/-- The literal L formula has a real expression; claims below use only the
actual OPEN Time domain, with junk outside that domain unconstrained. -/
def realModelL (idx : Fin 3) (ε t : ℝ) (y : Plane) : Plane :=
  if idx.val = 0 then Real.sqrt (1+t) • y
  else if idx.val = 1 then SurfaceRegularLevelAtlas.pairPlaneEquiv
    (y 0,y 1*Real.sqrt (Bt ε t (y 0)/(y 0^2+ε)))
  else y

omit [IsManifold boundaryModel ∞ S] [T2Space S] [CompactSpace S] in
theorem realModelL_actual_Time (idx : Fin 3) (ε : ℝ) (T : Time) (y : Plane) :
    realModelL idx ε (T:ℝ) y = L idx ε T y := rfl

omit [IsManifold boundaryModel ∞ S] [T2Space S] [CompactSpace S] in
/-- The actual local L velocity is derived from its literal sqrt formula.
No matching vector field is introduced as an input. -/
theorem realModelL_hasDerivAt (idx : Fin 3) {ε : ℝ} (hε : 0 < ε)
    (y : Plane) (t : ℝ) (ht : t ∈ Ioo (-1/4:ℝ) (5/4)) :
    HasDerivAt (fun s:ℝ => realModelL idx ε s y)
      (modelLocalVelocity idx ε t (realModelL idx ε t y)) t := by
  fin_cases idx
  · change HasDerivAt (fun s:ℝ => Real.sqrt (1+s) • y)
      ((2*(1+t))⁻¹ • (Real.sqrt (1+t) • y)) t
    have hD : 0 < 1+t := by linarith [ht.1]
    have hRoot : 0 < Real.sqrt (1+t) := Real.sqrt_pos.2 hD
    have hs := ((hasDerivAt_id t).const_add 1).sqrt (ne_of_gt hD)
    have hCalc : 1/(2*Real.sqrt (1+t)) = (2*(1+t))⁻¹*Real.sqrt (1+t) := by
      field_simp [ne_of_gt hD,ne_of_gt hRoot]
      nlinarith [Real.sq_sqrt hD.le]
    convert! hs.smul_const y using 1
    rw [smul_smul,←hCalc]
    simp
  · change HasDerivAt (fun s:ℝ => SurfaceRegularLevelAtlas.pairPlaneEquiv
      (y 0,y 1*Real.sqrt (Bt ε s (y 0)/(y 0^2+ε))))
      (modelLocalVelocity 1 ε t (realModelL 1 ε t y)) t
    let X := y 0^2+ε
    let D := Bt ε t (y 0)
    have hX : 0 < X := by dsimp [X]; positivity
    have hD : 0 < D := by
      have h := (Bt_bounds ε hε (⟨t,ht⟩:Time) (y 0)).1
      dsimp [D]; linarith
    have hRatio : 0 < D/X := div_pos hD hX
    have hRoot : 0 < Real.sqrt (D/X) := Real.sqrt_pos.2 hRatio
    have hBt := (((hasDerivAt_const t 1).sub (hasDerivAt_id t)).mul_const X).add
      ((hasDerivAt_id t).mul_const (B ε (y 0)))
    have hBt' : HasDerivAt (fun s:ℝ => Bt ε s (y 0))
        (B ε (y 0)-X) t := by
      convert! hBt using 1
      simp [X]
      ring
    have hSqrt := (hBt'.div_const X).sqrt (ne_of_gt hRatio)
    have hV := hSqrt.const_mul (y 1)
    have hPair := (hasDerivAt_const t (y 0)).prodMk hV
    have hNative := SurfaceRegularLevelAtlas.pairPlaneEquiv.hasFDerivAt.comp_hasDerivAt t hPair
    have hL0 : realModelL 1 ε t y 0 = y 0 := by simp [realModelL]
    have hL1 : realModelL 1 ε t y 1 = y 1*Real.sqrt (D/X) := by
      simp [realModelL,D,X,actual_pairPlane_one]
    have hCalc : y 1*((B ε (y 0)-X)/X/(2*Real.sqrt (D/X))) =
        -(2*ε-μ ε (y 0^2))*(y 1*Real.sqrt (D/X))/(2*D) := by
      have hBD : B ε (y 0)-X = -(2*ε-μ ε (y 0^2)) := by
        rw [B_eq_add]; dsimp [X]; ring
      rw [hBD]
      have hSq : Real.sqrt (D/X)^2*X = D := by
        rw [Real.sq_sqrt hRatio.le,div_mul_cancel₀ _ (ne_of_gt hX)]
      field_simp [ne_of_gt hX,ne_of_gt hD,ne_of_gt hRoot]
      have hMul := congrArg (fun v:ℝ => -(y 1*(2*ε-μ ε (y 0^2)))*v) hSq
      nlinarith only [hMul]
    convert! hNative using 1
    change SurfaceRegularLevelAtlas.pairPlaneEquiv
      (0,-(2*ε-μ ε ((realModelL 1 ε t y) 0^2))*(realModelL 1 ε t y) 1/
        (2*Bt ε t ((realModelL 1 ε t y) 0))) =
      SurfaceRegularLevelAtlas.pairPlaneEquiv
        (0,y 1*((B ε (y 0)-X)/X/(2*Real.sqrt (D/X))))
    rw [hL0,hL1]
    congr 1
    exact Prod.ext rfl hCalc.symm
  · change HasDerivAt (fun _:ℝ => y) (0:Plane) t
    exact hasDerivAt_const t y
/-- An actual Time value on its OPEN real domain; off-domain junk is fixed
at zero. Smoothness is asserted only on the actual domain. -/
def realTimeExt (t : ℝ) : Time := by
  classical
  exact if ht : t ∈ timeOpen then ⟨t,ht⟩ else unitTime 0 (by norm_num)

omit [IsManifold boundaryModel ∞ S] [T2Space S] [CompactSpace S] in
theorem realTimeExt_val {t : ℝ} (ht : t ∈ timeOpen) : (realTimeExt t:ℝ)=t := by
  simp only [realTimeExt,dite_eq_left ht]

omit [IsManifold boundaryModel ∞ S] [T2Space S] [CompactSpace S] in
theorem realTimeExt_eq_of_actual {t : ℝ} (T : Time) (hT : (T:ℝ)=t) : realTimeExt t=T := by
  apply Subtype.ext
  have ht : t ∈ timeOpen := hT ▸ T.property
  exact (realTimeExt_val ht).trans hT.symm

omit [IsManifold boundaryModel ∞ S] [T2Space S] [CompactSpace S] in
theorem realTimeExt_contMDiffAt {t : ℝ} (ht : t ∈ timeOpen) :
    ContMDiffAt (𝓘(ℝ)) (𝓘(ℝ)) ∞ realTimeExt t := by
  apply (ContMDiffAt.subtypeVal_comp_iff timeOpen realTimeExt t).mp
  have hGerm : (Subtype.val ∘ realTimeExt) =ᶠ[𝓝 t] (id:ℝ→ℝ) := by
    filter_upwards [timeOpen.isOpen.mem_nhds ht] with s hs
    exact realTimeExt_val hs
  exact contMDiffAt_id.congr_of_eventuallyEq hGerm

omit [T2Space S] [CompactSpace S] in
/-- The literal relative W agrees with generated local velocity wherever
actual α=1 and its real β/time plateau guards hold. -/
theorem actualRelativeSpatialField_local_on_one_plateau
    (f M : Scalar (S := S)) (p : I (S := S)) (idx : Fin 3)
    (ψ : OpenPartialHomeomorph (I (S := S)) Plane) (ε r δ σ : ℝ)
    (α : ParamScalar (S := S)) (χe : Scalar (S := S))
    (R : ParamSection (S := S)) (V : (q:I (S := S)) → TangentSpace ordinaryModel q)
    (hδ : 0 < δ) (hσ : 0 < σ) (z : ℝ×I (S := S))
    (hA : α (paramInclusion z)=1) (hPatch : z ∈ relativeLocalPatch f p idx ψ ε r δ σ) :
    actualRelativeSpatialField f M p idx ψ ε δ σ α χe R V z =
      (localParameterVelocity idx ψ ε z).2 := by
  have hω := relativeTimeCutoff_one hσ ⟨hPatch.1.1.1.1.le,hPatch.1.1.1.2.le⟩
  have hβ := valueCutoff_one hδ hPatch.1.2.le
  simp only [actualRelativeSpatialField,hω,hβ,mul_one,one_smul,relativeVerticalField,
    hA,sub_self,zero_smul,add_zero]

omit [T2Space S] [CompactSpace S] in
/-- An actual OPEN P0/time-buffer plateau makes the SAME frozen Φ curve a
native integral curve of the SAME literal W; all source guards are proved. -/
theorem actual_Phi_same_relative_integralCurveOn
    (f M : Scalar (S := S)) (p : I (S := S)) (idx : Fin 3)
    (ψ : OpenPartialHomeomorph (I (S := S)) Plane) (ε r δ σ : ℝ)
    (hSigned : SignedChart f p idx ψ ε r)
    (Φ : Time → OpenPartialHomeomorph (I (S := S)) (I (S := S)))
    (hMod : Modification f p idx ψ ε r M Φ) (hδ : 0 < δ) (hσ : 0 < σ)
    (α : ParamScalar (S := S)) (χe : Scalar (S := S))
    (R : ParamSection (S := S)) (V : (q:I (S := S)) → TangentSpace ordinaryModel q)
    (P0 : Set (I (S := S))) (ζ : ℝ) (hPport : P0 ⊆ port ψ r)
    (hGuards : ∀ q ∈ P0, ∀ t : ℝ, ∀ _ht : t ∈ Ioo (-ζ) (1+ζ),
      ∃ T : Time, (T:ℝ)=t ∧ α (t,(Φ T q:S))=1 ∧
        (t,Φ T q) ∈ relativeLocalPatch f p idx ψ ε r δ σ)
    (q : I (S := S)) (hq : q ∈ P0) :
    IsMIntegralCurveOn (fun t:ℝ => (t,Φ (realTimeExt t) q))
      (clockField (actualRelativeSpatialField f M p idx ψ ε δ σ α χe R V))
      (Ioo (-ζ) (1+ζ)) := by
  let W := actualRelativeSpatialField f M p idx ψ ε δ σ α χe R V
  let Γ : ℝ → ℝ×I (S := S) := fun t => (t,Φ (realTimeExt t) q)
  let e := criticalParameterChart ψ
  let C : ℝ → ℝ×Plane := fun t => (t,realModelL idx ε t (ψ q))
  have hψ := hSigned.1.2.2.2.1
  have hInv := hSigned.1.2.2.2.2.1
  have hForward := hMod.2.2.2.2.2.2.2.2.2.2.2.1
  have hCoord := hMod.2.2.2.2.2.2.2.2.2.1
  have hSource : ∀ t:ℝ, (Γ t).2 ∈ ψ.source := fun t =>
    (actual_Phi_true_source_and_formula f p idx ψ ε r hSigned M Φ hMod
      (realTimeExt t) q (hPport hq)).1
  have hCoords : ∀ t ∈ Ioo (-ζ) (1+ζ), e (Γ t) = C t := by
    intro t ht
    obtain ⟨T,hT,hA,hPatch⟩ := hGuards q hq t ht
    have hExt := realTimeExt_eq_of_actual T hT
    change (t,ψ (Φ (realTimeExt t) q))=(t,realModelL idx ε t (ψ q))
    rw [hExt,(hCoord T q (hPport hq)).1,←hT,realModelL_actual_Time]
  intro t ht
  obtain ⟨T,hT,hA,hPatch⟩ := hGuards q hq t ht
  have htWide : t ∈ timeOpen := hT ▸ T.property
  have hExt := realTimeExt_eq_of_actual T hT
  have hΓ : ContMDiffAt (𝓘(ℝ)) augModel ∞ Γ t := by
    have hInput := (realTimeExt_contMDiffAt htWide).prodMk
      (contMDiffAt_const : ContMDiffAt (𝓘(ℝ)) ordinaryModel ∞ (fun _:ℝ => q) t)
    have hAt := hForward.contMDiffAt (x:=(realTimeExt t,q))
      ((isOpen_univ.prod (ψ.isOpen_inter_preimage Metric.isOpen_ball)).mem_nhds
        ⟨mem_univ _,hPport hq⟩)
    exact contMDiffAt_id.prodMk (hAt.comp t hInput)
  have hΓmd := hΓ.mdifferentiableAt (by norm_num : (∞:ℕ∞ω) ≠ 0)
  have hEmd := (criticalParameterChart_contMDiffAt ψ hψ (Γ t) (hSource t)).mdifferentiableAt
    (by norm_num : (∞:ℕ∞ω) ≠ 0)
  have hLine : HasDerivAt C (1,modelLocalVelocity idx ε t (realModelL idx ε t (ψ q))) t := by
    convert! (hasDerivAt_id t).prodMk (realModelL_hasDerivAt idx hSigned.2.1 (ψ q) t htWide) using 1
  have hGerm : (e ∘ Γ) =ᶠ[𝓝 t] C := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
    exact hCoords s hs
  have hModel := hLine.hasFDerivAt.hasMFDerivAt.congr_of_eventuallyEq_abuse hGerm
  have hComp := mfderiv_comp t hEmd hΓmd
  rw [hModel.mfderiv] at hComp
  have hPushDerived := congrArg (fun D => D (1:ℝ)) hComp.symm
  have hUnitPush : mfderiv augModel coordModel e (Γ t) (mfderiv (𝓘(ℝ)) augModel Γ t 1) =
      (NormedSpace.fromTangentSpace (𝕜:=ℝ) (e (Γ t))).symm
        (1,modelLocalVelocity idx ε t (realModelL idx ε t (ψ q))) := by
    convert! hPushDerived using 1
    change ((1:ℝ),modelLocalVelocity idx ε t (realModelL idx ε t (ψ q))) =
      (1:ℝ) • ((1:ℝ),modelLocalVelocity idx ε t (realModelL idx ε t (ψ q)))
    rw [one_smul]
  have hOne : α (paramInclusion (Γ t))=1 := by simpa only [Γ,hExt,paramInclusion] using hA
  have hPatchΓ : Γ t ∈ relativeLocalPatch f p idx ψ ε r δ σ := by
    simpa only [Γ,hExt] using hPatch
  have hWlocal := actualRelativeSpatialField_local_on_one_plateau f M p idx ψ ε r δ σ α χe R V
    hδ hσ (Γ t) hOne hPatchΓ
  have hLocal0 := localParameterVelocity_clock_zero idx ψ hψ hInv ε (Γ t) (hSource t)
  have hClock : clockField W (Γ t) = baseClockField (Γ t)+localParameterVelocity idx ψ ε (Γ t) := by
    apply Prod.ext
    · change (NormedSpace.fromTangentSpace (𝕜:=ℝ) t).symm 1 =
        (NormedSpace.fromTangentSpace (𝕜:=ℝ) t).symm 1+
          (show TangentSpace (𝓘(ℝ)) t from (localParameterVelocity idx ψ ε (Γ t)).1)
      have hNativeZero : (show TangentSpace (𝓘(ℝ)) t from
        (localParameterVelocity idx ψ ε (Γ t)).1)=0 := hLocal0
      rw [hNativeZero,add_zero]
    · change W (Γ t)=0+
        (show TangentSpace ordinaryModel (Γ t).2 from (localParameterVelocity idx ψ ε (Γ t)).2)
      rw [zero_add]
      exact hWlocal
  have hPull := (criticalParameterChart_mfderiv_isInvertible ψ hψ hInv (Γ t) (hSource t)).self_apply_inverse
    (modelLocalVerticalField idx ε (e (Γ t)))
  change mfderiv augModel coordModel e (Γ t) (localParameterVelocity idx ψ ε (Γ t)) =
    modelLocalVerticalField idx ε (e (Γ t)) at hPull
  have hPushField : mfderiv augModel coordModel e (Γ t) (clockField W (Γ t)) =
      (NormedSpace.fromTangentSpace (𝕜:=ℝ) (e (Γ t))).symm
        (1,modelLocalVelocity idx ε t (realModelL idx ε t (ψ q))) := by
    rw [hClock,map_add,criticalParameterChart_baseClock_push ψ hψ (Γ t) (hSource t),hPull]
    have hC := congrArg Prod.snd (hCoords t ht)
    change ψ (Γ t).2=realModelL idx ε t (ψ q) at hC
    simp only [coordinateClock,modelLocalVerticalField]
    rw [←map_add]
    congr 1
    change (1,0)+(0,modelLocalVelocity idx ε t (ψ (Γ t).2)) =
      (1,modelLocalVelocity idx ε t (realModelL idx ε t (ψ q)))
    rw [hC]
    apply Prod.ext <;> simp
  have hVector : mfderiv (𝓘(ℝ)) augModel Γ t 1=clockField W (Γ t) :=
    (criticalParameterChart_mfderiv_isInvertible ψ hψ hInv (Γ t) (hSource t)).injective
      (hUnitPush.trans hPushField.symm)
  have hMap : mfderiv (𝓘(ℝ)) augModel Γ t =
      (1:ℝ→L[ℝ]ℝ).smulRight (clockField W (Γ t)) := by
    apply ContinuousLinearMap.ext
    intro v
    let vR : ℝ := v
    change mfderiv (𝓘(ℝ)) augModel Γ t v=vR • clockField W (Γ t)
    have hv : v=vR • (1:TangentSpace (𝓘(ℝ)) t) := by
      change vR=vR*(1:ℝ)
      rw [mul_one]
    calc
      mfderiv (𝓘(ℝ)) augModel Γ t v =
        mfderiv (𝓘(ℝ)) augModel Γ t (vR • (1:TangentSpace (𝓘(ℝ)) t)) := congrArg _ hv
      _ = vR • mfderiv (𝓘(ℝ)) augModel Γ t 1 := map_smul _ _ _
      _ = vR • clockField W (Γ t) := congrArg (fun y => vR • y) hVector
  rw [←hMap]
  exact hΓmd.hasMFDerivAt.hasMFDerivWithinAt

omit [CompactSpace S] in
/-- The SAME all-time maximal flow matches Φ on every point of generated
OPEN P0 and on the COMPLETE CLOSED actual unit interval, by actual uniqueness. -/
theorem actual_Phi_same_relative_step_matching
    (f M : Scalar (S := S)) (p : I (S := S)) (idx : Fin 3)
    (ψ : OpenPartialHomeomorph (I (S := S)) Plane) (ε r δ σ : ℝ)
    (hSigned : SignedChart f p idx ψ ε r)
    (Φ : Time → OpenPartialHomeomorph (I (S := S)) (I (S := S)))
    (hMod : Modification f p idx ψ ε r M Φ) (hδ : 0 < δ) (hσ : 0 < σ)
    (α : ParamScalar (S := S)) (χe : Scalar (S := S))
    (R : ParamSection (S := S)) (V : (q:I (S := S)) → TangentSpace ordinaryModel q)
    (P0 : Set (I (S := S))) (ζ : ℝ) (hζ : 0 < ζ) (hPport : P0 ⊆ port ψ r)
    (hGuards : ∀ q ∈ P0, ∀ t : ℝ, ∀ _ht : t ∈ Ioo (-ζ) (1+ζ),
      ∃ T : Time, (T:ℝ)=t ∧ α (t,(Φ T q:S))=1 ∧
        (t,Φ T q) ∈ relativeLocalPatch f p idx ψ ε r δ σ)
    (K : Set (I (S := S))) (hK : IsCompact K)
    (hZero : ∀ t:ℝ, ∀ q ∉ K, actualRelativeSpatialField f M p idx ψ ε δ σ α χe R V (t,q)=0)
    (hW : ContMDiff augModel augModel.tangent ∞
      (fun z => (⟨z,clockField (actualRelativeSpatialField f M p idx ψ ε δ σ α χe R V) z⟩ :
        TangentBundle augModel (ℝ×I (S := S))))) :
    ∀ q ∈ P0, ∀ t:ℝ, ∀ ht : t ∈ Icc (0:ℝ) 1,
      step (actualRelativeSpatialField f M p idx ψ ε δ σ α χe R V) 0 t q=Φ (unitTime t ht) q := by
  let W := actualRelativeSpatialField f M p idx ψ ε δ σ α χe R V
  let _ : IsManifold augModel 1 (ℝ×I (S := S)) := IsManifold.of_le (n:=∞) (by norm_num)
  have hW1 := hW.of_le (by norm_num : (1:ℕ∞ω) ≤ ∞)
  obtain ⟨hDom,hCurve,hJoint,hClock,hConf,hId,hAdd,hStep,hStepId⟩ :=
    compact_spatial_support_augmented_flow W hW K hK hZero
  have hTimeZero := hMod.2.2.2.2.2.2.2.2.2.2.1
  intro q hq t ht
  let Γ : ℝ→ℝ×I (S := S) := fun s => (s,Φ (realTimeExt s) q)
  have hGamma := actual_Phi_same_relative_integralCurveOn f M p idx ψ ε r δ σ hSigned Φ hMod
    hδ hσ α χe R V P0 ζ hPport hGuards q hq
  have hZeroTime : realTimeExt 0=unitTime 0 (by norm_num) :=
    realTimeExt_eq_of_actual (unitTime 0 (by norm_num)) rfl
  have hInitial : augFlow W ((0,q),0)=Γ 0 := by
    rw [hId]
    change (0,q)=(0,Φ (realTimeExt 0) q)
    rw [hZeroTime,hTimeZero (unitTime 0 (by norm_num)) q rfl (hPport hq)]
  have hEq := isMIntegralCurveOn_Ioo_eqOn_of_contMDiff_boundaryless
    (by constructor <;> linarith : (0:ℝ)∈Ioo (-ζ) (1+ζ)) hW1
    ((hCurve (0,q)).isMIntegralCurveOn (Ioo (-ζ) (1+ζ))) hGamma hInitial
  have hPoint := congrArg Prod.snd (hEq (show t∈Ioo (-ζ) (1+ζ) from ⟨by linarith [ht.1],by linarith [ht.2]⟩))
  have hPoint' : step W 0 t q=Φ (realTimeExt t) q := by
    simpa only [step,sub_zero,Γ] using hPoint
  have hTEq : realTimeExt t=unitTime t ht :=
    realTimeExt_eq_of_actual (t:=t) (unitTime t ht) rfl
  rw [hTEq] at hPoint'
  exact hPoint'

omit [T2Space S] [CompactSpace S] in
/-- α's actual spatial support lies in the true quarter source image, so
it vanishes at EVERY clock outside the actual closed 2r image. -/
theorem actual_relative_alpha_zero_outside
    (f : Scalar (S := S)) (p : I (S := S)) (idx : Fin 3)
    (ψ : OpenPartialHomeomorph (I (S := S)) Plane) (ε r δ σ : ℝ) (hr : 0 < r)
    (α : ParamScalar (S := S))
    (hSupp : tsupport (α:ℝ×S→ℝ) ⊆ paramInclusion '' relativeLocalPatch f p idx ψ ε r δ σ)
    (q : I (S := S)) (hq : (q:S) ∉ imageψ ψ (Metric.closedBall 0 (2*r))) (t : ℝ) :
    α (t,(q:S))=0 := by
  by_contra hA
  obtain ⟨z,hz,he⟩ := hSupp (subset_closure hA)
  have hEq : z=(t,q) := paramInclusion_isOpenEmbedding.isEmbedding.injective he
  have hPatch : (t,q) ∈ relativeLocalPatch f p idx ψ ε r δ σ := hEq ▸ hz
  have hSource : q ∈ ψ.source := hPatch.1.1.2.1
  have hRadius : ‖ψ q‖ < r/4 := by
    simpa only [mem_preimage,Metric.mem_ball,dist_zero_right] using hPatch.1.1.2.2
  apply hq
  refine ⟨ψ q,⟨ψ.map_source hSource,?_⟩,?_⟩
  · simpa only [Metric.mem_closedBall,dist_zero_right] using
      (show ‖ψ q‖ ≤ 2*r by linarith)
  · exact congrArg (Subtype.val:I (S := S)→S) (ψ.left_inv hSource)

omit [IsManifold boundaryModel ∞ S] [T2Space S] [CompactSpace S] in
/-- The generated scalar flow has its literal real velocity at ALL times. -/
theorem scalarFlow_actual_hasDerivAt {ε : ℝ} (hε : 0 < ε) (a δ x t : ℝ) :
    HasDerivAt (fun s:ℝ => scalarFlow ε a δ s x)
      (-2*ε*valueCutoff a δ (scalarFlow ε a δ t x)) t := by
  have h := (scalarFlow_complete hε a δ).2.1 x t
  convert! h.hasFDerivAt.hasDerivAt using 1
  change -2*ε*valueCutoff a δ (scalarFlow ε a δ t x) =
    (1:ℝ)*(-2*ε*valueCutoff a δ (scalarFlow ε a δ t x))
  rw [one_mul]

omit [T2Space S] [CompactSpace S] in
/-- χ=1 and the true exterior support separation give the SAME W's literal
exterior velocity on its actual time plateau. -/
theorem actualRelativeSpatialField_exterior_velocity
    (f M : Scalar (S := S)) (p : I (S := S)) (idx : Fin 3)
    (ψ : OpenPartialHomeomorph (I (S := S)) Plane) (ε r δ σ : ℝ)
    (hr : 0 < r) (hσ : 0 < σ) (α : ParamScalar (S := S)) (χe : Scalar (S := S))
    (hSupp : tsupport (α:ℝ×S→ℝ) ⊆ paramInclusion '' relativeLocalPatch f p idx ψ ε r δ σ)
    (R : ParamSection (S := S)) (V : (q:I (S := S)) → TangentSpace ordinaryModel q)
    (z : ℝ×I (S := S)) (ht : z.1 ∈ Icc (-σ/2) (1+σ/2))
    (hq : (z.2:S) ∉ imageψ ψ (Metric.closedBall 0 (2*r))) (hχ : χe (z.2:S)=1) :
    actualRelativeSpatialField f M p idx ψ ε δ σ α χe R V z =
      (-2*ε*valueCutoff (f (p:S)-ε) δ (f (z.2:S))) • V z.2 := by
  have hA := actual_relative_alpha_zero_outside f p idx ψ ε r δ σ hr α hSupp z.2 hq z.1
  have hω := relativeTimeCutoff_one hσ ht
  simp only [actualRelativeSpatialField,hω,one_mul,relativeVerticalField,paramInclusion,hA,
    zero_smul,zero_add,sub_zero,hχ,one_smul,sub_self,add_zero,liftSpatialField]
  change valueCutoff (f (p:S)-ε) δ (f (z.2:S)) • ((-2*ε) • V z.2) = _
  rw [smul_smul]
  congr 1
  ring
omit [CompactSpace S] in
/-- COMPLETE exterior transport is the SAME normalized Vext reparametrized
by the SAME generated scalar flow. The true compact tube, source separation,
original f-value and extra open clock buffer are checked before uniqueness. -/
theorem actualRelativeSpatialField_whole_exterior_formula
    (f M : Scalar (S := S)) (p : I (S := S)) (idx : Fin 3)
    (ψ : OpenPartialHomeomorph (I (S := S)) Plane) (ε r δ σ η τ : ℝ)
    (hSigned : SignedChart f p idx ψ ε r) (hInner : InnerBufferControl f p ε δ σ M)
    (hSmallη : ε < η/4) (hSmallτ : ε < τ/4)
    (α : ParamScalar (S := S)) (χe : Scalar (S := S))
    (hSupp : tsupport (α:ℝ×S→ℝ) ⊆ paramInclusion '' relativeLocalPatch f p idx ψ ε r δ σ)
    (R : ParamSection (S := S)) (Next Kext : Set (I (S := S)))
    (V : (q:I (S := S)) → TangentSpace ordinaryModel q) (Oext : Set S)
    (hCoarse : CoarseExteriorData f p ψ r η Next Kext V τ χe Oext)
    (K : Set (I (S := S))) (hK : IsCompact K)
    (hZero : ∀ t:ℝ, ∀ q ∉ K, actualRelativeSpatialField f M p idx ψ ε δ σ α χe R V (t,q)=0)
    (hW : ContMDiff augModel augModel.tangent ∞
      (fun z => (⟨z,clockField (actualRelativeSpatialField f M p idx ψ ε δ σ α χe R V) z⟩ :
        TangentBundle augModel (ℝ×I (S := S))))) :
    ∀ s0 ∈ Icc (0:ℝ) 1, ∀ s1 ∈ Icc (0:ℝ) 1, ∀ q:I (S := S),
      (q:S) ∉ imageψ ψ (Metric.ball 0 (3*r)) →
      f (q:S) ≤ f (p:S)+ε-2*ε*s0 →
      step (actualRelativeSpatialField f M p idx ψ ε δ σ α χe R V) s0 s1 q =
        SurfaceRegularLevelFlow.flow V
          (q,scalarFlow ε (f (p:S)-ε) δ (s1-s0) (f (q:S))-f (q:S)) := by
  let W := actualRelativeSpatialField f M p idx ψ ε δ σ α χe R V
  let a := f (p:S)-ε
  have hε := hSigned.2.1
  have hr := hSigned.1.2.2.2.2.2.2.2.1
  have hδ := hInner.1
  have hδε := hInner.2.1
  have hσ := hInner.2.2.1
  have hσSmall := hInner.2.2.2.1
  have hCopy := hCoarse
  rcases hCopy with ⟨hη,hBelow,hGap,hNext,hKext,hVzero,hV,hRegCover,hVnorm,hτ,hTube,
    hOext,hExtTrace,hχOne,hχBounds,hχCompact,hχSupp⟩
  obtain ⟨hVDom,hVCurve,hVJoint,hVId,hVAdd⟩ := SurfaceRegularLevelFlow.compact_support_flow
    V hV Kext hKext hVzero
  obtain ⟨hDom,hCurve,hJoint,hClock,hConf,hId,hAdd,hStep,hStepId⟩ :=
    compact_spatial_support_augmented_flow W hW K hK hZero
  have hScalarId := (scalarFlow_complete hε a δ).2.2.2.1
  intro s0 hs0 s1 hs1 q hOutside hLower
  by_cases hDeep : f (q:S) ≤ a-δ
  · rw [actualRelativeSpatialField_deep_step_identity f M p idx ψ ε δ σ hδ α χe R V
      K hK hZero hW q hDeep s0 s1,scalarFlow_deep_fixed hε hδ a (f (q:S)) hDeep (s1-s0),sub_self,hVId]
  · have hBase : (q:S) ∈ coarseExteriorBase f p ψ r η := by
      refine ⟨⟨?_,?_⟩,hOutside⟩
      · dsimp [a] at hDeep
        linarith
      · have hSub : 0 ≤ 2*ε*s0 := mul_nonneg (by positivity) hs0.1
        linarith
    let duration : ℝ→ℝ := fun s => scalarFlow ε a δ s (f (q:S))-f (q:S)
    let Γ : ℝ→ℝ×I (S := S) := fun s =>
      (s0+s,SurfaceRegularLevelFlow.flow V (q,duration s))
    let J : Set ℝ := Ioo (-σ/4-s0) (1+σ/4-s0)
    have hTubeFull : ∀ s ∈ J,
        (Γ s).2 ∈ Next ∧
        ((Γ s).2:S) ∉ imageψ ψ (Metric.closedBall 0 (2*r)) ∧
        χe ((Γ s).2:S)=1 ∧
        f ((Γ s).2:S)=scalarFlow ε a δ s (f (q:S)) ∧
        f ((Γ s).2:S)∈Ioo (f (p:S)-2*η) (f (p:S)+2*η) := by
      intro s hs
      have hsAbs : |s| < 2 := by
        rw [abs_lt]
        constructor <;> linarith [hs.1,hs.2,hs0.1,hs0.2]
      have hDisp : |duration s| < 4*ε :=
        (scalarFlow_displacement hε a δ s (f (q:S))).trans_lt
          (by nlinarith)
      have hTime : duration s ∈ Icc (-τ) τ := by
        obtain ⟨hl,hu⟩ := abs_lt.mp hDisp
        exact ⟨by linarith,by linarith⟩
      have hTimeWide : duration s ∈ Icc (-2*τ) (2*τ) :=
        ⟨by linarith [hTime.1],by linarith [hTime.2]⟩
      have hRetain := hTube q hBase (duration s) hTimeWide
      have hPlateau := hχOne _ (hExtTrace q hBase (duration s) hTime)
      have hValue := coarseExterior_flow_original_value f p ψ r η Next Kext V τ χe Oext
        hCoarse q hBase (duration s) hTimeWide
      have hBand := coarseExterior_flow_stays_strict_coarse_band f p ψ r η Next Kext V τ χe Oext
        hCoarse q hBase (duration s) hTimeWide (by linarith)
      refine ⟨hRetain.1,hRetain.2,hPlateau,?_,hBand⟩
      dsimp [Γ]
      rw [hValue]
      dsimp [duration]
      ring
    have hΓCurve : IsMIntegralCurveOn Γ (clockField W) J := by
      intro s hs
      have hGuards := hTubeFull s hs
      have hWt := actualRelativeSpatialField_exterior_velocity f M p idx ψ ε r δ σ hr hσ α χe
        hSupp R V (Γ s) ⟨by dsimp [Γ]; linarith [hs.1],by dsimp [Γ]; linarith [hs.2]⟩
        hGuards.2.1 hGuards.2.2.1
      rw [hGuards.2.2.2.1] at hWt
      have hDuration : HasDerivAt duration
          (-2*ε*valueCutoff a δ (scalarFlow ε a δ s (f (q:S)))) s :=
        (scalarFlow_actual_hasDerivAt hε a δ (f (q:S)) s).sub_const (f (q:S))
      have hSpace := (hVCurve q (duration s)).comp s hDuration.hasFDerivAt.hasMFDerivAt
      have hTime := ((hasDerivAt_id s).const_add s0).hasFDerivAt.hasMFDerivAt
      have hΓ := hTime.prodMk hSpace
      have hNative : HasMFDerivAt (𝓘(ℝ)) augModel Γ s
          ((1:ℝ→L[ℝ]ℝ).smulRight (clockField W (Γ s))) := by
        convert! hΓ using 1
        apply ContinuousLinearMap.ext
        intro v
        change v • ((NormedSpace.fromTangentSpace (𝕜:=ℝ) (s0+s)).symm 1,W (Γ s)) =
          (v • (1:ℝ),(v • (-2*ε*valueCutoff a δ (scalarFlow ε a δ s (f (q:S))))) • V (Γ s).2)
        change W (Γ s)=(-2*ε*valueCutoff a δ (scalarFlow ε a δ s (f (q:S)))) • V (Γ s).2 at hWt
        rw [hWt]
        simp only [Prod.smul_mk,smul_smul,smul_eq_mul]
        rfl
      exact hNative.hasMFDerivWithinAt
    have h0J : (0:ℝ)∈J := by constructor <;> linarith [hs0.1,hs0.2]
    have hInitial : augFlow W ((s0,q),0)=Γ 0 := by
      rw [hId]
      dsimp [Γ,duration]
      rw [hScalarId,sub_self,hVId,add_zero]
    let _ : IsManifold augModel 1 (ℝ×I (S := S)) := IsManifold.of_le (n:=∞) (by norm_num)
    have hW1 := hW.of_le (by norm_num : (1:ℕ∞ω) ≤ ∞)
    have hEq := isMIntegralCurveOn_Ioo_eqOn_of_contMDiff_boundaryless h0J hW1
      ((hCurve (s0,q)).isMIntegralCurveOn J) hΓCurve hInitial
    have hEnd : s1-s0∈J := by constructor <;> linarith [hs1.1,hs1.2]
    exact congrArg Prod.snd (hEq hEnd)

/-- The canonical ORIGINAL whole cuts carry actual native∞ manifolds and
the SAME relative endpoint flow/inverse. Original topology is unchanged. -/
theorem exists_actual_critical_native_endpoints
    (f M : Scalar (S := S)) (hBoundary : ∀ q:S, boundaryModel.IsBoundaryPoint q → f q=1)
    (p : I (S := S)) (idx : Fin 3) (ψ : OpenPartialHomeomorph (I (S := S)) Plane)
    (ε r δ σ : ℝ) (hSigned : SignedChart f p idx ψ ε r)
    (Φ : Time → OpenPartialHomeomorph (I (S := S)) (I (S := S)))
    (hMod : Modification f p idx ψ ε r M Φ) (hInner : InnerBufferControl f p ε δ σ M)
    (α : ParamScalar (S := S)) (χe : Scalar (S := S))
    (hαSupp : tsupport (α:ℝ×S→ℝ) ⊆ paramInclusion '' relativeLocalPatch f p idx ψ ε r δ σ)
    (Next : Set (I (S := S))) (V : (q:I (S := S)) → TangentSpace ordinaryModel q)
    (hVnorm : ∀ q ∈ Next, mvfderiv ordinaryModel (fun q:I (S := S) => f (q:S)) q (V q) = 1)
    (hχSupp : tsupport (χe:S→ℝ) ⊆ (Subtype.val:I (S := S)→S) ''
      (Next ∩ (Subtype.val ⁻¹' (imageψ ψ (Metric.closedBall 0 (2*r)))ᶜ)))
    (R : ParamSection (S := S)) (N : Set (ℝ×I (S := S))) (hN : IsOpen N)
    (hCover : paramInclusion ⁻¹' zeroSet (criticalLevelError f p ε M) (-3*σ/4) (1+3*σ/4) ⊆ N)
    (hNormalize : ∀ z ∈ N, spatialD (criticalLevelError f p ε M) z (R z).2=1)
    (K : Set (I (S := S))) (hK : IsCompact K)
    (hZero : ∀ t:ℝ, ∀ q ∉ K, actualRelativeSpatialField f M p idx ψ ε δ σ α χe R V (t,q)=0)
    (hW : ContMDiff augModel augModel.tangent ∞
      (fun z => (⟨z,clockField (actualRelativeSpatialField f M p idx ψ ε δ σ α χe R V) z⟩ :
        TangentBundle augModel (ℝ×I (S := S))))) :
    ∃ (ha : f (p:S)-ε<1) (_hRA : ∀ q:S, f q=f (p:S)-ε → ¬IsCritical f q)
      (hb : f (p:S)+ε<1) (hRB : ∀ q:S, f q=f (p:S)+ε → ¬IsCritical f q)
      (hBG : ∀ q:S, boundaryModel.IsBoundaryPoint q → modifiedScalar f M q=1)
      (hGA : ∀ q:S, modifiedScalar f M q=f (p:S)-ε → ¬IsCritical (modifiedScalar f M) q),
      let W := actualRelativeSpatialField f M p idx ψ ε δ σ α χe R V;
      let := nativeSublevelChartedSpace f hBoundary (f (p:S)+ε) hb hRB;
      let := nativeSublevelChartedSpace (modifiedScalar f M) hBG (f (p:S)-ε) ha hGA;
      IsManifold boundaryModel ∞ (Sublevel f (f (p:S)+ε)) ∧
      IsManifold boundaryModel ∞ (Sublevel (modifiedScalar f M) (f (p:S)-ε)) ∧
      ContMDiff boundaryModel boundaryModel ∞
        (Subtype.val:Sublevel f (f (p:S)+ε)→S) ∧
      ContMDiff boundaryModel boundaryModel ∞
        (Subtype.val:Sublevel (modifiedScalar f M) (f (p:S)-ε)→S) ∧
      ∃ d : Diffeomorph boundaryModel boundaryModel
        (Sublevel f (f (p:S)+ε)) (Sublevel (modifiedScalar f M) (f (p:S)-ε)) ∞,
        (∀ q, (d q:S)=(step W 0 1 (sublevelToInterior f hBoundary (f (p:S)+ε) hb q):S)) ∧
        (∀ q, (d.symm q:S)=(step W 1 0
          (sublevelToInterior (modifiedScalar f M) hBG (f (p:S)-ε) ha q):S)) ∧
        (∀ q : Sublevel f (f (p:S)+ε), f (q:S) ≤ f (p:S)-ε-δ → (d q:S)=(q:S)) ∧
        (∀ q : Sublevel (modifiedScalar f M) (f (p:S)-ε), f (q:S) ≤ f (p:S)-ε-δ → (d.symm q:S)=(q:S)) := by
  obtain ⟨ha,hRA,hb,hRB,hBG,hGA⟩ := actual_endpoint_regular_data f hBoundary p idx ψ ε r hSigned M Φ hMod
  let W := actualRelativeSpatialField f M p idx ψ ε δ σ α χe R V
  have hSign := actualRelativeSpatialField_closed_zero_and_sign_iff f M hBoundary p idx ψ ε r δ σ
    hSigned Φ hMod hInner α χe hαSupp Next V hVnorm hχSupp R N hN hCover hNormalize K hK hZero hW
  have hLe : ∀ q:I (S := S), modifiedScalar f M (step W 0 1 q:S) ≤ f (p:S)-ε ↔
      f (q:S) ≤ f (p:S)+ε := by
    intro q
    have h := (hSign 0 (by norm_num) 1 (by norm_num) q).2.1
    simp only [criticalLevelError_apply,zero_mul,one_mul,sub_zero] at h
    constructor
    · intro hq
      have hRho : f (step W 0 1 q:S)-M (step W 0 1 q:S)-(f (p:S)+ε-2*ε*1)≤0 := by
        change f (step W 0 1 q:S)-M (step W 0 1 q:S)≤f (p:S)-ε at hq
        linarith
      have hOld := h.mp hRho
      linarith
    · intro hq
      have hNew := h.mpr (by linarith)
      change f (step W 0 1 q:S)-M (step W 0 1 q:S)≤f (p:S)-ε
      linarith
  let := nativeSublevelChartedSpace f hBoundary (f (p:S)+ε) hb hRB
  let := nativeSublevelChartedSpace (modifiedScalar f M) hBG (f (p:S)-ε) ha hGA
  let d := endpointDiffeomorph f (modifiedScalar f M) hBoundary hBG (f (p:S)+ε) (f (p:S)-ε)
    hb ha hRB hGA W hW K hK hZero hLe
  have hForward : ∀ q, (d q:S)=(step W 0 1 (sublevelToInterior f hBoundary (f (p:S)+ε) hb q):S) :=
    fun _ => rfl
  have hInverse : ∀ q, (d.symm q:S)=(step W 1 0
      (sublevelToInterior (modifiedScalar f M) hBG (f (p:S)-ε) ha q):S) := fun _ => rfl
  refine ⟨ha,hRA,hb,hRB,hBG,hGA,native_sublevel_isManifold f hBoundary _ hb hRB,
    native_sublevel_isManifold (modifiedScalar f M) hBG _ ha hGA,
    native_sublevel_original_inclusion_contMDiff f hBoundary _ hb hRB,
    native_sublevel_original_inclusion_contMDiff (modifiedScalar f M) hBG _ ha hGA,
    d,hForward,hInverse,?_,?_⟩
  · intro q hq
    rw [hForward]
    exact congrArg (Subtype.val:I (S := S)→S)
      (actualRelativeSpatialField_deep_step_identity f M p idx ψ ε δ σ hInner.1 α χe R V
        K hK hZero hW (sublevelToInterior f hBoundary (f (p:S)+ε) hb q) hq 0 1)
  · intro q hq
    rw [hInverse]
    exact congrArg (Subtype.val:I (S := S)→S)
      (actualRelativeSpatialField_deep_step_identity f M p idx ψ ε δ σ hInner.1 α χe R V
        K hK hZero hW (sublevelToInterior (modifiedScalar f M) hBG (f (p:S)-ε) ha q) hq 1 0)
omit [T2Space S] [CompactSpace S] in
/-- The ACTUAL selected signed chart at an ORIGINAL global minimum has
index zero. The chart is not replaced after ε is selected. -/
theorem actual_signed_core_index_zero_of_original_minimum
    (f : Scalar (S := S)) (p : I (S := S)) (idx:Fin 3)
    (ψ:OpenPartialHomeomorph (I (S := S)) Plane) (r:ℝ)
    (hCore:SignedChartCore f p idx ψ r) (hMin:IsMinOn (f:S→ℝ) univ (p:S)) : idx=0 := by
  have hr:=hCore.2.2.2.2.2.2.2.1
  let y:Plane:=SurfaceRegularLevelAtlas.pairPlaneEquiv (r/2,0)
  have hY0:y 0=r/2:=actual_pairPlane_zero _
  have hY1:y 1=0:=actual_pairPlane_one _
  have hN:‖y‖^2=(r/2)^2:=by rw [actual_plane_norm_sq,hY0,hY1]; ring
  have hTarget:y∈ψ.target:=hCore.2.2.2.2.2.2.2.2
    (by simpa only [Metric.mem_closedBall,dist_zero_right] using
      (show ‖y‖≤4*r by nlinarith [norm_nonneg y]))
  have hFormula:=hCore.2.2.2.2.2.2.1 (ψ.symm y) (ψ.map_target hTarget)
  rw [ψ.right_inv hTarget] at hFormula
  have hLower:=hMin (mem_univ (ψ.symm y:S))
  change f (p:S)≤f (ψ.symm y:S) at hLower
  have hQ:0≤Q idx y:=by linarith
  fin_cases idx
  · rfl
  · change 0≤-y 0^2+y 1^2 at hQ
    rw [hY0,hY1] at hQ
    nlinarith
  · change 0≤-y 0^2-y 1^2 at hQ
    rw [hY0,hY1] at hQ
    nlinarith

/-- COMPLETE raw-critical construction. The SAME ψ/r, coarse +1 exterior
field/tube/original cutoff are generated BEFORE arbitrary εUpper; every
flow/matching/canonical endpoint below uses the literal SAME relative W. -/
theorem exists_actual_single_critical_surgery_bridge_on_signed_chart_core
    (f : Scalar (S := S))
    (hBoundary : ∀ q:S, boundaryModel.IsBoundaryPoint q → f q=1)
    (p : I (S := S)) (hp : IsNondegenerateInteriorCriticalPoint f p)
    (hc : f (p:S)<1) (hFinite : (criticalLocus f).Finite)
    (hValues : InjOn f (criticalLocus f))
    (idx : Fin 3) (ψ : OpenPartialHomeomorph (I (S := S)) Plane) (r : ℝ)
    (hCore : SignedChartCore f p idx ψ r) :
    ∃ (η τext : ℝ)
      (Next Kext : Set (I (S := S))) (Vext : (q:I (S := S))→TangentSpace ordinaryModel q)
      (χext : Scalar (S := S)) (Oext : Set S),
      CoarseExteriorData f p ψ r η Next Kext Vext τext χext Oext ∧
      ∀ εUpper:ℝ, 0<εUpper →
      ∃ (ε:ℝ) (M:Scalar (S := S)) (Φ:Time→OpenPartialHomeomorph (I (S := S)) (I (S := S)))
        (ha:f (p:S)-ε<1) (hRA:∀q:S,f q=f (p:S)-ε→¬IsCritical f q)
        (hb:f (p:S)+ε<1) (hRB:∀q:S,f q=f (p:S)+ε→¬IsCritical f q)
        (hBG:∀q:S,boundaryModel.IsBoundaryPoint q→modifiedScalar f M q=1)
        (hGA:∀q:S,modifiedScalar f M q=f (p:S)-ε→¬IsCritical (modifiedScalar f M) q)
        (δ σ:ℝ) (P0:Set (I (S := S))) (W:SpatialSection (S := S)) (Kspace:Set (I (S := S)))
        (α:ParamScalar (S := S)) (Oα:Set (ℝ×S)) (N Kparam:Set (ℝ×I (S := S)))
        (R:ParamSection (S := S)),
        ε<εUpper ∧ ε<η/4 ∧ ε<τext/4 ∧ SignedChart f p idx ψ ε r ∧
        Modification f p idx ψ ε r M Φ ∧ EndpointCoverage f p idx ψ ε M ∧
        EndpointMaps f hBoundary p idx ψ ε ha hRA ∧ InnerBufferControl f p ε δ σ M ∧
        W=actualRelativeSpatialField f M p idx ψ ε δ σ α χext R Vext ∧
        IsOpen Oα ∧ paramInclusion '' actualCellTrace idx ψ ε Φ⊆Oα ∧
        (∀z∈Oα,α z=1) ∧ (∀z,0≤α z∧α z≤1) ∧ IsCompact (tsupport (α:ℝ×S→ℝ)) ∧
        tsupport (α:ℝ×S→ℝ)⊆paramInclusion '' relativeLocalPatch f p idx ψ ε r δ σ ∧
        IsOpen N ∧ paramInclusion ⁻¹' zeroSet (criticalLevelError f p ε M) (-3*σ/4) (1+3*σ/4)⊆N ∧
        IsCompact Kparam ∧ (∀z∉Kparam,R z=0) ∧
        ContMDiff augModel augModel.tangent ∞
          (fun z=>(⟨z,R z⟩:TangentBundle augModel (ℝ×I (S := S)))) ∧
        (∀z,(R z).1=0) ∧ (∀z∈N,spatialD (criticalLevelError f p ε M) z (R z).2=1) ∧
        IsOpen P0 ∧ cellPreimages idx ψ ε⊆P0 ∧ P0⊆port ψ r ∧
        IsCompact Kspace ∧ (∀t:ℝ,∀q∉Kspace,W (t,q)=0) ∧
        ContMDiff augModel augModel.tangent ∞
          (fun z=>(⟨z,clockField W z⟩:TangentBundle augModel (ℝ×I (S := S)))) ∧
        (∀z:ℝ×I (S := S),maximalIntegralCurveInterval (clockField W) z=univ) ∧
        ContMDiff (augModel.prod (𝓘(ℝ))) augModel ∞ (augFlow W) ∧
        (∀a b:ℝ,∃e:Diffeomorph ordinaryModel ordinaryModel (I (S := S)) (I (S := S)) ∞,
          (e:I (S := S)→I (S := S))=step W a b ∧ (e.symm:I (S := S)→I (S := S))=step W b a) ∧
        (∀q∈P0,∀t:ℝ,∀ ht : t ∈ Icc (0:ℝ) 1,step W 0 t q=Φ (unitTime t ht) q) ∧
        (∀q:I (S := S),f (q:S)≤f (p:S)-ε-δ→∀a b:ℝ,step W a b q=q) ∧
        (∀t:ℝ,∃e:Diffeomorph (𝓘(ℝ)) (𝓘(ℝ)) ℝ ℝ ∞,
          (e:ℝ→ℝ)=scalarFlow ε (f (p:S)-ε) δ t ∧
          (e.symm:ℝ→ℝ)=scalarFlow ε (f (p:S)-ε) δ (-t)) ∧
        (∀t:ℝ,StrictMono (scalarFlow ε (f (p:S)-ε) δ t)) ∧
        (∀t s:ℝ,|scalarFlow ε (f (p:S)-ε) δ t s-s|≤2*ε*|t|) ∧
        (∀t∈Icc (0:ℝ) 1,scalarFlow ε (f (p:S)-ε) δ t (f (p:S)+ε)=f (p:S)+ε-2*ε*t) ∧
        (∀s0∈Icc (0:ℝ) 1,∀s1∈Icc (0:ℝ) 1,∀q:I (S := S),
          (q:S)∉imageψ ψ (Metric.ball 0 (3*r))→f (q:S)≤f (p:S)+ε-2*ε*s0→
          step W s0 s1 q=SurfaceRegularLevelFlow.flow Vext
            (q,scalarFlow ε (f (p:S)-ε) δ (s1-s0) (f (q:S))-f (q:S))) ∧
        (∀s0∈Icc (0:ℝ) 1,∀s1∈Icc (0:ℝ) 1,∀q:I (S := S),
          (criticalLevelError f p ε M (s1,(step W s0 s1 q:S))=0↔criticalLevelError f p ε M (s0,(q:S))=0) ∧
          (criticalLevelError f p ε M (s1,(step W s0 s1 q:S))≤0↔criticalLevelError f p ε M (s0,(q:S))≤0) ∧
          (criticalLevelError f p ε M (s1,(step W s0 s1 q:S))<0↔criticalLevelError f p ε M (s0,(q:S))<0)) ∧
        letI := nativeSublevelChartedSpace f hBoundary (f (p:S)+ε) hb hRB;
        letI := nativeSublevelChartedSpace (modifiedScalar f M) hBG (f (p:S)-ε) ha hGA;
        IsManifold boundaryModel ∞ (Sublevel f (f (p:S)+ε)) ∧
        IsManifold boundaryModel ∞ (Sublevel (modifiedScalar f M) (f (p:S)-ε)) ∧
        ContMDiff boundaryModel boundaryModel ∞ (Subtype.val:Sublevel f (f (p:S)+ε)→S) ∧
        ContMDiff boundaryModel boundaryModel ∞ (Subtype.val:Sublevel (modifiedScalar f M) (f (p:S)-ε)→S) ∧
        ∃d:Diffeomorph boundaryModel boundaryModel
          (Sublevel f (f (p:S)+ε)) (Sublevel (modifiedScalar f M) (f (p:S)-ε)) ∞,
          (∀q,(d q:S)=(step W 0 1 (sublevelToInterior f hBoundary (f (p:S)+ε) hb q):S)) ∧
          (∀q,(d.symm q:S)=(step W 1 0
            (sublevelToInterior (modifiedScalar f M) hBG (f (p:S)-ε) ha q):S)) ∧
          (∀ q : Sublevel f (f (p:S)+ε),f (q:S)≤f (p:S)-ε-δ→(d q:S)=(q:S)) ∧
          (∀ q : Sublevel (modifiedScalar f M) (f (p:S)-ε),f (q:S)≤f (p:S)-ε-δ→(d.symm q:S)=(q:S)) := by
  have hpC := ((nondegenerateInteriorCriticalPoint_iff f.contMDiff p).mp hp).1
  obtain ⟨η,Next,Kext,Vext,τext,χext,Oext,hCoarse⟩ :=
    exists_actual_coarse_exterior f hBoundary p hpC hc hFinite hValues idx ψ r hCore
  refine ⟨η,τext,Next,Kext,Vext,χext,Oext,hCoarse,?_⟩
  intro εUpper hUpper
  have hCopy := hCoarse
  rcases hCopy with ⟨hη,hBelow,hGap,hNext,hKext,hVzero,hV,hRegCover,hVnorm,hτ,hTube,
    hOext,hExtTrace,hχOne,hχBounds,hχCompact,hχSupp⟩
  obtain ⟨ε,M,Φ,ha,hRA,hb,hRB,hBG,hGA,hεUpper,hεη,hετ,hSigned,hMod,hCoverage,hMaps,hInner⟩ :=
    exists_small_same_chart_modification_after_coarse f hBoundary p hp hc hFinite hValues idx ψ r hCore
      hη hτ εUpper hUpper
  let δ:=ε/8
  let σ:ℝ:=1/128
  obtain ⟨α,Oα,N,Kparam,R,Kspace,hOα,hTrace,hαOne,hαBounds,hαCompact,hαSupp,
    hN,hCover,hKparam,hRZero,hR,hR0,hNormalize,hKspace,hWZero,hW,hAll,hFlow,hEs,hDeep⟩ :=
    exists_actual_relative_field_whole_flow f hBoundary p idx ψ ε r hSigned M Φ hMod
      η Next Kext Vext τext χext Oext hCoarse (δ := δ) (σ := σ)
      hInner.1 hInner.2.2.1 hInner.2.2.2.1
  let W:=actualRelativeSpatialField f M p idx ψ ε δ σ α χext R Vext
  obtain ⟨P0,ζ,hP0,hCP0,hPport,hζ,hζσ,hGuards⟩ :=
    exists_actual_matching_source_buffer f p idx ψ ε r δ σ hSigned M Φ hMod
      hInner.2.2.1 hInner.2.2.2.1 α Oα hOα hTrace hαOne hαSupp
  have hMatching := actual_Phi_same_relative_step_matching f M p idx ψ ε r δ σ hSigned Φ hMod
    hInner.1 hInner.2.2.1 α χext R Vext P0 ζ hζ hPport hGuards Kspace hKspace hWZero hW
  have hSigns := actualRelativeSpatialField_closed_zero_and_sign_iff f M hBoundary p idx ψ ε r δ σ
    hSigned Φ hMod hInner α χext hαSupp Next Vext hVnorm hχSupp R N hN hCover hNormalize
    Kspace hKspace hWZero hW
  have hExterior := actualRelativeSpatialField_whole_exterior_formula f M p idx ψ ε r δ σ η τext
    hSigned hInner hεη hετ α χext hαSupp R Next Kext Vext Oext hCoarse Kspace hKspace hWZero hW
  obtain ⟨haE,hRAE,hbE,hRBE,hBGE,hGAE,hSourceMan,hTargetMan,hSourceIncl,hTargetIncl,
    d,hForward,hInverse,hDDeep,hDInvDeep⟩ := exists_actual_critical_native_endpoints f M hBoundary p idx ψ
    ε r δ σ hSigned Φ hMod hInner α χext hαSupp Next Vext hVnorm hχSupp R N hN hCover hNormalize
    Kspace hKspace hWZero hW
  refine ⟨ε,M,Φ,ha,hRA,hb,hRB,hBG,hGA,δ,σ,P0,W,Kspace,α,Oα,N,Kparam,R,
    hεUpper,hεη,hετ,hSigned,hMod,hCoverage,hMaps,hInner,rfl,
    hOα,hTrace,hαOne,hαBounds,hαCompact,hαSupp,hN,hCover,hKparam,hRZero,hR,hR0,hNormalize,
    hP0,hCP0,hPport,hKspace,hWZero,hW,hAll,hFlow,hEs,hMatching,hDeep,?_,?_,?_,?_,
    hExterior,hSigns,hSourceMan,hTargetMan,hSourceIncl,hTargetIncl,d,hForward,hInverse,hDDeep,hDInvDeep⟩
  · intro t
    exact ⟨scalarDiffeomorph hSigned.2.1 (f (p:S)-ε) δ t,rfl,rfl⟩
  · exact fun t=>scalarFlow_strictMono hSigned.2.1 (f (p:S)-ε) δ t
  · exact fun t s=>scalarFlow_displacement hSigned.2.1 (f (p:S)-ε) δ t s
  · intro t ht
    have h:=scalarFlow_upper_boundary_unit_time hSigned.2.1 hInner.1 (f (p:S)-ε) t ht
    dsimp only [δ]
    convert h using 1 <;> ring

/-- Full raw principal: the SAME signed core is selected before coarse data
and BEFORE every arbitrary positive small-scale bound. -/
theorem exists_actual_single_critical_surgery_bridge
    (f : Scalar (S := S))
    (hBoundary : ∀ q:S, boundaryModel.IsBoundaryPoint q → f q=1)
    (p : I (S := S)) (hp : IsNondegenerateInteriorCriticalPoint f p)
    (hc : f (p:S)<1) (hFinite : (criticalLocus f).Finite)
    (hValues : InjOn f (criticalLocus f)) :
    ∃ (idx : Fin 3) (ψ : OpenPartialHomeomorph (I (S := S)) Plane) (r η τext : ℝ)
      (Next Kext : Set (I (S := S))) (Vext : (q:I (S := S))→TangentSpace ordinaryModel q)
      (χext : Scalar (S := S)) (Oext : Set S),
      SignedChartCore f p idx ψ r ∧ CoarseExteriorData f p ψ r η Next Kext Vext τext χext Oext ∧
      ∀ εUpper:ℝ, 0<εUpper →
      ∃ (ε:ℝ) (M:Scalar (S := S)) (Φ:Time→OpenPartialHomeomorph (I (S := S)) (I (S := S)))
        (ha:f (p:S)-ε<1) (hRA:∀q:S,f q=f (p:S)-ε→¬IsCritical f q)
        (hb:f (p:S)+ε<1) (hRB:∀q:S,f q=f (p:S)+ε→¬IsCritical f q)
        (hBG:∀q:S,boundaryModel.IsBoundaryPoint q→modifiedScalar f M q=1)
        (hGA:∀q:S,modifiedScalar f M q=f (p:S)-ε→¬IsCritical (modifiedScalar f M) q)
        (δ σ:ℝ) (P0:Set (I (S := S))) (W:SpatialSection (S := S)) (Kspace:Set (I (S := S)))
        (α:ParamScalar (S := S)) (Oα:Set (ℝ×S)) (N Kparam:Set (ℝ×I (S := S)))
        (R:ParamSection (S := S)),
        ε<εUpper ∧ ε<η/4 ∧ ε<τext/4 ∧ SignedChart f p idx ψ ε r ∧
        Modification f p idx ψ ε r M Φ ∧ EndpointCoverage f p idx ψ ε M ∧
        EndpointMaps f hBoundary p idx ψ ε ha hRA ∧ InnerBufferControl f p ε δ σ M ∧
        W=actualRelativeSpatialField f M p idx ψ ε δ σ α χext R Vext ∧
        IsOpen Oα ∧ paramInclusion '' actualCellTrace idx ψ ε Φ⊆Oα ∧
        (∀z∈Oα,α z=1) ∧ (∀z,0≤α z∧α z≤1) ∧ IsCompact (tsupport (α:ℝ×S→ℝ)) ∧
        tsupport (α:ℝ×S→ℝ)⊆paramInclusion '' relativeLocalPatch f p idx ψ ε r δ σ ∧
        IsOpen N ∧ paramInclusion ⁻¹' zeroSet (criticalLevelError f p ε M) (-3*σ/4) (1+3*σ/4)⊆N ∧
        IsCompact Kparam ∧ (∀z∉Kparam,R z=0) ∧
        ContMDiff augModel augModel.tangent ∞
          (fun z=>(⟨z,R z⟩:TangentBundle augModel (ℝ×I (S := S)))) ∧
        (∀z,(R z).1=0) ∧ (∀z∈N,spatialD (criticalLevelError f p ε M) z (R z).2=1) ∧
        IsOpen P0 ∧ cellPreimages idx ψ ε⊆P0 ∧ P0⊆port ψ r ∧
        IsCompact Kspace ∧ (∀t:ℝ,∀q∉Kspace,W (t,q)=0) ∧
        ContMDiff augModel augModel.tangent ∞
          (fun z=>(⟨z,clockField W z⟩:TangentBundle augModel (ℝ×I (S := S)))) ∧
        (∀z:ℝ×I (S := S),maximalIntegralCurveInterval (clockField W) z=univ) ∧
        ContMDiff (augModel.prod (𝓘(ℝ))) augModel ∞ (augFlow W) ∧
        (∀a b:ℝ,∃e:Diffeomorph ordinaryModel ordinaryModel (I (S := S)) (I (S := S)) ∞,
          (e:I (S := S)→I (S := S))=step W a b ∧ (e.symm:I (S := S)→I (S := S))=step W b a) ∧
        (∀q∈P0,∀t:ℝ,∀ ht : t ∈ Icc (0:ℝ) 1,step W 0 t q=Φ (unitTime t ht) q) ∧
        (∀q:I (S := S),f (q:S)≤f (p:S)-ε-δ→∀a b:ℝ,step W a b q=q) ∧
        (∀t:ℝ,∃e:Diffeomorph (𝓘(ℝ)) (𝓘(ℝ)) ℝ ℝ ∞,
          (e:ℝ→ℝ)=scalarFlow ε (f (p:S)-ε) δ t ∧
          (e.symm:ℝ→ℝ)=scalarFlow ε (f (p:S)-ε) δ (-t)) ∧
        (∀t:ℝ,StrictMono (scalarFlow ε (f (p:S)-ε) δ t)) ∧
        (∀t s:ℝ,|scalarFlow ε (f (p:S)-ε) δ t s-s|≤2*ε*|t|) ∧
        (∀t∈Icc (0:ℝ) 1,scalarFlow ε (f (p:S)-ε) δ t (f (p:S)+ε)=f (p:S)+ε-2*ε*t) ∧
        (∀s0∈Icc (0:ℝ) 1,∀s1∈Icc (0:ℝ) 1,∀q:I (S := S),
          (q:S)∉imageψ ψ (Metric.ball 0 (3*r))→f (q:S)≤f (p:S)+ε-2*ε*s0→
          step W s0 s1 q=SurfaceRegularLevelFlow.flow Vext
            (q,scalarFlow ε (f (p:S)-ε) δ (s1-s0) (f (q:S))-f (q:S))) ∧
        (∀s0∈Icc (0:ℝ) 1,∀s1∈Icc (0:ℝ) 1,∀q:I (S := S),
          (criticalLevelError f p ε M (s1,(step W s0 s1 q:S))=0↔criticalLevelError f p ε M (s0,(q:S))=0) ∧
          (criticalLevelError f p ε M (s1,(step W s0 s1 q:S))≤0↔criticalLevelError f p ε M (s0,(q:S))≤0) ∧
          (criticalLevelError f p ε M (s1,(step W s0 s1 q:S))<0↔criticalLevelError f p ε M (s0,(q:S))<0)) ∧
        letI := nativeSublevelChartedSpace f hBoundary (f (p:S)+ε) hb hRB;
        letI := nativeSublevelChartedSpace (modifiedScalar f M) hBG (f (p:S)-ε) ha hGA;
        IsManifold boundaryModel ∞ (Sublevel f (f (p:S)+ε)) ∧
        IsManifold boundaryModel ∞ (Sublevel (modifiedScalar f M) (f (p:S)-ε)) ∧
        ContMDiff boundaryModel boundaryModel ∞ (Subtype.val:Sublevel f (f (p:S)+ε)→S) ∧
        ContMDiff boundaryModel boundaryModel ∞ (Subtype.val:Sublevel (modifiedScalar f M) (f (p:S)-ε)→S) ∧
        ∃d:Diffeomorph boundaryModel boundaryModel
          (Sublevel f (f (p:S)+ε)) (Sublevel (modifiedScalar f M) (f (p:S)-ε)) ∞,
          (∀q,(d q:S)=(step W 0 1 (sublevelToInterior f hBoundary (f (p:S)+ε) hb q):S)) ∧
          (∀q,(d.symm q:S)=(step W 1 0
            (sublevelToInterior (modifiedScalar f M) hBG (f (p:S)-ε) ha q):S)) ∧
          (∀ q : Sublevel f (f (p:S)+ε),f (q:S)≤f (p:S)-ε-δ→(d q:S)=(q:S)) ∧
          (∀ q : Sublevel (modifiedScalar f M) (f (p:S)-ε),f (q:S)≤f (p:S)-ε-δ→(d.symm q:S)=(q:S)) := by
  obtain ⟨idx,ψ,r,hCore⟩ := exists_signed_chart_core f p hp
  obtain ⟨η,τext,Next,Kext,Vext,χext,Oext,hCoarse,hScale⟩ :=
    exists_actual_single_critical_surgery_bridge_on_signed_chart_core f hBoundary p hp hc hFinite hValues
      idx ψ r hCore
  exact ⟨idx,ψ,r,η,τext,Next,Kext,Vext,χext,Oext,hCore,hCoarse,hScale⟩


/-- Strict sign on every actual closed two-clock interval, from the SAME
relative field and the continuous coefficient barrier. -/
theorem actualRelativeSpatialField_closed_strict_sign_iff
    (f M : Scalar (S := S)) (hBoundary : ∀ q:S, boundaryModel.IsBoundaryPoint q → f q=1)
    (p : I (S := S)) (idx : Fin 3) (ψ : OpenPartialHomeomorph (I (S := S)) Plane)
    (ε r δ σ : ℝ) (hSigned : SignedChart f p idx ψ ε r)
    (Φ : Time → OpenPartialHomeomorph (I (S := S)) (I (S := S)))
    (hMod : Modification f p idx ψ ε r M Φ) (hInner : InnerBufferControl f p ε δ σ M)
    (α : ParamScalar (S := S)) (χe : Scalar (S := S))
    (hαSupp : tsupport (α:ℝ×S→ℝ) ⊆ paramInclusion '' relativeLocalPatch f p idx ψ ε r δ σ)
    (Next : Set (I (S := S))) (V : (q:I (S := S)) → TangentSpace ordinaryModel q)
    (hVnorm : ∀ q ∈ Next, mvfderiv ordinaryModel (fun q:I (S := S) => f (q:S)) q (V q) = 1)
    (hχSupp : tsupport (χe:S→ℝ) ⊆ (Subtype.val:I (S := S)→S) ''
      (Next ∩ (Subtype.val ⁻¹' (imageψ ψ (Metric.closedBall 0 (2*r)))ᶜ)))
    (R : ParamSection (S := S)) (N : Set (ℝ×I (S := S))) (hN : IsOpen N)
    (hCover : paramInclusion ⁻¹' zeroSet (criticalLevelError f p ε M) (-3*σ/4) (1+3*σ/4) ⊆ N)
    (hNormalize : ∀ z ∈ N, spatialD (criticalLevelError f p ε M) z (R z).2=1)
    (K : Set (I (S := S))) (hK : IsCompact K)
    (hZero : ∀ t:ℝ, ∀ q ∉ K, actualRelativeSpatialField f M p idx ψ ε δ σ α χe R V (t,q)=0)
    (hW : ContMDiff augModel augModel.tangent ∞
      (fun z => (⟨z,clockField (actualRelativeSpatialField f M p idx ψ ε δ σ α χe R V) z⟩ :
        TangentBundle augModel (ℝ×I (S := S))))) :
    let W := actualRelativeSpatialField f M p idx ψ ε δ σ α χe R V;
    ∀ a ∈ Icc (0:ℝ) 1, ∀ b ∈ Icc (0:ℝ) 1, ∀ q:I (S := S),
      f (step W a b q:S)-b*M (step W a b q:S)<f (p:S)+ε-2*ε*b ↔
      f (q:S)-a*M (q:S)<f (p:S)+ε-2*ε*a := by
  dsimp only
  intro a ha b hb q
  simpa only [criticalLevelError_apply,sub_lt_zero] using
    (actualRelativeSpatialField_closed_zero_and_sign_iff f M hBoundary p idx ψ ε r δ σ hSigned Φ hMod hInner α χe hαSupp Next V hVnorm hχSupp R N hN hCover hNormalize K hK hZero hW a ha b hb q).2.2

/-- Entire moving sublevel membership on every actual closed two-clock
interval, including BOTH endpoints and every point. -/
theorem actualRelativeSpatialField_closed_sublevel_iff
    (f M : Scalar (S := S)) (hBoundary : ∀ q:S, boundaryModel.IsBoundaryPoint q → f q=1)
    (p : I (S := S)) (idx : Fin 3) (ψ : OpenPartialHomeomorph (I (S := S)) Plane)
    (ε r δ σ : ℝ) (hSigned : SignedChart f p idx ψ ε r)
    (Φ : Time → OpenPartialHomeomorph (I (S := S)) (I (S := S)))
    (hMod : Modification f p idx ψ ε r M Φ) (hInner : InnerBufferControl f p ε δ σ M)
    (α : ParamScalar (S := S)) (χe : Scalar (S := S))
    (hαSupp : tsupport (α:ℝ×S→ℝ) ⊆ paramInclusion '' relativeLocalPatch f p idx ψ ε r δ σ)
    (Next : Set (I (S := S))) (V : (q:I (S := S)) → TangentSpace ordinaryModel q)
    (hVnorm : ∀ q ∈ Next, mvfderiv ordinaryModel (fun q:I (S := S) => f (q:S)) q (V q) = 1)
    (hχSupp : tsupport (χe:S→ℝ) ⊆ (Subtype.val:I (S := S)→S) ''
      (Next ∩ (Subtype.val ⁻¹' (imageψ ψ (Metric.closedBall 0 (2*r)))ᶜ)))
    (R : ParamSection (S := S)) (N : Set (ℝ×I (S := S))) (hN : IsOpen N)
    (hCover : paramInclusion ⁻¹' zeroSet (criticalLevelError f p ε M) (-3*σ/4) (1+3*σ/4) ⊆ N)
    (hNormalize : ∀ z ∈ N, spatialD (criticalLevelError f p ε M) z (R z).2=1)
    (K : Set (I (S := S))) (hK : IsCompact K)
    (hZero : ∀ t:ℝ, ∀ q ∉ K, actualRelativeSpatialField f M p idx ψ ε δ σ α χe R V (t,q)=0)
    (hW : ContMDiff augModel augModel.tangent ∞
      (fun z => (⟨z,clockField (actualRelativeSpatialField f M p idx ψ ε δ σ α χe R V) z⟩ :
        TangentBundle augModel (ℝ×I (S := S))))) :
    let W := actualRelativeSpatialField f M p idx ψ ε δ σ α χe R V;
    ∀ a ∈ Icc (0:ℝ) 1, ∀ b ∈ Icc (0:ℝ) 1, ∀ q:I (S := S),
      f (step W a b q:S)-b*M (step W a b q:S)≤f (p:S)+ε-2*ε*b ↔
      f (q:S)-a*M (q:S)≤f (p:S)+ε-2*ε*a := by
  dsimp only
  intro a ha b hb q
  simpa only [criticalLevelError_apply,sub_nonpos] using
    (actualRelativeSpatialField_closed_zero_and_sign_iff f M hBoundary p idx ψ ε r δ σ hSigned Φ hMod hInner α χe hαSupp Next V hVnorm hχSupp R N hN hCover hNormalize K hK hZero hW a ha b hb q).2.1

omit [IsManifold boundaryModel ∞ S] [T2Space S] [CompactSpace S] in
/-- The generated literal scalar diffeomorphism is increasing for ALL real
clocks; the separate upper-value translation is restricted to actual [0,1]. -/
theorem scalarDiffeomorph_strictMono {ε : ℝ} (hε : 0<ε) (a δ t:ℝ) :
    StrictMono (scalarDiffeomorph hε a δ t) := scalarFlow_strictMono hε a δ t



/-- Transparent whole canonical native endpoint constructor for the literal
SAME relative field. Its level guards are the generated actual endpoint data;
no alternative W, flow, diffeomorphism, atlas or matching is an input. -/
def actualCriticalEndpointDiffeomorph
    (f M : Scalar (S := S)) (hBoundary : ∀ q:S, boundaryModel.IsBoundaryPoint q → f q=1)
    (p : I (S := S)) (idx : Fin 3) (ψ : OpenPartialHomeomorph (I (S := S)) Plane)
    (ε r δ σ : ℝ) (hSigned : SignedChart f p idx ψ ε r)
    (Φ : Time → OpenPartialHomeomorph (I (S := S)) (I (S := S)))
    (hMod : Modification f p idx ψ ε r M Φ) (hInner : InnerBufferControl f p ε δ σ M)
    (α : ParamScalar (S := S)) (χe : Scalar (S := S))
    (hαSupp : tsupport (α:ℝ×S→ℝ) ⊆ paramInclusion '' relativeLocalPatch f p idx ψ ε r δ σ)
    (Next : Set (I (S := S))) (V : (q:I (S := S)) → TangentSpace ordinaryModel q)
    (hVnorm : ∀ q ∈ Next, mvfderiv ordinaryModel (fun q:I (S := S) => f (q:S)) q (V q) = 1)
    (hχSupp : tsupport (χe:S→ℝ) ⊆ (Subtype.val:I (S := S)→S) ''
      (Next ∩ (Subtype.val ⁻¹' (imageψ ψ (Metric.closedBall 0 (2*r)))ᶜ)))
    (R : ParamSection (S := S)) (N : Set (ℝ×I (S := S))) (hN : IsOpen N)
    (hCover : paramInclusion ⁻¹' zeroSet (criticalLevelError f p ε M) (-3*σ/4) (1+3*σ/4) ⊆ N)
    (hNormalize : ∀ z ∈ N, spatialD (criticalLevelError f p ε M) z (R z).2=1)
    (K : Set (I (S := S))) (hK : IsCompact K)
    (hZero : ∀ t:ℝ, ∀ q ∉ K, actualRelativeSpatialField f M p idx ψ ε δ σ α χe R V (t,q)=0)
    (hW : ContMDiff augModel augModel.tangent ∞
      (fun z => (⟨z,clockField (actualRelativeSpatialField f M p idx ψ ε δ σ α χe R V) z⟩ :
        TangentBundle augModel (ℝ×I (S := S)))))
    (ha:f (p:S)-ε<1) (hb:f (p:S)+ε<1)
    (hRB:∀q:S,f q=f (p:S)+ε→¬IsCritical f q)
    (hBG:∀q:S,boundaryModel.IsBoundaryPoint q→modifiedScalar f M q=1)
    (hGA:∀q:S,modifiedScalar f M q=f (p:S)-ε→¬IsCritical (modifiedScalar f M) q) :
    letI:=nativeSublevelChartedSpace f hBoundary (f (p:S)+ε) hb hRB;
    letI:=nativeSublevelChartedSpace (modifiedScalar f M) hBG (f (p:S)-ε) ha hGA;
    Diffeomorph boundaryModel boundaryModel (Sublevel f (f (p:S)+ε))
      (Sublevel (modifiedScalar f M) (f (p:S)-ε)) ∞ := by
  let W:=actualRelativeSpatialField f M p idx ψ ε δ σ α χe R V
  have hLe:∀q:I (S:=S),modifiedScalar f M (step W 0 1 q:S)≤f (p:S)-ε ↔
      f (q:S)≤f (p:S)+ε := by
    intro q
    have h:=actualRelativeSpatialField_closed_sublevel_iff f M hBoundary p idx ψ ε r δ σ
      hSigned Φ hMod hInner α χe hαSupp Next V hVnorm hχSupp R N hN hCover hNormalize K hK hZero hW
      0 (by norm_num) 1 (by norm_num) q
    simp only [zero_mul,one_mul,mul_zero,sub_zero] at h
    constructor
    · intro hq
      change f (step W 0 1 q:S)-M (step W 0 1 q:S)≤f (p:S)-ε at hq
      have hz:=h.mp (by linarith)
      exact hz
    · intro hq
      have hz:=h.mpr hq
      change f (step W 0 1 q:S)-M (step W 0 1 q:S)≤f (p:S)-ε
      linarith
  exact endpointDiffeomorph f (modifiedScalar f M) hBoundary hBG (f (p:S)+ε) (f (p:S)-ε)
    hb ha hRB hGA W hW K hK hZero hLe



section ActualNativeEndpointEquations
variable
    (f M : Scalar (S := S)) (hBoundary : ∀ q:S, boundaryModel.IsBoundaryPoint q → f q=1)
    (p : I (S := S)) (idx : Fin 3) (ψ : OpenPartialHomeomorph (I (S := S)) Plane)
    (ε r δ σ : ℝ) (hSigned : SignedChart f p idx ψ ε r)
    (Φ : Time → OpenPartialHomeomorph (I (S := S)) (I (S := S)))
    (hMod : Modification f p idx ψ ε r M Φ) (hInner : InnerBufferControl f p ε δ σ M)
    (α : ParamScalar (S := S)) (χe : Scalar (S := S))
    (hαSupp : tsupport (α:ℝ×S→ℝ) ⊆ paramInclusion '' relativeLocalPatch f p idx ψ ε r δ σ)
    (Next : Set (I (S := S))) (V : (q:I (S := S)) → TangentSpace ordinaryModel q)
    (hVnorm : ∀ q ∈ Next, mvfderiv ordinaryModel (fun q:I (S := S) => f (q:S)) q (V q) = 1)
    (hχSupp : tsupport (χe:S→ℝ) ⊆ (Subtype.val:I (S := S)→S) ''
      (Next ∩ (Subtype.val ⁻¹' (imageψ ψ (Metric.closedBall 0 (2*r)))ᶜ)))
    (R : ParamSection (S := S)) (N : Set (ℝ×I (S := S))) (hN : IsOpen N)
    (hCover : paramInclusion ⁻¹' zeroSet (criticalLevelError f p ε M) (-3*σ/4) (1+3*σ/4) ⊆ N)
    (hNormalize : ∀ z ∈ N, spatialD (criticalLevelError f p ε M) z (R z).2=1)
    (K : Set (I (S := S))) (hK : IsCompact K)
    (hZero : ∀ t:ℝ, ∀ q ∉ K, actualRelativeSpatialField f M p idx ψ ε δ σ α χe R V (t,q)=0)
    (hW : ContMDiff augModel augModel.tangent ∞
      (fun z => (⟨z,clockField (actualRelativeSpatialField f M p idx ψ ε δ σ α χe R V) z⟩ :
        TangentBundle augModel (ℝ×I (S := S)))))
    (ha:f (p:S)-ε<1) (hb:f (p:S)+ε<1)
    (hRB:∀q:S,f q=f (p:S)+ε→¬IsCritical f q)
    (hBG:∀q:S,boundaryModel.IsBoundaryPoint q→modifiedScalar f M q=1)
    (hGA:∀q:S,modifiedScalar f M q=f (p:S)-ε→¬IsCritical (modifiedScalar f M) q)

/-- Every point of the ENTIRE original upper cut has this literal forward
map. The carrier/topology and endpoint atlas are the frozen canonical ones. -/
theorem actualCriticalEndpointDiffeomorph_apply (q:Sublevel f (f (p:S)+ε)) :
    letI:=nativeSublevelChartedSpace f hBoundary (f (p:S)+ε) hb hRB;
    letI:=nativeSublevelChartedSpace (modifiedScalar f M) hBG (f (p:S)-ε) ha hGA;
    ((actualCriticalEndpointDiffeomorph f M hBoundary p idx ψ ε r δ σ hSigned Φ hMod hInner α χe hαSupp Next V hVnorm hχSupp R N hN hCover hNormalize K hK hZero hW ha hb hRB hBG hGA) q:S)=
      (step (actualRelativeSpatialField f M p idx ψ ε δ σ α χe R V) 0 1
        (sublevelToInterior f hBoundary (f (p:S)+ε) hb q):S) := rfl

/-- Every point of the ENTIRE modified lower cut has the literal reverse
SAME flow. Its native smoothness is independently checked by Unit lift. -/
theorem actualCriticalEndpointDiffeomorph_symm_apply
    (q:Sublevel (modifiedScalar f M) (f (p:S)-ε)) :
    letI:=nativeSublevelChartedSpace f hBoundary (f (p:S)+ε) hb hRB;
    letI:=nativeSublevelChartedSpace (modifiedScalar f M) hBG (f (p:S)-ε) ha hGA;
    ((actualCriticalEndpointDiffeomorph f M hBoundary p idx ψ ε r δ σ hSigned Φ hMod hInner α χe hαSupp Next V hVnorm hχSupp R N hN hCover hNormalize K hK hZero hW ha hb hRB hBG hGA).symm q:S)=
      (step (actualRelativeSpatialField f M p idx ψ ε δ σ α χe R V) 1 0
        (sublevelToInterior (modifiedScalar f M) hBG (f (p:S)-ε) ha q):S) := rfl

omit [T2Space S] [CompactSpace S] in
/-- Both native endpoint inclusions are smooth into the ORIGINAL surface,
with the original subtype topologies and independent canonical level charts. -/
theorem actualCriticalEndpointDiffeomorph_original_inclusions_contMDiff :
    letI:=nativeSublevelChartedSpace f hBoundary (f (p:S)+ε) hb hRB;
    letI:=nativeSublevelChartedSpace (modifiedScalar f M) hBG (f (p:S)-ε) ha hGA;
    ContMDiff boundaryModel boundaryModel ∞ (Subtype.val:Sublevel f (f (p:S)+ε)→S)∧
    ContMDiff boundaryModel boundaryModel ∞
      (Subtype.val:Sublevel (modifiedScalar f M) (f (p:S)-ε)→S) :=
  ⟨native_sublevel_original_inclusion_contMDiff f hBoundary _ hb hRB,
    native_sublevel_original_inclusion_contMDiff (modifiedScalar f M) hBG _ ha hGA⟩

/-- BOTH actual native maps are smooth; no private transported atlas is
substituted for either canonical endpoint atlas. -/
theorem actualCriticalEndpointDiffeomorph_both_contMDiff :
    letI:=nativeSublevelChartedSpace f hBoundary (f (p:S)+ε) hb hRB;
    letI:=nativeSublevelChartedSpace (modifiedScalar f M) hBG (f (p:S)-ε) ha hGA;
    ContMDiff boundaryModel boundaryModel ∞ (actualCriticalEndpointDiffeomorph f M hBoundary p idx ψ ε r δ σ hSigned Φ hMod hInner α χe hαSupp Next V hVnorm hχSupp R N hN hCover hNormalize K hK hZero hW ha hb hRB hBG hGA)∧
    ContMDiff boundaryModel boundaryModel ∞ (actualCriticalEndpointDiffeomorph f M hBoundary p idx ψ ε r δ σ hSigned Φ hMod hInner α χe hαSupp Next V hVnorm hχSupp R N hN hCover hNormalize K hK hZero hW ha hb hRB hBG hGA).symm := by
  let :=nativeSublevelChartedSpace f hBoundary (f (p:S)+ε) hb hRB
  let :=nativeSublevelChartedSpace (modifiedScalar f M) hBG (f (p:S)-ε) ha hGA
  exact ⟨(actualCriticalEndpointDiffeomorph f M hBoundary p idx ψ ε r δ σ hSigned Φ hMod hInner α χe hαSupp Next V hVnorm hχSupp R N hN hCover hNormalize K hK hZero hW ha hb hRB hBG hGA).contMDiff,(actualCriticalEndpointDiffeomorph f M hBoundary p idx ψ ε r δ σ hSigned Φ hMod hInner α χe hαSupp Next V hVnorm hχSupp R N hN hCover hNormalize K hK hZero hW ha hb hRB hBG hGA).symm.contMDiff⟩
end ActualNativeEndpointEquations



omit [T2Space S] [CompactSpace S] in
/-- A genuine nonzero point of the WHOLE birth cell is moved by the SAME
actual Phi at time one. It is generated from the selected chart/epsilon,
not an input desired moving point or a noncompact model surrogate. -/
theorem exists_actual_birth_nonstationary_complete_cell
    (f : Scalar (S:=S)) (p:I (S:=S)) (ψ:OpenPartialHomeomorph (I (S:=S)) Plane)
    (ε r:ℝ) (hSigned:SignedChart f p 0 ψ ε r) (M:Scalar (S:=S))
    (Φ:Time→OpenPartialHomeomorph (I (S:=S)) (I (S:=S)))
    (hMod:Modification f p 0 ψ ε r M Φ) :
    ∃q:I (S:=S),q∈cellPreimages 0 ψ ε ∧ Φ (unitTime 1 (by norm_num)) q≠q := by
  have hε:=hSigned.2.1
  have hr:=hSigned.1.2.2.2.2.2.2.2.1
  have hSmall:=hSigned.2.2.1
  let y:Plane:=SurfaceRegularLevelAtlas.pairPlaneEquiv (Real.sqrt ε,0)
  have hyNorm:‖y‖^2=ε := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp [Fin.sum_univ_two,y,actual_pairPlane_one,Real.sq_sqrt hε.le]
  have hyCell:y∈endpointCellCoordinates 0 ε := by
    change y∈Metric.closedBall 0 (Real.sqrt (2*ε))
    rw [Metric.mem_closedBall,dist_zero_right]
    nlinarith [norm_nonneg y,Real.sqrt_nonneg (2*ε),Real.sq_sqrt (show 0≤2*ε by positivity)]
  let x:=Linv 0 ε (unitTime 1 (by norm_num)) y
  let q:=ψ.symm x
  have hxRadius:‖x‖<r/4:=(actual_cell_coordinate_preimage_bounds 0 hε hr hSmall hyCell).1
  have hxTarget:x∈ψ.target := by
    apply hSigned.1.2.2.2.2.2.2.2.2
    rw [Metric.mem_closedBall,dist_zero_right]
    linarith
  have hqCell:q∈cellPreimages 0 ψ ε:=⟨x,⟨y,hyCell,rfl⟩,rfl⟩
  have hqPort:=(actual_cellPreimages_compact_and_port f p 0 ψ ε r hSigned).2.1 hqCell
  have hψq:ψ q=x:=ψ.right_inv hxTarget
  have hLxy:L 0 ε (unitTime 1 (by norm_num)) x=y:=
    ((model_match_contract 0 ε hε).2.2.1 (unitTime 1 (by norm_num))).2 y
  have hLNorm:‖L 0 ε (unitTime 1 (by norm_num)) x‖^2=2*‖x‖^2 := by
    change ‖Real.sqrt (1+(1:ℝ)) • x‖^2=2*‖x‖^2
    have hTwo:(1+(1:ℝ))=2:=by norm_num
    rw [hTwo,norm_smul,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg 2),mul_pow,
      Real.sq_sqrt (by norm_num : (0:ℝ)≤2)]
  have hxy:x≠y := by
    intro he
    rw [hLxy,he,hyNorm] at hLNorm
    linarith
  refine ⟨q,hqCell,?_⟩
  intro he
  have hCoord:=(hMod.2.2.2.2.2.2.2.2.2.1 (unitTime 1 (by norm_num)) q hqPort).1
  rw [he,hψq,hLxy] at hCoord
  exact hxy hCoord



omit [CompactSpace S] in
/-- Reverse SAME-flow matching on the ACTUAL Phi image of P0 only. Every
partial-homeomorphism source/target guard is discharged. This does not
extend Phi matching to a larger band containing extra old deep points. -/
theorem actual_Phi_same_relative_inverse_step_matching
    (f M : Scalar (S := S)) (p : I (S := S)) (idx : Fin 3)
    (ψ : OpenPartialHomeomorph (I (S := S)) Plane) (ε r δ σ : ℝ)
    (hSigned : SignedChart f p idx ψ ε r)
    (Φ : Time → OpenPartialHomeomorph (I (S := S)) (I (S := S)))
    (hMod : Modification f p idx ψ ε r M Φ) (hδ : 0 < δ) (hσ : 0 < σ)
    (α : ParamScalar (S := S)) (χe : Scalar (S := S))
    (R : ParamSection (S := S)) (V : (q:I (S := S)) → TangentSpace ordinaryModel q)
    (P0 : Set (I (S := S))) (ζ : ℝ) (hζ : 0 < ζ) (hPport : P0 ⊆ port ψ r)
    (hGuards : ∀ q ∈ P0, ∀ t : ℝ, ∀ _ht : t ∈ Ioo (-ζ) (1+ζ),
      ∃ T : Time, (T:ℝ)=t ∧ α (t,(Φ T q:S))=1 ∧
        (t,Φ T q) ∈ relativeLocalPatch f p idx ψ ε r δ σ)
    (K : Set (I (S := S))) (hK : IsCompact K)
    (hZero : ∀ t:ℝ, ∀ q ∉ K, actualRelativeSpatialField f M p idx ψ ε δ σ α χe R V (t,q)=0)
    (hW : ContMDiff augModel augModel.tangent ∞
      (fun z => (⟨z,clockField (actualRelativeSpatialField f M p idx ψ ε δ σ α χe R V) z⟩ :
        TangentBundle augModel (ℝ×I (S := S))))) :
    ∀ t:ℝ,∀ ht:t∈Icc (0:ℝ) 1,
      (∀q∈P0,step (actualRelativeSpatialField f M p idx ψ ε δ σ α χe R V) t 0
        (Φ (unitTime t ht) q)=q)∧
      (∀y∈(Φ (unitTime t ht)) '' P0,
        step (actualRelativeSpatialField f M p idx ψ ε δ σ α χe R V) t 0 y=
          (Φ (unitTime t ht)).symm y) := by
  intro t ht
  let W:=actualRelativeSpatialField f M p idx ψ ε δ σ α χe R V
  have hForward:=actual_Phi_same_relative_step_matching f M p idx ψ ε r δ σ hSigned Φ hMod hδ hσ α χe R V P0 ζ hζ hPport hGuards K hK hZero hW
  have hBack:∀q∈P0,step W t 0 (Φ (unitTime t ht) q)=q := by
    intro q hq
    have hInv:step W t 0 (step W 0 t q)=q:=(stepDiffeomorph W hW K hK hZero 0 t).left_inv q
    rw [hForward q hq t ht] at hInv
    exact hInv
  refine ⟨hBack,?_⟩
  rintro y ⟨q,hq,rfl⟩
  have hSource:q∈(Φ (unitTime t ht)).source := by
    rw [(hMod.2.2.2.2.2.2.2.2.1 (unitTime t ht)).1]
    exact hPport hq
  rw [hBack q hq,(Φ (unitTime t ht)).left_inv hSource]

end KnotHolonomy.Geometry.SurfaceCriticalHandleTransport
