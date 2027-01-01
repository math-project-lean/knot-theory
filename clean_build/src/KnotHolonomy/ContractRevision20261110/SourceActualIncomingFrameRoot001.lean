import KnotHolonomy.ContractRevision20261110.SourceActualIncomingFrameCircle001
import KnotHolonomy.ContractRevision20261109.SourceNormalTensorDescent

/-!
Actual local roots of the original unknot frame change, followed by the
literal original positive deck overlap. The phase neighborhood is chosen
before any normal variable. No global root of the original framing is
assumed. Constancy on a connected overlap follows from the already proved
covering map of the same native radius-preserving normal cover.
-/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false

open Set Function Filter Topology Manifold Metric
open scoped Topology ContDiff Manifold

namespace KnotHolonomy.ContractRevision20261110.SourceActualIncomingFrameRoot001

open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.SingularAnalysis.CompatibleCover
open KnotHolonomy.FullContracts20261013.ASDAdjoint
open KnotHolonomy.ContractRevision20261109.SourceNormalCoverDeckFiber
open KnotHolonomy.ContractRevision20261109.SourceNativeAngleCovering
open SourceNativeComplexCover SourceNativeComplexRoot SourceNativeNonlinearLift SourceNativeLiftDeck
open SourceActualIncomingFrameCircle001

theorem incoming_nativeComplexCover_div (n : ℕ) (z w : ℂ) (hw : w ≠ 0) :
    nativeComplexCover n (z / w) = nativeComplexCover n z / nativeComplexCover n w := by
  apply (eq_div_iff (nativeComplexCover_ne_zero n hw)).mpr
  rw [← nativeComplexCover_mul, div_mul_cancel₀ z hw]

def incomingFrameAngle (θ : ℝ) : ℂ := incomingFrameCoefficient (Circle.exp θ)

theorem incomingFrameAngle_smooth : ContDiff ℝ ∞ incomingFrameAngle :=
  (incomingFrameCoefficient_smooth.comp contMDiff_circleExp).contDiff

theorem incomingFrameAngle_norm (θ : ℝ) : ‖incomingFrameAngle θ‖ = 1 :=
  incomingFrameCoefficient_norm _

theorem incomingFrameAngle_ne_zero (θ : ℝ) : incomingFrameAngle θ ≠ 0 := by
  intro h
  have hn := incomingFrameAngle_norm θ
  rw [h, norm_zero] at hn
  norm_num at hn

def incomingCircleRootDomain (s₀ : Circle) : TopologicalSpace.Opens Circle where
  carrier := {s | 0 < (incomingFrameCoefficient s / incomingFrameCoefficient s₀).re}
  is_open' := isOpen_lt continuous_const
    (Complex.continuous_re.comp (incomingFrameCoefficient_smooth.continuous.div_const _))

theorem incomingFrameCoefficient_ne_zero (s : Circle) : incomingFrameCoefficient s ≠ 0 := by
  intro h
  have hn := incomingFrameCoefficient_norm s
  rw [h, norm_zero] at hn
  norm_num at hn

theorem incomingCircleRootDomain_center (s₀ : Circle) : s₀ ∈ incomingCircleRootDomain s₀ := by
  change 0 < (incomingFrameCoefficient s₀ / incomingFrameCoefficient s₀).re
  rw [div_self (incomingFrameCoefficient_ne_zero s₀)]
  norm_num

def incomingCircleFrameRoot (n : ℕ) (hn : 0 < n) (s₀ s : Circle) : ℂ :=
  nativeCoefficientRoot n hn (incomingFrameCoefficient s₀) *
    positiveComplexTotalRoot n hn (incomingFrameCoefficient s / incomingFrameCoefficient s₀)

theorem incomingCircleFrameRoot_cover (n : ℕ) (hn : 0 < n) (s₀ s : Circle)
    (hs : s ∈ incomingCircleRootDomain s₀) :
    nativeComplexCover n (incomingCircleFrameRoot n hn s₀ s) = incomingFrameCoefficient s := by
  rw [incomingCircleFrameRoot, nativeComplexCover_mul, nativeCoefficientRoot_cover,
    positiveComplexTotalRoot_cover n hn _ hs]
  field_simp [incomingFrameCoefficient_ne_zero s₀]

theorem incomingCircleFrameRoot_norm (n : ℕ) (hn : 0 < n) (s₀ s : Circle)
    (hs : s ∈ incomingCircleRootDomain s₀) : ‖incomingCircleFrameRoot n hn s₀ s‖ = 1 := by
  rw [← nativeComplexCover_norm n, incomingCircleFrameRoot_cover n hn s₀ s hs,
    incomingFrameCoefficient_norm]

theorem incomingCircleFrameRoot_smoothAt (n : ℕ) (hn : 0 < n) (s₀ s : Circle)
    (hs : s ∈ incomingCircleRootDomain s₀) :
    ContMDiffAt (𝓡 1) 𝓘(ℝ, ℂ) ∞ (incomingCircleFrameRoot n hn s₀) s := by
  have hdiv : ContDiff ℝ ∞ (fun w : ℂ => w / incomingFrameCoefficient s₀) :=
    contDiff_id.div_const _
  have hratio : ContMDiffAt (𝓡 1) 𝓘(ℝ, ℂ) ∞
      (fun t => incomingFrameCoefficient t / incomingFrameCoefficient s₀) s :=
    hdiv.contDiffAt.comp_contMDiffAt incomingFrameCoefficient_smooth.contMDiffAt
  have hroot : ContMDiffAt (𝓡 1) 𝓘(ℝ, ℂ) ∞
      (fun t => positiveComplexTotalRoot n hn
        (incomingFrameCoefficient t / incomingFrameCoefficient s₀)) s :=
    ContDiffAt.comp_contMDiffAt (I := 𝓡 1)
      (g := positiveComplexTotalRoot n hn)
      (f := fun t : Circle => incomingFrameCoefficient t / incomingFrameCoefficient s₀)
      (x := s) (positiveComplexTotalRoot_smoothAt n hn _ hs) hratio
  have hmul : ContDiff ℝ ∞
      (fun w : ℂ => nativeCoefficientRoot n hn (incomingFrameCoefficient s₀) * w) :=
    contDiff_const.mul contDiff_id
  exact hmul.contDiffAt.comp_contMDiffAt hroot

def incomingFrameRootDomain (θ₀ : ℝ) : TopologicalSpace.Opens ℝ where
  carrier := {θ | 0 < (incomingFrameAngle θ / incomingFrameAngle θ₀).re}
  is_open' := isOpen_lt continuous_const
    (Complex.continuous_re.comp (incomingFrameAngle_smooth.continuous.div_const _))

theorem incomingFrameRootDomain_center (θ₀ : ℝ) : θ₀ ∈ incomingFrameRootDomain θ₀ := by
  change 0 < (incomingFrameAngle θ₀ / incomingFrameAngle θ₀).re
  rw [div_self (incomingFrameAngle_ne_zero θ₀)]
  norm_num

def incomingFrameLocalRoot (n : ℕ) (hn : 0 < n) (θ₀ θ : ℝ) : ℂ :=
  nativeCoefficientRoot n hn (incomingFrameAngle θ₀) *
    positiveComplexTotalRoot n hn (incomingFrameAngle θ / incomingFrameAngle θ₀)

theorem incomingCircleFrameRoot_angle (n : ℕ) (hn : 0 < n) (θ₀ θ : ℝ) :
    incomingCircleFrameRoot n hn (Circle.exp θ₀) (Circle.exp θ) =
      incomingFrameLocalRoot n hn θ₀ θ := rfl

theorem incomingFrameLocalRoot_exp_eq (n : ℕ) (hn : 0 < n) (θ₀ θ θ' : ℝ)
    (he : Circle.exp θ = Circle.exp θ') :
    incomingFrameLocalRoot n hn θ₀ θ = incomingFrameLocalRoot n hn θ₀ θ' := by
  simp only [incomingFrameLocalRoot, incomingFrameAngle, he]

theorem incomingFrameLocalRoot_cover (n : ℕ) (hn : 0 < n) (θ₀ θ : ℝ)
    (hθ : θ ∈ incomingFrameRootDomain θ₀) :
    nativeComplexCover n (incomingFrameLocalRoot n hn θ₀ θ) = incomingFrameAngle θ := by
  rw [incomingFrameLocalRoot, nativeComplexCover_mul, nativeCoefficientRoot_cover,
    positiveComplexTotalRoot_cover n hn _ hθ]
  field_simp [incomingFrameAngle_ne_zero θ₀]

theorem incomingFrameLocalRoot_norm (n : ℕ) (hn : 0 < n) (θ₀ θ : ℝ)
    (hθ : θ ∈ incomingFrameRootDomain θ₀) : ‖incomingFrameLocalRoot n hn θ₀ θ‖ = 1 := by
  rw [← nativeComplexCover_norm n, incomingFrameLocalRoot_cover n hn θ₀ θ hθ,
    incomingFrameAngle_norm]

theorem incomingFrameLocalRoot_ne_zero (n : ℕ) (hn : 0 < n) (θ₀ θ : ℝ)
    (hθ : θ ∈ incomingFrameRootDomain θ₀) : incomingFrameLocalRoot n hn θ₀ θ ≠ 0 := by
  intro h
  have hp := incomingFrameLocalRoot_norm n hn θ₀ θ hθ
  rw [h, norm_zero] at hp
  norm_num at hp

theorem incomingFrameLocalRoot_smoothAt (n : ℕ) (hn : 0 < n) (θ₀ θ : ℝ)
    (hθ : θ ∈ incomingFrameRootDomain θ₀) :
    ContDiffAt ℝ ∞ (incomingFrameLocalRoot n hn θ₀) θ := by
  have hroot : ContDiffAt ℝ ∞
      (fun t : ℝ => positiveComplexTotalRoot n hn
        (incomingFrameAngle t / incomingFrameAngle θ₀)) θ :=
    ContDiffAt.comp θ (g := positiveComplexTotalRoot n hn)
      (f := fun t : ℝ => incomingFrameAngle t / incomingFrameAngle θ₀)
      (positiveComplexTotalRoot_smoothAt n hn _ hθ)
      (incomingFrameAngle_smooth.contDiffAt.div_const _)
  change ContDiffAt ℝ ∞
    (fun t : ℝ => nativeCoefficientRoot n hn (incomingFrameAngle θ₀) *
      positiveComplexTotalRoot n hn (incomingFrameAngle t / incomingFrameAngle θ₀)) θ
  exact contDiffAt_const.mul hroot

theorem exists_incomingFrameLocalRoot_interval (n : ℕ) (hn : 0 < n) (θ₀ : ℝ) :
    ∃ r : ℝ, 0 < r ∧ ball θ₀ r ⊆ incomingFrameRootDomain θ₀ ∧
      ContDiffOn ℝ ∞ (incomingFrameLocalRoot n hn θ₀) (ball θ₀ r) ∧
      ∀ θ ∈ ball θ₀ r,
        nativeComplexCover n (incomingFrameLocalRoot n hn θ₀ θ) = incomingFrameAngle θ ∧
        ‖incomingFrameLocalRoot n hn θ₀ θ‖ = 1 := by
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp
    ((incomingFrameRootDomain θ₀).isOpen.mem_nhds (incomingFrameRootDomain_center θ₀))
  exact ⟨r, hr, hsub,
    fun θ hθ => (incomingFrameLocalRoot_smoothAt n hn θ₀ θ (hsub hθ)).contDiffWithinAt,
    fun θ hθ => ⟨incomingFrameLocalRoot_cover n hn θ₀ θ (hsub hθ),
      incomingFrameLocalRoot_norm n hn θ₀ θ (hsub hθ)⟩⟩

theorem incoming_native_roots_deck (n : ℕ) (hn : 0 < n) (a b : ℂ)
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (he : nativeComplexCover n a = nativeComplexCover n b) :
    ∃ k : ℤ, a = (deckCircle n k : ℂ) * b := by
  have hb0 : b ≠ 0 := by
    intro h
    rw [h, norm_zero] at hb
    norm_num at hb
  have hnorm : ‖a / b‖ = 1 := by rw [norm_div, ha, hb, div_self one_ne_zero]
  let c : Circle := ⟨a / b, mem_sphere_zero_iff_norm.mpr hnorm⟩
  have hc : c ^ n = 1 := by
    apply Subtype.ext
    change (c : ℂ) ^ n = 1
    rw [← nativeComplexCover_circle]
    change nativeComplexCover n (a / b) = 1
    rw [incoming_nativeComplexCover_div n a b hb0, he,
      div_self (nativeComplexCover_ne_zero n hb0)]
  obtain ⟨k, hk⟩ := rootOfUnity_eq_original_deckCircle n hn c hc
  refine ⟨k, ?_⟩
  have hval : a / b = (deckCircle n k : ℂ) := congrArg (fun x : Circle => (x : ℂ)) hk
  exact (div_eq_iff hb0).mp hval

/-- A genuine connected-family deck theorem for the same native cover.
The hypotheses concern proved local roots, not original SOURCE inputs. -/
theorem incoming_native_roots_deck_constant
    {X : Type*} [TopologicalSpace X] [PreconnectedSpace X]
    (n : ℕ) (hn : 0 < n) (a b : X → ℂ)
    (ha : Continuous a) (hb : Continuous b)
    (han : ∀ x, ‖a x‖ = 1) (hbn : ∀ x, ‖b x‖ = 1)
    (he : ∀ x, nativeComplexCover n (a x) = nativeComplexCover n (b x)) (x₀ : X) :
    ∃ k : ℤ, ∀ x, a x = (deckCircle n k : ℂ) * b x := by
  have hb0 (x : X) : b x ≠ 0 := by
    intro h
    have hh := hbn x
    rw [h, norm_zero] at hh
    norm_num at hh
  have hrn (x : X) : ‖a x / b x‖ = 1 := by
    rw [norm_div, han x, hbn x, div_self one_ne_zero]
  have hr0 (x : X) : Complex.orthonormalBasisOneI.repr (a x / b x) ≠ 0 := by
    intro h
    have hh : ‖Complex.orthonormalBasisOneI.repr (a x / b x)‖ = 1 := by
      rw [Complex.orthonormalBasisOneI.repr.norm_map, hrn x]
    rw [h, norm_zero] at hh
    norm_num at hh
  let r : X → PuncturedNativeNormal :=
    fun x => ⟨Complex.orthonormalBasisOneI.repr (a x / b x), hr0 x⟩
  have hr : Continuous r :=
    (Complex.orthonormalBasisOneI.repr.continuous.comp (ha.div hb hb0)).subtype_mk _
  have hc (x : X) : nativeComplexCover n (a x / b x) = 1 := by
    rw [incoming_nativeComplexCover_div n _ _ (hb0 x), he x,
      div_self (nativeComplexCover_ne_zero n (hb0 x))]
  have hconst (x y : X) : actualPuncturedNormalCover n (r x) = actualPuncturedNormalCover n (r y) := by
    apply Subtype.ext
    apply Complex.orthonormalBasisOneI.repr.symm.injective
    exact (hc x).trans (hc y).symm
  have heq (x : X) : a x / b x = a x₀ / b x₀ := by
    have h := (actualPuncturedNormalCover_isCoveringMap n hn).const_of_comp hr hconst x x₀
    have hv := congrArg (fun v : PuncturedNativeNormal => v.val) h
    exact Complex.orthonormalBasisOneI.repr.injective hv
  obtain ⟨k, hk⟩ := incoming_native_roots_deck n hn (a x₀) (b x₀)
    (han x₀) (hbn x₀) (he x₀)
  refine ⟨k, fun x => ?_⟩
  apply (div_eq_iff (hb0 x)).mp
  rw [heq x, hk, mul_div_cancel_right₀ _ (hb0 x₀)]

theorem incomingFrameLocalRoot_overlap_deck (n : ℕ) (hn : 0 < n)
    (θ₀ θ₁ : ℝ) (U : Set ℝ) (hU : IsPreconnected U)
    (h₀ : U ⊆ incomingFrameRootDomain θ₀) (h₁ : U ⊆ incomingFrameRootDomain θ₁)
    (θ₂ : ℝ) (h₂ : θ₂ ∈ U) :
    ∃ k : ℤ, ∀ θ ∈ U,
      incomingFrameLocalRoot n hn θ₀ θ =
        (deckCircle n k : ℂ) * incomingFrameLocalRoot n hn θ₁ θ := by
  letI : PreconnectedSpace U := Subtype.preconnectedSpace hU
  have hcont (θa : ℝ) (hUa : U ⊆ incomingFrameRootDomain θa) :
      Continuous (fun p : U => incomingFrameLocalRoot n hn θa p.val) := by
    rw [continuous_iff_continuousAt]
    intro p
    exact (incomingFrameLocalRoot_smoothAt n hn θa p.val (hUa p.property)).continuousAt.comp
      continuous_subtype_val.continuousAt
  obtain ⟨k, hk⟩ := incoming_native_roots_deck_constant n hn
    (fun p : U => incomingFrameLocalRoot n hn θ₀ p.val)
    (fun p : U => incomingFrameLocalRoot n hn θ₁ p.val)
    (hcont θ₀ h₀) (hcont θ₁ h₁)
    (fun p => incomingFrameLocalRoot_norm n hn θ₀ p.val (h₀ p.property))
    (fun p => incomingFrameLocalRoot_norm n hn θ₁ p.val (h₁ p.property))
    (fun p => (incomingFrameLocalRoot_cover n hn θ₀ p.val (h₀ p.property)).trans
      (incomingFrameLocalRoot_cover n hn θ₁ p.val (h₁ p.property)).symm) ⟨θ₂, h₂⟩
  exact ⟨k, fun θ hθ => hk ⟨θ, hθ⟩⟩

/-- Intrinsic circle overlaps do not choose or equate real-angle branches. -/
theorem incomingCircleFrameRoot_overlap_deck (n : ℕ) (hn : 0 < n)
    (s₀ s₁ : Circle) (U : Set Circle) (hU : IsPreconnected U)
    (h₀ : U ⊆ incomingCircleRootDomain s₀) (h₁ : U ⊆ incomingCircleRootDomain s₁)
    (s₂ : Circle) (h₂ : s₂ ∈ U) :
    ∃ k : ℤ, ∀ s ∈ U,
      incomingCircleFrameRoot n hn s₀ s =
        (deckCircle n k : ℂ) * incomingCircleFrameRoot n hn s₁ s := by
  letI : PreconnectedSpace U := Subtype.preconnectedSpace hU
  have hcont (sa : Circle) (hUa : U ⊆ incomingCircleRootDomain sa) :
      Continuous (fun p : U => incomingCircleFrameRoot n hn sa p.val) := by
    rw [continuous_iff_continuousAt]
    intro p
    exact (incomingCircleFrameRoot_smoothAt n hn sa p.val (hUa p.property)).continuousAt.comp
      continuous_subtype_val.continuousAt
  obtain ⟨k, hk⟩ := incoming_native_roots_deck_constant n hn
    (fun p : U => incomingCircleFrameRoot n hn s₀ p.val)
    (fun p : U => incomingCircleFrameRoot n hn s₁ p.val)
    (hcont s₀ h₀) (hcont s₁ h₁)
    (fun p => incomingCircleFrameRoot_norm n hn s₀ p.val (h₀ p.property))
    (fun p => incomingCircleFrameRoot_norm n hn s₁ p.val (h₁ p.property))
    (fun p => (incomingCircleFrameRoot_cover n hn s₀ p.val (h₀ p.property)).trans
      (incomingCircleFrameRoot_cover n hn s₁ p.val (h₁ p.property)).symm) ⟨s₂, h₂⟩
  exact ⟨k, fun s hs => hk ⟨s, hs⟩⟩

#print axioms exists_incomingFrameLocalRoot_interval
#print axioms incomingFrameLocalRoot_overlap_deck
#print axioms incomingCircleFrameRoot_overlap_deck

end KnotHolonomy.ContractRevision20261110.SourceActualIncomingFrameRoot001
end
