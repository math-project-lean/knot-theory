import KnotHolonomy.ProofExecution20261113.OriginalPoleBiotSavartLocallyExactNotGlobally
import KnotHolonomy.Dots.Development.FlatCorrespondence.PrimitiveLinearTransport
import KnotHolonomy.Dots.Development.FlatCorrespondence.PrimitiveCorrectionSection

noncomputable section
open Set Filter Function MeasureTheory Manifold Topology Bundle
open scoped Topology InnerProductSpace ContDiff Manifold unitInterval
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 6000000

open KnotHolonomy.Unknotting.KnotType (Representative S3)
open KnotHolonomy.Unknotting.SphereChart (euclideanCoordinates)
open KnotHolonomy.Dots.Development.SphereIntegration (rotatedChart rotatedChartInverse)
open KnotHolonomy.Dots.Development.FlatCorrespondence

local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "T" => (2 * Real.pi)
local notation "Q" => Path.Homotopic.Quotient

namespace KnotHolonomy.ProofExecution20261113.OriginalPoleBiotSavartBasedCirclePeriod

section PrimitiveTransport

variable {U : Set E} (ho : IsOpen U)
variable (α : E → E →L[ℝ] ℝ)
variable (hloc : ∀ (a : E) (ρ : ℝ), Metric.ball a ρ ⊆ U →
    ∃ f : E → ℝ, ∀ x ∈ Metric.ball a ρ, HasFDerivAt f (α x) x)

private def ballRadius (i : U) : ℝ := (Metric.isOpen_iff.mp ho i.1 i.2).choose

private theorem ballRadius_pos (i : U) : 0 < ballRadius ho i :=
  (Metric.isOpen_iff.mp ho i.1 i.2).choose_spec.1

private theorem ball_subset (i : U) : Metric.ball i.1 (ballRadius ho i) ⊆ U :=
  (Metric.isOpen_iff.mp ho i.1 i.2).choose_spec.2

private def chartCore : VectorBundleCore ℝ U ℝ U where
  baseSet i := Subtype.val ⁻¹' Metric.ball i.1 (ballRadius ho i)
  isOpen_baseSet _ := Metric.isOpen_ball.preimage continuous_subtype_val
  indexAt x := x
  mem_baseSet_at x := Metric.mem_ball_self (ballRadius_pos ho x)
  coordChange _ _ _ := ContinuousLinearMap.id ℝ ℝ
  coordChange_self _ _ _ _ := rfl
  continuousOn_coordChange _ _ := continuousOn_const
  coordChange_comp _ _ _ _ _ _ := rfl

private def rawPrimitive (i : U) : E → ℝ := (hloc i.1 _ (ball_subset ho i)).choose

/-- Pin the primitive chosen at each center to zero there. This fixes the
distinguished fiber coordinates, including those at the start and finish. -/
private def localPrimitive (i : U) (x : E) : ℝ :=
  rawPrimitive ho α hloc i x - rawPrimitive ho α hloc i i.1

private theorem localDerivative (i : U) {x : E} (hx : x ∈ Metric.ball i.1 (ballRadius ho i)) :
    HasFDerivAt (localPrimitive ho α hloc i) (α x) x :=
  ((hloc i.1 _ (ball_subset ho i)).choose_spec x hx).sub_const _

private theorem constantLinear (i j : U) :
    IsLocallyConstant
      (fun x : ↥((chartCore ho).baseSet i ∩ (chartCore ho).baseSet j) =>
        (chartCore ho).coordChange i j x.val) :=
  IsLocallyConstant.const _

private theorem constantShift (i j : U) :
    IsLocallyConstant
      (fun x : ↥((chartCore ho).baseSet i ∩ (chartCore ho).baseSet j) =>
        primitiveShift (chartCore ho) (fun i x => localPrimitive ho α hloc i x.1) i j x.val) := by
  let B : Set E := Metric.ball i.1 (ballRadius ho i) ∩ Metric.ball j.1 (ballRadius ho j)
  let f := localPrimitive ho α hloc j
  let g := localPrimitive ho α hloc i
  have hf (x : E) (hx : x ∈ B) : HasFDerivAt f (α x) x := localDerivative ho α hloc j hx.2
  have hg (x : E) (hx : x ∈ B) : HasFDerivAt g (α x) x := localDerivative ho α hloc i hx.1
  have hd (x : E) (hx : x ∈ B) : fderiv ℝ f x = fderiv ℝ g x :=
    (hf x hx).fderiv.trans (hg x hx).fderiv.symm
  have hc := primitiveDifference_locallyConstant
    (Metric.isOpen_ball.inter Metric.isOpen_ball : IsOpen B) f g
    (fun x hx => (hf x hx).differentiableAt.differentiableWithinAt)
    (fun x hx => (hg x hx).differentiableAt.differentiableWithinAt) hd
  let e : ↥((chartCore ho).baseSet i ∩ (chartCore ho).baseSet j) → B :=
    fun x => ⟨x.val.val, x.property⟩
  have he : Continuous e :=
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  exact hc.comp_continuous he

private def primitiveCore : FiberBundleCore U U (DiscretePrimitiveFiber ℝ) :=
  primitiveTorsorCore (chartCore ho) (fun i x => localPrimitive ho α hloc i x.1)
    (constantLinear ho) (constantShift ho α hloc)

private def linearCore : FiberBundleCore U U (DiscretePrimitiveFiber ℝ) :=
  linearDiscreteBundleCore (chartCore ho) (constantLinear ho)

private theorem linear_monodromy {a b : U} (γ : Q a b) (v : ℝ) :
    discreteMonodromyValue (linearCore ho) γ v = v := by
  induction γ using Path.Homotopic.Quotient.ind with
  | mk γ =>
    let lift : unitInterval → (linearCore ho).TotalSpace := fun t => ⟨γ t, ⟨v⟩⟩
    have hl : Continuous lift := by
      apply continuous_discreteCurve_of_local_germs (linearCore ho) lift γ.continuous
      intro t i _
      exact Filter.Eventually.of_forall (fun _ => by
        apply DiscretePrimitiveFiber.ext
        rfl)
    have hl' := discretePathLift_unique (linearCore ho) γ v lift hl (fun _ => rfl)
      (by
        change (⟨γ 0, ⟨v⟩⟩ : (linearCore ho).TotalSpace) = _
        rw [γ.source]
        rfl)
    rw [discreteMonodromyValue_path, ← hl']
    rfl

private theorem period_affine {a b : U} (γ : Q a b) (v : ℝ) :
    discreteMonodromyValue (primitiveCore ho α hloc) γ v =
      v + discreteMonodromyValue (primitiveCore ho α hloc) γ 0 := by
  have hd := primitiveMonodromy_difference (chartCore ho) (constantLinear ho)
    (fun i x => localPrimitive ho α hloc i x.1) (constantShift ho α hloc) γ v 0
  change discreteMonodromyValue (primitiveCore ho α hloc) γ v -
      discreteMonodromyValue (primitiveCore ho α hloc) γ 0 =
        discreteMonodromyValue (linearCore ho) γ (v - 0) at hd
  rw [linear_monodromy, sub_zero] at hd
  exact sub_eq_iff_eq_add.mp hd

private def increment {a b : U} (γ : Q a b) : ℝ :=
  discreteMonodromyValue (primitiveCore ho α hloc) γ 0

private theorem increment_refl (a : U) : increment ho α hloc (Path.Homotopic.Quotient.refl a) = 0 :=
  discreteMonodromyValue_refl _ _ _

private theorem increment_trans {a b c : U} (γ : Q a b) (η : Q b c) :
    increment ho α hloc (γ.trans η) = increment ho α hloc γ + increment ho α hloc η := by
  unfold increment
  rw [discreteMonodromyValue_trans, period_affine]

private theorem increment_symm {a b : U} (γ : Q a b) :
    increment ho α hloc γ.symm = -increment ho α hloc γ := by
  have h := increment_trans ho α hloc γ γ.symm
  rw [Path.Homotopic.Quotient.trans_symm, increment_refl] at h
  linarith

private def basedCharacter (a : U) : FundamentalGroup U a →* Multiplicative ℝ where
  toFun g := Multiplicative.ofAdd (increment ho α hloc g.toPath)
  map_one' := by
    apply Multiplicative.toAdd.injective
    exact increment_refl ho α hloc a
  map_mul' g h := by
    apply Multiplicative.toAdd.injective
    change increment ho α hloc (h.toPath.trans g.toPath) =
      increment ho α hloc g.toPath + increment ho α hloc h.toPath
    rw [increment_trans, add_comm]

/-- Along the literal C¹ curve the antiderivative of the pulled-back density,
placed in the tagged fibers, is locally constant after the primitive chart
correction. Covering lift uniqueness identifies it with actual transport. -/
private theorem increment_reads {a b : U} (γ : Path a b)
    (hα : ∀ x ∈ U, ContinuousAt α x)
    (f : ℝ → E) (hf : ContDiff ℝ 1 f) (hfU : ∀ t, f t ∈ U)
    (hγ : ∀ t : unitInterval, (γ t).1 = f t) :
    increment ho α hloc (Path.Homotopic.Quotient.mk γ) = ∫ t in (0 : ℝ)..1, α (f t) (deriv f t) := by
  let A := primitiveCore ho α hloc
  let F : ℝ → U := fun t => ⟨f t, hfU t⟩
  have hF (t : unitInterval) : F t = γ t := Subtype.ext (hγ t).symm
  let density : ℝ → ℝ := fun t => α (f t) (deriv f t)
  have hαf : Continuous (fun t => α (f t)) := continuous_iff_continuousAt.mpr
    fun t => (hα (f t) (hfU t)).comp hf.continuous.continuousAt
  have hden : Continuous density := hαf.clm_apply hf.continuous_deriv_one
  let accum : ℝ → ℝ := fun t => ∫ u in (0 : ℝ)..t, density u
  have haccum (t : ℝ) : HasDerivAt accum (density t) t :=
    intervalIntegral.integral_hasDerivAt_right (hden.intervalIntegrable _ _)
      hden.stronglyMeasurable.stronglyMeasurableAtFilter hden.continuousAt
  let lift : ℝ → A.TotalSpace := fun t => ⟨F t, ⟨accum t⟩⟩
  have chart_value (i : U) (t : ℝ) :
      ((A.localTriv i (lift t)).2).value = accum t - localPrimitive ho α hloc i (f t) := by
    change accum t - (localPrimitive ho α hloc i (f t) -
      localPrimitive ho α hloc (F t) (f t)) = _
    have hz : localPrimitive ho α hloc (F t) (f t) = 0 := sub_self _
    rw [hz, sub_zero]
  have hl : Continuous lift := by
    apply continuous_discreteCurve_of_local_germs A lift (hf.continuous.subtype_mk hfU)
    intro t i ht
    let D : Set ℝ := f ⁻¹' Metric.ball i.1 (ballRadius ho i)
    have hop : IsOpen D := Metric.isOpen_ball.preimage hf.continuous
    have hp (y : ℝ) (hy : y ∈ D) :
        HasDerivAt (fun v => localPrimitive ho α hloc i (f v)) (density y) y :=
      (localDerivative ho α hloc i hy).comp_hasDerivAt y (hf.differentiable_one y).hasDerivAt
    have he (y : ℝ) (hy : y ∈ D) :
        fderiv ℝ accum y = fderiv ℝ (fun v => localPrimitive ho α hloc i (f v)) y :=
      (haccum y).hasFDerivAt.fderiv.trans (hp y hy).hasFDerivAt.fderiv.symm
    have hc := primitiveDifference_locallyConstant hop accum (fun v => localPrimitive ho α hloc i (f v))
      (fun y _ => (haccum y).differentiableAt.differentiableWithinAt)
      (fun y hy => (hp y hy).differentiableAt.differentiableWithinAt) he
    have hgerm := locallyConstant_open_germ hop
      (fun y : ℝ => accum y - localPrimitive ho α hloc i (f y)) hc (show t ∈ D from ht)
    filter_upwards [hgerm] with y hy
    apply DiscretePrimitiveFiber.ext
    rw [chart_value, chart_value]
    exact hy
  have h₀ : F 0 = a := by simpa only [Set.Icc.coe_zero, γ.source] using hF 0
  have hLift := discretePathLift_unique A γ (0 : ℝ) (fun t : unitInterval => lift (t : ℝ))
    (hl.comp continuous_subtype_val) (fun t => hF t)
    (by
      change (⟨F 0, ⟨accum 0⟩⟩ : A.TotalSpace) = _
      have hz : accum 0 = 0 := by simp [accum]
      rw [h₀, hz]
      rfl)
  change discreteMonodromyValue A (Path.Homotopic.Quotient.mk γ) 0 = accum 1
  rw [discreteMonodromyValue_path, ← hLift]
  rfl

end PrimitiveTransport

/-- Replacing the angular interval by the unit path clock retains the actual
oriented integral. The positive factor is the derivative of the new clock. -/
private theorem unit_clock_integral (α : E → E →L[ℝ] ℝ) (d : ℝ → E) (hd : ContDiff ℝ 1 d) :
    (∫ t in (0 : ℝ)..1, α (d (T * t)) (deriv (fun v : ℝ => d (T * v)) t)) =
      ∫ t in Icc 0 T, α (d t) (deriv d t) := by
  let f : ℝ → ℝ := fun t => α (d t) (deriv d t)
  have hder (t : ℝ) : deriv (fun v : ℝ => d (T * v)) t = T • deriv d (T * t) :=
    ((hd.differentiable_one (T * t)).hasDerivAt.scomp t
      (hasDerivAt_const_mul T)).deriv
  calc
    _ = ∫ t in (0 : ℝ)..1, T • f (T * t) := by
      apply intervalIntegral.integral_congr
      intro t _
      change α (d (T * t)) (deriv (fun v : ℝ => d (T * v)) t) = T • f (T * t)
      rw [hder t, map_smul]
    _ = ∫ t in (0 : ℝ)..T, f t := by
      rw [intervalIntegral.integral_smul, intervalIntegral.smul_integral_comp_mul_left,
        mul_zero, mul_one]
    _ = _ := by
      rw [intervalIntegral.integral_of_le Real.two_pi_pos.le, ← integral_Icc_eq_integral_Ioc]

/-- The based character and its nonzero read are produced from the actual
B4357M covector and ball primitives, on the same pole complement and circles.
The path endpoints and every interior point use the same positive clock. -/
theorem actual_pole_biot_savart_based_circle_has_its_positive_period :
  ∀ (K : Representative) (p : S3) (_hK : ∀ z : Circle, K z ≠ p),
    let c : ℝ → E := fun s => euclideanCoordinates (rotatedChartInverse p (K (Circle.exp s)))
    let U : Set E := (range c)ᶜ
    ∃ α : E → E →L[ℝ] ℝ, IsOpen U ∧
      (∀ x ∈ U, ∀ v : E, α x v =
        (4*Real.pi)⁻¹ * ∫ s in Icc 0 T,
          (‖c s-x‖⁻¹)^3 * Matrix.det (fun i j : Fin 3 => ![(c s-x) j,deriv c s j,v j] i)) ∧
      ∃ P : ∀ {a b : U}, Q a b → ℝ,
        (∀ a : U, P (Path.Homotopic.Quotient.refl a) = 0) ∧
        (∀ {a b z : U} (γ : Q a b) (η : Q b z), P (γ.trans η) = P γ + P η) ∧
        ∃ L : ∀ b : U, FundamentalGroup U b →* Multiplicative ℝ,
          (∀ (b : U) (g : FundamentalGroup U b), (L b g).toAdd = P g.toPath) ∧
          ∃ (u v : E) (R : ℝ), 0 < R ∧ ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ ⟪u,v⟫_ℝ = 0 ∧
            ⟪deriv c 0,u⟫_ℝ = 0 ∧ ⟪deriv c 0,v⟫_ℝ = 0 ∧ deriv c 0 ≠ 0 ∧
            ∀ r ∈ Ioo 0 R,
              let J : Circle → S3 := fun z => rotatedChart p (euclideanCoordinates.symm
                (c 0 + r • ((z : ℂ).re • u + (z : ℂ).im • v)))
              let d : ℝ → E := fun t => euclideanCoordinates (rotatedChartInverse p (J (Circle.exp t)))
              ContMDiff (𝓡 1) (𝓡 3) ∞ J ∧ Injective J ∧ (∀ z, J z ≠ p) ∧
              Disjoint (range K) (range J) ∧ ContDiff ℝ 1 d ∧ range d ⊆ U ∧
              ∃ (b : U) (γ : Path b b), b.1 = d 0 ∧
                (∀ t : unitInterval, (γ t).1 = d (T * (t : ℝ))) ∧
                let g : FundamentalGroup U b := FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)
                (L b g).toAdd = (∫ t in Icc 0 T, α (d t) (deriv d t)) ∧
                1/54 ≤ (L b g).toAdd ∧ (L b g⁻¹).toAdd = -(L b g).toAdd ∧
                (L b g⁻¹).toAdd < 0 := by
  intro K p hK
  let c : ℝ → E := fun s => euclideanCoordinates (rotatedChartInverse p (K (Circle.exp s)))
  let U : Set E := (range c)ᶜ
  obtain ⟨α, ho, hlit, hdiff, hloc, _, u, v, R, hR, hu, hv, huv, htu, htv, hreg, hsmall⟩ :=
    KnotHolonomy.ProofExecution20261113.OriginalPoleBiotSavartLocallyExactNotGlobally.actual_pole_biot_savart_form_locally_exact_not_globally K p hK
  let P : ∀ {a b : U}, Q a b → ℝ := fun γ => increment ho α hloc γ
  let L : ∀ b : U, FundamentalGroup U b →* Multiplicative ℝ := basedCharacter ho α hloc
  refine ⟨α, ho, hlit, P, increment_refl ho α hloc, ?_, L, fun _ _ => rfl,
    u, v, R, hR, hu, hv, huv, htu, htv, hreg, ?_⟩
  · intro a b z γ η
    exact increment_trans ho α hloc γ η
  intro r hr
  let J : Circle → S3 := fun z => rotatedChart p (euclideanCoordinates.symm
    (c 0 + r • ((z : ℂ).re • u + (z : ℂ).im • v)))
  let d : ℝ → E := fun t => euclideanCoordinates (rotatedChartInverse p (J (Circle.exp t)))
  obtain ⟨hJ, hJinj, hJp, hdis, hd, hper, hsub, h54⟩ := hsmall r hr
  let f : ℝ → E := fun t => d (T * t)
  have hf : ContDiff ℝ 1 f := hd.comp (contDiff_const.mul contDiff_id)
  have hfU (t : ℝ) : f t ∈ U := hsub ⟨T * t, rfl⟩
  let b : U := ⟨d 0, hsub ⟨0, rfl⟩⟩
  let γ : Path b b :=
    ⟨⟨fun t => ⟨f t, hfU t⟩, (hf.continuous.comp continuous_subtype_val).subtype_mk _⟩,
      Subtype.ext (by change d (T * 0) = d 0; rw [mul_zero]),
      Subtype.ext (by change d (T * 1) = d 0; rw [mul_one]; exact hper)⟩
  let g : FundamentalGroup U b := FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)
  have hread : (L b g).toAdd = (∫ t in Icc 0 T, α (d t) (deriv d t)) := by
    change increment ho α hloc (Path.Homotopic.Quotient.mk γ) = _
    exact (increment_reads ho α hloc γ (fun x hx => (hdiff x hx).1.continuousAt)
      f hf hfU (fun _ => rfl)).trans (unit_clock_integral α d hd)
  have hpos : 1/54 ≤ (L b g).toAdd := hread.symm ▸ h54
  have hinv : (L b g⁻¹).toAdd = -(L b g).toAdd :=
    increment_symm ho α hloc (Path.Homotopic.Quotient.mk γ)
  refine ⟨hJ, hJinj, hJp, hdis, hd, hsub, b, γ, rfl, fun _ => rfl,
    hread, hpos, hinv, ?_⟩
  rw [hinv]
  exact neg_lt_zero.mpr (lt_of_lt_of_le (by norm_num) hpos)

end KnotHolonomy.ProofExecution20261113.OriginalPoleBiotSavartBasedCirclePeriod
