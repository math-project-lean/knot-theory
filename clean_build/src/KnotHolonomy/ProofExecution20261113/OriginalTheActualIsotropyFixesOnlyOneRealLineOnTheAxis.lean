import KnotHolonomy.ProofExecution20261113.OriginalInverseDeckGaugeActsUnitarilyOnTheActualModel
import KnotHolonomy.ProofExecution20261113.AdjointModelIdentification

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 19000
set_option maxHeartbeats 42000000
set_option synthInstance.maxHeartbeats 1200000

open Set Function Filter Bundle Manifold
open scoped _root_.Topology Bundle Manifold ContDiff InnerProductSpace
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.ASDSectors
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.SingularAnalysis
open ASDAdjoint
open KnotHolonomy.ProofExecution20261113.OriginalInverseDeckGaugeActsUnitarilyOnTheActualModel
open KnotHolonomy.ProofExecution20261113.AdjointModelIdentification

namespace KnotHolonomy.ProofExecution20261113.OriginalTheActualIsotropyFixesOnlyOneRealLineOnTheAxis

universe u

/- The two weights refer to the original inverse killing gauge.  The
   integrality supplied by the chart, including the order of its generator,
   must be used before cancelling their difference. -/
private theorem doubled_angle_bounds (ν ell : ℕ) (omega : ℝ)
    (hν : 0 < ν) (hint : (ν : ℝ) * omega = ell)
    (hpos : 0 < omega) (hsmall : omega < 1 / 2) :
    let t : ℝ := (ell : ℝ) * (2 * Real.pi / (ν : ℝ))
    0 < t + t ∧ t + t < 2 * Real.pi := by
  intro t
  have hn : 0 < (ν : ℝ) := by exact_mod_cast hν
  have hπ : 0 < 2 * Real.pi := by positivity
  have ht : t = (2 * Real.pi) * omega := by
    dsimp [t]
    rw [← hint]
    rw [mul_comm (ν : ℝ) omega, mul_assoc, mul_div_cancel₀ _ hn.ne', mul_comm]
  have hadd : t + t = (2 * Real.pi) * (omega + omega) := by
    rw [ht, mul_add]
  rw [hadd]
  refine ⟨mul_pos hπ (add_pos hpos hpos), ?_⟩
  calc
    _ < (2 * Real.pi) * 1 :=
      mul_lt_mul_of_pos_left (by linarith : omega + omega < 1) hπ
    _ = _ := mul_one _

private theorem generator_weights_distinct (ν ell : ℕ) (omega : ℝ)
    (hν : 0 < ν) (hint : (ν : ℝ) * omega = ell)
    (hpos : 0 < omega) (hsmall : omega < 1 / 2) :
    (((deckCircle ν 1 ^ ell)⁻¹ : Circle) : ℂ) ≠
      ((deckCircle ν 1 ^ ell : Circle) : ℂ) := by
  let t : ℝ := (ell : ℝ) * (2 * Real.pi / (ν : ℝ))
  let c : Circle := deckCircle ν 1 ^ ell
  have hphase : Circle.exp t = c := by
    simp [t, c, deckCircle]
  have hbounds : 0 < t + t ∧ t + t < 2 * Real.pi :=
    doubled_angle_bounds ν ell omega hν hint hpos hsmall
  intro heq
  have hc : c⁻¹ = c := Subtype.ext heq
  have hperiod : Circle.exp (t + t) = 1 := by
    calc
      Circle.exp (t + t) = c * c := by rw [Circle.exp_add, hphase]
      _ = c⁻¹ * c := congrArg (fun z : Circle => z * c) hc.symm
      _ = 1 := inv_mul_cancel _
  have hinj := Circle.exp_injOn_Ico (a := 0) (b := 2 * Real.pi)
    (by rw [sub_zero])
  have hzero : (0 : ℝ) ∈ Ico 0 (2 * Real.pi) :=
    ⟨le_rfl, by positivity⟩
  exact (ne_of_gt hbounds.1)
    (hinj ⟨hbounds.1.le, hbounds.2⟩ hzero (hperiod.trans Circle.exp_zero.symm))

/- Record the exact inverse as well as the forward map.  The fixed-point
   equation is given in terms of the two actual integer actions. -/
private theorem generator_on_model (ν ell : ℕ) (hν : 0 < ν) :
    ∃ D : SU2Model ≃ₗᵢ[ℂ] SU2Model,
      (∀ v, D v = deckUnitaryAction ν ell 1 v) ∧
      (∀ v, D.symm v = deckUnitaryAction ν ell (-1) v) ∧
      (∀ v, D v 0 = (((deckCircle ν 1 ^ ell)⁻¹ : Circle) : ℂ) * v 0) ∧
      (∀ v, D v 1 = ((deckCircle ν 1 ^ ell : Circle) : ℂ) * v 1) := by
  obtain ⟨U, _, hcoord, _, _, _, _, _, _, hf, hi, _⟩ :=
    inverseDeckGaugeActsUnitarilyOnTheActualModel ν ell hν
  refine ⟨U (deckCircle ν 1), hf 1, hi 1, ?_, ?_⟩
  · exact fun v => (hcoord (deckCircle ν 1) v).1
  · exact fun v => (hcoord (deckCircle ν 1) v).2

section Fixed

variable {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
  {G : Completion.Geometry disk} {E : FramedSU2Bundle.{u} disk G}

private theorem fixed_commutes
    (C : OrbifoldChart E ν omega) (T : AdjointModel)
    (hT : C.isotropy 1 T = T)
    (D : SU2Model ≃ₗᵢ[ℂ] SU2Model)
    (hf : ∀ v, D v = deckUnitaryAction ν C.ell 1 v)
    (hi : ∀ v, D.symm v = deckUnitaryAction ν C.ell (-1) v)
    (v : SU2Model) :
    AdjointFiber.toEnd SU2Model T (D v) =
      D (AdjointFiber.toEnd SU2Model T v) := by
  have h := C.isotropy_actual 1 T (D v)
  rw [hT, ← hi (D v), D.symm_apply_apply, ← hf] at h
  exact h

/- Isolate the input column first.  This is an equality of vectors in
   SU2Model, before applying the complex-linear endomorphism of T. -/
private theorem column_one
    (D : SU2Model ≃ₗᵢ[ℂ] SU2Model) (a b : ℂ)
    (ha : ∀ v, D v 0 = a * v 0)
    (hb : ∀ v, D v 1 = b * v 1) :
    D (EuclideanSpace.basisFun (Fin 2) ℂ 1) =
      b • (EuclideanSpace.basisFun (Fin 2) ℂ 1) := by
  let v : SU2Model := EuclideanSpace.basisFun (Fin 2) ℂ 1
  have hv : v 0 = 0 := by
    simp [v, EuclideanSpace.basisFun_apply]
  change D v = b • v
  apply PiLp.ext
  intro i
  fin_cases i
  · change D v 0 = b * v 0
    rw [ha, hv, mul_zero, mul_zero]
  · change D v 1 = b * v 1
    exact hb v

private theorem upper_entry_zero
    (T : AdjointModel) (D : SU2Model ≃ₗᵢ[ℂ] SU2Model)
    (a b : ℂ) (hne : a ≠ b)
    (ha : ∀ v, D v 0 = a * v 0)
    (hb : ∀ v, D v 1 = b * v 1)
    (hc : ∀ v, AdjointFiber.toEnd SU2Model T (D v) =
      D (AdjointFiber.toEnd SU2Model T v)) :
    modelMatrix T 0 1 = 0 := by
  let v : SU2Model := EuclideanSpace.basisFun (Fin 2) ℂ 1
  let A := AdjointFiber.toEnd SU2Model T
  have hv : D v = b • v := column_one D a b ha hb
  have hvec : A (D v) = D (A v) := hc v
  rw [hv, map_smul] at hvec
  have h0 := congrArg (fun w : SU2Model => w 0) hvec
  change b * A v 0 = D (A v) 0 at h0
  rw [ha] at h0
  have hprod : (a - b) * A v 0 = 0 := by
    rw [sub_mul, h0, sub_self]
  exact (mul_eq_zero.mp hprod).resolve_left (sub_ne_zero.mpr hne)

private theorem fixed_coordinate
    (C : OrbifoldChart E ν omega)
    (hpos : 0 < omega) (hsmall : omega < 1 / 2)
    (T : AdjointModel) (hT : C.isotropy 1 T = T) :
    (WithLp.ofLp (modelIdentification.val T)).2 = 0 := by
  obtain ⟨D, hf, hi, ha, hb⟩ := generator_on_model ν C.ell C.positive_order
  have hne := generator_weights_distinct ν C.ell omega
    C.positive_order C.original_cover_integrality hpos hsmall
  have hc := fixed_commutes C T hT D hf hi
  have hz := upper_entry_zero T D _ _ hne ha hb hc
  rw [← modelIdentification_full_value T, SU2HilbertTrace.toMatrix_apply] at hz
  exact hz

end Fixed

/- On the real coordinate axis of the trace Hilbert model the complex
   coordinate contributes exactly zero to the square of the norm. -/
private theorem real_coordinate_square (p : SU2HilbertTrace.HilbertSU2)
    (hz : (WithLp.ofLp p).2 = 0) (hn : ‖p‖ = 1) :
    (WithLp.ofLp p).1 ^ 2 = 1 := by
  have h := WithLp.prod_norm_sq_eq_of_L2 p
  change ‖p‖ ^ 2 =
    ‖(WithLp.ofLp p).1‖ ^ 2 + ‖(WithLp.ofLp p).2‖ ^ 2 at h
  rw [hn, hz, norm_zero, Real.norm_eq_abs, sq_abs] at h
  simpa using h.symm

private theorem real_axis_comparison
    (p q : SU2HilbertTrace.HilbertSU2)
    (hp : (WithLp.ofLp p).2 = 0) (hq : (WithLp.ofLp q).2 = 0)
    (hnp : ‖p‖ = 1) (hnq : ‖q‖ = 1) :
    p = q ∨ p = -q := by
  have h : (WithLp.ofLp p).1 ^ 2 = (WithLp.ofLp q).1 ^ 2 :=
    (real_coordinate_square p hp hnp).trans
      (real_coordinate_square q hq hnq).symm
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with he | he
  · left
    apply WithLp.ofLp_injective 2
    exact Prod.ext he (hp.trans hq.symm)
  · right
    apply WithLp.ofLp_injective 2
    refine Prod.ext he ?_
    change (WithLp.ofLp p).2 = -(WithLp.ofLp q).2
    rw [hp, hq, neg_zero]

private theorem compare_actual_vectors (T U : AdjointModel)
    (hT : (WithLp.ofLp (modelIdentification.val T)).2 = 0)
    (hU : (WithLp.ofLp (modelIdentification.val U)).2 = 0)
    (hnT : ‖T‖ = 1) (hnU : ‖U‖ = 1) :
    (T = U ∨ T = -U) ∧ (⟪T, U⟫_ℝ = 1 ∨ ⟪T, U⟫_ℝ = -1) := by
  let e := modelIdentification.val
  have ht : ‖e T‖ = 1 := (e.norm_map T).trans hnT
  have hu : ‖e U‖ = 1 := (e.norm_map U).trans hnU
  have hself : ⟪U, U⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, hnU, one_pow]
  rcases real_axis_comparison (e T) (e U) hT hU ht hu with h | h
  · have he : T = U := e.injective h
    refine ⟨Or.inl he, Or.inl ?_⟩
    rw [he, hself]
  · have he : T = -U := e.injective (h.trans (map_neg e U).symm)
    refine ⟨Or.inr he, Or.inr ?_⟩
    rw [he, inner_neg_left, hself]

private theorem generator_fixes_axis (ν : ℕ) (x : Model 4)
    (hx : ASDGeometry.normalProjection x = 0) :
    deckCoordinates ν 1 x = x := by
  have hsplit : ASDGeometry.tangentialProjection x +
      ASDGeometry.normalInclusion (ASDGeometry.normalProjection x) = x := by
    ext i
    fin_cases i <;>
      simp [ASDGeometry.tangentialProjection, ASDGeometry.normalInclusion,
        ASDGeometry.normalProjection, EuclideanSpace.inner_single_left]
  rw [hx, map_zero, add_zero] at hsplit
  unfold deckCoordinates
  rw [hx, map_zero, map_zero, add_zero, hsplit]

/-- Nonresonance is used only for the generator acting on the adjoint
    model. At a fixed point of the spatial action, equivariance at that
    single point suffices to compare the two unit lifts. -/
theorem the_actual_isotropy_fixes_only_one_real_line_on_the_axis :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (G : Completion.Geometry disk) (E : FramedSU2Bundle.{u} disk G)
    (C : OrbifoldChart E ν omega), 0 < omega → omega < 1 / 2 →
    let V := AdjointModel
    let read := modelIdentification.val
    (∀ T : V, C.isotropy 1 T = T →
      (WithLp.ofLp (read T)).2 = 0 ∧
      ∀ U : V, C.isotropy 1 U = U → ‖T‖ = 1 → ‖U‖ = 1 →
        (T = U ∨ T = -U) ∧
        (⟪T, U⟫_ℝ = 1 ∨ ⟪T, U⟫_ℝ = -1)) ∧
    (∀ x : Model 4, x ∈ ASDGeometry.uniformizingSource G ν C.chart →
      ASDGeometry.normalProjection x = 0 →
      ∀ F J : Model 4 → V, ContinuousAt F x → ContinuousAt J x →
      ‖F x‖ = 1 → ‖J x‖ = 1 →
      F (deckCoordinates ν 1 x) = C.isotropy 1 (F x) →
      J (deckCoordinates ν 1 x) = C.isotropy 1 (J x) →
      ContinuousAt (fun z => ⟪F z, J z⟫_ℝ) x ∧
        (⟪F x, J x⟫_ℝ = 1 ∨ ⟪F x, J x⟫_ℝ = -1)) := by
  intro K disk ν omega G E C hpos hsmall V read
  have hline : ∀ T : V, C.isotropy 1 T = T →
      (WithLp.ofLp (read T)).2 = 0 ∧
      ∀ U : V, C.isotropy 1 U = U → ‖T‖ = 1 → ‖U‖ = 1 →
        (T = U ∨ T = -U) ∧
        (⟪T, U⟫_ℝ = 1 ∨ ⟪T, U⟫_ℝ = -1) := by
    intro T hT
    have ht := fixed_coordinate C hpos hsmall T hT
    refine ⟨ht, ?_⟩
    intro U hU hnT hnU
    have hu := fixed_coordinate C hpos hsmall U hU
    exact compare_actual_vectors T U ht hu hnT hnU
  refine ⟨hline, ?_⟩
  intro x _hx haxis F J hF hJ hnF hnJ heF heJ
  have hd := generator_fixes_axis ν x haxis
  rw [hd] at heF heJ
  have hpair := (hline (F x) heF.symm).2 (J x) heJ.symm hnF hnJ
  exact ⟨hF.inner hJ, hpair.2⟩

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (G : Completion.Geometry disk) (E : FramedSU2Bundle.{u} disk G)
    (C : OrbifoldChart E ν omega), 0 < omega → omega < 1 / 2 →
    let V := AdjointModel
    let read := modelIdentification.val
    (∀ T : V, C.isotropy 1 T = T →
      (WithLp.ofLp (read T)).2 = 0 ∧
      ∀ U : V, C.isotropy 1 U = U → ‖T‖ = 1 → ‖U‖ = 1 →
        (T = U ∨ T = -U) ∧
        (⟪T, U⟫_ℝ = 1 ∨ ⟪T, U⟫_ℝ = -1)) ∧
    (∀ x : Model 4, x ∈ ASDGeometry.uniformizingSource G ν C.chart →
      ASDGeometry.normalProjection x = 0 →
      ∀ F J : Model 4 → V, ContinuousAt F x → ContinuousAt J x →
      ‖F x‖ = 1 → ‖J x‖ = 1 →
      F (deckCoordinates ν 1 x) = C.isotropy 1 (F x) →
      J (deckCoordinates ν 1 x) = C.isotropy 1 (J x) →
      ContinuousAt (fun z => ⟪F z, J z⟫_ℝ) x ∧
        (⟪F x, J x⟫_ℝ = 1 ∨ ⟪F x, J x⟫_ℝ = -1)) := the_actual_isotropy_fixes_only_one_real_line_on_the_axis.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheActualIsotropyFixesOnlyOneRealLineOnTheAxis
