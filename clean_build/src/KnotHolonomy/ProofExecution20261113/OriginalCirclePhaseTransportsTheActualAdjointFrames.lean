import KnotHolonomy.ProofExecution20261113.AdjointUnitaryConjugation

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 159000
set_option maxHeartbeats 42000000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Filter Bundle Manifold
open scoped _root_.Topology Bundle Manifold ContDiff Matrix Matrix.Norms.Elementwise
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.ASDSectors
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open ASDAdjoint AdjointUnitaryConjugation

namespace KnotHolonomy.ProofExecution20261113.OriginalCirclePhaseTransportsTheActualAdjointFrames

universe u

variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}

/-- Recover the circle action directly from the two weights. In particular
the convention for the inverse is fixed even when the character has kernel. -/
private theorem unitaryLaws
    (ell : ℕ) (U : Circle → SU2Model ≃ₗᵢ[ℂ] SU2Model) :
    (∀ (c : Circle) (v : SU2Model),
      U c v 0 = (((c ^ ell)⁻¹ : Circle) : ℂ) * v 0 ∧
      U c v 1 = ((c ^ ell : Circle) : ℂ) * v 1) →
    (∀ (c : Circle) (v : SU2Model),
      (U c).symm v 0 = ((c ^ ell : Circle) : ℂ) * v 0 ∧
      (U c).symm v 1 = (((c ^ ell)⁻¹ : Circle) : ℂ) * v 1) →
    U 1 = LinearIsometryEquiv.refl ℂ SU2Model ∧
    (∀ a b : Circle, U (a * b) = (U b).trans (U a)) ∧
    (∀ a : Circle, U a⁻¹ = (U a).symm) := by
  intro hU hV
  have two : ∀ x y : SU2Model, x 0 = y 0 → x 1 = y 1 → x = y := by
    intro x y hx hy
    apply PiLp.ext
    intro i
    fin_cases i
    · exact hx
    · exact hy
  refine ⟨?_, ?_, ?_⟩
  · apply LinearIsometryEquiv.ext
    intro v
    change U 1 v = v
    apply two
    · rw [(hU 1 v).1, one_pow, inv_one, Circle.coe_one, one_mul]
    · rw [(hU 1 v).2, one_pow, Circle.coe_one, one_mul]
  · intro a b
    apply LinearIsometryEquiv.ext
    intro v
    change U (a * b) v = U a (U b v)
    apply two
    · rw [(hU (a * b) v).1, (hU a (U b v)).1, (hU b v).1]
      have h : ((a * b) ^ ell)⁻¹ = (a ^ ell)⁻¹ * (b ^ ell)⁻¹ := by
        rw [mul_pow, mul_inv_rev, mul_comm]
      rw [h, Circle.coe_mul, mul_assoc]
    · rw [(hU (a * b) v).2, (hU a (U b v)).2, (hU b v).2,
        mul_pow, Circle.coe_mul, mul_assoc]
  · intro a
    apply LinearIsometryEquiv.ext
    intro v
    apply two
    · rw [(hU a⁻¹ v).1, (hV a v).1, inv_pow, inv_inv]
    · rw [(hU a⁻¹ v).2, (hV a v).2, inv_pow]

private theorem modelExt (A B : AdjointModel)
    (h : ∀ v : SU2Model, AdjointFiber.toEnd _ A v = AdjointFiber.toEnd _ B v) :
    A = B := by
  apply Subtype.ext
  change AdjointFiber.toEnd SU2Model A = AdjointFiber.toEnd SU2Model B
  exact ContinuousLinearMap.ext h

/-- Evaluate the actual conjugation transition. The arbitrary reference
frame and its inverse cancel on the complex vector space. -/
private theorem readChange (E : FramedSU2Bundle.{u} d G)
    (q : ASDGeometry.Complement G) (F : E.Fiber q ≃ₗᵢ[ℂ] SU2Model)
    (D : SU2Model ≃ₗᵢ[ℂ] SU2Model) (T : AdjointModel) (v : SU2Model) :
    AdjointFiber.toEnd SU2Model
      (((adjointConjugation E q F).symm.trans
        (adjointConjugation E q (F.trans D))) T) v =
      D (AdjointFiber.toEnd SU2Model T (D.symm v)) := by
  have hCancel : F.symm.trans (F.trans D) = D := by
    apply LinearIsometryEquiv.ext
    intro x
    change D (F (F.symm x)) = D x
    rw [F.apply_symm_apply]
  have hTransition := congrFun
    (adjointConjugation_transition_full_value E q F (F.trans D)) T
  change AdjointFiber.toEnd SU2Model
    (adjointConjugation E q (F.trans D) ((adjointConjugation E q F).symm T)) =
    (F.symm.trans (F.trans D)).conjStarAlgEquiv (AdjointFiber.toEnd SU2Model T)
    at hTransition
  rw [hCancel] at hTransition
  rw [LinearIsometryEquiv.trans_apply, hTransition]
  rfl

/-- Recover the inverse by evaluating the forward formula on the actual
inverse image. This also fixes the order of factors on the test vector. -/
private theorem inverseRead
    (D : SU2Model ≃ₗᵢ[ℂ] SU2Model) (A : AdjointModel ≃ₗᵢ[ℝ] AdjointModel)
    (hA : ∀ (T : AdjointModel) (v : SU2Model),
      AdjointFiber.toEnd _ (A T) v = D (AdjointFiber.toEnd _ T (D.symm v)))
    (T : AdjointModel) (v : SU2Model) :
    AdjointFiber.toEnd _ (A.symm T) v =
      D.symm (AdjointFiber.toEnd _ T (D v)) := by
  have h := hA (A.symm T) (D v)
  rw [A.apply_symm_apply, D.symm_apply_apply] at h
  rw [h, D.symm_apply_apply]

/-- The three-chart law uses ratios of actual phases. It holds on the
whole model, independently of the choice of physical frames. -/
private theorem adjointLaws
    (U : Circle → SU2Model ≃ₗᵢ[ℂ] SU2Model)
    (L : Circle → AdjointModel ≃ₗᵢ[ℝ] AdjointModel)
    (hOne : U 1 = LinearIsometryEquiv.refl ℂ SU2Model)
    (hMul : ∀ a b : Circle, U (a * b) = (U b).trans (U a))
    (hInv : ∀ a : Circle, U a⁻¹ = (U a).symm) :
    (∀ (c : Circle) (T : AdjointModel) (v : SU2Model),
      AdjointFiber.toEnd _ (L c T) v =
        U c (AdjointFiber.toEnd _ T ((U c).symm v))) →
    (∀ (c : Circle) (T : AdjointModel) (v : SU2Model),
      AdjointFiber.toEnd _ ((L c).symm T) v =
        (U c).symm (AdjointFiber.toEnd _ T (U c v))) →
    L 1 = LinearIsometryEquiv.refl ℝ AdjointModel ∧
    (∀ a b : Circle, L (a * b) = (L b).trans (L a)) ∧
    (∀ a : Circle, L a⁻¹ = (L a).symm) ∧
    (∀ a b : Circle, L (b / a) = (L a).symm.trans (L b)) ∧
    (∀ a b c : Circle, (L (b / a)).trans (L (c / b)) = L (c / a)) := by
  intro hRead hBack
  have one : L 1 = LinearIsometryEquiv.refl ℝ AdjointModel := by
    apply LinearIsometryEquiv.ext
    intro T
    apply modelExt
    intro v
    rw [hRead, hOne]
    rfl
  have mul : ∀ a b : Circle, L (a * b) = (L b).trans (L a) := by
    intro a b
    apply LinearIsometryEquiv.ext
    intro T
    apply modelExt
    intro v
    change AdjointFiber.toEnd _ (L (a * b) T) v =
      AdjointFiber.toEnd _ (L a (L b T)) v
    rw [hRead, hRead a, hRead b, hMul]
    rfl
  have inv : ∀ a : Circle, L a⁻¹ = (L a).symm := by
    intro a
    apply LinearIsometryEquiv.ext
    intro T
    apply modelExt
    intro v
    rw [hRead, hBack, hInv, LinearIsometryEquiv.symm_symm]
  refine ⟨one, mul, inv, ?_, ?_⟩
  · intro a b
    rw [div_eq_mul_inv, mul, inv]
  · intro a b c
    rw [← mul, div_mul_div_cancel]

/-- Transport depends on the value of the frame on each vector. There
is no choice of identification between unrelated physical fibers. -/
private theorem throughFrames
    (E : FramedSU2Bundle.{u} d G)
    (U : Circle → SU2Model ≃ₗᵢ[ℂ] SU2Model)
    (L : Circle → AdjointModel ≃ₗᵢ[ℝ] AdjointModel) :
    (∀ (c : Circle) (T : AdjointModel) (v : SU2Model),
      AdjointFiber.toEnd _ (L c T) v =
        U c (AdjointFiber.toEnd _ T ((U c).symm v))) →
    (∀ (c : Circle) (q : ASDGeometry.Complement G)
      (F : E.Fiber q ≃ₗᵢ[ℂ] SU2Model),
      L c = (adjointConjugation E q F).symm.trans
        (adjointConjugation E q (F.trans (U c)))) ∧
    (∀ (c : Circle) (q w : ASDGeometry.Complement G) (hbase : w = q)
      (F : E.Fiber q ≃ₗᵢ[ℂ] SU2Model) (H : E.Fiber w ≃ₗᵢ[ℂ] SU2Model),
      (∀ v : E.Fiber q, H (hbase.symm ▸ v) = U c (F v)) →
      ∀ T : ASDAdjoint.Fiber E q,
        L c (adjointConjugation E q F T) =
          adjointConjugation E w H (hbase.symm ▸ T)) ∧
    (∀ (c : Circle) (q w : ASDGeometry.Complement G) (hbase : w = q)
      (F : E.Fiber q ≃ₗᵢ[ℂ] SU2Model) (H : E.Fiber w ≃ₗᵢ[ℂ] SU2Model),
      (∀ v : E.Fiber q, H (hbase.symm ▸ v) = U c (F v)) →
      ∀ T : ASDAdjoint.Fiber E w,
        (L c).symm (adjointConjugation E w H T) =
          adjointConjugation E q F (hbase ▸ T)) ∧
    (∀ (c : Circle) (q w : ASDGeometry.Complement G) (hbase : w = q)
      (F : E.Fiber q ≃ₗᵢ[ℂ] SU2Model) (H : E.Fiber w ≃ₗᵢ[ℂ] SU2Model),
      (∀ v : E.Fiber q, H (hbase.symm ▸ v) = U c (F v)) →
      ∀ A : AdjointModel ≃ₗᵢ[ℝ] AdjointModel,
        (∀ T : ASDAdjoint.Fiber E q,
          A (adjointConjugation E q F T) =
            adjointConjugation E w H (hbase.symm ▸ T)) →
        A = L c) := by
  intro hRead
  have hAll :
    (∀ (c : Circle) (q : ASDGeometry.Complement G)
      (F : E.Fiber q ≃ₗᵢ[ℂ] SU2Model),
      L c = (adjointConjugation E q F).symm.trans
        (adjointConjugation E q (F.trans (U c)))) := by
    intro c q F
    apply LinearIsometryEquiv.ext
    intro T
    apply modelExt
    intro v
    exact (hRead c T v).trans (readChange E q F (U c) T v).symm
  have hMove :
    (∀ (c : Circle) (q w : ASDGeometry.Complement G) (hbase : w = q)
      (F : E.Fiber q ≃ₗᵢ[ℂ] SU2Model) (H : E.Fiber w ≃ₗᵢ[ℂ] SU2Model),
      (∀ v : E.Fiber q, H (hbase.symm ▸ v) = U c (F v)) →
      ∀ T : ASDAdjoint.Fiber E q,
        L c (adjointConjugation E q F T) =
          adjointConjugation E w H (hbase.symm ▸ T)) := by
    intro c q w hbase F H hH T
    subst w
    have hFrame : H = F.trans (U c) := by
      apply LinearIsometryEquiv.ext
      intro v
      exact hH v
    rw [hFrame, hAll c q F, LinearIsometryEquiv.trans_apply,
      LinearIsometryEquiv.symm_apply_apply]
  refine ⟨hAll, hMove, ?_, ?_⟩
  · intro c q w hbase F H hH T
    subst w
    have heq := hMove c q q rfl F H hH T
    change L c (adjointConjugation E q F T) = adjointConjugation E q H T at heq
    rw [← heq, LinearIsometryEquiv.symm_apply_apply]
  · intro c q w hbase F H hH A hA
    apply LinearIsometryEquiv.ext
    intro S
    obtain ⟨T, rfl⟩ := (adjointConjugation E q F).surjective S
    exact (hA T).trans (hMove c q w hbase F H hH T).symm

/-- If both charts start with one ambient frame, the transition uses the
target phase divided by the source phase. This is independent of the
base equality used to substitute the physical vector. -/
private theorem throughRatio
    (E : FramedSU2Bundle.{u} d G)
    (U : Circle → SU2Model ≃ₗᵢ[ℂ] SU2Model)
    (L : Circle → AdjointModel ≃ₗᵢ[ℝ] AdjointModel)
    (hMul : ∀ a b : Circle, U (a * b) = (U b).trans (U a))
    (hInv : ∀ a : Circle, U a⁻¹ = (U a).symm) :
    (∀ (c : Circle) (q w : ASDGeometry.Complement G) (hbase : w = q)
      (F : E.Fiber q ≃ₗᵢ[ℂ] SU2Model) (H : E.Fiber w ≃ₗᵢ[ℂ] SU2Model),
      (∀ v : E.Fiber q, H (hbase.symm ▸ v) = U c (F v)) →
      ∀ T : ASDAdjoint.Fiber E q,
        L c (adjointConjugation E q F T) =
          adjointConjugation E w H (hbase.symm ▸ T)) →
    (∀ (a b : Circle) (q w : ASDGeometry.Complement G) (hbase : w = q)
      (F : E.Fiber q ≃ₗᵢ[ℂ] SU2Model) (H : E.Fiber w ≃ₗᵢ[ℂ] SU2Model),
      (∀ v : E.Fiber q, H (hbase.symm ▸ v) = F v) →
      ∀ T : ASDAdjoint.Fiber E q,
        L (b / a) (adjointConjugation E q (F.trans (U a)) T) =
          adjointConjugation E w (H.trans (U b)) (hbase.symm ▸ T)) := by
  intro hMove a b q w hbase F H hH T
  refine hMove (b / a) q w hbase (F.trans (U a)) (H.trans (U b)) ?_ T
  intro v
  change U b (H (hbase.symm ▸ v)) = U (b / a) (U a (F v))
  rw [hH v, div_eq_mul_inv, hMul, hInv, LinearIsometryEquiv.trans_apply,
    LinearIsometryEquiv.symm_apply_apply]

theorem circlePhaseTransportsTheActualAdjointFrames :
∀ {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
    (E : FramedSU2Bundle.{u} d G) (q₀ : ASDGeometry.Complement G)
    (F₀ : E.Fiber q₀ ≃ₗᵢ[ℂ] SU2Model) (ell : ℕ)
    (U : Circle → SU2Model ≃ₗᵢ[ℂ] SU2Model),
    (∀ (c : Circle) (v : SU2Model),
      U c v 0 = (((c ^ ell)⁻¹ : Circle) : ℂ) * v 0 ∧
      U c v 1 = ((c ^ ell : Circle) : ℂ) * v 1) →
    (∀ (c : Circle) (v : SU2Model),
      (U c).symm v 0 = ((c ^ ell : Circle) : ℂ) * v 0 ∧
      (U c).symm v 1 = (((c ^ ell)⁻¹ : Circle) : ℂ) * v 1) →
    let L := fun c : Circle => (adjointConjugation E q₀ F₀).symm.trans
      (adjointConjugation E q₀ (F₀.trans (U c)))
    (∀ (c : Circle) (T : AdjointModel) (v : SU2Model),
      AdjointFiber.toEnd _ (L c T) v =
        U c (AdjointFiber.toEnd _ T ((U c).symm v))) ∧
    (∀ (c : Circle) (T : AdjointModel) (v : SU2Model),
      AdjointFiber.toEnd _ ((L c).symm T) v =
        (U c).symm (AdjointFiber.toEnd _ T (U c v))) ∧
    (∀ (c : Circle) (q : ASDGeometry.Complement G)
      (F : E.Fiber q ≃ₗᵢ[ℂ] SU2Model),
      L c = (adjointConjugation E q F).symm.trans
        (adjointConjugation E q (F.trans (U c)))) ∧
    (∀ (c : Circle) (q w : ASDGeometry.Complement G) (hbase : w = q)
      (F : E.Fiber q ≃ₗᵢ[ℂ] SU2Model) (H : E.Fiber w ≃ₗᵢ[ℂ] SU2Model),
      (∀ v : E.Fiber q, H (hbase.symm ▸ v) = U c (F v)) →
      ∀ T : ASDAdjoint.Fiber E q,
        L c (adjointConjugation E q F T) =
          adjointConjugation E w H (hbase.symm ▸ T)) ∧
    (∀ (c : Circle) (q w : ASDGeometry.Complement G) (hbase : w = q)
      (F : E.Fiber q ≃ₗᵢ[ℂ] SU2Model) (H : E.Fiber w ≃ₗᵢ[ℂ] SU2Model),
      (∀ v : E.Fiber q, H (hbase.symm ▸ v) = U c (F v)) →
      ∀ T : ASDAdjoint.Fiber E w,
        (L c).symm (adjointConjugation E w H T) =
          adjointConjugation E q F (hbase ▸ T)) ∧
    (∀ (a b : Circle) (q w : ASDGeometry.Complement G) (hbase : w = q)
      (F : E.Fiber q ≃ₗᵢ[ℂ] SU2Model) (H : E.Fiber w ≃ₗᵢ[ℂ] SU2Model),
      (∀ v : E.Fiber q, H (hbase.symm ▸ v) = F v) →
      ∀ T : ASDAdjoint.Fiber E q,
        L (b / a) (adjointConjugation E q (F.trans (U a)) T) =
          adjointConjugation E w (H.trans (U b)) (hbase.symm ▸ T)) ∧
    (∀ (c : Circle) (q w : ASDGeometry.Complement G) (hbase : w = q)
      (F : E.Fiber q ≃ₗᵢ[ℂ] SU2Model) (H : E.Fiber w ≃ₗᵢ[ℂ] SU2Model),
      (∀ v : E.Fiber q, H (hbase.symm ▸ v) = U c (F v)) →
      ∀ A : AdjointModel ≃ₗᵢ[ℝ] AdjointModel,
        (∀ T : ASDAdjoint.Fiber E q,
          A (adjointConjugation E q F T) =
            adjointConjugation E w H (hbase.symm ▸ T)) →
        A = L c) ∧
    L 1 = LinearIsometryEquiv.refl ℝ AdjointModel ∧
    (∀ a b : Circle, L (a * b) = (L b).trans (L a)) ∧
    (∀ a : Circle, L a⁻¹ = (L a).symm) ∧
    (∀ a b : Circle, L (b / a) = (L a).symm.trans (L b)) ∧
    (∀ a b c : Circle, (L (b / a)).trans (L (c / b)) = L (c / a)) := by
  intro K d G E q₀ F₀ ell U hU hV
  let L := fun c : Circle => (adjointConjugation E q₀ F₀).symm.trans
    (adjointConjugation E q₀ (F₀.trans (U c)))
  obtain ⟨hOne, hMul, hInv⟩ := unitaryLaws ell U hU hV
  have hRead :
    (∀ (c : Circle) (T : AdjointModel) (v : SU2Model),
      AdjointFiber.toEnd _ (L c T) v =
        U c (AdjointFiber.toEnd _ T ((U c).symm v))) :=
    fun c T v => readChange E q₀ F₀ (U c) T v
  have hBack :
    (∀ (c : Circle) (T : AdjointModel) (v : SU2Model),
      AdjointFiber.toEnd _ ((L c).symm T) v =
        (U c).symm (AdjointFiber.toEnd _ T (U c v))) :=
    fun c T v => inverseRead (U c) (L c) (hRead c) T v
  obtain ⟨hAll, hMove, hReverse, hUnique⟩ := throughFrames E U L hRead
  exact ⟨hRead, hBack, hAll, hMove, hReverse,
    throughRatio E U L hMul hInv hMove, hUnique,
    adjointLaws U L hOne hMul hInv hRead hBack⟩

private theorem checkedExpected :
  ∀ {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
    (E : FramedSU2Bundle.{u} d G) (q₀ : ASDGeometry.Complement G)
    (F₀ : E.Fiber q₀ ≃ₗᵢ[ℂ] SU2Model) (ell : ℕ)
    (U : Circle → SU2Model ≃ₗᵢ[ℂ] SU2Model),
    (∀ (c : Circle) (v : SU2Model),
      U c v 0 = (((c ^ ell)⁻¹ : Circle) : ℂ) * v 0 ∧
      U c v 1 = ((c ^ ell : Circle) : ℂ) * v 1) →
    (∀ (c : Circle) (v : SU2Model),
      (U c).symm v 0 = ((c ^ ell : Circle) : ℂ) * v 0 ∧
      (U c).symm v 1 = (((c ^ ell)⁻¹ : Circle) : ℂ) * v 1) →
    let L := fun c : Circle => (adjointConjugation E q₀ F₀).symm.trans
      (adjointConjugation E q₀ (F₀.trans (U c)))
    (∀ (c : Circle) (T : AdjointModel) (v : SU2Model),
      AdjointFiber.toEnd _ (L c T) v =
        U c (AdjointFiber.toEnd _ T ((U c).symm v))) ∧
    (∀ (c : Circle) (T : AdjointModel) (v : SU2Model),
      AdjointFiber.toEnd _ ((L c).symm T) v =
        (U c).symm (AdjointFiber.toEnd _ T (U c v))) ∧
    (∀ (c : Circle) (q : ASDGeometry.Complement G)
      (F : E.Fiber q ≃ₗᵢ[ℂ] SU2Model),
      L c = (adjointConjugation E q F).symm.trans
        (adjointConjugation E q (F.trans (U c)))) ∧
    (∀ (c : Circle) (q w : ASDGeometry.Complement G) (hbase : w = q)
      (F : E.Fiber q ≃ₗᵢ[ℂ] SU2Model) (H : E.Fiber w ≃ₗᵢ[ℂ] SU2Model),
      (∀ v : E.Fiber q, H (hbase.symm ▸ v) = U c (F v)) →
      ∀ T : ASDAdjoint.Fiber E q,
        L c (adjointConjugation E q F T) =
          adjointConjugation E w H (hbase.symm ▸ T)) ∧
    (∀ (c : Circle) (q w : ASDGeometry.Complement G) (hbase : w = q)
      (F : E.Fiber q ≃ₗᵢ[ℂ] SU2Model) (H : E.Fiber w ≃ₗᵢ[ℂ] SU2Model),
      (∀ v : E.Fiber q, H (hbase.symm ▸ v) = U c (F v)) →
      ∀ T : ASDAdjoint.Fiber E w,
        (L c).symm (adjointConjugation E w H T) =
          adjointConjugation E q F (hbase ▸ T)) ∧
    (∀ (a b : Circle) (q w : ASDGeometry.Complement G) (hbase : w = q)
      (F : E.Fiber q ≃ₗᵢ[ℂ] SU2Model) (H : E.Fiber w ≃ₗᵢ[ℂ] SU2Model),
      (∀ v : E.Fiber q, H (hbase.symm ▸ v) = F v) →
      ∀ T : ASDAdjoint.Fiber E q,
        L (b / a) (adjointConjugation E q (F.trans (U a)) T) =
          adjointConjugation E w (H.trans (U b)) (hbase.symm ▸ T)) ∧
    (∀ (c : Circle) (q w : ASDGeometry.Complement G) (hbase : w = q)
      (F : E.Fiber q ≃ₗᵢ[ℂ] SU2Model) (H : E.Fiber w ≃ₗᵢ[ℂ] SU2Model),
      (∀ v : E.Fiber q, H (hbase.symm ▸ v) = U c (F v)) →
      ∀ A : AdjointModel ≃ₗᵢ[ℝ] AdjointModel,
        (∀ T : ASDAdjoint.Fiber E q,
          A (adjointConjugation E q F T) =
            adjointConjugation E w H (hbase.symm ▸ T)) →
        A = L c) ∧
    L 1 = LinearIsometryEquiv.refl ℝ AdjointModel ∧
    (∀ a b : Circle, L (a * b) = (L b).trans (L a)) ∧
    (∀ a : Circle, L a⁻¹ = (L a).symm) ∧
    (∀ a b : Circle, L (b / a) = (L a).symm.trans (L b)) ∧
    (∀ a b c : Circle, (L (b / a)).trans (L (c / b)) = L (c / a)) := circlePhaseTransportsTheActualAdjointFrames.{u}

end KnotHolonomy.ProofExecution20261113.OriginalCirclePhaseTransportsTheActualAdjointFrames
