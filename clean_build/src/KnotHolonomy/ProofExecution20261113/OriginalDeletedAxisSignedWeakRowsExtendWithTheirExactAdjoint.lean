import KnotHolonomy.ProofExecution20261113.OriginalCodimensionTwoSobolevExtension
import KnotHolonomy.ProofExecution20261113.OriginalCoulombSameFieldHasItsActualHigherWeakJets

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 32000
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 60000000
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory
open scoped _root_.Topology ContDiff BigOperators Pointwise InnerProductSpace
open KnotHolonomy.ProofExecution20261113
open OriginalCoulombSameFieldHasItsActualHigherWeakJets
  (E4 C4 firstWeakJet weakFirstOrder actualFirstOrder)
open OriginalCodimensionTwoSobolevExtension
open private dx dx_smooth adjointRealL dx_adjoint_apply from
  KnotHolonomy.ProofExecution20261113.OriginalCoulombSameFieldHasItsActualHigherWeakJets

namespace KnotHolonomy.ProofExecution20261113.OriginalDeletedAxisSignedWeakRowsExtendWithTheirExactAdjoint

private abbrev Coefficient := C4 →L[ℂ] C4
private abbrev RealCoefficient := C4 →L[ℝ] C4
private abbrev Gradient := E4 →L[ℝ] C4
private abbrev Principal := Gradient →L[ℝ] C4
private abbrev Row := Fin 4 → E4 → Coefficient

/- The jet theorem contracts a real Fréchet derivative. Restrict the scalar
   action only on the coefficients. The pairing below stays complex. -/
private def realAdjoint : Coefficient →L[ℝ] RealCoefficient :=
  (ContinuousLinearMap.restrictScalarsL ℂ C4 C4 ℝ ℝ).comp (adjointRealL ℂ)

private def evaluateAtBasis (i : Fin 4) : Gradient →L[ℝ] C4 :=
  ContinuousLinearMap.apply ℝ C4 (S4StereographicMetric.basis i)

private def principalPart (A : Row) (x : E4) : Principal :=
  ∑ i : Fin 4, (realAdjoint (A i x)).comp (evaluateAtBasis i)

private def divergence (A : Row) (x : E4) : RealCoefficient :=
  ∑ i : Fin 4, realAdjoint (dx (A i) i x)

private def lowerPart (A : Row) (B : E4 → Coefficient) (x : E4) : RealCoefficient :=
  realAdjoint (B x) - divergence A x

private theorem continuous_sum_compositions
    {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (a : Fin 4 → E4 → F →L[ℝ] F) (e : Fin 4 → E →L[ℝ] F)
    (ha : ∀ i, Continuous (a i)) :
    Continuous (fun x => ∑ i : Fin 4, (a i x).comp (e i)) := by
  apply continuous_finsetSum
  intro i _
  exact (ha i).clm_comp (continuous_const (y := e i))

private theorem continuous_principalPart {A : Row}
    (hA : ∀ i, ContDiff ℝ ∞ (A i)) :
    Continuous (principalPart A) := by
  exact continuous_sum_compositions (E := Gradient) (F := C4)
    (fun i x => realAdjoint (A i x)) evaluateAtBasis
    (fun i => realAdjoint.continuous.comp (hA i).continuous)

private theorem continuous_divergence {A : Row}
    (hA : ∀ i, ContDiff ℝ ∞ (A i)) :
    Continuous (divergence A) := by
  unfold divergence
  apply continuous_finsetSum
  intro i _
  have hi : ContDiff ℝ ∞ (dx (A i) i) := dx_smooth (hA i) i
  exact realAdjoint.continuous.comp hi.continuous

private theorem continuous_lowerPart {A : Row} {B : E4 → Coefficient}
    (hA : ∀ i, ContDiff ℝ ∞ (A i)) (hB : Continuous B) :
    Continuous (lowerPart A B) := by
  have hc : Continuous (fun x => realAdjoint (B x)) :=
    realAdjoint.continuous.comp hB
  exact hc.sub (continuous_divergence hA)

private theorem principalPart_apply (A : Row) (x : E4) (D : Gradient) :
    principalPart A x D =
      ∑ i : Fin 4, (A i x).adjoint (D (S4StereographicMetric.basis i)) := by
  unfold principalPart
  rw [_root_.sum_apply]
  rfl

private theorem divergence_apply (A : Row) (x : E4) (z : C4) :
    divergence A x z =
      ∑ i : Fin 4, (dx (A i) i x).adjoint z := by
  unfold divergence
  rw [_root_.sum_apply]
  rfl

private theorem lowerPart_apply (A : Row) (B : E4 → Coefficient)
    (x : E4) (z : C4) :
    lowerPart A B x z = (B x).adjoint z - divergence A x z := by
  rfl

/- Keep both summands of the product derivative before moving either one
   to the lower-order term. In particular B need only be continuous. -/
private theorem derivative_sum {A : Row} {φ : E4 → C4}
    (hA : ∀ i, ContDiff ℝ ∞ (A i)) (hφ : ContDiff ℝ ∞ φ) (x : E4) :
    (∑ i : Fin 4, fderiv ℝ (fun y => (A i y).adjoint (φ y)) x
      (S4StereographicMetric.basis i)) =
      principalPart A x (fderiv ℝ φ x) + divergence A x (φ x) := by
  rw [principalPart_apply, divergence_apply, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  exact congrFun (dx_adjoint_apply (hA i) hφ i) x

private def signedTest (A : Row) (B : E4 → Coefficient)
    (φ : E4 → C4) (x : E4) : C4 :=
  -(∑ i : Fin 4, fderiv ℝ (fun y => (A i y).adjoint (φ y)) x
    (S4StereographicMetric.basis i)) + (B x).adjoint (φ x)

private def nativeTest (P : E4 → Principal) (L : E4 → RealCoefficient)
    (φ : E4 → C4) (x : E4) : C4 :=
  L x (φ x) - P x (fderiv ℝ φ x)

private theorem exact_test {A : Row} (B : E4 → Coefficient)
    (hA : ∀ i, ContDiff ℝ ∞ (A i)) {φ : E4 → C4}
    (hφ : ContDiff ℝ ∞ φ) :
    nativeTest (principalPart A) (lowerPart A B) φ = signedTest A B φ := by
  funext x
  unfold nativeTest signedTest
  rw [derivative_sum hA hφ, lowerPart_apply]
  abel

/- Include the two global integrability claims in the relation. No equality
   is inferred just from a convention for divergent Bochner integrals. -/
private def pairing (v g φ ψ : E4 → C4) : Prop :=
  Integrable (fun x => inner ℂ (φ x) (g x)) ∧
  Integrable (fun x => inner ℂ (ψ x) (v x)) ∧
  (∫ x, inner ℂ (φ x) (g x)) = ∫ x, inner ℂ (ψ x) (v x)

private def testedOn (S : Set E4) (test : (E4 → C4) → E4 → C4)
    (v g : E4 → C4) : Prop :=
  ∀ φ : E4 → C4, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    tsupport φ ⊆ S → pairing v g φ (test φ)

private theorem testedOn_iff (S : Set E4) {A : Row} (B : E4 → Coefficient)
    (hA : ∀ i, ContDiff ℝ ∞ (A i)) (v g : E4 → C4) :
    testedOn S (nativeTest (principalPart A) (lowerPart A B)) v g ↔
      testedOn S (signedTest A B) v g := by
  constructor
  · intro h φ hφ hc hs
    have hp := h φ hφ hc hs
    rw [exact_test B hA hφ] at hp
    exact hp
  · intro h φ hφ hc hs
    rw [exact_test B hA hφ]
    exact h φ hφ hc hs

private theorem signed_full (A : Row) (B : E4 → Coefficient)
    (v g : E4 → C4) (h : testedOn univ (signedTest A B) v g) :
    weakFirstOrder A B v g := by
  intro φ hφ hc
  exact h φ hφ hc (subset_univ _)

private theorem unit_density :
    ((volume : Measure E4).withDensity
      fun _ : E4 => ENNReal.ofReal (1 : ℝ)).restrict univ = volume := by
  have h : (fun _ : E4 => ENNReal.ofReal (1 : ℝ)) = 1 := by
    funext _
    exact ENNReal.ofReal_one
  rw [h, withDensity_one, Measure.restrict_univ]

private def twoFields (v g : E4 → C4) (j : ℕ) : E4 → C4 :=
  if j = 0 then v else g

private theorem fields_mem {v g : E4 → C4}
    (hv : MemLp v 2 volume) (hg : MemLp g 2 volume)
    (j : ℕ) :
    MemLp (twoFields v g j) 2 volume := by
  by_cases hj : j = 0
  · simpa only [twoFields, ite_eq_left hj] using hv
  · simpa only [twoFields, ite_eq_right hj] using hg

/- Specialize the finite family to one arrow v → g. Its only weak equation
   is at index 0, but the norm conclusions apply at both indices. -/
private theorem native_extension
    (split : E4 ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℂ)) :
    let normal := fun x : E4 => (WithLp.ofLp (split x)).2
    let Z := {x : E4 | normal x = 0}
    ∀ (P : E4 → Principal) (L : E4 → RealCoefficient),
      Continuous P → Continuous L →
      ∀ (v g : E4 → C4), MemLp v 2 volume → MemLp g 2 volume →
      testedOn (univ \ Z) (nativeTest P L) v g →
      (volume : Measure E4) Z = 0 ∧
      eLpNorm v 2 (volume.restrict (univ \ Z)) = eLpNorm v 2 volume ∧
      eLpNorm g 2 (volume.restrict (univ \ Z)) = eLpNorm g 2 volume ∧
      testedOn univ (nativeTest P L) v g := by
  intro normal Z P L hP hL v g hv hg hdel
  let V : ℕ → Type := fun _ => C4
  let A₀ : (j : ℕ) → E4 → (E4 →L[ℝ] V (j + 1)) →L[ℝ] V j :=
    fun _ => P
  let B₀ : (j : ℕ) → E4 → V (j + 1) →L[ℝ] V j :=
    fun _ => L
  let w : (j : ℕ) → E4 → V j := twoFields v g
  have hcoeff : ∀ j : ℕ, j < 1 →
      ContinuousOn (A₀ j) univ ∧ ContinuousOn (B₀ j) univ := by
    intro j _
    exact ⟨hP.continuousOn, hL.continuousOn⟩
  have hext := all_finite_native_weak_jets_extend_across_codimension_two.{0, 0}
    split univ (fun _ => (1 : ℝ))
    isOpen_univ measurable_const continuousOn_const (fun _ _ => zero_lt_one)
    ℂ V A₀ B₀ 1 w hcoeff
    (fun j _ => by
      rw [unit_density]
      exact fields_mem hv hg j)
    (fun j hj => by
      have hj0 : j = 0 := Nat.lt_one_iff.mp hj
      subst j
      intro φ hφ hc hs
      rw [unit_density]
      exact hdel φ hφ hc hs)
  obtain ⟨hZ, hfull, hnorm⟩ := hext
  have hvnorm := hnorm 0 (Nat.zero_le 1)
  have hgnorm := hnorm 1 le_rfl
  rw [unit_density] at hZ hvnorm hgnorm
  refine ⟨hZ, hvnorm, hgnorm, ?_⟩
  intro φ hφ hc hs
  have hp := hfull 0 Nat.zero_lt_one φ hφ hc hs
  rw [unit_density] at hp
  exact hp

theorem deleted_axis_signed_weak_rows_extend_with_their_exact_adjoint :
∀ (split : E4 ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℂ)),
  let normal := fun x : E4 => (WithLp.ofLp (split x)).2
  let Z := {x : E4 | normal x = 0}
  ∀ (A : Fin 4 → E4 → C4 →L[ℂ] C4) (B : E4 → C4 →L[ℂ] C4),
    (∀ i, ContDiff ℝ ∞ (A i)) → Continuous B →
    ∀ (v g : E4 → C4), MemLp v 2 volume → MemLp g 2 volume →
    (∀ φ : E4 → C4, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ univ \ Z →
      let adj := fun x : E4 =>
        -(∑ i : Fin 4, fderiv ℝ (fun y => (A i y).adjoint (φ y)) x
          (S4StereographicMetric.basis i)) + (B x).adjoint (φ x)
      Integrable (fun x => inner ℂ (φ x) (g x)) ∧
      Integrable (fun x => inner ℂ (adj x) (v x)) ∧
      (∫ x, inner ℂ (φ x) (g x)) = ∫ x, inner ℂ (adj x) (v x)) →
    (volume : Measure E4) Z = 0 ∧
    eLpNorm v 2 (volume.restrict (univ \ Z)) = eLpNorm v 2 volume ∧
    eLpNorm g 2 (volume.restrict (univ \ Z)) = eLpNorm g 2 volume ∧
    weakFirstOrder A B v g := by
  intro split normal Z A B hA hB v g hv hg hdeleted
  have hsigned : testedOn (univ \ Z) (signedTest A B) v g := hdeleted
  have hnative : testedOn (univ \ Z)
      (nativeTest (principalPart A) (lowerPart A B)) v g :=
    (testedOn_iff (univ \ Z) B hA v g).mpr hsigned
  obtain ⟨hZ, hvnorm, hgnorm, hfull⟩ :=
    native_extension split (principalPart A) (lowerPart A B)
      (continuous_principalPart hA) (continuous_lowerPart hA hB)
      v g hv hg hnative
  have hrow : testedOn univ (signedTest A B) v g :=
    (testedOn_iff univ B hA v g).mp hfull
  exact ⟨hZ, hvnorm, hgnorm, signed_full A B v g hrow⟩

private theorem checkedExpected :
  ∀ (split : E4 ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℂ)),
  let normal := fun x : E4 => (WithLp.ofLp (split x)).2
  let Z := {x : E4 | normal x = 0}
  ∀ (A : Fin 4 → E4 → C4 →L[ℂ] C4) (B : E4 → C4 →L[ℂ] C4),
    (∀ i, ContDiff ℝ ∞ (A i)) → Continuous B →
    ∀ (v g : E4 → C4), MemLp v 2 volume → MemLp g 2 volume →
    (∀ φ : E4 → C4, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ univ \ Z →
      let adj := fun x : E4 =>
        -(∑ i : Fin 4, fderiv ℝ (fun y => (A i y).adjoint (φ y)) x
          (S4StereographicMetric.basis i)) + (B x).adjoint (φ x)
      Integrable (fun x => inner ℂ (φ x) (g x)) ∧
      Integrable (fun x => inner ℂ (adj x) (v x)) ∧
      (∫ x, inner ℂ (φ x) (g x)) = ∫ x, inner ℂ (adj x) (v x)) →
    (volume : Measure E4) Z = 0 ∧
    eLpNorm v 2 (volume.restrict (univ \ Z)) = eLpNorm v 2 volume ∧
    eLpNorm g 2 (volume.restrict (univ \ Z)) = eLpNorm g 2 volume ∧
    weakFirstOrder A B v g := deleted_axis_signed_weak_rows_extend_with_their_exact_adjoint

end KnotHolonomy.ProofExecution20261113.OriginalDeletedAxisSignedWeakRowsExtendWithTheirExactAdjoint
