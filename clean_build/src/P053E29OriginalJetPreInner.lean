import P053E29OriginalJetPairing

/-! The same original finite-jet pre-inner product, obtained with only the
actual lift-completeness law. Its entire record is definitionally equal to
the old larger-parameter construction. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000
open Set MeasureTheory
open scoped Topology ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P036OriginalJetPairing
open NativeFiniteJets
universe u v
variable {M : Type u} [TopologicalSpace M] [T2Space M]
variable [MeasurableSpace M] [BorelSpace M]
variable {A : NativeAtlasData M}
variable {V : A.Chart → Type v} [∀ i, NormedAddCommGroup (V i)]
variable [∀ i, InnerProductSpace ℝ (V i)]
variable {B : NativeAdjointData A V} {q : ℕ}
variable {R : NativeOrderedTensorData A V B q}
variable (C : LocalConnectionCoefficients A V) (g : NativeMetricData A)
variable (hA : ∀ i, ContDiffOn ℝ ∞ (C.coefficient i) (A.domain i))
variable (hΓ : ∀ i, ContDiffOn ℝ ∞ (C.christoffel i) (A.domain i))
variable (hCov : ActualFirstCovariantArrowLaw B C) (hLift : LiftComplete A)
variable (m : ℕ) (μ : MeasureTheory.Measure M) [MeasureTheory.IsFiniteMeasureOnCompacts μ]
local notation "Core" => NativeCompactCore.Core A
  (fun i => NativeOrdered A.dimension q (V i)) R.toNativeLinearTransport
local notation "F" => field C g hA hΓ hCov hLift m μ

theorem field_read (s t : Core) (i : A.Chart) (x : A.Model) (hx : x ∈ A.domain i) :
    F s t (A.projection i x) = nativeJetPairing C g s t m i x :=
  (field_spec C g hA hΓ hCov hLift m μ s t).2.2.2 i x hx

theorem field_comm (s t : Core) : F s t = F t s := by
  funext p
  obtain ⟨i,x,hx,rfl⟩ := A.covers p
  rw [field_read, field_read] <;> try exact hx
  unfold nativeJetPairing
  apply Finset.sum_congr rfl
  intro n hn
  exact nativeOrderedPairing_comm g i x hx _ _

theorem field_add (s t z : Core) : F (s+t) z = fun p => F s z p + F t z p := by
  funext p
  obtain ⟨i,x,hx,rfl⟩ := A.covers p
  rw [field_read, field_read, field_read] <;> try exact hx
  exact nativeJetPairing_add_left C g s t z hA hΓ m i x hx

theorem field_smul (c : ℝ) (s t : Core) : F (c • s) t = fun p => c * F s t p := by
  funext p
  obtain ⟨i,x,hx,rfl⟩ := A.covers p
  rw [field_read, field_read] <;> try exact hx
  exact nativeJetPairing_smul_left C g s t hA hΓ c m i x hx

theorem field_nonneg (s : Core) (p : M) : 0 ≤ F s s p := by
  obtain ⟨i,x,hx,rfl⟩ := A.covers p
  rw [field_read] <;> try exact hx
  unfold nativeJetPairing
  apply Finset.sum_nonneg
  intro n hn
  rw [← nativeOrderedEnergy_eq_intrinsic g i x hx (orderedCovariantTensorJet C s n i x)]
  exact orderedCoefficientEnergy_nonneg (Geometry.GG37.nativeMetricFrame A g i x)
    (orderedCovariantTensorJet C s n i x)

/-- The literal same finite-jet pre-inner product over the same base measure. -/
def finitePreInner : PreInnerProductSpace.Core ℝ Core where
  inner := fun s t => ∫ p, F s t p ∂μ
  conj_inner_symm := by
    intro s t
    change (∫ p, F t s p ∂μ) = (∫ p, F s t p ∂μ)
    rw [field_comm C g hA hΓ hCov hLift m μ t s]
  re_inner_nonneg := by
    intro s
    exact integral_nonneg (field_nonneg C g hA hΓ hCov hLift m μ s)
  add_left := by
    intro s t z
    rw [field_add]
    exact integral_add (field_spec C g hA hΓ hCov hLift m μ s z).2.2.1
      (field_spec C g hA hΓ hCov hLift m μ t z).2.2.1
  smul_left := by
    intro s t c
    change (∫ p, F (c • s) t p ∂μ) = c * (∫ p, F s t p ∂μ)
    rw [field_smul]
    exact integral_const_mul c (F s t)

/-- Equality of the entire original record, hence also of its original
zero seminorm relation, quotient, completion, and insertion. -/
theorem finitePreInner_eq_original (L : NativeAtlasLaws A) :
    finitePreInner (R:=R) C g hA hΓ hCov hLift m μ =
      globalFiniteJetPreInner (R:=R) L C g hA hΓ hCov m μ := by
  rfl

#print axioms finitePreInner
#print axioms finitePreInner_eq_original
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P036OriginalJetPairing
