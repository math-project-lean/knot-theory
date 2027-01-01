import KnotHolonomy.ContractRevision20261117.SourceForward0306.Analytic.I02JetArrowAndEnergy

/-!
First covariant tensor naturality from the primitive colour and tangent
coefficient equations on the literal native atlas arrows. The equations
below are explicit hypotheses of this adapter; they are not claimed to have
been derived from the original ASDSetup in this file.
-/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped ContDiff Topology BigOperators

namespace KnotHolonomy.P002I02
open ContractRevision20261117.SourceForward0306
open ContractRevision20261117.SourceForward0306.NativeFiniteJets
open ContractRevision20261020.NativeModelTensorCoefficients

universe u v
variable {M : Type u} [TopologicalSpace M] {A : NativeAtlasData M}
variable {V : A.Chart → Type v} [∀ i, NormedAddCommGroup (V i)]
  [∀ i, InnerProductSpace ℝ (V i)]
variable (B : NativeAdjointData A V) (C : LocalConnectionCoefficients A V)

theorem nativeArrowJacobian_eq_fderiv (a : A.Arrow) (x : A.Model)
    (hx : x ∈ A.arrowDomain a) :
    (A.derivative a x).toContinuousLinearMap = fderiv ℝ (A.arrow a) x := by
  rw [A.derivative_eq a x hx, fderivWithin_of_isOpen (A.arrowDomain_open a) hx]

theorem nativeArrowJacobian_smooth (a : A.Arrow) :
    ContDiffOn ℝ ∞ (fun x => (A.derivative a x).toContinuousLinearMap)
      (A.arrowDomain a) := by
  apply ((A.arrow_smooth a).fderiv_of_isOpen (m := ∞)
    (A.arrowDomain_open a) (by simp)).congr
  intro x hx
  exact nativeArrowJacobian_eq_fderiv a x hx

/-- Primitive colour connection transformation on the actual transition. -/
def PrimitiveColourArrowLaw : Prop :=
  ∀ a x, x ∈ A.arrowDomain a → ∀ (u : A.Model) (w : V (A.sourceChart a)),
    (fderiv ℝ (fun y => (B.transition a y).toContinuousLinearMap) x u) w +
      C.coefficient (A.targetChart a) (A.arrow a x) (A.derivative a x u)
        (B.transition a x w) =
      B.transition a x (C.coefficient (A.sourceChart a) x u w)

/-- Primitive tangent connection transformation on the actual Jacobian. -/
def PrimitiveTangentArrowLaw : Prop :=
  ∀ a x, x ∈ A.arrowDomain a → ∀ (u w : A.Model),
    (fderiv ℝ (fun y => (A.derivative a y).toContinuousLinearMap) x u) w +
      C.christoffel (A.targetChart a) (A.arrow a x) (A.derivative a x u)
        (A.derivative a x w) =
      A.derivative a x (C.christoffel (A.sourceChart a) x u w)

theorem fderiv_fixed_clm_apply {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (J : E → F →L[ℝ] G) (x u : E) (w : F)
    (hJ : DifferentiableAt ℝ J x) :
    fderiv ℝ (fun y => J y w) x u = (fderiv ℝ J x u) w := by
  have h := congrArg (fun L : E →L[ℝ] G => L u)
    (hJ.hasFDerivAt.clm_apply (hasFDerivAt_const w x)).fderiv
  simpa only [add_apply, ContinuousLinearMap.comp_apply,
    zero_apply, map_zero, zero_add,
    ContinuousLinearMap.flip_apply] using h

/-- Differentiate the actual all-slot arrow law, retaining every moving
Jacobian slot term. This reuses the existing multilinear product rule. -/
theorem differentiated_actual_jet_arrow {r : ℕ}
    (f : JetFamily (A := A) (V := V) r)
    (hf : ∀ i, ContDiffOn ℝ ∞ (f i) (A.domain i))
    (hF : ActualJetArrowLaw B f)
    (a : A.Arrow) (x : A.Model) (hx : x ∈ A.arrowDomain a)
    (u : A.Model) (w : Fin r → A.Model) :
    (fderiv ℝ (f (A.targetChart a)) (A.arrow a x) (A.derivative a x u))
        (fun j => A.derivative a x (w j)) +
      ∑ j : Fin r, f (A.targetChart a) (A.arrow a x)
        (Function.update (fun k => A.derivative a x (w k)) j
          ((fderiv ℝ (fun y => (A.derivative a y).toContinuousLinearMap) x u) (w j))) =
      B.transition a x ((fderiv ℝ (f (A.sourceChart a)) x u) w) +
        (fderiv ℝ (fun y => (B.transition a y).toContinuousLinearMap) x u)
          (f (A.sourceChart a) x w) := by
  have hφ : DifferentiableAt ℝ (A.arrow a) x :=
    ((A.arrow_smooth a x hx).contDiffAt
      ((A.arrowDomain_open a).mem_nhds hx)).differentiableAt (by simp)
  have hJ : DifferentiableAt ℝ
      (fun y => (A.derivative a y).toContinuousLinearMap) x :=
    ((nativeArrowJacobian_smooth a x hx).contDiffAt
      ((A.arrowDomain_open a).mem_nhds hx)).differentiableAt (by simp)
  have hT : DifferentiableAt ℝ
      (fun y => (B.transition a y).toContinuousLinearMap) x :=
    ((B.transition_smooth a x hx).contDiffAt
      ((A.arrowDomain_open a).mem_nhds hx)).differentiableAt (by simp)
  have hfs : DifferentiableAt ℝ (f (A.sourceChart a)) x :=
    ((hf (A.sourceChart a) x (A.arrowDomain_subset a hx)).contDiffAt
      ((A.domain_open _).mem_nhds (A.arrowDomain_subset a hx))).differentiableAt (by simp)
  have hft : DifferentiableAt ℝ (f (A.targetChart a)) (A.arrow a x) :=
    ((hf (A.targetChart a) (A.arrow a x) (A.arrow_mem a x hx)).contDiffAt
      ((A.domain_open _).mem_nhds (A.arrow_mem a x hx))).differentiableAt (by simp)
  have hcomp : fderiv ℝ (fun y => f (A.targetChart a) (A.arrow a y)) x =
      (fderiv ℝ (f (A.targetChart a)) (A.arrow a x)).comp
        (A.derivative a x).toContinuousLinearMap := by
    rw [nativeArrowJacobian_eq_fderiv a x hx]
    exact (hft.hasFDerivAt.comp x hφ.hasFDerivAt).fderiv
  have hslot (j : Fin r) :
      fderiv ℝ (fun y => A.derivative a y (w j)) x u =
        (fderiv ℝ (fun y => (A.derivative a y).toContinuousLinearMap) x u) (w j) :=
    fderiv_fixed_clm_apply _ x u (w j) hJ
  have hl := actualModelTensor_fderiv_apply
    (fun y => f (A.targetChart a) (A.arrow a y))
    (fun j y => A.derivative a y (w j)) x u (hft.comp x hφ)
    (fun j => hJ.clm_apply (differentiableAt_const (w j)))
  rw [hcomp] at hl
  simp only [ContinuousLinearMap.comp_apply] at hl
  simp_rw [hslot] at hl
  have hfs_eval : DifferentiableAt ℝ (fun y => f (A.sourceChart a) y w) x :=
    (orderedEvaluation (V := V (A.sourceChart a)) w).differentiableAt.comp x hfs
  have hr := congrArg (fun L : A.Model →L[ℝ] V (A.targetChart a) => L u)
    (hT.hasFDerivAt.clm_apply hfs_eval.hasFDerivAt).fderiv
  rw [fderiv_orderedEvaluation _ x w hfs] at hr
  simp only [add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, orderedEvaluation_apply] at hr
  simp only [ContinuousLinearEquiv.coe_coe] at hr
  have he :
      (fun y => f (A.targetChart a) (A.arrow a y)
        (fun j => A.derivative a y (w j))) =ᶠ[𝓝 x]
      (fun y => B.transition a y (f (A.sourceChart a) y w)) := by
    filter_upwards [(A.arrowDomain_open a).mem_nhds hx] with y hy
    exact hF a y hy w
  have hd := congrArg (fun L : A.Model →L[ℝ] V (A.targetChart a) => L u) he.fderiv_eq
  rw [hl, hr] at hd
  exact hd

theorem actual_first_covariant_arrow_of_primitive_laws [T2Space M]
    (hColour : PrimitiveColourArrowLaw B C)
    (hTangent : PrimitiveTangentArrowLaw C) :
    ActualFirstCovariantArrowLaw B C := by
  intro r f hf hF a x hx z
  let u : A.Model := z 0
  let w : Fin r → A.Model := Fin.tail z
  have hd := differentiated_actual_jet_arrow B f hf hF a x hx u w
  have hc := hColour a x hx u (f (A.sourceChart a) x w)
  rw [← hF a x hx w] at hc
  have hslot (j : Fin r) :
      B.transition a x (f (A.sourceChart a) x
        (Function.update w j (C.christoffel (A.sourceChart a) x u (w j)))) =
      f (A.targetChart a) (A.arrow a x)
        (Function.update (fun k => A.derivative a x (w k)) j
          ((fderiv ℝ (fun y => (A.derivative a y).toContinuousLinearMap) x u) (w j))) +
      f (A.targetChart a) (A.arrow a x)
        (Function.update (fun k => A.derivative a x (w k)) j
          (C.christoffel (A.targetChart a) (A.arrow a x) (A.derivative a x u)
            (A.derivative a x (w j)))) := by
    rw [← hF a x hx]
    have hup :
        (fun k => A.derivative a x
          (Function.update w j (C.christoffel (A.sourceChart a) x u (w j)) k)) =
        Function.update (fun k => A.derivative a x (w k)) j
          (A.derivative a x (C.christoffel (A.sourceChart a) x u (w j))) := by
      funext k
      by_cases hk : k = j
      · subst k
        simp
      · simp [hk]
    rw [hup, ← hTangent a x hx u (w j)]
    exact (f (A.targetChart a) (A.arrow a x)).map_update_add _ j _ _
  have hsum :
      B.transition a x (∑ j : Fin r, f (A.sourceChart a) x
        (Function.update w j (C.christoffel (A.sourceChart a) x u (w j)))) =
      (∑ j : Fin r, f (A.targetChart a) (A.arrow a x)
        (Function.update (fun k => A.derivative a x (w k)) j
          ((fderiv ℝ (fun y => (A.derivative a y).toContinuousLinearMap) x u) (w j)))) +
      ∑ j : Fin r, f (A.targetChart a) (A.arrow a x)
        (Function.update (fun k => A.derivative a x (w k)) j
          (C.christoffel (A.targetChart a) (A.arrow a x) (A.derivative a x u)
            (A.derivative a x (w j)))) := by
    rw [map_sum]
    simp_rw [hslot]
    exact Finset.sum_add_distrib
  change orderedCovariantTensor C (A.targetChart a) (f (A.targetChart a))
    (A.arrow a x) (fun k => A.derivative a x (z k)) =
    B.transition a x (orderedCovariantTensor C (A.sourceChart a) (f (A.sourceChart a)) x z)
  rw [orderedCovariantTensor_apply, orderedCovariantTensor_apply,
    tangentSlotDifferential_apply, tangentSlotDifferential_apply]
  change
    (fderiv ℝ (f (A.targetChart a)) (A.arrow a x) (A.derivative a x u))
      (fun j => A.derivative a x (w j)) +
      C.coefficient (A.targetChart a) (A.arrow a x) (A.derivative a x u)
        (f (A.targetChart a) (A.arrow a x) (fun j => A.derivative a x (w j))) -
      (∑ j : Fin r, f (A.targetChart a) (A.arrow a x)
        (Function.update (fun k => A.derivative a x (w k)) j
          (C.christoffel (A.targetChart a) (A.arrow a x) (A.derivative a x u)
            (A.derivative a x (w j))))) =
    B.transition a x
      ((fderiv ℝ (f (A.sourceChart a)) x u) w +
        C.coefficient (A.sourceChart a) x u (f (A.sourceChart a) x w) -
        ∑ j : Fin r, f (A.sourceChart a) x
          (Function.update w j (C.christoffel (A.sourceChart a) x u (w j))))
  rw [map_sub, map_add, hsum, ← hc, eq_sub_of_add_eq hd]
  abel

#print axioms nativeArrowJacobian_smooth
#print axioms differentiated_actual_jet_arrow
#print axioms actual_first_covariant_arrow_of_primitive_laws

end KnotHolonomy.P002I02
