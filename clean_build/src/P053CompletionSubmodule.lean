import KnotHolonomy.ContractRevision20261117.SourceForward0306.Analytic.I03
import Mathlib.Analysis.Normed.Operator.Extend
import RellichCompactTransport

/-! Exact completion of a bounded original core map, and restriction of
a proved compact core operator to an invariant algebraic submodule.  The
submodule completion uses precisely the original pullback pre-inner form. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 400000
open Set Function
open scoped Topology
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open NativeSobolevCompletion NativeTargetJets

namespace P053.CompletionSubmodule
universe u v
variable {E : Type u} [AddCommGroup E] [Module ℝ E]
  {F : Type v} [AddCommGroup F] [Module ℝ F]

def lift (A : PreInnerProductSpace.Core ℝ E) (B : PreInnerProductSpace.Core ℝ F)
    (L : E →ₗ[ℝ] F) : completedCore A →L[ℝ] completedCore B :=
  ((coreInsertion B).comp L).extendOfNorm (coreInsertion A)

theorem lift_core (A : PreInnerProductSpace.Core ℝ E) (B : PreInnerProductSpace.Core ℝ F)
    (L : E →ₗ[ℝ] F) (c : ℝ)
    (h : ∀ a, ‖coreInsertion B (L a)‖ ≤ c * ‖coreInsertion A a‖) (a : E) :
    lift A B L (coreInsertion A a) = coreInsertion B (L a) :=
  ((coreInsertion B).comp L).extendOfNorm_eq (coreInsertion_denseRange A) ⟨c,h⟩ a

def subForm (A : PreInnerProductSpace.Core ℝ E) (P : Submodule ℝ E) :
    PreInnerProductSpace.Core ℝ P := pullbackPreInner A P.subtype

theorem sub_core_norm (A : PreInnerProductSpace.Core ℝ E) (P : Submodule ℝ E) (a : P) :
    ‖coreInsertion (subForm A P) a‖ = ‖coreInsertion A a.val‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [coreInsertion_norm_sq,coreInsertion_norm_sq]
  rfl

def inclusion (A : PreInnerProductSpace.Core ℝ E) (P : Submodule ℝ E) :
    completedCore (subForm A P) →L[ℝ] completedCore A :=
  lift (subForm A P) A P.subtype

theorem inclusion_core (A : PreInnerProductSpace.Core ℝ E) (P : Submodule ℝ E) (a : P) :
    inclusion A P (coreInsertion (subForm A P) a) = coreInsertion A a.val :=
  lift_core (subForm A P) A P.subtype 1
    (fun a => by rw [sub_core_norm,one_mul]; rfl) a

theorem inclusion_norm (A : PreInnerProductSpace.Core ℝ E) (P : Submodule ℝ E)
    (u : completedCore (subForm A P)) : ‖inclusion A P u‖ = ‖u‖ := by
  have he : (fun v => ‖inclusion A P v‖) = (fun v : completedCore (subForm A P) => ‖v‖) :=
    (coreInsertion_denseRange (subForm A P)).equalizer
      (inclusion A P).continuous.norm continuous_norm (funext fun a => by
        change ‖inclusion A P (coreInsertion (subForm A P) a)‖ =
          ‖coreInsertion (subForm A P) a‖
        rw [inclusion_core]
        exact (sub_core_norm A P a).symm)
  exact congrFun he u

variable (lo hi : PreInnerProductSpace.Core ℝ E) (P : Submodule ℝ E)
  (band : E →ₗ[ℝ] E) (hP : ∀ a : P, band a.val ∈ P)

def restrictedCore : P →ₗ[ℝ] P where
  toFun a := ⟨band a.val,hP a⟩
  map_add' a b := Subtype.ext (map_add band a.val b.val)
  map_smul' c a := Subtype.ext (map_smul band c a.val)

variable (K : completedCore hi →L[ℝ] completedCore lo)
  (hK : ∀ a, K (coreInsertion hi a) = coreInsertion lo (band a))

include hK in
theorem restricted_core_bound (a : P) :
    ‖coreInsertion (subForm lo P) (restrictedCore P band hP a)‖ ≤
      ‖K‖ * ‖coreInsertion (subForm hi P) a‖ := by
  rw [sub_core_norm,sub_core_norm]
  change ‖coreInsertion lo (band a.val)‖ ≤ ‖K‖ * ‖coreInsertion hi a.val‖
  rw [← hK]
  exact K.le_opNorm _

def restriction : completedCore (subForm hi P) →L[ℝ] completedCore (subForm lo P) :=
  lift (subForm hi P) (subForm lo P) (restrictedCore P band hP)

include K hK

theorem restriction_core (a : P) :
    restriction lo hi P band hP (coreInsertion (subForm hi P) a) =
      coreInsertion (subForm lo P) (restrictedCore P band hP a) :=
  lift_core (subForm hi P) (subForm lo P) (restrictedCore P band hP) ‖K‖
    (restricted_core_bound lo hi P band hP K hK) a

theorem inclusion_restriction :
    (inclusion lo P).comp (restriction lo hi P band hP) = K.comp (inclusion hi P) := by
  apply DFunLike.coe_injective
  exact (coreInsertion_denseRange (subForm hi P)).equalizer
    ((inclusion lo P).comp (restriction lo hi P band hP)).continuous
    (K.comp (inclusion hi P)).continuous (funext fun a => by
      change inclusion lo P (restriction lo hi P band hP (coreInsertion (subForm hi P) a)) =
        K (inclusion hi P (coreInsertion (subForm hi P) a))
      rw [restriction_core lo hi P band hP K hK,inclusion_core,inclusion_core,hK]
      rfl)

theorem restriction_compact (hcompact : IsCompactOperator K) :
    IsCompactOperator (restriction lo hi P band hP) := by
  apply P038.RellichCompactTransport.compact_of_norm_lower_bound
    (inclusion lo P) 1 (by intro y; rw [inclusion_norm]; simp)
  rw [inclusion_restriction lo hi P band hP K hK]
  exact hcompact.comp_clm (inclusion hi P)

#print axioms lift_core
#print axioms inclusion_norm
#print axioms restriction_core
#print axioms restriction_compact
end P053.CompletionSubmodule
