import I13OriginalTargetProjection
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Analytic.I13PhysicalDistributionEquivalences

/-! Exact normalization of the actual scalar plus alternating self-dual
compact target.  The original raw convention in
`KnotHolonomy/FullContracts20261013/ASDLinearization.lean` uses positive
metric trace and unaveraged exterior alternation.  The chart gauge convention
uses negative trace.  The two conventions differ by the scalar involution
below; the existing exterior normalization then adds exactly sqrt(2) in
the self-dual slot.  No operator or descent conclusion is assumed. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open scoped ContDiff BigOperators

namespace KnotHolonomy.P007I13.OperatorNormalization
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open NativeCompactCore NativeFiniteJets NativeInvariantSmoothing NativePositiveWeights
open KnotHolonomy.P007I13.GaugeTrace KnotHolonomy.P007I13.TargetProjection

universe u v

theorem realAlternationLinear_two (d : ℕ) (W : Type v)
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (T : NativeOrdered d 2 W) (X Y : NativeE d) :
    realAlternationLinear d 2 W T ![X, Y] = T ![X, Y] - T ![Y, X] := by
  have hperms : (Finset.univ : Finset (Equiv.Perm (Fin 2))) =
      {1, Equiv.swap 0 1} := by decide
  have hswap : (fun j : Fin 2 => ![X, Y] ((Equiv.swap 0 1) j)) = ![Y, X] := by
    funext j
    fin_cases j <;> simp
  change ContinuousMultilinearMap.alternatization T ![X, Y] = _
  rw [ContinuousMultilinearMap.alternatization_apply_apply, hperms,
    Finset.sum_insert (by decide), Finset.sum_singleton]
  simp [Function.comp_def, hswap, sub_eq_add_neg]

variable {M : Type u} [TopologicalSpace M] {A : NativeAtlasData M}
variable {V : A.Chart → Type v} [∀ i, NormedAddCommGroup (V i)]
  [∀ i, InnerProductSpace ℝ (V i)] {B : NativeAdjointData A V}
variable (R0 : NativeOrderedTensorData A V B 0)
  (Ra : NativeAlternatingTensorData A V B 2) (H : NativeHodgeTwoData A V)

local notation "Target" => ActualNativeCores.Target A V B Ra H R0

/-- The exact scalar-sign change on the original two genuine target slots. -/
def scalarFlip : Target ≃ₗ[ℝ] Target where
  toFun q := (-q.1, q.2)
  invFun q := (-q.1, q.2)
  left_inv q := Prod.ext (neg_neg q.1) rfl
  right_inv q := Prod.ext (neg_neg q.1) rfl
  map_add' q r := by
    apply Prod.ext
    · change -(q.1 + r.1) = -q.1 + -r.1
      exact (neg_add_rev q.1 r.1).trans (add_comm _ _)
    · rfl
  map_smul' c q := by
    apply Prod.ext
    · change -(c • q.1) = c • -q.1
      exact (smul_neg c q.1).symm
    · rfl

@[simp] theorem scalarFlip_fst (q : Target) :
    (scalarFlip R0 Ra H q).1 = -q.1 := rfl

@[simp] theorem scalarFlip_snd (q : Target) :
    (scalarFlip R0 Ra H q).2 = q.2 := rfl

theorem scalarFlip_involutive : Function.Involutive (scalarFlip R0 Ra H) := by
  intro q
  change (-(-q.1), q.2) = q
  simp

theorem scalarFlip_targetEquiv (w : BaseWeight A) (q : Target) :
    scalarFlip R0 Ra H (targetEquiv R0 Ra H w q) =
      targetEquiv R0 Ra H w (scalarFlip R0 Ra H q) := by
  apply Prod.ext
  · change -(coreEquiv R0.toNativeLinearTransport w q.1) =
      coreEquiv R0.toNativeLinearTransport w (-q.1)
    rw [map_neg]
  · rfl

theorem scalarFlip_targetEquiv_linear (w : BaseWeight A) :
    (scalarFlip R0 Ra H).toLinearMap.comp (targetEquiv R0 Ra H w).toLinearMap =
      (targetEquiv R0 Ra H w).toLinearMap.comp (scalarFlip R0 Ra H).toLinearMap := by
  apply LinearMap.ext
  intro q
  exact scalarFlip_targetEquiv R0 Ra H w q

theorem normalizeCore_scalarFlip (q : Target) :
    NativeExteriorJets.normalizeCore (scalarFlip R0 Ra H q) =
      (q.1, Real.sqrt 2 • q.2) := by
  change (-(-q.1), Real.sqrt 2 • q.2) = _
  simp

theorem normalizeCore_scalarFlip_scalar (q : Target) (i : A.Chart)
    (x : A.Model) (a : Fin 0 → A.Model) :
    (NativeExteriorJets.normalizeCore (scalarFlip R0 Ra H q)).1.val i x a =
      q.1.val i x a := by
  rw [normalizeCore_scalarFlip]

theorem normalizeCore_scalarFlip_sd (q : Target) (i : A.Chart) (x : A.Model) :
    (NativeExteriorJets.normalizeCore (scalarFlip R0 Ra H q)).2.val.val i x =
      Real.sqrt 2 • q.2.val.val i x := by
  rw [normalizeCore_scalarFlip]
  rfl

variable (g : NativeMetricData A) (R2 : NativeOrderedTensorData A V B 2)
  (HL : NativeHodgeTwoLaws A V B Ra H)

theorem scalarFlip_targetProjection_scalar
    (s : Core A (fun i => NativeOrdered A.dimension 2 (V i)) R2.toNativeLinearTransport)
    (i : A.Chart) (x : A.Model) (a : Fin 0 → A.Model) :
    (scalarFlip R0 Ra H (targetProjection g R0 R2 Ra H HL s)).1.val i x a =
      metricTrace g i x (s.val i x) := by
  change -(-metricTrace g i x (s.val i x)) = _
  simp

theorem scalarFlip_targetProjection_sd
    (s : Core A (fun i => NativeOrdered A.dimension 2 (V i)) R2.toNativeLinearTransport)
    (i : A.Chart) (x : A.Model) :
    (scalarFlip R0 Ra H (targetProjection g R0 R2 Ra H HL s)).2.val.val i x =
      nativeSelfDualProjection A V H i x
        (realAlternationLinear A.dimension 2 (V i) (s.val i x)) := rfl

theorem normalizeCore_scalarFlip_targetProjection_scalar
    (s : Core A (fun i => NativeOrdered A.dimension 2 (V i)) R2.toNativeLinearTransport)
    (i : A.Chart) (x : A.Model) (a : Fin 0 → A.Model) :
    (NativeExteriorJets.normalizeCore
      (scalarFlip R0 Ra H (targetProjection g R0 R2 Ra H HL s))).1.val i x a =
      -metricTrace g i x (s.val i x) := by
  rw [normalizeCore_scalarFlip_scalar]
  rfl

theorem normalizeCore_scalarFlip_targetProjection_sd
    (s : Core A (fun i => NativeOrdered A.dimension 2 (V i)) R2.toNativeLinearTransport)
    (i : A.Chart) (x : A.Model) :
    (NativeExteriorJets.normalizeCore
      (scalarFlip R0 Ra H (targetProjection g R0 R2 Ra H HL s))).2.val.val i x =
      Real.sqrt 2 • nativeSelfDualProjection A V H i x
        (realAlternationLinear A.dimension 2 (V i) (s.val i x)) := by
  rw [normalizeCore_scalarFlip_sd]
  rfl

#print axioms realAlternationLinear_two
#print axioms scalarFlip
#print axioms scalarFlip_targetEquiv
#print axioms normalizeCore_scalarFlip
#print axioms normalizeCore_scalarFlip_targetProjection_sd

end KnotHolonomy.P007I13.OperatorNormalization
