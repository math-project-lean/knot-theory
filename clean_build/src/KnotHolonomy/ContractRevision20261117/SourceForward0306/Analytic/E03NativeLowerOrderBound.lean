import KnotHolonomy.ContractRevision20261117.SourceForward0306.Analytic.E03WeightedNativeReadback
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open scoped Topology ContDiff ENNReal
open MeasureTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
namespace NativeChartWeakJets
open NativeFiniteJets NativeCompactTestStages NativeEuclideanL2 NativeWeakJetFaithfulness NativeCompactMultipliers
universe u v
variable {M : Type u} [TopologicalSpace M] [T2Space M] {A : NativeAtlasData M}
variable {V : A.Chart → Type v} [∀i,NormedAddCommGroup (V i)] [∀i,InnerProductSpace ℝ (V i)]
  (B : NativeAdjointData A V) {q : ℕ}
variable (C : LocalConnectionCoefficients A V) (i : A.Chart) (v : A.Model) (w : Fin q → A.Model)

/-- Actual finite-slot lower-order connection map on the SAME tensor fibre.
It is constructed from colour and tangent coefficient CLMs, not supplied. -/
def nativeLowerOrderCLM (x : A.Model) : NativeOrdered A.dimension q (V i) →L[ℝ] NativeE 3 :=
  (Geometry.GG37.nativeColour A V B i).toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((C.coefficient i x v).comp (orderedEvaluation w) -
      (orderedEvaluation w).comp ((slotLinearization (d := A.dimension) (q := q) (V := V i))
        (fun _ => C.christoffel i x v)))

theorem nativeLowerOrderCLM_apply (x : A.Model) (T : NativeOrdered A.dimension q (V i)) :
    nativeLowerOrderCLM B C i v w x T = Geometry.GG37.nativeColour A V B i
      (C.coefficient i x v (T w) - tangentSlotDifferential i T
        (fun _ => C.christoffel i x v) w) := by
  rw [tangentSlotDifferential_bilinear]
  rfl

theorem native_clmComp_continuousOn {E F G X : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [TopologicalSpace X]
    {U : Set X} {f : X → F →L[ℝ] G} {h : X → E →L[ℝ] F}
    (hf : ContinuousOn f U) (hh : ContinuousOn h U) :
    ContinuousOn (fun x => (f x).comp (h x)) U := by
  change ContinuousOn (fun x => (ContinuousLinearMap.compL ℝ E F G (f x)) (h x)) U
  exact ((ContinuousLinearMap.compL ℝ E F G).continuous.comp_continuousOn hf).clm_apply hh

/-- Only continuity is needed for the actual compact operator bound.
The primitive smooth inputs supply it; no boundedness/closability is assumed. -/
theorem nativeLowerOrderCLM_continuous
    (hA : ContDiffOn ℝ ∞ (C.coefficient i) (A.domain i))
    (hΓ : ContDiffOn ℝ ∞ (C.christoffel i) (A.domain i)) :
    ContinuousOn (nativeLowerOrderCLM B C i v w) (A.domain i) := by
  let diag : (A.Model →L[ℝ] A.Model) →L[ℝ] (Fin q → A.Model →L[ℝ] A.Model) :=
    ContinuousLinearMap.pi (fun _ => ContinuousLinearMap.id ℝ (A.Model →L[ℝ] A.Model))
  have ha := hA.continuousOn.clm_apply (show ContinuousOn (fun _ : A.Model => v) (A.domain i) from continuousOn_const)
  have hg := hΓ.continuousOn.clm_apply (show ContinuousOn (fun _ : A.Model => v) (A.domain i) from continuousOn_const)
  let Q : (Fin q → A.Model →L[ℝ] A.Model) →L[ℝ] (NativeOrdered A.dimension q (V i) →L[ℝ] NativeOrdered A.dimension q (V i)) := slotLinearization
  have ht := Q.continuous.comp_continuousOn (diag.continuous.comp_continuousOn hg)
  exact native_clmComp_continuousOn continuousOn_const ((native_clmComp_continuousOn ha continuousOn_const).sub
    (native_clmComp_continuousOn continuousOn_const ht))

theorem nativeLowerOrderCLM_compact_bound
    (hA : ContDiffOn ℝ ∞ (C.coefficient i) (A.domain i))
    (hΓ : ContDiffOn ℝ ∞ (C.christoffel i) (A.domain i))
    (K : Set A.Model) (hK : IsCompact K) (hKU : K ⊆ A.domain i) :
    ∃D : ℝ, 0 < D ∧ ∀x ∈ K, ∀T : NativeOrdered A.dimension q (V i),
      ‖nativeLowerOrderCLM B C i v w x T‖ ≤ D * ‖T‖ := by
  obtain ⟨D,hD⟩ := hK.exists_bound_of_continuousOn (f := nativeLowerOrderCLM B C i v w)
    ((nativeLowerOrderCLM_continuous B C i v w hA hΓ).mono hKU)
  refine ⟨|D|+1,by positivity,?_⟩
  intro x hx T
  exact (nativeLowerOrderCLM B C i v w x).le_opNorm T |>.trans
    (mul_le_mul_of_nonneg_right ((hD x hx).trans (by linarith [le_abs_self D])) (norm_nonneg T))

end NativeChartWeakJets
end KnotHolonomy.ContractRevision20261117.SourceForward0306
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.NativeChartWeakJets.nativeLowerOrderCLM_apply
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.NativeChartWeakJets.nativeLowerOrderCLM_continuous
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.NativeChartWeakJets.nativeLowerOrderCLM_compact_bound
