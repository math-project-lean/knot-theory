import KnotHolonomy.ContractRevision20261021.ActualConeProductCompactTests
import KnotHolonomy.ContractRevision20261021.ActualProductEndMeasure

/-! Actual compact tensor-component tests on the original cone times
real time, and their literal time derivatives on the original tail
measure. These are test constructions, not assumptions on weak F. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter MeasureTheory Manifold
open scoped Topology ContDiff Manifold

namespace KnotHolonomy.ContractRevision20261029.ActualEndTensorTests
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ContractRevision20261021.ActualConeProductCompactTests
open KnotHolonomy.ContractRevision20261021.ActualProductEndMeasure

theorem originalTimeProduct_measurePreserving
    {X : Type*} [MeasurableSpace X] (mu : Measure X) [SFinite mu] :
    MeasurePreserving (fun p : X × Completion.PositiveTime => (p.1,p.2.val))
      (mu.prod nativeEndTailTimeMeasure) (mu.prod ((volume : Measure ℝ).restrict (Ioi 1))) := by
  have ht : MeasurePreserving (Subtype.val : Completion.PositiveTime → ℝ)
      nativeEndTailTimeMeasure ((volume : Measure ℝ).restrict (Ioi 1)) :=
    ⟨measurable_subtype_coe,nativeEndTailTimeMeasure_map⟩
  exact (MeasurePreserving.id mu).prod ht

variable (K : Representative) {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

def actualTensorTestTimeDerivative (g : Complement K × ℝ → V)
    (p : Complement K × ℝ) : V := deriv (fun t => g (p.1,t)) p.2

theorem actualTensorTestTimeDerivative_eq_mvfderiv
    (g : Complement K × ℝ → V)
    (hg : ContMDiff ((𝓡 3).prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,V) ∞ g)
    (p : Complement K × ℝ) :
    actualTensorTestTimeDerivative K g p =
      mvfderiv ((𝓡 3).prod 𝓘(ℝ,ℝ)) g p (0,1) := by
  have h := mvfderiv_comp_apply
    (I := (𝓡 3).prod 𝓘(ℝ,ℝ)) (I' := 𝓘(ℝ,ℝ))
    (g := g) (f := fun t : ℝ => (p.1,t)) p.2
    ((hg p).mdifferentiableAt (by simp))
    (mdifferentiableAt_const.prodMk mdifferentiableAt_id) (1 : ℝ)
  calc
    _ = mvfderiv 𝓘(ℝ,ℝ) (fun t : ℝ => g (p.1,t)) p.2 (1 : ℝ) := by
      rw [mvfderiv_eq_fderiv]
      rfl
    _ = _ := by
      rw [mfderiv_prod_right] at h
      exact h

theorem actualTensorTestTimeDerivative_contMDiff
    (g : Complement K × ℝ → V)
    (hg : ContMDiff ((𝓡 3).prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,V) ∞ g) :
    ContMDiff ((𝓡 3).prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,V) ∞ (actualTensorTestTimeDerivative K g) := by
  have he : actualTensorTestTimeDerivative K g =
      fun p : Complement K × ℝ => mvfderiv ((𝓡 3).prod 𝓘(ℝ,ℝ)) g p (0,1) :=
    funext (actualTensorTestTimeDerivative_eq_mvfderiv K g hg)
  rw [he]
  exact (mvfderiv_evaluation_contMDiff ((𝓡 3).prod 𝓘(ℝ,ℝ)) g hg).comp
    (actualProductUnitTime_contMDiff K)

theorem actualTensorTestTimeDerivative_tsupport (g : Complement K × ℝ → V) :
    tsupport (actualTensorTestTimeDerivative K g) ⊆ tsupport g := by
  apply closure_minimal ?_ (isClosed_tsupport g)
  intro p hp
  by_contra hn
  have he := (notMem_tsupport_iff_eventuallyEq.mp hn).comp_tendsto
    ((continuous_const.prodMk continuous_id).tendsto p.2)
  have hd : deriv (fun t : ℝ => g (p.1,t)) p.2 = 0 := by
    simpa only [Function.comp_def,id_eq,Pi.zero_apply,deriv_const] using he.deriv_eq
  exact hp hd

theorem actualTensorTestTimeDerivative_hasCompactSupport
    (g : Complement K × ℝ → V) (hc : HasCompactSupport g) :
    HasCompactSupport (actualTensorTestTimeDerivative K g) :=
  hc.of_isClosed_subset (isClosed_tsupport _) (actualTensorTestTimeDerivative_tsupport K g)

theorem actualTensorTestTimeDerivative_hasDerivAt
    (g : Complement K × ℝ → V)
    (hg : ContMDiff ((𝓡 3).prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,V) ∞ g)
    (x : Complement K) (t : ℝ) :
    HasDerivAt (fun s => g (x,s)) (actualTensorTestTimeDerivative K g (x,t)) t := by
  have hs : ContDiff ℝ ∞ (fun s : ℝ => g (x,s)) :=
    contMDiff_iff_contDiff.mp (hg.comp (contMDiff_const.prodMk contMDiff_id))
  exact (hs.differentiable (by simp) t).hasDerivAt

theorem actualTensorTest_time_support
    (g : Complement K × ℝ → V) (hTail : tsupport g ⊆ {p | 1 < p.2})
    (x : Complement K) : tsupport (fun t => g (x,t)) ⊆ Ioi (1 : ℝ) := by
  intro t ht
  by_contra hn
  have hnot : (x,t) ∉ tsupport g := fun h => hn (hTail h)
  have he := (notMem_tsupport_iff_eventuallyEq.mp hnot).comp_tendsto
    ((continuous_const.prodMk continuous_id).tendsto t)
  exact (notMem_tsupport_iff_eventuallyEq.mpr he) ht

theorem actualTensorTest_tail_memLp {nu : ℝ} (hnu : 0 < nu)
    (g : Complement K × ℝ → V)
    (hg : ContMDiff ((𝓡 3).prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,V) ∞ g)
    (hc : HasCompactSupport g) :
    MemLp (fun p : Complement K × Completion.PositiveTime => g (p.1,p.2.val)) 2
      ((patchedConeMeasure K nu).prod nativeEndTailTimeMeasure) := by
  letI := patchedConeMeasure_isFinite K hnu
  have hLp : MemLp g 2 ((patchedConeMeasure K nu).prod (volume : Measure ℝ)) :=
    hg.continuous.memLp_of_hasCompactSupport hc
  exact (hLp.mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self)).comp_measurePreserving
    (originalTimeProduct_measurePreserving (patchedConeMeasure K nu))

theorem actualTensorTest_time_tail_memLp {nu : ℝ} (hnu : 0 < nu)
    (g : Complement K × ℝ → V)
    (hg : ContMDiff ((𝓡 3).prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,V) ∞ g)
    (hc : HasCompactSupport g) :
    MemLp (fun p : Complement K × Completion.PositiveTime =>
      actualTensorTestTimeDerivative K g (p.1,p.2.val)) 2
      ((patchedConeMeasure K nu).prod nativeEndTailTimeMeasure) :=
  actualTensorTest_tail_memLp K hnu _ (actualTensorTestTimeDerivative_contMDiff K g hg)
    (actualTensorTestTimeDerivative_hasCompactSupport K g hc)

#print axioms actualTensorTest_time_tail_memLp
end KnotHolonomy.ContractRevision20261029.ActualEndTensorTests
end
