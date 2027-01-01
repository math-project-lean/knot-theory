import KnotHolonomy.ContractRevision20261021.CoreFiniteJetNorm
import KnotHolonomy.ContractRevision20261020.NativeOriginalActualTailEnergy

/-! Actual physical tail energy for every ordered slot of the original
finite jet. These are consequences of the original core finite norm,
not supplied tail or density hypotheses. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter MeasureTheory
open scoped Topology

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P036OriginalTargetDensity
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ContractRevision20261020.NativeOriginalActualTailEnergy

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega)
local instance : MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)

abbrev originalFiniteCore (p k : ℕ) :=
  KnotHolonomy.ContractRevision20261021.ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas
    S.metricData.metric S.measure S.reference.val.val S.nativeAdjoint p k

/-- The actual square energy of one original ordered covariant jet. -/
def originalJetEnergy (p k : ℕ) (b : originalFiniteCore S p k)
    (i : Fin (k+1)) (q : ASDGeometry.Complement S.completion) : ℝ :=
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  ‖KnotHolonomy.ContractRevision20261021.CovariantSobolev.weightedJet
    ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val
    KnotHolonomy.FullContracts20261013.ASDDomains.coefficientBasis (fun _ => 1) b.val.val i.val q‖ ^ 2

/-- All original jet slots, through exactly the prescribed finite order. -/
def originalFullJetEnergy (p k : ℕ) (b : originalFiniteCore S p k)
    (q : ASDGeometry.Complement S.completion) : ℝ :=
  ∑ i : Fin (k+1), originalJetEnergy S p k b i q

theorem originalJetEnergy_integrable (p k : ℕ)
    (b : originalFiniteCore S p k) (i : Fin (k+1)) :
    Integrable (originalJetEnergy S p k b i) S.measure := by
  exact (b.val.property.2 i).integrable_norm_pow (by norm_num : (2:ℕ) ≠ 0)

theorem originalFullJetEnergy_integrable (p k : ℕ)
    (b : originalFiniteCore S p k) :
    Integrable (originalFullJetEnergy S p k b) S.measure := by
  apply integrable_finsetSum
  intro i hi
  exact originalJetEnergy_integrable S p k b i

/-- No slot is discarded: the entire original H^k energy tends to zero
on the literal attached-time tails. -/
theorem originalFullJetEnergy_tail_tendsto_zero (p k : ℕ)
    (b : originalFiniteCore S p k) :
    Tendsto (fun n => ∫ q in actualAttachedTimeTail S.completion n,
      originalFullJetEnergy S p k b q ∂S.measure) atTop (𝓝 0) :=
  integrable_actualAttachedTime_tail_tendsto_zero S.completion S.measure _
    (originalFullJetEnergy_integrable S p k b)

/-- Both original scalar/genuine-SD generators use H^(order-1), with
one common physical tail index for their complete finite jet energies. -/
theorem originalTargetJetEnergy_tail_tendsto_zero
    (b0 : originalFiniteCore S 0 (S.order-1))
    (b2 : originalFiniteCore S 2 (S.order-1)) :
    Tendsto (fun n => ∫ q in actualAttachedTimeTail S.completion n,
      originalFullJetEnergy S 0 (S.order-1) b0 q +
        originalFullJetEnergy S 2 (S.order-1) b2 q ∂S.measure) atTop (𝓝 0) :=
  integrable_actualAttachedTime_tail_tendsto_zero S.completion S.measure _
    ((originalFullJetEnergy_integrable S 0 (S.order-1) b0).add
      (originalFullJetEnergy_integrable S 2 (S.order-1) b2))

theorem originalTargetJetEnergy_eventually_lt
    (b0 : originalFiniteCore S 0 (S.order-1))
    (b2 : originalFiniteCore S 2 (S.order-1)) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, (∫ q in actualAttachedTimeTail S.completion n,
      originalFullJetEnergy S 0 (S.order-1) b0 q +
        originalFullJetEnergy S 2 (S.order-1) b2 q ∂S.measure) < ε :=
  (originalTargetJetEnergy_tail_tendsto_zero S b0 b2).eventually (gt_mem_nhds hε)

#print axioms originalJetEnergy_integrable
#print axioms originalFullJetEnergy_integrable
#print axioms originalFullJetEnergy_tail_tendsto_zero
#print axioms originalTargetJetEnergy_tail_tendsto_zero
#print axioms originalTargetJetEnergy_eventually_lt
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P036OriginalTargetDensity
