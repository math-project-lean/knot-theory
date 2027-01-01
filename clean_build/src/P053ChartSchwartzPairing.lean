import P053ChartDensityIntegral
import P046SignedTests

/-! Physical chart integration agrees with the literal original real
Schwartz L² pairing whenever the actual I06 pointwise readback holds. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 150000
open Set Function MeasureTheory
open scoped Topology InnerProductSpace
open KnotHolonomy.ContractRevision20261117.SourceForward0306
namespace P053.ChartSchwartzPairing
universe u
variable {M : Type u} [TopologicalSpace M] [T2Space M]
  (A : NativeAtlasData M) (g : NativeMetricData A) (i : A.Chart) {r : ℕ}

 theorem schwartz_integrable_inner (a b : SchwartzMap A.Model (NativeE r)) :
    Integrable (fun z => inner ℝ (a z) (b z)) volume := by
  apply (L2.integrable_inner (𝕜 := ℝ) (a.toLp 2 volume) (b.toLp 2 volume)).congr
  filter_upwards [a.coeFn_toLp 2 volume,b.coeFn_toLp 2 volume] with z ha hb
  rw [ha,hb]

 theorem schwartz_inner (a b : SchwartzMap A.Model (NativeE r)) :
    (∫ z, inner ℝ (a z) (b z)) = inner ℝ (a.toLp 2 volume) (b.toLp 2 volume) := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [a.coeFn_toLp 2 volume,b.coeFn_toLp 2 volume] with z ha hb
  rw [ha,hb]

 theorem physical_integrable (f : A.Model → ℝ)
    (a b : SchwartzMap A.Model (NativeE r))
    (hread : ∀ z ∈ A.domain i, DeckPhysicalMeasure.density A g i z * f z =
      inner ℝ (a z) (b z)) :
    Integrable f (DeckPhysicalMeasure.chartMeasure A g i) := by
  rw [DeckPhysicalMeasure.integrable_chartMeasure_iff A g i]
  apply (schwartz_integrable_inner A a b).restrict.congr
  filter_upwards [ae_restrict_mem (A.domain_open i).measurableSet] with z hz
  exact (hread z hz).symm

 theorem physical_integral (f : A.Model → ℝ)
    (a b : SchwartzMap A.Model (NativeE r))
    (hread : ∀ z ∈ A.domain i, DeckPhysicalMeasure.density A g i z * f z =
      inner ℝ (a z) (b z))
    (hzero : ∀ z ∉ A.domain i, a z = 0) :
    (∫ z, f z ∂DeckPhysicalMeasure.chartMeasure A g i) =
      inner ℝ (a.toLp 2 volume) (b.toLp 2 volume) := by
  rw [DeckPhysicalMeasure.integral_chartMeasure A g i]
  calc
    _ = ∫ z in A.domain i, inner ℝ (a z) (b z) := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem (A.domain_open i).measurableSet] with z hz
      exact hread z hz
    _ = ∫ z, inner ℝ (a z) (b z) := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro z hz
      rw [hzero z hz,inner_zero_left]
    _ = _ := schwartz_inner A a b

#print axioms physical_integrable
#print axioms physical_integral
end P053.ChartSchwartzPairing
