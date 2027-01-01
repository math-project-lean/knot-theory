import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Map
import Mathlib.Basic.ENNReal.Operations

/-! A positive finite time slice determines the same boundary factor.
This is a measure identity, not a new measure assumption for the final channels. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
open Set MeasureTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043ProductMeasureCancellation

theorem boundary_factor {X T : Type*} [MeasurableSpace X] [MeasurableSpace T]
    (mu nu : Measure X) (tau : Measure T) [SFinite tau]
    (I : Set T) (hzero : tau I ≠ 0) (htop : tau I ≠ ⊤)
    (hprod : mu.prod tau = nu.prod tau) : mu=nu := by
  ext A hA
  apply (ENNReal.mul_left_inj hzero htop).mp
  have h := congrArg (fun eta : Measure (X×T) => eta (A×ˢI)) hprod
  simpa only [Measure.prod_prod] using h

theorem boundary_factor_of_embedding
    {X T Y : Type*} [MeasurableSpace X] [MeasurableSpace T] [MeasurableSpace Y]
    (mu nu : Measure X) (tau : Measure T) [SFinite tau]
    (I : Set T) (hzero : tau I ≠ 0) (htop : tau I ≠ ⊤)
    (e : X×T→Y) (he : MeasurableEmbedding e)
    (hmap : Measure.map e (mu.prod tau)=Measure.map e (nu.prod tau)) :
    mu=nu :=
  boundary_factor mu nu tau I hzero htop (he.map_injective hmap)

#print axioms boundary_factor
#print axioms boundary_factor_of_embedding
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043ProductMeasureCancellation

