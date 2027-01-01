import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC11TransverseSmoothness
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.IF03

set_option maxHeartbeats 8000000
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open Set MeasureTheory
open scoped ContDiff Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC11
open External.E01
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
abbrev FibreForm (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] (k : ℕ) := ContinuousAlternatingMap ℝ (X × ℝ) ℂ (Fin k)
variable {k : ℕ}
#check ContinuousAlternatingMap.curryLeftLI
#check ContinuousMultilinearMap.apply
#check ContinuousLinearMap.integral_comp_comm
def insertT : FibreForm X (k+1) →L[ℝ] FibreForm X k :=
  (ContinuousLinearMap.apply ℝ (FibreForm X k) ((0,1) : X × ℝ)).comp (ContinuousAlternatingMap.curryLeftLI (𝕜 := ℝ) (E := X × ℝ) (F := ℂ) (n := k)).toContinuousLinearMap
def lowerI (R : ℝ) (f : X × ℝ → FibreForm X (k+1)) (x : X) : FibreForm X k :=
  rectI R (fun z => insertT (f z)) x
def lowerH (R : ℝ) (f : X × ℝ → FibreForm X (k+1)) (z : X × ℝ) : FibreForm X k :=
  rectH R (fun y => insertT (f y)) z
def raiseJ (g : X → FibreForm X k) (p : X × ℝ) : FibreForm X (k+1) :=
  kernel p.2 • ContinuousAlternatingMap.alternatizeUncurryFin ((ContinuousLinearMap.snd ℝ X ℝ).smulRight (g p.1))
theorem raiseJ_coefficient (g : X → FibreForm X k) (p : X × ℝ) (v : Fin (k+1) → X × ℝ) :
    raiseJ g p v = kernel p.2 • ∑ j : Fin (k+1), (-1:ℤ)^j.val • ((v j).2 • g p.1 (j.removeNth v)) := by
  simp [raiseJ,ContinuousAlternatingMap.alternatizeUncurryFin_apply]
theorem lowerH_smooth (R : ℝ) (f : X × ℝ → FibreForm X (k+1)) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (lowerH R f) := rectH_smooth R _ ((insertT (X := X) (k := k)).contDiff.comp hf)
#print axioms raiseJ_coefficient
#print axioms lowerH_smooth
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC11
