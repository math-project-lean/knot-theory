import KnotHolonomy.ContractRevision20261117.SourceForward0306.Analytic.NativeConjugatedCovariant
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Analytic.E07ProjectionBounds
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open scoped ContDiff BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.NativePositiveWeights
open NativeCompactCore NativeFiniteJets NativeInvariantSmoothing
universe u v
variable {M : Type u} [TopologicalSpace M] [T2Space M] {A : NativeAtlasData M}
variable {V : A.Chart → Type v} [∀i,NormedAddCommGroup (V i)] [∀i,InnerProductSpace ℝ (V i)] {B : NativeAdjointData A V}
variable (g : NativeMetricData A) (H : NativeHodgeTwoData A V)
def gaugeTraceSD (i : A.Chart) (x : A.Model) : NativeOrdered A.dimension 2 (V i) →ₗ[ℝ]
    V i × NativeAlternating A.dimension 2 (V i) := by
  let tr : NativeOrdered A.dimension 2 (V i) →ₗ[ℝ] V i := {
    toFun := fun t => -(∑ j : Fin A.dimension, t (fun _ => Geometry.GG37.nativeMetricFrame A g i x j))
    map_add' := fun s t => by simp [Finset.sum_add_distrib,neg_add,add_comm]
    map_smul' := fun c t => by simp [Finset.smul_sum] }
  exact tr.prod ((nativeSelfDualProjectionCLM A V H i x).toLinearMap.comp (realAlternationLinear A.dimension 2 (V i)))
theorem gaugeTraceSD_fixed (i : A.Chart) (x : A.Model) (hx : x ∈ A.domain i)
    (T : NativeOrdered A.dimension 2 (V i)) : H.star i x (gaugeTraceSD g H i x T).2 = (gaugeTraceSD g H i x T).2 :=
  nativeSelfDualProjection_fixed A V H i x hx _
variable (C : LocalConnectionCoefficients A V) (R : NativeOrderedTensorData A V B 1) (w : BaseWeight A)
local notation "Src" => Core A (fun i => NativeOrdered A.dimension 1 (V i)) R.toNativeLinearTransport
def logCorrection (s : Src) (i : A.Chart) (x : A.Model) : NativeOrdered A.dimension 2 (V i) :=
  (w.val (A.projection i x))⁻¹ • orderedCovariantTensor C i ((coreEquiv R.toNativeLinearTransport w s).val i) x - orderedCovariantTensor C i (s.val i) x
theorem logCorrection_apply (s : Src) (i : A.Chart) (x : A.Model) (hx : x ∈ A.domain i) (v : Fin 2 → A.Model) :
    logCorrection C R w s i x v = ((w.val (A.projection i x))⁻¹ * fderiv ℝ (fun y => w.val (A.projection i y)) x (v 0)) • s.val i x (Fin.tail v) := by
  change (w.val _)⁻¹ • orderedCovariantTensor C i _ x v - orderedCovariantTensor C i _ x v = _
  rw [orderedCovariant_conjugate C R w s i x hx v]; abel
def chartGaugeCore (s : Src) (i : A.Chart) (x : A.Model) := gaugeTraceSD g H i x (orderedCovariantTensor C i (s.val i) x)
theorem chartGaugeCore_conjugated (s : Src) (i : A.Chart) (x : A.Model) :
    (w.val (A.projection i x))⁻¹ • chartGaugeCore g H C R (coreEquiv R.toNativeLinearTransport w s) i x =
      chartGaugeCore g H C R s i x + gaugeTraceSD g H i x (logCorrection C R w s i x) := by
  unfold chartGaugeCore logCorrection
  rw [map_sub,map_smul]; abel
#print axioms gaugeTraceSD_fixed
#print axioms logCorrection_apply
#print axioms chartGaugeCore_conjugated
end KnotHolonomy.ContractRevision20261117.SourceForward0306.NativePositiveWeights
