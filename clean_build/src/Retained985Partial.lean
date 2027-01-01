import Registered984Positive
noncomputable section
set_option autoImplicit false
open Set Function Filter Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.Reentry985
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 Completion ASDGeometry ASDAdjoint ASDSectors
open KnotHolonomy.ContractRevision20261020.NativeParameterTopForm
open KnotHolonomy.ContractRevision20261029.ActualNormalChartThomIntegral
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open GG06 GG13
open GG02.Reentry981 GG06.Reentry981 GG02.Reentry983
universe u
variable {K:Representative} {d:ImmersedDisk K} {G:Geometry d}
 {E:FramedSU2Bundle.{u} d G} {n:ℕ} {omega:ℝ} {C C':OrbifoldChart E n omega}


def retained985Partial (F:OrbifoldTransition E C C') (a b:ℝ) (V:Set (Model 4)) (op:IsOpen V) :
    OpenPartialHomeomorph (Model 4) (Model 4) :=
  (retained950NativeGauge a).symm.toHomeomorph.toOpenPartialHomeomorph.trans
    ((OpenPartialHomeomorph.ofSet V op).trans
      (F.change.trans (retained950NativeGauge b).toHomeomorph.toOpenPartialHomeomorph))

theorem retained985_source (F:OrbifoldTransition E C C') (a b:ℝ) (V:Set (Model 4))
    (op:IsOpen V) (v:Model 4):
    retained950NativeGauge a v∈(retained985Partial F a b V op).source ↔ v∈V ∧ v∈F.change.source := by
  simp [retained985Partial]

theorem retained985_target (F:OrbifoldTransition E C C') (a b:ℝ) (V:Set (Model 4))
    (op:IsOpen V) (v:Model 4):
    retained950NativeGauge b v∈(retained985Partial F a b V op).target ↔
      v∈F.change.target ∧ F.change.symm v∈V := by
  simp [retained985Partial]

theorem retained985_apply (F:OrbifoldTransition E C C') (a b:ℝ) (V:Set (Model 4))
    (op:IsOpen V) (v:Model 4):
    retained985Partial F a b V op (retained950NativeGauge a v)=retained950NativeGauge b (F.change v) := by
  change retained950NativeGauge b (F.change ((retained950NativeGauge a).symm (retained950NativeGauge a v)))=_
  rw [ContinuousLinearEquiv.symm_apply_apply]

theorem retained985_same_function (F:OrbifoldTransition E C C') (a b:ℝ) (V:Set (Model 4))
    (op:IsOpen V):
    (retained985Partial F a b V op : Model 4→Model 4)=retained950NativeNormalized F a b := by
  funext x
  obtain ⟨v,rfl⟩ := (retained950NativeGauge a).surjective x
  exact (retained985_apply F a b V op v).trans (retained950_native_normalized_readback F a b v).symm

#print axioms retained985_source
#print axioms retained985_target
#print axioms retained985_apply
#print axioms retained985_same_function
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.Reentry985
