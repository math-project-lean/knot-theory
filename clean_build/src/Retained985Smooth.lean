import Retained985Partial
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



theorem retained985_smooth (F:OrbifoldTransition E C C') (a b:ℝ) (V:Set (Model 4))
    (op:IsOpen V):
    ContDiffOn ℝ ∞ (retained985Partial F a b V op) (retained985Partial F a b V op).source ∧
    ContDiffOn ℝ ∞ (retained985Partial F a b V op).symm (retained985Partial F a b V op).target := by
  constructor
  · change ContDiffOn ℝ ∞ (fun x=>retained950NativeGauge b (F.change ((retained950NativeGauge a).symm x))) _
    apply (retained950NativeGauge b).contDiff.comp_contDiffOn
    apply F.smooth.comp (retained950NativeGauge a).symm.contDiff.contDiffOn
    intro x hx
    have h:retained950NativeGauge a ((retained950NativeGauge a).symm x)∈(retained985Partial F a b V op).source := by
      simpa only [ContinuousLinearEquiv.apply_symm_apply] using hx
    exact ((retained985_source F a b V op _).mp h).2
  · change ContDiffOn ℝ ∞ (fun x=>retained950NativeGauge a (F.change.symm ((retained950NativeGauge b).symm x))) _
    apply (retained950NativeGauge a).contDiff.comp_contDiffOn
    apply F.smooth_inverse.comp (retained950NativeGauge b).symm.contDiff.contDiffOn
    intro x hx
    have h:retained950NativeGauge b ((retained950NativeGauge b).symm x)∈(retained985Partial F a b V op).target := by
      simpa only [ContinuousLinearEquiv.apply_symm_apply] using hx
    exact ((retained985_target F a b V op _).mp h).1

theorem retained985_positive (F:OrbifoldTransition E C C') (a b:ℝ) (V:Set (Model 4))
    (op:IsOpen V)
    (pos:∀v∈V,0<(fderiv ℝ (retained950NativeNormalized F a b) (retained950NativeGauge a v)).det):
    ∀x∈(retained985Partial F a b V op).source,
      0<(fderiv ℝ (retained985Partial F a b V op) x).det := by
  intro x hx
  obtain ⟨v,rfl⟩ := (retained950NativeGauge a).surjective x
  rw [retained985_same_function]
  exact pos v ((retained985_source F a b V op v).mp hx).1
#print axioms retained985_smooth
#print axioms retained985_positive
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.Reentry985
